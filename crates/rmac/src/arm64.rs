#![allow(dead_code)] // Full baseline opcode set retained to mirror specs/arm64/Encode.antt.

// Copyright 2026 rattle-lite contributors
// SPDX-License-Identifier: Apache-2.0

//! Fixed 32-bit AArch64 (ARMv8-A A64) baseline emitter matching `specs/arm64/Encode.antt`.

pub const DARWIN_RESERVED_REG: u32 = 18;
pub const SP_REG: u32 = 31;

const OP_MOVZ_X: u32 = 0xD280_0000;
const OP_MOVK_X: u32 = 0xF280_0000;
const OP_ADD_IMM_X: u32 = 0x9100_0000;
const OP_ADD_REG_X: u32 = 0x8B00_0000;
const OP_SUB_IMM_X: u32 = 0xD100_0000;
const OP_SUB_REG_X: u32 = 0xCB00_0000;
const OP_ORR_REG_X: u32 = 0xAA00_0000;
const OP_SVC_DARWIN: u32 = 0xD400_1001;
const OP_RET: u32 = 0xD65F_03C0;
const OP_ADR: u32 = 0x1000_0000;

pub fn check_gpr(reg: u32) -> Result<(), String> {
    if reg > 30 || reg == DARWIN_RESERVED_REG {
        return Err(format!("invalid or Darwin-reserved GPR: x{reg}"));
    }
    Ok(())
}

pub fn enc_movz_x(rd: u32, imm16: u16, shift: u32) -> Result<u32, String> {
    check_gpr(rd)?;
    let hw = match shift {
        0 | 16 | 32 | 48 => shift / 16,
        _ => return Err(format!("invalid MOVZ shift: {shift}")),
    };
    Ok(OP_MOVZ_X | (hw << 21) | ((imm16 as u32) << 5) | rd)
}

pub fn enc_movk_x(rd: u32, imm16: u16, shift: u32) -> Result<u32, String> {
    check_gpr(rd)?;
    let hw = match shift {
        0 | 16 | 32 | 48 => shift / 16,
        _ => return Err(format!("invalid MOVK shift: {shift}")),
    };
    Ok(OP_MOVK_X | (hw << 21) | ((imm16 as u32) << 5) | rd)
}

pub fn enc_add_imm_x(rd: u32, rn: u32, imm12: u16) -> Result<u32, String> {
    check_gpr(rd)?;
    check_gpr(rn)?;
    Ok(OP_ADD_IMM_X | (((imm12 & 0x0FFF) as u32) << 10) | (rn << 5) | rd)
}

pub fn enc_add_reg_x(rd: u32, rn: u32, rm: u32) -> Result<u32, String> {
    check_gpr(rd)?;
    check_gpr(rn)?;
    check_gpr(rm)?;
    Ok(OP_ADD_REG_X | (rm << 16) | (rn << 5) | rd)
}

pub fn enc_sub_reg_x(rd: u32, rn: u32, rm: u32) -> Result<u32, String> {
    check_gpr(rd)?;
    check_gpr(rn)?;
    check_gpr(rm)?;
    Ok(OP_SUB_REG_X | (rm << 16) | (rn << 5) | rd)
}

pub fn enc_sub_sp(imm12: u16) -> Result<u32, String> {
    if !imm12.is_multiple_of(16) {
        return Err(format!("SP adjustment must be 16-byte aligned: {imm12}"));
    }
    Ok(OP_SUB_IMM_X | (((imm12 & 0x0FFF) as u32) << 10) | (SP_REG << 5) | SP_REG)
}

pub fn enc_add_sp(imm12: u16) -> Result<u32, String> {
    if !imm12.is_multiple_of(16) {
        return Err(format!("SP adjustment must be 16-byte aligned: {imm12}"));
    }
    Ok(OP_ADD_IMM_X | (((imm12 & 0x0FFF) as u32) << 10) | (SP_REG << 5) | SP_REG)
}

pub fn enc_mov_reg_x(rd: u32, rm: u32) -> Result<u32, String> {
    check_gpr(rd)?;
    check_gpr(rm)?;
    Ok(OP_ORR_REG_X | (rm << 16) | (31 << 5) | rd)
}

pub fn enc_adr(rd: u32, byte_offset: i32) -> Result<u32, String> {
    check_gpr(rd)?;
    if !(-(1 << 20)..(1 << 20)).contains(&byte_offset) {
        return Err(format!("ADR offset out of range: {byte_offset}"));
    }
    let imm = (byte_offset as u32) & 0x1F_FFFF;
    let immlo = imm & 0x3;
    let immhi = (imm >> 2) & 0x7_FFFF;
    Ok(OP_ADR | (immlo << 29) | (immhi << 5) | rd)
}

pub const fn enc_svc_darwin() -> u32 {
    OP_SVC_DARWIN
}

pub const fn enc_ret() -> u32 {
    OP_RET
}

pub fn words_to_le_bytes(words: &[u32]) -> Vec<u8> {
    let mut out = Vec::with_capacity(words.len() * 4);
    for w in words {
        out.extend_from_slice(&w.to_le_bytes());
    }
    out
}

pub fn build_exit_program(exit_code: u16) -> Result<Vec<u8>, String> {
    let words = [
        enc_movz_x(0, exit_code, 0)?,
        enc_movz_x(16, 1, 0)?,
        enc_svc_darwin(),
    ];
    Ok(words_to_le_bytes(&words))
}

pub fn build_write_and_exit_program(msg: &[u8], exit_code: u16) -> Result<(Vec<u8>, Vec<u8>), String> {
    let len = u16::try_from(msg.len()).map_err(|_| "message exceeds 65535 bytes".to_string())?;
    let mut words = vec![
        enc_movz_x(0, 1, 0)?,
        0, // placeholder for ADR x1, msg
        enc_movz_x(2, len, 0)?,
        enc_movz_x(16, 4, 0)?,
        enc_svc_darwin(),
        enc_movz_x(0, exit_code, 0)?,
        enc_movz_x(16, 1, 0)?,
        enc_svc_darwin(),
    ];
    let code_len = (words.len() * 4) as i32;
    words[1] = enc_adr(1, code_len - 4)?;
    Ok((words_to_le_bytes(&words), msg.to_vec()))
}

pub fn build_add_exit_demo() -> Result<(Vec<u8>, Vec<u8>, Vec<u32>), String> {
    let msg = b"mir-ok\n";
    let mut words = vec![
        enc_movz_x(19, 19, 0)?,         // r0 = 19
        enc_movz_x(20, 23, 0)?,         // r1 = 23
        enc_add_reg_x(21, 19, 20)?,     // r2 = r0 + r1 = 42
        enc_movz_x(0, 1, 0)?,           // fd = stdout
        0,                              // ADR x1, msg
        enc_movz_x(2, msg.len() as u16, 0)?,
        enc_movz_x(16, 4, 0)?,          // SYS_write
        enc_svc_darwin(),
        enc_mov_reg_x(0, 21)?,          // x0 = r2 (42)
        enc_movz_x(16, 1, 0)?,          // SYS_exit
        enc_svc_darwin(),
    ];
    let code_len = (words.len() * 4) as i32;
    words[4] = enc_adr(1, code_len - 16)?;
    Ok((words_to_le_bytes(&words), msg.to_vec(), words))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn x18_is_rejected() {
        assert!(check_gpr(18).is_err());
        assert!(enc_movz_x(18, 0, 0).is_err());
    }

    #[test]
    fn exit42_matches_antt_proof() {
        let w = [
            enc_movz_x(0, 42, 0).unwrap(),
            enc_movz_x(16, 1, 0).unwrap(),
            enc_svc_darwin(),
        ];
        assert_eq!(w, [3531605312, 3531604016, 3556773889]);
    }

    #[test]
    fn encode_decode_roundtrip_all_usable_gprs() {
        for rd in 0u32..=30 {
            if rd == DARWIN_RESERVED_REG {
                assert!(enc_movz_x(rd, 7, 0).is_err());
                continue;
            }
            let w = enc_movz_x(rd, 0x1234, 0).unwrap();
            assert_eq!(w & 0x1F, rd);
            assert_eq!((w >> 5) & 0xFFFF, 0x1234);
            let a = enc_add_imm_x(rd, 19, 17).unwrap();
            assert_eq!(a & 0x1F, rd);
            assert_eq!((a >> 5) & 0x1F, 19);
            assert_eq!((a >> 10) & 0x0FFF, 17);
        }
    }
}
