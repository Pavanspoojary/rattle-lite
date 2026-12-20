#![allow(dead_code)] // Full baseline opcode set retained to mirror specs/arm64/Encode.antt.

// Copyright 2026 rattle-lite contributors
// SPDX-License-Identifier: Apache-2.0

//! Fixed 32-bit AArch64 (ARMv8-A A64) baseline emitter matching `specs/arm64/Encode.antt`.

pub const DARWIN_RESERVED_REG: u32 = 18;
pub const SP_REG: u32 = 31;

const OP_MOVZ_X: u32 = 0xD280_0000;
const OP_MOVN_X: u32 = 0x9280_0000;
const OP_MOVK_X: u32 = 0xF280_0000;
const OP_ADD_IMM_X: u32 = 0x9100_0000;
const OP_ADD_REG_X: u32 = 0x8B00_0000;
const OP_SUB_IMM_X: u32 = 0xD100_0000;
const OP_SUB_REG_X: u32 = 0xCB00_0000;
const OP_MUL_X: u32 = 0x9B00_7C00; // MADD Xd, Xn, Xm, XZR
const OP_SDIV_X: u32 = 0x9AC0_0C00;
const OP_UDIV_X: u32 = 0x9AC0_0800;
const OP_MSUB_X: u32 = 0x9B00_8000;
const OP_CMP_REG_X: u32 = 0xEB00_001F; // SUBS XZR, Xn, Xm
const OP_CMP_IMM_X: u32 = 0xF100_001F; // SUBS XZR, Xn, #imm12
const OP_ORR_REG_X: u32 = 0xAA00_0000;
const OP_B: u32 = 0x1400_0000;
const OP_BL: u32 = 0x9400_0000;
const OP_B_COND: u32 = 0x5400_0000;
const OP_STP_PRE_X: u32 = 0xA980_0000; // STP Xt1, Xt2, [SP, #imm]!
const OP_LDP_POST_X: u32 = 0xA8C0_0000; // LDP Xt1, Xt2, [SP], #imm
const OP_STR_X_UOFF: u32 = 0xF900_0000;
const OP_LDR_X_UOFF: u32 = 0xF940_0000;
const OP_STR_X_REG: u32 = 0xF820_6800;
const OP_LDR_X_REG: u32 = 0xF860_6800;
const OP_LDAR_X: u32 = 0xC8DF_FC00;
const OP_STLR_X: u32 = 0xC89F_FC00;
const OP_DMB_ISH: u32 = 0xD503_3BBF;
const OP_AND_MASK_U8_X: u32 = 0x9240_1C00; // AND Xd, Xn, #0xFF (N=1, immr=0, imms=7)
const OP_CSINC_XZR: u32 = 0x9A9F_07E0; // CSET Xd, cond (with inverted cond)
const OP_SVC_DARWIN: u32 = 0xD400_1001;
const OP_RET: u32 = 0xD65F_03C0;
const OP_ADR: u32 = 0x1000_0000;

/// ARMv8-A condition codes.
#[repr(u32)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Cond {
    Eq = 0b0000,
    Ne = 0b0001,
    Hs = 0b0010, // unsigned >=
    Lo = 0b0011, // unsigned <
    Hi = 0b1000, // unsigned >
    Ls = 0b1001, // unsigned <=
    Ge = 0b1010,
    Lt = 0b1011,
    Gt = 0b1100,
    Le = 0b1101,
}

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

pub fn enc_movn_x(rd: u32, imm16: u16, shift: u32) -> Result<u32, String> {
    check_gpr(rd)?;
    let hw = match shift {
        0 | 16 | 32 | 48 => shift / 16,
        _ => return Err(format!("invalid MOVN shift: {shift}")),
    };
    Ok(OP_MOVN_X | (hw << 21) | ((imm16 as u32) << 5) | rd)
}

pub fn enc_ldar_x(rt: u32, rn: u32) -> Result<u32, String> {
    check_gpr(rt)?;
    check_gpr(rn)?;
    Ok(OP_LDAR_X | (rn << 5) | rt)
}

pub fn enc_stlr_x(rt: u32, rn: u32) -> Result<u32, String> {
    check_gpr(rt)?;
    check_gpr(rn)?;
    Ok(OP_STLR_X | (rn << 5) | rt)
}

pub const fn enc_dmb_ish() -> u32 {
    OP_DMB_ISH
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

pub fn enc_sub_imm_x(rd: u32, rn: u32, imm12: u16) -> Result<u32, String> {
    check_gpr(rd)?;
    check_gpr(rn)?;
    Ok(OP_SUB_IMM_X | (((imm12 & 0x0FFF) as u32) << 10) | (rn << 5) | rd)
}

pub fn enc_mul_x(rd: u32, rn: u32, rm: u32) -> Result<u32, String> {
    check_gpr(rd)?;
    check_gpr(rn)?;
    check_gpr(rm)?;
    Ok(OP_MUL_X | (rm << 16) | (rn << 5) | rd)
}

pub fn enc_sdiv_x(rd: u32, rn: u32, rm: u32) -> Result<u32, String> {
    check_gpr(rd)?;
    check_gpr(rn)?;
    check_gpr(rm)?;
    Ok(OP_SDIV_X | (rm << 16) | (rn << 5) | rd)
}

pub fn enc_udiv_x(rd: u32, rn: u32, rm: u32) -> Result<u32, String> {
    check_gpr(rd)?;
    check_gpr(rn)?;
    check_gpr(rm)?;
    Ok(OP_UDIV_X | (rm << 16) | (rn << 5) | rd)
}

pub fn enc_mask_u8_x(rd: u32, rn: u32) -> Result<u32, String> {
    check_gpr(rd)?;
    check_gpr(rn)?;
    Ok(OP_AND_MASK_U8_X | (rn << 5) | rd)
}

/// `MSUB Xd, Xn, Xm, Xa` computes `Xa - (Xn * Xm)` (used for remainder after `SDIV`).
pub fn enc_msub_x(rd: u32, rn: u32, rm: u32, ra: u32) -> Result<u32, String> {
    check_gpr(rd)?;
    check_gpr(rn)?;
    check_gpr(rm)?;
    check_gpr(ra)?;
    Ok(OP_MSUB_X | (rm << 16) | (ra << 10) | (rn << 5) | rd)
}

pub fn enc_cmp_reg_x(rn: u32, rm: u32) -> Result<u32, String> {
    check_gpr(rn)?;
    check_gpr(rm)?;
    Ok(OP_CMP_REG_X | (rm << 16) | (rn << 5))
}

pub fn enc_cmp_imm_x(rn: u32, imm12: u16) -> Result<u32, String> {
    check_gpr(rn)?;
    Ok(OP_CMP_IMM_X | (((imm12 & 0x0FFF) as u32) << 10) | (rn << 5))
}

pub fn enc_b(word_offset: i32) -> Result<u32, String> {
    if !(-(1 << 25)..(1 << 25)).contains(&word_offset) {
        return Err(format!("B offset out of range: {word_offset}"));
    }
    Ok(OP_B | ((word_offset as u32) & 0x03FF_FFFF))
}

pub fn enc_bl(word_offset: i32) -> Result<u32, String> {
    if !(-(1 << 25)..(1 << 25)).contains(&word_offset) {
        return Err(format!("BL offset out of range: {word_offset}"));
    }
    Ok(OP_BL | ((word_offset as u32) & 0x03FF_FFFF))
}

pub fn enc_b_cond(cond: Cond, word_offset: i32) -> Result<u32, String> {
    if !(-(1 << 18)..(1 << 18)).contains(&word_offset) {
        return Err(format!("B.cond offset out of range: {word_offset}"));
    }
    Ok(OP_B_COND | (((word_offset as u32) & 0x0007_FFFF) << 5) | (cond as u32))
}

pub fn enc_cset(rd: u32, cond: Cond) -> Result<u32, String> {
    check_gpr(rd)?;
    let inv = (cond as u32) ^ 1;
    Ok(OP_CSINC_XZR | (inv << 12) | rd)
}

/// Prologue pair save: `STP X29, X30, [SP, #-frame]!` (16-byte aligned frame in 16..=504).
pub fn enc_stp_fp_lr(frame_bytes: u16) -> Result<u32, String> {
    if frame_bytes == 0 || !frame_bytes.is_multiple_of(16) || frame_bytes > 504 {
        return Err(format!("invalid prologue frame size: {frame_bytes}"));
    }
    let imm7 = ((-(frame_bytes as i32) / 8) as u32) & 0x7F;
    Ok(OP_STP_PRE_X | (imm7 << 15) | (30 << 10) | (SP_REG << 5) | 29)
}

/// Epilogue pair restore: `LDP X29, X30, [SP], #frame` (16-byte aligned frame in 16..=504).
pub fn enc_ldp_fp_lr(frame_bytes: u16) -> Result<u32, String> {
    if frame_bytes == 0 || !frame_bytes.is_multiple_of(16) || frame_bytes > 504 {
        return Err(format!("invalid epilogue frame size: {frame_bytes}"));
    }
    let imm7 = ((frame_bytes as u32) / 8) & 0x7F;
    Ok(OP_LDP_POST_X | (imm7 << 15) | (30 << 10) | (SP_REG << 5) | 29)
}

pub fn enc_str_x_sp(rt: u32, byte_offset: u16) -> Result<u32, String> {
    check_gpr(rt)?;
    if !byte_offset.is_multiple_of(8) || byte_offset > 32760 {
        return Err(format!("invalid SP store offset: {byte_offset}"));
    }
    let imm12 = (byte_offset / 8) as u32;
    Ok(OP_STR_X_UOFF | (imm12 << 10) | (SP_REG << 5) | rt)
}

pub fn enc_ldr_x_sp(rt: u32, byte_offset: u16) -> Result<u32, String> {
    check_gpr(rt)?;
    if !byte_offset.is_multiple_of(8) || byte_offset > 32760 {
        return Err(format!("invalid SP load offset: {byte_offset}"));
    }
    let imm12 = (byte_offset / 8) as u32;
    Ok(OP_LDR_X_UOFF | (imm12 << 10) | (SP_REG << 5) | rt)
}

pub fn enc_str_x_base(rt: u32, rn: u32, byte_offset: u16) -> Result<u32, String> {
    check_gpr(rt)?;
    check_gpr(rn)?;
    if !byte_offset.is_multiple_of(8) || byte_offset > 32760 {
        return Err(format!("invalid base store offset: {byte_offset}"));
    }
    let imm12 = (byte_offset / 8) as u32;
    Ok(OP_STR_X_UOFF | (imm12 << 10) | (rn << 5) | rt)
}

pub fn enc_ldr_x_base(rt: u32, rn: u32, byte_offset: u16) -> Result<u32, String> {
    check_gpr(rt)?;
    check_gpr(rn)?;
    if !byte_offset.is_multiple_of(8) || byte_offset > 32760 {
        return Err(format!("invalid base load offset: {byte_offset}"));
    }
    let imm12 = (byte_offset / 8) as u32;
    Ok(OP_LDR_X_UOFF | (imm12 << 10) | (rn << 5) | rt)
}

pub fn enc_str_x_reg(rt: u32, rn: u32, rm: u32) -> Result<u32, String> {
    check_gpr(rt)?;
    check_gpr(rn)?;
    check_gpr(rm)?;
    Ok(OP_STR_X_REG | (rm << 16) | (rn << 5) | rt)
}

pub fn enc_ldr_x_reg(rt: u32, rn: u32, rm: u32) -> Result<u32, String> {
    check_gpr(rt)?;
    check_gpr(rn)?;
    check_gpr(rm)?;
    Ok(OP_LDR_X_REG | (rm << 16) | (rn << 5) | rt)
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

    #[test]
    fn control_flow_and_frame_encodings() {
        assert_eq!(enc_mul_x(21, 19, 20).unwrap(), 0x9B14_7E75);
        assert_eq!(enc_cmp_imm_x(19, 1).unwrap(), 0xF100_067F);
        assert_eq!(enc_b(-4).unwrap(), 0x17FF_FFFC);
        assert_eq!(enc_b_cond(Cond::Gt, 2).unwrap(), 0x5400_004C);
        assert_eq!(enc_stp_fp_lr(16).unwrap(), 0xA9BF_7BFD);
        assert_eq!(enc_ldp_fp_lr(16).unwrap(), 0xA8C1_7BFD);
        assert!(enc_stp_fp_lr(24).is_err()); // must be 16-byte aligned
        assert!(enc_mul_x(18, 0, 1).is_err()); // x18 blocked
    }

    #[test]
    fn memory_and_atomic_encodings() {
        assert_eq!(enc_movn_x(4, 0, 0).unwrap(), 0x9280_0004);
        assert_eq!(enc_ldar_x(20, 19).unwrap(), 0xC8DF_FE74);
        assert_eq!(enc_stlr_x(20, 19).unwrap(), 0xC89F_FE74);
        assert_eq!(enc_dmb_ish(), 0xD503_3BBF);
        assert!(enc_ldar_x(18, 19).is_err());
        assert!(enc_stlr_x(19, 18).is_err());
    }

    #[test]
    fn div_rem_and_indexed_memory_match_clang() {
        assert_eq!(enc_sdiv_x(21, 19, 20).unwrap(), 0x9AD4_0E75);
        assert_eq!(enc_udiv_x(21, 19, 20).unwrap(), 0x9AD4_0A75);
        assert_eq!(enc_mask_u8_x(20, 19).unwrap(), 0x9240_1E74);
        assert_eq!(enc_cset(20, Cond::Lo).unwrap(), 0x9A9F_27F4);
        assert_eq!(enc_cset(20, Cond::Hs).unwrap(), 0x9A9F_37F4);
        assert_eq!(enc_cset(20, Cond::Hi).unwrap(), 0x9A9F_97F4);
        assert_eq!(enc_cset(20, Cond::Ls).unwrap(), 0x9A9F_87F4);
        assert_eq!(enc_msub_x(22, 21, 20, 19).unwrap(), 0x9B14_CEB6);
        assert_eq!(enc_ldr_x_base(20, 19, 0).unwrap(), 0xF940_0274);
        assert_eq!(enc_str_x_base(20, 19, 0).unwrap(), 0xF900_0274);
        assert_eq!(enc_ldr_x_reg(20, 19, 21).unwrap(), 0xF875_6A74);
        assert_eq!(enc_str_x_reg(20, 19, 21).unwrap(), 0xF835_6A74);
        assert_eq!(enc_bl(2).unwrap(), 0x9400_0002);
        assert_eq!(enc_ret(), 0xD65F_03C0);
        // x18 remains hard-blocked across all new encoders.
        assert!(enc_sdiv_x(18, 19, 20).is_err());
        assert!(enc_udiv_x(21, 18, 20).is_err());
        assert!(enc_msub_x(22, 21, 20, 18).is_err());
        assert!(enc_ldr_x_base(18, 19, 0).is_err());
        assert!(enc_str_x_base(20, 18, 0).is_err());
        assert!(enc_ldr_x_reg(20, 19, 18).is_err());
        assert!(enc_str_x_reg(18, 19, 21).is_err());
    }
}
