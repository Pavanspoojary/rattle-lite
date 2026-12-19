"""Fixed 32-bit AArch64 (ARMv8-A A64) baseline emitter matching specs/arm64/Encode.antt."""

import struct

DARWIN_RESERVED_REG = 18  # Platform register reserved by Darwin AAPCS64.
SP_REG = 31
FP_REG = 29
LR_REG = 30

OP_MOVZ_X = 0xD2800000
OP_MOVK_X = 0xF2800000
OP_ADD_IMM_X = 0x91000000
OP_ADD_REG_X = 0x8B000000
OP_SUB_IMM_X = 0xD1000000
OP_SUB_REG_X = 0xCB000000
OP_ORR_REG_X = 0xAA000000
OP_SVC_DARWIN = 0xD4001001
OP_RET = 0xD65F03C0
OP_ADR = 0x10000000


def check_gpr(reg: int) -> None:
    """Enforce `is_usable_gpr`: GPR index 0..30, never Darwin-reserved x18."""
    if not (0 <= reg <= 30) or reg == DARWIN_RESERVED_REG:
        raise ValueError(f"invalid or Darwin-reserved GPR: x{reg}")


def enc_movz_x(rd: int, imm16: int, shift: int = 0) -> int:
    """MOVZ Xd, #imm16, LSL #shift (shift in {0, 16, 32, 48})."""
    check_gpr(rd)
    if shift not in (0, 16, 32, 48):
        raise ValueError(f"invalid MOVZ shift: {shift}")
    hw = shift // 16
    return OP_MOVZ_X | (hw << 21) | ((imm16 & 0xFFFF) << 5) | rd


def enc_movk_x(rd: int, imm16: int, shift: int = 0) -> int:
    """MOVK Xd, #imm16, LSL #shift (keep other bits)."""
    check_gpr(rd)
    if shift not in (0, 16, 32, 48):
        raise ValueError(f"invalid MOVK shift: {shift}")
    hw = shift // 16
    return OP_MOVK_X | (hw << 21) | ((imm16 & 0xFFFF) << 5) | rd


def enc_add_reg_x(rd: int, rn: int, rm: int) -> int:
    """ADD Xd, Xn, Xm (64-bit register add)."""
    check_gpr(rd)
    check_gpr(rn)
    check_gpr(rm)
    return OP_ADD_REG_X | (rm << 16) | (rn << 5) | rd


def enc_sub_reg_x(rd: int, rn: int, rm: int) -> int:
    """SUB Xd, Xn, Xm (64-bit register sub)."""
    check_gpr(rd)
    check_gpr(rn)
    check_gpr(rm)
    return OP_SUB_REG_X | (rm << 16) | (rn << 5) | rd


def enc_mov_reg_x(rd: int, rm: int) -> int:
    """MOV Xd, Xm (alias of ORR Xd, XZR, Xm)."""
    check_gpr(rd)
    check_gpr(rm)
    return OP_ORR_REG_X | (rm << 16) | (31 << 5) | rd


def enc_add_imm_x(rd: int, rn: int, imm12: int) -> int:
    """ADD Xd, Xn, #imm12."""
    check_gpr(rd)
    check_gpr(rn)
    return OP_ADD_IMM_X | ((imm12 & 0xFFF) << 10) | (rn << 5) | rd


def enc_sub_sp(imm12: int) -> int:
    """SUB SP, SP, #imm12 (16-byte aligned frame allocation)."""
    if imm12 % 16 != 0:
        raise ValueError(f"SP adjustment must be 16-byte aligned: {imm12}")
    return OP_SUB_IMM_X | ((imm12 & 0xFFF) << 10) | (SP_REG << 5) | SP_REG


def enc_add_sp(imm12: int) -> int:
    """ADD SP, SP, #imm12 (16-byte aligned frame teardown)."""
    if imm12 % 16 != 0:
        raise ValueError(f"SP adjustment must be 16-byte aligned: {imm12}")
    return OP_ADD_IMM_X | ((imm12 & 0xFFF) << 10) | (SP_REG << 5) | SP_REG


def enc_adr(rd: int, byte_offset: int) -> int:
    """ADR Xd, #byte_offset (PC-relative +/- 1 MiB)."""
    check_gpr(rd)
    if not (-(1 << 20) <= byte_offset < (1 << 20)):
        raise ValueError(f"ADR offset out of range: {byte_offset}")
    imm = byte_offset & 0x1FFFFF
    immlo = imm & 0x3
    immhi = (imm >> 2) & 0x7FFFF
    return OP_ADR | (immlo << 29) | (immhi << 5) | rd


def enc_svc_darwin() -> int:
    """SVC #0x80 (Darwin BSD syscall trap)."""
    return OP_SVC_DARWIN


def enc_ret() -> int:
    """RET (branch to X30 / LR)."""
    return OP_RET


class Arm64Builder:
    """Minimal baseline instruction buffer emitting little-endian 32-bit A64 words."""

    def __init__(self) -> None:
        self.words: list[int] = []

    def emit(self, word: int) -> int:
        offset = len(self.words) * 4
        self.words.append(word & 0xFFFFFFFF)
        return offset

    def movz_x(self, rd: int, imm16: int, shift: int = 0) -> None:
        self.emit(enc_movz_x(rd, imm16, shift))

    def adr(self, rd: int, byte_offset: int) -> None:
        self.emit(enc_adr(rd, byte_offset))

    def svc_darwin(self) -> None:
        self.emit(enc_svc_darwin())

    def ret(self) -> None:
        self.emit(enc_ret())

    def to_bytes(self) -> bytes:
        return struct.pack(f"<{len(self.words)}I", *self.words)


def build_exit_program(exit_code: int) -> bytes:
    """Emit minimal Darwin exit(code): MOVZ x0, #code; MOVZ x16, #1; SVC #0x80."""
    b = Arm64Builder()
    b.movz_x(0, exit_code & 0xFFFF)
    b.movz_x(16, 1)  # SYS_exit (BSD class implied in x16 on arm64 Darwin)
    b.svc_darwin()
    return b.to_bytes()


def build_write_and_exit_program(msg: bytes, exit_code: int = 0) -> tuple[bytes, bytes]:
    """Emit write(1, msg, len(msg)) followed by exit(exit_code). Returns (code, rodata)."""
    b = Arm64Builder()
    # Reserve slot for ADR x1, msg (patched after we know exact code length)
    b.movz_x(0, 1)            # fd = stdout (1)
    adr_idx = len(b.words)
    b.emit(0)                 # placeholder for ADR x1, rodata
    b.movz_x(2, len(msg))     # count
    b.movz_x(16, 4)           # SYS_write
    b.svc_darwin()
    b.movz_x(0, exit_code & 0xFFFF)
    b.movz_x(16, 1)           # SYS_exit
    b.svc_darwin()
    code_len = len(b.words) * 4
    # Patch ADR x1 to point right after the code bytes (same RX __TEXT page).
    b.words[adr_idx] = enc_adr(1, code_len - adr_idx * 4)
    return b.to_bytes(), msg
