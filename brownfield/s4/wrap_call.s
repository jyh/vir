# wrap_call.s (STATUS-vir row 1000, PREDICTIONS-WRAPPER addendum 6, WB4): call the wrapper with six known values in rbx, rbp, r12 to r15.
# uint64_t regcall(uint64_t fn, uint64_t crc, const unsigned char *buf, uint64_t len, uint64_t *work, uint64_t *rec)
# After the call: rec[0..5] = rbx, rbp, r12, r13, r14, r15; rec[6] = rsp; rec[7] = rsp just before the call. rec is read back from the stack,
# so a wrapper that returns with rsp elsewhere does not reach the record (the run then ends by a signal or with no record).
.intel_syntax noprefix
.text
.globl _regcall
_regcall:
  push rbp
  push rbx
  push r12
  push r13
  push r14
  push r15
  push r9
  mov qword ptr [r9 + 56], rsp
  mov rax, rdi
  mov rdi, rsi
  mov rsi, rdx
  mov rdx, rcx
  mov rcx, r8
  movabs rbx, 0x1111111111111111
  movabs rbp, 0x2222222222222222
  movabs r12, 0x3333333333333333
  movabs r13, 0x4444444444444444
  movabs r14, 0x5555555555555555
  movabs r15, 0x6666666666666666
  call rax
  mov r9, qword ptr [rsp]
  mov qword ptr [r9], rbx
  mov qword ptr [r9 + 8], rbp
  mov qword ptr [r9 + 16], r12
  mov qword ptr [r9 + 24], r13
  mov qword ptr [r9 + 32], r14
  mov qword ptr [r9 + 40], r15
  mov qword ptr [r9 + 48], rsp
  pop r9
  pop r15
  pop r14
  pop r13
  pop r12
  pop rbx
  pop rbp
  ret
