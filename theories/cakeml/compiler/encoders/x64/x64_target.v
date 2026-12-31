(** * CakeML [x64_target]: the x86-64 target configuration

    Port of [cakeml/compiler/encoders/x64/x64_targetScript.sml]: the encoder
    of ASM instructions into x86-64 machine code (through the L3 model's
    instruction AST and its [encode]), the target configuration [x64_config]
    and the target record [x64_target].

    HOL's local overloads [reg], [xr], [ld] and [st] are local definitions
    here.  The ML values [min32] and [max32] are antiquoted into HOL's
    definition of [x64_config] as evaluated literals; here they are constants
    with the defining expression of the ML [val].  [word_scope] is open, so
    the boolean connectives of HOL conditions are written in [%bool].

    The model's names that clash with ASM's or with this script's
    ([x64_next], [encode]) are qualified with [x64.], as HOL does for
    [x64$encode].

    Not ported: the generated rewrites [x64_config] and [x64_asm_ok]
    (theorems computed by [asmLib]). *)

From Galette Require Import Base.
From Galette.HOL.src.num.theories Require Import arithmetic.
From Galette.HOL.src.n_bit Require Import words.
From Galette.HOL.src.list.src Require Import list.
From Galette.HOL.src.coretypes Require Import option.
From Galette.HOL.examples.l3_machine_code.x64.model Require Import x64.
From Galette.HOL.examples.l3_machine_code.x64.step Require Import x64_step.
From Galette.cakeml.semantics Require Import ast.
From Galette.cakeml.compiler.encoders.asm Require Import asm.
From Galette.HOL.examples.machine_code.hoare_triple Require set_sep.
From Galette.cakeml.compiler.encoders.asm Require asmProps asmSem.
Open Scope N_scope.
Local Open Scope word_scope.

(** ** The next-state function *)

(*! HOL "cakeml/compiler/encoders/x64/x64_targetScript.sml" "x64_next_def" *)
Definition x64_next : x64_state -> x64_state := THE ∘ NextStateX64.

(** ** Valid x64 states *)

(** All floating-point exceptions are masked; don't flush to zero and
    denormals are not treated as zero.  Rounding mode is TiesToEven. *)
(*! HOL "cakeml/compiler/encoders/x64/x64_targetScript.sml" "x64_ok_def" *)
Definition x64_ok (ms : x64_state) : bool :=
  let m := x64_state_MXCSR ms in
  (negb (MXCSR_FZ m) && MXCSR_PM m && MXCSR_UM m && MXCSR_OM m &&
   MXCSR_ZM m && MXCSR_DM m && MXCSR_IM m && negb (MXCSR_DAZ m) &&
   bool_decide (MXCSR_RC m = n2w 0) &&
   bool_decide (x64_state_exception ms = NoException))%bool.

(** ** Encode ASM instructions to x86-64 bytes *)

(*! HOL "cakeml/compiler/encoders/x64/x64_targetScript.sml" "total_num2Zreg_def" *)
Definition total_num2Zreg (n : N) : Zreg :=
  if (n <? 16)%N then num2Zreg n else RAX.

(** HOL's local overloads. *)
Definition reg (r : N) : Zrm_ty := Zr (total_num2Zreg r).
Definition xr (r : N) : xmm_mem_ty := xmm_reg (n2w r).
Definition ld (r1 r2 : N) (a : word64) : Zdest_src :=
  Zr_rm (total_num2Zreg r1, Zm (None, (ZregBase (total_num2Zreg r2), a))).
Definition st (r1 r2 : N) (a : word64) : Zdest_src :=
  Zrm_r (Zm (None, (ZregBase (total_num2Zreg r2), a)), total_num2Zreg r1).

(*! HOL "cakeml/compiler/encoders/x64/x64_targetScript.sml" "x64_bop_def" *)
Definition x64_bop (b : binop) : Zbinop_name :=
  match b with
  | Add => Zadd
  | Sub => Zsub
  | And => Zand
  | Or => Zor
  | Xor => Zxor
  end.

(*! HOL "cakeml/compiler/encoders/x64/x64_targetScript.sml" "x64_sh_def" *)
Definition x64_sh (sh : shift) : Zbinop_name :=
  match sh with
  | Lsl => Zshl
  | Lsr => Zshr
  | Asr => Zsar
  | Ror => Zror
  end.

(*! HOL "cakeml/compiler/encoders/x64/x64_targetScript.sml" "x64_cmp_def" *)
Definition x64_cmp (c : cmp) : Zcond :=
  match c with
  | Less => Z_L
  | Lower => Z_B
  | Equal => Z_E
  | Test => Z_E
  | NotLess => Z_NL
  | NotLower => Z_NB
  | NotEqual => Z_NE
  | NotTest => Z_NE
  end.

(*! HOL "cakeml/compiler/encoders/x64/x64_targetScript.sml" "x64_ast_def" *)
Definition x64_ast (x : asm 64) : list instruction :=
  match x with
  | Inst Skip => [Znop 1]
  | Inst (Const r i) =>
      let sz := if bool_decide ((63 >< 31) i = (n2w 0 : word 33)) then Z32 else Z64 in
      if bool_decide (i = n2w 0) then
        [Zbinop (Zxor, (Z32, Zrm_r (reg r, total_num2Zreg r)))]
      else
        [Zmov (Z_ALWAYS, (sz, Zrm_i (reg r, i)))]
  | Inst (Arith (Binop bop r1 r2 (Reg r3))) =>
      let a := (Z64, Zrm_r (reg r1, total_num2Zreg r3)) in
      [if (bool_decide (bop = Or) && (r2 =? r3)%N)%bool then
         Zmov (Z_ALWAYS, a)
       else
         Zbinop (x64_bop bop, a)]
  | Inst (Arith (Binop bop r _ (Imm i))) =>
      [if (bool_decide (bop = Xor) && bool_decide (i = - n2w 1))%bool then
         Zmonop (Znot, (Z64, reg r))
       else
         Zbinop (x64_bop bop, (Z64, Zrm_i (reg r, i)))]
  | Inst (Arith (Shift sh r _ (Imm i))) =>
      [Zbinop (x64_sh sh, (Z64, Zrm_i (reg r, i)))]
  | Inst (Arith (Shift sh r1 _ (Reg r2))) =>
      [Zbinop (x64_sh sh, (Z64, Zrm_r (reg r1, total_num2Zreg r2)))]
  | Inst (Arith (Div _ _ _)) => []
  | Inst (Arith (LongMul _ _ _ r)) => [Zmul (Z64, reg r)]
  | Inst (Arith (LongDiv _ _ _ _ r)) => [Zdiv (Z64, reg r)]
  | Inst (Arith (AddCarry r1 r2 r3 r4)) =>
      [Zbinop (Zcmp, (Z64, Zrm_i (reg r4, n2w 1)));
       Zcmc;
       Zbinop (Zadc, (Z64, Zrm_r (reg r1, total_num2Zreg r3)));
       Zmov (Z_ALWAYS, (Z32, Zrm_i (reg r4, n2w 0)));
       Zset (Z_B, (true, reg r4))]
  | Inst (Arith (AddOverflow r1 _ r2 r3)) =>
      [Zbinop (Zadd, (Z64, Zrm_r (reg r1, total_num2Zreg r2)));
       Zmov (Z_ALWAYS, (Z32, Zrm_i (reg r3, n2w 0)));
       Zset (Z_O, (true, reg r3))]
  | Inst (Arith (SubOverflow r1 _ r2 r3)) =>
      [Zbinop (Zsub, (Z64, Zrm_r (reg r1, total_num2Zreg r2)));
       Zmov (Z_ALWAYS, (Z32, Zrm_i (reg r3, n2w 0)));
       Zset (Z_O, (true, reg r3))]
  | Inst (Mem Load r1 (Addr r2 a)) => [Zmov (Z_ALWAYS, (Z64, ld r1 r2 a))]
  | Inst (Mem Load32 r1 (Addr r2 a)) => [Zmov (Z_ALWAYS, (Z32, ld r1 r2 a))]
  | Inst (Mem Load16 r1 (Addr r2 a)) => [Zmovzx (Z16, (ld r1 r2 a, Z64))]
  | Inst (Mem Load8 r1 (Addr r2 a)) => [Zmovzx (Z8 true, (ld r1 r2 a, Z64))]
  | Inst (Mem Store r1 (Addr r2 a)) => [Zmov (Z_ALWAYS, (Z64, st r1 r2 a))]
  | Inst (Mem Store32 r1 (Addr r2 a)) => [Zmov (Z_ALWAYS, (Z32, st r1 r2 a))]
  | Inst (Mem Store16 r1 (Addr r2 a)) => [Zmov (Z_ALWAYS, (Z16, st r1 r2 a))]
  | Inst (Mem Store8 r1 (Addr r2 a)) =>
      [Zmov (Z_ALWAYS, (Z8 (3 <? r1)%N, st r1 r2 a))]
  | Inst (FP (FPLess n d1 d2)) =>
      [SSE (COMISD (n2w d1, xr d2));
       Zmov (Z_ALWAYS, (Z32, Zrm_i (reg n, n2w 0)));
       Zjcc (Z_P, n2w 4);
       Zset (Z_B, (true, reg n))]
  | Inst (FP (FPLessEqual n d1 d2)) =>
      [SSE (COMISD (n2w d1, xr d2));
       Zmov (Z_ALWAYS, (Z32, Zrm_i (reg n, n2w 0)));
       Zjcc (Z_P, n2w 4);
       Zset (Z_NA, (true, reg n))]
  | Inst (FP (FPEqual n d1 d2)) =>
      [SSE (COMISD (n2w d1, xr d2));
       Zmov (Z_ALWAYS, (Z32, Zrm_i (reg n, n2w 0)));
       Zjcc (Z_P, n2w 4);
       Zset (Z_E, (true, reg n))]
  | Inst (FP (FPMov d1 d2)) => [SSE (MOVSD (xr d1, xr d2))]
  | Inst (FP (FPAbs d1 d2)) =>
      [SSE (PCMPEQQ (n2w d1, xr d1));
       SSE (PSRLQ_imm (n2w d1, n2w 1));
       SSE (logic_PD (sse_and, (n2w d1, xr d2)))]
  | Inst (FP (FPNeg d1 d2)) =>
      [SSE (PCMPEQQ (n2w d1, xr d1));
       SSE (PSLLQ_imm (n2w d1, n2w 63));
       SSE (logic_PD (sse_xor, (n2w d1, xr d2)))]
  | Inst (FP (FPSqrt d1 d2)) => [SSE (SQRTSD (n2w d1, xr d2))]
  | Inst (FP (FPAdd d1 _ d2)) => [SSE (bin_SD (sse_add, (n2w d1, xr d2)))]
  | Inst (FP (FPSub d1 _ d2)) => [SSE (bin_SD (sse_sub, (n2w d1, xr d2)))]
  | Inst (FP (FPMul d1 _ d2)) => [SSE (bin_SD (sse_mul, (n2w d1, xr d2)))]
  | Inst (FP (FPDiv d1 _ d2)) => [SSE (bin_SD (sse_div, (n2w d1, xr d2)))]
  | Inst (FP (FPFma _ _ _)) => [Znop 1]
  | Inst (FP (FPMovToReg r1 r2 d)) =>
      [SSE (MOV_D_Q (false, (true, (n2w d, reg r1))))]
  | Inst (FP (FPMovFromReg d r1 r2)) =>
      [SSE (MOV_D_Q (true, (true, (n2w d, reg r1))))]
  | Inst (FP (FPToInt d1 d2)) =>
      [SSE (CVTPD2DQ (false, (n2w d1, xr d2)));
       SSE (PSLLDQ (n2w d1, n2w 12));
       SSE (PSRLDQ (n2w d1, n2w 12))]
  | Inst (FP (FPFromInt d1 d2)) => [SSE (CVTDQ2PD (n2w d1, xr d2))]
  | Jump a => [Zjcc (Z_ALWAYS, a - n2w 5)]
  | JumpCmp cmp r1 (Reg r2) a =>
      [Zbinop (if asmSem.is_test cmp then Ztest else Zcmp,
               (Z64, Zrm_r (reg r1, total_num2Zreg r2)));
       Zjcc (x64_cmp cmp, a - n2w 9)]
  | JumpCmp cmp r (Imm i) a =>
      let width :=
        if (negb (asmSem.is_test cmp) && (n2w 0xFFFFFFFFFFFFFF80 <= i)%w &&
            (i <= n2w 0x7F)%w)%bool then
          n2w 10
        else if (r =? 0)%N then
          n2w 12
        else
          n2w 13 in
      [Zbinop (if asmSem.is_test cmp then Ztest else Zcmp, (Z64, Zrm_i (reg r, i)));
       Zjcc (x64_cmp cmp, a - width)]
  | Call _ => []
  | JumpReg r => [Zjmp (reg r)]
  | Loc r i =>
      [Zlea (Z64, Zr_rm (total_num2Zreg r, Zm (None, (ZripBase, i - n2w 7))))]
  end.

(** Avoid the model's [encode] when encoding jcc because it can produce short
    jumps. *)
(*! HOL "cakeml/compiler/encoders/x64/x64_targetScript.sml" "x64_encode_def" *)
Definition x64_encode (i : instruction) : list word8 :=
  match i with
  | Zjcc (cond, imm) =>
      if bool_decide (cond = Z_ALWAYS) then
        n2w 0xE9 :: e_imm32 imm
      else if bool_decide (cond = Z_P) then (* short branch for floating-point compares *)
        x64.encode (Zjcc (cond, imm))
      else
        [n2w 0x0F; n2w 0x80 || n2w (Zcond2num cond)] ++ e_imm32 imm
  | i => x64.encode i
  end.

(** HOL marks [x64_dec_fail_def] [nocompute]. *)
(*! HOL "cakeml/compiler/encoders/x64/x64_targetScript.sml" "x64_dec_fail_def" *)
Definition x64_dec_fail : list word8 := [n2w 0].

(*! HOL "cakeml/compiler/encoders/x64/x64_targetScript.sml" "x64_enc_def" *)
Definition x64_enc (i : asm 64) : list word8 :=
  match LIST_BIND (x64_ast i) x64_encode with
  | [] => x64_dec_fail
  | l => l
  end.

(** ** Configuration for x86-64 *)

(*! HOL "cakeml/compiler/encoders/x64/x64_targetScript.sml" "min32" *)
Definition min32 : word64 := sw2sw (INT_MINw : word32).

(*! HOL "cakeml/compiler/encoders/x64/x64_targetScript.sml" "max32" *)
Definition max32 : word64 := sw2sw (INT_MAXw : word32).

(*! HOL "cakeml/compiler/encoders/x64/x64_targetScript.sml" "x64_config_def" *)
Definition x64_config : asm_config 64 := {|
  ISA := x86_64;
  encode := x64_enc;
  reg_count := 16;
  fp_reg_count := 8;
  avoid_regs := [4; 5];
  link_reg := None;
  two_reg_arith := true;
  big_endian := false;
  code_alignment := 0;
  valid_imm := fun b i => ((min32 <= i)%w && (i <= max32)%w)%bool;
  addr_offset := (min32, max32);
  hw_offset := (min32, max32);
  byte_offset := (min32, max32);
  jump_offset := (min32 + n2w 13, max32 + n2w 5);
  cjump_offset := (min32 + n2w 13, max32 + n2w 5);
  loc_offset := (min32 + n2w 7, max32 + n2w 7)
|}.

(*! HOL "cakeml/compiler/encoders/x64/x64_targetScript.sml" "x64_proj_def" *)
Definition x64_proj (d : word64 -> Prop) (s : x64_state) :
    word64 * ((Zreg -> word64) * ((word3 -> word 128) * ((word64 * word8 -> Prop) *
    ((Zeflags -> option bool) * (MXCSR * exception))))) :=
  (x64_state_RIP s, (x64_state_REG s, (x64_state_XMM_REG s,
   (set_sep.fun2set (x64_state_MEM s, d), (x64_state_EFLAGS s,
   (x64_state_MXCSR s, x64_state_exception s)))))).

(*! HOL "cakeml/compiler/encoders/x64/x64_targetScript.sml" "x64_target_def" *)
Definition x64_target :=
  asmProps.mk_target
    x64_config
    x64_next
    x64_state_RIP
    (fun s => x64_state_REG s ∘ num2Zreg)
    (fun s n => (63 >< 0) (x64_state_XMM_REG s (n2w n)))
    x64_state_MEM
    x64_ok
    x64_proj.
