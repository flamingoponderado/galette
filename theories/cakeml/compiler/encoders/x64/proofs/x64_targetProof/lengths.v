(** * [x64_targetProof], part 1e: lengths of encodings (Galette-only) *)

From Galette Require Import Base.
From Galette.HOL.src.num.theories Require Import arithmetic.
From Galette.HOL.src.n_bit Require Import words bitstring.
From Galette.HOL.src.n_bit.words Require Import fcp_defs.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.integer Require Import integer_word.
From Galette.HOL.src.list.src Require Import list.
From Galette.HOL.src.combin Require Import combin.
From Galette.HOL.src.coretypes Require Import option.
From Galette.HOL.src.monad.more_monads Require Import state_transformer.
From Galette.cakeml.compiler.encoders.asm Require Import asm asmSem asmProps encoderLib.
From Galette.HOL.examples.l3_machine_code.x64.model Require Import x64.
From Galette.cakeml.compiler.encoders.x64 Require Import x64_target.
From Galette.cakeml.compiler.encoders.x64.proofs.x64_targetProof Require Import decode.
Open Scope N_scope.

Notation len i := (LENGTH (x64_encode i)).
Ltac len_with imm := lz; imm; reflexivity.

Lemma len_lea r w : r < 16 -> in32 w -> len (Zlea (Z64, Zr_rm (rg r, Zm (None, (ZripBase, w))))) = 7.
Proof. intros H Hw. all_of H; len_with ltac:(rewrite (e_imm32_in w Hw)). Qed.

Lemma len_jmp w : in32 w -> len (Zjcc (Z_ALWAYS, w)) = 5.
Proof. intros Hw. len_with ltac:(rewrite (e_imm32_in w Hw)). Qed.

Lemma len_jcc c w : c <> Z_ALWAYS -> c <> Z_P -> in32 w -> len (Zjcc (c, w)) = 6.
Proof. intros H1 H2 Hw. destruct c; try congruence; len_with ltac:(rewrite (e_imm32_in w Hw)). Qed.

Lemma len_cmp_reg r1 r2 : r1 < 16 -> r2 < 16 -> len (Zbinop (Zcmp, (Z64, Zrm_r (Zr (rg r1), rg r2)))) = 3.
Proof. intros H1 H2. all_of H1; all_of H2; reflexivity. Qed.
Lemma len_test_reg r1 r2 : r1 < 16 -> r2 < 16 -> len (Zbinop (Ztest, (Z64, Zrm_r (Zr (rg r1), rg r2)))) = 3.
Proof. intros H1 H2. all_of H1; all_of H2; reflexivity. Qed.

Lemma len_cmp_imm8 r w : r < 16 -> in8 w -> len (Zbinop (Zcmp, (Z64, Zrm_i (Zr (rg r), w)))) = 4.
Proof. intros H Hw. all_of H; len_with ltac:(rewrite (e_imm8_in w Hw)). Qed.
Lemma len_cmp_imm32 r w : r < 16 -> in32 w -> ~ in8 w ->
  len (Zbinop (Zcmp, (Z64, Zrm_i (Zr (rg r), w)))) = if r =? 0 then 6 else 7.
Proof. intros H Hw H8. all_of H; len_with ltac:(rewrite (e_imm8_out w H8), (e_imm32_in w Hw)). Qed.
Lemma len_test_imm r w : r < 16 -> in32 w ->
  len (Zbinop (Ztest, (Z64, Zrm_i (Zr (rg r), w)))) = if r =? 0 then 6 else 7.
Proof. intros H Hw. all_of H; len_with ltac:(rewrite (e_imm32_in w Hw)). Qed.

Lemma len_set c r : r < 16 -> c <> Z_ALWAYS -> len (Zset (c, (true, Zr (rg r)))) = 4.
Proof. intros H Hc. destruct c; try congruence; clear Hc; all_of H; reflexivity. Qed.
