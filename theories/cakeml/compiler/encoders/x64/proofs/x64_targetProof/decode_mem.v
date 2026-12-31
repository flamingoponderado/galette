(** * [x64_targetProof], part 1b: decoding loads and stores (Galette-only)

    As [decode.v], for the memory operands [base + displacement].  The
    displacement is absent, 8-bit or 32-bit. *)

From Galette Require Import Base.
From Galette.HOL.src.num.theories Require Import arithmetic.
From Galette.HOL.src.n_bit Require Import words.
From Galette.HOL.src.list.src Require Import list.
From Galette.cakeml.compiler.encoders.asm Require Import encoderLib.
From Galette.HOL.examples.l3_machine_code.x64.model Require Import x64.
From Galette.cakeml.compiler.encoders.x64 Require Import x64_target.
From Galette.cakeml.compiler.encoders.x64.proofs.x64_targetProof Require Import decode.
Open Scope N_scope.

Lemma ra_ld64 a b w : a < 16 -> b < 16 -> in32 w ->
  runs_as (x64_encode (Zmov (Z_ALWAYS, (Z64, Zr_rm (rg a, ma b w))))) (Zmov (Z_ALWAYS, (Z64, Zr_rm (rg a, ma b w)))).
Proof. intros H1 H2 Hw. all_of H1; all_of H2; ra_mem w Hw. Qed.

Lemma ra_ld32 a b w : a < 16 -> b < 16 -> in32 w ->
  runs_as (x64_encode (Zmov (Z_ALWAYS, (Z32, Zr_rm (rg a, ma b w))))) (Zmov (Z_ALWAYS, (Z32, Zr_rm (rg a, ma b w)))).
Proof. intros H1 H2 Hw. all_of H1; all_of H2; ra_mem w Hw. Qed.

Lemma ra_ld16 a b w : a < 16 -> b < 16 -> in32 w ->
  runs_as (x64_encode (Zmovzx (Z16, (Zr_rm (rg a, ma b w), Z64)))) (Zmovzx (Z16, (Zr_rm (rg a, ma b w), Z64))).
Proof. intros H1 H2 Hw. all_of H1; all_of H2; ra_mem w Hw. Qed.

Lemma ra_ld8 a b w : a < 16 -> b < 16 -> in32 w ->
  runs_as (x64_encode (Zmovzx (Z8 true, (Zr_rm (rg a, ma b w), Z64)))) (Zmovzx (Z8 true, (Zr_rm (rg a, ma b w), Z64))).
Proof. intros H1 H2 Hw. all_of H1; all_of H2; ra_mem w Hw. Qed.
