(** * [x64_targetProof], part 1c: decoding stores (Galette-only) *)

From Galette Require Import Base.
From Galette.HOL.src.num.theories Require Import arithmetic.
From Galette.HOL.src.n_bit Require Import words.
From Galette.HOL.src.list.src Require Import list.
From Galette.cakeml.compiler.encoders.asm Require Import encoderLib.
From Galette.HOL.examples.l3_machine_code.x64.model Require Import x64.
From Galette.cakeml.compiler.encoders.x64 Require Import x64_target.
From Galette.cakeml.compiler.encoders.x64.proofs.x64_targetProof Require Import decode.
Open Scope N_scope.

Lemma ra_st64 a b w : a < 16 -> b < 16 -> in32 w ->
  runs_as (x64_encode (Zmov (Z_ALWAYS, (Z64, Zrm_r (ma b w, rg a))))) (Zmov (Z_ALWAYS, (Z64, Zrm_r (ma b w, rg a)))).
Proof. intros H1 H2 Hw. all_of H1; all_of H2; ra_mem w Hw. Qed.

Lemma ra_st32 a b w : a < 16 -> b < 16 -> in32 w ->
  runs_as (x64_encode (Zmov (Z_ALWAYS, (Z32, Zrm_r (ma b w, rg a))))) (Zmov (Z_ALWAYS, (Z32, Zrm_r (ma b w, rg a)))).
Proof. intros H1 H2 Hw. all_of H1; all_of H2; ra_mem w Hw. Qed.

Lemma ra_st16 a b w : a < 16 -> b < 16 -> in32 w ->
  runs_as (x64_encode (Zmov (Z_ALWAYS, (Z16, Zrm_r (ma b w, rg a))))) (Zmov (Z_ALWAYS, (Z16, Zrm_r (ma b w, rg a)))).
Proof. intros H1 H2 Hw. all_of H1; all_of H2; ra_mem w Hw. Qed.

(** The decoder reports a REX prefix that is present because of the base
    register; for the low registers it makes no difference to [Run]. *)
Lemma ra_st8 a b w : a < 16 -> b < 16 -> in32 w ->
  runs_as (x64_encode (Zmov (Z_ALWAYS, (Z8 (3 <? a), Zrm_r (ma b w, rg a))))) (Zmov (Z_ALWAYS, (Z8 (3 <? a), Zrm_r (ma b w, rg a)))).
Proof. intros H1 H2 Hw. all_of H1; all_of H2; ra_mem w Hw. Qed.
