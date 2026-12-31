(** * [x64_targetProof], part 1d: decoding SSE instructions (Galette-only) *)

From Galette Require Import Base.
From Galette.HOL.src.num.theories Require Import arithmetic.
From Galette.HOL.src.n_bit Require Import words.
From Galette.HOL.src.list.src Require Import list.
From Galette.cakeml.compiler.encoders.asm Require Import encoderLib.
From Galette.HOL.examples.l3_machine_code.x64.model Require Import x64.
From Galette.cakeml.compiler.encoders.x64 Require Import x64_target.
From Galette.cakeml.compiler.encoders.x64.proofs.x64_targetProof Require Import decode.
Open Scope N_scope.

Lemma ra_comisd a b : a < 8 -> b < 8 -> runs_as (x64_encode (SSE (COMISD (n2w a, xr b)))) (SSE (COMISD (n2w a, xr b))).
Proof. intros H1 H2. all_of H1; all_of H2; ra_conc. Qed.

Lemma ra_movsd a b : a < 8 -> b < 8 -> runs_as (x64_encode (SSE (MOVSD (xr a, xr b)))) (SSE (MOVSD (xr a, xr b))).
Proof. intros H1 H2. all_of H1; all_of H2; ra_conc. Qed.

Lemma ra_pcmpeqq a b : a < 8 -> b < 8 -> runs_as (x64_encode (SSE (PCMPEQQ (n2w a, xr b)))) (SSE (PCMPEQQ (n2w a, xr b))).
Proof. intros H1 H2. all_of H1; all_of H2; ra_conc. Qed.

Lemma ra_and a b : a < 8 -> b < 8 -> runs_as (x64_encode (SSE (logic_PD (sse_and, (n2w a, xr b))))) (SSE (logic_PD (sse_and, (n2w a, xr b)))).
Proof. intros H1 H2. all_of H1; all_of H2; ra_conc. Qed.

Lemma ra_xor a b : a < 8 -> b < 8 -> runs_as (x64_encode (SSE (logic_PD (sse_xor, (n2w a, xr b))))) (SSE (logic_PD (sse_xor, (n2w a, xr b)))).
Proof. intros H1 H2. all_of H1; all_of H2; ra_conc. Qed.

Lemma ra_sqrt a b : a < 8 -> b < 8 -> runs_as (x64_encode (SSE (SQRTSD (n2w a, xr b)))) (SSE (SQRTSD (n2w a, xr b))).
Proof. intros H1 H2. all_of H1; all_of H2; ra_conc. Qed.

Lemma ra_add a b : a < 8 -> b < 8 -> runs_as (x64_encode (SSE (bin_SD (sse_add, (n2w a, xr b))))) (SSE (bin_SD (sse_add, (n2w a, xr b)))).
Proof. intros H1 H2. all_of H1; all_of H2; ra_conc. Qed.

Lemma ra_sub a b : a < 8 -> b < 8 -> runs_as (x64_encode (SSE (bin_SD (sse_sub, (n2w a, xr b))))) (SSE (bin_SD (sse_sub, (n2w a, xr b)))).
Proof. intros H1 H2. all_of H1; all_of H2; ra_conc. Qed.

Lemma ra_mul a b : a < 8 -> b < 8 -> runs_as (x64_encode (SSE (bin_SD (sse_mul, (n2w a, xr b))))) (SSE (bin_SD (sse_mul, (n2w a, xr b)))).
Proof. intros H1 H2. all_of H1; all_of H2; ra_conc. Qed.

Lemma ra_div a b : a < 8 -> b < 8 -> runs_as (x64_encode (SSE (bin_SD (sse_div, (n2w a, xr b))))) (SSE (bin_SD (sse_div, (n2w a, xr b)))).
Proof. intros H1 H2. all_of H1; all_of H2; ra_conc. Qed.

Lemma ra_toint a b : a < 8 -> b < 8 -> runs_as (x64_encode (SSE (CVTPD2DQ (false, (n2w a, xr b))))) (SSE (CVTPD2DQ (false, (n2w a, xr b)))).
Proof. intros H1 H2. all_of H1; all_of H2; ra_conc. Qed.

Lemma ra_fromint a b : a < 8 -> b < 8 -> runs_as (x64_encode (SSE (CVTDQ2PD (n2w a, xr b)))) (SSE (CVTDQ2PD (n2w a, xr b))).
Proof. intros H1 H2. all_of H1; all_of H2; ra_conc. Qed.

Lemma ra_psrlq a : a < 8 -> runs_as (x64_encode (SSE (PSRLQ_imm (n2w a, n2w 1)))) (SSE (PSRLQ_imm (n2w a, n2w 1))).
Proof. intros H1. all_of H1; ra_conc. Qed.

Lemma ra_psllq a : a < 8 -> runs_as (x64_encode (SSE (PSLLQ_imm (n2w a, n2w 63)))) (SSE (PSLLQ_imm (n2w a, n2w 63))).
Proof. intros H1. all_of H1; ra_conc. Qed.

Lemma ra_pslldq a : a < 8 -> runs_as (x64_encode (SSE (PSLLDQ (n2w a, n2w 12)))) (SSE (PSLLDQ (n2w a, n2w 12))).
Proof. intros H1. all_of H1; ra_conc. Qed.

Lemma ra_psrldq a : a < 8 -> runs_as (x64_encode (SSE (PSRLDQ (n2w a, n2w 12)))) (SSE (PSRLDQ (n2w a, n2w 12))).
Proof. intros H1. all_of H1; ra_conc. Qed.

Lemma ra_movq_to a r : a < 8 -> r < 16 -> runs_as (x64_encode (SSE (MOV_D_Q (true, (true, (n2w a, Zr (rg r))))))) (SSE (MOV_D_Q (true, (true, (n2w a, Zr (rg r)))))).
Proof. intros H1 H2. all_of H1; all_of H2; ra_conc. Qed.

Lemma ra_movq_from a r : a < 8 -> r < 16 -> runs_as (x64_encode (SSE (MOV_D_Q (false, (true, (n2w a, Zr (rg r))))))) (SSE (MOV_D_Q (false, (true, (n2w a, Zr (rg r)))))).
Proof. intros H1 H2. all_of H1; all_of H2; ra_conc. Qed.

