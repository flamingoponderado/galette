(** * [x64_targetProof], part 7: floating point (Galette-only)

    The real-valued IEEE operations are the unspecified stand-ins of
    [machine_ieee.v].  These are distinct opaque constants, so the proofs
    have to match the operation and its operands, as HOL's do. *)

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
From Galette.HOL.src.floating_point Require Import binary_ieee machine_ieee.
From Galette.cakeml.compiler.encoders.asm Require Import asm asmSem asmProps encoderLib.
From Galette.HOL.examples.l3_machine_code.x64.model Require Import x64.
From Galette.cakeml.compiler.encoders.x64 Require Import x64_target.
From Galette.cakeml.compiler.encoders.x64.proofs.x64_targetProof Require Import decode decode_sse lengths sim sem sim_int sim_flags.
Open Scope N_scope.

(** ** Registers *)

Lemma n2w3_inj a b : a < 8 -> b < 8 -> ((n2w a : word3) = n2w b <-> a = b).
Proof.
  intros Ha Hb. split; [|intros ->; reflexivity]. intros E. apply (f_equal w2n) in E.
  rewrite !w2n_n2w in E. change (dimword 3) with 8 in E. rewrite !N.mod_small in E by assumption. exact E.
Qed.

Lemma fps_upd X g a v w : fps_rel X g -> a < 8 -> word_extract 63 0 v = w -> fps_rel (UPDATE (n2w a) v X) (UPDATE a w g).
Proof.
  intros H Ha <- r Hr. unfold UPDATE.
  destruct (decide ((n2w a : word3) = n2w r)) as [E|E]; destruct (decide (a = r)) as [E'|E'].
  - reflexivity.
  - apply n2w3_inj in E; [contradiction|assumption|assumption].
  - exfalso; apply E, n2w3_inj; assumption.
  - apply H, Hr.
Qed.

Lemma UPDATE_other {A B} `{EqDecision A} (a b : A) (v : B) f : a <> b -> UPDATE a v f b = f b.
Proof. unfold UPDATE. destruct (decide (a = b)); [contradiction|reflexivity]. Qed.

(** ** Word facts *)

Notation lo x := (word_extract 63 0 x).

Lemma lo_bfi (v : word64) (x : word 128) : lo (bit_field_insert 63 0 v x) = v.
Proof. wblast. Qed.
Lemma lo_concat (h l : word64) : lo (word_concat h l : word 128) = l.
Proof. wblast. Qed.
Lemma lo_w2w (v : word64) : lo (w2w v : word 128) = v.
Proof. wblast. Qed.

Lemma abs_val (v : word64) :
  word_and (word_lsr (word_2comp (n2w 1)) (w2n (n2w 1 : word8))) v = fp64_abs v.
Proof.
  change (word_2comp (n2w 1) : word64) with (n2w 18446744073709551615 : word64). change (w2n (n2w 1 : word8)) with 1.
  unfold fp64_abs, float_to_fp64, float_abs, fp64_to_float; cbn [float_Sign float_Exponent float_Significand]. wblast.
Qed.
Lemma neg_val (v : word64) :
  word_xor (word_lsl (word_2comp (n2w 1)) (w2n (n2w 63 : word8))) v = fp64_negate v.
Proof.
  change (word_2comp (n2w 1) : word64) with (n2w 18446744073709551615 : word64). change (w2n (n2w 63 : word8)) with 63.
  unfold fp64_negate, float_to_fp64, float_negate, fp64_to_float; cbn [float_Sign float_Exponent float_Significand]. wblast.
Qed.

Lemma toint_val (w1 w2 : word32) (x : word 128) :
  lo (word_lsr (word_lsl (bit_field_insert 63 0 (word_concat w1 w2 : word64) x) 96) 96) = (w2w w2 : word64).
Proof. wblast. Qed.
Lemma fromint_val (x : word 128) : (word_extract 31 0 x : word32) = word_extract 31 0 (lo x : word64).
Proof. wblast. Qed.

(** ** The effect of the SSE instructions *)

(** [process_float_flags]: its loop body, and the rest as a function of the
    result of the loop.  (The nested [let]s must not be unfolded in a goal:
    every stage uses the previous one several times.) *)
Definition pf_step : bool * flags -> flags * (bool * x64_state) -> unit * (flags * (bool * x64_state)) :=
  ltac:(match eval cbv beta delta [process_float_flags] in (process_float_flags [] ARB) with
        | context [FOREACH (_, ?f)] => exact f end).
Definition pf_tail : flags * (bool * x64_state) -> x64_state :=
  ltac:(match eval cbv beta delta [process_float_flags] in (process_float_flags [] ARB) with
        | (let s := _ in @?B s) => exact B end).
Lemma pf_eq l s : process_float_flags l s = pf_tail (snd (FOREACH (l, pf_step) (initial_ieee_flags false, (false, s)))).
Proof. vm_cast_no_check (eq_refl (pf_tail (snd (FOREACH (l, pf_step) (initial_ieee_flags false, (false, s)))))). Qed.

Lemma foreach_flags (f : bool * flags -> flags * (bool * x64_state) -> unit * (flags * (bool * x64_state))) :
  (forall x s0 b, exists s1 b1, forall st, f x (s0, (b, st)) = (tt, (s1, (b1, st)))) ->
  forall l s0 b, exists s1 b1, forall st, snd (FOREACH (l, f) (s0, (b, st))) = (s1, (b1, st)).
Proof.
  intros Hf l; induction l as [|x l IH]; intros s0 b; [exists s0, b; reflexivity|].
  destruct (Hf x s0 b) as (s1 & b1 & E). destruct (IH s1 b1) as (s2 & b2 & E2).
  exists s2, b2. intros st. rewrite (proj2 (FOREACH_def f)). unfold BIND. rewrite E. apply E2.
Qed.

Lemma pf_step_st x s0 b : exists s1 b1, forall st, pf_step x (s0, (b, st)) = (tt, (s1, (b1, st))).
Proof.
  destruct x as [d f']. do 2 eexists. intros st. cbv beta iota zeta delta [pf_step fst snd]. reflexivity.
Qed.

Section Run.
Variables (F : Zeflags -> option bool) (c : MXCSR) (R : Zreg -> word64) (p : word64) (X : word3 -> word 128).
Notation A := (Core F c R p X).

Lemma okc_facts : okc c = true -> MXCSR_FZ c = false /\ MXCSR_PM c = true /\ MXCSR_UM c = true /\ MXCSR_OM c = true /\
  MXCSR_ZM c = true /\ MXCSR_DM c = true /\ MXCSR_IM c = true /\ MXCSR_DAZ c = false /\ MXCSR_RC c = n2w 0.
Proof.
  unfold okc. rewrite !Bool.andb_true_iff, !Bool.negb_true_iff, bool_decide_spec. tauto.
Qed.

Lemma rounding : okc c = true -> forall m, RoundingMode (St m A) = roundTiesToEven.
Proof.
  intros H m. apply okc_facts in H as (_ & _ & _ & _ & _ & _ & _ & _ & H).
  unfold RoundingMode. cbn [St x64_state_MXCSR cM]. rewrite H. reflexivity.
Qed.

(** Masked exceptions only set the sticky flags. *)
Lemma float_flags l : okc c = true ->
  exists c', okc c' = true /\ forall m, process_float_flags l (St m A) = St m (Core F c' R p X).
Proof.
  intros H. pose proof (okc_facts H) as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9).
  destruct (foreach_flags pf_step pf_step_st l (initial_ieee_flags false) false) as (fl & b & E).
  assert (E' : forall m, process_float_flags l (St m A) = pf_tail (fl, (b, St m A))) by (intros m; rewrite pf_eq, E; reflexivity).
  destruct c as [c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16].
  cbn [MXCSR_FZ MXCSR_PM MXCSR_UM MXCSR_OM MXCSR_ZM MXCSR_DM MXCSR_IM MXCSR_DAZ MXCSR_RC] in *; subst.
  destruct fl as [dz inv ov pr ub ua]. clear E H.
  destruct dz, inv, ov, pr, ua, b; (eexists; split; [|intros m; rewrite E'; vm_compute; reflexivity]; reflexivity).
Qed.

Lemma run_comisd a b : exists F', (forall m, Run (SSE (COMISD (n2w a, xr b))) (St m A) = St m (Core F' c R p X)) /\
  let r := fp64_compare (lo (X (n2w a))) (lo (X (n2w b))) in
  F' Z_CF = Some (match r with LT => true | UN => true | _ => false end) /\
  F' Z_PF = Some (match r with UN => true | _ => false end) /\
  F' Z_ZF = Some (match r with EQ => true | UN => true | _ => false end).
Proof.
  unfold Run, dfn'COMISD, xr; cbn [XMM St x64_state_XMM_REG cX]. cbv zeta.
  destruct (fp64_compare _ _); eexists; (split; [intros m; crun; reflexivity|repeat split; reflexivity]).
Qed.

Lemma run_movsd a b : forall m, Run (SSE (MOVSD (xr a, xr b))) (St m A) =
  St m (Core F c R p (UPDATE (n2w a) (bit_field_insert 63 0 (lo (X (n2w b)) : word64) (X (n2w a))) X)).
Proof. reflexivity. Qed.

Lemma run_pcmpeqq a : exists h, forall m, Run (SSE (PCMPEQQ (n2w a, xr a))) (St m A) =
  St m (Core F c R p (UPDATE (n2w a) (word_concat (h : word64) (word_2comp (n2w 1) : word64)) X)).
Proof.
  eexists. intros m. unfold Run, dfn'PCMPEQQ, xr; cbn [XMM St x64_state_XMM_REG cX write'XMM]. cbv zeta.
  rewrite !bdt by reflexivity. reflexivity.
Qed.

Ltac effx := eexists; intros m; lazy beta iota zeta delta [Run dfn'PSRLQ_imm dfn'PSLLQ_imm dfn'logic_PD sse_logic XMM write'XMM xr
  St cF cM cR cP cX x64_state_EFLAGS x64_state_MEM x64_state_MXCSR x64_state_REG x64_state_RIP x64_state_XMM_REG x64_state_exception
  x64_state_XMM_REG_fupd]; reflexivity.

Lemma run_psrlq a i : exists h, forall m, Run (SSE (PSRLQ_imm (n2w a, i))) (St m A) =
  St m (Core F c R p (UPDATE (n2w a) (word_concat (h : word64) (word_lsr (lo (X (n2w a)) : word64) (w2n i))) X)).
Proof. effx. Qed.
Lemma run_psllq a i : exists h, forall m, Run (SSE (PSLLQ_imm (n2w a, i))) (St m A) =
  St m (Core F c R p (UPDATE (n2w a) (word_concat (h : word64) (word_lsl (lo (X (n2w a)) : word64) (w2n i))) X)).
Proof. effx. Qed.

Lemma run_pd_and a b : exists h, forall m, Run (SSE (logic_PD (sse_and, (n2w a, xr b)))) (St m A) =
  St m (Core F c R p (UPDATE (n2w a) (word_concat (h : word64) (word_and (lo (X (n2w a)) : word64) (lo (X (n2w b))))) X)).
Proof. effx. Qed.
Lemma run_pd_xor a b : exists h, forall m, Run (SSE (logic_PD (sse_xor, (n2w a, xr b)))) (St m A) =
  St m (Core F c R p (UPDATE (n2w a) (word_concat (h : word64) (word_xor (lo (X (n2w a)) : word64) (lo (X (n2w b))))) X)).
Proof. effx. Qed.

Lemma run_shl96 a : forall m, Run (SSE (PSLLDQ (n2w a, n2w 12))) (St m A) = St m (Core F c R p (UPDATE (n2w a) (word_lsl (X (n2w a)) 96) X)).
Proof. reflexivity. Qed.
Lemma run_shr96 a : forall m, Run (SSE (PSRLDQ (n2w a, n2w 12))) (St m A) = St m (Core F c R p (UPDATE (n2w a) (word_lsr (X (n2w a)) 96) X)).
Proof. reflexivity. Qed.

Lemma run_toxmm a r : forall m, Run (SSE (MOV_D_Q (true, (true, (n2w a, Zr r))))) (St m A) =
  St m (Core F c R p (UPDATE (n2w a) (w2w (R r)) X)).
Proof. reflexivity. Qed.
Lemma run_fromxmm a r : forall m, Run (SSE (MOV_D_Q (false, (true, (n2w a, Zr r))))) (St m A) =
  St m (Core F c (UPDATE r (lo (X (n2w a))) R) p X).
Proof. reflexivity. Qed.

Definition fpop (o : sse_binop) : word64 -> word64 -> word64 :=
  match o with
  | sse_add => fp64_add roundTiesToEven
  | sse_sub => fp64_sub roundTiesToEven
  | sse_mul => fp64_mul roundTiesToEven
  | sse_div => fp64_div roundTiesToEven
  | _ => fun x _ => x
  end.

Lemma no_flush f a : okc c = true -> forall m, flush_to_zero64 (f, a) (St m A) = (f, a).
Proof. intros H m. apply okc_facts in H as (H & _). unfold flush_to_zero64. cbn [St x64_state_MXCSR cM]. rewrite H. reflexivity. Qed.
Lemma no_daz a : okc c = true -> forall m, denormal_to_zero64 a (St m A) = a.
Proof. intros H m. apply okc_facts in H as (_ & _ & _ & _ & _ & _ & _ & H & _). unfold denormal_to_zero64. cbn [St x64_state_MXCSR cM]. rewrite H. reflexivity. Qed.

Lemma run_bin o a b : okc c = true -> o <> sse_max -> o <> sse_min ->
  exists c' h, okc c' = true /\ forall m, Run (SSE (bin_SD (o, (n2w a, xr b)))) (St m A) =
    St m (Core F c' R p (UPDATE (n2w a) (bit_field_insert 63 0 (fpop o (lo (X (n2w a))) (lo (X (n2w b)))) h) X)).
Proof.
  intros Hc H1 H2.
  assert (exists fl, forall m, sse_binop64 (o, (lo (X (n2w a)), lo (X (n2w b)))) (St m A) = (fl, fpop o (lo (X (n2w a))) (lo (X (n2w b))))) as (fl & E).
  { destruct o; try congruence; eexists; intros m; unfold sse_binop64; cbv zeta; rewrite !no_daz, rounding by exact Hc;
      match goal with |- context [flush_to_zero64 ?x _] => rewrite (surjective_pairing x) end;
      rewrite no_flush by exact Hc; reflexivity. }
  destruct (float_flags [fl] Hc) as (c' & Hc' & E2).
  exists c', (X (n2w a)). split; [exact Hc'|]. intros m.
  unfold Run, dfn'bin_SD, xr; cbn [XMM]. cbn [St x64_state_XMM_REG cX]. fold (St m A). cbv zeta.
  rewrite E, E2. reflexivity.
Qed.

Lemma run_sqrt a b : okc c = true ->
  exists c' h, okc c' = true /\ forall m, Run (SSE (SQRTSD (n2w a, xr b))) (St m A) =
    St m (Core F c' R p (UPDATE (n2w a) (bit_field_insert 63 0 (fp64_sqrt roundTiesToEven (lo (X (n2w b)))) h) X)).
Proof.
  intros Hc.
  assert (exists fl, forall m, sse_sqrt64 (lo (X (n2w b))) (St m A) = (fl, fp64_sqrt roundTiesToEven (lo (X (n2w b))))) as (fl & E).
  { eexists. intros m. unfold sse_sqrt64. rewrite no_daz, rounding by exact Hc.
    rewrite (surjective_pairing (fp64_sqrt_with_flags _ _)). reflexivity. }
  destruct (float_flags [fl] Hc) as (c' & Hc' & E2).
  exists c', (X (n2w a)). split; [exact Hc'|]. intros m.
  unfold Run, dfn'SQRTSD, xr; cbn [XMM]. cbn [St x64_state_XMM_REG cX]. fold (St m A). cbv zeta.
  rewrite E, E2. reflexivity.
Qed.

Lemma sse_to_int_ok (v : word64) i : fp64_to_int roundTiesToEven v = Some i -> w2i (i2w i : word32) = i ->
  exists fl, sse_to_int64 (Nw := 32) (roundTiesToEven, v) = (fl, i2w i).
Proof.
  intros H Hi. unfold sse_to_int64. rewrite H.
  pose proof (w2i_bounds (i2w i : word32)) as Hb. rewrite Hi in Hb.
  change (INT_MIN 32) with (-2147483648)%Z in Hb. change (INT_MAX 32) with 2147483647%Z in Hb.
  match goal with |- context [if ?t then _ else _] => replace t with true end; [eexists; reflexivity|].
  symmetry. apply Bool.andb_true_iff. split; apply Z.leb_le.
  - match goal with |- (?x <= _)%Z => change x with (-2147483648)%Z end. lia.
  - match goal with |- (_ <= ?x)%Z => change x with 2147483647%Z end. lia.
Qed.

Lemma run_toint a b i : okc c = true -> fp64_to_int roundTiesToEven (lo (X (n2w b))) = Some i -> w2i (i2w i : word32) = i ->
  exists c' h (w1 : word32), okc c' = true /\ forall m, Run (SSE (CVTPD2DQ (false, (n2w a, xr b)))) (St m A) =
    St m (Core F c' R p (UPDATE (n2w a) (bit_field_insert 63 0 (word_concat w1 (i2w i : word32) : word64) h) X)).
Proof.
  intros Hc H Hi. destruct (sse_to_int_ok _ _ H Hi) as (f2 & E2).
  destruct (sse_to_int64 (Nw := 32) (roundTiesToEven, word_extract 127 64 (X (n2w b)))) as [f1 w1] eqn:E1.
  destruct (float_flags [(false, f1); (false, f2)] Hc) as (c' & Hc' & E3).
  exists c', (X (n2w a)), w1. split; [exact Hc'|]. intros m.
  unfold Run, dfn'CVTPD2DQ, xr; cbn [XMM]. cbn [St x64_state_XMM_REG cX]. fold (St m A). cbv zeta.
  rewrite rounding by exact Hc. rewrite E1, E2, E3. reflexivity.
Qed.

Lemma run_fromint a b : okc c = true -> exists h : word64, forall m, Run (SSE (CVTDQ2PD (n2w a, xr b))) (St m A) =
    St m (Core F c R p (UPDATE (n2w a) (word_concat h (int_to_fp64 roundTiesToEven (w2i (word_extract 31 0 (X (n2w b)) : word32)))) X)).
Proof.
  intros Hc. eexists. intros m.
  unfold Run, dfn'CVTDQ2PD, xr; cbn [XMM]. cbn [St x64_state_XMM_REG cX]. fold (St m A). cbv zeta.
  rewrite rounding by exact Hc. reflexivity.
Qed.

End Run.

(** ** Moves *)

Ltac get_X VX s1 ms Hx := assert (VX : forall d, d < 8 -> lo (cX (core_of ms) (n2w d)) = fp_regs s1 d) by exact Hx.

Lemma sim_fpmov s1 s2 ms a b : asm_step x64_config s1 (Inst (FP (FPMov a b))) s2 -> target_state_rel x64_target s1 ms ->
  enc_goal s1 (Inst (FP (FPMov a b))) s2 ms.
Proof.
  start Hs Hr; split_ok; get_X VX s1 ms Hx.
  eapply (sim_all_of s1 _ s2 ms [SSE (MOVSD (xr a, xr b))]); [exact Hs|exact Hr|reflexivity|rewrite <- Hasm; reflexivity| |].
  - apply exec1; [apply ra_movsd; assumption|exact Hc|intros m; apply run_movsd].
  - intros El. rewrite <- Hasm, El, codes1. unfold QA_of; asm_unfold; cbn [cM cP cR cX]. rewrite Hpc.
    split; [exact Hc|split; [reflexivity|split; [exact Hg|]]].
    apply fps_upd; [exact Hx|assumption|]. rewrite lo_bfi. apply VX; assumption.
Qed.

(** Two-operand arithmetic. *)
Lemma sim_fpbin s1 s2 ms o a b (i : asm.asm 64) :
  x64_ast i = [SSE (bin_SD (o, (n2w a, xr b)))] -> o <> sse_max -> o <> sse_min -> a < 8 -> b < 8 ->
  runs_as (x64_encode (SSE (bin_SD (o, (n2w a, xr b))))) (SSE (bin_SD (o, (n2w a, xr b)))) ->
  asm_step x64_config s1 i s2 -> target_state_rel x64_target s1 ms ->
  s2 = upd_pc (word_add (pc s1) (n2w (LENGTH (x64_enc i)))) (upd_fp_reg a (fpop o (fp_regs s1 a) (fp_regs s1 b)) s1) ->
  enc_goal s1 i s2 ms.
Proof.
  intros Ha H1 H2 Ha8 Hb8 Hra Hs Hr E.
  destruct (hyp_facts _ _ _ _ Hs Hr) as (_ & _ & _ & _ & (Hc & Hpc & Hg & Hx) & _ & _). get_X VX s1 ms Hx.
  match goal with H : x64_ast _ = [?j] |- _ =>
    destruct (run_bin (cF (core_of ms)) (cM (core_of ms)) (cR (core_of ms))
      (word_add (cP (core_of ms)) (n2w (LENGTH (x64_encode j)))) (cX (core_of ms)) o a b Hc H1 H2) as (c' & h & Hc' & E') end.
  eapply (sim_all_of s1 _ s2 ms); [exact Hs|exact Hr|exact Ha|rewrite E; reflexivity| |].
  - apply exec1; [exact Hra|exact Hc'|exact E'].
  - intros El. rewrite E, El, codes1. unfold QA_of; asm_unfold; cbn [cM cP cR cX]. rewrite Hpc.
    split; [exact Hc'|split; [reflexivity|split; [exact Hg|]]].
    apply fps_upd; [exact Hx|assumption|]. rewrite lo_bfi, !VX by assumption. reflexivity.
Qed.

Lemma sim_fpsqrt s1 s2 ms a b : asm_step x64_config s1 (Inst (FP (FPSqrt a b))) s2 -> target_state_rel x64_target s1 ms ->
  enc_goal s1 (Inst (FP (FPSqrt a b))) s2 ms.
Proof.
  start Hs Hr; split_ok; get_X VX s1 ms Hx.
  destruct (run_sqrt (cF (core_of ms)) (cM (core_of ms)) (cR (core_of ms))
      (word_add (cP (core_of ms)) (n2w (LENGTH (x64_encode (SSE (SQRTSD (n2w a, xr b))))))) (cX (core_of ms)) a b Hc) as (c' & h & Hc' & E').
  eapply (sim_all_of s1 _ s2 ms [SSE (SQRTSD (n2w a, xr b))]); [exact Hs|exact Hr|reflexivity|rewrite <- Hasm; reflexivity| |].
  - apply exec1; [apply ra_sqrt; assumption|exact Hc'|exact E'].
  - intros El. rewrite <- Hasm, El, codes1. unfold QA_of; asm_unfold; cbn [cM cP cR cX]. rewrite Hpc.
    split; [exact Hc'|split; [reflexivity|split; [exact Hg|]]].
    apply fps_upd; [exact Hx|assumption|]. rewrite lo_bfi, VX by assumption. reflexivity.
Qed.

Lemma sim_fptoreg s1 s2 ms r1 r2 d : asm_step x64_config s1 (Inst (FP (FPMovToReg r1 r2 d))) s2 -> target_state_rel x64_target s1 ms ->
  enc_goal s1 (Inst (FP (FPMovToReg r1 r2 d))) s2 ms.
Proof.
  start Hs Hr; split_ok; get_X VX s1 ms Hx.
  assert (E2 : s2 = upd_pc (word_add (pc s1) (n2w (LENGTH (x64_enc (Inst (FP (FPMovToReg r1 r2 d))))))) (upd_reg r1 (fp_regs s1 d) s1)).
  { rewrite <- Hasm. cbn [asmSem.asm inst fp_upd]. change (dimindex 64 =? 64) with true. cbv beta iota. rewrite w2w_id. reflexivity. }
  eapply (sim_all_of s1 _ s2 ms [SSE (MOV_D_Q (false, (true, (n2w d, reg r1))))]); [exact Hs|exact Hr|reflexivity|rewrite E2; reflexivity| |].
  - apply exec1; [apply ra_movq_from; assumption|exact Hc|intros m; apply run_fromxmm].
  - intros El. rewrite E2, El, codes1. unfold QA_of; asm_unfold; cbn [cM cP cR cX]. rewrite Hpc.
    split; [exact Hc|split; [reflexivity|split; [|exact Hx]]].
    apply regs_upd; [exact Hg|assumption|]. apply VX; assumption.
Qed.

Lemma sim_fpfromreg s1 s2 ms d r1 r2 : asm_step x64_config s1 (Inst (FP (FPMovFromReg d r1 r2))) s2 -> target_state_rel x64_target s1 ms ->
  enc_goal s1 (Inst (FP (FPMovFromReg d r1 r2))) s2 ms.
Proof.
  start Hs Hr; split_ok. get_V V s1 ms Hg.
  assert (E2 : s2 = upd_pc (word_add (pc s1) (n2w (LENGTH (x64_enc (Inst (FP (FPMovFromReg d r1 r2))))))) (upd_fp_reg d (regs s1 r1) s1)).
  { rewrite <- Hasm. cbn [asmSem.asm inst fp_upd]. change (dimindex 64 =? 64) with true. cbv beta iota. rewrite w2w_id. reflexivity. }
  eapply (sim_all_of s1 _ s2 ms [SSE (MOV_D_Q (true, (true, (n2w d, reg r1))))]); [exact Hs|exact Hr|reflexivity|rewrite E2; reflexivity| |].
  - apply exec1; [apply ra_movq_to; assumption|exact Hc|intros m; apply run_toxmm].
  - intros El. rewrite E2, El, codes1. unfold QA_of; asm_unfold; cbn [cM cP cR cX]. rewrite Hpc.
    split; [exact Hc|split; [reflexivity|split; [exact Hg|]]].
    apply fps_upd; [exact Hx|assumption|]. rewrite lo_w2w. apply V; assumption.
Qed.

Lemma sim_fpfromint s1 s2 ms a b : asm_step x64_config s1 (Inst (FP (FPFromInt a b))) s2 -> target_state_rel x64_target s1 ms ->
  enc_goal s1 (Inst (FP (FPFromInt a b))) s2 ms.
Proof.
  start Hs Hr; split_ok; get_X VX s1 ms Hx.
  assert (E2 : s2 = upd_pc (word_add (pc s1) (n2w (LENGTH (x64_enc (Inst (FP (FPFromInt a b)))))))
    (upd_fp_reg a (int_to_fp64 roundTiesToEven (w2i (word_extract 31 0 (fp_regs s1 b) : word32))) s1)).
  { rewrite <- Hasm. reflexivity. }
  destruct (run_fromint (cF (core_of ms)) (cM (core_of ms)) (cR (core_of ms))
      (word_add (cP (core_of ms)) (n2w (LENGTH (x64_encode (SSE (CVTDQ2PD (n2w a, xr b))))))) (cX (core_of ms)) a b Hc) as (h & E').
  eapply (sim_all_of s1 _ s2 ms [SSE (CVTDQ2PD (n2w a, xr b))]); [exact Hs|exact Hr|reflexivity|rewrite E2; reflexivity| |].
  - apply exec1; [apply ra_fromint; assumption|exact Hc|exact E'].
  - intros El. rewrite E2, El, codes1. unfold QA_of; asm_unfold; cbn [cM cP cR cX]. rewrite Hpc.
    split; [exact Hc|split; [reflexivity|split; [exact Hg|]]].
    apply fps_upd; [exact Hx|assumption|]. rewrite lo_concat, fromint_val, VX by assumption. reflexivity.
Qed.

(** ** Sequences on one register *)

Ltac cds := rewrite !codes_cons; change (codes []) with (@nil word8); rewrite app_nil_r.

Definition sign_l (neg : bool) a b : list instruction :=
  if neg then [SSE (PCMPEQQ (n2w a, xr a)); SSE (PSLLQ_imm (n2w a, n2w 63)); SSE (logic_PD (sse_xor, (n2w a, xr b)))]
  else [SSE (PCMPEQQ (n2w a, xr a)); SSE (PSRLQ_imm (n2w a, n2w 1)); SSE (logic_PD (sse_and, (n2w a, xr b)))].

Lemma exec_sign neg F c R p X a b : a < 8 -> b < 8 -> a <> b -> okc c = true ->
  exists h : word64, exec (Core F c R p X) (sign_l neg a b)
    (Core F c R (word_add p (n2w (LENGTH (codes (sign_l neg a b)))))
      (UPDATE (n2w a) (word_concat h ((if neg then fp64_negate else fp64_abs) (lo (X (n2w b))))) X)).
Proof.
  intros Ha Hb Hab Hc.
  assert (Hne : (n2w a : word3) <> n2w b) by (intros E; apply n2w3_inj in E; [contradiction|assumption|assumption]).
  destruct neg; unfold sign_l.
  - set (j1 := SSE (PCMPEQQ (n2w a, xr a))). set (j2 := SSE (PSLLQ_imm (n2w a, n2w 63))). set (j3 := SSE (logic_PD (sse_xor, (n2w a, xr b)))).
    destruct (run_pcmpeqq F c R (word_add p (n2w (LENGTH (x64_encode j1)))) X a) as (h1 & E1).
    destruct (run_psllq F c R (word_add (word_add p (n2w (LENGTH (x64_encode j1)))) (n2w (LENGTH (x64_encode j2)))) (UPDATE (n2w a) (word_concat h1 (word_2comp (n2w 1) : word64)) X) a (n2w 63)) as (h2 & E2).
    rewrite UPDATE_same, UPDATE_shadow, lo_concat in E2.
    destruct (run_pd_xor F c R (word_add (word_add (word_add p (n2w (LENGTH (x64_encode j1)))) (n2w (LENGTH (x64_encode j2)))) (n2w (LENGTH (x64_encode j3))))
      (UPDATE (n2w a) (word_concat h2 (word_lsl (word_2comp (n2w 1)) (w2n (n2w 63 : word8)) : word64)) X) a b) as (h3 & E3).
    rewrite UPDATE_same, UPDATE_shadow, UPDATE_other, lo_concat, neg_val in E3 by exact Hne.
    exists h3. cds; rewrite !LENGTH_app, <- !add_n2w_add.
    eapply execS; [apply ra_pcmpeqq; assumption| | |exact E1|]; [exact Hc|reflexivity|].
    eapply execS; [apply ra_psllq; assumption| | |exact E2|]; [exact Hc|reflexivity|].
    apply exec1; [apply ra_xor; assumption|exact Hc|exact E3].
  - set (j1 := SSE (PCMPEQQ (n2w a, xr a))). set (j2 := SSE (PSRLQ_imm (n2w a, n2w 1))). set (j3 := SSE (logic_PD (sse_and, (n2w a, xr b)))).
    destruct (run_pcmpeqq F c R (word_add p (n2w (LENGTH (x64_encode j1)))) X a) as (h1 & E1).
    destruct (run_psrlq F c R (word_add (word_add p (n2w (LENGTH (x64_encode j1)))) (n2w (LENGTH (x64_encode j2)))) (UPDATE (n2w a) (word_concat h1 (word_2comp (n2w 1) : word64)) X) a (n2w 1)) as (h2 & E2).
    rewrite UPDATE_same, UPDATE_shadow, lo_concat in E2.
    destruct (run_pd_and F c R (word_add (word_add (word_add p (n2w (LENGTH (x64_encode j1)))) (n2w (LENGTH (x64_encode j2)))) (n2w (LENGTH (x64_encode j3))))
      (UPDATE (n2w a) (word_concat h2 (word_lsr (word_2comp (n2w 1)) (w2n (n2w 1 : word8)) : word64)) X) a b) as (h3 & E3).
    rewrite UPDATE_same, UPDATE_shadow, UPDATE_other, lo_concat, abs_val in E3 by exact Hne.
    exists h3. cds; rewrite !LENGTH_app, <- !add_n2w_add.
    eapply execS; [apply ra_pcmpeqq; assumption| | |exact E1|]; [exact Hc|reflexivity|].
    eapply execS; [apply ra_psrlq; assumption| | |exact E2|]; [exact Hc|reflexivity|].
    apply exec1; [apply ra_and; assumption|exact Hc|exact E3].
Qed.

Lemma sim_fpsign s1 s2 ms a b (neg : bool) (i : asm.asm 64) :
  x64_ast i = sign_l neg a b -> asm_ok i x64_config = asm_ok (Inst (FP (FPNeg a b))) x64_config ->
  (forall pc', asmSem.asm i pc' s1 =
    upd_pc pc' (upd_fp_reg a ((if neg then fp64_negate else fp64_abs) (fp_regs s1 b)) s1)) ->
  asm_step x64_config s1 i s2 -> target_state_rel x64_target s1 ms -> enc_goal s1 i s2 ms.
Proof.
  intros Ea Ek Ei Hs Hr.
  destruct (hyp_facts _ _ _ _ Hs Hr) as (_ & Hasm & _ & Hok & (Hc & Hpc & Hg & Hx) & _ & _).
  rewrite Ek in Hok. cbn [asm_ok inst_ok fp_ok] in Hok. cfg_simp Hok. and_facts Hok. split_ok. get_X VX s1 ms Hx.
  rewrite Ei in Hasm.
  match goal with H : a <> b |- _ =>
    destruct (exec_sign neg (cF (core_of ms)) (cM (core_of ms)) (cR (core_of ms)) (cP (core_of ms)) (cX (core_of ms)) a b
      ltac:(assumption) ltac:(assumption) H Hc) as (h & HE) end.
  eapply (sim_all_of s1 i s2 ms _ _ Hs Hr Ea); [rewrite <- Hasm; reflexivity|exact HE|].
  intros El. rewrite <- Hasm, El. unfold QA_of; asm_unfold; cbn [cM cP cR cX]. rewrite Hpc.
  split; [exact Hc|split; [reflexivity|split; [exact Hg|]]].
  apply fps_upd; [exact Hx|assumption|]. rewrite lo_concat, VX by assumption. reflexivity.
Qed.

(** ** Conversion to integers *)

Definition toint_l a b : list instruction :=
  [SSE (CVTPD2DQ (false, (n2w a, xr b))); SSE (PSLLDQ (n2w a, n2w 12)); SSE (PSRLDQ (n2w a, n2w 12))].

Lemma exec_toint F c R p X a b i : a < 8 -> b < 8 -> okc c = true ->
  fp64_to_int roundTiesToEven (lo (X (n2w b))) = Some i -> w2i (i2w i : word32) = i ->
  exists c' v, okc c' = true /\ lo v = (w2w (i2w i : word32) : word64) /\
    exec (Core F c R p X) (toint_l a b)
      (Core F c' R (word_add p (n2w (LENGTH (codes (toint_l a b))))) (UPDATE (n2w a) v X)).
Proof.
  intros Ha Hb Hc Hi Hi2. unfold toint_l.
  set (j1 := SSE (CVTPD2DQ (false, (n2w a, xr b)))). set (j2 := SSE (PSLLDQ (n2w a, n2w 12))). set (j3 := SSE (PSRLDQ (n2w a, n2w 12))).
  destruct (run_toint F c R (word_add p (n2w (LENGTH (x64_encode j1)))) X a b i Hc Hi Hi2) as (c' & h & w1 & Hc' & E1).
  set (x1 := bit_field_insert 63 0 (word_concat w1 (i2w i : word32) : word64) h) in *.
  pose proof (run_shl96 F c' R (word_add (word_add p (n2w (LENGTH (x64_encode j1)))) (n2w (LENGTH (x64_encode j2)))) (UPDATE (n2w a) x1 X) a) as E2.
  rewrite UPDATE_same, UPDATE_shadow in E2.
  pose proof (run_shr96 F c' R (word_add (word_add (word_add p (n2w (LENGTH (x64_encode j1)))) (n2w (LENGTH (x64_encode j2)))) (n2w (LENGTH (x64_encode j3))))
    (UPDATE (n2w a) (word_lsl x1 96) X) a) as E3.
  rewrite UPDATE_same, UPDATE_shadow in E3.
  exists c', (word_lsr (word_lsl x1 96) 96). split; [exact Hc'|split; [apply toint_val|]].
  cds; rewrite !LENGTH_app, <- !add_n2w_add.
  eapply execS; [apply ra_toint; assumption| | |exact E1|]; [exact Hc'|reflexivity|].
  eapply execS; [apply ra_pslldq; assumption| | |exact E2|]; [exact Hc'|reflexivity|].
  apply exec1; [apply ra_psrldq; assumption|exact Hc'|exact E3].
Qed.

Lemma sim_fptoint s1 s2 ms a b : asm_step x64_config s1 (Inst (FP (FPToInt a b))) s2 -> target_state_rel x64_target s1 ms ->
  enc_goal s1 (Inst (FP (FPToInt a b))) s2 ms.
Proof.
  start Hs Hr; split_ok; get_X VX s1 ms Hx.
  cbn [asmSem.asm inst fp_upd] in Hasm. unfold read_fp_reg in Hasm. change (dimindex 64 =? 64) with true in Hasm.
  destruct (fp64_to_int roundTiesToEven (fp_regs s1 b)) as [i|] eqn:Ei.
  2: { rewrite <- Hasm in Hf. cbn in Hf. discriminate Hf. }
  cbv beta iota zeta in Hasm.
  assert (Hi2 : w2i (i2w i : word32) = i).
  { rewrite <- Hasm in Hf. cbn [upd_pc asmSem.set_pc upd_fp_reg set_fp_regs assert set_failed failed] in Hf.
    apply Bool.orb_false_iff in Hf as [Hf _]. apply Bool.negb_false_iff in Hf. apply Z.eqb_eq, Hf. }
  rewrite <- (VX b) in Ei by assumption.
  destruct (exec_toint (cF (core_of ms)) (cM (core_of ms)) (cR (core_of ms)) (cP (core_of ms)) (cX (core_of ms)) a b i
    ltac:(assumption) ltac:(assumption) Hc Ei Hi2) as (c' & v & Hc' & Hv & HE).
  eapply (sim_all_of s1 _ s2 ms (toint_l a b) _ Hs Hr eq_refl); [rewrite <- Hasm; reflexivity|exact HE|].
  intros El. rewrite <- Hasm, El. unfold QA_of; asm_unfold; cbn [cM cP cR cX]. rewrite Hpc.
  split; [exact Hc'|split; [reflexivity|split; [exact Hg|]]].
  apply fps_upd; [exact Hx|assumption|exact Hv].
Qed.

(** ** Comparisons *)

(** [comisd; mov r, 0; jp +4; setcc r]: for unordered operands the jump skips
    the last instruction. *)
Lemma sim_fcmp s1 s2 ms r a b k (res : float_compare -> bool) (i : asm.asm 64) :
  x64_ast i = [SSE (COMISD (n2w a, xr b)); Zmov (Z_ALWAYS, (Z32, Zrm_i (reg r, n2w 0))); Zjcc (Z_P, n2w 4); Zset (k, (true, reg r))] ->
  asm_ok i x64_config = asm_ok (Inst (FP (FPLess r a b))) x64_config ->
  (forall pc', asmSem.asm i pc' s1 = upd_pc pc' (upd_reg r (if res (fp64_compare (fp_regs s1 a) (fp_regs s1 b)) then n2w 1 else n2w 0) s1)) ->
  k <> Z_ALWAYS -> res UN = false ->
  (forall F c R p X q, F Z_CF = Some (match q with LT => true | UN => true | _ => false end) ->
     F Z_ZF = Some (match q with EQ => true | UN => true | _ => false end) -> q <> UN -> cond_val F c R p X k (res q)) ->
  asm_step x64_config s1 i s2 -> target_state_rel x64_target s1 ms -> enc_goal s1 i s2 ms.
Proof.
  intros Ha Ek Ei Hk HUN Hcv Hs Hr.
  destruct (hyp_facts _ _ _ _ Hs Hr) as (_ & Hasm & _ & Hok & (Hc & Hpc & Hg & Hx) & _ & _).
  rewrite Ek in Hok. cbn [asm_ok inst_ok fp_ok] in Hok. and_facts Hok. split_ok. get_X VX s1 ms Hx.
  rewrite Ei in Hasm. rewrite <- (VX a), <- (VX b) in Hasm by assumption.
  set (j1 := SSE (COMISD (n2w a, xr b))) in *. set (j2 := Zmov (Z_ALWAYS, (Z32, Zrm_i (reg r, n2w 0)))) in *.
  set (j3 := Zjcc (Z_P, n2w 4)) in *. set (j4 := Zset (k, (true, reg r))) in *.
  destruct (run_comisd (cF (core_of ms)) (cM (core_of ms)) (cR (core_of ms)) (word_add (cP (core_of ms)) (n2w (LENGTH (x64_encode j1))))
    (cX (core_of ms)) a b) as (F' & E1 & HCF & HPF & HZF).
  clear Ei. set (q := fp64_compare _ _) in *.
  assert (Hne : codes (x64_ast i) <> []).
  { rewrite Ha, codes_cons. destruct (ra_comisd a b) as ((Hl & _) & _); try assumption. intros E.
    apply (f_equal LENGTH) in E. rewrite LENGTH_app in E. fold j1 in Hl. cbn [LENGTH] in E. lia. }
  assert (L4 : LENGTH (x64_encode j4) = 4) by (apply len_set; assumption).
  assert (HP : forall R' p', cond_val F' (cM (core_of ms)) R' p' (cX (core_of ms)) Z_P (match q with UN => true | _ => false end)).
  { intros R' p' m. unfold read_cond, PF, Eflag. cbn [St x64_state_EFLAGS cF]. rewrite HPF. reflexivity. }
  pose proof (enc_codes i Hne) as Henc. rewrite app_nil_r in Henc.
  destruct (classic (q = UN)) as [Eq|Eq].
  - eapply (sim_line s1 i s2 ms [j1; j2; j3] (codes [j4])); [exact Hs|exact Hr| |rewrite <- Hasm; reflexivity| |].
    + rewrite Henc, Ha, !codes_cons, <- !app_assoc. reflexivity.
    + eapply execS; [apply ra_comisd; assumption| | |exact E1|]; [exact Hc|reflexivity|].
      eapply execS; [apply ra_mov32; [assumption|exact in32_0]| | |intros m; apply run_mov32|]; [exact Hc|reflexivity|].
      apply exec1; [apply ra_jp|exact Hc|intros m; apply run_jcc, HP].
    + rewrite <- Hasm. unfold QA_of; asm_unfold; cbn [cM cP cR cX]. rewrite Eq, HUN.
      split; [exact Hc|split; [|split; [|exact Hx]]].
      * rewrite Henc, Ha. cds. rewrite !LENGTH_app, L4, Hpc, !add_n2w_add, !N.add_assoc. reflexivity.
      * apply regs_upd; [exact Hg|assumption|]. apply word_eq_w2n. vm_compute. reflexivity.
  - assert (HP' : forall R' p', cond_val F' (cM (core_of ms)) R' p' (cX (core_of ms)) Z_P false).
    { intros R' p'. specialize (HP R' p'). destruct q; try exact HP. congruence. }
    eapply (sim_all_of s1 i s2 ms); [exact Hs|exact Hr|exact Ha|rewrite <- Hasm; reflexivity| |].
    + eapply execS; [apply ra_comisd; assumption| | |exact E1|]; [exact Hc|reflexivity|].
      eapply execS; [apply ra_mov32; [assumption|exact in32_0]| | |intros m; apply run_mov32|]; [exact Hc|reflexivity|].
      eapply execS; [apply ra_jp| | |intros m; apply run_jcc, HP'|]; [exact Hc|reflexivity|].
      apply exec1; [apply ra_set; assumption|exact Hc|].
      intros m. apply run_set. apply (Hcv _ _ _ _ _ q); [exact HCF|exact HZF|exact Eq].
    + intros El. rewrite <- Hasm, El. unfold QA_of; asm_unfold; cbn [cM cP cR cX].
      split; [exact Hc|split; [|split; [|exact Hx]]].
      * cds; rewrite !LENGTH_app, Hpc, !add_n2w_add, !N.add_assoc. reflexivity.
      * rewrite UPDATE_same, UPDATE_shadow, set_val. apply regs_upd; [exact Hg|assumption|reflexivity].
Qed.
