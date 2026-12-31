(** * [x64_targetProof], part 2: simulation along a path (Galette-only)

    The counterpart of HOL's [asmLib] machinery ([next_tac], [env_tac]):
    the effect of [x64_next] on an instruction at the program counter
    ([next_run]), and the obligation of [encoder_correct] for

    - a sequence of instructions that do not touch memory ([sim_line]);
      interference may change memory outside the program's domain between
      the steps, so the simulation tracks the state without its memory
      ([core]);
    - a single instruction that may touch memory ([sim_one]). *)

From Galette Require Import Base.
From Galette.HOL.src.num.theories Require Import arithmetic.
From Galette.HOL.src.n_bit Require Import words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src Require Import list.
From Galette.HOL.src.pred_set.src Require Import pred_set.
From Galette.HOL.src.combin Require Import combin.
From Galette.HOL.src.coretypes Require Import option.
From Galette.HOL.src.monad.more_monads Require Import state_transformer.
From Galette.HOL.examples.machine_code.hoare_triple Require set_sep.
From Galette.cakeml.misc Require Import misc.
From Galette.cakeml.compiler.encoders.asm Require Import asm asmSem asmProps encoderLib.
From Galette.HOL.examples.l3_machine_code.x64.model Require Import x64.
From Galette.HOL.examples.l3_machine_code.x64.step Require Import x64_step.
From Galette.cakeml.compiler.encoders.x64 Require Import x64_target.
From Galette.cakeml.compiler.encoders.x64.proofs.x64_targetProof Require Import decode.
Open Scope N_scope.

(** ** Fetching *)

Fixpoint fetchl (m : word64 -> word8) (n : nat) (pc0 : word64) : list word8 :=
  match n with O => [] | Datatypes.S n => m pc0 :: fetchl m n (word_add pc0 (n2w 1)) end.

Lemma fetch_fetchl s : x64_fetch s = fetchl (x64_state_MEM s) 20 (x64_state_RIP s).
Proof.
  transitivity (map (fun i => x64_state_MEM s (word_add (x64_state_RIP s) (n2w i)))
    [0;1;2;3;4;5;6;7;8;9;10;11;12;13;14;15;16;17;18;19]).
  - reflexivity.
  - cbn [map fetchl]. rewrite !add_n2w_add, add_n2w_0. reflexivity.
Qed.

Lemma length_fetchl m : forall n pc0, length (fetchl m n pc0) = n.
Proof. intros n; induction n as [|n IH]; intros pc0; cbn [fetchl length]; [|rewrite IH]; reflexivity. Qed.

Lemma fetchl_bytes (m : word64 -> word8) dom : forall bs n pc0,
  bytes_in_memory pc0 bs m dom -> (length bs <= n)%nat ->
  exists rest, fetchl m n pc0 = bs ++ rest /\ length rest = (n - length bs)%nat.
Proof.
  intros bs; induction bs as [|b bs IH]; intros n pc0 Hb Hn.
  - exists (fetchl m n pc0). split; [reflexivity|]. rewrite length_fetchl. cbn. lia.
  - destruct n as [|n]; [cbn in Hn; lia|]. destruct Hb as (E & _ & Hb).
    destruct (IH n _ Hb) as (rest & E1 & E2); [cbn in Hn; lia|].
    exists rest. cbn [fetchl]. rewrite E1, <- E. split; [reflexivity|cbn; exact E2].
Qed.

Lemma bytes_cong (m m' : word64 -> word8) dom : (forall a, dom a -> m a = m' a) ->
  forall bs pc0, bytes_in_memory pc0 bs m dom -> bytes_in_memory pc0 bs m' dom.
Proof.
  intros H bs; induction bs as [|b bs IH]; intros pc0 Hb; [exact Logic.I|].
  destruct Hb as (E & D & Hb). split; [rewrite <- (H _ D); exact E|split; [exact D|apply IH, Hb]].
Qed.

(** ** One step *)

(** The state after running [i] at the program counter. *)
Definition after (i : instruction) (s : x64_state) : x64_state :=
  Run i (x64_state_RIP_fupd (fun _ => word_add (x64_state_RIP s) (n2w (LENGTH (x64_encode i)))) s).

Lemma ok_exc s : x64_ok s = true -> x64_state_exception s = NoException.
Proof. unfold x64_ok. cbv zeta. rewrite !Bool.andb_true_iff, !bool_decide_spec. tauto. Qed.

Lemma next_run i s dom : runs_as (x64_encode i) i ->
  bytes_in_memory (x64_state_RIP s) (x64_encode i) (x64_state_MEM s) dom ->
  x64_ok (after i s) = true -> x64_target.x64_next s = after i s.
Proof.
  intros ((_ & Hl) & Hd) Hb Hok. change (x64_target.x64_next s) with (THE (NextStateX64 s)). unfold NextStateX64.
  rewrite LENGTH_length in Hl.
  destruct (fetchl_bytes _ _ _ 20%nat _ Hb) as (rest & E & Hlen); [lia|].
  destruct (Hd rest) as (p & i' & Hdec & Hrun).
  assert (Hn : x64.x64_next s = after i s).
  { unfold x64.x64_next. rewrite fetch_fetchl, E, Hdec, Hrun. unfold after.
    replace (20 - LENGTH rest) with (LENGTH (x64_encode i)); [reflexivity|].
    rewrite !LENGTH_length, Hlen. lia. }
  cbv zeta. rewrite Hn, (ok_exc _ Hok). reflexivity.
Qed.

(** ** States without their memory *)

Record core : Type := Core {
  cF : Zeflags -> option bool;
  cM : MXCSR;
  cR : Zreg -> word64;
  cP : word64;
  cX : word3 -> word 128
}.

(** The state with memory [m] and no pending exception. *)
Definition St (m : word64 -> word8) (A : core) : x64_state :=
  Build_x64_state (cF A) m (cM A) (cR A) (cP A) (cX A) NoException.

Definition okc (m : MXCSR) : bool :=
  (negb (MXCSR_FZ m) && MXCSR_PM m && MXCSR_UM m && MXCSR_OM m &&
   MXCSR_ZM m && MXCSR_DM m && MXCSR_IM m && negb (MXCSR_DAZ m) &&
   bool_decide (MXCSR_RC m = n2w 0))%bool.

Lemma ok_St m A : x64_ok (St m A) = okc (cM A).
Proof. unfold x64_ok, okc, St; cbv zeta; cbn [x64_state_MXCSR x64_state_exception]. apply Bool.andb_true_r. Qed.

Definition core_of (s : x64_state) : core :=
  Core (x64_state_EFLAGS s) (x64_state_MXCSR s) (x64_state_REG s) (x64_state_RIP s) (x64_state_XMM_REG s).

Lemma St_core s : x64_ok s = true -> s = St (x64_state_MEM s) (core_of s).
Proof. intros H. apply ok_exc in H. destruct s; cbn in H; subst; reflexivity. Qed.

(** [ms] is [A] with a memory that is [m0] on [dom]. *)
Definition rel (dom : word64 -> Prop) (m0 : word64 -> word8) (ms : x64_state) (A : core) : Prop :=
  exists m, ms = St m A /\ forall a, dom a -> m a = m0 a.

Lemma proj_eq dom ms1 m A : x64_proj dom ms1 = x64_proj dom (St m A) ->
  exists m', ms1 = St m' A /\ forall a, dom a -> m' a = m a.
Proof.
  unfold x64_proj. intros H. injection H as H1 H2 H3 H4 H5 H6 H7.
  exists (x64_state_MEM ms1). split.
  - destruct ms1; unfold St; cbn in *; subst; reflexivity.
  - exact (proj1 (set_sep.fun2set_eq _ _ dom) H4).
Qed.

Lemma rel_env dom env k m0 ms A : interference_ok env (x64_proj dom) -> rel dom m0 ms A -> rel dom m0 (env k ms) A.
Proof.
  intros Hi (m & -> & Hm). destruct (proj_eq dom _ _ _ (Hi k (St m A))) as (m' & E & Hm').
  exists m'. split; [exact E|]. intros a Ha. rewrite Hm' by exact Ha. apply Hm, Ha.
Qed.

(** ** Paths *)

(** [i] at [cP A] leads from [A] to [B], whatever the memory. *)
Definition step (A : core) (i : instruction) (B : core) : Prop :=
  runs_as (x64_encode i) i /\ okc (cM B) = true /\
  forall m, Run i (St m (Core (cF A) (cM A) (cR A) (word_add (cP A) (n2w (LENGTH (x64_encode i)))) (cX A))) = St m B.

(** Every instruction but the last falls through to the next one. *)
Inductive exec : core -> list instruction -> core -> Prop :=
| exec_one i A B : step A i B -> exec A [i] B
| exec_cons i l A B C : step A i B ->
    cP B = word_add (cP A) (n2w (LENGTH (x64_encode i))) -> exec B l C -> exec A (i :: l) C.

Definition codes (l : list instruction) : list word8 := FLAT (MAP x64_encode l).

Lemma codes_cons i l : codes (i :: l) = x64_encode i ++ codes l.
Proof. reflexivity. Qed.

Lemma exec_len A l B : exec A l B -> 0 < LENGTH (codes l).
Proof.
  intros [i A' B' (((H & _) & _) & _)|i l' A' B' C (((H & _) & _) & _) _ _]; rewrite codes_cons, LENGTH_app; lia.
Qed.

Lemma one_step dom m0 ms A i B : rel dom m0 ms A -> step A i B ->
  bytes_in_memory (cP A) (x64_encode i) m0 dom ->
  rel dom m0 (x64_target.x64_next ms) B /\
  x64_state_MEM (x64_target.x64_next ms) = x64_state_MEM ms.
Proof.
  intros (m & -> & Hm) (Hd & Hok & Hrun) Hb.
  assert (E0 : after i (St m A) = St m B) by exact (Hrun m).
  assert (E : x64_target.x64_next (St m A) = St m B).
  { rewrite <- E0. apply next_run with dom; [exact Hd| |rewrite E0, ok_St; exact Hok].
    apply bytes_cong with m0; [|exact Hb]. intros a Ha; symmetry; apply Hm, Ha. }
  rewrite E. split; [|reflexivity]. exists m. split; [reflexivity|exact Hm].
Qed.

Definition enc_goal (s1 : asm_state 64) (i : asm.asm 64) (s2 : asm_state 64) (ms : x64_state) : Prop :=
  exists n, forall env,
    interference_ok env (proj x64_target s1.(mem_domain)) ->
    let pcs := all_pcs (LENGTH (asm.encode (config x64_target) i)) s1.(pc) in
    asserts n (fun k s => env (n - k) (next x64_target s)) ms
      (fun ms' => state_ok x64_target ms' /\
         (forall pc0, pc0 IN pcs 0 -> get_byte x64_target ms' pc0 = get_byte x64_target ms pc0) /\
         get_pc x64_target ms' IN pcs (code_alignment (config x64_target)))
      (fun ms' => target_state_rel x64_target s2 ms') /\
    asserts2 (n + 1) (fun k => env (n + 1 - k)) (next x64_target) ms
      (fun ms1 ms2 => forall x, x NOTIN s1.(mem_domain) ->
         get_byte x64_target ms1 x = get_byte x64_target ms2 x).

Section Path.
Variable dom : word64 -> Prop.
Variable env : N -> x64_state -> x64_state.
Hypothesis Henv : interference_ok env (x64_proj dom).
(** The code of the ASM instruction: [total] bytes at [pc0]. *)
Variable pc0 : word64.
Variable total : N.
Variable m0 : word64 -> word8.

Definition PA (A : core) : Prop := okc (cM A) = true /\ cP A IN all_pcs total pc0 0.

Lemma mid_pc i l A B C k : cP A = word_add pc0 (n2w k) -> step A i B ->
  cP B = word_add (cP A) (n2w (LENGTH (x64_encode i))) -> exec B l C ->
  k + LENGTH (codes (i :: l)) <= total ->
  PA B /\ cP B = word_add pc0 (n2w (k + LENGTH (x64_encode i))) /\
  k + LENGTH (x64_encode i) + LENGTH (codes l) <= total.
Proof.
  intros Hpc (_ & Hok & _) Hrip Hl Hk. apply exec_len in Hl. rewrite codes_cons, LENGTH_app in Hk.
  assert (E : cP B = word_add pc0 (n2w (k + LENGTH (x64_encode i)))).
  { rewrite Hrip, Hpc, add_n2w_add. reflexivity. }
  split; [split; [exact Hok|]|split; [exact E|lia]].
  rewrite E. exists (k + LENGTH (x64_encode i)). change (2 ** 0) with 1. rewrite N.mul_1_r.
  split; [reflexivity|lia].
Qed.

Lemma line_asserts (P Q : x64_state -> Prop) (QA : core -> Prop) :
  (forall ms A, rel dom m0 ms A -> PA A -> P ms) ->
  (forall ms A, rel dom m0 ms A -> QA A -> Q ms) ->
  forall A l C, exec A l C -> forall ms k (f : N -> N), rel dom m0 ms A ->
  cP A = word_add pc0 (n2w k) -> k + LENGTH (codes l) <= total ->
  bytes_in_memory (word_add pc0 (n2w k)) (codes l) m0 dom -> QA C ->
  asserts (LENGTH l - 1) (fun k s => env (f k) (x64_target.x64_next s)) ms P Q.
Proof.
  intros HP HQ A l C Hl; induction Hl as [i A B Hs|i l A B C Hs Hrip Hl IH];
    intros ms k f Hr Hpc Hk Hb HQA; rewrite codes_cons in Hb;
    apply bytes_in_memory_APPEND in Hb as [Hb1 Hb2]; rewrite <- Hpc in Hb1;
    destruct (one_step dom m0 ms A i B Hr Hs Hb1) as [Hr' _].
  - change (LENGTH [i] - 1) with 0. unfold asserts; rewrite num_rec_0.
    apply HQ with B; [apply rel_env; assumption|exact HQA].
  - rewrite add_n2w_add in Hb2.
    destruct (mid_pc i l A B C k Hpc Hs Hrip Hl Hk) as (HPA & Hpc' & Hk').
    assert (El : LENGTH (i :: l) - 1 = SUC (LENGTH l - 1)).
    { destruct Hl; cbn [LENGTH]; lia. }
    rewrite El. unfold asserts; rewrite num_rec_SUC.
    fold (asserts (LENGTH l - 1) (fun k s => env (f k) (x64_target.x64_next s))).
    cbv zeta. pose proof (rel_env dom env (f (SUC (LENGTH l - 1))) _ _ _ Henv Hr') as Hr''.
    split; [apply HP with B; assumption|].
    exact (IH _ _ f Hr'' Hpc' Hk' Hb2 HQA).
Qed.

Lemma line_asserts2 : forall A l C, exec A l C -> forall ms k (g : N -> N), rel dom m0 ms A ->
  cP A = word_add pc0 (n2w k) -> k + LENGTH (codes l) <= total ->
  bytes_in_memory (word_add pc0 (n2w k)) (codes l) m0 dom ->
  asserts2 (LENGTH l) (fun k => env (g k)) x64_target.x64_next ms
    (fun ms1 ms2 => forall x, x NOTIN dom -> x64_state_MEM ms1 x = x64_state_MEM ms2 x).
Proof.
  intros A l C Hl; induction Hl as [i A B Hs|i l A B C Hs Hrip Hl IH];
    intros ms k g Hr Hpc Hk Hb; rewrite codes_cons in Hb;
    apply bytes_in_memory_APPEND in Hb as [Hb1 Hb2]; rewrite <- Hpc in Hb1;
    destruct (one_step dom m0 ms A i B Hr Hs Hb1) as [Hr' Hme];
    cbn [LENGTH]; unfold asserts2; rewrite num_rec_SUC;
    (split; [intros x _; rewrite Hme; reflexivity|]).
  - exact Logic.I.
  - rewrite add_n2w_add in Hb2.
    destruct (mid_pc i l A B C k Hpc Hs Hrip Hl Hk) as (HPA & Hpc' & Hk').
    exact (IH _ _ g (rel_env _ _ _ _ _ _ Henv Hr') Hpc' Hk' Hb2).
Qed.

End Path.

(** ** The obligations of [encoder_correct] *)

Definition regs_rel (R : Zreg -> word64) (g : N -> word64) : Prop :=
  forall r, r < 16 -> r <> 4 -> r <> 5 -> R (num2Zreg r) = g r.
Definition fps_rel (X : word3 -> word 128) (g : N -> word64) : Prop :=
  forall d, d < 8 -> word_extract 63 0 (X (n2w d)) = g d.

(** The final state agrees with the ASM state, except for the memory. *)
Definition QA_of (s2 : asm_state 64) (A : core) : Prop :=
  okc (cM A) = true /\ cP A = s2.(pc) /\ regs_rel (cR A) s2.(regs) /\ fps_rel (cX A) s2.(fp_regs).

Lemma avoid_iff r : ~ (is_true (MEM r [4; 5])) <-> r <> 4 /\ r <> 5.
Proof.
  cbn [MEM]. unfold bool_decide, is_true; repeat (destruct (decide _)); cbn [orb]; split; intros; intuition (try discriminate; try lia).
Qed.

Lemma QA_St s m A : QA_of s A -> (forall a, a IN s.(mem_domain) -> m a = s.(mem) a) ->
  target_state_rel x64_target s (St m A).
Proof.
  intros (Hok & Hpc & Hr & Hf) Hmem.
  unfold target_state_rel, x64_target; cbn [state_ok get_pc get_byte get_reg get_fp_reg config
    reg_count avoid_regs fp_reg_count x64_config].
  split; [unfold is_true; rewrite ok_St; exact Hok|split; [exact Hpc|split; [exact Hmem|split]]].
  - intros r (H1 & H2). apply avoid_iff in H2 as [H2 H3]. exact (Hr r H1 H2 H3).
  - intros d Hd. exact (Hf d Hd).
Qed.

Lemma hyp_facts s1 i s2 ms :
  asm_step x64_config s1 i s2 -> target_state_rel x64_target s1 ms ->
  s1.(be) = false /\
  asmSem.asm i (word_add s1.(pc) (n2w (LENGTH (x64_enc i)))) s1 = s2 /\ s2.(failed) = false /\
  asm_ok i x64_config = true /\ QA_of s1 (core_of ms) /\ ms = St (x64_state_MEM ms) (core_of ms) /\
  (forall a, s1.(mem_domain) a -> x64_state_MEM ms a = s1.(mem) a).
Proof.
  intros (Hb & _ & Hbe & _ & Hasm & Hf & Hok) (Hrok & Hpc & Hm & Hr & Hfp).
  unfold x64_target in *; cbn [state_ok get_pc get_reg get_fp_reg get_byte config reg_count avoid_regs fp_reg_count x64_config] in *.
  split; [exact Hbe|split; [exact Hasm|split; [destruct (failed s2) eqn:E; [exfalso; apply Hf; reflexivity|reflexivity]|split; [exact Hok|]]]].
  pose proof (St_core _ Hrok) as HSt.
  split; [split; [|split; [exact Hpc|split; [|exact Hfp]]]|split; [exact HSt|exact Hm]].
  - rewrite <- (ok_St (x64_state_MEM ms)), <- HSt. exact Hrok.
  - intros r H0 H1 H2. apply (Hr r). split; [exact H0|]. apply avoid_iff. tauto.
Qed.

Lemma dom_eq s1 i s2 : asm_step x64_config s1 i s2 -> s2.(mem_domain) = s1.(mem_domain).
Proof. intros (_ & _ & _ & _ & <- & _). apply asm_consts. Qed.

Lemma sim_line s1 i s2 ms l rest C :
  asm_step x64_config s1 i s2 -> target_state_rel x64_target s1 ms ->
  x64_enc i = codes l ++ rest -> s2.(mem) = s1.(mem) ->
  exec (core_of ms) l C -> QA_of s2 C -> enc_goal s1 i s2 ms.
Proof.
  intros Hs Hr He Hmem Hl HQ. pose proof Hs as (Hb & _). pose proof (dom_eq _ _ _ Hs) as Hdom.
  destruct (hyp_facts _ _ _ _ Hs Hr) as (_ & _ & _ & _ & (_ & Hpc & _) & HSt & Hm).
  assert (Hrel : rel s1.(mem_domain) s1.(mem) ms (core_of ms)) by (eexists; split; [exact HSt|exact Hm]).
  assert (Hrip : cP (core_of ms) = word_add s1.(pc) (n2w 0)) by (rewrite add_n2w_0; exact Hpc).
  cbn [asm.encode x64_config] in Hb. pose proof Hb as Hb0.
  rewrite He in Hb. apply bytes_in_memory_APPEND in Hb as [Hb1 _].
  rewrite <- (add_n2w_0 s1.(pc)) in Hb1 at 1.
  assert (Hlen : 0 + LENGTH (codes l) <= LENGTH (x64_enc i)) by (rewrite He, LENGTH_app; lia).
  exists (LENGTH l - 1). intros env Henv. cbv zeta.
  unfold x64_target in *; cbn [config next get_byte state_ok get_pc proj asm.encode x64_config code_alignment] in *.
  split.
  - refine (line_asserts s1.(mem_domain) env Henv s1.(pc) (LENGTH (x64_enc i)) s1.(mem) _ _ (QA_of s2) _ _
              _ l C Hl ms 0 _ Hrel Hrip Hlen Hb1 HQ).
    + intros ms' A' (m & -> & Hm') (Hok' & Hp'). cbv beta.
      split; [unfold is_true; rewrite ok_St; exact Hok'|split; [|exact Hp']].
      intros p Hp.
      assert (Hd : p IN s1.(mem_domain)) by (apply (bytes_in_memory_all_pcs _ _ 0 _ _ Hb0), Hp).
      cbn [St x64_state_MEM]. rewrite Hm' by exact Hd. symmetry; apply Hm, Hd.
    + intros ms' A' (m & -> & Hm') HQA. apply (QA_St _ _ _ HQA).
      intros a Ha. rewrite Hmem. apply Hm'. rewrite <- Hdom. exact Ha.
  - replace (LENGTH l - 1 + 1) with (LENGTH l) by (destruct Hl; cbn [LENGTH]; lia).
    exact (line_asserts2 s1.(mem_domain) env Henv s1.(pc) (LENGTH (x64_enc i)) s1.(mem) _ l C Hl ms 0 _ Hrel Hrip Hlen Hb1).
Qed.

Lemma sim_one s1 i s2 ms j m' C :
  asm_step x64_config s1 i s2 -> target_state_rel x64_target s1 ms ->
  x64_enc i = x64_encode j -> runs_as (x64_encode j) j ->
  after j ms = St m' C -> QA_of s2 C ->
  (forall a, s1.(mem_domain) a -> m' a = s2.(mem) a) ->
  (forall x, ~ s1.(mem_domain) x -> m' x = x64_state_MEM ms x) ->
  enc_goal s1 i s2 ms.
Proof.
  intros Hs Hr He Hd Ha HQ Hin Hout. pose proof Hs as (Hb & _). pose proof (dom_eq _ _ _ Hs) as Hdom.
  destruct (hyp_facts _ _ _ _ Hs Hr) as (_ & _ & _ & _ & (_ & Hpc & _) & HSt & Hm).
  cbn [asm.encode x64_config] in Hb. rewrite He in Hb.
  assert (E : x64_target.x64_next ms = St m' C).
  { rewrite <- Ha. apply next_run with s1.(mem_domain); [exact Hd| |rewrite Ha, ok_St; apply HQ].
    change (x64_state_RIP ms) with (cP (core_of ms)). rewrite Hpc.
    apply bytes_cong with s1.(mem); [|exact Hb]. intros a Ha'; symmetry; apply Hm, Ha'. }
  exists 0. intros env Henv. cbv zeta. split.
  - unfold asserts; rewrite num_rec_0. unfold x64_target at 2; cbn [next]. rewrite E.
    destruct (rel_env s1.(mem_domain) env (0 - 0) m' (St m' C) C Henv) as (m & -> & Hm').
    { exists m'. split; [reflexivity|reflexivity]. }
    apply (QA_St _ _ _ HQ). intros a Ha'. rewrite Hdom in Ha'. rewrite Hm' by exact Ha'. apply Hin, Ha'.
  - change (0 + 1) with (SUC 0). unfold asserts2; rewrite num_rec_SUC, num_rec_0.
    split; [|exact Logic.I]. intros x Hx. unfold x64_target; cbn [next get_byte]. rewrite E.
    symmetry. apply Hout. exact Hx.
Qed.
