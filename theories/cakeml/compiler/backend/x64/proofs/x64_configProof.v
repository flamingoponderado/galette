(** * CakeML [x64_configProof]: the x86-64 compiler configuration is well formed

    Port of [cakeml/compiler/backend/x64/proofs/x64_configProofScript.sml]:
    [is_x64_machine_config], [x64_backend_config_ok],
    [x64_machine_config_ok] and [x64_init_ok].

    HOL proves the configuration obligations with [EVAL_TAC] and
    [blastLib]; here the arithmetic obligations are discharged by
    [vm_compute] and signed comparisons through [w2i].

    HOL's [x64_compile_correct] is not ported: it instantiates the
    compiler-level [compile_correct] theorem, which Galette does not have
    (only the Pancake-level [pan_to_target_compile_semantics] is ported). *)

From Galette Require Import Base Classical.
From Galette.HOL.src.num.theories Require Import arithmetic.
From Galette.HOL.src.n_bit Require Import words alignment.
From Galette.HOL.src.n_bit.words Require Import lemmas.
From Galette.HOL.src.integer Require Import integer_word.
From Galette.HOL.src.list.src Require Import list.
From Galette.HOL.src.coretypes Require Import option.
From Galette.HOL.src.pred_set.src Require Import pred_set.
From Galette.HOL.src.finite_maps Require Import sptree.
From Galette.HOL.examples.l3_machine_code.x64.model Require Import x64.
From Galette.cakeml.misc Require Import misc.
From Galette.cakeml.compiler.encoders.asm Require Import asm asmProps encoderLib.
From Galette.cakeml.compiler.encoders.x64 Require Import x64_target.
From Galette.cakeml.compiler.encoders.x64.proofs Require Import x64_targetProof.
From Galette.cakeml.compiler.backend Require Import
  backend backend_common stackLang stack_remove stack_names stack_to_lab.
From Galette.cakeml.compiler.backend.semantics Require Import
  targetSem stackProps.
From Galette.cakeml.compiler.backend.proofs Require Import backendProof.
From Galette.cakeml.compiler.backend.proofs Require Import stack_removeProof.
From Galette.cakeml.compiler.backend.proofs.lab_to_targetProof Require Import
  init_defs.
From Galette.cakeml.compiler.backend.x64 Require Import x64_config.
Open Scope N_scope.

(** The target configuration; the module [x64_config] has the same name. *)
Local Notation x64_config := x64_target.x64_config.

(** The projection carrier of [x64_target].  HOL writes this type inline;
    naming it keeps the statements below readable. *)
Definition x64_proj_type : Type :=
  word64 * ((Zreg -> word64) * ((word3 -> word 128) * ((word64 * word8 -> Prop) *
    ((Zeflags -> option bool) * (MXCSR * exception))))).

(*! HOL "cakeml/compiler/backend/x64/proofs/x64_configProofScript.sml" "is_x64_machine_config_def" *)
Definition is_x64_machine_config
    (mc : targetSem.machine_config 64 x64_state x64_proj_type) : Prop :=
  mc.(targetSem.target) = x64_target /\
  mc.(targetSem.len_reg) = 6 /\
  mc.(targetSem.ptr_reg) = 7 /\
  mc.(targetSem.len2_reg) = 1 /\
  mc.(targetSem.ptr2_reg) = 2 /\
  mc.(targetSem.callee_saved_regs) = [12; 13; 14].

(** ** Signed ranges *)

Lemma aligned_0 {a : N} (w : word a) : aligned 0 w = true.
Proof.
  unfold aligned, align. cbn [N.pow]. rewrite N.div_1_r, N.mul_1_r, n2w_w2n.
  apply bool_decide_spec. reflexivity.
Qed.

Lemma w2i_min32 : w2i min32 = (-2147483648)%Z.
Proof. vm_compute. reflexivity. Qed.

Lemma w2i_max32 : w2i max32 = 2147483647%Z.
Proof. vm_compute. reflexivity. Qed.

(** Every offset range of [x64_config] used here is [(min32, max32)] with
    trivial alignment. *)
Lemma offset_range (w : word64) : (-2147483648 <= w2i w <= 2147483647)%Z ->
  offset_ok 0 (min32, max32) w.
Proof.
  intros H. unfold offset_ok.
  apply andb_true_iff; split; [apply andb_true_iff; split|apply aligned_0].
  - apply word_le_w2i. rewrite w2i_min32. lia.
  - apply word_le_w2i. rewrite w2i_max32. lia.
Qed.

Lemma valid_imm_range b (w : word64) : (-2147483648 <= w2i w <= 2147483647)%Z ->
  valid_imm x64_config b w = true.
Proof.
  intros H. cbn [valid_imm x64_target.x64_config]. apply andb_true_iff; split.
  - apply word_le_w2i. rewrite w2i_min32. lia.
  - apply word_le_w2i. rewrite w2i_max32. lia.
Qed.

Lemma store_offset_w2i (s : store_name) :
  w2i (store_offset (a := 64) s) = (- Z.of_N (8 * store_pos s))%Z.
Proof.
  pose proof (store_pos_bound s) as Hb.
  unfold store_offset, word_sub, word_add, word_offset.
  rewrite w2n_n2w.
  rewrite N.mod_0_l by (vm_compute; discriminate).
  rewrite N.add_0_l.
  rewrite n2w_w2n.
  replace (dimindex 64 DIV 8) with 8 by (vm_compute; reflexivity).
  rewrite w2i_neg.
  - rewrite w2i_n2w_pos.
    + reflexivity.
    + assert (Hm : 384 < words.INT_MIN 64) by (vm_compute; reflexivity). lia.
  - intro H. apply (f_equal w2i) in H.
    rewrite w2i_n2w_pos in H.
    + assert (Hneg : (integer_word.INT_MIN 64 < 0)%Z) by (vm_compute; reflexivity).
      rewrite w2i_INT_MINw in H. lia.
    + assert (Hm : 384 < words.INT_MIN 64) by (vm_compute; reflexivity). lia.
Qed.

(** ** The register-name map is a bijection on [N] *)

Lemma x64_names_domain k : domain x64_names k ->
  MEM k [1; 2; 3; 4; 5; 6; 7; 8; 9; 11; 12; 13; 14; 15].
Proof.
  rewrite <- set_MAP_FST_toAList_domain. cbv beta.
  assert (E : forall x, MEM x (MAP fst (toAList x64_names)) ->
    MEM x [1; 2; 3; 4; 5; 6; 7; 8; 9; 11; 12; 13; 14; 15]).
  { intros x. unfold is_true. rewrite !MEM_In.
    let l := eval vm_compute in (MAP fst (toAList x64_names)) in
      change (MAP fst (toAList x64_names)) with l.
    cbn [List.In]. intuition. }
  apply E.
Qed.

Lemma tlookup_big k : 16 <= k -> tlookup x64_names k = k.
Proof.
  intros H. unfold tlookup.
  assert (Hn : ~ domain x64_names k).
  { intros Hd. apply x64_names_domain in Hd. apply MEM_In in Hd. cbn [List.In] in Hd. lia. }
  apply lookup_NONE_domain in Hn. rewrite Hn. reflexivity.
Qed.

Lemma below_16 (P : N -> Prop) :
  P 0 -> P 1 -> P 2 -> P 3 -> P 4 -> P 5 -> P 6 -> P 7 -> P 8 -> P 9 -> P 10 ->
  P 11 -> P 12 -> P 13 -> P 14 -> P 15 -> forall k, k < 16 -> P k.
Proof.
  intros. assert (Hk : k = 0 \/ k = 1 \/ k = 2 \/ k = 3 \/ k = 4 \/ k = 5 \/ k = 6 \/
    k = 7 \/ k = 8 \/ k = 9 \/ k = 10 \/ k = 11 \/ k = 12 \/ k = 13 \/ k = 14 \/ k = 15) by lia.
  repeat destruct Hk as [-> | Hk]; try assumption. subst; assumption.
Qed.

(** The inverse of the map, on the register numbers. *)
Definition x64_names_inv (k : N) : N :=
  match find (fun j => tlookup x64_names j =? k) [0; 1; 2; 3; 4; 5; 6; 7; 8; 9; 10; 11; 12; 13; 14; 15] with
  | Some j => j
  | None => k
  end.

Lemma x64_names_small k : k < 16 ->
  tlookup x64_names k < 16 /\ x64_names_inv (tlookup x64_names k) = k /\
  tlookup x64_names (x64_names_inv k) = k.
Proof.
  revert k. apply below_16; vm_compute; repeat split; reflexivity.
Qed.

Lemma x64_names_BIJ : BIJ (tlookup x64_names) UNIV UNIV.
Proof.
  split; split.
  - intros x _. exact Logic.I.
  - intros x y _ Hxy.
    destruct (N.lt_ge_cases x 16) as [Hx|Hx], (N.lt_ge_cases y 16) as [Hy|Hy].
    + destruct (x64_names_small x Hx) as (_ & <- & _), (x64_names_small y Hy) as (_ & <- & _).
      rewrite Hxy. reflexivity.
    + rewrite (tlookup_big y Hy) in Hxy. pose proof (proj1 (x64_names_small x Hx)). lia.
    + rewrite (tlookup_big x Hx) in Hxy. pose proof (proj1 (x64_names_small y Hy)). lia.
    + rewrite !tlookup_big in Hxy by assumption. exact Hxy.
  - intros x _. exact Logic.I.
  - intros y _. destruct (N.lt_ge_cases y 16) as [Hy|Hy].
    + exists (x64_names_inv y). split; [exact Logic.I|]. apply x64_names_small, Hy.
    + exists y. split; [exact Logic.I|]. apply tlookup_big, Hy.
Qed.

(** ** The configuration obligations *)

(*! HOL "cakeml/compiler/backend/x64/proofs/x64_configProofScript.sml" "x64_backend_config_ok" *)
Theorem x64_backend_config_ok :
  backendProof.backend_config_ok x64_config x64_backend_config.
Proof.
  unfold backendProof.backend_config_ok.
  split. { reflexivity. }
  split. { vm_compute; reflexivity. }
  split. { vm_compute; reflexivity. }
  split. { vm_compute; intros H; discriminate H. }
  split. { vm_compute; reflexivity. }
  split. { vm_compute; reflexivity. }
  split. { vm_compute; repeat split; try reflexivity; try (intros H; discriminate H). }
  split. { reflexivity. }
  split. { vm_compute; intros H; discriminate H. }
  split. { vm_compute; split; intros H;
             [discriminate H | destruct H as [H1 _]; discriminate H1]. }
  split. { vm_compute; split; reflexivity. }
  split. { vm_compute; intros H; discriminate H. }
  split. { vm_compute; reflexivity. }
  split. { vm_compute; reflexivity. }
  split. { vm_compute; reflexivity. }
  split. { intros w [H1 H2]. apply offset_range.
    apply word_le_w2i in H1, H2.
    change (w2i (word_2comp (n2w 8 : word64))) with (-8)%Z in H1.
    change (w2i (n2w 8 : word64)) with 8%Z in H2. lia. }
  split. { vm_compute; reflexivity. }
  split. { vm_compute; reflexivity. }
  split. { vm_compute; reflexivity. }
  split. { vm_compute; reflexivity. }
  split. { vm_compute; reflexivity. }
  split. { apply x64_names_BIJ. }
  split. { vm_compute; reflexivity. }
  split. { vm_compute; repeat split; try reflexivity; try (intros H; discriminate H). }
  split. { intro s. apply offset_range. rewrite store_offset_w2i.
    pose proof (store_pos_bound s). lia. }
  split. { intro s. apply offset_range. rewrite store_offset_w2i.
    pose proof (store_pos_bound s). lia. }
  intros n Hn. change max_stack_alloc with 255 in Hn.
  assert (E : w2i (n2w (n * (dimindex 64 DIV 8)) : word64) = Z.of_N (n * 8)).
  { change (dimindex 64 DIV 8) with 8. apply w2i_n2w_pos.
    assert (Hm : 2040 < words.INT_MIN 64) by (vm_compute; reflexivity). lia. }
  split; apply valid_imm_range; rewrite E; lia.
Qed.

(*! HOL "cakeml/compiler/backend/x64/proofs/x64_configProofScript.sml" "x64_machine_config_ok" *)
Theorem x64_machine_config_ok
    (mc : targetSem.machine_config 64 x64_state x64_proj_type) :
  is_x64_machine_config mc -> init_defs.mc_conf_ok mc.
Proof.
  intros [Ht [Hlen [Hptr [Hlen2 [Hptr2 _]]]]].
  unfold init_defs.mc_conf_ok. rewrite Ht, Hlen, Hptr, Hlen2, Hptr2.
  split; [right; reflexivity|].
  split; [exact x64_encoder_correct|].
  split. { vm_compute; reflexivity. }
  split. { vm_compute; reflexivity. }
  split. { vm_compute; reflexivity. }
  split. { vm_compute; reflexivity. }
  split. { vm_compute; reflexivity. }
  exact (proj1 (proj1 x64_encoder_correct)).
Qed.

(*! HOL "cakeml/compiler/backend/x64/proofs/x64_configProofScript.sml" "x64_init_ok" *)
Theorem x64_init_ok
    (mc : targetSem.machine_config 64 x64_state x64_proj_type) :
  is_x64_machine_config mc ->
  backendProof.mc_init_ok x64_config x64_backend_config mc.
Proof.
  intros [Ht [Hlen [Hptr [Hlen2 [Hptr2 Hcallee]]]]].
  unfold backendProof.mc_init_ok.
  rewrite Ht, Hlen, Hptr, Hlen2, Hptr2, Hcallee.
  repeat (split; [vm_compute; try reflexivity; try exact Logic.I; intros H; discriminate H|]).
  reflexivity.
Qed.
