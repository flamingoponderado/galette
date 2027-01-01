(** * CakeML [riscv_configProof]: the RISC-V compiler configuration is well formed

    Port of [cakeml/compiler/backend/riscv/proofs/riscv_configProofScript.sml]:
    [is_riscv_machine_config], [riscv_backend_config_ok],
    [riscv_machine_config_ok] and [riscv_init_ok].

    HOL proves the configuration obligations with [EVAL_TAC] and
    [blastLib.FULL_BBLAST_TAC]; here they are discharged by [vm_compute].
    The two obligations over bounded numbers (stack allocations up to
    [max_stack_alloc] and store offsets) are checked for every number below
    the bound ([check_below]), and the register-name map is shown to be a
    bijection by giving its inverse ([riscv_names_inv]).

    HOL's [riscv_compile_correct] is not ported: it instantiates the
    compiler-level [compile_correct] theorem, which Galette does not have
    (only the Pancake-level [pan_to_target_compile_semantics] is ported). *)

From Galette Require Import Base Classical.
From Galette.HOL.src.num.theories Require Import arithmetic.
From Galette.HOL.src.n_bit Require Import words alignment.
From Galette.HOL.src.integer Require Import integer_word.
From Galette.HOL.src.list.src Require Import list.
From Galette.HOL.src.coretypes Require Import option.
From Galette.HOL.src.pred_set.src Require Import pred_set.
From Galette.HOL.src.finite_maps Require Import sptree.
From Galette.HOL.examples.l3_machine_code.riscv.model Require Import riscv.
From Galette.cakeml.misc Require Import misc.
From Galette.cakeml.compiler.encoders.asm Require Import asm asmProps.
From Galette.cakeml.compiler.encoders.riscv Require Import riscv_target.
From Galette.cakeml.compiler.encoders.riscv.proofs Require Import riscv_targetProof.
From Galette.cakeml.compiler.backend Require Import
  backend backend_common stackLang stack_remove stack_names stack_to_lab.
From Galette.cakeml.compiler.backend.semantics Require Import
  targetSem stackProps.
From Galette.cakeml.compiler.backend.proofs Require Import backendProof.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.compiler.backend.proofs.lab_to_targetProof Require Import
  init_defs.
From Galette.cakeml.compiler.backend.riscv Require Import riscv_config.
Open Scope N_scope.

(** The projection carrier of [riscv_target].  HOL leaves this type to
    inference; naming it keeps the statements below readable. *)
Definition riscv_proj_type : Type :=
  word5 * (word2 * (option TransferControl * (exception * ((word5 -> word64) *
    ((word64 * word8 -> Prop) * word64))))).

(*! HOL "cakeml/compiler/backend/riscv/proofs/riscv_configProofScript.sml" "is_riscv_machine_config_def" *)
Definition is_riscv_machine_config
    (mc : targetSem.machine_config 64 riscv_state riscv_proj_type) : Prop :=
  mc.(targetSem.target) = riscv_target /\
  mc.(targetSem.len_reg) = 11 /\
  mc.(targetSem.ptr_reg) = 10 /\
  mc.(targetSem.len2_reg) = 13 /\
  mc.(targetSem.ptr2_reg) = 12 /\
  mc.(targetSem.callee_saved_regs) = [24; 25; 26].

(** ** Arithmetic obligations *)

(** A boolean property of every number up to a bound, by checking each. *)
Lemma check_below (P : N -> bool) (m : N) :
  List.forallb P (List.map N.of_nat (List.seq 0 (S (N.to_nat m)))) = true ->
  forall n, n <= m -> P n = true.
Proof.
  intros H n Hn. rewrite List.forallb_forall in H. apply H.
  apply List.in_map_iff. exists (N.to_nat n). split; [apply N2Nat.id|].
  apply List.in_seq. lia.
Qed.

Lemma byte_offset_w (w : word64) :
  word_le (word_2comp (n2w 8 : word64)) w ->
  word_le w (n2w 8 : word64) ->
  byte_offset_ok riscv_config w.
Proof.
  intros H1 H2. apply word_le_w2i in H1, H2.
  change (w2i (word_2comp (n2w 8 : word64))) with (-8)%Z in H1.
  change (w2i (n2w 8 : word64)) with 8%Z in H2.
  unfold byte_offset_ok, offset_ok. cbn [byte_offset riscv_config].
  apply andb_true_iff; split; [apply andb_true_iff; split|].
  - apply word_le_w2i. rewrite w2i_min12. lia.
  - apply word_le_w2i. rewrite w2i_max12. lia.
  - unfold aligned, align. cbn [N.pow]. rewrite N.div_1_r, N.mul_1_r, n2w_w2n.
    apply bool_decide_spec. reflexivity.
Qed.

(** [addr_offset] and [hw_offset] of [riscv_config] are both
    [(min12, max12)]. *)
Lemma store_offset_ok (s : store_name) :
  offset_ok 0 (min12, max12) (store_offset (a := 64) s) = true.
Proof.
  unfold store_offset.
  apply (check_below
    (fun p => offset_ok 0 (min12, max12) (word_sub (n2w 0) (word_offset (a := 64) p))) 48).
  - vm_compute. reflexivity.
  - apply stack_removeProof.store_pos_bound.
Qed.

Lemma valid_imm_stack_alloc (n : N) : n <= max_stack_alloc ->
  (valid_imm riscv_config (inl asm.Sub) (n2w (n * (dimindex 64 DIV 8))) &&
   valid_imm riscv_config (inl asm.Add) (n2w (n * (dimindex 64 DIV 8))))%bool = true.
Proof.
  apply (check_below (fun n =>
    (valid_imm riscv_config (inl asm.Sub) (n2w (n * (dimindex 64 DIV 8))) &&
     valid_imm riscv_config (inl asm.Add) (n2w (n * (dimindex 64 DIV 8))))%bool)).
  vm_compute. reflexivity.
Qed.

(** ** The register-name map is a bijection on [N] *)

(** [riscv_names] with every pair reversed. *)
Definition riscv_names_inv : num_map N :=
  (insert 1 0 ∘
   insert 10 1 ∘
   insert 11 2 ∘
   insert 12 3 ∘
   insert 13 4 ∘
   insert 27 10 ∘
   insert 28 11 ∘
   insert 29 12 ∘
   insert 30 13 ∘
   insert 0 27 ∘
   insert 2 28 ∘
   insert 3 29 ∘
   insert 4 30) LN.

(** The keys that [riscv_names] and its inverse map; both fix all others. *)
Definition riscv_named (k : N) : Prop :=
  k = 0 \/ k = 1 \/ k = 2 \/ k = 3 \/ k = 4 \/ k = 10 \/ k = 11 \/ k = 12 \/
  k = 13 \/ k = 27 \/ k = 28 \/ k = 29 \/ k = 30.

Lemma riscv_named_dec (k : N) : riscv_named k \/ ~ riscv_named k.
Proof. unfold riscv_named. lia. Qed.

Lemma tlookup_names_id (k : N) : ~ riscv_named k ->
  tlookup riscv_names k = k /\ tlookup riscv_names_inv k = k.
Proof.
  intros H. unfold tlookup.
  replace (lookup k riscv_names) with (@None N).
  - replace (lookup k riscv_names_inv) with (@None N); [split; reflexivity|].
    symmetry. apply lookup_NONE_domain. unfold riscv_names_inv.
    rewrite !domain_insert. cbn [domain]. unfold riscv_named in H. tauto.
  - symmetry. apply lookup_NONE_domain. unfold riscv_names.
    rewrite !domain_insert. cbn [domain]. unfold riscv_named in H. tauto.
Qed.

Lemma riscv_names_inverse (k : N) :
  tlookup riscv_names_inv (tlookup riscv_names k) = k /\
  tlookup riscv_names (tlookup riscv_names_inv k) = k.
Proof.
  destruct (riscv_named_dec k) as [H|H].
  - unfold riscv_named in H.
    repeat (destruct H as [->|H]; [vm_compute; split; reflexivity|]).
    subst k. vm_compute. split; reflexivity.
  - destruct (tlookup_names_id k H) as [E1 E2]. rewrite E1, E2, E1. split; reflexivity.
Qed.

Lemma riscv_names_BIJ : BIJ (tlookup riscv_names) UNIV UNIV.
Proof.
  split; split; try (intros x _; exact I).
  - intros x y _ E. rewrite <- (proj1 (riscv_names_inverse x)), E.
    apply riscv_names_inverse.
  - intros y _. exists (tlookup riscv_names_inv y).
    split; [exact I|apply riscv_names_inverse].
Qed.

(** ** The configuration obligations *)

(*! HOL "cakeml/compiler/backend/riscv/proofs/riscv_configProofScript.sml" "riscv_backend_config_ok" *)
Theorem riscv_backend_config_ok :
  backendProof.backend_config_ok riscv_config riscv_backend_config.
Proof.
  unfold backendProof.backend_config_ok.
  split. { reflexivity. }
  split. { vm_compute; reflexivity. }
  split. { vm_compute; reflexivity. }
  split. { vm_compute; intros H; discriminate H. }
  split. { vm_compute; reflexivity. }
  split. { vm_compute; reflexivity. }
  split. { vm_compute; repeat split; try reflexivity; try (intros H; discriminate H). }
  split. { vm_compute; intros H; discriminate H. }
  split. { vm_compute; intros _; right; right; reflexivity. }
  split. { vm_compute; split; intros H;
             [discriminate H | destruct H as [H1 _]; discriminate H1]. }
  split. { vm_compute; split; intros H; discriminate H. }
  split. { vm_compute; intros H; discriminate H. }
  split. { vm_compute; reflexivity. }
  split. { vm_compute; reflexivity. }
  split. { vm_compute; reflexivity. }
  split. { intros w [H1 H2]. apply byte_offset_w; assumption. }
  split. { vm_compute; reflexivity. }
  split. { vm_compute; reflexivity. }
  split. { vm_compute; reflexivity. }
  split. { vm_compute; reflexivity. }
  split. { vm_compute; reflexivity. }
  split. { cbn. apply riscv_names_BIJ. }
  split. { vm_compute; reflexivity. }
  split. { vm_compute; reflexivity. }
  split. { intro s. apply store_offset_ok. }
  split. { intro s. apply store_offset_ok. }
  intros n Hn. apply andb_true_iff. apply valid_imm_stack_alloc. exact Hn.
Qed.

(*! HOL "cakeml/compiler/backend/riscv/proofs/riscv_configProofScript.sml" "riscv_machine_config_ok" *)
Theorem riscv_machine_config_ok
    (mc : targetSem.machine_config 64 riscv_state riscv_proj_type) :
  is_riscv_machine_config mc -> init_defs.mc_conf_ok mc.
Proof.
  intros [Ht [Hlen [Hptr [Hlen2 [Hptr2 _]]]]].
  unfold init_defs.mc_conf_ok. rewrite Ht, Hlen, Hptr, Hlen2, Hptr2.
  split; [right; reflexivity|].
  split; [exact riscv_encoder_correct|].
  do 5 (split; [vm_compute; reflexivity|]).
  exact riscv_enc_ok.
Qed.

(*! HOL "cakeml/compiler/backend/riscv/proofs/riscv_configProofScript.sml" "riscv_init_ok" *)
Theorem riscv_init_ok
    (mc : targetSem.machine_config 64 riscv_state riscv_proj_type) :
  is_riscv_machine_config mc ->
  backendProof.mc_init_ok riscv_config riscv_backend_config mc.
Proof.
  intros [Ht [Hlen [Hptr [Hlen2 [Hptr2 Hcallee]]]]].
  unfold backendProof.mc_init_ok.
  rewrite Ht, Hlen, Hptr, Hlen2, Hptr2, Hcallee.
  do 12 (split; [vm_compute; first [reflexivity | intros H; discriminate H]|]).
  reflexivity.
Qed.
