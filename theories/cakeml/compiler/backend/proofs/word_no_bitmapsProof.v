(** * wordLang programs that do not use the bitmaps and the buffers

    Galette-only (no HOL original in the reference checkout).  [slots_ok]
    says that a wordLang program uses neither the store slots for the
    bitmaps and the code and data buffers ([bitmap_slot]) nor the
    instructions [StoreConsts], [DataBufferWrite] and [CodeBufferWrite].  The passes of
    [word_to_word] preserve this ([word_to_word_slots_ok]).

    It complements [wordConvs$not_created_subprogs], which covers the other
    instructions but has no case for these.  The proofs follow the
    [not_created_subprogs] proofs in [wordConvsProof]. *)
From Galette Require Import Base Classical.
From Galette.HOL.src.num.theories Require Import arithmetic.
From Galette.HOL.src.list.src Require Import list rich_list.
From Galette.HOL.src.coretypes Require Import option pair.
From Galette.HOL.src.n_bit Require Import words.
From Galette.HOL.src.sort Require Import sorting.
From Galette.HOL.src.finite_maps Require Import sptree.
From Galette.cakeml.misc Require Import misc.
From Galette.cakeml.compiler.encoders.asm Require Import asm.
From Galette.cakeml.compiler.backend.reg_alloc Require Import reg_alloc.
From Galette.cakeml.compiler.backend Require stackLang.
From Galette.cakeml.compiler.backend Require Import wordLang word_simp word_inst word_alloc
  word_unreach word_remove word_cse word_copy word_to_word.
From Galette.cakeml.compiler.backend.semantics Require Import wordConvs.
From Galette.cakeml.compiler.backend.proofs Require Import wordConvsProof stack_no_bitmapsProof.
Open Scope N_scope.

Section Defs.
Context {a : N}.

Fixpoint exp_slots_ok (e : exp a) : Prop :=
  match e with
  | Lookup name => ~ bitmap_slot name
  | Load e => exp_slots_ok e
  | Op _ es => (fix all (l : list (exp a)) : Prop :=
                  match l with [] => True | e :: l => exp_slots_ok e /\ all l end) es
  | Shift _ e1 e2 => exp_slots_ok e1 /\ exp_slots_ok e2
  | _ => True
  end.

Lemma exp_slots_ok_Op op es : exp_slots_ok (Op op es) <-> Forall exp_slots_ok es.
Proof.
  cbn [exp_slots_ok]; induction es as [|e es IH]; [split; [constructor|exact (fun _ => Logic.I)]|].
  rewrite IH; split; [intros [H1 H2]; constructor; assumption|intros H; inversion H; split; assumption].
Qed.

Fixpoint slots_ok (p : prog a) : Prop :=
  match p with
  | MustTerminate p => slots_ok p
  | Seq p1 p2 => slots_ok p1 /\ slots_ok p2
  | Loop _ c _ => slots_ok c
  | If _ _ _ p1 p2 => slots_ok p1 /\ slots_ok p2
  | Call r _ _ h =>
      match r with NONE => True | SOME (_, (_, (p, _))) => slots_ok p end /\
      match h with NONE => True | SOME (_, (p, _)) => slots_ok p end
  | Get _ name => ~ bitmap_slot name
  | Set_ name e => ~ bitmap_slot name /\ exp_slots_ok e
  | Assign _ e => exp_slots_ok e
  | Store e _ => exp_slots_ok e
  | ShareInst _ _ e => exp_slots_ok e
  | StoreConsts _ _ _ _ _ => False
  | DataBufferWrite _ _ => False
  | CodeBufferWrite _ _ => False
  | _ => True
  end.

(** *** [word_simp] *)

Lemma slots_ok_SmartSeq (p1 p2 : prog a) : slots_ok (SmartSeq p1 p2) <-> slots_ok p1 /\ slots_ok p2.
Proof. destruct p1; cbn [SmartSeq slots_ok]; tauto. Qed.

Lemma slots_ok_Seq_assoc (p1 p2 : prog a) : slots_ok (Seq_assoc p1 p2) <-> slots_ok p1 /\ slots_ok p2.
Proof.
  revert p1; induction p2 using prog_nested_ind; intros p0;
    cbn [Seq_assoc]; rewrite ?slots_ok_SmartSeq; cbn [slots_ok]; try tauto.
  - rewrite IHp2; cbn [slots_ok]; tauto.
  - destruct ret as [[? [? [? [? ?]]]]|], h as [[? [? [? ?]]]|];
      cbn [slots_ok] in *; rewrite ?H, ?H0; cbn [slots_ok]; tauto.
  - rewrite IHp2_2, IHp2_1; cbn [slots_ok]; tauto.
  - rewrite IHp2_1, IHp2_2; cbn [slots_ok]; tauto.
  - rewrite IHp2; cbn [slots_ok]; tauto.
Qed.

Lemma slots_ok_drop_consts cs ls (p : prog a) : slots_ok (SmartSeq (drop_consts cs ls) p) <-> slots_ok p.
Proof.
  rewrite slots_ok_SmartSeq.
  assert (H : slots_ok (@drop_consts a cs ls)).
  { induction ls as [|x ls IH]; [exact Logic.I|]; cbn [drop_consts].
    destruct (lookup x cs); [rewrite slots_ok_SmartSeq|]; cbn; auto. }
  tauto.
Qed.

Lemma Forall_exp_map (P : exp a -> Prop) f : forall es,
  (forall e, In e es -> P e -> P (f e)) -> Forall P es -> Forall P (MAP f es).
Proof.
  induction es as [|e es IH]; intros Hf H; [constructor|]. inversion H; subst.
  constructor; [apply Hf; [left; reflexivity|assumption]|apply IH; [intros; apply Hf; [right|]; assumption|assumption]].
Qed.

Lemma esize_In (e : exp a) es op : In e es -> (esize e < esize (Op op es))%nat.
Proof. cbn [esize];
  induction es as [|x es IH]; intros H; [contradiction|].
  unfold list_sum in *; destruct H as [->|H]; [cbn; lia|]. specialize (IH H). cbn in *. lia.
Qed.

Lemma const_fp_exp_ok (e : exp a) cs : exp_slots_ok e -> exp_slots_ok (const_fp_exp e cs).
Proof.
  induction e as [e IH] using exp_deep_ind; destruct e as [w|v|nm|e|op es|sh e1 e2]; intros H.
  - exact H.
  - cbn [const_fp_exp]; destruct (lookup v cs); exact Logic.I.
  - exact H.
  - exact H.
  - apply exp_slots_ok_Op in H. cbn [const_fp_exp].
    assert (HF : Forall exp_slots_ok (MAP (fun a0 => const_fp_exp a0 cs) es))
      by (apply Forall_exp_map; [intros e0 Hi; apply IH, esize_In, Hi|exact H]).
    destruct (strip_const _) as [ws|]; [|apply exp_slots_ok_Op; exact HF].
    destruct (word_op op ws); [exact Logic.I|]. apply exp_slots_ok_Op.
    clear; induction ws; constructor; [exact Logic.I|assumption].
  - destruct H as [H1 H2].
    assert (G1 : exp_slots_ok (const_fp_exp e1 cs)) by (apply IH; [cbn; lia|exact H1]).
    assert (G2 : exp_slots_ok (const_fp_exp e2 cs)) by (apply IH; [cbn; lia|exact H2]).
    cbn [const_fp_exp]. destruct (const_fp_exp e1 cs), (const_fp_exp e2 cs); try (split; assumption).
    destruct (word_sh _ _ _); [exact Logic.I|split; exact Logic.I].
Qed.

Ltac cfl_tac :=
  repeat (case_split; inv_eqs); inv_eqs;
  try match goal with
      | |- context [FST (const_fp_loop ?p ?c)] =>
          let E := fresh "E" in destruct (const_fp_loop p c) eqn:E; cbn [FST]
      end.

Lemma slots_ok_const_fp_loop (p : prog a) : forall cs p1 cs1,
  const_fp_loop p cs = (p1, cs1) -> slots_ok p -> slots_ok p1.
Proof.
  induction p using prog_nested_ind; intros cs p' cs' Hc Hp;
    cbn [const_fp_loop] in Hc; cfl_tac.
  all: rewrite ?slots_ok_drop_consts; cbn [slots_ok] in *;
    repeat match goal with
           | E : const_fp_exp ?e ?cs = _ |- _ =>
               let G := fresh "G" in
               assert (G : exp_slots_ok (const_fp_exp e cs)) by (apply const_fp_exp_ok; tauto);
               rewrite E in G; clear E
           end;
    intuition eauto using const_fp_exp_ok.
Qed.

Lemma slots_ok_const_fp (p : prog a) : slots_ok p -> slots_ok (const_fp p).
Proof.
  intros H; unfold const_fp; destruct (const_fp_loop p LN) eqn:E; cbn [FST].
  eapply slots_ok_const_fp_loop; eauto.
Qed.

Lemma slots_ok_hoist2 (p1 : prog a) : forall N0 interm dummy p2 p3,
  try_if_hoist2 N0 p1 interm dummy p2 = Some p3 ->
  slots_ok p1 -> slots_ok interm -> slots_ok p2 -> slots_ok p3.
Proof.
  induction p1 using prog_nested_ind;
    intros N0 interm dummy p2 p3 Hh H1 Hi H2; cbn [try_if_hoist2] in Hh;
    destruct (N0 =? 0); try discriminate Hh.
  - destruct (dest_If p1_2) as [[c' [l' [r' [b1 b2]]]]|] eqn:E.
    + apply dest_If_thm in E; subst p1_2.
      destruct (_ =? 0) in Hh; [discriminate Hh|].
      destruct (negb _) in Hh; [discriminate Hh|]. inv_eqs.
      cbn [slots_ok] in *; intuition.
      apply slots_ok_const_fp; cbn [slots_ok]; tauto.
    + destruct (is_simple p1_2) eqn:S; [|discriminate Hh].
      cbn [slots_ok] in H1.
      eapply IHp1_1; eauto; cbn [slots_ok]; tauto.
  - destruct (_ =? 0) in Hh; [discriminate Hh|].
    destruct (negb _) in Hh; [discriminate Hh|]. inv_eqs.
    cbn [slots_ok] in *.
    apply slots_ok_const_fp; cbn [slots_ok]; tauto.
Qed.

Lemma slots_ok_simp_duplicate_if (p : prog a) : slots_ok p -> slots_ok (simp_duplicate_if p).
Proof.
  induction p using prog_nested_ind; intros Hp; cbn [simp_duplicate_if]; cbn [slots_ok] in *; try tauto.
  all: try (destruct ret as [[? [? [? [? ?]]]]|], h as [[? [? [? ?]]]|]; cbn [slots_ok] in *; tauto).
  destruct (try_if_hoist1 (simp_duplicate_if p1) (simp_duplicate_if p2)) as [p3|] eqn:T.
  - apply slots_ok_Seq_assoc; split; [exact Logic.I|].
    unfold try_if_hoist1 in T.
    destruct (dest_If (simp_duplicate_if p2)) as [[c [l [r [b1 b2]]]]|] eqn:D; [|discriminate T].
    eapply slots_ok_hoist2; eauto; first [exact Logic.I|tauto].
  - cbn [slots_ok]; tauto.
Qed.

Lemma slots_ok_push_out_if (p : prog a) : slots_ok (push_out_if p) <-> slots_ok p.
Proof.
  unfold push_out_if; induction p using prog_nested_ind; cbn [push_out_if_aux]; try tauto.
  all: repeat (case_split; inv_eqs); cbn [FST slots_ok] in *; tauto.
Qed.

Lemma slots_ok_compile_exp (p : prog a) : slots_ok p -> slots_ok (word_simp.compile_exp p).
Proof.
  intros H; unfold word_simp.compile_exp.
  apply slots_ok_push_out_if, slots_ok_simp_duplicate_if, slots_ok_const_fp, slots_ok_Seq_assoc;
    split; [exact Logic.I|exact H].
Qed.

(** *** [word_inst] *)

Lemma pull_ops_ok op : forall xs acc : list (exp a),
  Forall exp_slots_ok xs -> Forall exp_slots_ok acc -> Forall exp_slots_ok (pull_ops op xs acc).
Proof.
  induction xs as [|x xs IH]; intros acc Hx Ha; [exact Ha|]. inversion Hx; subst; cbn [pull_ops].
  destruct x; try (apply IH; [assumption|constructor; assumption]).
  destruct (decide _); apply IH; try assumption; [|constructor; assumption].
  apply Forall_app; split; [eapply exp_slots_ok_Op; eassumption|exact Ha].
Qed.

Lemma convert_sub_ok (xs : list (exp a)) : Forall exp_slots_ok xs -> exp_slots_ok (convert_sub xs).
Proof.
  intros H; assert (G : exp_slots_ok (Op asm.Sub xs)) by (apply exp_slots_ok_Op; exact H).
  unfold convert_sub; repeat case_split; try exact G; cbn [exp_slots_ok] in *; tauto.
Qed.

Lemma op_consts_ok op : exp_slots_ok (@op_consts a op).
Proof. destruct op; exact Logic.I. Qed.

Lemma PARTITION_Forall {A} (P : A -> Prop) f (l l1 l2 : list A) :
  PARTITION f l = (l1, l2) -> Forall P l -> Forall P l2.
Proof.
  unfold PARTITION; intros E Hl.
  assert (G : forall l a1 a2, PART f l a1 a2 = (l1, l2) -> Forall P l -> Forall P a2 -> Forall P l2).
  { clear; induction l as [|x l IH]; intros a1 a2 E Hl Ha; cbn [PART] in E; [inversion E; subst; exact Ha|].
    inversion Hl; subst; destruct (f x); eapply IH; eauto. }
  eapply G; eauto.
Qed.

Lemma optimize_consts_ok op (xs : list (exp a)) : Forall exp_slots_ok xs -> exp_slots_ok (optimize_consts op xs).
Proof.
  intros H; unfold optimize_consts; destruct (PARTITION is_const xs) as [l1 l2] eqn:E.
  apply (PARTITION_Forall exp_slots_ok) in E; [|exact H].
  assert (G : exp_slots_ok (Op op l2)) by (apply exp_slots_ok_Op; exact E).
  destruct l1 as [|x l1]; [exact G|]. cbv zeta; unfold reduce_const.
  repeat (destruct (decide _)); try exact Logic.I; try (exact (conj Logic.I G)).
  destruct l2 as [|y [|z l2]]; [exact Logic.I|inversion E; assumption|exact G].
Qed.

Lemma pull_exp_ok (e : exp a) : exp_slots_ok e -> exp_slots_ok (pull_exp e).
Proof.
  induction e as [e IH] using exp_deep_ind; destruct e as [w|v|nm|e|op es|sh e1 e2]; intros H; try exact H.
  - cbn [pull_exp exp_slots_ok] in *; apply IH; [cbn; lia|exact H].
  - apply exp_slots_ok_Op in H.
    assert (HF : Forall exp_slots_ok (MAP pull_exp es))
      by (apply Forall_exp_map; [intros e0 Hi; apply IH, esize_In, Hi|exact H]).
    assert (Hg : exp_slots_ok (optimize_consts op (pull_ops op (MAP pull_exp es) [])))
      by (apply optimize_consts_ok, pull_ops_ok; [exact HF|constructor]).
    destruct op; try exact (convert_sub_ok _ HF);
      (destruct es as [|x [|y es]]; [apply op_consts_ok|inversion HF; assumption|exact Hg]).
  - destruct H as [H1 H2]; split; apply IH; first [assumption|cbn; lia].
Qed.

Lemma flatten_exp_ok (e : exp a) : exp_slots_ok e -> exp_slots_ok (flatten_exp e).
Proof.
  induction e as [e IH] using exp_deep_ind; destruct e as [w|v|nm|e|op es|sh e1 e2]; intros H; try exact H.
  - cbn [flatten_exp exp_slots_ok] in *; apply IH; [cbn; lia|exact H].
  - apply exp_slots_ok_Op in H.
    assert (HF : Forall exp_slots_ok (MAP flatten_exp es))
      by (apply Forall_exp_map; [intros e0 Hi; apply IH, esize_In, Hi|exact H]).
    destruct op; try (apply exp_slots_ok_Op; exact HF);
      (cbn [flatten_exp]; clear IH H; induction es as [|x es IHes]; [apply op_consts_ok|];
       inversion HF; subst; destruct es as [|y es]; [assumption|];
       split; [apply IHes; assumption|split; [assumption|exact Logic.I]]).
  - destruct H as [H1 H2]; split; apply IH; first [assumption|cbn; lia].
Qed.

Ltac isel_ih :=
  repeat match goal with
  | IH : forall e', (esize e' < esize ?e)%nat -> _ |- context [inst_select_exp ?c ?t1 ?t2 ?x] =>
      lazymatch goal with
      | _ : context [inst_select_exp c t1 t2 x] |- _ => fail
      | _ => pose proof (IH x ltac:(cbn; lia) t1 t2)
      end
  end.

Lemma inst_select_exp_slots_ok c (e : exp a) : forall tar temp,
  exp_slots_ok e -> slots_ok (inst_select_exp c tar temp e).
Proof.
  induction e using exp_deep_ind; intros tar temp He.
  destruct e; cbn [inst_select_exp]; repeat case_split; isel_ih;
    cbn [slots_ok exp_slots_ok] in *; tauto.
Qed.

Lemma inst_select_slots_ok c n (p : prog a) : slots_ok p -> slots_ok (inst_select c n p).
Proof.
  induction p using prog_nested_ind; intros Hp; cbn [inst_select]; cbv zeta.
  all: repeat match goal with
       | |- context [flatten_exp (pull_exp ?e)] =>
           let G := fresh "G" in
           assert (G : exp_slots_ok (flatten_exp (pull_exp e)))
             by (apply flatten_exp_ok, pull_exp_ok; cbn [slots_ok] in Hp; tauto);
           revert G; generalize (flatten_exp (pull_exp e)); intros ? G
       end.
  all: repeat case_split; cbn [slots_ok exp_slots_ok] in *;
    repeat split; try tauto; try (apply inst_select_exp_slots_ok; cbn [exp_slots_ok]; tauto).
Qed.

(** *** [word_alloc] *)

Lemma simple_slots_ok (p : prog a) : simple_prog p -> slots_ok p.
Proof. induction 1; cbn; auto. Qed.

Lemma ssa_exp_ok f (e : exp a) : exp_slots_ok e -> exp_slots_ok (ssa_cc_trans_exp f e).
Proof.
  induction e as [e IH] using exp_deep_ind; destruct e as [w|v|nm|e|op es|sh e1 e2]; intros H; try exact H.
  - exact (IH e ltac:(cbn; lia) H).
  - apply exp_slots_ok_Op in H; apply exp_slots_ok_Op.
    apply Forall_exp_map; [intros e0 Hi; apply IH, esize_In, Hi|exact H].
  - destruct H as [H1 H2]; split; [exact (IH e1 ltac:(cbn; lia) H1)|exact (IH e2 ltac:(cbn; lia) H2)].
Qed.

Lemma colour_exp_ok f (e : exp a) : exp_slots_ok e -> exp_slots_ok (apply_colour_exp f e).
Proof.
  induction e as [e IH] using exp_deep_ind; destruct e as [w|v|nm|e|op es|sh e1 e2]; intros H; try exact H.
  - exact (IH e ltac:(cbn; lia) H).
  - apply exp_slots_ok_Op in H; apply exp_slots_ok_Op.
    apply Forall_exp_map; [intros e0 Hi; apply IH, esize_In, Hi|exact H].
  - destruct H as [H1 H2]; split; [exact (IH e1 ltac:(cbn; lia) H1)|exact (IH e2 ltac:(cbn; lia) H2)].
Qed.

Ltac ssa_simple :=
  repeat match goal with
  | E : ssa_cc_trans_inst _ _ _ = (?p, _) |- _ =>
      let S := fresh "S" in pose proof (ssa_cc_trans_inst_simple _ _ _ _ _ E) as S; clear E
  | E : list_next_var_rename_move _ _ _ = (?p, _) |- _ =>
      let S := fresh "S" in pose proof (lnvrm_simple _ _ _ _ _ E) as S; clear E
  | E : loop_setup _ _ _ _ = (?p, _) |- _ =>
      let S := fresh "S" in pose proof (loop_setup_simple _ _ _ _ _ _ E) as S; clear E
  | E : fix_inconsistencies _ _ _ _ = (?p, (?q, _)) |- _ =>
      let S := fresh "S" in pose proof (fix_inconsistencies_simple _ _ _ _ _ _ _ E) as S;
      destruct S; clear E
  end.

Lemma ssa_cc_trans_slots_ok (p : prog a) : slots_ok p -> forall ssa n lt p' ssa' na,
  ssa_cc_trans p ssa n lt = (p', (ssa', na)) -> slots_ok p'.
Proof.
  induction p using prog_nested_ind; intros Hp ssa n0 lt prog' ssa' na Hc;
    cbn [ssa_cc_trans] in Hc; repeat (case_split; inv_eqs); inv_eqs; ssa_simple.
  all: repeat match goal with
         | IH : slots_ok ?q -> forall s n l x y z, ssa_cc_trans ?q s n l = (x, (y, z)) -> _,
           E : ssa_cc_trans ?q _ _ _ = (_, (_, _)) |- _ =>
             cbn [slots_ok] in Hp; specialize (IH ltac:(tauto) _ _ _ _ _ _ E)
         end.
  all: repeat match goal with S : simple_prog ?q |- _ => pose proof (simple_slots_ok _ S); clear S end.
  all: cbn [slots_ok] in *; try tauto.
  all: repeat split; try tauto;
    first [apply simple_slots_ok, ssa_reconcile_simple|apply ssa_exp_ok; tauto
          |apply (ssa_exp_ok _ (Op _ _)); tauto|idtac].
Qed.

Lemma full_ssa_slots_ok n (p : prog a) : slots_ok p -> slots_ok (full_ssa_cc_trans n p).
Proof.
  intros H; unfold full_ssa_cc_trans, setup_ssa.
  destruct (list_next_var_rename _ _ _) as [x [y z]].
  destruct (ssa_cc_trans p y z []) as [p' [r1 r2]] eqn:E; cbn [slots_ok].
  split; [exact Logic.I|eapply ssa_cc_trans_slots_ok; eauto].
Qed.

Lemma apply_colour_slots_ok f (p : prog a) : slots_ok p -> slots_ok (apply_colour f p).
Proof.
  induction p using prog_nested_ind; cbn [apply_colour]; repeat (case_split; inv_eqs); inv_eqs.
  all: intros; cbn [slots_ok] in *; intuition eauto using colour_exp_ok.
Qed.

Lemma word_alloc_slots_ok n (c : asm_config a) alg k (p : prog a) cl : slots_ok p -> slots_ok (word_alloc n c alg k p cl).
Proof.
  intros H; destruct (word_alloc_cases n c alg k p cl) as [->|[f ->]]; [exact H|apply apply_colour_slots_ok, H].
Qed.

(** *** The other passes *)

Ltac fst_ih_rd :=
  repeat match goal with
  | E : remove_dead ?q ?l ?n ?t = _,
    IH : forall (l' : num_set) (n' : list stackLang.store_name) (t' : list (num_set * num_set)), _ |- _ =>
      let T := fresh "T" in pose proof (IH l n t) as T;
      lazymatch type of T with
      | context [remove_dead q l n t] => rewrite E in T; cbn [FST] in T; clear IH
      | _ => clear T; fail
      end
  end;
  repeat match goal with
         | H : is_Skip ?x = true |- _ => apply is_Skip_true in H; subst x
         | H : is_Skip _ && is_Skip _ = true |- _ => apply andb_prop in H; destruct H
         end.

Lemma remove_dead_slots_ok (p : prog a) : forall live nlive lt,
  slots_ok p -> slots_ok (FST (remove_dead p live nlive lt)).
Proof.
  induction p using prog_nested_ind; intros live nlive lt; cbn [remove_dead];
    repeat (case_split; inv_eqs); inv_eqs; fst_ih_rd; cbn [FST].
  all: intros; cbn [slots_ok] in *; intuition eauto.
Qed.

Ltac cse_shape :=
  repeat match goal with
  | E : word_cseInst _ _ = (_, _) |- _ => apply word_cseInst_shape in E as [->|[? [? ->]]]
  | E : add_to_data_aux _ _ _ _ = (_, _) |- _ => apply add_to_data_aux_shape in E as [->|[? ->]]
  end.

Ltac use_ih2 :=
  repeat match goal with
  | IH : forall d x y, word_cse d ?q = (x, y) -> _, E : word_cse ?d0 ?q = (?x0, ?y0) |- _ =>
      specialize (IH _ _ _ E)
  end.

Lemma word_cse_slots_ok (p : prog a) : forall data d1 p1,
  word_cse data p = (d1, p1) -> slots_ok p -> slots_ok p1.
Proof.
  induction p using prog_nested_ind; intros data dd1 pp1 Hc; cbn [word_cse] in Hc;
    repeat (case_split; inv_eqs); inv_eqs; cse_shape; use_ih2.
  all: intros; cbn [slots_ok] in *; intuition eauto.
Qed.

Ltac cp_ih :=
  repeat match goal with
  | E : copy_prop_prog ?q ?c = _, IH : forall cs : copy_state, _ |- _ =>
      let T := fresh "T" in pose proof (IH c) as T;
      lazymatch type of T with
      | context [copy_prop_prog q c] => rewrite E in T; cbn [FST SND] in T; clear IH
      | _ => clear T; fail
      end
  end.

Ltac cp_shape :=
  try match goal with
      | |- context [copy_prop_inst ?i ?c] =>
          let E := fresh "E" in destruct (copy_prop_inst i c) eqn:E; cbn [FST];
          apply copy_prop_inst_shape in E as [->|[? ->]]
      end.

Lemma copy_prop_share_ok (e : exp a) cs : exp_slots_ok e -> exp_slots_ok (copy_prop_share e cs).
Proof. intros H; unfold copy_prop_share; repeat case_split; exact H. Qed.

Lemma copy_prop_slots_ok (p : prog a) : forall cs, slots_ok p -> slots_ok (FST (copy_prop_prog p cs)).
Proof.
  induction p using prog_nested_ind; intros cs; cbn [copy_prop_prog];
    repeat (case_split; inv_eqs); inv_eqs; cp_ih; cbn [FST].
  all: cp_shape; intros; cbn [slots_ok] in *; intuition eauto using copy_prop_share_ok.
Qed.

Lemma three_to_two_slots_ok b (p : prog a) : slots_ok p -> slots_ok (three_to_two_reg_prog b p).
Proof.
  destruct b; [|auto]; unfold three_to_two_reg_prog.
  induction p using prog_nested_ind; cbn [three_to_two_reg]; repeat (case_split; inv_eqs); inv_eqs.
  all: intros; cbn [slots_ok] in *; intuition eauto.
Qed.

Lemma SimpSeq_slots_ok (ps qs : prog a) : slots_ok ps -> slots_ok qs -> slots_ok (SimpSeq ps qs).
Proof.
  intros H1 H2; destruct (SimpSeq_cases ps qs) as
    [->|[->|[->|(? & ? & ? & ? & ? & -> & [[-> ->]| ->] & [->| ->])]]]; cbn [slots_ok] in *; tauto.
Qed.

Lemma Seq_assoc_right_slots_ok (ps : prog a) : forall qs,
  slots_ok ps -> slots_ok qs -> slots_ok (Seq_assoc_right ps qs).
Proof.
  induction ps using prog_nested_ind; intros qs H1 H2;
  try match goal with
      | |- context [Seq_assoc_right (Call ?r _ _ ?h) _] =>
          destruct r as [[? [? [? [? ?]]]]|]; [destruct h as [[? [? [? ?]]]|]|]
      end;
  cbn [Seq_assoc_right slots_ok] in *.
  all: repeat first
    [ tauto | apply SimpSeq_slots_ok
    | match goal with IH : forall qs, slots_ok ?q -> _ |- slots_ok (Seq_assoc_right ?q _) => apply IH end
    | progress cbn [slots_ok] in * | split ].
Qed.

Lemma remove_unreach_slots_ok (p : prog a) : slots_ok p -> slots_ok (remove_unreach p).
Proof. intros H; exact (Seq_assoc_right_slots_ok p Skip H Logic.I). Qed.

Lemma remove_must_terminate_slots_ok (p : prog a) : slots_ok p -> slots_ok (remove_must_terminate p).
Proof.
  induction p using prog_nested_ind; cbn [remove_must_terminate]; repeat (case_split; inv_eqs); inv_eqs.
  all: intros; cbn [slots_ok] in *; intuition eauto.
Qed.

Lemma remove_must_terminate_not_created P (p : prog a) :
  not_created_subprogs P p -> not_created_subprogs P (remove_must_terminate p).
Proof.
  induction p using prog_nested_ind; cbn [remove_must_terminate]; repeat (case_split; inv_eqs); inv_eqs.
  all: intros; cbn [not_created_subprogs] in *; intuition eauto.
Qed.

(** *** [word_to_word] *)

Lemma compile_single_slots_ok t rc alg (c : asm_config a) (x : (N * (N * prog a)) * option (num_map N)) :
  slots_ok (SND (SND (FST x))) -> slots_ok (SND (SND (compile_single t rc alg c x))).
Proof.
  destruct x as [[n [m p]] o]; intros H; cbn [FST SND] in H; unfold compile_single; cbn [SND].
  apply word_alloc_slots_ok, remove_dead_slots_ok, remove_unreach_slots_ok, three_to_two_slots_ok.
  apply copy_prop_slots_ok. unfold word_common_subexp_elim.
  destruct (word_cse empty_data _) as [d q] eqn:E. apply (word_cse_slots_ok _ _ _ _ E).
  apply remove_dead_slots_ok, full_ssa_slots_ok, inst_select_slots_ok, slots_ok_compile_exp, H.
Qed.

Theorem word_to_word_slots_ok P wc (ac : asm_config a) ps col ps' :
  word_to_word.compile wc ac ps = (col, ps') ->
  Forall (fun '(_, (_, p)) => slots_ok p /\ not_created_subprogs P p) ps ->
  Forall (fun '(_, (_, p)) => slots_ok p /\ not_created_subprogs P p) ps'.
Proof.
  unfold word_to_word.compile; intros E H.
  destruct (next_n_oracle _ _) as [os col0]; injection E as _ <-.
  rewrite Forall_map, Forall_forall; intros [[n [m p]] o] Hin.
  assert (Hp : In (n, (m, p)) ps).
  { clear H; revert os Hin; induction ps as [|q ps IH]; intros [|o0 os] Hin; try contradiction.
    destruct Hin as [Hin|Hin]; [left; congruence|right; exact (IH _ Hin)]. }
  rewrite Forall_forall in H; destruct (H _ Hp) as [H1 H2].
  unfold full_compile_single.
  pose proof (compile_single_slots_ok (two_reg_arith ac) (reg_count ac - (5 + LENGTH (avoid_regs ac)))
                (reg_alg wc) ac ((n, (m, p)), o) H1) as G1.
  pose proof (compile_single_not_created_subprogs P (two_reg_arith ac) (reg_count ac - (5 + LENGTH (avoid_regs ac)))
                (reg_alg wc) ac ((n, (m, p)), o) H2) as G2.
  destruct (compile_single _ _ _ _ _) as [n1 [m1 p1]]; cbn [SND] in G1, G2.
  split; [apply remove_must_terminate_slots_ok, G1|apply remove_must_terminate_not_created, G2].
Qed.

End Defs.
