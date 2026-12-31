(** * CakeML Pancake [pan_commonProps]: common properties for the Pancake ILs

    Port of [cakeml/pancake/semantics/pan_commonPropsScript.sml].

    Carrier notes: HOL's [MEM] is the boolean [MEM]; list indices are [N]
    ([EL], [TAKE], [DROP], [LENGTH]); [set] is [LIST_TO_SET].

    Statement notes: the variable [n] of [map_flookup_fupdate_zip_not_mem]
    is unused in HOL too. *)

From Galette.HOL.src.finite_maps Require Import sptree.
From Galette Require Import Base Classical.
From Galette.HOL.src.num.theories Require Import arithmetic.
From Galette.HOL.src.list.src Require Import list rich_list.
From Galette.HOL.src.list.src.list Require Import extra list_to_set map3.
From Galette.HOL.src.combin Require Import combin.
From Galette.HOL.src.coretypes Require Import option pair.
From Galette.HOL.src.n_bit Require Import words.
From Galette.HOL.src.pred_set.src Require Import pred_set.
From Galette.HOL.src.pred_set.src.pred_set Require Import max_set.
From Galette.HOL.src.finite_maps Require Import finite_map alist.
From Galette.cakeml.pancake Require Import pan_common.
Open Scope N_scope.
Local Open Scope fmap_scope.

(** ** Galette-only list helpers (bridging [N]-indexed HOL list operations
    and [Stdlib.List]). *)
Section Helpers.
Context {A : Type}.

Lemma EL_cons_pos `{Inhabited A} (n : N) (x : A) l :
  0 < n -> EL n (x :: l) = EL (n - 1) l.
Proof.
  intros Hn; replace n with (N.succ (n - 1)) at 1 by lia; rewrite EL_SUC; reflexivity.
Qed.

Lemma EL_cons_0 `{Inhabited A} (x : A) l : EL 0 (x :: l) = x.
Proof. reflexivity. Qed.

Lemma LENGTH_cons (x : A) l : LENGTH (x :: l) = LENGTH l + 1.
Proof. rewrite !LENGTH_length; cbn [length]; lia. Qed.

Lemma MEM_true_iff `{EqDecision A} (x : A) l : MEM x l = true <-> In x l.
Proof. apply MEM_In. Qed.

End Helpers.

Section Props.
Context {A B : Type}.

(*! HOL "cakeml/pancake/semantics/pan_commonPropsScript.sml" "ctxt_max_def" *)
Definition ctxt_max {K C} (n : N) (fm : fmap K (C * list N)) : Prop :=
  0 <= n /\
  (forall v a xs, FLOOKUP fm v = SOME (a, xs) -> forall x, is_true (MEM x xs) -> x <= n).

(*! HOL "cakeml/pancake/semantics/pan_commonPropsScript.sml" "no_overlap_def" *)
Definition no_overlap {K C D} `{EqDecision D} (fm : fmap K (C * list D)) : Prop :=
  (forall x a xs, FLOOKUP fm x = SOME (a, xs) -> is_true (ALL_DISTINCT xs)) /\
  (forall x y a b xs ys,
     FLOOKUP fm x = SOME (a, xs) /\
     FLOOKUP fm y = SOME (b, ys) /\
     ~ DISJOINT (set xs) (set ys) -> x = y).

(*! HOL "cakeml/pancake/semantics/pan_commonPropsScript.sml" "opt_mmap_eq_some" *)
Theorem opt_mmap_eq_some : forall (xs : list A) (f : A -> option B) ys,
  OPT_MMAP f xs = SOME ys <-> MAP f xs = MAP SOME ys.
Proof.
  induction xs as [|x xs IH]; intros f ys; cbn.
  - destruct ys; cbn; split; congruence.
  - destruct (f x) as [y|] eqn:Ef; cbn.
    + destruct (OPT_MMAP f xs) as [zs|] eqn:Eo; cbn.
      * split; intros H.
        -- injection H as <-; cbn; f_equal; apply IH; exact Eo.
        -- destruct ys as [|y' ys]; cbn in H; [discriminate|].
           injection H as -> H; apply IH in H; congruence.
      * split; intros H; [discriminate|].
        destruct ys as [|y' ys]; cbn in H; [discriminate|].
        injection H as _ H; apply IH in H; congruence.
    + split; intros H; [discriminate|].
      destruct ys; cbn in H; discriminate.
Qed.

(*! HOL "cakeml/pancake/semantics/pan_commonPropsScript.sml" "map_append_eq_drop" *)
Theorem map_append_eq_drop : forall (xs : list A) (ys zs : list B) f,
  MAP f xs = ys ++ zs -> MAP f (DROP (LENGTH ys) xs) = zs.
Proof.
  intros xs ys zs f H; rewrite DROP_skipn, LENGTH_length, Nat2N.id.
  revert xs H; induction ys as [|y ys IH]; intros xs H; [exact H|].
  destruct xs as [|x xs]; cbn in H; [discriminate|]. injection H as _ H.
  cbn [length skipn]; apply IH, H.
Qed.

(*! HOL "cakeml/pancake/semantics/pan_commonPropsScript.sml" "opt_mmap_mem_func" *)
Theorem opt_mmap_mem_func : forall (l : list A) (f : A -> option B) n g `{EqDecision A},
  OPT_MMAP f l = SOME n /\ is_true (MEM g l) -> exists m, f g = SOME m.
Proof.
  induction l as [|x l IH]; intros f n g ? [H Hm]; [discriminate|].
  cbn in H, Hm. destruct (f x) as [y|] eqn:Ef; [|discriminate]; cbn in H.
  destruct (OPT_MMAP f l) as [ys|] eqn:Eo; [|discriminate].
  destruct (decide (g = x)) as [->|Hne]; [eauto|].
  unfold is_true in Hm; apply Bool.orb_true_iff in Hm as [Hm|Hm].
  - apply bool_decide_spec in Hm; congruence.
  - eapply IH; eauto.
Qed.

(*! HOL "cakeml/pancake/semantics/pan_commonPropsScript.sml" "opt_mmap_mem_defined" *)
Theorem opt_mmap_mem_defined : forall (l : list A) (f : A -> option B) m e n
    `{EqDecision A} `{EqDecision B},
  OPT_MMAP f l = SOME m /\ is_true (MEM e l) /\ f e = SOME n -> is_true (MEM n m).
Proof.
  induction l as [|x l IH]; intros f m e n ? ? [H [Hm He]]; [discriminate|].
  cbn in H, Hm. destruct (f x) as [y|] eqn:Ef; [|discriminate]; cbn in H.
  destruct (OPT_MMAP f l) as [ys|] eqn:Eo; [|discriminate]; cbn in H.
  injection H as <-. unfold is_true in *; cbn.
  apply Bool.orb_true_iff in Hm as [Hm|Hm].
  - apply bool_decide_spec in Hm; subst; rewrite Ef in He; injection He as ->.
    apply Bool.orb_true_iff; left; apply bool_decide_spec; reflexivity.
  - apply Bool.orb_true_iff; right; eapply IH; eauto.
Qed.

(*! HOL "cakeml/pancake/semantics/pan_commonPropsScript.sml" "opt_mmap_el" *)
Theorem opt_mmap_el : forall (l : list A) (f : A -> option B) x n
    `{Inhabited A} `{Inhabited B},
  OPT_MMAP f l = SOME x /\ n < LENGTH l -> f (EL n l) = SOME (EL n x).
Proof.
  induction l as [|y l IH]; intros f x n ? ? [H Hn]; [cbn in Hn; lia|].
  cbn in H. destruct (f y) as [z|] eqn:Ef; [|discriminate]; cbn in H.
  destruct (OPT_MMAP f l) as [zs|] eqn:Eo; [|discriminate]; cbn in H.
  injection H as <-.
  destruct (N.eq_dec n 0) as [->|Hn0].
  - rewrite !EL_cons_0; exact Ef.
  - rewrite !EL_cons_pos by lia. apply IH; split; [exact Eo|].
    rewrite LENGTH_cons in Hn; lia.
Qed.

(*! HOL "cakeml/pancake/semantics/pan_commonPropsScript.sml" "opt_mmap_length_eq" *)
Theorem opt_mmap_length_eq : forall (l : list A) (f : A -> option B) n,
  OPT_MMAP f l = SOME n -> LENGTH l = LENGTH n.
Proof.
  induction l as [|y l IH]; intros f n H; cbn in H.
  - injection H as <-; reflexivity.
  - destruct (f y) as [z|]; [|discriminate]; cbn in H.
    destruct (OPT_MMAP f l) as [zs|] eqn:Eo; [|discriminate]; cbn in H.
    injection H as <-. rewrite !LENGTH_cons, (IH f zs Eo); reflexivity.
Qed.

(*! HOL "cakeml/pancake/semantics/pan_commonPropsScript.sml" "opt_mmap_opt_map" *)
Theorem opt_mmap_opt_map : forall {C} (l : list A) (f : A -> option B) n (g : B -> C),
  OPT_MMAP f l = SOME n -> OPT_MMAP (fun a => OPTION_MAP g (f a)) l = SOME (MAP g n).
Proof.
  intros C; induction l as [|y l IH]; intros f n g H; cbn in H.
  - injection H as <-; reflexivity.
  - destruct (f y) as [z|] eqn:Ef; [|discriminate]; cbn in H.
    destruct (OPT_MMAP f l) as [zs|] eqn:Eo; [|discriminate]; cbn in H.
    injection H as <-. cbn. rewrite Ef; cbn. rewrite (IH f zs g Eo); reflexivity.
Qed.

(*! HOL "cakeml/pancake/semantics/pan_commonPropsScript.sml" "map_the_some_cancel" *)
Theorem map_the_some_cancel : forall `{Inhabited A} (xs : list A), MAP (THE ∘ SOME) xs = xs.
Proof. intros ?; induction xs as [|x xs IH]; cbn in *; [reflexivity|]; rewrite IH; reflexivity. Qed.

(*! HOL "cakeml/pancake/semantics/pan_commonPropsScript.sml" "map_some_the_map" *)
Theorem map_some_the_map : forall `{Inhabited B} (xs : list A) (ys : list B) f,
  MAP f xs = MAP SOME ys -> MAP (fun n => THE (f n)) xs = ys.
Proof.
  intros Hinh; induction xs as [|x xs IH]; intros ys f H; destruct ys as [|y ys]; cbn in *;
    try discriminate; [reflexivity|].
  injection H as H1 H2; rewrite H1, (IH ys f H2); reflexivity.
Qed.

(*! HOL "cakeml/pancake/semantics/pan_commonPropsScript.sml" "set_eq_membership" *)
Theorem set_eq_membership : forall (a b : A -> Prop) x, a = b /\ x IN a -> x IN b.
Proof. intros a b x [-> H]; exact H. Qed.

(*! HOL "cakeml/pancake/semantics/pan_commonPropsScript.sml" "el_reduc_tl" *)
Theorem el_reduc_tl : forall (l : list A) n `{Inhabited A},
  0 < n /\ n < LENGTH l -> EL n l = EL (n - 1) (TL l).
Proof.
  intros l n ? [H0 H1]; destruct l as [|x l]; [cbn in H1; lia|].
  rewrite EL_cons_pos by lia; reflexivity.
Qed.

End Props.

Section ListProps.
Context {A : Type} {HdecA : EqDecision A}.

Lemma ALL_DISTINCT_NoDup (l : list A) : is_true (ALL_DISTINCT l) <-> NoDup l.
Proof.
  unfold is_true; induction l as [|x l IH]; cbn.
  - split; [constructor|reflexivity].
  - rewrite Bool.andb_true_iff, IH, Bool.negb_true_iff.
    split.
    + intros [Hm Hn]; constructor; [|exact Hn].
      intros Hi; apply MEM_In in Hi; congruence.
    + intros Hn; inversion Hn as [|? ? Hni Hnd]; subst; split; [|exact Hnd].
      destruct (MEM x l) eqn:E; [|reflexivity]. apply MEM_In in E; tauto.
Qed.

Lemma DISJOINT_set_iff (xs ys : list A) :
  DISJOINT (set xs) (set ys) <-> (forall x, In x xs -> ~ In x ys).
Proof.
  unfold DISJOINT; split.
  - intros H x Hx Hy.
    assert (Hc : pred_set.INTER (set xs) (set ys) x) by (split; apply IN_set; assumption).
    rewrite H in Hc; exact Hc.
  - intros H; apply functional_extensionality; intros x; apply propositional_extensionality.
    split; [|intros []].
    intros [Hx Hy]; apply (H x); apply IN_set; assumption.
Qed.

(*! HOL "cakeml/pancake/semantics/pan_commonPropsScript.sml" "distinct_lists_eq_disjoint" *)
Theorem distinct_lists_eq_disjoint : forall xs ys : list A,
  is_true (distinct_lists xs ys) <-> DISJOINT (set xs) (set ys).
Proof.
  intros xs ys; rewrite DISJOINT_set_iff; unfold distinct_lists, is_true.
  rewrite EVERY_Forall, Forall_forall; split; intros H x Hx; specialize (H x Hx).
  - rewrite Bool.negb_true_iff in H; intros Hy; apply MEM_In in Hy; congruence.
  - rewrite Bool.negb_true_iff; destruct (MEM x ys) eqn:E; [|reflexivity].
    apply MEM_In in E; tauto.
Qed.

Lemma distinct_lists_iff (xs ys : list A) :
  is_true (distinct_lists xs ys) <-> (forall x, In x xs -> ~ In x ys).
Proof. rewrite distinct_lists_eq_disjoint; apply DISJOINT_set_iff. Qed.

Lemma NoDup_app_disj (xs ys : list A) :
  NoDup (xs ++ ys) -> forall x, In x xs -> ~ In x ys.
Proof.
  induction xs as [|z xs IH]; intros H x Hx; [destruct Hx|].
  cbn in H; inversion H as [|? ? Hn Hd]; subst.
  destruct Hx as [<-|Hx]; [intros Hy; apply Hn, in_or_app; right; exact Hy|].
  apply IH; assumption.
Qed.

(*! HOL "cakeml/pancake/semantics/pan_commonPropsScript.sml" "distinct_lists_append" *)
Theorem distinct_lists_append : forall xs ys : list A,
  is_true (ALL_DISTINCT (xs ++ ys)) -> is_true (distinct_lists xs ys).
Proof.
  intros xs ys H; apply ALL_DISTINCT_NoDup in H; apply distinct_lists_iff.
  apply NoDup_app_disj, H.
Qed.

(*! HOL "cakeml/pancake/semantics/pan_commonPropsScript.sml" "distinct_lists_commutes" *)
Theorem distinct_lists_commutes : forall xs ys : list A,
  distinct_lists xs ys = distinct_lists ys xs.
Proof.
  intros xs ys; apply Bool.eq_true_iff_eq; fold (is_true (distinct_lists xs ys)) (is_true (distinct_lists ys xs)).
  rewrite !distinct_lists_iff; split; intros H x H1 H2; exact (H x H2 H1).
Qed.

(*! HOL "cakeml/pancake/semantics/pan_commonPropsScript.sml" "distinct_lists_cons" *)
Theorem distinct_lists_cons : forall ns xs ys zs : list A,
  is_true (distinct_lists (ns ++ xs) (ys ++ zs)) -> is_true (distinct_lists xs zs).
Proof.
  intros ns xs ys zs; rewrite !distinct_lists_iff; intros H x H1 H2.
  apply (H x); apply in_or_app; right; assumption.
Qed.

(*! HOL "cakeml/pancake/semantics/pan_commonPropsScript.sml" "distinct_lists_simp_cons" *)
Theorem distinct_lists_simp_cons : forall (xs : list A) y ys,
  is_true (distinct_lists xs (y :: ys)) -> is_true (distinct_lists xs ys).
Proof.
  intros xs y ys; rewrite !distinct_lists_iff; intros H x H1 H2.
  apply (H x H1); right; exact H2.
Qed.

(*! HOL "cakeml/pancake/semantics/pan_commonPropsScript.sml" "distinct_lists_append_intro" *)
Theorem distinct_lists_append_intro : forall xs ys zs : list A,
  is_true (distinct_lists xs ys) /\ is_true (distinct_lists xs zs) ->
  is_true (distinct_lists xs (ys ++ zs)).
Proof.
  intros xs ys zs; rewrite !distinct_lists_iff; intros [H1 H2] x Hx Hy.
  apply in_app_or in Hy as [Hy|Hy]; [exact (H1 x Hx Hy)|exact (H2 x Hx Hy)].
Qed.

(*! HOL "cakeml/pancake/semantics/pan_commonPropsScript.sml" "distinct_lists_append_right_elim" *)
Theorem distinct_lists_append_right_elim : forall xs ys zs : list A,
  is_true (distinct_lists xs (ys ++ zs)) ->
  is_true (distinct_lists xs ys) /\ is_true (distinct_lists xs zs).
Proof.
  intros xs ys zs; rewrite !distinct_lists_iff; intros H; split; intros x Hx Hy;
    apply (H x Hx), in_or_app; tauto.
Qed.

Lemma In_firstn (x : A) n l : In x (firstn n l) -> In x l.
Proof. intros H; rewrite <- (firstn_skipn n l); apply in_or_app; left; exact H. Qed.

Lemma In_skipn (x : A) n l : In x (skipn n l) -> In x l.
Proof. intros H; rewrite <- (firstn_skipn n l); apply in_or_app; right; exact H. Qed.

(*! HOL "cakeml/pancake/semantics/pan_commonPropsScript.sml" "all_distinct_take" *)
Theorem all_distinct_take : forall (ns : list A) n,
  is_true (ALL_DISTINCT ns) /\ n <= LENGTH ns -> is_true (ALL_DISTINCT (TAKE n ns)).
Proof.
  intros ns n [H _]; rewrite ALL_DISTINCT_NoDup in *; rewrite TAKE_firstn.
  rewrite <- (firstn_skipn (N.to_nat n) ns) in H; eapply NoDup_app_remove_r; exact H.
Qed.

(*! HOL "cakeml/pancake/semantics/pan_commonPropsScript.sml" "all_distinct_drop" *)
Theorem all_distinct_drop : forall (ns : list A) n,
  is_true (ALL_DISTINCT ns) /\ n <= LENGTH ns -> is_true (ALL_DISTINCT (DROP n ns)).
Proof.
  intros ns n [H _]; rewrite ALL_DISTINCT_NoDup in *; rewrite DROP_skipn.
  rewrite <- (firstn_skipn (N.to_nat n) ns) in H; eapply NoDup_app_remove_l; exact H.
Qed.

Lemma skipn_add_firstn_disj (n m p : nat) (ns : list A) :
  NoDup ns -> forall x, In x (firstn n ns) -> ~ In x (firstn p (skipn (n + m) ns)).
Proof.
  intros H x H1 H2.
  rewrite <- (firstn_skipn n ns) in H.
  apply In_firstn in H2. rewrite Nat.add_comm, <- skipn_skipn in H2. apply In_skipn in H2.
  exact (NoDup_app_disj _ _ H x H1 H2).
Qed.

(*! HOL "cakeml/pancake/semantics/pan_commonPropsScript.sml" "disjoint_take_drop_sum" *)
Theorem disjoint_take_drop_sum : forall n m p (ns : list A),
  is_true (ALL_DISTINCT ns) ->
  DISJOINT (set (TAKE n ns)) (set (TAKE p (DROP (n + m) ns))).
Proof.
  intros n m p ns H; apply ALL_DISTINCT_NoDup in H; apply DISJOINT_set_iff.
  rewrite !TAKE_firstn, DROP_skipn, N2Nat.inj_add. apply skipn_add_firstn_disj, H.
Qed.

(*! HOL "cakeml/pancake/semantics/pan_commonPropsScript.sml" "disjoint_drop_take_sum" *)
Theorem disjoint_drop_take_sum : forall n m p (ns : list A),
  is_true (ALL_DISTINCT ns) ->
  DISJOINT (set (TAKE p (DROP (n + m) ns))) (set (TAKE n ns)).
Proof.
  intros n m p ns H; apply ALL_DISTINCT_NoDup in H; apply DISJOINT_set_iff.
  rewrite !TAKE_firstn, DROP_skipn, N2Nat.inj_add. intros x H1 H2.
  exact (skipn_add_firstn_disj _ _ _ ns H x H2 H1).
Qed.

(*! HOL "cakeml/pancake/semantics/pan_commonPropsScript.sml" "all_distinct_take_frop_disjoint" *)
Theorem all_distinct_take_frop_disjoint : forall (ns : list A) n,
  is_true (ALL_DISTINCT ns) /\ n <= LENGTH ns ->
  DISJOINT (set (TAKE n ns)) (set (DROP n ns)).
Proof.
  intros ns n [H _]; apply ALL_DISTINCT_NoDup in H; apply DISJOINT_set_iff.
  rewrite TAKE_firstn, DROP_skipn; apply NoDup_app_disj.
  rewrite firstn_skipn; exact H.
Qed.

(*! HOL "cakeml/pancake/semantics/pan_commonPropsScript.sml" "disjoint_not_mem_el" *)
Theorem disjoint_not_mem_el : forall (xs ys : list A) n `{Inhabited A},
  DISJOINT (set xs) (set ys) /\ n < LENGTH xs -> ~ is_true (MEM (EL n xs) ys).
Proof.
  intros xs ys n ? [H Hn]; rewrite DISJOINT_set_iff in H; unfold is_true; rewrite MEM_In.
  apply H; rewrite EL_nth by exact Hn; apply nth_In; rewrite LENGTH_length in Hn; lia.
Qed.

End ListProps.

Section FmapProps.
Context {K V : Type} {HdecK : EqDecision K}.

(*! HOL "cakeml/pancake/semantics/pan_commonPropsScript.sml" "flookup_fupdate_zip_not_mem" *)
Theorem flookup_fupdate_zip_not_mem : forall (xs : list K) (ys : list V) f n,
  LENGTH xs = LENGTH ys /\ ~ is_true (MEM n xs) ->
  FLOOKUP (f |++ ZIP (xs, ys)) n = FLOOKUP f n.
Proof.
  intros xs ys f n [Hl Hn]; apply FLOOKUP_FUPDATE_LIST_notin.
  intros Hi; apply Hn; unfold is_true; rewrite MEM_In.
  clear Hn Hl; revert ys Hi; induction xs as [|x xs IH]; intros [|y ys] Hi; cbn in *; try tauto.
  destruct Hi as [->|Hi]; [left; reflexivity|right; exact (IH ys Hi)].
Qed.

Lemma In_map_fst_ZIP (xs : list K) (ys : list V) k :
  In k (map fst (ZIP (xs, ys))) -> In k xs.
Proof.
  revert ys; induction xs as [|x xs IH]; intros [|y ys] Hi; cbn in *; try tauto.
  destruct Hi as [->|Hi]; [left; reflexivity|right; exact (IH ys Hi)].
Qed.

(*! HOL "cakeml/pancake/semantics/pan_commonPropsScript.sml" "update_eq_zip_flookup" *)
Theorem update_eq_zip_flookup : forall (xs : list K) (f : fmap K V) ys n
    `{Inhabited K} `{Inhabited V},
  is_true (ALL_DISTINCT xs) /\ LENGTH xs = LENGTH ys /\ n < LENGTH xs ->
  FLOOKUP (f |++ ZIP (xs, ys)) (EL n xs) = SOME (EL n ys).
Proof.
  induction xs as [|x xs IH]; intros f ys n ? ? [Hd [Hl Hn]]; [cbn in Hn; lia|].
  destruct ys as [|y ys]; [rewrite !LENGTH_length in Hl; cbn [length] in Hl; lia|].
  rewrite !LENGTH_cons in Hn. rewrite (LENGTH_cons x xs), (LENGTH_cons y ys) in Hl. cbn in Hd; unfold is_true in Hd.
  apply Bool.andb_true_iff in Hd as [Hm Hd].
  change (FLOOKUP ((f |+ (x, y)) |++ ZIP (xs, ys)) (EL n (x :: xs)) = SOME (EL n (y :: ys))).
  destruct (N.eq_dec n 0) as [->|Hn0].
  - rewrite !EL_cons_0. rewrite FLOOKUP_FUPDATE_LIST_notin.
    + rewrite FLOOKUP_UPDATE; destruct (decide (x = x)); [reflexivity|congruence].
    + intros Hi; apply In_map_fst_ZIP, MEM_In in Hi; rewrite Hi in Hm; discriminate.
  - rewrite !EL_cons_pos by lia. apply IH; split; [exact Hd|split; lia].
Qed.

(*! HOL "cakeml/pancake/semantics/pan_commonPropsScript.sml" "domsub_commutes_fupdate" *)
Theorem domsub_commutes_fupdate : forall (xs : list K) (ys : list V) fm x,
  ~ is_true (MEM x xs) /\ LENGTH xs = LENGTH ys ->
  (fm |++ ZIP (xs, ys)) \\ x = (fm \\ x) |++ ZIP (xs, ys).
Proof.
  intros xs ys fm x [Hm _]; apply fmap_ext; intros k.
  rewrite DOMSUB_FLOOKUP_THM. destruct (decide (x = k)) as [<-|Hne].
  - rewrite FLOOKUP_FUPDATE_LIST_notin; [rewrite DOMSUB_FLOOKUP_THM; destruct (decide (x = x)); congruence|].
    intros Hi; apply In_map_fst_ZIP, MEM_In in Hi; exact (Hm Hi).
  - destruct (in_dec (fun a b => decide (a = b)) k (map fst (ZIP (xs, ys)))) as [Hi|Hi].
    + apply FLOOKUP_FUPDATE_LIST_in, Hi.
    + rewrite !FLOOKUP_FUPDATE_LIST_notin by exact Hi.
      rewrite DOMSUB_FLOOKUP_THM; destruct (decide (x = k)); congruence.
Qed.

End FmapProps.

(** ** Further list and finite-map lemmas *)

Lemma OPT_MMAP_ext_In'' {A B} (f g : A -> option B) l :
  (forall x, In x l -> f x = g x) -> OPT_MMAP f l = OPT_MMAP g l.
Proof.
  induction l as [|x l IH]; intros H; [reflexivity|]. cbn.
  rewrite (H x (or_introl eq_refl)), IH by (intros; apply H; right; assumption). reflexivity.
Qed.

Section MoreProps.
Context {K V : Type} {HdecK : EqDecision K}.

Lemma In_ZIP_fst_iff (xs : list K) (ys : list V) k :
  LENGTH xs = LENGTH ys -> In k (map fst (ZIP (xs, ys))) <-> In k xs.
Proof.
  revert ys; induction xs as [|x xs IH]; intros [|y ys] Hl; cbn in *; try tauto;
    try (rewrite !LENGTH_length in Hl; cbn in Hl; lia).
  rewrite IH by (rewrite !LENGTH_length in *; cbn in Hl; lia). tauto.
Qed.

(*! HOL "cakeml/pancake/semantics/pan_commonPropsScript.sml" "opt_mmap_flookup_update" *)
Theorem opt_mmap_flookup_update : forall (fm : fmap K V) xs ys x y,
  OPT_MMAP (FLOOKUP fm) xs = SOME ys /\ ~ is_true (MEM x xs) ->
  OPT_MMAP (FLOOKUP (fm |+ (x, y))) xs = SOME ys.
Proof.
  intros fm xs ys x y [H Hn]. rewrite <- H. apply OPT_MMAP_ext_In''; intros z Hz.
  rewrite FLOOKUP_UPDATE. destruct (decide (x = z)) as [->|]; [|reflexivity].
  exfalso; apply Hn; unfold is_true; rewrite MEM_In; exact Hz.
Qed.

(*! HOL "cakeml/pancake/semantics/pan_commonPropsScript.sml" "opt_mmap_some_eq_zip_flookup" *)
Theorem opt_mmap_some_eq_zip_flookup : forall (xs : list K) (f : fmap K V) ys,
  is_true (ALL_DISTINCT xs) /\ LENGTH xs = LENGTH ys ->
  OPT_MMAP (FLOOKUP (f |++ ZIP (xs, ys))) xs = SOME ys.
Proof.
  induction xs as [|x xs IH]; intros f [|y ys] [Hd Hl]; try reflexivity;
    try (rewrite !LENGTH_length in Hl; cbn in Hl; lia).
  cbn [ALL_DISTINCT] in Hd. unfold is_true in Hd; apply andb_prop in Hd as [Hn Hd].
  change (ZIP (x :: xs, y :: ys)) with ((x, y) :: ZIP (xs, ys)).
  change (f |++ ((x, y) :: ZIP (xs, ys))) with ((f |+ (x, y)) |++ ZIP (xs, ys)).
  assert (Hl' : LENGTH xs = LENGTH ys) by (rewrite !LENGTH_length in *; cbn in Hl; lia).
  cbn [OPT_MMAP]. rewrite FLOOKUP_FUPDATE_LIST_notin.
  - rewrite FLOOKUP_UPDATE. destruct (decide (x = x)); [|congruence].
    rewrite IH; [reflexivity|]. split; [exact Hd|exact Hl'].
  - rewrite In_ZIP_fst_iff by exact Hl'.
    intros Hi. apply MEM_In in Hi. rewrite Hi in Hn. discriminate.
Qed.

(*! HOL "cakeml/pancake/semantics/pan_commonPropsScript.sml" "opt_mmap_disj_zip_flookup" *)
Theorem opt_mmap_disj_zip_flookup : forall (xs : list K) (f : fmap K V) ys zs,
  is_true (distinct_lists xs ys) /\ LENGTH xs = LENGTH zs ->
  OPT_MMAP (FLOOKUP (f |++ ZIP (xs, zs))) ys = OPT_MMAP (FLOOKUP f) ys.
Proof.
  intros xs f ys zs [Hd Hl]. apply OPT_MMAP_ext_In''; intros y Hy.
  apply FLOOKUP_FUPDATE_LIST_notin. rewrite In_ZIP_fst_iff by exact Hl.
  rewrite distinct_lists_iff in Hd. intros Hx; exact (Hd y Hx Hy).
Qed.

(*! HOL "cakeml/pancake/semantics/pan_commonPropsScript.sml" "all_distinct_flookup_all_distinct" *)
Theorem all_distinct_flookup_all_distinct : forall {C D} `{EqDecision D} (fm : fmap K (C * list D)) x y zs,
  no_overlap fm /\ FLOOKUP fm x = SOME (y, zs) -> is_true (ALL_DISTINCT zs).
Proof. intros C D dec fm x y zs [[H _] Hf]. exact (H _ _ _ Hf). Qed.

(*! HOL "cakeml/pancake/semantics/pan_commonPropsScript.sml" "no_overlap_flookup_distinct" *)
Theorem no_overlap_flookup_distinct : forall {C D} `{EqDecision D} (fm : fmap K (C * list D)) x y a0 b xs ys,
  no_overlap fm /\ x <> y /\ FLOOKUP fm x = SOME (a0, xs) /\ FLOOKUP fm y = SOME (b, ys) ->
  is_true (distinct_lists xs ys).
Proof.
  intros C D dec fm x y a0 b xs ys ([_ H] & Hne & Hx & Hy).
  apply distinct_lists_eq_disjoint. destruct (classical_dec (DISJOINT (set xs) (set ys))) as [Hd|Hd];
    [exact Hd|]. exfalso. apply Hne. exact (H x y a0 b xs ys (conj Hx (conj Hy Hd))).
Qed.

End MoreProps.

(*! HOL "cakeml/pancake/semantics/pan_commonPropsScript.sml" "genlist_distinct_max" *)
Theorem genlist_distinct_max : forall n (ys : list N) m,
  (forall y, is_true (MEM y ys) -> y <= m) ->
  is_true (distinct_lists (GENLIST (fun x => SUC x + m) n) ys).
Proof.
  intros n ys m H. apply distinct_lists_iff. intros x Hx Hy.
  apply In_GENLIST_iff in Hx as (i & Hi & ->). specialize (H _ (proj2 (MEM_In _ _) Hy)). cbv beta in H. lia.
Qed.

(*! HOL "cakeml/pancake/semantics/pan_commonPropsScript.sml" "mem_genlist_add_suc_val" *)
Theorem mem_genlist_add_suc_val : forall n x k,
  is_true (MEM x (GENLIST (fun x => SUC x + k) n)) -> k < x /\ x <= n + k.
Proof.
  intros n x k H. apply MEM_In, In_GENLIST_iff in H as (i & Hi & ->). cbv beta. lia.
Qed.

(*! HOL "cakeml/pancake/semantics/pan_commonPropsScript.sml" "MAX_LIST_add_not_mem" *)
Theorem MAX_LIST_add_not_mem : forall xs, ~ is_true (MEM (MAX_LIST xs + 1) xs).
Proof.
  assert (G : forall xs x, In x xs -> x <= MAX_LIST xs).
  { induction xs as [|y xs IH]; intros x Hx; [destruct Hx|]. cbn [MAX_LIST]. unfold MAX.
    destruct (N.ltb_spec y (MAX_LIST xs));
    destruct Hx as [->|Hx]; try lia; specialize (IH _ Hx); lia. }
  intros xs H. apply MEM_In, G in H. lia.
Qed.

(** ** Lemmas not used by the pass proofs in Galette *)

Lemma LENGTH_eq_length {A B} (l : list A) (l' : list B) : LENGTH l = LENGTH l' <-> length l = length l'.
Proof. rewrite !LENGTH_length; lia. Qed.

Lemma In_ZIP_EL {A B} `{Inhabited A} `{Inhabited B} (xs : list A) (ys : list B) p :
  length xs = length ys -> In p (ZIP (xs, ys)) ->
  exists n, n < LENGTH xs /\ p = (EL n xs, EL n ys).
Proof.
  revert ys; induction xs as [|x xs IH]; intros [|y ys] Hl Hi; cbn in Hl, Hi; try tauto; try discriminate.
  destruct Hi as [<-|Hi].
  - exists 0. rewrite LENGTH_cons. split; [lia|reflexivity].
  - destruct (IH ys ltac:(lia) Hi) as (n & Hn & ->). exists (n + 1).
    rewrite LENGTH_cons, !EL_cons_pos by lia. replace (n + 1 - 1) with n by lia. split; [lia|reflexivity].
Qed.

Lemma EL_ZIP_pair {A B} `{Inhabited A} `{Inhabited B} (xs : list A) (ys : list B) n :
  LENGTH xs = LENGTH ys -> n < LENGTH xs -> EL n (ZIP (xs, ys)) = (EL n xs, EL n ys).
Proof.
  revert ys n; induction xs as [|x xs IH]; intros [|y ys] n Hl Hn;
    rewrite ?LENGTH_cons in *; try (cbn in Hl, Hn; lia).
  change (ZIP (x :: xs, y :: ys)) with ((x, y) :: ZIP (xs, ys)).
  destruct (N.eq_dec n 0) as [->|Hz]; [reflexivity|].
  rewrite !EL_cons_pos by lia. apply IH; lia.
Qed.

Lemma EL_In {A} `{Inhabited A} (l : list A) n : n < LENGTH l -> In (EL n l) l.
Proof. intros H'; rewrite EL_nth by exact H'; apply nth_In; rewrite LENGTH_length in H'; lia. Qed.

Lemma EL_MAP_aux {A B} `{Inhabited A} `{Inhabited B} (f : A -> B) (l : list A) n :
  n < LENGTH l -> EL n (MAP f l) = f (EL n l).
Proof.
  revert n; induction l as [|x l IH]; intros n Hn; [cbn in Hn; lia|].
  rewrite LENGTH_cons in Hn. change (MAP f (x :: l)) with (f x :: MAP f l).
  destruct (N.eq_dec n 0) as [->|Hz]; [reflexivity|].
  rewrite !EL_cons_pos by lia. apply IH; lia.
Qed.

Lemma length_ZIP_aux {A B} (m : list A) (r : list B) :
  length m = length r -> length (ZIP (m, r)) = length m.
Proof.
  revert r; induction m as [|y m IH]; intros [|z r] H; cbn in *; try discriminate; try reflexivity.
  f_equal. apply IH. lia.
Qed.

Section FmapZip.
Context {K V : Type} {HdecK : EqDecision K}.

Lemma FLOOKUP_FUPDATE_LIST_NoDup (l : list (K * V)) fm k v :
  NoDup (map fst l) -> In (k, v) l -> FLOOKUP (fm |++ l) k = SOME v.
Proof.
  revert fm; induction l as [|[k0 v0] l IH]; intros fm Hd Hi; [destruct Hi|].
  cbn in Hd; inversion Hd as [|? ? Hn Hd']; subst.
  change (fm |++ ((k0, v0) :: l)) with ((fm |+ (k0, v0)) |++ l).
  destruct Hi as [E|Hi].
  - injection E as -> ->. rewrite FLOOKUP_FUPDATE_LIST_notin by exact Hn.
    rewrite FLOOKUP_UPDATE. destruct (decide (k = k)); congruence.
  - apply IH; assumption.
Qed.

Lemma map_fst_ZIP_aux (xs : list K) (ys : list V) :
  LENGTH xs = LENGTH ys -> map fst (ZIP (xs, ys)) = xs.
Proof.
  revert ys; induction xs as [|x xs IH]; intros [|y ys] Hl; rewrite LENGTH_eq_length in Hl; cbn in *;
    try discriminate; [reflexivity|]. rewrite IH; [reflexivity|]. rewrite LENGTH_eq_length; lia.
Qed.

(*! HOL "cakeml/pancake/semantics/pan_commonPropsScript.sml" "update_eq_zip_map_flookup" *)
Theorem update_eq_zip_map_flookup : forall `{Inhabited K} (xs : list K) (f : fmap K V) n m,
  n < LENGTH xs -> FLOOKUP (f |++ ZIP (xs, MAP (fun x => m) xs)) (EL n xs) = SOME m.
Proof.
  intros ? xs f n m Hn. apply EL_In in Hn. revert f Hn; generalize (EL n xs) as k; clear.
  intros k. induction xs as [|x xs IH] using rev_ind; intros f Hi; [destruct Hi|].
  assert (E : ZIP (xs ++ [x], MAP (fun _ : K => m) (xs ++ [x]))
              = ZIP (xs, MAP (fun _ => m) xs) ++ [(x, m)]).
  { clear. induction xs as [|y xs IH]; [reflexivity|]. cbn. f_equal. exact IH. }
  rewrite E, FUPDATE_LIST_APPEND. change (?g |++ [(x, m)]) with (g |+ (x, m)).
  rewrite FLOOKUP_UPDATE. destruct (decide (x = k)) as [|Hne]; [reflexivity|].
  apply IH. apply in_app_or in Hi as [Hi|[Hi|[]]]; [exact Hi|congruence].
Qed.

(*! HOL "cakeml/pancake/semantics/pan_commonPropsScript.sml" "map_flookup_fupdate_zip_not_mem" *)
Theorem map_flookup_fupdate_zip_not_mem : forall {X} (xs : list K) ys (f : fmap K V) (n : X) (zs : list V),
  is_true (distinct_lists xs ys) /\ LENGTH xs = LENGTH zs ->
  MAP (FLOOKUP (f |++ ZIP (xs, zs))) ys = MAP (FLOOKUP f) ys.
Proof.
  intros X xs ys f _ zs [Hd Hl]. apply map_ext_in. intros y Hy.
  apply FLOOKUP_FUPDATE_LIST_notin. rewrite map_fst_ZIP_aux by exact Hl.
  rewrite distinct_lists_iff in Hd. intros Hx; exact (Hd y Hx Hy).
Qed.

(*! HOL "cakeml/pancake/semantics/pan_commonPropsScript.sml" "FUPDATE_LIST_APPLY_NOT_MEM_ZIP" *)
Theorem FUPDATE_LIST_APPLY_NOT_MEM_ZIP : forall `{Inhabited V} l1 (l2 : list V) (f : fmap K V) k,
  LENGTH l1 = LENGTH l2 /\ ~ is_true (MEM k l1) -> (f |++ ZIP (l1, l2)) ' k = f ' k.
Proof.
  intros ? l1 l2 f k [Hl Hn]. unfold FAPPLY. rewrite flookup_fupdate_zip_not_mem; [reflexivity|tauto].
Qed.

(*! HOL "cakeml/pancake/semantics/pan_commonPropsScript.sml" "fm_multi_update" *)
Theorem fm_multi_update : forall (xs : list K) (ys : list V) a b c d fm,
  ~ is_true (MEM a xs) /\ ~ is_true (MEM c xs) /\ a <> c /\ LENGTH xs = LENGTH ys ->
  fm |++ ((a, b) :: (c, d) :: ZIP (xs, ys)) |++ ((a, b) :: ZIP (xs, ys)) =
  fm |++ ((a, b) :: (c, d) :: ZIP (xs, ys)).
Proof.
  intros xs ys a b c d fm (Ha & Hc & Hne & Hl). unfold is_true in *; rewrite MEM_In in *.
  apply fmap_ext; intros k.
  change (?f |++ ((a, b) :: (c, d) :: ZIP (xs, ys))) with ((f |+ (a, b) |+ (c, d)) |++ ZIP (xs, ys)).
  change (?f |++ ((a, b) :: ZIP (xs, ys))) with ((f |+ (a, b)) |++ ZIP (xs, ys)).
  destruct (in_dec (fun a b => decide (a = b)) k (map fst (ZIP (xs, ys)))) as [Hi|Hi].
  - apply FLOOKUP_FUPDATE_LIST_in, Hi.
  - rewrite FLOOKUP_FUPDATE_LIST_notin by exact Hi. rewrite FLOOKUP_UPDATE.
    rewrite !FLOOKUP_FUPDATE_LIST_notin by exact Hi. rewrite !FLOOKUP_UPDATE.
    destruct (decide (a = k)), (decide (c = k)); congruence.
Qed.

(*! HOL "cakeml/pancake/semantics/pan_commonPropsScript.sml" "fm_empty_zip_alist" *)
Theorem fm_empty_zip_alist : forall (xs : list K) (ys : list V),
  LENGTH xs = LENGTH ys /\ is_true (ALL_DISTINCT xs) ->
  FEMPTY |++ ZIP (xs, ys) = alist_to_fmap (ZIP (xs, ys)).
Proof.
  intros xs ys [Hl Hd]. apply ALL_DISTINCT_NoDup in Hd. apply fmap_ext; intros k.
  rewrite FLOOKUP_alist_to_fmap. pose proof (map_fst_ZIP_aux xs ys Hl) as E.
  destruct (ALOOKUP (ZIP (xs, ys)) k) as [v|] eqn:Ea.
  - apply FLOOKUP_FUPDATE_LIST_NoDup; [rewrite E; exact Hd|apply ALOOKUP_In, Ea].
  - apply ALOOKUP_None_iff in Ea. rewrite FLOOKUP_FUPDATE_LIST_notin by exact Ea. reflexivity.
Qed.

(*! HOL "cakeml/pancake/semantics/pan_commonPropsScript.sml" "fm_empty_zip_flookup" *)
Theorem fm_empty_zip_flookup : forall `{Inhabited K} `{Inhabited V} (xs : list K) (ys : list V) x y,
  LENGTH xs = LENGTH ys /\ is_true (ALL_DISTINCT xs) /\
  FLOOKUP (FEMPTY |++ ZIP (xs, ys)) x = SOME y ->
  exists n, n < LENGTH xs /\ EL n (ZIP (xs, ys)) = (x, y).
Proof.
  intros ? ? xs ys x y (Hl & Hd & Hf). rewrite fm_empty_zip_alist in Hf by tauto.
  rewrite FLOOKUP_alist_to_fmap in Hf. apply ALOOKUP_In in Hf.
  destruct (In_ZIP_EL xs ys _ (proj1 (LENGTH_eq_length _ _) Hl) Hf) as (n & Hn & E).
  exists n. split; [exact Hn|]. rewrite E. apply EL_ZIP_pair; assumption.
Qed.

(*! HOL "cakeml/pancake/semantics/pan_commonPropsScript.sml" "not_mem_fst_zip_flookup_empty" *)
Theorem not_mem_fst_zip_flookup_empty : forall (xs : list K) (ys : list V) x,
  ~ is_true (MEM x xs) /\ is_true (ALL_DISTINCT xs) /\ LENGTH xs = LENGTH ys ->
  FLOOKUP (FEMPTY |++ ZIP (xs, ys)) x = NONE.
Proof. intros xs ys x (Hn & _ & Hl). rewrite flookup_fupdate_zip_not_mem by tauto. reflexivity. Qed.

(*! HOL "cakeml/pancake/semantics/pan_commonPropsScript.sml" "fupdate_flookup_zip_elim" *)
Theorem fupdate_flookup_zip_elim : forall (xs : list K) (ys : list V) zs (as_ : list V) x,
  FLOOKUP (FEMPTY |++ ZIP (xs, ys)) x = NONE /\
  LENGTH zs = LENGTH as_ /\ LENGTH xs = LENGTH ys /\ is_true (ALL_DISTINCT xs) ->
  FLOOKUP (FEMPTY |++ ZIP (xs, ys) |++ ZIP (zs, as_)) x = FLOOKUP (FEMPTY |++ ZIP (zs, as_)) x.
Proof.
  intros xs ys zs as_ x (Hn & Hl1 & Hl2 & Hd).
  destruct (in_dec (fun a b => decide (a = b)) x (map fst (ZIP (zs, as_)))) as [Hi|Hi].
  - apply FLOOKUP_FUPDATE_LIST_in, Hi.
  - rewrite !(FLOOKUP_FUPDATE_LIST_notin (ZIP (zs, as_))) by exact Hi. rewrite Hn. reflexivity.
Qed.

(*! HOL "cakeml/pancake/semantics/pan_commonPropsScript.sml" "fm_zip_append_take_drop" *)
Theorem fm_zip_append_take_drop : forall (xs : list K) (ys zs : list V) f,
  is_true (ALL_DISTINCT xs) /\ LENGTH xs = LENGTH (ys ++ zs) ->
  f |++ ZIP (xs, ys ++ zs) =
  f |++ ZIP (TAKE (LENGTH ys) xs, ys) |++ ZIP (DROP (LENGTH ys) xs, zs).
Proof.
  intros xs ys zs f [_ Hl]. rewrite <- FUPDATE_LIST_APPEND. f_equal.
  rewrite TAKE_firstn, DROP_skipn, (LENGTH_length ys), Nat2N.id. apply LENGTH_eq_length in Hl.
  revert xs Hl; induction ys as [|y ys IH]; intros xs Hl; [reflexivity|].
  destruct xs as [|x xs]; [discriminate|]. cbn in *. f_equal. apply IH. lia.
Qed.

(*! HOL "cakeml/pancake/semantics/pan_commonPropsScript.sml" "fm_update_diff_vars" *)
Theorem fm_update_diff_vars : forall (a b : K) (fm : fmap K V) a' b' b'',
  a <> b ->
  fm |+ (a, a') |+ (b, b') |+ (a, a') |+ (b, b'') = fm |+ (a, a') |+ (b, b'').
Proof.
  intros a b fm a' b' b'' Hne. apply fmap_ext; intros k. rewrite !FLOOKUP_UPDATE.
  destruct (decide (b = k)), (decide (a = k)); congruence.
Qed.

(*! HOL "cakeml/pancake/semantics/pan_commonPropsScript.sml" "fmap_to_alist_eq_fm" *)
Theorem fmap_to_alist_eq_fm : forall fm : fmap K V,
  FEMPTY |++ MAP (fun '(x, y) => (x, y)) (fmap_to_alist fm) = fm.
Proof.
  intros fm. rewrite (map_ext _ (fun p => p)) by (intros []; reflexivity). rewrite map_id.
  apply fmap_ext; intros k. rewrite <- (ALOOKUP_fmap_to_alist fm k).
  assert (G : forall l : list (K * V), NoDup (map fst l) -> FLOOKUP (FEMPTY |++ l) k = ALOOKUP l k).
  { intros l Hd. destruct (ALOOKUP l k) as [v|] eqn:Ea.
    - apply FLOOKUP_FUPDATE_LIST_NoDup; [exact Hd|apply ALOOKUP_In, Ea].
    - apply ALOOKUP_None_iff in Ea. rewrite FLOOKUP_FUPDATE_LIST_notin by exact Ea. reflexivity. }
  apply G. exact (proj1 (fmap_to_alist_spec fm)).
Qed.

End FmapZip.

(*! HOL "cakeml/pancake/semantics/pan_commonPropsScript.sml" "fm_empty_zip_flookup_el" *)
Theorem fm_empty_zip_flookup_el : forall {A B C} `{EqDecision A} `{Inhabited A} `{Inhabited B} `{Inhabited C}
    (xs : list A) (ys : list B) (zs : list C) n x,
  is_true (ALL_DISTINCT xs) /\ LENGTH xs = LENGTH ys /\ LENGTH ys = LENGTH zs /\
  n < LENGTH xs /\ EL n xs = x ->
  FLOOKUP (FEMPTY |++ ZIP (xs, ZIP (ys, zs))) x = SOME (EL n ys, EL n zs).
Proof.
  intros A B C ? ? ? ? xs ys zs n x (Hd & H1 & H2 & Hn & <-).
  assert (E : LENGTH (ZIP (ys, zs)) = LENGTH ys).
  { apply LENGTH_eq_length, length_ZIP_aux, LENGTH_eq_length, H2. }
  rewrite <- (EL_ZIP_pair ys zs n) by congruence.
  apply update_eq_zip_flookup. split; [exact Hd|split; [congruence|exact Hn]].
Qed.

(*! HOL "cakeml/pancake/semantics/pan_commonPropsScript.sml" "genlist_distinct_max'" *)
Theorem genlist_distinct_max' : forall n (ys : list N) m p,
  (forall y, is_true (MEM y ys) -> y <= m) ->
  is_true (distinct_lists (GENLIST (fun x => SUC x + (m + p)) n) ys).
Proof.
  intros n ys m p H. apply genlist_distinct_max. intros y Hy. specialize (H y Hy). lia.
Qed.

(*! HOL "cakeml/pancake/semantics/pan_commonPropsScript.sml" "zero_not_mem_genlist_offset" *)
Theorem zero_not_mem_genlist_offset : forall {A} (t : list A),
  LENGTH t <= 31 ->
  ~ is_true (MEM (n2w 0 : word 5) (MAP (n2w : num -> word 5) (GENLIST (fun i => i + 1) (LENGTH t)))).
Proof.
  intros A t Hl H. apply MEM_In in H. apply in_map_iff in H as (k & Hk & Hi).
  apply In_GENLIST_iff in Hi as (i & Hi & ->). apply n2w_11 in Hk.
  assert (E : dimword 5 = 32) by reflexivity. rewrite E in Hk.
  rewrite !N.mod_small in Hk by lia. lia.
Qed.

(*! HOL "cakeml/pancake/semantics/pan_commonPropsScript.sml" "subspt_same_insert_subspt" *)
Theorem subspt_same_insert_subspt : forall (p q : num_set) n,
  is_true (subspt p q) -> is_true (subspt (insert n tt p) (insert n tt q)).
Proof.
  intros p q n; rewrite !subspt_lookup; intros H x y; rewrite !lookup_insert.
  destruct (decide (x = n)); auto.
Qed.

(*! HOL "cakeml/pancake/semantics/pan_commonPropsScript.sml" "subspt_insert" *)
Theorem subspt_insert : forall (p : num_set) n, is_true (subspt p (insert n tt p)).
Proof.
  intros p n; rewrite subspt_lookup; intros x [] H; rewrite lookup_insert.
  destruct (decide (x = n)); auto.
Qed.

(*! HOL "cakeml/pancake/semantics/pan_commonPropsScript.sml" "subspt_right_insert_subspt" *)
Theorem subspt_right_insert_subspt : forall (p q : num_set) n,
  is_true (subspt p q) -> is_true (subspt p (insert n tt q)).
Proof. intros p q n H. eapply subspt_trans; split; [exact H|apply subspt_insert]. Qed.

(*! HOL "cakeml/pancake/semantics/pan_commonPropsScript.sml" "subspt_same_insert_cancel" *)
Theorem subspt_same_insert_cancel : forall (p q : num_set) n m,
  is_true (subspt p q) ->
  is_true (subspt (insert n tt (insert m tt (insert n tt p))) (insert m tt (insert n tt q))).
Proof.
  intros p q n m; rewrite !subspt_lookup; intros H x y; rewrite !lookup_insert.
  destruct (decide (x = n)), (decide (x = m)); auto.
Qed.

(*! HOL "cakeml/pancake/semantics/pan_commonPropsScript.sml" "max_set_MAX_LIST" *)
Theorem max_set_MAX_LIST : forall xs, MAX_SET (set xs) = MAX_LIST xs.
Proof.
  induction xs as [|x xs IH]; [exact (proj1 MAX_SET_THM)|].
  change (set (x :: xs)) with (x INSERT set xs).
  rewrite (proj2 MAX_SET_THM) by apply FINITE_LIST_TO_SET. rewrite IH. reflexivity.
Qed.

(*! HOL "cakeml/pancake/semantics/pan_commonPropsScript.sml" "max_set_count_length" *)
Theorem max_set_count_length : forall n, MAX_SET (count n) = n - 1.
Proof.
  induction n as [|n IH] using N.peano_ind; [rewrite COUNT_ZERO; exact (proj1 MAX_SET_THM)|].
  change (N.succ n) with (SUC n). rewrite COUNT_SUC, (proj2 MAX_SET_THM) by apply FINITE_COUNT.
  rewrite IH. unfold MAX. change (SUC n) with (N.succ n). destruct (N.ltb_spec n (n - 1)); lia.
Qed.

(*! HOL "cakeml/pancake/semantics/pan_commonPropsScript.sml" "MAX_LIST_i_genlist" *)
Theorem MAX_LIST_i_genlist : forall n, MAX_LIST (GENLIST I n) = n - 1.
Proof.
  assert (G : forall l x, MAX_LIST (l ++ [x]) = N.max (MAX_LIST l) x).
  { induction l as [|y l IH]; intros x; cbn [app MAX_LIST]; unfold MAX in *.
    - cbn [MAX_LIST]. destruct (N.ltb_spec x 0); lia.
    - rewrite IH. destruct (N.ltb_spec y (N.max (MAX_LIST l) x)), (N.ltb_spec y (MAX_LIST l)); lia. }
  induction n as [|n IH] using N.peano_ind; [reflexivity|].
  rewrite (proj2 (GENLIST_thm I n)), SNOC_app, G, IH. unfold I. lia.
Qed.

(*! HOL "cakeml/pancake/semantics/pan_commonPropsScript.sml" "el_pair_map_fst_el" *)
Theorem el_pair_map_fst_el : forall {A B C} `{Inhabited A} `{Inhabited B} `{Inhabited C}
    (xs : list (A * (B * C))) n x y z,
  n < LENGTH xs /\ EL n xs = (x, (y, z)) -> x = EL n (MAP FST xs).
Proof. intros A B C ? ? ? xs n x y z [Hn E]. rewrite EL_MAP_aux by exact Hn. rewrite E. reflexivity. Qed.

(*! HOL "cakeml/pancake/semantics/pan_commonPropsScript.sml" "all_distinct_el_fst_same_eq" *)
Theorem all_distinct_el_fst_same_eq : forall {A B} `{EqDecision A} `{Inhabited A} `{Inhabited B}
    (xs : list (A * B)) n n' x y y',
  is_true (ALL_DISTINCT (MAP FST xs)) /\ n < LENGTH xs /\ n' < LENGTH xs /\
  EL n xs = (x, y) /\ EL n' xs = (x, y') -> n = n'.
Proof.
  intros A B ? ? ? xs n n' x y y' (Hd & Hn & Hn' & E & E'). apply ALL_DISTINCT_NoDup in Hd.
  rewrite EL_nth in E, E' by assumption. rewrite LENGTH_length in Hn, Hn'.
  assert (N.to_nat n = N.to_nat n'); [|lia].
  apply (proj1 (NoDup_nth (MAP FST xs) (FST (ARB : A * B))) Hd); rewrite ?length_map; try lia.
  change (@MAP) with (@map); rewrite !map_nth. rewrite E, E'; reflexivity.
Qed.

(*! HOL "cakeml/pancake/semantics/pan_commonPropsScript.sml" "lookup_some_el" *)
Theorem lookup_some_el : forall {A} `{Inhabited A} (xs : list (N * A)) n x,
  lookup n (fromAList xs) = SOME x -> exists m, m < LENGTH xs /\ EL m xs = (n, x).
Proof.
  intros A ? xs n x H. rewrite lookup_fromAList in H. apply ALOOKUP_In in H.
  apply (In_nth _ _ (ARB : N * A)) in H as (m & Hm & E). exists (N.of_nat m).
  assert (N.of_nat m < LENGTH xs) by (rewrite LENGTH_length; lia).
  split; [assumption|]. rewrite EL_nth by assumption. rewrite Nat2N.id. exact E.
Qed.

(*! HOL "cakeml/pancake/semantics/pan_commonPropsScript.sml" "max_foldr_lt" *)
Theorem max_foldr_lt : forall (xs : list N) x n m,
  is_true (MEM x xs) /\ n <= x /\ 0 < m -> x < FOLDR MAX n xs + m.
Proof.
  intros xs x n m (Hi & Hn & Hm). apply MEM_In in Hi.
  assert (x <= FOLDR MAX n xs); [|lia]. clear Hn Hm.
  induction xs as [|y xs IH]; [destruct Hi|]. cbn [FOLDR]. unfold MAX at 1.
  destruct Hi as [->|Hi]; [|specialize (IH Hi)];
    match goal with |- context [N.ltb ?a ?b] => destruct (N.ltb_spec a b) end; lia.
Qed.

(*! HOL "cakeml/pancake/semantics/pan_commonPropsScript.sml" "MAP3_MAP2" *)
Theorem MAP3_MAP2 : forall {A B C D} (l1 : list A) (l2 : list B) (l3 : list C) (f : A -> B -> C -> D),
  LENGTH l1 = LENGTH l3 /\ LENGTH l2 = LENGTH l3 ->
  MAP3 f l1 l2 l3 = MAP2 (UNCURRY f) (ZIP (l1, l2)) l3.
Proof.
  intros A B C D l1 l2 l3 f [H1 H2]. rewrite LENGTH_eq_length in *.
  revert l2 l3 H1 H2; induction l1 as [|x l1 IH]; intros [|y l2] [|z l3] H1 H2; cbn in *;
    try discriminate; try reflexivity. f_equal. apply IH; lia.
Qed.
