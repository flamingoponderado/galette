(** * HOL [pred_set]: the maximum of a finite set of numbers

    Port of [MAX_SET] from [HOL/src/pred_set/src/pred_setScript.sml].  HOL
    introduces the constant by [new_specification] from the property
    [MAX_SET_DEF]; here it is chosen with [select] (HOL's [@]) and
    [MAX_SET_DEF] is proved. *)

From Galette Require Import Base Classical.
From Galette.HOL.src.num.theories Require Import arithmetic.
From Galette.HOL.src.pred_set.src Require Import pred_set.
Open Scope N_scope.

Definition MAX_SET (s : num -> Prop) : num :=
  select (fun m => (s <> {} -> m IN s /\ forall y, y IN s -> y <= m) /\ (s = {} -> m = 0)).

Lemma max_lemma : forall s : num -> Prop, FINITE s ->
  exists m, (s <> {} -> m IN s /\ forall y, y IN s -> y <= m) /\ (s = {} -> m = 0).
Proof.
  apply FINITE_INDUCT. split.
  - exists 0. split; [intros H; contradiction|reflexivity].
  - intros s [_ [m [H1 H2]]] e _.
    assert (HN : e INSERT s = {} -> False).
    { intros H. assert (He : e IN (e INSERT s)) by (apply IN_INSERT; left; reflexivity). rewrite H in He. exact He. }
    exists (N.max e m). split; [intros _|intros H; destruct (HN H)].
    destruct (classical_dec (s = {})) as [->|Hs].
    + rewrite (H2 eq_refl), N.max_0_r. split; [apply IN_INSERT; left; reflexivity|].
      intros y Hy. apply IN_INSERT in Hy as [->|[]]. apply N.le_refl.
    + destruct (H1 Hs) as [H3 H4]. split.
      * apply IN_INSERT. destruct (N.max_spec e m) as [[_ ->]|[_ ->]]; auto.
      * intros y Hy. apply IN_INSERT in Hy as [->|Hy]; [lia|]. specialize (H4 y Hy). lia.
Qed.

(*! HOL "HOL/src/pred_set/src/pred_setScript.sml" "MAX_SET_DEF" *)
Theorem MAX_SET_DEF : forall s : num -> Prop, FINITE s ->
  (s <> {} -> MAX_SET s IN s /\ forall y, y IN s -> y <= MAX_SET s) /\ (s = {} -> MAX_SET s = 0).
Proof. intros s H. exact (select_spec _ (max_lemma s H)). Qed.

(*! HOL "HOL/src/pred_set/src/pred_setScript.sml" "MAX_SET_THM" *)
Theorem MAX_SET_THM :
  MAX_SET {} = 0 /\ (forall e s, FINITE s -> MAX_SET (e INSERT s) = MAX e (MAX_SET s)).
Proof.
  split; [apply (MAX_SET_DEF {} FINITE_EMPTY); reflexivity|]. intros e s Hs.
  destruct (MAX_SET_DEF (e INSERT s) (proj2 (FINITE_INSERT e s) Hs)) as [H1 _].
  destruct H1 as [H1 H2].
  { intros H. assert (He : e IN (e INSERT s)) by (apply IN_INSERT; left; reflexivity). rewrite H in He. exact He. }
  pose proof (H2 e (proj2 (IN_INSERT e e s) (or_introl eq_refl))) as He.
  destruct (MAX_SET_DEF s Hs) as [H3 H4].
  enough (G : MAX_SET (e INSERT s) = N.max e (MAX_SET s)).
  { rewrite G. unfold MAX. destruct (N.ltb_spec e (MAX_SET s)); lia. }
  destruct (classical_dec (s = {})) as [E|E].
  - rewrite (H4 E), N.max_0_r. apply IN_INSERT in H1 as [H1|H1]; [exact H1|]. rewrite E in H1. destruct H1.
  - destruct (H3 E) as [H5 H6]. specialize (H2 _ (proj2 (IN_INSERT _ e s) (or_intror H5))) as H7.
    apply IN_INSERT in H1 as [H1|H1]; [lia|]. specialize (H6 _ H1). lia.
Qed.

(*! HOL "HOL/src/pred_set/src/pred_setScript.sml" "in_max_set" *)
Theorem in_max_set : forall s, FINITE s -> forall x, x IN s -> x <= MAX_SET s.
Proof.
  intros s Hs x Hx. destruct (MAX_SET_DEF s Hs) as [H _]. apply H; [|exact Hx].
  intros ->. destruct Hx.
Qed.
