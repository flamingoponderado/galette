(** * HOL4 [llist]: unfolding equations, [every] and [LFLATTEN]

    Continuation of [llist.v] (port of [HOL/src/coalgebras/llistScript.sml]).

    - HOL's inductive [exists] is [lexists] ([exists] is a Rocq keyword).
      HOL's overloading [LL_ALL] is [every].
    - HOL introduces [LFLATTEN] by [new_specification]; here it is defined by
      [LUNFOLD] and the specification is the tagged theorem [LFLATTEN_spec]. *)

From Galette Require Import Base Classical.
From Galette.HOL.src.num.theories Require Import arithmetic.
From Galette.HOL.src.list.src Require Import list.
From Galette.HOL.src.coretypes Require Import option.
From Galette.HOL.src.coalgebras Require Import llist.
Open Scope N_scope.

Lemma LCONS_not_LNIL {A} (h : A) t : LCONS h t <> LNIL.
Proof. intros H. apply (f_equal LHD) in H. discriminate H. Qed.

Lemma LCONS_inj {A} (h h' : A) t t' : LCONS h t = LCONS h' t' -> h = h' /\ t = t'.
Proof.
  intros H. split.
  - apply (f_equal LHD) in H. injection H as H. exact H.
  - apply (f_equal LTL) in H. rewrite !(proj2 LTL_THM) in H. injection H as H. exact H.
Qed.

(** ** [LUNFOLD] *)

Section Unfold.
Context {A B : Type}.
Implicit Types f : B -> option (B * A).

Definition lunfold_st f (z : B) (n : N) : option (B * A) :=
  num_rec (f z) (fun _ m => OPTION_BIND m (fun p => f (fst p))) n.

Lemma lunfold_st_shift f z : forall n,
  lunfold_st f z (SUC n) = OPTION_BIND (f z) (fun p => lunfold_st f (fst p) n).
Proof.
  intros n. induction n as [|n IH] using N.peano_ind.
  - unfold lunfold_st. rewrite num_rec_SUC. reflexivity.
  - change (N.succ n) with (SUC n). unfold lunfold_st in *. rewrite num_rec_SUC, IH.
    destruct (f z) as [[z' h]|]; [|reflexivity]. cbn. rewrite num_rec_SUC. reflexivity.
Qed.

(*! HOL "HOL/src/coalgebras/llistScript.sml" "LUNFOLD" 377 *)
Theorem LUNFOLD_thm : forall f x,
  LUNFOLD f x = match f x with NONE => LNIL | SOME (v1, v2) => LCONS v2 (LUNFOLD f v1) end.
Proof.
  intros f x. apply llist_ext. intros n. change (llist_rep (LUNFOLD f x) n) with (OPTION_MAP snd (lunfold_st f x n)).
  destruct n as [|n _] using N.peano_ind.
  - unfold lunfold_st. cbn. destruct (f x) as [[z h]|]; reflexivity.
  - change (N.succ n) with (SUC n). rewrite lunfold_st_shift. destruct (f x) as [[z h]|]; [|reflexivity].
    cbn [OPTION_BIND fst]. cbn [LCONS llist_rep]. unfold cons_rep.
    destruct (N.eqb_spec (SUC n) 0); [lia|]. replace (SUC n - 1) with n by lia. reflexivity.
Qed.

Lemma LUNFOLD_NONE f x : f x = NONE -> LUNFOLD f x = LNIL.
Proof. intros H. rewrite LUNFOLD_thm, H. reflexivity. Qed.
Lemma LUNFOLD_SOME f x y h : f x = SOME (y, h) -> LUNFOLD f x = LCONS h (LUNFOLD f y).
Proof. intros H. rewrite LUNFOLD_thm, H. reflexivity. Qed.
End Unfold.

(*! HOL "HOL/src/coalgebras/llistScript.sml" "LUNFOLD_BISIMULATION" *)
Theorem LUNFOLD_BISIMULATION : forall {A B C} (f1 : B -> option (B * A)) (f2 : C -> option (C * A)) x1 x2,
  LUNFOLD f1 x1 = LUNFOLD f2 x2 <->
  exists R, R x1 x2 /\
    forall y1 y2, R y1 y2 ->
      (f1 y1 = NONE /\ f2 y2 = NONE) \/
      exists h t1 t2, f1 y1 = SOME (t1, h) /\ f2 y2 = SOME (t2, h) /\ R t1 t2.
Proof.
  intros A B C f1 f2 x1 x2. split.
  - intros H. exists (fun y1 y2 => LUNFOLD f1 y1 = LUNFOLD f2 y2). split; [exact H|]. clear.
    intros y1 y2 H. rewrite (LUNFOLD_thm f1), (LUNFOLD_thm f2) in H.
    destruct (f1 y1) as [[t1 h1]|], (f2 y2) as [[t2 h2]|]; auto.
    + right. apply LCONS_inj in H as [-> H]. eauto 6.
    + destruct (LCONS_not_LNIL _ _ H).
    + destruct (LCONS_not_LNIL _ _ (eq_sym H)).
  - intros (R & H & HR). apply llist_ext. intros n.
    change (OPTION_MAP snd (lunfold_st f1 x1 n) = OPTION_MAP snd (lunfold_st f2 x2 n)).
    revert x1 x2 H. induction n as [|n IH] using N.peano_ind; intros x1 x2 H;
      destruct (HR _ _ H) as [[E1 E2]|(h & t1 & t2 & E1 & E2 & H')].
    + unfold lunfold_st. cbn. rewrite E1, E2. reflexivity.
    + unfold lunfold_st. cbn. rewrite E1, E2. reflexivity.
    + change (N.succ n) with (SUC n). rewrite !lunfold_st_shift, E1, E2. reflexivity.
    + change (N.succ n) with (SUC n). rewrite !lunfold_st_shift, E1, E2. cbn. apply IH, H'.
Qed.

(** ** [exists] and [every] *)

(*! HOL "HOL/src/coalgebras/llistScript.sml" "exists" *)
Inductive lexists {A} (P : A -> Prop) : llist A -> Prop :=
| lexists_here h t : P h -> lexists P (LCONS h t)
| lexists_later h t : lexists P t -> lexists P (LCONS h t).

Lemma lexists_inv {A} (P : A -> Prop) l :
  lexists P l -> exists h t, l = LCONS h t /\ (P h \/ lexists P t).
Proof. intros [h t H|h t H]; eauto. Qed.

(*! HOL "HOL/src/coalgebras/llistScript.sml" "exists_thm" *)
Theorem exists_thm : forall {A} (P : A -> Prop) h t,
  (lexists P LNIL <-> False) /\ (lexists P (LCONS h t) <-> P h \/ lexists P t).
Proof.
  intros A P h t. split; (split; [|try tauto]).
  - intros H. apply lexists_inv in H as (h' & t' & E & _). destruct (LCONS_not_LNIL _ _ (eq_sym E)).
  - intros H. apply lexists_inv in H as (h' & t' & E & H). apply LCONS_inj in E as [-> ->]. exact H.
  - intros [H|H]; [apply lexists_here|apply lexists_later]; exact H.
Qed.

(*! HOL "HOL/src/coalgebras/llistScript.sml" "every_def" *)
Definition every {A} (P : A -> Prop) (ll : llist A) : Prop := ~ lexists (fun x => ~ P x) ll.

(*! HOL "HOL/src/coalgebras/llistScript.sml" "every_thm" *)
Theorem every_thm : forall {A} (P : A -> Prop) h t,
  (every P LNIL <-> True) /\ (every P (LCONS h t) <-> P h /\ every P t).
Proof.
  intros A P h t. unfold every. destruct (exists_thm (fun x => ~ P x) h t) as [-> ->].
  split; [tauto|]. split; [|tauto]. intros H. split; [apply NNPP|]; tauto.
Qed.

(*! HOL "HOL/src/coalgebras/llistScript.sml" "every_coind" *)
Theorem every_coind : forall {A} (P : A -> Prop) (Q : llist A -> Prop),
  (forall h t, Q (LCONS h t) -> P h /\ Q t) -> forall ll, Q ll -> every P ll.
Proof.
  intros A P Q H ll HQ K. induction K as [h t K|h t K IH]; destruct (H _ _ HQ); auto.
Qed.

(** ** [LFLATTEN] *)

Section Flatten.
Context {A : Type}.

(** The first element of the concatenation, and what follows it. *)
Inductive lfirst : llist (llist A) -> llist (llist A) -> A -> Prop :=
| lfirst_here h t tl : lfirst (LCONS (LCONS h t) tl) (LCONS t tl) h
| lfirst_later tl r h : lfirst tl r h -> lfirst (LCONS LNIL tl) r h.

Lemma lfirst_inv l r x : lfirst l r x ->
  (exists t tl, l = LCONS (LCONS x t) tl /\ r = LCONS t tl) \/ (exists tl, l = LCONS LNIL tl /\ lfirst tl r x).
Proof. intros [h t tl|tl r' h H]; eauto 6. Qed.

Lemma lfirst_cons h t tl r x : lfirst (LCONS (LCONS h t) tl) r x -> r = LCONS t tl /\ x = h.
Proof.
  intros H. apply lfirst_inv in H as [(t' & tl' & E & ->)|(tl' & E & _)]; apply LCONS_inj in E as [E ->].
  - apply LCONS_inj in E as [-> ->]. auto.
  - destruct (LCONS_not_LNIL _ _ E).
Qed.
Lemma lfirst_nil tl r x : lfirst (LCONS LNIL tl) r x -> lfirst tl r x.
Proof.
  intros H. apply lfirst_inv in H as [(t' & tl' & E & _)|(tl' & E & H)]; apply LCONS_inj in E as [E ->].
  - destruct (LCONS_not_LNIL _ _ (eq_sym E)).
  - exact H.
Qed.
Lemma lfirst_det l r h : lfirst l r h -> forall r' h', lfirst l r' h' -> r' = r /\ h' = h.
Proof.
  induction 1 as [h t tl|tl r h _ IH]; intros r' h' K.
  - exact (lfirst_cons _ _ _ _ _ K).
  - apply IH, lfirst_nil, K.
Qed.

Definition lflatten_step (l : llist (llist A)) : option (llist (llist A) * A) :=
  match classical_dec (exists p, lfirst l (fst p) (snd p)) with
  | left H => SOME (proj1_sig (constructive_indefinite_description _ H))
  | right _ => NONE
  end.

Lemma lflatten_step_SOME l r h : lfirst l r h -> lflatten_step l = SOME (r, h).
Proof.
  intros H. unfold lflatten_step. destruct (classical_dec _) as [K|K].
  - destruct (constructive_indefinite_description _ K) as [[r' h'] K']. cbn in *.
    destruct (lfirst_det _ _ _ H _ _ K') as [-> ->]. reflexivity.
  - destruct K. exists (r, h). exact H.
Qed.
Lemma lflatten_step_NONE l : (forall r h, ~ lfirst l r h) -> lflatten_step l = NONE.
Proof.
  intros H. unfold lflatten_step. destruct (classical_dec _) as [[p K]|K]; [destruct (H _ _ K)|reflexivity].
Qed.

Definition LFLATTEN (l : llist (llist A)) : llist A := LUNFOLD lflatten_step l.

Lemma lflatten_step_nil tl : lflatten_step (LCONS LNIL tl) = lflatten_step tl.
Proof.
  destruct (classic (exists p, lfirst tl (fst p) (snd p))) as [[[r h] H]|H].
  - rewrite (lflatten_step_SOME _ _ _ H). apply lflatten_step_SOME, lfirst_later, H.
  - rewrite !lflatten_step_NONE; [reflexivity| |]; intros r h K; apply H; exists (r, h);
      [exact K|apply lfirst_nil, K].
Qed.

Lemma LFLATTEN_eqns :
  LFLATTEN LNIL = LNIL /\
  (forall t : llist (llist A), LFLATTEN (LCONS LNIL t) = LFLATTEN t) /\
  (forall h t tl, LFLATTEN (LCONS (LCONS h t) tl) = LCONS h (LFLATTEN (LCONS t tl))).
Proof.
  split; [|split].
  - apply LUNFOLD_NONE, lflatten_step_NONE. intros r h H.
    apply lfirst_inv in H as [(t' & tl' & E & _)|(tl' & E & _)]; destruct (LCONS_not_LNIL _ _ (eq_sym E)).
  - intros t. unfold LFLATTEN. rewrite (LUNFOLD_thm _ (LCONS LNIL t)), (LUNFOLD_thm _ t), lflatten_step_nil.
    reflexivity.
  - intros h t tl. apply LUNFOLD_SOME, lflatten_step_SOME, lfirst_here.
Qed.

Lemma LFLATTEN_all_nil l : every (eq LNIL) l -> LFLATTEN l = LNIL.
Proof.
  intros H. apply LUNFOLD_NONE, lflatten_step_NONE. intros r h K. revert H.
  induction K as [h t tl|tl r h _ IH]; intros H; apply (proj2 (every_thm _ _ _)) in H as [H1 H2].
  - destruct (LCONS_not_LNIL _ _ (eq_sym H1)).
  - exact (IH H2).
Qed.

(*! HOL "HOL/src/coalgebras/llistScript.sml" "LFLATTEN_EQ_NIL" *)
Theorem LFLATTEN_EQ_NIL : forall ll, LFLATTEN ll = LNIL <-> every (eq LNIL) ll.
Proof.
  intros ll. split; [|apply LFLATTEN_all_nil]. apply (every_coind _ (fun ll => LFLATTEN ll = LNIL)). clear.
  intros h t H. destruct (llist_CASES h) as [->|(x & xs & ->)].
  - split; [reflexivity|]. rewrite (proj1 (proj2 LFLATTEN_eqns)) in H. exact H.
  - rewrite (proj2 (proj2 LFLATTEN_eqns)) in H. destruct (LCONS_not_LNIL _ _ H).
Qed.

(*! HOL "HOL/src/coalgebras/llistScript.sml" "LFLATTEN" *)
Theorem LFLATTEN_spec `{IA : Inhabited A} : forall ll : llist (llist A),
  LFLATTEN ll =
  if classical_dec (every (eq LNIL) ll) then LNIL
  else if classical_dec (THE (LHD ll) = LNIL) then LFLATTEN (THE (LTL ll))
  else LCONS (THE (LHD (THE (LHD ll))))
             (LFLATTEN (LCONS (THE (LTL (THE (LHD ll)))) (THE (LTL ll)))).
Proof.
  intros ll. destruct (classical_dec _) as [H|H]; [apply LFLATTEN_all_nil, H|].
  destruct (llist_CASES ll) as [->|(l & t & ->)]; [destruct H; apply (proj1 (every_thm (eq LNIL) LNIL LNIL)); exact I|].
  rewrite (proj2 LHD_THM), (proj2 LTL_THM). cbn [THE].
  destruct (llist_CASES l) as [->|(x & xs & ->)]; destruct (classical_dec _) as [K|K].
  - apply (proj1 (proj2 LFLATTEN_eqns)).
  - destruct K; reflexivity.
  - destruct (LCONS_not_LNIL _ _ K).
  - rewrite (proj2 LHD_THM), (proj2 LTL_THM). apply (proj2 (proj2 LFLATTEN_eqns)).
Qed.

End Flatten.

(*! HOL "HOL/src/coalgebras/llistScript.sml" "LFLATTEN_THM" *)
Theorem LFLATTEN_THM : forall {A B C},
  LFLATTEN (LNIL : llist (llist A)) = LNIL /\
  (forall t : llist (llist B), LFLATTEN (LCONS LNIL t) = LFLATTEN t) /\
  (forall (h : C) t tl, LFLATTEN (LCONS (LCONS h t) tl) = LCONS h (LFLATTEN (LCONS t tl))).
Proof.
  intros. split; [apply LFLATTEN_eqns|]. split; [apply (proj1 (proj2 LFLATTEN_eqns))|apply (proj2 (proj2 LFLATTEN_eqns))].
Qed.
