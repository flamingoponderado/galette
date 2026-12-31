(** * HOL4 [itreeTau]: interaction trees with silent steps

    Port of [HOL/src/coalgebras/itreeTauScript.sml].  As in HOL (and as for
    [llist]), an [itree A E R] is a function from paths to [itree_el]
    satisfying [itree_rep_ok]; equality is therefore extensional
    ([itree_bisimulation]), which a coinductive Rocq type would not give.
    HOL's [('a,'e,'r) itree] is [itree A E R].

    - HOL's [itree_abs] is total and unspecified on functions that are not
      [itree_rep_ok]; here it returns the all-[Silence] tree on those.
    - HOL's case expression on trees is [itree_CASE].
    - HOL's coinductive [itree_wbisim] is a Rocq [CoInductive] predicate;
      HOL's generated coinduction rule is proved ([itree_wbisim_coind]).
    - HOL's sum injections [INL]/[INR] are [inl]/[inr].

    Not ported yet: [datatype_itree] and the TypeBase registration (no Rocq
    counterpart); the results on the [companion] theory
    ([itree_wbisim_coind_upto'], [upto_taus_func_def], [upto_taus_compatible],
    [itree_coind_upto_taus]) and on [fixedPoint] ([wbisim_functional_*]);
    [untau] and its theorems (over the tau-free [itree] theory); and
    [strong_bisim_upfrom_abs] / [weak_bisim_upfrom_abs] with their
    theorems. *)

From Galette Require Import Base Classical.
From Galette.HOL.src.num.theories Require Import arithmetic.
From Galette.HOL.src.list.src Require Import list.
From Galette.HOL.src.coretypes Require Import option.
From Galette.HOL.src.pred_set.src Require Import pred_set.
Open Scope N_scope.

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "itree_el" 32 *)
Inductive itree_el (E R : Type) : Type :=
| Event : E -> itree_el E R
| Return : R -> itree_el E R
| Silence : itree_el E R.
Arguments Event {E R} _.
Arguments Return {E R} _.
Arguments Silence {E R}.

Local Abbreviation itree_rep_ty A E R := (list (option A) -> itree_el E R).

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "path_ok_def" *)
Definition path_ok {A E R} (path : list (option A)) (f : itree_rep_ty A E R) : Prop :=
  forall xs y ys, path = xs ++ y :: ys ->
    match f xs with
    | Return _ => False         (* a path cannot continue past a Return *)
    | Silence => y = NONE       (* Silence consumes no input *)
    | Event _ => IS_SOME y = true (* the next element must be an input *)
    end.

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "itree_rep_ok_def" *)
Definition itree_rep_ok {A E R} (f : itree_rep_ty A E R) : Prop :=
  (* every bad path leads to the Silence element *)
  forall path, ~ path_ok path f -> f path = Silence.

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "type_inhabited" *)
Theorem type_inhabited : forall {A E R}, exists f : itree_rep_ty A E R, itree_rep_ok f.
Proof. intros. exists (fun _ => Silence). intros path _. reflexivity. Qed.

Record itree (A E R : Type) : Type := itree_abs_ok {
  itree_rep : itree_rep_ty A E R;
  itree_rep_is_ok : itree_rep_ok itree_rep
}.
Arguments itree_abs_ok {A E R} _ _.
Arguments itree_rep {A E R} _ _.
Arguments itree_rep_is_ok {A E R} _.

Lemma itree_rep_ok_Silence {A E R} : itree_rep_ok (fun _ : list (option A) => @Silence E R).
Proof. intros path _. reflexivity. Qed.

#[global] Instance itree_inhabited {A E R} : Inhabited (itree A E R) :=
  itree_abs_ok (fun _ => Silence) itree_rep_ok_Silence.

Definition itree_abs {A E R} (f : itree_rep_ty A E R) : itree A E R :=
  match classical_dec (itree_rep_ok f) with
  | left H => itree_abs_ok f H
  | right _ => itree_abs_ok (fun _ => Silence) itree_rep_ok_Silence
  end.

Section Reps.
Context {A E R : Type}.
Implicit Types t : itree A E R.

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "itree_rep_ok_itree_rep" *)
Theorem itree_rep_ok_itree_rep : forall t, itree_rep_ok (itree_rep t).
Proof. intros t. apply itree_rep_is_ok. Qed.

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "itree_rep_11" *)
Theorem itree_rep_11 : forall t1 t2, itree_rep t1 = itree_rep t2 <-> t1 = t2.
Proof.
  intros [f1 H1] [f2 H2]; cbn; split; intros H.
  - subst f2. f_equal. apply proof_irrelevance.
  - injection H; auto.
Qed.

Lemma itree_repabs (f : itree_rep_ty A E R) : itree_rep_ok f -> itree_rep (itree_abs f) = f.
Proof. intros H. unfold itree_abs. destruct (classical_dec _); [reflexivity|contradiction]. Qed.

Lemma itree_absrep t : itree_abs (itree_rep t) = t.
Proof. apply itree_rep_11, itree_repabs, itree_rep_is_ok. Qed.

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "itree_abs_11" *)
Theorem itree_abs_11 : forall r1 r2 : itree_rep_ty A E R,
  itree_rep_ok r1 /\ itree_rep_ok r2 -> (itree_abs r1 = itree_abs r2 <-> r1 = r2).
Proof.
  intros r1 r2 [H1 H2]; split; [|congruence].
  intros H. apply (f_equal itree_rep) in H. rewrite !itree_repabs in H by assumption. exact H.
Qed.

(** ** Constructors *)

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "Ret_rep_def" *)
Definition Ret_rep (x : R) : itree_rep_ty A E R :=
  fun path => match path with [] => Return x | _ => Silence end.

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "Tau_rep_def" *)
Definition Tau_rep (f : itree_rep_ty A E R) : itree_rep_ty A E R :=
  fun path => match path with
              | None :: rest => f rest
              | _ => Silence
              end.

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "Vis_rep_def" *)
Definition Vis_rep (e : E) (g : A -> itree_rep_ty A E R) : itree_rep_ty A E R :=
  fun path => match path with
              | [] => Event e
              | None :: rest => Silence
              | Some a :: rest => g a rest
              end.

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "Ret_def" *)
Definition Ret (x : R) : itree A E R := itree_abs (Ret_rep x).

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "Tau_def" *)
Definition Tau (t : itree A E R) : itree A E R := itree_abs (Tau_rep (itree_rep t)).

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "Vis_def" *)
Definition Vis (e : E) (g : A -> itree A E R) : itree A E R :=
  itree_abs (Vis_rep e (fun a => itree_rep (g a))).

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "itree_rep_ok_Ret" *)
Theorem itree_rep_ok_Ret : forall x : R, itree_rep_ok (Ret_rep x).
Proof.
  intros x [|y ys] H; [|reflexivity]. exfalso; apply H. intros xs y ys E1. destruct xs; discriminate.
Qed.

(** A path that is bad after its first element is bad. *)
Lemma path_ok_cons (f : itree_rep_ty A E R) (o : option A) (rest : list (option A)) :
  match f [] with Return _ => False | Silence => o = NONE | Event _ => IS_SOME o = true end ->
  path_ok rest (fun p => f (o :: p)) -> path_ok (o :: rest) f.
Proof.
  intros H0 H xs y ys E1. destruct xs as [|x xs]; cbn in E1; injection E1 as <- E1.
  - subst. exact H0.
  - apply (H xs y ys E1).
Qed.

Lemma path_ok_tail (f : itree_rep_ty A E R) (o : option A) (rest : list (option A)) :
  path_ok (o :: rest) f -> path_ok rest (fun p => f (o :: p)).
Proof. intros H xs y ys ->. apply (H (o :: xs) y ys). reflexivity. Qed.

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "itree_rep_ok_Tau" *)
Theorem itree_rep_ok_Tau : forall f, itree_rep_ok f -> itree_rep_ok (Tau_rep f).
Proof.
  intros f Hf [|[a|] rest] H; try reflexivity. cbn. apply Hf. intros K. apply H.
  apply path_ok_cons; [reflexivity|exact K].
Qed.

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "itree_rep_ok_Vis" *)
Theorem itree_rep_ok_Vis : forall (e : E) g, (forall a, itree_rep_ok (g a)) -> itree_rep_ok (Vis_rep e g).
Proof.
  intros e g Hg [|[a|] rest] H; try reflexivity.
  - exfalso; apply H. intros xs y ys E1. destruct xs; discriminate.
  - cbn. apply Hg. intros K. apply H. apply path_ok_cons; [reflexivity|exact K].
Qed.

Lemma rep_Ret x : itree_rep (Ret x) = Ret_rep x.
Proof. apply itree_repabs, itree_rep_ok_Ret. Qed.
Lemma rep_Tau t : itree_rep (Tau t) = Tau_rep (itree_rep t).
Proof. apply itree_repabs, itree_rep_ok_Tau, itree_rep_is_ok. Qed.
Lemma rep_Vis e g : itree_rep (Vis e g) = Vis_rep e (fun a => itree_rep (g a)).
Proof. apply itree_repabs, itree_rep_ok_Vis. intros; apply itree_rep_is_ok. Qed.

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "Ret_rep_11" *)
Theorem Ret_rep_11 : forall x y : R, Ret_rep x = Ret_rep y <-> x = y.
Proof. intros x y; split; [|congruence]. intros H. apply (f_equal (fun f => f [])) in H. cbn in H. congruence. Qed.

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "Ret_11" *)
Theorem Ret_11 : forall x y : R, Ret x = Ret y <-> x = y.
Proof. intros. rewrite <- itree_rep_11, !rep_Ret. apply Ret_rep_11. Qed.

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "Tau_rep_11" *)
Theorem Tau_rep_11 : forall x y, Tau_rep x = Tau_rep y <-> x = y.
Proof.
  intros x y; split; [|congruence]. intros H. apply functional_extensionality; intros p.
  exact (f_equal (fun f => f (None :: p)) H).
Qed.

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "Tau_11" *)
Theorem Tau_11 : forall x y, Tau x = Tau y <-> x = y.
Proof. intros. rewrite <- itree_rep_11, !rep_Tau, Tau_rep_11. apply itree_rep_11. Qed.

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "Vis_rep_11" *)
Theorem Vis_rep_11 : forall x y g g', Vis_rep x g = Vis_rep y g' <-> x = y /\ g = g'.
Proof.
  intros x y g g'; split; [|intros [-> ->]; reflexivity]. intros H. split.
  - apply (f_equal (fun f => f [])) in H. cbn in H. congruence.
  - apply functional_extensionality; intros a; apply functional_extensionality; intros p.
    exact (f_equal (fun f => f (Some a :: p)) H).
Qed.

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "Vis_11" *)
Theorem Vis_11 : forall x f y g, Vis x f = Vis y g <-> x = y /\ f = g.
Proof.
  intros. rewrite <- itree_rep_11, !rep_Vis, Vis_rep_11.
  split; intros [H1 H2]; (split; [exact H1|]); [|subst; reflexivity].
  apply functional_extensionality; intros a. apply itree_rep_11. exact (f_equal (fun h => h a) H2).
Qed.

Lemma Ret_ne_Tau x t : Ret x <> Tau t.
Proof. intros H. apply itree_rep_11 in H. rewrite rep_Ret, rep_Tau in H. apply (f_equal (fun f => f [])) in H. discriminate. Qed.
Lemma Ret_ne_Vis x e g : Ret x <> Vis e g.
Proof. intros H. apply itree_rep_11 in H. rewrite rep_Ret, rep_Vis in H. apply (f_equal (fun f => f [])) in H. discriminate. Qed.
Lemma Tau_ne_Vis t e g : Tau t <> Vis e g.
Proof. intros H. apply itree_rep_11 in H. rewrite rep_Tau, rep_Vis in H. apply (f_equal (fun f => f [])) in H. discriminate. Qed.

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "itree_distinct_lemma" *)
Theorem itree_distinct_lemma `{EqDecision (itree A E R)} : forall x t e g,
  ALL_DISTINCT [Ret x; Tau t; Vis e g].
Proof.
  intros. apply ALL_DISTINCT_NoDup_list. repeat constructor; cbn; intros K;
    repeat (destruct K as [K|K]); try contradiction;
    first [exact (Ret_ne_Tau _ _ (eq_sym K))|exact (Ret_ne_Vis _ _ _ (eq_sym K))
          |exact (Tau_ne_Vis _ _ _ (eq_sym K))].
Qed.

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "itree_distinct" *)
Theorem itree_distinct : forall x t e g, Ret x <> Tau t /\ Ret x <> Vis e g /\ Tau t <> Vis e g.
Proof. intros. split; [apply Ret_ne_Tau|split; [apply Ret_ne_Vis|apply Tau_ne_Vis]]. Qed.

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "rep_exists" *)
Theorem rep_exists : forall f : itree_rep_ty A E R, itree_rep_ok f ->
  (exists x, f = Ret_rep x) \/
  (exists u, f = Tau_rep u /\ itree_rep_ok u) \/
  (exists a g, f = Vis_rep a g /\ forall v, itree_rep_ok (g v)).
Proof.
  intros f Hf. destruct (f []) as [e|r|] eqn:E0.
  - right; right. exists e, (fun a p => f (Some a :: p)). split.
    + apply functional_extensionality; intros [|[a|] p]; cbn; [exact E0|reflexivity|].
      apply Hf. intros K. specialize (K [] None p eq_refl). rewrite E0 in K. discriminate.
    + intros a p Hp. apply Hf. intros K. apply Hp. apply path_ok_tail, K.
  - left. exists r. apply functional_extensionality; intros [|o p]; cbn; [exact E0|].
    apply Hf. intros K. specialize (K [] o p eq_refl). rewrite E0 in K. exact K.
  - right; left. exists (fun p => f (None :: p)). split.
    + apply functional_extensionality; intros [|[a|] p]; cbn; [exact E0| |reflexivity].
      apply Hf. intros K. specialize (K [] (Some a) p eq_refl). rewrite E0 in K. discriminate.
    + intros p Hp. apply Hf. intros K. apply Hp. apply path_ok_tail, K.
Qed.

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "itree_cases" *)
Theorem itree_cases : forall t,
  (exists x, t = Ret x) \/ (exists u, t = Tau u) \/ (exists a g, t = Vis a g).
Proof.
  intros t. destruct (rep_exists _ (itree_rep_is_ok t)) as [[x H]|[[u [H Hu]]|[a [g [H Hg]]]]].
  - left; exists x. apply itree_rep_11. rewrite rep_Ret. exact H.
  - right; left; exists (itree_abs u). apply itree_rep_11. rewrite rep_Tau, itree_repabs by exact Hu. exact H.
  - right; right; exists a, (fun v => itree_abs (g v)). apply itree_rep_11. rewrite rep_Vis, H. f_equal.
    apply functional_extensionality; intros v. symmetry. apply itree_repabs, Hg.
Qed.

End Reps.

(** The conjuncts of HOL's [itree_11] have the same three type variables in
    different roles; here they are independent. *)
(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "itree_11" *)
Theorem itree_11 : forall {A1 E1 R1 A2 E2 R2 A3 E3 R3},
  (forall x y : R1, (Ret x : itree A1 E1 R1) = Ret y <-> x = y) /\
  (forall x y : itree A2 E2 R2, Tau x = Tau y <-> x = y) /\
  (forall x (f : A3 -> itree A3 E3 R3) y g, Vis x f = Vis y g <-> x = y /\ f = g).
Proof. intros. exact (conj Ret_11 (conj Tau_11 Vis_11)). Qed.

Ltac itree_case t :=
  let H := fresh in
  destruct (itree_cases t) as [[? H]|[[? H]|[? [? H]]]]; try subst t; try rewrite H in *.

(** Solve or simplify equations between constructors. *)
Ltac itree_inv :=
  repeat match goal with
  | H : Ret _ = Ret _ |- _ => apply (proj1 (Ret_11 _ _)) in H
  | H : Tau _ = Tau _ |- _ => apply (proj1 (Tau_11 _ _)) in H
  | H : Vis _ _ = Vis _ _ |- _ =>
      let H1 := fresh in let H2 := fresh in
      apply (proj1 (Vis_11 _ _ _ _)) in H; destruct H as [H1 H2]
  | H : Ret _ = Tau _ |- _ => destruct (Ret_ne_Tau _ _ H)
  | H : Tau _ = Ret _ |- _ => destruct (Ret_ne_Tau _ _ (eq_sym H))
  | H : Ret _ = Vis _ _ |- _ => destruct (Ret_ne_Vis _ _ _ H)
  | H : Vis _ _ = Ret _ |- _ => destruct (Ret_ne_Vis _ _ _ (eq_sym H))
  | H : Tau _ = Vis _ _ |- _ => destruct (Tau_ne_Vis _ _ _ H)
  | H : Vis _ _ = Tau _ |- _ => destruct (Tau_ne_Vis _ _ _ (eq_sym H))
  end; subst.

(** ** Case expressions *)

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "itree_CASE" 322 *)
Definition itree_CASE {A E R B} (t : itree A E R) (ret : R -> B) (tau : itree A E R -> B)
    (vis : E -> (A -> itree A E R) -> B) : B :=
  match itree_rep t [] with
  | Return r => ret r
  | Silence => tau (itree_abs (fun path => itree_rep t (None :: path)))
  | Event e => vis e (fun a => itree_abs (fun path => itree_rep t (Some a :: path)))
  end.

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "itree_CASE" 330 *)
Theorem itree_CASE_thm : forall {A E R B} (ret : R -> B) (tau : itree A E R -> B) vis r t (a : E) g,
  itree_CASE (Ret r) ret tau vis = ret r /\
  itree_CASE (Tau t) ret tau vis = tau t /\
  itree_CASE (Vis a g) ret tau vis = vis a g.
Proof.
  intros. unfold itree_CASE. rewrite rep_Ret, rep_Tau, rep_Vis. cbn.
  split; [reflexivity|split; f_equal].
  - apply (itree_absrep t).
  - apply functional_extensionality; intros b. apply (itree_absrep (g b)).
Qed.

Lemma itree_CASE_Ret {A E R B} (ret : R -> B) (tau : itree A E R -> B) (vis : E -> _ -> B) r :
  itree_CASE (Ret r) ret tau vis = ret r.
Proof. unfold itree_CASE. rewrite rep_Ret. reflexivity. Qed.
Lemma itree_CASE_Tau {A E R B} (ret : R -> B) (tau : itree A E R -> B) (vis : E -> _ -> B) t :
  itree_CASE (Tau t) ret tau vis = tau t.
Proof. unfold itree_CASE. rewrite rep_Tau. cbn. f_equal. apply (itree_absrep t). Qed.
Lemma itree_CASE_Vis {A E R B} (ret : R -> B) (tau : itree A E R -> B) (vis : E -> _ -> B) a g :
  itree_CASE (Vis a g) ret tau vis = vis a g.
Proof.
  unfold itree_CASE. rewrite rep_Vis. cbn. f_equal.
  apply functional_extensionality; intros b. apply (itree_absrep (g b)).
Qed.
Ltac itree_CASE_simp := rewrite ?itree_CASE_Ret, ?itree_CASE_Tau, ?itree_CASE_Vis.

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "itree_CASE_eq" *)
Theorem itree_CASE_eq : forall {A E R B} (t : itree A E R) (ret : R -> B) tau vis v,
  itree_CASE t ret tau vis = v <->
  (exists r, t = Ret r /\ ret r = v) \/
  (exists u, t = Tau u /\ tau u = v) \/
  (exists a g, t = Vis a g /\ vis a g = v).
Proof.
  intros A E R B t ret tau vis v. split.
  - intros <-. itree_case t; itree_CASE_simp; eauto 7.
  - intros [[r [-> <-]]|[[u [-> <-]]|[a [g [-> <-]]]]]; itree_CASE_simp; reflexivity.
Qed.

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "itree_CASE_elim" *)
Theorem itree_CASE_elim : forall {A E R B} (t : itree A E R) (ret : R -> B) tau vis (f : B -> Prop),
  f (itree_CASE t ret tau vis) <->
  (exists r, t = Ret r /\ f (ret r)) \/
  (exists u, t = Tau u /\ f (tau u)) \/
  (exists a g, t = Vis a g /\ f (vis a g)).
Proof.
  intros A E R B t ret tau vis f. split.
  - itree_case t; itree_CASE_simp; eauto 7.
  - intros [[r [-> H]]|[[u [-> H]]|[a [g [-> H]]]]]; itree_CASE_simp; exact H.
Qed.

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "itree_CASE_cong" *)
Theorem itree_CASE_cong : forall {A E R B} (M M' : itree A E R) (ret : R -> B) tau vis ret' tau' vis',
  M = M' /\
  (forall x, M' = Ret x -> ret x = ret' x) /\
  (forall t, M' = Tau t -> tau t = tau' t) /\
  (forall a g, M' = Vis a g -> vis a g = vis' a g) ->
  itree_CASE M ret tau vis = itree_CASE M' ret' tau' vis'.
Proof.
  intros A E R B M M' ret tau vis ret' tau' vis' [-> [H1 [H2 H3]]].
  itree_case M'; itree_CASE_simp; auto.
Qed.

(** ** Unfold *)

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "itree_next" *)
Inductive itree_next (A E R S : Type) : Type :=
| Ret' : R -> itree_next A E R S
| Tau' : S -> itree_next A E R S
| Vis' : E -> (A -> S) -> itree_next A E R S.
Arguments Ret' {A E R S} _.
Arguments Tau' {A E R S} _.
Arguments Vis' {A E R S} _ _.

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "itree_unfold_path_def" *)
Fixpoint itree_unfold_path {A E R S} (f : S -> itree_next A E R S) (seed : S)
    (path : list (option A)) : itree_el E R :=
  match path with
  | [] => match f seed with
          | Ret' r => Return r
          | Tau' s => Silence
          | Vis' e g => Event e
          end
  | None :: rest => match f seed with
                    | Ret' r => Silence
                    | Tau' s => itree_unfold_path f s rest
                    | Vis' e g => Silence
                    end
  | Some n :: rest => match f seed with
                      | Ret' r => Silence
                      | Tau' s => Silence
                      | Vis' e g => itree_unfold_path f (g n) rest
                      end
  end.

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "itree_unfold" 403 *)
Definition itree_unfold {A E R S} (f : S -> itree_next A E R S) (seed : S) : itree A E R :=
  itree_abs (itree_unfold_path f seed).

Lemma itree_rep_ok_unfold_path {A E R S} (f : S -> itree_next A E R S) s :
  itree_rep_ok (itree_unfold_path f s).
Proof.
  intros path; revert s; induction path as [|o path IH]; intros s H.
  - exfalso; apply H. intros xs y ys E1. destruct xs; discriminate.
  - destruct o as [a|]; cbn; destruct (f s) as [r|s'|e g] eqn:Ef; try reflexivity;
      apply IH; intros K; apply H; (apply path_ok_cons; [cbn; rewrite Ef; reflexivity|]);
      intros xs y ys E1; cbn; rewrite Ef; exact (K xs y ys E1).
Qed.

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "itree_rep_abs_itree_unfold_path" *)
Theorem itree_rep_abs_itree_unfold_path : forall {A E R S} (f : S -> itree_next A E R S) s,
  itree_rep (itree_abs (itree_unfold_path f s)) = itree_unfold_path f s.
Proof. intros. apply itree_repabs, itree_rep_ok_unfold_path. Qed.

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "itree_unfold" 429 *)
Theorem itree_unfold_thm : forall {A E R S} (f : S -> itree_next A E R S) seed,
  itree_unfold f seed =
  match f seed with
  | Ret' r => Ret r
  | Tau' s => Tau (itree_unfold f s)
  | Vis' e g => Vis e (fun a => itree_unfold f (g a))
  end.
Proof.
  intros. apply itree_rep_11. unfold itree_unfold at 1. rewrite itree_rep_abs_itree_unfold_path.
  destruct (f seed) as [r|s|e g] eqn:Ef; rewrite ?rep_Ret, ?rep_Tau, ?rep_Vis;
    apply functional_extensionality; intros [|[a|] p]; cbn; rewrite Ef; try reflexivity;
    unfold itree_unfold; rewrite itree_rep_abs_itree_unfold_path; reflexivity.
Qed.

(** ** Bisimulation *)

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "itree_el_thm" *)
Theorem itree_el_thm : forall {A A1 E1 E2 E3 E4 E5 R1 R2 R3}
    (r : R1) (t : itree A E2 R2) (e : E3) (g : A -> itree A E3 R3) ns a,
  itree_rep (Ret r : itree A1 E1 R1) [] = Return r /\
  itree_rep (Tau t) [] = Silence /\
  itree_rep (Vis e g) [] = Event e /\
  itree_rep (Ret r : itree A E4 R1) (NONE :: ns) = Silence /\
  itree_rep (Tau t) (NONE :: ns) = itree_rep t ns /\
  itree_rep (Vis e g) (NONE :: ns) = Silence /\
  itree_rep (Ret r : itree A E5 R1) (SOME a :: ns) = Silence /\
  itree_rep (Tau t) (SOME a :: ns) = Silence /\
  itree_rep (Vis e g) (SOME a :: ns) = itree_rep (g a) ns.
Proof. intros. rewrite !rep_Ret, rep_Tau, rep_Vis. repeat split. Qed.

Section Bisim.
Context {A E R : Type}.
Implicit Types t : itree A E R.

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "itree_bisimulation" *)
Theorem itree_bisimulation : forall t1 t2,
  t1 = t2 <->
  exists Rel, Rel t1 t2 /\
    (forall x t, Rel (Ret x) t -> t = Ret x) /\
    (forall u t, Rel (Tau u) t -> exists v, t = Tau v /\ Rel u v) /\
    (forall a f t, Rel (Vis a f) t -> exists g, t = Vis a g /\ forall s, Rel (f s) (g s)).
Proof.
  intros t1 t2; split.
  - intros ->. exists eq. split; [reflexivity|]. split; [auto|]. split; intros; subst; eauto.
  - intros [Rel [H0 [HR [HT HV]]]]. apply itree_rep_11, functional_extensionality. intros path.
    revert t1 t2 H0; induction path as [|o path IH]; intros t1 t2 H0; itree_case t1.
    + rewrite (HR _ _ H0). reflexivity.
    + destruct (HT _ _ H0) as [v [-> _]]. rewrite !rep_Tau. reflexivity.
    + destruct (HV _ _ _ H0) as [g [-> _]]. rewrite !rep_Vis. reflexivity.
    + rewrite (HR _ _ H0). reflexivity.
    + destruct (HT _ _ H0) as [v [-> K]]. rewrite !rep_Tau. destruct o; cbn; auto.
    + destruct (HV _ _ _ H0) as [g [-> K]]. rewrite !rep_Vis. destruct o; cbn; auto.
Qed.

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "itree_strong_bisimulation" *)
Theorem itree_strong_bisimulation : forall t1 t2,
  t1 = t2 <->
  exists Rel, Rel t1 t2 /\
    (forall x t, Rel (Ret x) t -> t = Ret x) /\
    (forall u t, Rel (Tau u) t -> exists v, t = Tau v /\ (Rel u v \/ u = v)) /\
    (forall a f t, Rel (Vis a f) t -> exists g, t = Vis a g /\ forall s, Rel (f s) (g s) \/ f s = g s).
Proof.
  intros t1 t2; split.
  - intros ->. exists eq. split; [reflexivity|]. split; [auto|]. split; intros; subst; eauto.
  - intros [Rel [H0 [HR [HT HV]]]]. apply itree_bisimulation. exists (fun x y => Rel x y \/ x = y).
    split; [auto|]. split; [|split].
    + intros x t [H|<-]; auto.
    + intros u t [H|<-]; eauto.
    + intros a f t [H|<-]; eauto.
Qed.

End Bisim.

(** ** Combinators *)

(** The step function of [itree_bind]. *)
Definition bind_step {A E R R'} (k : R -> itree A E R') (x : itree A E R + itree A E R')
    : itree_next A E R' (itree A E R + itree A E R') :=
  match x with
  | inl t => itree_CASE t
      (fun r => itree_CASE (k r) (fun s => Ret' s) (fun t => Tau' (inr t))
                  (fun e g => Vis' e (fun a => inr (g a))))
      (fun t => Tau' (inl t))
      (fun e g => Vis' e (fun a => inl (g a)))
  | inr t => itree_CASE t (fun r => Ret' r) (fun t => Tau' (inr t))
      (fun e g => Vis' e (fun a => inr (g a)))
  end.

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "itree_bind_def" *)
Definition itree_bind {A E R R'} (t : itree A E R) (k : R -> itree A E R') : itree A E R' :=
  itree_unfold (bind_step k) (inl t).

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "itree_unfold_bind_INR" *)
Theorem itree_unfold_bind_INR : forall {A E R R'} (k : R -> itree A E R') u,
  itree_unfold (bind_step k) (inr u) = u.
Proof.
  intros. apply itree_bisimulation. exists (fun x y => x = itree_unfold (bind_step k) (inr y)).
  split; [reflexivity|]. split; [|split]; intros * H; itree_case t;
    rewrite itree_unfold_thm in H; cbn in H; revert H; itree_CASE_simp; intros H; itree_inv; eauto.
Qed.

Section Bind.
Context {A E R R' : Type}.

Lemma itree_bind_Ret (r : R) (k : R -> itree A E R') : itree_bind (Ret r) k = k r.
Proof.
  unfold itree_bind. rewrite itree_unfold_thm. cbn. rewrite itree_CASE_Ret.
  itree_case (k r); itree_CASE_simp; [reflexivity|f_equal; apply itree_unfold_bind_INR|].
  f_equal. apply functional_extensionality; intros a. apply itree_unfold_bind_INR.
Qed.
Lemma itree_bind_Tau (t : itree A E R) (k : R -> itree A E R') : itree_bind (Tau t) k = Tau (itree_bind t k).
Proof. unfold itree_bind. rewrite itree_unfold_thm. cbn. rewrite itree_CASE_Tau. reflexivity. Qed.
Lemma itree_bind_Vis (e : E) k' (k : R -> itree A E R') :
  itree_bind (Vis e k') k = Vis e (fun x => itree_bind (k' x) k).
Proof. unfold itree_bind. rewrite itree_unfold_thm. cbn. rewrite itree_CASE_Vis. reflexivity. Qed.

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "itree_bind_thm" *)
Theorem itree_bind_thm : forall (r : R) (t : itree A E R) (e : E) k' (k : R -> itree A E R'),
  itree_bind (Ret r) k = k r /\
  itree_bind (Tau t) k = Tau (itree_bind t k) /\
  itree_bind (Vis e k') k = Vis e (fun x => itree_bind (k' x) k).
Proof. intros. split; [apply itree_bind_Ret|split; [apply itree_bind_Tau|apply itree_bind_Vis]]. Qed.
End Bind.

Ltac bind_simp := rewrite ?itree_bind_Ret, ?itree_bind_Tau, ?itree_bind_Vis.
Ltac bind_simp_in H := rewrite ?itree_bind_Ret, ?itree_bind_Tau, ?itree_bind_Vis in H.

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "itree_bind_right_identity" *)
Theorem itree_bind_right_identity : forall {A E R} (t : itree A E R), itree_bind t Ret = t.
Proof.
  intros. apply itree_bisimulation. exists (fun x y => x = itree_bind y Ret).
  split; [reflexivity|]. split; [|split]; intros * H; itree_case t0; bind_simp_in H; itree_inv; eauto.
Qed.

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "itree_bind_assoc" *)
Theorem itree_bind_assoc : forall {A E R R' R''} (t : itree A E R) (k : R -> itree A E R') (k' : R' -> itree A E R''),
  itree_bind (itree_bind t k) k' = itree_bind t (fun x => itree_bind (k x) k').
Proof.
  intros. apply itree_strong_bisimulation.
  exists (fun x y => x = y \/ exists t, x = itree_bind (itree_bind t k) k' /\
                                y = itree_bind t (fun x => itree_bind (k x) k')).
  split; [eauto|]. split; [|split].
  - intros x y [<-|[t1 [H1 ->]]]; [reflexivity|]. itree_case t1; bind_simp_in H1; bind_simp; itree_inv; auto.
  - intros u y [<-|[t1 [H1 ->]]]; [eauto|]. itree_case t1; bind_simp_in H1; bind_simp; itree_inv; eauto 7.
  - intros a f y [<-|[t1 [H1 ->]]]; [eauto 6|]. itree_case t1; bind_simp_in H1; bind_simp; itree_inv; [eauto 6|].
    eexists. split; [reflexivity|]. intros s. left. right. eauto.
Qed.

(** The step function of [itree_iter]. *)
Definition iter_step {A E S R} (body : S -> itree A E (S + R)) (x : itree A E (S + R))
    : itree_next A E R (itree A E (S + R)) :=
  itree_CASE x
    (fun v => match v with inl seed' => Tau' (body seed') | inr v => Ret' v end)
    (fun u => Tau' u)
    (fun e g => Vis' e g).

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "itree_iter_def" *)
Definition itree_iter {A E S R} (body : S -> itree A E (S + R)) (seed : S) : itree A E R :=
  itree_unfold (iter_step body) (body seed).

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "itree_iter_thm" *)
Theorem itree_iter_thm : forall {A E S R} (body : S -> itree A E (S + R)) seed,
  itree_iter body seed =
  itree_bind (body seed)
    (fun x => match x with inl a => Tau (itree_iter body a) | inr b => Ret b end).
Proof.
  intros. unfold itree_iter at 1. generalize (body seed) as t0. intros t0.
  apply itree_strong_bisimulation.
  exists (fun x y => exists t, x = itree_unfold (iter_step body) t /\
     y = itree_bind t (fun x => match x with inl a => Tau (itree_iter body a) | inr b => Ret b end)).
  split; [eauto|].
  split; [|split]; intros * [t1 [H1 H2]]; itree_case t1; bind_simp_in H2;
    rewrite itree_unfold_thm in H1; unfold iter_step at 1 in H1; revert H1; itree_CASE_simp; intros H1;
    try (match goal with v : (_ + _)%type |- _ => destruct v end); itree_inv; eauto 6.
Qed.

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "itree_loop_def" *)
Definition itree_loop {A E C S R} (body : C + S -> itree A E (C + R)) (seed : S) : itree A E R :=
  itree_iter (fun x => itree_bind (body x)
                (fun cb => match cb with
                           | inl c => Ret (inl (inl c))
                           | inr b => Ret (inr b)
                           end)) (inr seed).

(** ** Weak termination-sensitive bisimulation *)

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "strip_tau" *)
Inductive strip_tau {A E R} : itree A E R -> itree A E R -> Prop :=
| strip_tau_Tau t t' : strip_tau t t' -> strip_tau (Tau t) t'
| strip_tau_Vis e k : strip_tau (Vis e k) (Vis e k)
| strip_tau_Ret v : strip_tau (Ret v) (Ret v).

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "itree_wbisim" *)
CoInductive itree_wbisim {A E R} : itree A E R -> itree A E R -> Prop :=
| itree_wbisim_Tau t t' : itree_wbisim t t' -> itree_wbisim (Tau t) (Tau t')
| itree_wbisim_Vis t t' e k k' :
    strip_tau t (Vis e k) -> strip_tau t' (Vis e k') ->
    (forall r, itree_wbisim (k r) (k' r)) -> itree_wbisim t t'
| itree_wbisim_Ret t t' r : strip_tau t (Ret r) -> strip_tau t' (Ret r) -> itree_wbisim t t'.

Section WBisim.
Context {A E R : Type}.
Implicit Types t u : itree A E R.

Lemma strip_tau_to_Tau t t' : ~ strip_tau t' (Tau t).
Proof. intros H. remember (Tau t) as x eqn:Ex. induction H; itree_inv; auto. Qed.
Lemma strip_tau_Tau_iff t t' : strip_tau (Tau t) t' <-> strip_tau t t'.
Proof. split; [|constructor; assumption]. intros H. inversion H; itree_inv; assumption. Qed.

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "strip_tau_simps2" *)
Theorem strip_tau_simps2 : forall v v' : R, strip_tau (Ret v : itree A E R) (Ret v') <-> v = v'.
Proof. intros; split; [|intros ->; constructor]. intros H. inversion H; itree_inv; reflexivity. Qed.

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "strip_tau_simps3" *)
Theorem strip_tau_simps3 : forall e k e' k',
  strip_tau (Vis e k : itree A E R) (Vis e' k') <-> e = e' /\ k = k'.
Proof. intros; split; [|intros [-> ->]; constructor]. intros H. inversion H; itree_inv; auto. Qed.

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "strip_tau_simps" *)
Theorem strip_tau_simps : forall {A' E' R'} t t' (v : R') e k,
  (strip_tau t' (Tau t) <-> False) /\
  (strip_tau (Ret v) (Vis e k : itree A' E' R') <-> False) /\
  (strip_tau (Vis e k) (Ret v : itree A' E' R') <-> False) /\
  (strip_tau (Tau t) t' <-> strip_tau t t').
Proof.
  intros. split; [|split; [|split]].
  - split; [apply strip_tau_to_Tau|contradiction].
  - split; [|contradiction]. intros H. inversion H; itree_inv.
  - split; [|contradiction]. intros H. inversion H; itree_inv.
  - apply strip_tau_Tau_iff.
Qed.

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "strip_tau_inj" *)
Theorem strip_tau_inj : forall t t' t'', strip_tau t t' /\ strip_tau t t'' -> t' = t''.
Proof.
  intros t t' t'' [H H2]. induction H as [t t' H IH|e k|v].
  - apply IH, strip_tau_Tau_iff, H2.
  - inversion H2; itree_inv; reflexivity.
  - inversion H2; itree_inv; reflexivity.
Qed.

(** HOL's generated [itree_wbisim_cases]. *)
Lemma itree_wbisim_cases t t' : itree_wbisim t t' <->
  (exists t2 t3, t = Tau t2 /\ t' = Tau t3 /\ itree_wbisim t2 t3) \/
  (exists e k k', strip_tau t (Vis e k) /\ strip_tau t' (Vis e k') /\ forall r, itree_wbisim (k r) (k' r)) \/
  (exists r, strip_tau t (Ret r) /\ strip_tau t' (Ret r)).
Proof.
  split.
  - intros H; destruct H; eauto 9.
  - intros [[t2 [t3 [-> [-> H]]]]|[[e [k [k' [H1 [H2 H3]]]]]|[r [H1 H2]]]];
      [constructor 1|econstructor 2|econstructor 3]; eauto.
Qed.

(** HOL's generated [itree_wbisim_coind]. *)
Lemma itree_wbisim_coind : forall Rel : itree A E R -> itree A E R -> Prop,
  (forall t t', Rel t t' ->
     (exists t2 t3, t = Tau t2 /\ t' = Tau t3 /\ Rel t2 t3) \/
     (exists e k k', strip_tau t (Vis e k) /\ strip_tau t' (Vis e k') /\ forall r, Rel (k r) (k' r)) \/
     (exists r, strip_tau t (Ret r) /\ strip_tau t' (Ret r))) ->
  forall t t', Rel t t' -> itree_wbisim t t'.
Proof.
  intros Rel H. cofix CH. intros t t' HR.
  destruct (H t t' HR) as [[t2 [t3 [-> [-> H1]]]]|[[e [k [k' [H1 [H2 H3]]]]]|[r [H1 H2]]]].
  - constructor 1. apply CH, H1.
  - econstructor 2; [exact H1|exact H2|]. intros r. apply CH, H3.
  - econstructor 3; eassumption.
Qed.

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "itree_wbisim_strong_coind" *)
Theorem itree_wbisim_strong_coind : forall Rel : itree A E R -> itree A E R -> Prop,
  (forall t t', Rel t t' ->
     (exists t2 t3, t = Tau t2 /\ t' = Tau t3 /\ (Rel t2 t3 \/ itree_wbisim t2 t3)) \/
     (exists e k k', strip_tau t (Vis e k) /\ strip_tau t' (Vis e k') /\
        forall r, Rel (k r) (k' r) \/ itree_wbisim (k r) (k' r)) \/
     (exists r, strip_tau t (Ret r) /\ strip_tau t' (Ret r))) ->
  forall t t', Rel t t' -> itree_wbisim t t'.
Proof.
  intros Rel H t t' HR. apply (itree_wbisim_coind (fun x y => Rel x y \/ itree_wbisim x y)); [|auto].
  intros x y [K|K]; [exact (H x y K)|].
  apply itree_wbisim_cases in K.
  destruct K as [[t2 [t3 [-> [-> K]]]]|[[e [k [k' [K1 [K2 K3]]]]]|K]]; eauto 10.
Qed.

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "itree_wbisim_coind_upto_equiv" *)
Theorem itree_wbisim_coind_upto_equiv : forall (Rel : itree A E R -> itree A E R -> Prop) t t',
  itree_wbisim t t' ->
  (exists t2 t3, t = Tau t2 /\ t' = Tau t3 /\ (Rel t2 t3 \/ itree_wbisim t2 t3)) \/
  (exists e k k', strip_tau t (Vis e k) /\ strip_tau t' (Vis e k') /\
     forall r, Rel (k r) (k' r) \/ itree_wbisim (k r) (k' r)) \/
  (exists r, strip_tau t (Ret r) /\ strip_tau t' (Ret r)).
Proof.
  intros Rel t t' K. apply itree_wbisim_cases in K.
  destruct K as [[t2 [t3 [-> [-> K]]]]|[[e [k [k' [K1 [K2 K3]]]]]|K]]; eauto 10.
Qed.

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "itree_wbisim_coind_upto" *)
Theorem itree_wbisim_coind_upto : forall Rel : itree A E R -> itree A E R -> Prop,
  (forall t t', Rel t t' ->
     (exists t2 t3, t = Tau t2 /\ t' = Tau t3 /\ (Rel t2 t3 \/ itree_wbisim t2 t3)) \/
     (exists e k k', strip_tau t (Vis e k) /\ strip_tau t' (Vis e k') /\
        forall r, Rel (k r) (k' r) \/ itree_wbisim (k r) (k' r)) \/
     (exists r, strip_tau t (Ret r) /\ strip_tau t' (Ret r)) \/
     itree_wbisim t t') ->
  forall t t', Rel t t' -> itree_wbisim t t'.
Proof.
  intros Rel H. apply itree_wbisim_strong_coind. intros t t' HR.
  destruct (H t t' HR) as [K|[K|[K|K]]]; auto. apply itree_wbisim_coind_upto_equiv, K.
Qed.

Lemma strip_tau_cases_self t : (exists t', strip_tau t t') \/ exists u, t = Tau u.
Proof. itree_case t; [left; eexists; constructor|right; eauto|left; eexists; constructor]. Qed.

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "itree_wbisim_refl" *)
Theorem itree_wbisim_refl : forall t, itree_wbisim t t.
Proof.
  intros t. apply (itree_wbisim_coind eq); [|reflexivity]. intros x ? <-. itree_case x.
  - right; right. eexists; split; constructor.
  - left. eauto.
  - right; left. do 3 eexists; split; [constructor|split; [constructor|reflexivity]].
Qed.

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "itree_wbisim_sym" *)
Theorem itree_wbisim_sym : forall t t', itree_wbisim t t' -> itree_wbisim t' t.
Proof.
  intros t t' H. apply (itree_wbisim_coind (fun x y => itree_wbisim y x)); [|exact H]. clear.
  intros x y K. apply itree_wbisim_cases in K.
  destruct K as [[t2 [t3 [-> [-> K]]]]|[[e [k [k' [K1 [K2 K3]]]]]|[r [K1 K2]]]]; eauto 10.
Qed.

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "itree_wbisim_tau" *)
Theorem itree_wbisim_tau : forall t t', itree_wbisim (Tau t) t' -> itree_wbisim t t'.
Proof.
  apply (itree_wbisim_strong_coind (fun t t' => itree_wbisim (Tau t) t')). intros t t' K.
  apply itree_wbisim_cases in K.
  destruct K as [[t2 [t3 [E1 [-> K]]]]|[[e [k [k' [K1 [K2 K3]]]]]|[r [K1 K2]]]].
  - itree_inv. apply itree_wbisim_cases in K.
    destruct K as [[t4 [t5 [-> [-> K]]]]|[[e [k [k' [K1 [K2 K3]]]]]|[r [K1 K2]]]].
    + left. exists t4, (Tau t5). split; [reflexivity|]. split; [reflexivity|]. left. constructor. exact K.
    + right; left. exists e, k, k'. split; [exact K1|]. split; [constructor; exact K2|auto].
    + right; right. exists r. split; [exact K1|constructor; exact K2].
  - apply (proj1 (strip_tau_Tau_iff _ _)) in K1. right; left. exists e, k, k'.
    split; [exact K1|]. split; [exact K2|]. intros r. right. apply K3.
  - apply (proj1 (strip_tau_Tau_iff _ _)) in K1. right; right. exists r. auto.
Qed.

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "itree_wbisim_tau_eqn0" *)
Theorem itree_wbisim_tau_eqn0 : forall t t',
  (exists t0, t = Tau t0 /\ itree_wbisim t0 t') -> itree_wbisim t t'.
Proof.
  apply (itree_wbisim_strong_coind (fun t t' => exists t0, t = Tau t0 /\ itree_wbisim t0 t')).
  intros t t' [t0 [-> K]]. apply itree_wbisim_cases in K.
  destruct K as [[t2 [t3 [-> [-> K]]]]|[[e [k [k' [K1 [K2 K3]]]]]|[r [K1 K2]]]].
  - left. eauto 9.
  - right; left. exists e, k, k'. split; [constructor; exact K1|auto].
  - right; right. exists r. split; [constructor; exact K1|exact K2].
Qed.

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "itree_wbisim_tau_eqn" *)
Theorem itree_wbisim_tau_eqn : forall t1 t2,
  (itree_wbisim (Tau t1) t2 <-> itree_wbisim t1 t2) /\
  (itree_wbisim t1 (Tau t2) <-> itree_wbisim t1 t2).
Proof.
  assert (H : forall t1 t2, itree_wbisim (Tau t1) t2 <-> itree_wbisim t1 t2)
    by (intros; split; [apply itree_wbisim_tau|intros; apply itree_wbisim_tau_eqn0; eauto]).
  intros t1 t2; split; [apply H|].
  split; intros K; apply itree_wbisim_sym, H, itree_wbisim_sym, K.
Qed.

Lemma itree_wbisim_TauL_intro t t' : itree_wbisim t t' -> itree_wbisim (Tau t) t'.
Proof. apply (proj2 (proj1 (itree_wbisim_tau_eqn t t'))). Qed.
Lemma itree_wbisim_TauR_intro t t' : itree_wbisim t t' -> itree_wbisim t (Tau t').
Proof. apply (proj2 (proj2 (itree_wbisim_tau_eqn t t'))). Qed.

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "itree_wbisim_tau_eq" *)
Theorem itree_wbisim_tau_eq : forall t, itree_wbisim (Tau t) t.
Proof. intros. apply itree_wbisim_TauL_intro, itree_wbisim_refl. Qed.

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "itree_wbisim_vis" *)
Theorem itree_wbisim_vis : forall e (k1 k2 : A -> itree A E R),
  (forall r, itree_wbisim (k1 r) (k2 r)) -> itree_wbisim (Vis e k1) (Vis e k2).
Proof. intros. econstructor 2; [constructor|constructor|assumption]. Qed.

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "itree_wbisim_vis_vis" *)
Theorem itree_wbisim_vis_vis : forall a (g : A -> itree A E R) a' g',
  itree_wbisim (Vis a g) (Vis a' g') <-> a = a' /\ forall r, itree_wbisim (g r) (g' r).
Proof.
  intros; split; [|intros [-> H]; apply itree_wbisim_vis, H]. intros K. apply itree_wbisim_cases in K.
  destruct K as [[t2 [t3 [E1 _]]]|[[e [k [k' [K1 [K2 K3]]]]]|[r [K1 _]]]].
  - itree_inv.
  - apply strip_tau_simps3 in K1, K2. destruct K1, K2; subst; auto.
  - inversion K1; itree_inv.
Qed.

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "itree_wbisim_strip_tau" *)
Theorem itree_wbisim_strip_tau : forall t t' t'', itree_wbisim t t' /\ strip_tau t t'' -> itree_wbisim t'' t'.
Proof. intros t t' t'' [H K]. induction K; auto. apply IHK, itree_wbisim_tau, H. Qed.

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "itree_wbisim_strip_tau_sym" *)
Theorem itree_wbisim_strip_tau_sym : forall t t' t'', itree_wbisim t t' /\ strip_tau t' t'' -> itree_wbisim t t''.
Proof.
  intros t t' t'' [H K]. apply itree_wbisim_sym, (itree_wbisim_strip_tau t'). split; [|exact K].
  apply itree_wbisim_sym, H.
Qed.

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "itree_wbisim_strip_tau_Ret" *)
Theorem itree_wbisim_strip_tau_Ret : forall t t' v,
  itree_wbisim t t' /\ strip_tau t (Ret v) -> strip_tau t' (Ret v).
Proof.
  intros t t' v H. apply itree_wbisim_strip_tau, itree_wbisim_cases in H.
  destruct H as [[t2 [t3 [E1 _]]]|[[e [k [k' [K1 _]]]]|[r [K1 K2]]]].
  - itree_inv.
  - inversion K1; itree_inv.
  - apply strip_tau_simps2 in K1. subst. exact K2.
Qed.

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "itree_wbisim_strip_tau_Vis" *)
Theorem itree_wbisim_strip_tau_Vis : forall t t' e k,
  itree_wbisim t t' /\ strip_tau t (Vis e k) ->
  exists k', strip_tau t' (Vis e k') /\ forall r, itree_wbisim (k r) (k' r).
Proof.
  intros t t' e k H. apply itree_wbisim_strip_tau, itree_wbisim_cases in H.
  destruct H as [[t2 [t3 [E1 _]]]|[[e' [k0 [k' [K1 [K2 K3]]]]]|[r [K1 K2]]]].
  - itree_inv.
  - apply strip_tau_simps3 in K1. destruct K1; subst. eauto.
  - inversion K1; itree_inv.
Qed.

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "itree_wbisim_trans" *)
Theorem itree_wbisim_trans : forall t t' t'',
  itree_wbisim t t' /\ itree_wbisim t' t'' -> itree_wbisim t t''.
Proof.
  intros t t' t'' H.
  apply (itree_wbisim_coind (fun x z => exists y, itree_wbisim x y /\ itree_wbisim y z)); [|eauto]. clear.
  intros x z [y [H1 H2]].
  assert (HV : forall e k, strip_tau y (Vis e k) ->
    exists e k k', strip_tau x (Vis e k) /\ strip_tau z (Vis e k') /\
      forall r, exists y, itree_wbisim (k r) y /\ itree_wbisim y (k' r)).
  { intros e k Hy.
    destruct (itree_wbisim_strip_tau_Vis _ _ _ _ (conj (itree_wbisim_sym _ _ H1) Hy)) as [k1 [X1 X2]].
    destruct (itree_wbisim_strip_tau_Vis _ _ _ _ (conj H2 Hy)) as [k2 [Z1 Z2]].
    exists e, k1, k2. split; [exact X1|]. split; [exact Z1|]. intros r. exists (k r).
    split; [apply itree_wbisim_sym, X2|apply Z2]. }
  assert (HR : forall r, strip_tau y (Ret r) -> exists r, strip_tau x (Ret r) /\ strip_tau z (Ret r)).
  { intros r Hy. exists r. split.
    - exact (itree_wbisim_strip_tau_Ret _ _ _ (conj (itree_wbisim_sym _ _ H1) Hy)).
    - exact (itree_wbisim_strip_tau_Ret _ _ _ (conj H2 Hy)). }
  pose proof (proj1 (itree_wbisim_cases _ _) H1) as K1.
  destruct K1 as [[x2 [y2 [-> [-> K1]]]]|[[e [k [k' [_ [Hy _]]]]]|[r [_ Hy]]]]; [|eauto|eauto].
  pose proof (proj1 (itree_wbisim_cases _ _) H2) as K2.
  destruct K2 as [[y3 [z2 [E1 [-> K2]]]]|[[e [k [k' [Hy _]]]]|[r [Hy _]]]]; [|eauto|eauto].
  itree_inv. left. eauto 9.
Qed.

End WBisim.

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "itree_bind_ret_inv" *)
Theorem itree_bind_ret_inv : forall {A E R R'} (t : itree A E R) (k : R -> itree A E R') r,
  itree_bind t k = Ret r -> exists r', t = Ret r' /\ k r' = Ret r.
Proof. intros * H. itree_case t; bind_simp_in H; itree_inv; eauto. Qed.

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "itree_bind_strip_tau_wbisim" *)
Theorem itree_bind_strip_tau_wbisim : forall {A E R R'} (u u' : itree A E R) (k : R -> itree A E R'),
  strip_tau u u' -> itree_wbisim (itree_bind u k) (itree_bind u' k).
Proof.
  intros * H. induction H; try apply itree_wbisim_refl. bind_simp. apply itree_wbisim_TauL_intro. exact IHstrip_tau.
Qed.

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "itree_bind_vis_strip_tau" *)
Theorem itree_bind_vis_strip_tau : forall {A E R R'} (u : itree A E R) (k : R -> itree A E R') k' e,
  strip_tau u (Vis e k') -> strip_tau (itree_bind u k) (Vis e (fun x => itree_bind (k' x) k)).
Proof.
  intros * H. remember (Vis e k') as v eqn:Ev. induction H; itree_inv; bind_simp; constructor; auto.
Qed.

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "itree_bind_vis_tau_wbisim" *)
Theorem itree_bind_vis_tau_wbisim : forall {A E R R'} a (g : A -> itree A E R) u (k : R -> itree A E R'),
  itree_wbisim (Vis a g) (Tau u) ->
  exists e k' k'',
    strip_tau (itree_bind (Vis a g) k) (Vis e k') /\
    strip_tau (itree_bind (Tau u) k) (Vis e k'') /\
    forall r, (exists t1 t2, itree_wbisim t1 t2 /\ k' r = itree_bind t1 k /\ k'' r = itree_bind t2 k) \/
              itree_wbisim (k' r) (k'' r).
Proof.
  intros * H.
  destruct (itree_wbisim_strip_tau_Vis _ _ _ _ (conj H (strip_tau_Vis a g))) as [k' [H1 H2]].
  exists a, (fun x => itree_bind (g x) k), (fun x => itree_bind (k' x) k).
  split; [apply itree_bind_vis_strip_tau; constructor|].
  split; [apply itree_bind_vis_strip_tau, H1|]. intros r. left. eauto.
Qed.

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "itree_bind_resp_t_wbisim" *)
Theorem itree_bind_resp_t_wbisim : forall {A E R R'} (a b : itree A E R) (k : R -> itree A E R'),
  itree_wbisim a b -> itree_wbisim (itree_bind a k) (itree_bind b k).
Proof.
  intros * H.
  apply (itree_wbisim_coind_upto (fun x y => exists t1 t2, itree_wbisim t1 t2 /\
           x = itree_bind t1 k /\ y = itree_bind t2 k)); [|eauto]. clear.
  intros x y [t1 [t2 [H [-> ->]]]]. apply itree_wbisim_cases in H.
  destruct H as [[t3 [t4 [-> [-> H]]]]|[[e [k1 [k2 [H1 [H2 H3]]]]]|[r [H1 H2]]]].
  - left. bind_simp. do 2 eexists. split; [reflexivity|]. split; [reflexivity|]. left; eauto.
  - right; left. do 3 eexists. split; [apply itree_bind_vis_strip_tau, H1|].
    split; [apply itree_bind_vis_strip_tau, H2|]. intros r. left. eauto.
  - right; right; right. eapply itree_wbisim_trans; split.
    + apply itree_bind_strip_tau_wbisim, H1.
    + apply itree_wbisim_sym, itree_bind_strip_tau_wbisim, H2.
Qed.

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "itree_bind_resp_k_wbisim" *)
Theorem itree_bind_resp_k_wbisim : forall {A E R R'} (t : itree A E R) (k1 k2 : R -> itree A E R'),
  (forall r, itree_wbisim (k1 r) (k2 r)) -> itree_wbisim (itree_bind t k1) (itree_bind t k2).
Proof.
  intros * H.
  apply (itree_wbisim_coind_upto (fun x y => exists t, x = itree_bind t k1 /\ y = itree_bind t k2)); [|eauto].
  intros x y [t1 [-> ->]]. itree_case t1; bind_simp.
  - right; right; right. apply H.
  - left. do 2 eexists. split; [reflexivity|]. split; [reflexivity|]. left. eexists. split; reflexivity.
  - right; left. do 3 eexists. split; [constructor|]. split; [constructor|]. intros r. left. eexists. split; reflexivity.
Qed.

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "itree_bind_resp_wbisim" *)
Theorem itree_bind_resp_wbisim : forall {A E R R'} (a b : itree A E R) (k1 k2 : R -> itree A E R'),
  itree_wbisim a b /\ (forall r, itree_wbisim (k1 r) (k2 r)) ->
  itree_wbisim (itree_bind a k1) (itree_bind b k2).
Proof.
  intros * [H1 H2]. eapply itree_wbisim_trans; split;
    [apply itree_bind_resp_t_wbisim, H1|apply itree_bind_resp_k_wbisim, H2].
Qed.

(** The continuation of [itree_iter_thm]. *)
Definition iter_cont {A E S R} (k : S -> itree A E (S + R)) (x : S + R) : itree A E R :=
  match x with inl a => Tau (itree_iter k a) | inr b => Ret b end.

Lemma iter_cont_strip_inl {A E S R} (k : S -> itree A E (S + R)) s a :
  strip_tau s (Ret (inl a)) ->
  exists s', itree_bind s (iter_cont k) = Tau (itree_bind s' (iter_cont k)) /\ itree_wbisim s' (k a).
Proof.
  intros H. remember (Ret (inl a)) as v eqn:Ev. induction H as [t t' H IH|e g|v]; itree_inv.
  - destruct (IH eq_refl) as [s' [E1 Hs]]. exists (Tau s'). bind_simp. rewrite E1.
    split; [reflexivity|]. apply itree_wbisim_TauL_intro, Hs.
  - exists (k a). bind_simp. cbn. rewrite itree_iter_thm. split; [reflexivity|apply itree_wbisim_refl].
Qed.

Lemma iter_cont_strip_inr {A E S R} (k : S -> itree A E (S + R)) s b :
  strip_tau s (Ret (inr b)) -> strip_tau (itree_bind s (iter_cont k)) (Ret b).
Proof.
  intros H. remember (Ret (inr b)) as v eqn:Ev. induction H as [t t' H IH|e g|v]; itree_inv; bind_simp.
  - constructor. auto.
  - constructor.
Qed.

Lemma iter_cont_resp {A E S R} (k1 k2 : S -> itree A E (S + R)) :
  (forall r, itree_wbisim (k1 r) (k2 r)) ->
  forall sa sb, itree_wbisim sa sb -> itree_wbisim (itree_bind sa (iter_cont k1)) (itree_bind sb (iter_cont k2)).
Proof.
  intros H sa sb Hs.
  apply (itree_wbisim_strong_coind (fun x y => exists sa sb, itree_wbisim sa sb /\
           x = itree_bind sa (iter_cont k1) /\ y = itree_bind sb (iter_cont k2))); [|eauto].
  clear sa sb Hs. intros x y [sa [sb [Hs [-> ->]]]]. apply itree_wbisim_cases in Hs.
  destruct Hs as [[t3 [t4 [-> [-> Hs]]]]|[[e [g1 [g2 [H1 [H2 H3]]]]]|[[a|b] [H1 H2]]]].
  - left. bind_simp. do 2 eexists. split; [reflexivity|]. split; [reflexivity|]. left.
    exists t3, t4. auto.
  - right; left. do 3 eexists. split; [apply itree_bind_vis_strip_tau, H1|].
    split; [apply itree_bind_vis_strip_tau, H2|]. intros r. left. exists (g1 r), (g2 r). auto.
  - destruct (iter_cont_strip_inl k1 _ _ H1) as [s1 [-> W1]].
    destruct (iter_cont_strip_inl k2 _ _ H2) as [s2 [-> W2]].
    left. do 2 eexists. split; [reflexivity|]. split; [reflexivity|]. left. exists s1, s2.
    split; [|auto]. eapply itree_wbisim_trans; split; [exact W1|].
    eapply itree_wbisim_trans; split; [apply H|]. apply itree_wbisim_sym, W2.
  - right; right. exists b. split; apply iter_cont_strip_inr; assumption.
Qed.

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "itree_iter_ret_tau_wbisim" *)
Theorem itree_iter_ret_tau_wbisim : forall {A E S R} itcb1 itcb2 (k1 k2 : S -> itree A E (S + R)) x u,
  itcb1 = (fun x => match x with inl a => Tau (itree_iter k1 a) | inr b => Ret b end) /\
  itcb2 = (fun x => match x with inl a => Tau (itree_iter k2 a) | inr b => Ret b end) /\
  itree_wbisim (Ret x) (Tau u) /\ (forall r, itree_wbisim (k1 r) (k2 r)) ->
  (exists t2 t3,
     itree_bind (Ret x) itcb1 = Tau t2 /\ itree_bind (Tau u) itcb2 = Tau t3 /\
     ((exists sa sb, itree_wbisim sa sb /\ t2 = itree_bind sa itcb1 /\ t3 = itree_bind sb itcb2) \/
      itree_wbisim t2 t3)) \/
  (exists e k k',
     strip_tau (itree_bind (Ret x) itcb1) (Vis e k) /\
     strip_tau (itree_bind (Tau u) itcb2) (Vis e k') /\
     forall r, (exists sa sb, itree_wbisim sa sb /\ k r = itree_bind sa itcb1 /\ k' r = itree_bind sb itcb2) \/
               itree_wbisim (k r) (k' r)) \/
  (exists r, strip_tau (itree_bind (Ret x) itcb1) (Ret r) /\
             strip_tau (itree_bind (Tau u) itcb2) (Ret r)).
Proof.
  intros A E S R itcb1 itcb2 k1 k2 x u [-> [-> [Hw H]]].
  change (fun x => match x with inl a => Tau (itree_iter k1 a) | inr b => Ret b end) with (iter_cont k1).
  change (fun x => match x with inl a => Tau (itree_iter k2 a) | inr b => Ret b end) with (iter_cont k2).
  pose proof (itree_wbisim_strip_tau_Ret _ _ _ (conj Hw (strip_tau_Ret x))) as Hu.
  destruct x as [a|b].
  - destruct (iter_cont_strip_inl k1 _ _ (strip_tau_Ret (inl a))) as [s1 [-> W1]].
    destruct (iter_cont_strip_inl k2 _ _ Hu) as [s2 [-> W2]].
    left. do 2 eexists. split; [reflexivity|]. split; [reflexivity|]. left. exists s1, s2.
    split; [|auto]. eapply itree_wbisim_trans; split; [exact W1|].
    eapply itree_wbisim_trans; split; [apply H|]. apply itree_wbisim_sym, W2.
  - right; right. exists b. split; apply iter_cont_strip_inr; [constructor|exact Hu].
Qed.

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "itree_iter_resp_wbisim" *)
Theorem itree_iter_resp_wbisim : forall {A E S R} t (k1 k2 : S -> itree A E (S + R)),
  (forall r, itree_wbisim (k1 r) (k2 r)) -> itree_wbisim (itree_iter k1 t) (itree_iter k2 t).
Proof. intros * H. rewrite (itree_iter_thm k1), (itree_iter_thm k2). apply (iter_cont_resp k1 k2 H), H. Qed.

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "itree_iter_seed_wbisim" *)
Theorem itree_iter_seed_wbisim : forall {A E A' E' R' R} (body : itree A' E' R' -> itree A E (itree A' E' R' + R)) seed seed',
  itree_wbisim seed seed' /\ itree_wbisim (body seed) (body seed') ->
  itree_wbisim (itree_iter body seed) (itree_iter body seed').
Proof.
  intros * [_ H]. rewrite (itree_iter_thm body seed), (itree_iter_thm body seed').
  apply itree_bind_resp_t_wbisim, H.
Qed.

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "itree_iter_body_seed_wbisim" *)
Theorem itree_iter_body_seed_wbisim : forall {A E A' E' R' R}
    (body body' : itree A' E' R' -> itree A E (itree A' E' R' + R)) seed seed',
  itree_wbisim seed seed' /\ (forall seed seed', itree_wbisim (body seed) (body' seed')) ->
  itree_wbisim (itree_iter body seed) (itree_iter body' seed').
Proof.
  intros * [_ H]. rewrite (itree_iter_thm body seed), (itree_iter_thm body' seed').
  apply (iter_cont_resp body body' (fun r => H r r)), H.
Qed.

(** ** Up to finitely many silent steps *)

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "after_taus" *)
Inductive after_taus {A E R A' E' R'} (Rel : itree A E R -> itree A' E' R' -> Prop)
    : itree A E R -> itree A' E' R' -> Prop :=
| after_taus_rel x y : Rel x y -> after_taus Rel x y
| after_taus_tauL x y : after_taus Rel x y -> after_taus Rel (Tau x) y
| after_taus_tauR x y : after_taus Rel x y -> after_taus Rel x (Tau y).

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "after_taus_FUNPOW_TauL" *)
Theorem after_taus_FUNPOW_TauL : forall {A E R A' E' R'} (Rel : itree A E R -> itree A' E' R' -> Prop) n x y,
  after_taus Rel x y -> after_taus Rel (FUNPOW Tau n x) y.
Proof.
  intros * H. induction n as [|n IH] using N.peano_ind; [exact H|].
  rewrite FUNPOW_SUC. apply after_taus_tauL, IH.
Qed.

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "after_taus_FUNPOW_TauR" *)
Theorem after_taus_FUNPOW_TauR : forall {A E R A' E' R'} (Rel : itree A E R -> itree A' E' R' -> Prop) n x y,
  after_taus Rel x y -> after_taus Rel x (FUNPOW Tau n y).
Proof.
  intros * H. induction n as [|n IH] using N.peano_ind; [exact H|].
  rewrite FUNPOW_SUC. apply after_taus_tauR, IH.
Qed.

(** ** The silent tree *)

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "spin" 1285 *)
Definition spin {A E R} : itree A E R := itree_unfold (fun _ : unit => Tau' tt) tt.

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "spin" 1289 *)
Theorem spin_thm : forall {A E R}, spin = Tau (spin : itree A E R).
Proof. intros. unfold spin at 1. rewrite itree_unfold_thm. reflexivity. Qed.

Section Spin.
Context {A E R : Type}.
Implicit Types t : itree A E R.

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "strip_tau_spin" *)
Theorem strip_tau_spin : forall t, (forall t', ~ strip_tau t t') -> t = spin.
Proof.
  intros t H. apply itree_bisimulation. exists (fun t t' => (forall t', ~ strip_tau t t') /\ t' = spin).
  split; [auto|]. split; [|split].
  - intros x t0 [K _]. destruct (K _ (strip_tau_Ret x)).
  - intros u t0 [K ->]. exists spin. split; [apply spin_thm|]. split; [|reflexivity].
    intros t' K'. apply (K t'). constructor. exact K'.
  - intros a f t0 [K _]. destruct (K _ (strip_tau_Vis a f)).
Qed.

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "spin_strip_tau" *)
Theorem spin_strip_tau : forall t, strip_tau spin t -> False.
Proof.
  intros t H. remember spin as s eqn:Es. induction H; rewrite spin_thm in Es; itree_inv; auto.
Qed.

(** ** [FUNPOW Tau] *)

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "Tau_INJ" *)
Theorem Tau_INJ : INJ (@Tau A E R) UNIV UNIV.
Proof. split; [intros; exact Logic.I|]. intros x y _ H. apply Tau_11, H. Qed.

Lemma FUNPOW_Tau_inj n t t' : FUNPOW Tau n t = FUNPOW Tau n t' -> t = t'.
Proof.
  induction n as [|n IH] using N.peano_ind; [auto|]. change (N.succ n) with (SUC n).
  rewrite !FUNPOW_SUC. intros H. itree_inv. auto.
Qed.

(** The number of silent steps before a tree that does not start with one
    is determined. *)
Lemma FUNPOW_Tau_head n m t t' : (forall u, t <> Tau u) -> (forall u, t' <> Tau u) ->
  FUNPOW Tau n t = FUNPOW Tau m t' -> n = m /\ t = t'.
Proof.
  intros Ht Ht'. revert m. induction n as [|n IH] using N.peano_ind; intros m;
    destruct m as [|m _] using N.peano_ind; try change (N.succ n) with (SUC n);
    try change (N.succ m) with (SUC m); rewrite ?FUNPOW_SUC.
  - auto.
  - intros H. destruct (Ht _ H).
  - intros H. destruct (Ht' _ (eq_sym H)).
  - intros H. itree_inv. destruct (IH _ H) as [-> ->]. auto.
Qed.

Lemma Ret_not_Tau (x : R) : forall u : itree A E R, Ret x <> Tau u.
Proof. intros u H. itree_inv. Qed.
Lemma Vis_not_Tau (e : E) (g : A -> itree A E R) : forall u, Vis e g <> Tau u.
Proof. intros u H. itree_inv. Qed.

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "FUNPOW_Tau_neq2" *)
Theorem FUNPOW_Tau_neq2 : forall n' n x a (g : A -> itree A E R),
  FUNPOW Tau n' (Ret x) <> FUNPOW Tau n (Vis a g).
Proof.
  intros * H. apply FUNPOW_Tau_head in H; [|apply Ret_not_Tau|apply Vis_not_Tau].
  destruct H as [_ H]. itree_inv.
Qed.

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "FUNPOW_Tau_neq" *)
Theorem FUNPOW_Tau_neq : forall x n a (g : A -> itree A E R),
  Ret x <> FUNPOW Tau n (Vis a g) /\ Vis a g <> FUNPOW Tau n (Ret x).
Proof.
  intros. split; [apply (FUNPOW_Tau_neq2 0)|]. intros H. exact (FUNPOW_Tau_neq2 n 0 x a g (eq_sym H)).
Qed.

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "strip_tau_FUNPOW" *)
Theorem strip_tau_FUNPOW : forall t1 t2, strip_tau t1 t2 -> exists n, t1 = FUNPOW Tau n t2.
Proof.
  intros t1 t2 H. induction H as [t t' _ [n ->]|e k|v]; [|exists 0; reflexivity|exists 0; reflexivity].
  exists (SUC n). rewrite FUNPOW_SUC. reflexivity.
Qed.

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "FUNPOW_Tau_wbisim" *)
Theorem FUNPOW_Tau_wbisim : forall n (x : itree A E R), itree_wbisim (FUNPOW Tau n x) x.
Proof.
  intros. induction n as [|n IH] using N.peano_ind; [apply itree_wbisim_refl|].
  rewrite FUNPOW_SUC. apply itree_wbisim_TauL_intro, IH.
Qed.

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "FUNPOW_Tau_wbisim_intro" *)
Theorem FUNPOW_Tau_wbisim_intro : forall n n' (x y : itree A E R),
  itree_wbisim x y -> itree_wbisim (FUNPOW Tau n x) (FUNPOW Tau n' y).
Proof.
  intros * H. eapply itree_wbisim_trans; split; [apply FUNPOW_Tau_wbisim|].
  eapply itree_wbisim_trans; split; [exact H|]. apply itree_wbisim_sym, FUNPOW_Tau_wbisim.
Qed.

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "strip_tau_vis_wbisim" *)
Theorem strip_tau_vis_wbisim : forall t t' e k k',
  strip_tau t (Vis e k) /\ strip_tau t' (Vis e k') /\ (forall r, itree_wbisim (k r) (k' r)) ->
  itree_wbisim t t'.
Proof. intros * [H1 [H2 H3]]. econstructor 2; eassumption. Qed.

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "itree_wbisim_Ret_FUNPOW" *)
Theorem itree_wbisim_Ret_FUNPOW : forall t x, itree_wbisim t (Ret x) -> exists n, t = FUNPOW Tau n (Ret x).
Proof.
  intros t x H. apply strip_tau_FUNPOW, (itree_wbisim_strip_tau_Ret (Ret x)).
  split; [apply itree_wbisim_sym, H|constructor].
Qed.

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "FUNPOW_Tau_imp_wbisim" *)
Theorem FUNPOW_Tau_imp_wbisim : forall t n t', t = FUNPOW Tau n t' -> itree_wbisim t t'.
Proof. intros * ->. apply FUNPOW_Tau_wbisim. Qed.

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "itree_wbisim_Vis_FUNPOW" *)
Theorem itree_wbisim_Vis_FUNPOW : forall t a g, itree_wbisim t (Vis a g) ->
  exists n k, t = FUNPOW Tau n (Vis a k) /\ forall r, itree_wbisim (k r) (g r).
Proof.
  intros t a g H.
  destruct (itree_wbisim_strip_tau_Vis _ _ _ _ (conj (itree_wbisim_sym _ _ H) (strip_tau_Vis a g))) as [k [H1 H2]].
  destruct (strip_tau_FUNPOW _ _ H1) as [n ->]. exists n, k. split; [reflexivity|].
  intros r. apply itree_wbisim_sym, H2.
Qed.

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "wbisim_FUNPOW_Tau" *)
Theorem wbisim_FUNPOW_Tau : forall t n ht,
  (itree_wbisim t (FUNPOW Tau n ht) <-> itree_wbisim t ht) /\
  (itree_wbisim (FUNPOW Tau n ht) t <-> itree_wbisim ht t).
Proof.
  intros. split; split; intros H; eapply itree_wbisim_trans; split;
    first [exact H|apply FUNPOW_Tau_wbisim|apply itree_wbisim_sym, FUNPOW_Tau_wbisim].
Qed.

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "strip_tau_FUNPOW_cancel" *)
Theorem strip_tau_FUNPOW_cancel : forall t n, (forall u, t <> Tau u) -> strip_tau (FUNPOW Tau n t) t.
Proof.
  intros t n Ht. induction n as [|n IH] using N.peano_ind.
  - cbn. itree_case t; [constructor| |constructor]. destruct (Ht _ eq_refl).
  - rewrite FUNPOW_SUC. constructor. exact IH.
Qed.

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "FUNPOW_Tau_Vis_eq" *)
Theorem FUNPOW_Tau_Vis_eq : forall n a (g : A -> itree A E R) m e k,
  FUNPOW Tau n (Vis a g) = FUNPOW Tau m (Vis e k) -> n = m /\ a = e /\ g = k.
Proof.
  intros * H. apply FUNPOW_Tau_head in H; [|apply Vis_not_Tau|apply Vis_not_Tau].
  destruct H as [-> H]. itree_inv. auto.
Qed.

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "FUNPOW_Tau_Ret_eq" *)
Theorem FUNPOW_Tau_Ret_eq : forall n x m y,
  FUNPOW Tau n (Ret x : itree A E R) = FUNPOW Tau m (Ret y) -> n = m /\ x = y.
Proof.
  intros * H. apply FUNPOW_Tau_head in H; [|apply Ret_not_Tau|apply Ret_not_Tau].
  destruct H as [-> H]. itree_inv. auto.
Qed.

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "spin_FUNPOW_Tau" *)
Theorem spin_FUNPOW_Tau : forall n, (spin : itree A E R) = FUNPOW Tau n spin.
Proof.
  intros. induction n as [|n IH] using N.peano_ind; [reflexivity|].
  rewrite FUNPOW_SUC, <- IH. apply spin_thm.
Qed.

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "wbisim_spin_eq" *)
Theorem wbisim_spin_eq : forall t, itree_wbisim t spin <-> t = spin.
Proof.
  intros t; split; [|intros ->; apply itree_wbisim_refl]. intros H. apply strip_tau_spin. intros t' K.
  pose proof K as K'. destruct (strip_tau_FUNPOW _ _ K) as [n _]. itree_case t'.
  - exact (spin_strip_tau _ (itree_wbisim_strip_tau_Ret _ _ _ (conj H K))).
  - exact (strip_tau_to_Tau _ _ K).
  - destruct (itree_wbisim_strip_tau_Vis _ _ _ _ (conj H K)) as [k' [K1 _]]. exact (spin_strip_tau _ K1).
Qed.

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "strip_tau_FUNPOW_strip_tau" *)
Theorem strip_tau_FUNPOW_strip_tau : forall t t' n, strip_tau t t' -> strip_tau (FUNPOW Tau n t) t'.
Proof.
  intros t t' n H. induction n as [|n IH] using N.peano_ind; [exact H|].
  rewrite FUNPOW_SUC. constructor. exact IH.
Qed.

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "FUNPOW_Ret_spin_F" *)
Theorem FUNPOW_Ret_spin_F : forall n x, FUNPOW Tau n (Ret x : itree A E R) = spin -> False.
Proof.
  intros n x H. apply (spin_strip_tau (Ret x)). rewrite <- H. apply strip_tau_FUNPOW_cancel, Ret_not_Tau.
Qed.

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "FUNPOW_Vis_spin_F" *)
Theorem FUNPOW_Vis_spin_F : forall n e (k : A -> itree A E R), FUNPOW Tau n (Vis e k) = spin -> False.
Proof.
  intros n e k H. apply (spin_strip_tau (Vis e k)). rewrite <- H. apply strip_tau_FUNPOW_cancel, Vis_not_Tau.
Qed.

(** Every tree is silent or reaches a return or an event. *)
Lemma itree_tau_cases t :
  t = spin \/ (exists n r, t = FUNPOW Tau n (Ret r)) \/ (exists n e k, t = FUNPOW Tau n (Vis e k)).
Proof.
  destruct (classical_dec (exists t', strip_tau t t')) as [[t' H]|H].
  - right. destruct (strip_tau_FUNPOW _ _ H) as [n Hn]. itree_case t'; [eauto| |eauto].
    destruct (strip_tau_to_Tau _ _ H).
  - left. apply strip_tau_spin. eauto.
Qed.

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "FUNPOW_Tau_SUC_cyclic_spin" *)
Theorem FUNPOW_Tau_SUC_cyclic_spin : forall t n, t = FUNPOW Tau (SUC n) t <-> t = spin.
Proof.
  intros t n; split; [|intros ->; apply spin_FUNPOW_Tau]. intros H.
  destruct (itree_tau_cases t) as [->|[[m [r ->]]|[m [e [k ->]]]]]; [reflexivity| |]; exfalso;
    rewrite <- FUNPOW_ADD in H;
    [apply FUNPOW_Tau_Ret_eq in H|apply FUNPOW_Tau_Vis_eq in H]; destruct H as [H _]; lia.
Qed.

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "FUNPOW_Tau_abs_cyclic_spin" *)
Theorem FUNPOW_Tau_abs_cyclic_spin : forall {S} (abs : S -> itree A E R),
  (forall r, exists n r', abs r = FUNPOW Tau (SUC n) (abs r')) <-> (forall r, abs r = spin).
Proof.
  intros S abs; split.
  2: { intros H r. exists 0, r. rewrite H. apply spin_FUNPOW_Tau. }
  intros H r. apply strip_tau_spin. intros t' K. destruct (strip_tau_FUNPOW _ _ K) as [n Hn].
  assert (Ht' : forall u, t' <> Tau u) by (intros u ->; exact (strip_tau_to_Tau _ _ K)). clear K.
  revert r Hn. induction n as [n IH] using (well_founded_induction N.lt_wf_0). intros r Hn.
  destruct (H r) as [m [r' Hr]]. rewrite Hn in Hr.
  destruct (N.le_gt_cases (SUC m) n) as [L|L].
  - apply (IH (n - SUC m)) with r'; [lia|]. apply (FUNPOW_Tau_inj (SUC m)). rewrite <- Hr, <- FUNPOW_ADD.
    f_equal. lia.
  - replace (SUC m) with (n + SUC (m - n)) in Hr by lia. rewrite FUNPOW_ADD in Hr.
    apply FUNPOW_Tau_inj in Hr. rewrite FUNPOW_SUC in Hr. exact (Ht' _ Hr).
Qed.

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "itree_wbisim_strip_tau_cases" *)
Theorem itree_wbisim_strip_tau_cases : forall t t',
  itree_wbisim t t' <->
  (t = spin /\ t' = spin) \/
  (exists r, strip_tau t (Ret r) /\ strip_tau t' (Ret r)) \/
  (exists e k k', strip_tau t (Vis e k) /\ strip_tau t' (Vis e k') /\ forall l, itree_wbisim (k l) (k' l)).
Proof.
  intros t t'; split.
  - intros H. destruct (itree_tau_cases t) as [->|[[n [r ->]]|[n [e [k ->]]]]].
    + left. split; [reflexivity|]. apply wbisim_spin_eq, itree_wbisim_sym, H.
    + right; left. exists r. pose proof (strip_tau_FUNPOW_cancel (Ret r) n (Ret_not_Tau r)) as K.
      split; [exact K|]. exact (itree_wbisim_strip_tau_Ret _ _ _ (conj H K)).
    + right; right. pose proof (strip_tau_FUNPOW_cancel (Vis e k) n (Vis_not_Tau e k)) as K.
      destruct (itree_wbisim_strip_tau_Vis _ _ _ _ (conj H K)) as [k' [K1 K2]]. eauto 7.
  - intros [[-> ->]|[[r [H1 H2]]|[e [k [k' [H1 [H2 H3]]]]]]].
    + apply itree_wbisim_refl.
    + econstructor 3; eassumption.
    + econstructor 2; eassumption.
Qed.

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "after_taus_itree_strong_bisim_spin_spin" *)
Theorem after_taus_itree_strong_bisim_spin_spin : forall t t', after_taus eq t t' -> t' = spin -> t = spin.
Proof.
  intros t t' H. induction H as [x y ->|x y _ IH|x y _ IH]; intros E1; [exact E1| |].
  - rewrite (IH E1). symmetry. apply spin_thm.
  - rewrite spin_thm in E1. itree_inv. auto.
Qed.

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "after_taus_itree_strong_bisim_strip_tau" *)
Theorem after_taus_itree_strong_bisim_strip_tau : forall t t',
  after_taus eq t t' <-> (exists t'', strip_tau t t'' /\ strip_tau t' t'') \/ (t = spin /\ t' = spin).
Proof.
  intros t t'; split.
  - intros H. induction H as [x y ->|x y _ IH|x y _ IH].
    + destruct (classical_dec (exists t'', strip_tau y t'')) as [[t'' H]|H]; [left; eauto|].
      right. assert (y = spin) by (apply strip_tau_spin; eauto). auto.
    + destruct IH as [[t'' [H1 H2]]|[-> ->]]; [left; exists t''; split; [constructor|]; assumption|].
      right. split; [symmetry; apply spin_thm|reflexivity].
    + destruct IH as [[t'' [H1 H2]]|[-> ->]]; [left; exists t''; split; [|constructor]; assumption|].
      right. split; [reflexivity|symmetry; apply spin_thm].
  - intros [[t'' [H1 H2]]|[-> ->]]; [|apply after_taus_rel; reflexivity].
    destruct (strip_tau_FUNPOW _ _ H1) as [n ->]. destruct (strip_tau_FUNPOW _ _ H2) as [m ->].
    apply after_taus_FUNPOW_TauL, after_taus_FUNPOW_TauR, after_taus_rel. reflexivity.
Qed.

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "after_taus_itree_wbisim_itree_wbisim" *)
Theorem after_taus_itree_wbisim_itree_wbisim : forall t t', after_taus itree_wbisim t t' <-> itree_wbisim t t'.
Proof.
  intros t t'; split; [|apply after_taus_rel]. intros H.
  induction H; [assumption|apply itree_wbisim_TauL_intro; assumption|apply itree_wbisim_TauR_intro; assumption].
Qed.

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "after_taus_itree_wbisim_spin_spin" *)
Theorem after_taus_itree_wbisim_spin_spin : forall t t', after_taus itree_wbisim t t' -> t' = spin -> t = spin.
Proof. intros t t' H ->. apply wbisim_spin_eq, after_taus_itree_wbisim_itree_wbisim, H. Qed.

End Spin.

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "FUNPOW_Tau_bind" *)
Theorem FUNPOW_Tau_bind : forall {A E R R'} n (t : itree A E R) (g : R -> itree A E R'),
  itree_bind (FUNPOW Tau n t) g = FUNPOW Tau n (itree_bind t g).
Proof.
  intros. induction n as [|n IH] using N.peano_ind; [reflexivity|].
  rewrite !FUNPOW_SUC. bind_simp. rewrite IH. reflexivity.
Qed.

(*! HOL "HOL/src/coalgebras/itreeTauScript.sml" "spin_bind" *)
Theorem spin_bind : forall {A E R R'} (k : R -> itree A E R'), itree_bind spin k = spin.
Proof.
  intros. apply itree_bisimulation. exists (fun x y => x = itree_bind spin k /\ y = spin).
  split; [auto|]. split; [|split]; intros * [H ->]; rewrite spin_thm in H; bind_simp_in H; itree_inv.
  exists spin. split; [apply spin_thm|auto].
Qed.
