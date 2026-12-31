(** * HOL4 [itree]: interaction trees without silent steps

    Port of [HOL/src/coalgebras/itreeScript.sml], up to the registration with
    TypeBase.  A tree is [Ret r] (return), [Div] (silent divergence) or
    [Vis e g] (an event and a continuation).  The theory with [Tau] steps is
    [itreeTau.v].

    - As in HOL, an [itree A E R] is a function from paths to [itree_el]
      satisfying [itree_rep_ok], which sends every bad path to [Return ARB].
      Hence the type takes an [Inhabited R] argument.  HOL's
      [('a,'e,'r) itree] is [itree A E R].
    - HOL's [itree_abs] is total and unspecified on functions that are not
      [itree_rep_ok]; here it returns [Ret ARB]'s representation on those.
    - HOL's case expression on trees is [itree_CASE].
    - HOL's sum injections [INL]/[INR] are [inl]/[inr]; tuples are
      right-nested.  The relation argument of [itree_unfold_err] is boolean.
    - HOL's function [itree_el] is [itree_el_at], as [itree_el] is the type.

    Not ported: [datatype_itree] and the TypeBase registration (no Rocq
    counterpart), and what follows them in the script: [iflat], [imap],
    [ibind], [iset], [ifinite], [itruncate], [at_path], [ievery], [iexists]
    and their theorems. *)

From Galette Require Import Base.
From Galette.HOL.src.num.theories Require Import arithmetic.
From Galette.HOL.src.list.src Require Import list.
Open Scope N_scope.

(*! HOL "HOL/src/coalgebras/itreeScript.sml" "itree_el" 40 *)
Inductive itree_el (E R : Type) : Type :=
| Event : E -> itree_el E R
| Return : R -> itree_el E R
| Stuck : itree_el E R.
Arguments Event {E R} _.
Arguments Return {E R} _.
Arguments Stuck {E R}.

Local Abbreviation itree_rep_ty A E R := (list A -> itree_el E R).

(*! HOL "HOL/src/coalgebras/itreeScript.sml" "path_ok_def" *)
Definition path_ok {A E R} (path : list A) (f : itree_rep_ty A E R) : Prop :=
  forall xs y ys, path = xs ++ y :: ys ->
    f xs <> Stuck /\
    forall z, f xs <> Return z. (* a path cannot continue past a Stuck/Return *)

(*! HOL "HOL/src/coalgebras/itreeScript.sml" "itree_rep_ok_def" *)
Definition itree_rep_ok {A E R} `{Inhabited R} (f : itree_rep_ty A E R) : Prop :=
  (* every bad path leads to the Return ARB element *)
  forall path, ~ path_ok path f -> f path = Return ARB.

Lemma itree_rep_ok_ARB {A E R} `{Inhabited R} : itree_rep_ok (fun _ : list A => @Return E R ARB).
Proof. intros path _. reflexivity. Qed.

(*! HOL "HOL/src/coalgebras/itreeScript.sml" "type_inhabited" *)
Theorem type_inhabited : forall {A E R} `{Inhabited R}, exists f : itree_rep_ty A E R, itree_rep_ok f.
Proof. intros. exists (fun _ => Return ARB). apply itree_rep_ok_ARB. Qed.

Record itree (A E R : Type) `{Inhabited R} : Type := itree_abs_ok {
  itree_rep : itree_rep_ty A E R;
  itree_rep_is_ok : itree_rep_ok itree_rep
}.
Arguments itree_abs_ok {A E R _} _ _.
Arguments itree_rep {A E R _} _ _.
Arguments itree_rep_is_ok {A E R _} _.

#[global] Instance itree_inhabited {A E R} `{Inhabited R} : Inhabited (itree A E R) :=
  itree_abs_ok (fun _ => Return ARB) itree_rep_ok_ARB.

Definition itree_abs {A E R} `{Inhabited R} (f : itree_rep_ty A E R) : itree A E R :=
  match classical_dec (itree_rep_ok f) with
  | left H => itree_abs_ok f H
  | right _ => itree_abs_ok (fun _ => Return ARB) itree_rep_ok_ARB
  end.

Section Reps.
Context {A E R : Type} `{HR : Inhabited R}.
Implicit Types t : itree A E R.

(*! HOL "HOL/src/coalgebras/itreeScript.sml" "itree_rep_ok_itree_rep" *)
Theorem itree_rep_ok_itree_rep : forall t, itree_rep_ok (itree_rep t).
Proof. intros t. apply itree_rep_is_ok. Qed.

(*! HOL "HOL/src/coalgebras/itreeScript.sml" "itree_rep_11" *)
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

(*! HOL "HOL/src/coalgebras/itreeScript.sml" "itree_abs_11" *)
Theorem itree_abs_11 : forall r1 r2 : itree_rep_ty A E R,
  itree_rep_ok r1 /\ itree_rep_ok r2 -> (itree_abs r1 = itree_abs r2 <-> r1 = r2).
Proof.
  intros r1 r2 [H1 H2]; split; [|congruence].
  intros H. apply (f_equal itree_rep) in H. rewrite !itree_repabs in H by assumption. exact H.
Qed.

(** ** Constructors *)

(*! HOL "HOL/src/coalgebras/itreeScript.sml" "Ret_rep_def" *)
Definition Ret_rep (x : R) : itree_rep_ty A E R :=
  fun path => match path with [] => Return x | _ => Return ARB end.

(*! HOL "HOL/src/coalgebras/itreeScript.sml" "Div_rep_def" *)
Definition Div_rep : itree_rep_ty A E R :=
  fun path => match path with [] => Stuck | _ => Return ARB end.

(*! HOL "HOL/src/coalgebras/itreeScript.sml" "Ret_def" *)
Definition Ret (x : R) : itree A E R := itree_abs (Ret_rep x).

(*! HOL "HOL/src/coalgebras/itreeScript.sml" "Div_def" *)
Definition Div : itree A E R := itree_abs Div_rep.

End Reps.

(*! HOL "HOL/src/coalgebras/itreeScript.sml" "Vis_rep_def" *)
Definition Vis_rep {A E R} (e : E) (g : A -> itree_rep_ty A E R) : itree_rep_ty A E R :=
  fun path => match path with
              | [] => Event e
              | a :: rest => g a rest
              end.

(*! HOL "HOL/src/coalgebras/itreeScript.sml" "Vis_def" *)
Definition Vis {A E R} `{Inhabited R} (e : E) (g : A -> itree A E R) : itree A E R :=
  itree_abs (Vis_rep e (fun a => itree_rep (g a))).

Section Constructors.
Context {A E R : Type} `{HR : Inhabited R}.
Implicit Types t : itree A E R.

Lemma path_ok_nil (f : itree_rep_ty A E R) : path_ok [] f.
Proof. intros [|x xs] y ys H; discriminate H. Qed.

(*! HOL "HOL/src/coalgebras/itreeScript.sml" "itree_rep_ok_Ret" *)
Theorem itree_rep_ok_Ret : forall x : R, itree_rep_ok (Ret_rep x : itree_rep_ty A E R).
Proof. intros x [|a p] H; [destruct (H (path_ok_nil _))|reflexivity]. Qed.

(*! HOL "HOL/src/coalgebras/itreeScript.sml" "itree_rep_ok_Div" *)
Theorem itree_rep_ok_Div : itree_rep_ok (Div_rep : itree_rep_ty A E R).
Proof. intros [|a p] H; [destruct (H (path_ok_nil _))|reflexivity]. Qed.

(** A path into a [Vis] is good when its tail is. *)
Lemma path_ok_cons (f : itree_rep_ty A E R) e a p :
  f [] = Event e -> path_ok p (fun q => f (a :: q)) -> path_ok (a :: p) f.
Proof.
  intros H0 H [|x xs] y ys K.
  - rewrite H0. split; [discriminate|intros z; discriminate].
  - injection K as <- K. exact (H xs y ys K).
Qed.

(** HOL's outer [!a] is unused, and its type is free. *)
(*! HOL "HOL/src/coalgebras/itreeScript.sml" "itree_rep_ok_Vis" *)
Theorem itree_rep_ok_Vis : forall {X} (_ : X) (e : E) (g : A -> itree_rep_ty A E R),
  (forall a, itree_rep_ok (g a)) -> itree_rep_ok (Vis_rep e g).
Proof.
  intros X _ e g Hg [|a p] H; [destruct (H (path_ok_nil _))|]. cbn. apply Hg. intros K. apply H.
  exact (path_ok_cons (Vis_rep e g) e a p eq_refl K).
Qed.

Lemma rep_Ret x : itree_rep (Ret x : itree A E R) = Ret_rep x.
Proof. apply itree_repabs, itree_rep_ok_Ret. Qed.
Lemma rep_Div : itree_rep (Div : itree A E R) = Div_rep.
Proof. apply itree_repabs, itree_rep_ok_Div. Qed.
Lemma rep_Vis e (g : A -> itree A E R) : itree_rep (Vis e g) = Vis_rep e (fun a => itree_rep (g a)).
Proof. apply itree_repabs, (itree_rep_ok_Vis tt). intros a. apply itree_rep_is_ok. Qed.

(*! HOL "HOL/src/coalgebras/itreeScript.sml" "Ret_rep_11" *)
Theorem Ret_rep_11 : forall x y : R, (Ret_rep x : itree_rep_ty A E R) = Ret_rep y <-> x = y.
Proof. intros x y; split; [|congruence]. intros H. apply (f_equal (fun f => f [])) in H. injection H; auto. Qed.

(*! HOL "HOL/src/coalgebras/itreeScript.sml" "Ret_11" *)
Theorem Ret_11 : forall x y : R, (Ret x : itree A E R) = Ret y <-> x = y.
Proof.
  intros x y; split; [|congruence]. intros H. apply (f_equal itree_rep) in H. rewrite !rep_Ret in H.
  apply Ret_rep_11, H.
Qed.

(*! HOL "HOL/src/coalgebras/itreeScript.sml" "Vis_rep_11" *)
Theorem Vis_rep_11 : forall (x y : E) (g g' : A -> itree_rep_ty A E R),
  Vis_rep x g = Vis_rep y g' <-> x = y /\ g = g'.
Proof.
  intros x y g g'; split; [|intros [-> ->]; reflexivity]. intros H. split.
  - apply (f_equal (fun f => f [])) in H. injection H; auto.
  - apply functional_extensionality; intros a. apply functional_extensionality; intros p.
    exact (f_equal (fun f => f (a :: p)) H).
Qed.

(*! HOL "HOL/src/coalgebras/itreeScript.sml" "Vis_11" *)
Theorem Vis_11 : forall (x : E) (f : A -> itree A E R) y g, Vis x f = Vis y g <-> x = y /\ f = g.
Proof.
  intros x f y g; split; [|intros [-> ->]; reflexivity]. intros H. apply (f_equal itree_rep) in H.
  rewrite !rep_Vis in H. apply Vis_rep_11 in H as [-> H]. split; [reflexivity|].
  apply functional_extensionality; intros a. apply itree_rep_11. exact (f_equal (fun k => k a) H).
Qed.

Lemma Ret_ne_Div (x : R) : (Ret x : itree A E R) <> Div.
Proof. intros H. apply (f_equal (fun t => itree_rep t [])) in H. rewrite rep_Ret, rep_Div in H. discriminate H. Qed.
Lemma Ret_ne_Vis (x : R) e g : (Ret x : itree A E R) <> Vis e g.
Proof. intros H. apply (f_equal (fun t => itree_rep t [])) in H. rewrite rep_Ret, rep_Vis in H. discriminate H. Qed.
Lemma Div_ne_Vis e g : (Div : itree A E R) <> Vis e g.
Proof. intros H. apply (f_equal (fun t => itree_rep t [])) in H. rewrite rep_Div, rep_Vis in H. discriminate H. Qed.

(*! HOL "HOL/src/coalgebras/itreeScript.sml" "itree_all_distinct" *)
Theorem itree_all_distinct `{EqDecision (itree A E R)} : forall x e g,
  ALL_DISTINCT [Ret x; Div; Vis e g : itree A E R].
Proof.
  intros. apply ALL_DISTINCT_NoDup_list. repeat constructor; cbn; intros K;
    repeat (destruct K as [K|K]); try contradiction;
    first [exact (Ret_ne_Div _ (eq_sym K))|exact (Ret_ne_Vis _ _ _ (eq_sym K))
          |exact (Div_ne_Vis _ _ (eq_sym K))].
Qed.

(*! HOL "HOL/src/coalgebras/itreeScript.sml" "itree_distinct" *)
Theorem itree_distinct :
  (forall x : R, (Ret x : itree A E R) <> Div) /\
  (forall (x : R) (g : A -> itree A E R) e, Ret x <> Vis e g) /\
  (forall (g : A -> itree A E R) e, Div <> Vis e g).
Proof. split; [apply Ret_ne_Div|]. split; intros; [apply Ret_ne_Vis|apply Div_ne_Vis]. Qed.

(*! HOL "HOL/src/coalgebras/itreeScript.sml" "rep_exists" *)
Theorem rep_exists : forall f : itree_rep_ty A E R, itree_rep_ok f ->
  (exists x, f = Ret_rep x) \/
  f = Div_rep \/
  exists e g, f = Vis_rep e g /\ forall v, itree_rep_ok (g v).
Proof.
  intros f H. destruct (f []) as [e|r|] eqn:E0.
  - right; right. exists e, (fun a p => f (a :: p)). split.
    + apply functional_extensionality; intros [|a p]; [exact E0|reflexivity].
    + intros a p Hp. apply H. intros K. apply Hp. intros xs y ys ->. exact (K (a :: xs) y ys eq_refl).
  - left. exists r. apply functional_extensionality; intros [|a p]; [exact E0|]. apply H. intros K.
    destruct (K [] a p eq_refl) as [_ K']. exact (K' r E0).
  - right; left. apply functional_extensionality; intros [|a p]; [exact E0|]. apply H. intros K.
    destruct (K [] a p eq_refl) as [K' _]. exact (K' E0).
Qed.

(*! HOL "HOL/src/coalgebras/itreeScript.sml" "itree_cases" *)
Theorem itree_cases : forall t, (exists x, t = Ret x) \/ t = Div \/ exists a g, t = Vis a g.
Proof.
  intros t. destruct (rep_exists _ (itree_rep_is_ok t)) as [[x H]|[H|(e & g & H & Hg)]].
  - left. exists x. apply itree_rep_11. rewrite rep_Ret. exact H.
  - right; left. apply itree_rep_11. rewrite rep_Div. exact H.
  - right; right. exists e, (fun a => itree_abs (g a)). apply itree_rep_11. rewrite rep_Vis, H. f_equal.
    apply functional_extensionality; intros a. symmetry. apply itree_repabs, Hg.
Qed.
End Constructors.

(*! HOL "HOL/src/coalgebras/itreeScript.sml" "itree_11" *)
Theorem itree_11 : forall {A1 E1 R1 A2 E2 R2} `{Inhabited R1} `{Inhabited R2},
  (forall x y : R1, (Ret x : itree A1 E1 R1) = Ret y <-> x = y) /\
  (forall (x : E2) (f : A2 -> itree A2 E2 R2) y g, Vis x f = Vis y g <-> x = y /\ f = g).
Proof. intros. split; [apply Ret_11|apply Vis_11]. Qed.

(** ** Case expression *)

(*! HOL "HOL/src/coalgebras/itreeScript.sml" "itree_CASE" 282 *)
Definition itree_CASE {A E R B} `{Inhabited R} (t : itree A E R) (ret : R -> B) (div : B)
    (vis : E -> (A -> itree A E R) -> B) : B :=
  match itree_rep t [] with
  | Return r => ret r
  | Stuck => div
  | Event e => vis e (fun a => itree_abs (fun path => itree_rep t (a :: path)))
  end.

(*! HOL "HOL/src/coalgebras/itreeScript.sml" "itree_CASE" 290 *)
Theorem itree_CASE_thm : forall {A E R B} `{Inhabited R} (ret : R -> B) div vis r (a : E) (g : A -> itree A E R),
  itree_CASE (Ret r : itree A E R) ret div vis = ret r /\
  itree_CASE (Div : itree A E R) ret div vis = div /\
  itree_CASE (Vis a g) ret div vis = vis a g.
Proof.
  intros. unfold itree_CASE. rewrite rep_Ret, rep_Div, rep_Vis. cbn. split; [reflexivity|]. split; [reflexivity|].
  f_equal. apply functional_extensionality; intros x. exact (itree_absrep (g x)).
Qed.

Section Case.
Context {A E R B : Type} `{HR : Inhabited R}.
Implicit Types t : itree A E R.

Lemma itree_CASE_Ret (ret : R -> B) div (vis : E -> (A -> itree A E R) -> B) r :
  itree_CASE (Ret r) ret div vis = ret r.
Proof. unfold itree_CASE. rewrite rep_Ret. reflexivity. Qed.
Lemma itree_CASE_Div (ret : R -> B) div (vis : E -> (A -> itree A E R) -> B) :
  itree_CASE Div ret div vis = div.
Proof. unfold itree_CASE. rewrite rep_Div. reflexivity. Qed.
Lemma itree_CASE_Vis (ret : R -> B) div (vis : E -> (A -> itree A E R) -> B) a g :
  itree_CASE (Vis a g) ret div vis = vis a g.
Proof.
  unfold itree_CASE. rewrite rep_Vis. cbn. f_equal. apply functional_extensionality; intros x.
  exact (itree_absrep (g x)).
Qed.

(*! HOL "HOL/src/coalgebras/itreeScript.sml" "itree_CASE_elim" *)
Theorem itree_CASE_elim : forall t (ret : R -> B) div vis (f : B -> Prop),
  f (itree_CASE t ret div vis) <->
  (exists r, t = Ret r /\ f (ret r)) \/
  (t = Div /\ f div) \/
  (exists a g, t = Vis a g /\ f (vis a g)).
Proof.
  intros t ret div vis f. destruct (itree_cases t) as [[x ->]|[->|(a & g & ->)]].
  - rewrite itree_CASE_Ret. split; [eauto|]. intros [(r & H & K)|[[H _]|(a & g & H & _)]].
    + apply Ret_11 in H as ->. exact K.
    + destruct (Ret_ne_Div _ H).
    + destruct (Ret_ne_Vis _ _ _ H).
  - rewrite itree_CASE_Div. split; [auto|]. intros [(r & H & K)|[[_ K]|(a & g & H & _)]].
    + destruct (Ret_ne_Div _ (eq_sym H)).
    + exact K.
    + destruct (Div_ne_Vis _ _ H).
  - rewrite itree_CASE_Vis. split; [eauto 6|]. intros [(r & H & K)|[[H _]|(a' & g' & H & K)]].
    + destruct (Ret_ne_Vis _ _ _ (eq_sym H)).
    + destruct (Div_ne_Vis _ _ (eq_sym H)).
    + apply Vis_11 in H as [-> ->]. exact K.
Qed.

(*! HOL "HOL/src/coalgebras/itreeScript.sml" "itree_CASE_eq" *)
Theorem itree_CASE_eq : forall t (ret : R -> B) div vis v,
  itree_CASE t ret div vis = v <->
  (exists r, t = Ret r /\ ret r = v) \/
  (t = Div /\ div = v) \/
  (exists a g, t = Vis a g /\ vis a g = v).
Proof. intros t ret div vis v. exact (itree_CASE_elim t ret div vis (fun x => x = v)). Qed.

(*! HOL "HOL/src/coalgebras/itreeScript.sml" "itree_CASE_cong" *)
Theorem itree_CASE_cong : forall t t' (ret : R -> B) div vis ret' div' vis',
  t = t' /\
  (forall x, t' = Ret x -> ret x = ret' x) /\
  (t' = Div -> div = div') /\
  (forall a g, t' = Vis a g -> vis a g = vis' a g) ->
  itree_CASE t ret div vis = itree_CASE t' ret' div' vis'.
Proof.
  intros t t' ret div vis ret' div' vis' (-> & H1 & H2 & H3).
  destruct (itree_cases t') as [[x ->]|[->|(a & g & ->)]];
    [rewrite !itree_CASE_Ret|rewrite !itree_CASE_Div|rewrite !itree_CASE_Vis]; auto.
Qed.
End Case.

(** ** Unfold *)

(*! HOL "HOL/src/coalgebras/itreeScript.sml" "itree_next" *)
Inductive itree_next (A E R S : Type) : Type :=
| Ret' : R -> itree_next A E R S
| Div' : itree_next A E R S
| Vis' : E -> (A -> S) -> itree_next A E R S.
Arguments Ret' {A E R S} _.
Arguments Div' {A E R S}.
Arguments Vis' {A E R S} _ _.

#[global] Instance itree_next_inhabited {A E R S} : Inhabited (itree_next A E R S) := Div'.

(*! HOL "HOL/src/coalgebras/itreeScript.sml" "itree_unfold_path_def" *)
Fixpoint itree_unfold_path {A E R S} `{Inhabited R} (f : S -> itree_next A E R S) (seed : S)
    (path : list A) : itree_el E R :=
  match path with
  | [] => match f seed with
          | Ret' r => Return r
          | Div' => Stuck
          | Vis' e g => Event e
          end
  | n :: rest => match f seed with
                 | Ret' r => Return ARB
                 | Div' => Return ARB
                 | Vis' e g => itree_unfold_path f (g n) rest
                 end
  end.

(*! HOL "HOL/src/coalgebras/itreeScript.sml" "itree_unfold" 356 *)
Definition itree_unfold {A E R S} `{Inhabited R} (f : S -> itree_next A E R S) (seed : S) : itree A E R :=
  itree_abs (itree_unfold_path f seed).

(*! HOL "HOL/src/coalgebras/itreeScript.sml" "itree_rep_abs_itree_unfold_path" *)
Theorem itree_rep_abs_itree_unfold_path : forall {A E R S} `{Inhabited R} (f : S -> itree_next A E R S) s,
  itree_rep (itree_abs (itree_unfold_path f s)) = itree_unfold_path f s.
Proof.
  intros A E R S HR f s. apply itree_repabs. intros path. revert s.
  induction path as [|a p IH]; intros s H; [destruct (H (path_ok_nil _))|].
  cbn. destruct (f s) as [r| |e g] eqn:Ef; [reflexivity|reflexivity|]. apply IH. intros K. apply H.
  apply (path_ok_cons _ e); [cbn; rewrite Ef; reflexivity|]. cbn. rewrite Ef. exact K.
Qed.

(*! HOL "HOL/src/coalgebras/itreeScript.sml" "itree_unfold" 374 *)
Theorem itree_unfold_thm : forall {A E R S} `{Inhabited R} (f : S -> itree_next A E R S) seed,
  itree_unfold f seed =
  match f seed with
  | Ret' r => Ret r
  | Div' => Div
  | Vis' e g => Vis e (fun a => itree_unfold f (g a))
  end.
Proof.
  intros. apply itree_rep_11. unfold itree_unfold at 1. rewrite itree_rep_abs_itree_unfold_path.
  destruct (f seed) as [r| |e g] eqn:Ef; rewrite ?rep_Ret, ?rep_Div, ?rep_Vis;
    apply functional_extensionality; intros [|a p]; cbn; rewrite Ef; try reflexivity.
  unfold itree_unfold. rewrite itree_rep_abs_itree_unfold_path. reflexivity.
Qed.

(** *** [itree_unfold] with errors: the environment can return an error *)

(*! HOL "HOL/src/coalgebras/itreeScript.sml" "itree_unfold_err_path_def" *)
Fixpoint itree_unfold_err_path {A E R S X} `{Inhabited R} (f : S -> itree_next A E R S)
    (q : (E -> A -> bool) * ((E -> X -> R) * (E -> R))) (seed : S) (path : list (X + A)) : itree_el E R :=
  let '(rel, (err_f, err)) := q in
  match path with
  | [] => match f seed with
          | Ret' r => Return r
          | Div' => Stuck
          | Vis' e g => Event e
          end
  | n :: rest =>
      match f seed with
      | Ret' r => Return ARB
      | Div' => Return ARB
      | Vis' e g =>
          match n with
          | inl x => match rest with [] => Return (err_f e x) | _ => Return ARB end
          | inr y =>
              if rel e y then itree_unfold_err_path f q (g y) rest
              else match rest with [] => Return (err e) | _ => Return ARB end
          end
      end
  end.

(*! HOL "HOL/src/coalgebras/itreeScript.sml" "itree_unfold_err" 417 *)
Definition itree_unfold_err {A E R S X} `{Inhabited R} (f : S -> itree_next A E R S)
    (err : (E -> A -> bool) * ((E -> X -> R) * (E -> R))) (seed : S) : itree (X + A) E R :=
  itree_abs (itree_unfold_err_path f err seed).

(*! HOL "HOL/src/coalgebras/itreeScript.sml" "itree_rep_abs_itree_unfold_err_path" *)
Theorem itree_rep_abs_itree_unfold_err_path : forall {A E R S X} `{Inhabited R} (f : S -> itree_next A E R S)
    (err : (E -> A -> bool) * ((E -> X -> R) * (E -> R))) s,
  itree_rep (itree_abs (itree_unfold_err_path f err s)) = itree_unfold_err_path f err s.
Proof.
  intros A E R S X HR f [rel [err_f err]] s. apply itree_repabs. intros path. revert s.
  induction path as [|a p IH]; intros s H; [destruct (H (path_ok_nil _))|].
  cbn. destruct (f s) as [r| |e g] eqn:Ef; [reflexivity|reflexivity|].
  assert (K0 : itree_unfold_err_path f (rel, (err_f, err)) s [] = Event e) by (cbn; rewrite Ef; reflexivity).
  destruct a as [x|y].
  - destruct p; [|reflexivity]. exfalso. apply H. apply (path_ok_cons _ e _ _ K0), path_ok_nil.
  - destruct (rel e y) eqn:Er.
    + apply IH. intros K. apply H. apply (path_ok_cons _ e _ _ K0). cbn. rewrite Ef, Er. exact K.
    + destruct p; [|reflexivity]. exfalso. apply H. apply (path_ok_cons _ e _ _ K0), path_ok_nil.
Qed.

(*! HOL "HOL/src/coalgebras/itreeScript.sml" "itree_unfold_err" 440 *)
Theorem itree_unfold_err_thm : forall {A E R S X} `{Inhabited R} (f : S -> itree_next A E R S)
    (rel : E -> A -> bool) (err_f : E -> X -> R) (err : E -> R) seed,
  itree_unfold_err f (rel, (err_f, err)) seed =
  match f seed with
  | Ret' r => Ret r
  | Div' => Div
  | Vis' e g =>
      Vis e (fun a => match a with
                      | inl x => Ret (err_f e x)
                      | inr y => if rel e y then itree_unfold_err f (rel, (err_f, err)) (g y) else Ret (err e)
                      end)
  end.
Proof.
  intros A E R S X HR f rel err_f err seed. apply itree_rep_11. unfold itree_unfold_err at 1.
  rewrite itree_rep_abs_itree_unfold_err_path.
  destruct (f seed) as [r| |e g] eqn:Ef; rewrite ?rep_Ret, ?rep_Div, ?rep_Vis;
    apply functional_extensionality; intros [|a p]; cbn; rewrite Ef; try reflexivity.
  destruct a as [x|y]; [rewrite rep_Ret; reflexivity|]. destruct (rel e y); [|rewrite rep_Ret; reflexivity].
  unfold itree_unfold_err. rewrite itree_rep_abs_itree_unfold_err_path. reflexivity.
Qed.

(** ** Equivalences *)

(*! HOL "HOL/src/coalgebras/itreeScript.sml" "itree_el_def" 469 *)
Fixpoint itree_el_at {A E R} `{Inhabited R} (t : itree A E R) (path : list A) : itree_el E R :=
  match path with
  | [] => itree_CASE t (fun r => Return r) Stuck (fun e g => Event e)
  | a :: ns => itree_CASE t (fun r => Return ARB) (Return ARB) (fun e g => itree_el_at (g a) ns)
  end.

(*! HOL "HOL/src/coalgebras/itreeScript.sml" "itree_el_def" 476 *)
Theorem itree_el_thm : forall {R A1 E1 A2 E2 R2 A E3 R3 E4 E5 R5} `{Inhabited R} `{Inhabited R2}
    `{Inhabited R3} `{Inhabited R5}
    (r : R) (e : E3) (g : A -> itree A E3 R3) (a : A) (ns : list A),
  itree_el_at (Ret r : itree A1 E1 R) [] = Return r /\
  itree_el_at (Div : itree A2 E2 R2) [] = Stuck /\
  itree_el_at (Vis e g) [] = Event e /\
  itree_el_at (Ret r : itree A E4 R) (a :: ns) = Return ARB /\
  itree_el_at (Div : itree A E5 R5) (a :: ns) = Return ARB /\
  itree_el_at (Vis e g) (a :: ns) = itree_el_at (g a) ns.
Proof. intros. cbn. rewrite !itree_CASE_Ret, !itree_CASE_Div, !itree_CASE_Vis. repeat split. Qed.

Section Bisim.
Context {A E R : Type} `{HR : Inhabited R}.
Implicit Types t : itree A E R.

(** [itree_el_at] reads off the representation. *)
Lemma itree_el_at_rep t path : itree_el_at t path = itree_rep t path.
Proof.
  revert t; induction path as [|a p IH]; intros t; cbn;
    destruct (itree_cases t) as [[x ->]|[->|(e & g & ->)]];
    rewrite ?itree_CASE_Ret, ?itree_CASE_Div, ?itree_CASE_Vis, ?rep_Ret, ?rep_Div, ?rep_Vis; try reflexivity.
  cbn. apply IH.
Qed.

(*! HOL "HOL/src/coalgebras/itreeScript.sml" "itree_el_eqv" *)
Theorem itree_el_eqv : forall t1 t2, t1 = t2 <-> forall path, itree_el_at t1 path = itree_el_at t2 path.
Proof.
  intros t1 t2; split; [intros ->; reflexivity|]. intros H. apply itree_rep_11, functional_extensionality.
  intros p. rewrite <- !itree_el_at_rep. apply H.
Qed.

(** HOL's statement has an unused variable [b], whose type is free. *)
(*! HOL "HOL/src/coalgebras/itreeScript.sml" "itree_bisimulation" *)
Theorem itree_bisimulation : forall {X} `{Inhabited X} t1 t2,
  t1 = t2 <->
  exists Rel : itree A E R -> itree A E R -> Prop, Rel t1 t2 /\
    (forall x t, Rel (Ret x) t -> t = Ret x) /\
    (forall t, Rel Div t -> t = Div) /\
    (forall a f t, Rel (Vis a f) t -> exists (b : X) g, t = Vis a g /\ forall s, Rel (f s) (g s)).
Proof.
  intros X HX t1 t2; split.
  - intros ->. exists eq. split; [reflexivity|]. split; [auto|]. split; [auto|]. intros a f t <-. exists (inhabitant X). eauto.
  - intros [Rel [H0 [HR1 [HD HV]]]]. apply itree_el_eqv. intros path.
    revert t1 t2 H0; induction path as [|o path IH]; intros t1 t2 H0;
      destruct (itree_cases t1) as [[x ->]|[->|(e & g & ->)]].
    + rewrite (HR1 _ _ H0). reflexivity.
    + rewrite (HD _ H0). reflexivity.
    + destruct (HV _ _ _ H0) as [_ [g' [-> _]]]. cbn. rewrite !itree_CASE_Vis. reflexivity.
    + rewrite (HR1 _ _ H0). reflexivity.
    + rewrite (HD _ H0). reflexivity.
    + destruct (HV _ _ _ H0) as [_ [g' [-> K]]]. cbn. rewrite !itree_CASE_Vis. apply IH, K.
Qed.
End Bisim.
