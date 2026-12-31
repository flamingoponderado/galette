(** * CakeML Pancake [pan_itreeProps]: lemmas about the interaction-tree semantics

    Port of [cakeml/pancake/semantics/pan_itreePropsScript.sml]: how
    [ltree], [comp_ffi], [div] and [trace_prefix] act on [FUNPOW Tau],
    [itree_bind] and [spin], and the relation of [trace_prefix0] of
    [itree_evaluate] to [trace_prefix] of [mrec h_prog].

    - HOL's proofs split on the oracle's answer each time; here [vis_step]
      states once that running a [Vis] continues with one of its branches.
    - Where a HOL statement fixes the event and answer types of [ltree]'s
      result to those of [ptree], so does the statement here; elsewhere they
      are arbitrary, as in HOL. *)

From Galette Require Import Base Classical.
From Galette.HOL.src.num.theories Require Import arithmetic.
From Galette.HOL.src.list.src Require Import list.
From Galette.HOL.src.coretypes Require Import option pair.
From Galette.HOL.src.n_bit Require Import words.
From Galette.HOL.src.coalgebras Require Import itreeTau llist.
From Galette.HOL.src.coalgebras.llist Require Import lflatten.
From Galette.cakeml.semantics.ffi Require Import ffi.
From Galette.cakeml.pancake Require Import panLang.
From Galette.cakeml.pancake.semantics Require Import panSem pan_itreeSem.
Open Scope N_scope.

Lemma FUNPOW_0_or_SUC {A E R} n (t u : itree A E R) :
  Tau t = FUNPOW Tau n u -> (n = 0 /\ u = Tau t) \/ exists m, n = SUC m /\ t = FUNPOW Tau m u.
Proof.
  destruct n as [|n _] using N.peano_ind; intros H; [rewrite FUNPOW_0 in H; auto|].
  change (N.succ n) with (SUC n) in *. rewrite FUNPOW_SUC in H. apply (proj1 (Tau_11 _ _)) in H. eauto.
Qed.

Section Props.
Context {a : N} {B : Type} `{IB : Inhabited B}.
Implicit Types (fs : oracle_fst B) (t u : ptree a) (k : answer a -> ptree a).

(** The step function of [trace_prefix]. *)
Definition tp_step (f : oracle B) : B * ptree a -> option ((B * ptree a) * llist io_event) :=
  fun '(fst, t) => itree_CASE t
       (fun r => NONE)
       (fun u => SOME ((fst, u), LNIL))
       (fun e k => let '(s, (conf, ws)) := e in
          match f s fst conf ws with
          | Oracle_return fs' ws' =>
              if negb (LENGTH ws =? LENGTH ws') then SOME ((fst, k (inl (inl FFI_failed))), LNIL)
              else SOME ((fs', k (inl (inr ws'))), LCONS (IO_event s conf (ZIP (ws, ws'))) LNIL)
          | Oracle_final outcome => SOME ((fst, k (inl (inl outcome))), LNIL)
          end).

(** Running [Vis e g] continues with one of the branches of [g]. *)
Lemma vis_step fs (e : ev) : exists st x pre, forall g : answer a -> ptree a,
  (forall A E, (ltree fs (Vis e g) : itree A E (answer a)) = Tau (ltree (FST fs, st) (g (inl x)))) /\
  comp_ffi fs (Vis e g) = comp_ffi (FST fs, st) (g (inl x)) /\
  tp_step (FST fs) (SND fs, Vis e g) = SOME ((st, g (inl x)), pre) /\
  trace_prefix fs (Vis e g) = LAPPEND pre (trace_prefix (FST fs, st) (g (inl x))).
Proof.
  destruct fs as [f st]. destruct e as [s [c ws]]. destruct (f s st c ws) as [st' ws'|o] eqn:Ef;
    [destruct (LENGTH ws =? LENGTH ws') eqn:El|].
  - exists st', (inr ws'), (LCONS (IO_event s c (ZIP (ws, ws'))) LNIL). intros g.
    split; [intros A E; rewrite ltree_Vis; cbn; rewrite Ef, El; reflexivity|].
    split; [rewrite comp_ffi_Vis; cbn; rewrite Ef, El; reflexivity|].
    split; [cbn; rewrite itree_CASE_Vis, Ef, El; reflexivity|].
    rewrite trace_prefix_Vis; cbn [fst snd]; rewrite Ef, El. cbn [negb].
    rewrite (proj2 LAPPEND_thm), (proj1 LAPPEND_thm). reflexivity.
  - exists st, (inl FFI_failed), LNIL. intros g.
    split; [intros A E; rewrite ltree_Vis; cbn; rewrite Ef, El; reflexivity|].
    split; [rewrite comp_ffi_Vis; cbn; rewrite Ef, El; reflexivity|].
    split; [cbn; rewrite itree_CASE_Vis, Ef, El; reflexivity|].
    rewrite trace_prefix_Vis; cbn [fst snd]; rewrite Ef, El. cbn [negb].
    rewrite (proj1 LAPPEND_thm). reflexivity.
  - exists st, (inl o), LNIL. intros g.
    split; [intros A E; rewrite ltree_Vis; cbn; rewrite Ef; reflexivity|].
    split; [rewrite comp_ffi_Vis; cbn; rewrite Ef; reflexivity|].
    split; [cbn; rewrite itree_CASE_Vis, Ef; reflexivity|].
    rewrite trace_prefix_Vis; cbn [fst snd]; rewrite Ef. rewrite (proj1 LAPPEND_thm). reflexivity.
Qed.

(** ** [ltree], [comp_ffi] and [div] *)

(*! HOL "cakeml/pancake/semantics/pan_itreePropsScript.sml" "ltree_FUNPOW_Tau" *)
Theorem ltree_FUNPOW_Tau : forall {A E} fs n t, (ltree fs (FUNPOW Tau n t) : itree A E _) = FUNPOW Tau n (ltree fs t).
Proof.
  intros. induction n as [|n IH] using N.peano_ind; [reflexivity|]. change (N.succ n) with (SUC n).
  rewrite !FUNPOW_SUC, ltree_Tau, IH. reflexivity.
Qed.

(*! HOL "cakeml/pancake/semantics/pan_itreePropsScript.sml" "ltree_not_Vis" *)
Theorem ltree_not_Vis : forall {A E} fs t n (e : E) (k : A -> itree A E (answer a)), (ltree fs t : itree A E _) <> FUNPOW Tau n (Vis e k).
Proof.
  intros A E fs t n e k. revert fs t. induction n as [|n IH] using N.peano_ind; intros fs t H.
  - rewrite FUNPOW_0 in H. destruct (itree_cases t) as [[r ->]|[[u ->]|[e' [g ->]]]].
    + rewrite ltree_Ret in H. exact (Ret_ne_Vis _ _ _ H).
    + rewrite ltree_Tau in H. exact (Tau_ne_Vis _ _ _ H).
    + destruct (vis_step fs e') as (st & x & pre & Hv). rewrite (proj1 (Hv g)) in H. exact (Tau_ne_Vis _ _ _ H).
  - change (N.succ n) with (SUC n) in H. rewrite FUNPOW_SUC in H.
    destruct (itree_cases t) as [[r ->]|[[u ->]|[e' [g ->]]]].
    + rewrite ltree_Ret in H. exact (Ret_ne_Tau _ _ H).
    + rewrite ltree_Tau in H. apply (proj1 (Tau_11 _ _)) in H. exact (IH _ _ H).
    + destruct (vis_step fs e') as (st & x & pre & Hv). rewrite (proj1 (Hv g)) in H.
      apply (proj1 (Tau_11 _ _)) in H. exact (IH _ _ H).
Qed.

(*! HOL "cakeml/pancake/semantics/pan_itreePropsScript.sml" "ltree_spin" *)
Theorem ltree_spin : forall {A E} fs, (ltree fs (spin : ptree a) : itree A E _) = spin.
Proof. intros. apply eq_Tau_spin. rewrite <- ltree_Tau, <- spin_thm. reflexivity. Qed.

(*! HOL "cakeml/pancake/semantics/pan_itreePropsScript.sml" "comp_ffi_FUNPOW_Tau" *)
Theorem comp_ffi_FUNPOW_Tau : forall fs n t, comp_ffi fs (FUNPOW Tau n t) = comp_ffi fs t.
Proof.
  intros. induction n as [|n IH] using N.peano_ind; [reflexivity|]. change (N.succ n) with (SUC n).
  rewrite FUNPOW_SUC, comp_ffi_Tau. exact IH.
Qed.

(*! HOL "cakeml/pancake/semantics/pan_itreePropsScript.sml" "ltree_bind" *)
Theorem ltree_bind : forall {A E} fs t k,
  (ltree fs (itree_bind t k) : itree A E _) =
  itree_bind (ltree fs t) (fun x => ltree (FST fs, SND (comp_ffi fs t)) (k x)).
Proof.
  intros A E fs t k. apply itree_strong_bisimulation.
  exists (fun x y => exists fs t, x = ltree fs (itree_bind t k) /\
    y = itree_bind (ltree fs t) (fun x => ltree (FST fs, SND (comp_ffi fs t)) (k x))).
  split; [eauto|]. clear fs t.
  assert (HR : forall fs r, itree_bind (ltree fs (Ret r)) (fun x => ltree (FST fs, SND (comp_ffi fs (Ret r))) (k x))
                            = (ltree fs (k r) : itree A E _)).
  { intros [f st] r. rewrite ltree_Ret, itree_bind_Ret, comp_ffi_Ret. reflexivity. }
  split; [|split].
  - intros x t0 (fs & t & H & ->). destruct (itree_cases t) as [[r ->]|[[u ->]|[e [g ->]]]].
    + rewrite HR. rewrite itree_bind_Ret in H. auto.
    + rewrite itree_bind_Tau, ltree_Tau in H. destruct (Ret_ne_Tau _ _ H).
    + destruct (vis_step fs e) as (st & y & pre & Hv). rewrite itree_bind_Vis, (proj1 (Hv _)) in H.
      destruct (Ret_ne_Tau _ _ H).
  - intros u0 t0 (fs & t & H & ->). destruct (itree_cases t) as [[r ->]|[[u ->]|[e [g ->]]]].
    + rewrite HR. rewrite itree_bind_Ret in H. rewrite <- H. eauto.
    + rewrite itree_bind_Tau, ltree_Tau in H. apply (proj1 (Tau_11 _ _)) in H as ->.
      rewrite ltree_Tau, itree_bind_Tau, comp_ffi_Tau. eexists. split; [reflexivity|]. left. eauto.
    + destruct (vis_step fs e) as (st & y & pre & Hv). rewrite itree_bind_Vis, (proj1 (Hv _)) in H.
      apply (proj1 (Tau_11 _ _)) in H as ->. destruct (Hv g) as (H1 & H2 & _). rewrite H1, H2, itree_bind_Tau.
      eexists. split; [reflexivity|]. left. exists (FST fs, st), (g (inl y)). auto.
  - intros e0 f0 t0 (fs & t & H & _). symmetry in H. rewrite <- (FUNPOW_0 Tau (Vis e0 f0)) in H.
    destruct (ltree_not_Vis _ _ _ _ _ H).
Qed.

(*! HOL "cakeml/pancake/semantics/pan_itreePropsScript.sml" "comp_ffi_bind" *)
Theorem comp_ffi_bind : forall {A E} fs t k n r,
  (ltree fs t : itree A E _) = FUNPOW Tau n (Ret r) ->
  comp_ffi fs (itree_bind t k) = comp_ffi (FST fs, SND (comp_ffi fs t)) (k r).
Proof.
  intros A E fs t k n r. revert fs t.
  induction n as [|n IH] using N.peano_ind; intros fs t H;
    destruct (itree_cases t) as [[r' ->]|[[u ->]|[e [g ->]]]].
  1,4: rewrite ltree_Ret in H; symmetry in H; apply FUNPOW_Ret_eq_Ret in H as [_ ->];
    rewrite itree_bind_Ret, comp_ffi_Ret; destruct fs; reflexivity.
  1,3: rewrite ltree_Tau in H; apply FUNPOW_0_or_SUC in H as [[_ H]|(m & Em & H)];
    [destruct (Ret_ne_Tau _ _ H)|]; try (exfalso; lia).
  1: rewrite itree_bind_Tau, !comp_ffi_Tau; apply IH; rewrite H; f_equal; lia.
  all: destruct (vis_step fs e) as (st & y & pre & Hv); rewrite (proj1 (Hv g)) in H;
    apply FUNPOW_0_or_SUC in H as [[_ H]|(m & Em & H)]; [destruct (Ret_ne_Tau _ _ H)|]; try (exfalso; lia).
  rewrite itree_bind_Vis, (proj1 (proj2 (Hv (fun x => itree_bind (g x) k)))), (proj1 (proj2 (Hv g))).
  apply (IH (FST fs, st)). rewrite H. f_equal. lia.
Qed.

(*! HOL "cakeml/pancake/semantics/pan_itreePropsScript.sml" "div_FUNPOW_Tau" *)
Theorem div_FUNPOW_Tau : forall fs n X, div (a := a) fs (FUNPOW Tau n X) <-> div fs X.
Proof.
  intros. induction n as [|n IH] using N.peano_ind; [reflexivity|]. change (N.succ n) with (SUC n).
  rewrite FUNPOW_SUC, div_Tau. exact IH.
Qed.

(*! HOL "cakeml/pancake/semantics/pan_itreePropsScript.sml" "div_imp_spin" *)
Theorem div_imp_spin : forall fs t, div fs t -> (ltree fs t : ptree a) = spin.
Proof.
  intros fs t H. destruct (itree_shape (ltree fs t : ptree a)) as [(n & r & E)|[(n & e & g & E)|E]].
  - destruct (H n r E).
  - destruct (ltree_not_Vis _ _ _ _ _ E).
  - exact E.
Qed.

(*! HOL "cakeml/pancake/semantics/pan_itreePropsScript.sml" "div_eq_ltree_spin" *)
Theorem div_eq_ltree_spin : forall fs t, div fs t <-> (ltree fs t : ptree a) = spin.
Proof.
  intros fs t. split; [apply div_imp_spin|]. intros H n r E. rewrite H in E.
  exact (spin_not_FUNPOW _ _ (no_tau_Ret r) E).
Qed.

(*! HOL "cakeml/pancake/semantics/pan_itreePropsScript.sml" "ltree_div_bind" *)
Theorem ltree_div_bind : forall fs X k, div fs X -> (ltree fs (itree_bind X k) : ptree a) = ltree fs X.
Proof. intros fs X k H. apply div_imp_spin in H. rewrite ltree_bind, H. apply spin_bind. Qed.

(*! HOL "cakeml/pancake/semantics/pan_itreePropsScript.sml" "div_bind1" *)
Theorem div_bind1 : forall fs X k, div fs X -> div fs (itree_bind X k).
Proof. intros fs X k H n r. rewrite (ltree_div_bind _ _ _ H). apply H. Qed.

(*! HOL "cakeml/pancake/semantics/pan_itreePropsScript.sml" "div_bind2" *)
Theorem div_bind2 : forall fs X k n r,
  (ltree fs X : ptree a) = FUNPOW Tau n (Ret r) ->
  (div fs (itree_bind X k) <-> div (FST fs, SND (comp_ffi fs X)) (k r)).
Proof.
  intros fs X k n r H. rewrite !div_eq_ltree_spin, ltree_bind, H, FUNPOW_Tau_bind, itree_bind_Ret. split.
  - intros E. apply (FUNPOW_Tau_inj n). rewrite <- spin_FUNPOW_Tau. exact E.
  - intros ->. symmetry. apply spin_FUNPOW_Tau.
Qed.

(*! HOL "cakeml/pancake/semantics/pan_itreePropsScript.sml" "div_bind_cases" *)
Theorem div_bind_cases : forall fs X k,
  div fs (itree_bind X k) <->
  div fs X \/ exists n r, (ltree fs X : ptree a) = FUNPOW Tau n (Ret r) /\ div (FST fs, SND (comp_ffi fs X)) (k r).
Proof.
  intros fs X k. split.
  - intros H. destruct (classic (div fs X)) as [K|K]; [auto|]. right. apply nondiv_eq_Ret in K as (n & r & K).
    exists n, r. split; [exact K|]. exact (proj1 (div_bind2 _ _ _ _ _ K) H).
  - intros [H|(n & r & K & H)]; [apply div_bind1, H|]. exact (proj2 (div_bind2 _ _ _ _ _ K) H).
Qed.

(*! HOL "cakeml/pancake/semantics/pan_itreePropsScript.sml" "nondiv_ltree_bind_lemma" *)
Theorem nondiv_ltree_bind_lemma : forall fs t k n r,
  itree_bind (ltree fs t) (fun x => ltree (FST fs, SND (comp_ffi fs t)) (k x)) = (FUNPOW Tau n (Ret r) : ptree a) ->
  exists n' r', (ltree fs t : ptree a) = FUNPOW Tau n' (Ret r') /\
    exists n'', (ltree (FST fs, SND (comp_ffi fs t)) (k r') : ptree a) = FUNPOW Tau n'' (Ret r) /\ n' + n'' = n.
Proof.
  intros fs t k n r H. apply bind_FUNPOW_Ret in H as (r' & n' & n'' & H1 & H2 & ->). eauto 8.
Qed.

(*! HOL "cakeml/pancake/semantics/pan_itreePropsScript.sml" "nondiv_ltree_bind_lemma'" *)
Theorem nondiv_ltree_bind_lemma' : forall fs fs' t k n r,
  itree_bind (ltree fs t) (fun x => ltree fs' (k x)) = (FUNPOW Tau n (Ret r) : ptree a) /\
  fs' = (FST fs, SND (comp_ffi fs t)) ->
  exists n' r', (ltree fs t : ptree a) = FUNPOW Tau n' (Ret r') /\
    exists n'', (ltree (FST fs, SND (comp_ffi fs t)) (k r') : ptree a) = FUNPOW Tau n'' (Ret r) /\ n' + n'' = n.
Proof. intros fs fs' t k n r [H ->]. apply nondiv_ltree_bind_lemma, H. Qed.

(*! HOL "cakeml/pancake/semantics/pan_itreePropsScript.sml" "nondiv_INR" *)
Theorem nondiv_INR : forall fs (p : prog a) s n r,
  (ltree fs (mrec h_prog (h_prog (p, s))) : ptree a) = FUNPOW Tau n (Ret r) -> exists x, r = inr x.
Proof.
  set (G := fun n (t : ptree a) => forall fs m r, m <= n -> (ltree fs t : ptree a) = FUNPOW Tau m (Ret r) ->
              exists x : option (result a) * bstate a, r = inr x).
  assert (HR : forall n y, G n (Ret (inr y))).
  { intros n y fs m r _ K. pose proof (eq_trans (eq_sym K) (ltree_Ret fs (inr y))) as K'. clear K. rename K' into K. apply FUNPOW_Ret_eq_Ret in K as [_ ->]. eauto. }
  assert (HT : forall n t, G n t -> G (SUC n) (Tau t)).
  { intros n t Ht fs m r L K. rewrite ltree_Tau in K.
    apply FUNPOW_0_or_SUC in K as [[_ K]|(m' & -> & K)]; [destruct (Ret_ne_Tau _ _ K)|].
    apply (Ht fs m' r); [lia|exact K]. }
  assert (HM : forall n m t, m <= n -> G n t -> G m t).
  { intros n m t L Ht fs m' r L'. apply Ht. lia. }
  assert (HB : forall n t k, (forall x, G n (k x)) -> G n (itree_bind t k)).
  { intros n t k Hk fs m r L K. rewrite ltree_bind in K.
    apply nondiv_ltree_bind_lemma in K as (n' & r' & _ & n'' & K & <-). refine (Hk r' _ n'' r _ K); lia. }
  assert (HV : forall n e g, (forall x, G n (g x)) -> G n (Vis e g)).
  { intros n e g Hg fs m r L K. destruct (vis_step fs e) as (st & y & pre & Hv). rewrite (proj1 (Hv g)) in K.
    apply FUNPOW_0_or_SUC in K as [[_ K]|(m' & -> & K)]; [destruct (Ret_ne_Tau _ _ K)|].
    refine (Hg _ _ m' r _ K); lia. }
  assert (H : forall n (p : prog a) s, G n (mrec h_prog (h_prog (p, s)))).
  { intros n. pattern n. apply (well_founded_ind N.lt_wf_0). clear n. intros n IH.
    apply mrec_h_prog_closed; [apply HR| |apply HV|apply HB|].
    - intros t Ht. apply (HM (SUC n)); [lia|]. apply HT, Ht.
    - intros e p s. rewrite mrec_While. destruct (eval s e) as [[[w]| |]|]; try apply HR.
      destruct (bool_decide _); [apply HR|].
      destruct n as [|n _] using N.peano_ind; [apply (HM (SUC 0)); [lia|]; apply HT|change (N.succ n) with (SUC n) in *; apply HT].
      + apply HB. intros x fs m r L K. replace m with 0 in K by lia. revert K.
        destruct x as [l|[[[]|] s']]; intros K; try exact (HR 0 _ fs 0 r (N.le_refl 0) K);
          pose proof (eq_trans (eq_sym (ltree_Tau fs _)) K) as K1; rewrite FUNPOW_0 in K1;
          destruct (Ret_ne_Tau _ _ (eq_sym K1)).
      + apply HB. intros [l|[[[]|] s']]; try apply HR; apply (HM (SUC n)); try lia; apply HT, IH; lia. }
  intros fs p s n r. exact (H n p s fs n r (N.le_refl n)).
Qed.
End Props.

(** ** [trace_prefix] *)

(*! HOL "cakeml/pancake/semantics/pan_itreePropsScript.sml" "lnil_def" *)
Definition lnil {X} : llist (llist X) := LUNFOLD (fun u : unit => SOME (tt, LNIL)) tt.

(*! HOL "cakeml/pancake/semantics/pan_itreePropsScript.sml" "lnil" 380 *)
Theorem lnil_thm : forall {X}, LCONS LNIL lnil = (lnil : llist (llist X)).
Proof. intros. unfold lnil at 2. rewrite LUNFOLD_thm. reflexivity. Qed.

(** Unfolding from a state that repeats with an empty list contributes
    nothing. *)
Lemma LFLATTEN_LUNFOLD_stuck {X Y} (f : Y -> option (Y * llist X)) y :
  f y = SOME (y, LNIL) -> LFLATTEN (LUNFOLD f y) = LNIL.
Proof.
  intros H. apply LFLATTEN_EQ_NIL. apply (every_coind _ (fun l => l = LUNFOLD f y)); [|reflexivity].
  intros h t E. rewrite (LUNFOLD_SOME _ _ _ _ H) in E. apply LCONS_inj in E as [-> ->]. auto.
Qed.

Section Trace.
Context {a : N} {B : Type} `{IB : Inhabited B}.
Implicit Types (fs : oracle_fst B) (t u : ptree a) (k : answer a -> ptree a).

(*! HOL "cakeml/pancake/semantics/pan_itreePropsScript.sml" "trace_prefix_spin" *)
Theorem trace_prefix_spin : forall fs, trace_prefix fs (spin : ptree a) = LNIL.
Proof. intros. apply LFLATTEN_LUNFOLD_stuck. rewrite spin_thm at 1. rewrite itree_CASE_Tau. reflexivity. Qed.

(*! HOL "cakeml/pancake/semantics/pan_itreePropsScript.sml" "trace_prefix_bind_append" *)
Theorem trace_prefix_bind_append : forall {A E} fs t k r,
  (exists n, (ltree fs t : itree A E _) = FUNPOW Tau n (Ret r)) ->
  trace_prefix fs (itree_bind t k) =
  LAPPEND (trace_prefix fs t) (trace_prefix (FST fs, SND (comp_ffi fs t)) (k r)).
Proof.
  intros A E fs t k r [n H]. revert fs t H.
  induction n as [|n IH] using N.peano_ind; intros fs t H;
    destruct (itree_cases t) as [[r' ->]|[[u ->]|[e [g ->]]]].
  1,4: rewrite ltree_Ret in H; symmetry in H; apply FUNPOW_Ret_eq_Ret in H as [_ ->];
    rewrite itree_bind_Ret, comp_ffi_Ret, trace_prefix_Ret, (proj1 LAPPEND_thm); destruct fs; reflexivity.
  1,3: rewrite ltree_Tau in H; apply FUNPOW_0_or_SUC in H as [[_ H]|(m & Em & H)];
    [destruct (Ret_ne_Tau _ _ H)|]; try (exfalso; lia).
  1: rewrite itree_bind_Tau, comp_ffi_Tau, !trace_prefix_Tau; apply IH; rewrite H; f_equal; lia.
  all: destruct (vis_step (a := a) fs e) as (st & y & pre & Hv); rewrite (proj1 (Hv g)) in H;
    apply FUNPOW_0_or_SUC in H as [[_ H]|(m & Em & H)]; [destruct (Ret_ne_Tau _ _ H)|]; try (exfalso; lia).
  destruct (Hv g) as (_ & -> & _ & ->). rewrite itree_bind_Vis. destruct (Hv (fun x => itree_bind (g x) k)) as (_ & _ & _ & ->).
  rewrite LAPPEND_ASSOC. f_equal. apply (IH (FST fs, st)). rewrite H. f_equal. lia.
Qed.

(*! HOL "cakeml/pancake/semantics/pan_itreePropsScript.sml" "trace_prefix_FUNPOW_Tau" *)
Theorem trace_prefix_FUNPOW_Tau : forall fs n t, trace_prefix fs (FUNPOW Tau n t) = trace_prefix fs t.
Proof.
  intros. induction n as [|n IH] using N.peano_ind; [reflexivity|]. change (N.succ n) with (SUC n).
  rewrite FUNPOW_SUC, trace_prefix_Tau. exact IH.
Qed.

(*! HOL "cakeml/pancake/semantics/pan_itreePropsScript.sml" "trace_prefix_bind_div" *)
Theorem trace_prefix_bind_div : forall fs t k, div fs t -> trace_prefix fs (itree_bind t k) = trace_prefix fs t.
Proof.
  intros [f st] t k H.
  change (LFLATTEN (LUNFOLD (tp_step f) (st, itree_bind t k)) = LFLATTEN (LUNFOLD (tp_step f) (st, t))).
  f_equal. apply LUNFOLD_BISIMULATION.
  exists (fun p q => exists st t, p = (st, itree_bind t k) /\ q = (st, t) /\ div (f, st) t).
  split; [eauto 6|]. clear st t H. intros p q (st & t & -> & -> & H). right.
  destruct (itree_cases t) as [[r ->]|[[u ->]|[e [g ->]]]].
  - destruct (proj1 (div_Ret _ _) H).
  - exists LNIL, (st, itree_bind u k), (st, u). rewrite itree_bind_Tau. cbn. rewrite !itree_CASE_Tau.
    split; [reflexivity|]. split; [reflexivity|]. exists st, u. split; [reflexivity|]. split; [reflexivity|].
    exact (proj1 (div_Tau _ _) H).
  - destruct (vis_step (a := a) (f, st) e) as (st' & y & pre & Hv). rewrite itree_bind_Vis.
    exists pre, (st', itree_bind (g (inl y)) k), (st', g (inl y)).
    split; [apply (Hv (fun x => itree_bind (g x) k))|]. split; [apply (Hv g)|].
    exists st', (g (inl y)). split; [reflexivity|]. split; [reflexivity|].
    apply div_eq_ltree_spin. apply div_eq_ltree_spin in H. rewrite (proj1 (Hv g)), spin_thm in H.
    exact (proj1 (Tau_11 _ _) H).
Qed.
End Trace.

Section Trace0.
Context {B : Type}.
Implicit Types fs : oracle_fst B.

(*! HOL "cakeml/pancake/semantics/pan_itreePropsScript.sml" "trace_prefix0_spin" *)
Theorem trace_prefix0_spin : forall {R} fs, trace_prefix0 fs (spin : itree _ _ R) = LNIL.
Proof. intros. apply LFLATTEN_LUNFOLD_stuck. rewrite spin_thm at 1. rewrite itree_CASE_Tau. reflexivity. Qed.

(*! HOL "cakeml/pancake/semantics/pan_itreePropsScript.sml" "trace_prefix0_FUNPOW_Tau" *)
Theorem trace_prefix0_FUNPOW_Tau : forall {R} fs n (t : itree _ _ R), trace_prefix0 fs (FUNPOW Tau n t) = trace_prefix0 fs t.
Proof.
  intros. induction n as [|n IH] using N.peano_ind; [reflexivity|]. change (N.succ n) with (SUC n).
  rewrite FUNPOW_SUC, trace_prefix0_Tau. exact IH.
Qed.
End Trace0.

(*! HOL "cakeml/pancake/semantics/pan_itreePropsScript.sml" "itree_unfold_spin" *)
Theorem itree_unfold_spin : forall {A E R A' E' R'} (f : itree A E R -> itree_next A' E' R' (itree A E R)),
  (forall u, f (Tau u) = Tau' u) -> itree_unfold f spin = spin.
Proof. intros * H. apply itree_unfold_of_spin, H. Qed.

(*! HOL "cakeml/pancake/semantics/pan_itreePropsScript.sml" "trace_eq_lemma" *)
Theorem trace_eq_lemma : forall {a : N} {B} (fs : oracle_fst B) (a0 : option (result a) * bstate a) (t : ptree a),
  trace_prefix0 fs
    (itree_unfold
       (fun x : ptree a => itree_CASE x
          (fun r => Ret' (match r with inl l => a0 | inr r => r end))
          (fun t => Tau' t)
          (fun e f => Vis' e (fun x => f (inl x)))) t) =
  trace_prefix fs t.
Proof.
  intros a B [f st] a0 t. unfold trace_prefix0, trace_prefix. cbn [fst snd]. f_equal. apply LUNFOLD_BISIMULATION.
  match goal with |- context [itree_unfold ?g t] => set (h := g) end.
  exists (fun p q => exists st t, p = (st, itree_unfold h t) /\ q = (st, t)). split; [eauto|]. clear st t.
  intros p q (st & t & -> & ->). rewrite (itree_unfold_thm h t).
  destruct (itree_cases t) as [[r ->]|[[u ->]|[[s [c ws]] [g ->]]]].
  - left. unfold h at 1. rewrite !itree_CASE_Ret. split; reflexivity.
  - right. unfold h at 1. rewrite !itree_CASE_Tau. do 3 eexists; (split; [reflexivity|]); (split; [reflexivity|]); eexists _, _; (split; reflexivity).
  - right. unfold h at 1. rewrite !itree_CASE_Vis.
    destruct (f s st c ws) as [st' ws'|o]; [destruct (negb _)|]; do 3 eexists;
      (split; [reflexivity|]); (split; [reflexivity|]); eexists _, _; (split; reflexivity).
Qed.

(*! HOL "cakeml/pancake/semantics/pan_itreePropsScript.sml" "trace_prefix0_eq_trace_prefix" *)
Theorem trace_prefix0_eq_trace_prefix : forall {a : N} {B} (fs : oracle_fst B) (p : prog a) s,
  trace_prefix0 fs (itree_evaluate (p, s)) = trace_prefix fs (mrec h_prog (h_prog (p, s))).
Proof. intros a B fs p s. exact (trace_eq_lemma fs (SOME Error, s) _). Qed.
