(** * CakeML [itree_semanticsProps]: traces of interaction trees (partial)

    Partial port of
    [cakeml/semantics/alt_semantics/proofs/itree_semanticsPropsScript.sml]:
    [trace_prefix], which plays a tree against an FFI oracle, and its lemmas.
    They do not depend on the source semantics and are used by the target
    machine's interaction trees ([target_itreeProps], [target_itreeEquiv]).
    The theorems about CakeML's source semantics are not ported.

    - HOL's recursion on the length [n] is [num_rec]; HOL's equations are
      [trace_prefix_def].
    - The set comprehension of [lprefix_chain_trace_prefix] is a predicate. *)

From Galette Require Import Base.
From Galette.HOL.src.num.theories Require Import arithmetic.
From Galette.HOL.src.list.src Require Import list.
From Galette.HOL.src.coretypes Require Import option.
From Galette.HOL.src.pred_set.src Require Import pred_set.
From Galette.HOL.src.coalgebras Require Import llist itree.
From Galette.HOL.examples.pl_semantics.lprefix_lub Require Import lprefix_lub.
From Galette.HOL.src.n_bit Require Import words.
From Galette.cakeml.semantics.ffi Require Import ffi.
From Galette.cakeml.semantics.proofs Require Import evaluateProps.
Open Scope N_scope.

Section TracePrefix.
Context {ffi_t R : Type} `{HR : Inhabited R}.
Local Abbreviation event := (ffiname * (list word8 * list word8))%type.
Local Abbreviation tree := (itree (ffi_outcome + list word8) event R).
Implicit Types (oracle : ffi.oracle ffi_t) (ffi_st : ffi_t) (t : tree).

Definition trace_prefix (n : N) (fs : ffi.oracle ffi_t * ffi_t) (t : tree) : list io_event * option R :=
  num_rec (fun (_ : ffi_t) (_ : tree) => ([], NONE))
    (fun _ rec ffi_st t =>
       itree_CASE t
         (fun r => ([], SOME r))
         ([], NONE)
         (fun e f =>
            let '(s, (conf, ws)) := e in
            match fst fs s ffi_st conf ws with
            | Oracle_return ffi_st' ws' =>
                let '(io, res) := rec ffi_st' (f (inr ws')) in
                if negb (LENGTH ws =? LENGTH ws') then (io, res)
                else (IO_event s conf (ZIP (ws, ws')) :: io, res)
            | Oracle_final outcome => rec ffi_st (f (inl outcome))
            end))
    n (snd fs) t.

(*! HOL "cakeml/semantics/alt_semantics/proofs/itree_semanticsPropsScript.sml" "trace_prefix_def" *)
Theorem trace_prefix_def : forall n oracle ffi_st t r s conf ws (f : ffi_outcome + list word8 -> tree),
  trace_prefix 0 (oracle, ffi_st) t = ([], NONE) /\
  trace_prefix (N.succ n) (oracle, ffi_st) (Ret r) = ([], SOME r) /\
  trace_prefix (N.succ n) (oracle, ffi_st) Div = ([], NONE) /\
  trace_prefix (N.succ n) (oracle, ffi_st) (Vis (s, (conf, ws)) f) =
    match oracle s ffi_st conf ws with
    | Oracle_return ffi_st' ws' =>
        let '(io, res) := trace_prefix n (oracle, ffi_st') (f (inr ws')) in
        if negb (LENGTH ws =? LENGTH ws') then (io, res)
        else (IO_event s conf (ZIP (ws, ws')) :: io, res)
    | Oracle_final outcome => trace_prefix n (oracle, ffi_st) (f (inl outcome))
    end.
Proof.
  intros. unfold trace_prefix. rewrite !num_rec_SUC, itree_CASE_Ret, itree_CASE_Div, itree_CASE_Vis. repeat split.
Qed.

Lemma trace_prefix_0 oracle ffi_st t : trace_prefix 0 (oracle, ffi_st) t = ([], NONE).
Proof. reflexivity. Qed.
Lemma trace_prefix_Ret n oracle ffi_st r : trace_prefix (N.succ n) (oracle, ffi_st) (Ret r) = ([], SOME r).
Proof. unfold trace_prefix. rewrite num_rec_SUC, itree_CASE_Ret. reflexivity. Qed.
Lemma trace_prefix_Vis n oracle ffi_st s conf ws (f : ffi_outcome + list word8 -> tree) :
  trace_prefix (N.succ n) (oracle, ffi_st) (Vis (s, (conf, ws)) f) =
    match oracle s ffi_st conf ws with
    | Oracle_return ffi_st' ws' =>
        let '(io, res) := trace_prefix n (oracle, ffi_st') (f (inr ws')) in
        if negb (LENGTH ws =? LENGTH ws') then (io, res)
        else (IO_event s conf (ZIP (ws, ws')) :: io, res)
    | Oracle_final outcome => trace_prefix n (oracle, ffi_st) (f (inl outcome))
    end.
Proof. unfold trace_prefix. rewrite num_rec_SUC, itree_CASE_Vis. reflexivity. Qed.

(*! HOL "cakeml/semantics/alt_semantics/proofs/itree_semanticsPropsScript.sml" "trace_prefix_Div" *)
Theorem trace_prefix_Div : forall oracle ffi_st n, trace_prefix n (oracle, ffi_st) Div = ([], NONE).
Proof.
  intros oracle ffi_st n. destruct n as [|n] using N.peano_ind; [reflexivity|].
  unfold trace_prefix. rewrite num_rec_SUC, itree_CASE_Div. reflexivity.
Qed.

(*! HOL "cakeml/semantics/alt_semantics/proofs/itree_semanticsPropsScript.sml" "trace_prefix_prefix" *)
Theorem trace_prefix_prefix : forall n m oracle ffi_st t io res io' res',
  n <= m /\
  trace_prefix n (oracle, ffi_st) t = (io, res) /\
  trace_prefix m (oracle, ffi_st) t = (io', res') ->
  isPREFIX io io'.
Proof.
  intros n; induction n as [|n IH] using N.peano_ind; intros m oracle ffi_st t io res io' res' (L & H1 & H2).
  { injection H1 as <- <-. reflexivity. }
  destruct m as [|m _] using N.peano_ind; [lia|].
  destruct (itree_cases t) as [[x ->]|[->|([s [conf ws]] & g & ->)]].
  - rewrite trace_prefix_Ret in H1. injection H1 as <- <-. reflexivity.
  - rewrite trace_prefix_Div in H1. injection H1 as <- <-. reflexivity.
  - rewrite trace_prefix_Vis in H1, H2. destruct (oracle s ffi_st conf ws) as [st' ws'|o].
    + destruct (trace_prefix n _ _) as [i1 r1] eqn:E1. destruct (trace_prefix m _ _) as [i2 r2] eqn:E2.
      assert (P : isPREFIX i1 i2) by (eapply (IH m); split; [lia|]; split; eassumption).
      destruct (negb _); injection H1 as <- <-; injection H2 as <- <-; [exact P|].
      apply isPREFIX_append_iff in P as [l ->]. apply isPREFIX_append_iff. exists l. reflexivity.
    + eapply (IH m); split; [lia|]; split; eassumption.
Qed.

(*! HOL "cakeml/semantics/alt_semantics/proofs/itree_semanticsPropsScript.sml" "trace_prefix_SOME_mono" *)
Theorem trace_prefix_SOME_mono : forall m n oracle ffi_st t io res,
  trace_prefix n (oracle, ffi_st) t = (io, SOME res) /\ n <= m ->
  trace_prefix m (oracle, ffi_st) t = (io, SOME res).
Proof.
  intros m; induction m as [|m IH] using N.peano_ind; intros n oracle ffi_st t io res [H L].
  { replace n with 0 in H by lia. exact H. }
  destruct n as [|n _] using N.peano_ind; [discriminate H|].
  destruct (itree_cases t) as [[x ->]|[->|([s [conf ws]] & g & ->)]].
  - rewrite trace_prefix_Ret in H |- *. exact H.
  - rewrite trace_prefix_Div in H. discriminate H.
  - rewrite trace_prefix_Vis in H |- *. destruct (oracle s ffi_st conf ws) as [st' ws'|o].
    + destruct (trace_prefix n _ _) as [i1 r1] eqn:E1.
      assert (r1 = SOME res) as -> by (destruct (negb _); congruence).
      assert (L' : n <= m) by lia. rewrite (IH n _ _ _ _ _ (conj E1 L')). exact H.
    + apply (IH n). split; [exact H|lia].
Qed.

(** HOL's statement has an unused variable [res], whose type is free. *)
(*! HOL "cakeml/semantics/alt_semantics/proofs/itree_semanticsPropsScript.sml" "trace_prefix_NONE_mono" *)
Theorem trace_prefix_NONE_mono : forall {X} m n oracle ffi_st t io (res : X),
  trace_prefix m (oracle, ffi_st) t = (io, NONE) /\ n <= m ->
  exists io', isPREFIX io' io /\ trace_prefix n (oracle, ffi_st) t = (io', NONE).
Proof.
  intros X m n oracle ffi_st t io _ [H L]. destruct (trace_prefix n (oracle, ffi_st) t) as [io' res'] eqn:E.
  exists io'. split; [exact (trace_prefix_prefix _ _ _ _ _ _ _ _ _ (conj L (conj E H)))|].
  destruct res' as [r|]; [|reflexivity]. rewrite (trace_prefix_SOME_mono _ _ _ _ _ _ _ (conj E L)) in H. discriminate H.
Qed.

(*! HOL "cakeml/semantics/alt_semantics/proofs/itree_semanticsPropsScript.sml" "lprefix_chain_trace_prefix" *)
Theorem lprefix_chain_trace_prefix : forall a oracle ffi_st t,
  lprefix_chain (fun l => exists io, l = fromList (a ++ io) /\
                   exists n res, trace_prefix n (oracle, ffi_st) t = (io, res)).
Proof.
  intros a oracle ffi_st t l1 l2 [(i1 & -> & n1 & r1 & H1) (i2 & -> & n2 & r2 & H2)].
  rewrite !LPREFIX_fromList, !toList_fromList.
  assert (K : forall i j : list io_event, isPREFIX i j -> isPREFIX (a ++ i) (a ++ j)).
  { intros i j P. apply isPREFIX_append_iff in P as [l ->]. apply isPREFIX_append_iff. exists l. apply app_assoc. }
  destruct (N.le_ge_cases n1 n2) as [L|L]; [left|right]; apply K; eapply trace_prefix_prefix; eauto.
Qed.
End TracePrefix.
