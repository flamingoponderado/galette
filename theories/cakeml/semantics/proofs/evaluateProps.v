(** * CakeML [evaluateProps]: properties of the operational semantics (partial)

    Partial port of [cakeml/semantics/proofs/evaluatePropsScript.sml]: only
    [call_FFI_LENGTH], the FFI-step relation [call_FFI_rel] and the order
    [io_events_mono] on FFI states, used by the backend proofs
    ([lab_to_targetProof], [target_itreeEquiv]).  The theorems about the source semantics are
    not ported. *)

From Galette Require Import Base.
From Galette.HOL.src.list.src Require Import list.
From Galette.HOL.src.relation Require Import relation.
From Galette.cakeml.basis.pure Require Import mlstring.
From Galette.cakeml.semantics.ffi Require Import ffi.
Open Scope N_scope.

(*! HOL "cakeml/semantics/proofs/evaluatePropsScript.sml" "call_FFI_LENGTH" *)
Theorem call_FFI_LENGTH : forall {F} (st : ffi_state F) index conf x new_st new_bytes,
  call_FFI st index conf x = FFI_return new_st new_bytes ->
  LENGTH x = LENGTH new_bytes.
Proof.
  intros F st index conf x new_st new_bytes H; unfold call_FFI in H.
  destruct (negb _); [|injection H as _ <-; reflexivity].
  destruct (ffi_state_oracle st index _ conf x) as [f' b'|o]; [|discriminate H].
  destruct (LENGTH b' =? LENGTH x) eqn:E; [|discriminate H].
  injection H as _ <-. symmetry. apply N.eqb_eq, E.
Qed.

(*! HOL "cakeml/semantics/proofs/evaluatePropsScript.sml" "call_FFI_rel_def" *)
Definition call_FFI_rel {F} (s1 s2 : ffi_state F) : Prop :=
  exists n conf bytes t, call_FFI s1 n conf bytes = FFI_return s2 t.

Lemma isPREFIX_append_iff {A} `{EqDecision A} (l1 l2 : list A) : isPREFIX l1 l2 <-> exists l, l2 = l1 ++ l.
Proof.
  revert l2; induction l1 as [|x l1 IH]; intros l2.
  - split; [exists l2; reflexivity|reflexivity].
  - destruct l2 as [|y l2]; cbn.
    + split; [discriminate|intros [l K]; discriminate K].
    + unfold is_true. rewrite andb_true_iff, bool_decide_spec. split.
      * intros [-> K]. apply IH in K as [l ->]. eauto.
      * intros [l K]. injection K as -> ->. split; [reflexivity|]. apply IH. eauto.
Qed.

(*! HOL "cakeml/semantics/proofs/evaluatePropsScript.sml" "io_events_mono_def" *)
Definition io_events_mono {F} (s1 s2 : ffi_state F) : Prop :=
  isPREFIX (io_events s1) (io_events s2) /\
  (io_events s2 = io_events s1 -> s2 = s1).

(*! HOL "cakeml/semantics/proofs/evaluatePropsScript.sml" "io_events_mono_refl" *)
Theorem io_events_mono_refl : forall {F} (ffi : ffi_state F), io_events_mono ffi ffi.
Proof. intros. split; [apply isPREFIX_REFL|reflexivity]. Qed.

(*! HOL "cakeml/semantics/proofs/evaluatePropsScript.sml" "io_events_mono_trans" *)
Theorem io_events_mono_trans : forall {F} (ffi1 ffi2 ffi3 : ffi_state F),
  io_events_mono ffi1 ffi2 /\ io_events_mono ffi2 ffi3 -> io_events_mono ffi1 ffi3.
Proof.
  intros F f1 f2 f3 [[P1 E1] [P2 E2]]. apply isPREFIX_append_iff in P1 as [l1 P1], P2 as [l2 P2]. split.
  - apply isPREFIX_append_iff. exists (l1 ++ l2). rewrite P2, P1. symmetry. apply app_assoc.
  - intros K. rewrite P2, P1, <- app_assoc in K. rewrite <- (app_nil_r (io_events f1)) in K at 2.
    apply app_inv_head, app_eq_nil in K as [-> ->]. rewrite app_nil_r in P1, P2.
    rewrite (E2 P2). exact (E1 P1).
Qed.

(*! HOL "cakeml/semantics/proofs/evaluatePropsScript.sml" "io_events_mono_antisym" *)
Theorem io_events_mono_antisym : forall {F} (s1 s2 : ffi_state F),
  io_events_mono s1 s2 /\ io_events_mono s2 s1 -> s1 = s2.
Proof.
  intros F s1 s2 [[P1 E1] [P2 E2]]. apply isPREFIX_append_iff in P1 as [l1 P1], P2 as [l2 P2]. apply E2.
  rewrite P1, <- app_assoc in P2. rewrite <- (app_nil_r (io_events s1)) in P2 at 1.
  apply app_inv_head in P2. symmetry in P2. apply app_eq_nil in P2 as [-> _]. rewrite app_nil_r in P1. auto.
Qed.

(** One FFI call: it adds an event, or is the silent call [ExtCall ""]. *)
Lemma call_FFI_step {F} (s1 s2 : ffi_state F) n conf bytes l :
  call_FFI s1 n conf bytes = FFI_return s2 l ->
  (n = ExtCall (strlit []) /\ s2 = s1 /\ l = bytes) \/
  (n <> ExtCall (strlit []) /\ LENGTH l = LENGTH bytes /\
   exists st', ffi_state_oracle s1 n (ffi_state_ffi_state s1) conf bytes = Oracle_return st' l /\
     s2 = mk_ffi_state (ffi_state_oracle s1) st' (io_events s1 ++ [IO_event n conf (ZIP (bytes, l))])).
Proof.
  unfold call_FFI, bool_decide. destruct (decide _) as [K|K]; cbn.
  - intros H. injection H as <- <-. auto.
  - intros H. right. destruct (ffi_state_oracle s1 n _ conf bytes) as [st' l'|o]; [|discriminate H].
    destruct (N.eqb_spec (LENGTH l') (LENGTH bytes)) as [L|L]; [|discriminate H]. injection H as <- <-. eauto 7.
Qed.

Lemma call_FFI_io_events_mono {F} (s1 s2 : ffi_state F) n conf bytes l :
  call_FFI s1 n conf bytes = FFI_return s2 l -> io_events_mono s1 s2.
Proof.
  intros H. apply call_FFI_step in H as [(_ & -> & _)|(_ & _ & st' & _ & ->)]; [apply io_events_mono_refl|].
  split; cbn.
  - apply isPREFIX_append_iff. eauto.
  - intros K. rewrite <- (app_nil_r (io_events s1)) in K at 2. apply app_inv_head in K. discriminate K.
Qed.

(*! HOL "cakeml/semantics/proofs/evaluatePropsScript.sml" "call_FFI_rel_io_events_mono" *)
Theorem call_FFI_rel_io_events_mono : forall {F} (s1 s2 : ffi_state F),
  RTC call_FFI_rel s1 s2 -> io_events_mono s1 s2.
Proof.
  intros F s1 s2 H. induction H as [x|x y z (n & conf & bytes & l & H) _ IH]; [apply io_events_mono_refl|].
  apply (io_events_mono_trans x y z). split; [exact (call_FFI_io_events_mono _ _ _ _ _ _ H)|exact IH].
Qed.
