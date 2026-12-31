(** * CakeML [target_itreeEquiv]: the machine semantics in terms of trees

    Port of [cakeml/compiler/backend/semantics/target_itreeEquivScript.sml].
    The main theorem is [itree_machine_semantics]: playing the interaction
    tree of the machine code against an FFI oracle ([trace_prefix]) gives
    exactly the behaviours of [targetSem.machine_sem].

    - [evaluate'] is [targetSem.evaluate] which also returns the final
      configuration, as [(res, (mc, (ms, ffi)))]; it iterates [mstep] and
      HOL's defining equation is [evaluate'_def].
    - HOL relates [eval_to'], [evaluate'] and [trace_prefix] by one induction
      for each kind of result.  Here [eval_to'_reach] says that a run that
      ends does so by one [mstep] after a silent run, and
      [trace_prefix_evaluate'] / [evaluate'_trace_prefix] (untagged) relate
      traces and runs for all results at once ([machine_of] translates the
      results); HOL's theorems are corollaries.
    - Both [targetSem] and [target_itreeSem] have a constructor [Error];
      [Error] here is the tree's, [targetSem.Error] the machine's.
    - HOL's local overload [mk_ffi] is a definition. *)

From Galette Require Import Base.
From Galette.HOL.src.num.theories Require Import arithmetic.
From Galette.HOL.src.n_bit Require Import words alignment byte.
From Galette.HOL.src.list.src Require Import list.
From Galette.HOL.src.list.src.list Require Import list_to_set.
From Galette.HOL.src.coretypes Require Import option pair.
From Galette.HOL.src.pred_set.src Require Import pred_set.
From Galette.HOL.src.finite_maps Require Import alist.
From Galette.HOL.src.coalgebras Require Import llist.
From Galette.cakeml.basis.pure Require Import mlstring.
From Galette.cakeml.misc Require Import misc.
From Galette.cakeml.semantics.ffi Require Import ffi.
From Galette.cakeml.compiler.encoders.asm Require Import asm asmProps.
From Galette.cakeml.compiler.backend.semantics Require Import targetSem.
From Galette.HOL.src.relation Require Import relation.
From Galette.HOL.examples.pl_semantics.lprefix_lub Require Import lprefix_lub.
From Galette.cakeml.compiler.backend.semantics Require Import targetProps target_itreeSem target_itreeProps.
From Galette.cakeml.semantics.proofs Require Import evaluateProps.
From Galette.cakeml.semantics.alt_semantics.proofs Require Import itree_semanticsProps.
(* after [asm], which has its own [Div] *)
From Galette.HOL.src.coalgebras Require Import itree.
Open Scope N_scope.

(** ** [halt_rel] *)

(*! HOL "cakeml/compiler/backend/semantics/target_itreeEquivScript.sml" "halt_rel_def" *)
Definition halt_rel (r : result) (h : outcome) : Prop :=
  match r with
  | Termination => h = Success
  | OutOfMemory => h = Resource_limit_hit
  | _ => False
  end.

(*! HOL "cakeml/compiler/backend/semantics/target_itreeEquivScript.sml" "halt_rel_alt_def" *)
Theorem halt_rel_alt_def : forall h f,
  (halt_rel h Success <-> h = Termination) /\
  (halt_rel h Resource_limit_hit <-> h = OutOfMemory) /\
  (halt_rel h (FFI_outcome f) <-> False).
Proof. intros h f. destruct h; cbn; repeat split; intros H; try discriminate H; try contradiction; reflexivity. Qed.

(*! HOL "cakeml/compiler/backend/semantics/target_itreeEquivScript.sml" "halt_rel_imps" *)
Theorem halt_rel_imps : forall r h, halt_rel r h -> r <> Error /\ (forall p out, r <> FinalFFI p out).
Proof. intros r h H. destruct r; cbn in H; try contradiction; split; discriminate. Qed.

(** The machine's result for each result of a tree; [NONE] is a trace that
    has not ended. *)
Definition machine_of (o : option result) : machine_result :=
  match o with
  | NONE => TimeOut
  | SOME Termination => Halt Success
  | SOME OutOfMemory => Halt Resource_limit_hit
  | SOME Error => targetSem.Error
  | SOME (FinalFFI (s, (conf, ws)) out) => Halt (FFI_outcome (Final_event s conf ws out))
  end.

Lemma machine_of_11 o o' : machine_of o = machine_of o' -> o = o'.
Proof.
  destruct o as [[| | |[s [c w]] f]|], o' as [[| | |[s' [c' w']] f']|]; cbn; intros H; try discriminate H;
    try reflexivity. injection H as -> -> -> ->. reflexivity.
Qed.

Lemma machine_of_halt_rel r h : halt_rel r h -> machine_of (SOME r) = Halt h.
Proof. destruct r; cbn; intros H; try contradiction; subst h; reflexivity. Qed.

Section Equiv.
Context {a : N} {B C ffi_t : Type}.
Implicit Types (mc : machine_config a B C) (ms : B) (ffi : ffi_state ffi_t).

(** ** [evaluate'] *)

Local Abbreviation result' :=
  (machine_result * (machine_config a B C * (B * ffi_state ffi_t)))%type.

Definition evaluate' mc ffi (k : N) ms : result' :=
  num_rec (fun mc ffi ms => (TimeOut, (mc, (ms, ffi))))
    (fun _ rec mc ffi ms =>
       match mstep mc ms with
       | Stop r mc' => (machine_of (SOME r), (mc', (ms, ffi)))
       | Run mc' ms' => rec mc' ffi ms'
       | Call s conf ws n =>
           match call_FFI ffi s conf ws with
           | FFI_final outcome => (Halt (FFI_outcome outcome), (mc, (ms, ffi)))
           | FFI_return new_ffi new_bytes =>
               let '(mc', ms') := ffi_cont mc ms n new_bytes in rec mc' new_ffi ms'
           end
       end) k mc ffi ms.

Lemma evaluate'_SUC k mc ffi ms :
  evaluate' mc ffi (N.succ k) ms =
  match mstep mc ms with
  | Stop r mc' => (machine_of (SOME r), (mc', (ms, ffi)))
  | Run mc' ms' => evaluate' mc' ffi k ms'
  | Call s conf ws n =>
      match call_FFI ffi s conf ws with
      | FFI_final outcome => (Halt (FFI_outcome outcome), (mc, (ms, ffi)))
      | FFI_return new_ffi new_bytes =>
          let '(mc', ms') := ffi_cont mc ms n new_bytes in evaluate' mc' new_ffi k ms'
      end
  end.
Proof. unfold evaluate'. rewrite num_rec_SUC. reflexivity. Qed.

Lemma call_FFI_silent ffi conf ws : call_FFI ffi (ExtCall (strlit [])) conf ws = FFI_return ffi ws.
Proof. unfold call_FFI, bool_decide. destruct (decide _) as [_|K]; [reflexivity|destruct (K eq_refl)]. Qed.

(*! HOL "cakeml/compiler/backend/semantics/target_itreeEquivScript.sml" "evaluate'_def" *)
Theorem evaluate'_def : forall mc ffi k ms,
  evaluate' mc ffi k ms =
  if k =? 0 then (TimeOut, (mc, (ms, ffi)))
  else
    if classical_dec (get_pc mc.(target) ms IN (mc.(prog_addresses) DIFF (set mc.(ffi_entry_pcs)))) then
      if classical_dec (encoded_bytes_in_mem
          (config mc.(target)) (get_pc mc.(target) ms)
          (get_byte mc.(target) ms) mc.(prog_addresses)) then
        let ms1 := next mc.(target) ms in
        let '(ms2, new_oracle) := apply_oracle mc.(next_interfer) ms1 in
        let mc := set_next_interfer new_oracle mc in
          if classical_dec (EVERY (state_ok mc.(target)) [ms; ms1; ms2] /\
             (forall x, x NOTIN mc.(prog_addresses) ->
                 get_byte mc.(target) ms1 x =
                 get_byte mc.(target) ms x))
          then
            evaluate' mc ffi (k - 1) ms2
          else
            (targetSem.Error, (mc, (ms, ffi)))
      else (targetSem.Error, (mc, (ms, ffi)))
    else if decide (get_pc mc.(target) ms = mc.(halt_pc)) then
      (if decide (get_reg mc.(target) ms mc.(ptr_reg) = n2w 0)
       then Halt Success else Halt Resource_limit_hit, (mc, (ms, ffi)))
    else if decide (get_pc mc.(target) ms = mc.(ccache_pc)) then
      let '(ms1, new_oracle) :=
        apply_oracle mc.(ccache_interfer)
          (get_reg mc.(target) ms mc.(ptr_reg),
           (get_reg mc.(target) ms mc.(len_reg),
            ms)) in
      let mc := set_ccache_interfer new_oracle mc in
        evaluate' mc ffi (k - 1) ms1
    else
      match find_index (get_pc mc.(target) ms) mc.(ffi_entry_pcs) 0 with
      | NONE => (targetSem.Error, (mc, (ms, ffi)))
      | SOME ffi_index =>
          match EL ffi_index mc.(ffi_names) with
          | SharedMem op =>
              match ALOOKUP mc.(mmio_info) ffi_index with
              | NONE => (targetSem.Error, (mc, (ms, ffi)))
              | SOME (nb, (a0, (reg, pc'))) =>
              match op with
              | MappedRead =>
                  match a0 with
                  | Addr r off =>
                      let ad := (get_reg mc.(target) ms r + off)%w in
                        if classical_dec ((if decide (nb = n2w 0)
                             then (w2n ad MOD (dimindex a DIV 8)) = 0 else True) /\
                            ad IN mc.(shared_addresses) /\
                            is_valid_mapped_read (get_pc mc.(target) ms) nb a0 reg pc'
                                                 mc.(target) ms mc.(prog_addresses))
                        then
                          match call_FFI ffi (EL ffi_index mc.(ffi_names)) [nb]
                                  (word_to_bytes ad false) with
                          | FFI_final outcome => (Halt (FFI_outcome outcome), (mc, (ms, ffi)))
                          | FFI_return new_ffi new_bytes =>
                              let '(ms1, new_oracle) := apply_oracle mc.(ffi_interfer) (ffi_index, (new_bytes, ms)) in
                              let mc := set_ffi_interfer new_oracle mc in
                                evaluate' mc new_ffi (k - 1) ms1
                          end
                        else (targetSem.Error, (mc, (ms, ffi)))
                  end
              | MappedWrite =>
                  match a0 with
                  | Addr r off =>
                      let ad := (get_reg mc.(target) ms r + off)%w in
                        if classical_dec ((if decide (nb = n2w 0)
                             then (w2n ad MOD (dimindex a DIV 8)) = 0 else True) /\
                            ad IN mc.(shared_addresses) /\
                            is_valid_mapped_write (get_pc mc.(target) ms) nb a0 reg pc'
                                                 mc.(target) ms mc.(prog_addresses))
                        then
                          match call_FFI ffi (EL ffi_index mc.(ffi_names)) [nb]
                                  ((let w := get_reg mc.(target) ms reg in if decide (nb = n2w 0) then word_to_bytes w false else word_to_bytes_aux (w2n nb) w false) ++ word_to_bytes ad false) with
                          | FFI_final outcome => (Halt (FFI_outcome outcome), (mc, (ms, ffi)))
                          | FFI_return new_ffi new_bytes =>
                              let '(ms1, new_oracle) := apply_oracle mc.(ffi_interfer) (ffi_index, (new_bytes, ms)) in
                              let mc := set_ffi_interfer new_oracle mc in
                                evaluate' mc new_ffi (k - 1) ms1
                          end
                        else (targetSem.Error, (mc, (ms, ffi)))
                  end
              end
              end
          | ExtCall _ =>
              match ALOOKUP mc.(mmio_info) ffi_index with
              | SOME _ => (targetSem.Error, (mc, (ms, ffi)))
              | NONE =>
                  match read_ffi_bytearrays mc ms with
                  | (SOME bytes, SOME bytes2) =>
                      match call_FFI ffi (EL ffi_index mc.(ffi_names)) bytes
                                  bytes2 with
                          | FFI_final outcome => (Halt (FFI_outcome outcome), (mc, (ms, ffi)))
                          | FFI_return new_ffi new_bytes =>
                              let '(ms1, new_oracle) := apply_oracle mc.(ffi_interfer) (ffi_index, (new_bytes, ms)) in
                              let mc := set_ffi_interfer new_oracle mc in
                                evaluate' mc new_ffi (k - 1) ms1
                          end
                  | _ => (targetSem.Error, (mc, (ms, ffi)))
                  end
              end
          end
      end.
Proof.
  intros mc ffi k ms. destruct k as [|k _] using N.peano_ind; [reflexivity|].
  rewrite evaluate'_SUC, (proj2 (N.eqb_neq (N.succ k) 0)) by lia.
  replace (N.succ k - 1) with k by lia. unfold mstep, apply_oracle, ffi_cont.
  split_all; try reflexivity; try congruence.
  all: repeat match goal with
         | E : ?s = ExtCall (strlit []), H : call_FFI _ ?s _ _ = _ |- _ =>
             rewrite E, call_FFI_silent in H; try discriminate H; injection H as <- <-
         end; congruence.
Qed.

(*! HOL "cakeml/compiler/backend/semantics/target_itreeEquivScript.sml" "evaluate'_0" *)
Theorem evaluate'_0 : forall mc ffi ms, evaluate' mc ffi 0 ms = (TimeOut, (mc, (ms, ffi))).
Proof. reflexivity. Qed.

(** [targetSem.evaluate] by [mstep]. *)
Lemma evaluate_SUC k mc ffi ms :
  evaluate mc ffi (N.succ k) ms =
  match mstep mc ms with
  | Stop r mc' => (machine_of (SOME r), (ms, ffi))
  | Run mc' ms' => evaluate mc' ffi k ms'
  | Call s conf ws n =>
      match call_FFI ffi s conf ws with
      | FFI_final outcome => (Halt (FFI_outcome outcome), (ms, ffi))
      | FFI_return new_ffi new_bytes =>
          let '(mc', ms') := ffi_cont mc ms n new_bytes in evaluate mc' new_ffi k ms'
      end
  end.
Proof.
  rewrite evaluate_eqn, (proj2 (N.eqb_neq (N.succ k) 0)) by lia.
  replace (N.succ k - 1) with k by lia. unfold evaluate_body, mstep, apply_oracle, ffi_cont.
  split_all; try reflexivity; try congruence.
  all: repeat match goal with
         | E : ?s = ExtCall (strlit []), H : call_FFI _ ?s _ _ = _ |- _ =>
             rewrite E, call_FFI_silent in H; try discriminate H; injection H as <- <-
         end; congruence.
Qed.

(*! HOL "cakeml/compiler/backend/semantics/target_itreeEquivScript.sml" "evaluate_evaluate'" *)
Theorem evaluate_evaluate' : forall mc ffi k ms,
  evaluate mc ffi k ms = (fun '(x, (_, (y, z))) => (x, (y, z))) (evaluate' mc ffi k ms).
Proof.
  intros mc ffi k; revert mc ffi. induction k as [|k IH] using N.peano_ind; intros mc ffi ms; [reflexivity|].
  rewrite evaluate_SUC, evaluate'_SUC. destruct (mstep mc ms) as [r mc'|mc' ms'|s conf ws n]; [reflexivity|apply IH|].
  destruct (call_FFI ffi s conf ws) as [ffi' l|o]; [apply IH|reflexivity].
Qed.

(*! HOL "cakeml/compiler/backend/semantics/target_itreeEquivScript.sml" "evaluate'_add_alt" *)
Theorem evaluate'_add_alt : forall mc ffi ms a b,
  evaluate' mc ffi (a + b) ms =
  match evaluate' mc ffi a ms with
  | (TimeOut, (mc', (ms', ffi'))) => evaluate' mc' ffi' b ms'
  | res => res
  end.
Proof.
  intros mc ffi ms i j; revert mc ffi ms. induction i as [|i IH] using N.peano_ind; intros mc ffi ms; [reflexivity|].
  rewrite N.add_succ_l, !evaluate'_SUC. destruct (mstep mc ms) as [r mc'|mc' ms'|s conf ws n]; [|apply IH|].
  - destruct r as [| | |[s [conf ws]] f]; reflexivity.
  - destruct (call_FFI ffi s conf ws) as [ffi' l|o]; [apply IH|reflexivity].
Qed.

(*! HOL "cakeml/compiler/backend/semantics/target_itreeEquivScript.sml" "evaluate'_add" *)
Theorem evaluate'_add : forall mc ffi ms a b,
  evaluate' mc ffi (a + b) ms =
  match evaluate' mc ffi b ms with
  | (TimeOut, (mc', (ms', ffi'))) => evaluate' mc' ffi' a ms'
  | res => res
  end.
Proof. intros mc ffi ms i j. rewrite N.add_comm. apply evaluate'_add_alt. Qed.

(*! HOL "cakeml/compiler/backend/semantics/target_itreeEquivScript.sml" "evaluate'_step" *)
Theorem evaluate'_step : forall mc ffi ms n,
  evaluate' mc ffi 0 ms = (TimeOut, (mc, (ms, ffi))) /\
  evaluate' mc ffi (N.succ n) ms =
  match evaluate' mc ffi 1 ms with
  | (TimeOut, (mc', (ms', ffi'))) => evaluate' mc' ffi' n ms'
  | res => res
  end.
Proof. intros. split; [reflexivity|]. rewrite <- N.add_1_l. apply evaluate'_add_alt. Qed.

(*! HOL "cakeml/compiler/backend/semantics/target_itreeEquivScript.sml" "evaluate'_step_alt" *)
Theorem evaluate'_step_alt : forall mc ffi ms n,
  evaluate' mc ffi 0 ms = (TimeOut, (mc, (ms, ffi))) /\
  evaluate' mc ffi (N.succ n) ms =
  match evaluate' mc ffi n ms with
  | (TimeOut, (mc', (ms', ffi'))) => evaluate' mc' ffi' 1 ms'
  | res => res
  end.
Proof. intros. split; [reflexivity|]. rewrite <- N.add_1_r. apply evaluate'_add_alt. Qed.

(*! HOL "cakeml/compiler/backend/semantics/target_itreeEquivScript.sml" "evaluate'_io_events_mono" *)
Theorem evaluate'_io_events_mono : forall mc ffi k ms res mc' ms' ffi',
  evaluate' mc ffi k ms = (res, (mc', (ms', ffi'))) -> io_events_mono ffi ffi'.
Proof.
  intros mc ffi k; revert mc ffi. induction k as [|k IH] using N.peano_ind; intros mc ffi ms res mc' ms' ffi' H.
  { injection H as _ _ _ <-. apply io_events_mono_refl. }
  rewrite evaluate'_SUC in H. destruct (mstep mc ms) as [r mc1|mc1 ms1|s conf ws n].
  - injection H as _ _ _ <-. apply io_events_mono_refl.
  - exact (IH _ _ _ _ _ _ _ H).
  - destruct (call_FFI ffi s conf ws) as [ffi1 l|o] eqn:E.
    + apply (io_events_mono_trans ffi ffi1 ffi').
      split; [exact (call_FFI_io_events_mono _ _ _ _ _ _ E)|exact (IH _ _ _ _ _ _ _ H)].
    + injection H as _ _ _ <-. apply io_events_mono_refl.
Qed.

(*! HOL "cakeml/compiler/backend/semantics/target_itreeEquivScript.sml" "evaluate'_add_clock" *)
Theorem evaluate'_add_clock : forall mc ffi k ms res,
  evaluate' mc ffi k ms = res /\ FST res <> TimeOut ->
  forall k', k <= k' -> evaluate' mc ffi k' ms = res.
Proof.
  intros mc ffi k ms res (H & N0) k' L. replace k' with (k + (k' - k)) by lia. rewrite evaluate'_add_alt, H.
  destruct res as [[o| |] [mc' [ms' ffi']]]; [reflexivity|reflexivity|destruct (N0 eq_refl)].
Qed.

(*! HOL "cakeml/compiler/backend/semantics/target_itreeEquivScript.sml" "evaluate'_agree" *)
Theorem evaluate'_agree : forall mc ffi k1 k2 ms res1 res2,
  evaluate' mc ffi k1 ms = res1 /\
  evaluate' mc ffi k2 ms = res2 /\
  FST res1 <> TimeOut /\ FST res2 <> TimeOut -> res1 = res2.
Proof.
  intros mc ffi k1 k2 ms res1 res2 (H1 & H2 & N1 & N2). destruct (N.le_ge_cases k1 k2) as [L|L].
  - rewrite <- H2. symmetry. exact (evaluate'_add_clock _ _ _ _ _ (conj H1 N1) _ L).
  - rewrite <- H1. exact (evaluate'_add_clock _ _ _ _ _ (conj H2 N2) _ L).
Qed.

(*! HOL "cakeml/compiler/backend/semantics/target_itreeEquivScript.sml" "evaluate'_remove_clock" *)
Theorem evaluate'_remove_clock : forall mc ffi k ms res k',
  evaluate' mc ffi k ms = res /\ FST res = TimeOut /\ k' <= k ->
  FST (evaluate' mc ffi k' ms) = TimeOut.
Proof.
  intros mc ffi k ms res k' (H & D & L). apply NNPP. intros N0. apply N0.
  rewrite <- (evaluate'_add_clock mc ffi k' ms (evaluate' mc ffi k' ms) (conj eq_refl N0) k L), H. exact D.
Qed.

(*! HOL "cakeml/compiler/backend/semantics/target_itreeEquivScript.sml" "evaluate'_min" *)
Theorem evaluate'_min : forall k mc ffi ms res,
  evaluate' mc ffi k ms = res /\ FST res <> TimeOut ->
  exists k', k' <= k /\ evaluate' mc ffi k' ms = res /\
    forall m, m < k' -> exists mc' ms' ffi', evaluate' mc ffi m ms = (TimeOut, (mc', (ms', ffi'))).
Proof.
  intros k mc ffi ms res; induction k as [|k IH] using N.peano_ind; intros [H N0].
  { subst res. destruct (N0 eq_refl). }
  destruct (classic (FST (evaluate' mc ffi k ms) = TimeOut)) as [D|D].
  - exists (N.succ k). split; [lia|]. split; [exact H|]. intros m L.
    assert (Dm : FST (evaluate' mc ffi m ms) = TimeOut).
    { apply (evaluate'_remove_clock mc ffi k ms (evaluate' mc ffi k ms) m).
      split; [reflexivity|]. split; [exact D|lia]. }
    destruct (evaluate' mc ffi m ms) as [x [mc' [ms' ffi']]]. cbn in Dm. subst x. eauto.
  - assert (E : evaluate' mc ffi (N.succ k) ms = evaluate' mc ffi k ms).
    { apply (evaluate'_add_clock mc ffi k); [split; [reflexivity|exact D]|lia]. }
    rewrite E in H. destruct (IH (conj H N0)) as (k' & L & K). exists k'. split; [lia|exact K].
Qed.

(** ** One FFI step *)

(** A call that returns changes the FFI state, except the silent one. *)
Lemma call_FFI_return_neq ffi s conf ws ffi' l :
  s <> ExtCall (strlit []) -> call_FFI ffi s conf ws = FFI_return ffi' l -> ffi' <> ffi.
Proof.
  intros Hs H K. apply call_FFI_step in H as [(E & _)|(_ & _ & st & _ & E)]; [exact (Hs E)|].
  rewrite K in E. apply (f_equal io_events) in E. rewrite <- (app_nil_r (io_events ffi)) in E at 1.
  apply app_inv_head in E. discriminate E.
Qed.

Lemma mstep_Call_name mc ms s conf ws n : mstep mc ms = Call s conf ws n -> s <> ExtCall (strlit []).
Proof. intros H. apply mstep_Call in H. tauto. Qed.

(** [mstep_Call] in the form of the two theorems below. *)
Lemma mstep_Call_EL mc ms ws1 ws2 n :
  mstep mc ms = Call (EL n mc.(ffi_names)) ws1 ws2 n <->
    get_pc mc.(target) ms NOTIN (mc.(prog_addresses) DIFF set mc.(ffi_entry_pcs)) /\
    get_pc mc.(target) ms <> mc.(halt_pc) /\
    get_pc mc.(target) ms <> mc.(ccache_pc) /\
    find_index (get_pc mc.(target) ms) mc.(ffi_entry_pcs) 0 = SOME n /\
      ((EL n mc.(ffi_names) = SharedMem MappedRead /\
        exists nb ad r off reg pc',
          ALOOKUP mc.(mmio_info) n = SOME (nb, (Addr r off, (reg, pc'))) /\
          ad = (get_reg mc.(target) ms r + off)%w /\
          (if decide (nb = n2w 0) then (w2n ad MOD (dimindex a DIV 8)) = 0 else True) /\
          ad IN mc.(shared_addresses) /\
          is_valid_mapped_read (get_pc mc.(target) ms) nb (Addr r off) reg
            pc' mc.(target) ms mc.(prog_addresses) /\
          ws1 = [nb] /\
          ws2 = word_to_bytes ad false) \/
       (EL n mc.(ffi_names) = SharedMem MappedWrite /\
        exists nb ad r off reg pc',
          ALOOKUP mc.(mmio_info) n = SOME (nb, (Addr r off, (reg, pc'))) /\
          ad = (get_reg mc.(target) ms r + off)%w /\
          (if decide (nb = n2w 0) then (w2n ad MOD (dimindex a DIV 8)) = 0 else True) /\
          ad IN mc.(shared_addresses) /\
          is_valid_mapped_write (get_pc mc.(target) ms) nb (Addr r off) reg
            pc' mc.(target) ms mc.(prog_addresses) /\
          ws1 = [nb] /\
          ws2 = (let w := get_reg mc.(target) ms reg in
                 if decide (nb = n2w 0) then word_to_bytes w false
                 else word_to_bytes_aux (w2n nb) w false) ++
                word_to_bytes ad false) \/
       ((exists s, EL n mc.(ffi_names) = ExtCall s /\ s <> strlit []) /\
        ALOOKUP mc.(mmio_info) n = NONE /\
        read_ffi_bytearrays mc ms = (SOME ws1, SOME ws2))).
Proof.
  rewrite mstep_Call. split.
  - intros (K1 & K2 & K3 & Ei & D & Hs & _). do 4 (split; [assumption|]).
    destruct D as [D|[D|(t & E & D)]]; [left; exact D|right; left; exact D|right; right].
    split; [|exact D]. exists t. split; [exact E|]. intros ->. exact (Hs E).
  - intros (K1 & K2 & K3 & Ei & D). do 4 (split; [assumption|]).
    destruct D as [D|[D|((t & E & Ht) & D)]].
    + split; [left; exact D|]. split; [rewrite (proj1 D); discriminate|reflexivity].
    + split; [right; left; exact D|]. split; [rewrite (proj1 D); discriminate|reflexivity].
    + split; [right; right; exists t; split; [exact E|exact D]|]. split; [|reflexivity].
      rewrite E. intros K. injection K as K. exact (Ht K).
Qed.

Lemma mstep_Call_EL_name mc ms s conf ws n : mstep mc ms = Call s conf ws n -> s = EL n mc.(ffi_names).
Proof. intros H. apply mstep_Call in H. tauto. Qed.

(*! HOL "cakeml/compiler/backend/semantics/target_itreeEquivScript.sml" "evaluate'_1_ffi_unchanged" *)
Theorem evaluate'_1_ffi_unchanged : forall mc ffi ms res mc' ms' ffi',
  evaluate' mc ffi 1 ms = (res, (mc', (ms', ffi'))) /\ res <> TimeOut -> ffi = ffi'.
Proof.
  intros mc ffi ms res mc' ms' ffi' [H N0]. change 1 with (N.succ 0) in H. rewrite evaluate'_SUC in H.
  destruct (mstep mc ms) as [r mc1|mc1 ms1|s conf ws n]; [congruence|injection H as <- _ _ _; destruct (N0 eq_refl)|].
  destruct (call_FFI ffi s conf ws) as [ffi1 l|o]; [injection H as <- _ _ _; destruct (N0 eq_refl)|congruence].
Qed.

(*! HOL "cakeml/compiler/backend/semantics/target_itreeEquivScript.sml" "evaluate'_1_ffi_changed" *)
Theorem evaluate'_1_ffi_changed : forall mc ffi ms res mc' ms' ffi',
  evaluate' mc ffi 1 ms = (res, (mc', (ms', ffi'))) /\ ffi' <> ffi <->
    res = TimeOut /\
    get_pc mc.(target) ms NOTIN (mc.(prog_addresses) DIFF set mc.(ffi_entry_pcs)) /\
    get_pc mc.(target) ms <> mc.(halt_pc) /\
    get_pc mc.(target) ms <> mc.(ccache_pc) /\
    mc' = set_ffi_interfer (shift_seq 1 mc.(ffi_interfer)) mc /\
    exists n ws1 ws2 l,
      find_index (get_pc mc.(target) ms) mc.(ffi_entry_pcs) 0 = SOME n /\
      ((EL n mc.(ffi_names) = SharedMem MappedRead /\
        exists nb ad r off reg pc',
          ALOOKUP mc.(mmio_info) n = SOME (nb, (Addr r off, (reg, pc'))) /\
          ad = (get_reg mc.(target) ms r + off)%w /\
          (if decide (nb = n2w 0) then (w2n ad MOD (dimindex a DIV 8)) = 0 else True) /\
          ad IN mc.(shared_addresses) /\
          is_valid_mapped_read (get_pc mc.(target) ms) nb (Addr r off) reg
            pc' mc.(target) ms mc.(prog_addresses) /\
          ws1 = [nb] /\
          ws2 = word_to_bytes ad false) \/
       (EL n mc.(ffi_names) = SharedMem MappedWrite /\
        exists nb ad r off reg pc',
          ALOOKUP mc.(mmio_info) n = SOME (nb, (Addr r off, (reg, pc'))) /\
          ad = (get_reg mc.(target) ms r + off)%w /\
          (if decide (nb = n2w 0) then (w2n ad MOD (dimindex a DIV 8)) = 0 else True) /\
          ad IN mc.(shared_addresses) /\
          is_valid_mapped_write (get_pc mc.(target) ms) nb (Addr r off) reg
            pc' mc.(target) ms mc.(prog_addresses) /\
          ws1 = [nb] /\
          ws2 = (let w := get_reg mc.(target) ms reg in
                 if decide (nb = n2w 0) then word_to_bytes w false
                 else word_to_bytes_aux (w2n nb) w false) ++
                word_to_bytes ad false) \/
       ((exists s, EL n mc.(ffi_names) = ExtCall s /\ s <> strlit []) /\
        ALOOKUP mc.(mmio_info) n = NONE /\
        read_ffi_bytearrays mc ms = (SOME ws1, SOME ws2))) /\
      call_FFI ffi (EL n mc.(ffi_names)) ws1 ws2 = FFI_return ffi' l /\
      ms' = mc.(ffi_interfer) 0 (n, (l, ms)).
Proof.
  intros mc ffi ms res mc' ms' ffi'. change 1 with (N.succ 0) at 1. rewrite evaluate'_SUC. split.
  - intros [H N0]. destruct (mstep mc ms) as [r mc1|mc1 ms1|s conf ws n] eqn:E;
      [injection H as _ _ _ K; destruct (N0 (eq_sym K))|injection H as _ _ _ K; destruct (N0 (eq_sym K))|].
    destruct (call_FFI ffi s conf ws) as [ffi1 l|o] eqn:Ec; [|injection H as _ _ _ K; destruct (N0 (eq_sym K))].
    injection H as <- <- <- <-. pose proof (mstep_Call_EL_name _ _ _ _ _ _ E) as ->.
    apply mstep_Call_EL in E as (K1 & K2 & K3 & Ei & D). split; [reflexivity|].
    do 3 (split; [assumption|]). split; [reflexivity|]. exists n, conf, ws, l.
    split; [exact Ei|]. split; [exact D|]. split; [exact Ec|reflexivity].
  - intros (-> & K1 & K2 & K3 & -> & n & ws1 & ws2 & l & Ei & D & Ec & ->).
    pose proof (proj2 (mstep_Call_EL mc ms ws1 ws2 n) (conj K1 (conj K2 (conj K3 (conj Ei D))))) as E.
    rewrite E, Ec. split; [reflexivity|].
    exact (call_FFI_return_neq _ _ _ _ _ _ (mstep_Call_name _ _ _ _ _ _ E) Ec).
Qed.

(** HOL's [l] occurs in no conjunct, so its type is free. *)
(*! HOL "cakeml/compiler/backend/semantics/target_itreeEquivScript.sml" "evaluate'_1_ffi_failed" *)
Theorem evaluate'_1_ffi_failed : forall {L} `{Inhabited L} mc ffi ms outcome mc' ms' ffi',
  evaluate' mc ffi 1 ms = (Halt (FFI_outcome outcome), (mc', (ms', ffi'))) <->
    get_pc mc.(target) ms NOTIN (mc.(prog_addresses) DIFF set mc.(ffi_entry_pcs)) /\
    get_pc mc.(target) ms <> mc.(halt_pc) /\
    get_pc mc.(target) ms <> mc.(ccache_pc) /\
    ms = ms' /\ mc = mc' /\ ffi = ffi' /\
    exists n ws1 ws2 (l : L),
      find_index (get_pc mc.(target) ms) mc.(ffi_entry_pcs) 0 = SOME n /\
      ((EL n mc.(ffi_names) = SharedMem MappedRead /\
        exists nb ad r off reg pc',
          ALOOKUP mc.(mmio_info) n = SOME (nb, (Addr r off, (reg, pc'))) /\
          ad = (get_reg mc.(target) ms r + off)%w /\
          (if decide (nb = n2w 0) then (w2n ad MOD (dimindex a DIV 8)) = 0 else True) /\
          ad IN mc.(shared_addresses) /\
          is_valid_mapped_read (get_pc mc.(target) ms) nb (Addr r off) reg
            pc' mc.(target) ms mc.(prog_addresses) /\
          ws1 = [nb] /\
          ws2 = word_to_bytes ad false) \/
       (EL n mc.(ffi_names) = SharedMem MappedWrite /\
        exists nb ad r off reg pc',
          ALOOKUP mc.(mmio_info) n = SOME (nb, (Addr r off, (reg, pc'))) /\
          ad = (get_reg mc.(target) ms r + off)%w /\
          (if decide (nb = n2w 0) then (w2n ad MOD (dimindex a DIV 8)) = 0 else True) /\
          ad IN mc.(shared_addresses) /\
          is_valid_mapped_write (get_pc mc.(target) ms) nb (Addr r off) reg
            pc' mc.(target) ms mc.(prog_addresses) /\
          ws1 = [nb] /\
          ws2 = (let w := get_reg mc.(target) ms reg in
                 if decide (nb = n2w 0) then word_to_bytes w false
                 else word_to_bytes_aux (w2n nb) w false) ++
                word_to_bytes ad false) \/
       ((exists s, EL n mc.(ffi_names) = ExtCall s /\ s <> strlit []) /\
        ALOOKUP mc.(mmio_info) n = NONE /\
        read_ffi_bytearrays mc ms = (SOME ws1, SOME ws2))) /\
      call_FFI ffi (EL n mc.(ffi_names)) ws1 ws2 = FFI_final outcome.
Proof.
  intros L HL mc ffi ms outcome mc' ms' ffi'. change 1 with (N.succ 0). rewrite evaluate'_SUC. split.
  - intros H. destruct (mstep mc ms) as [r mc1|mc1 ms1|s conf ws n] eqn:E; [|discriminate H|].
    + pose proof (mstep_Stop _ _ _ _ E) as K.
      destruct r as [| | |p f]; try discriminate H. destruct (K _ _ eq_refl).
    + destruct (call_FFI ffi s conf ws) as [ffi1 l|o] eqn:Ec; [discriminate H|].
      injection H as <- <- <- <-. pose proof (mstep_Call_EL_name _ _ _ _ _ _ E) as ->.
      apply mstep_Call_EL in E as (K1 & K2 & K3 & Ei & D).
      do 3 (split; [assumption|]). do 3 (split; [reflexivity|]). exists n, conf, ws, (inhabitant L).
      split; [exact Ei|]. split; [exact D|exact Ec].
  - intros (K1 & K2 & K3 & <- & <- & <- & n & ws1 & ws2 & l & Ei & D & Ec).
    rewrite (proj2 (mstep_Call_EL mc ms ws1 ws2 n) (conj K1 (conj K2 (conj K3 (conj Ei D))))), Ec. reflexivity.
Qed.

(** ** [eval_to'] and [evaluate'] *)

(** A silent run is the same run of [evaluate'], for every FFI state. *)
Lemma eval_to'_silent k mc ms mc' ms' ffi :
  eval_to' k mc ms = (Div', (mc', ms')) -> evaluate' mc ffi k ms = (TimeOut, (mc', (ms', ffi))).
Proof.
  revert mc ms; induction k as [|k IH] using N.peano_ind; intros mc ms H.
  { injection H as <- <-. reflexivity. }
  rewrite eval_to'_SUC in H. rewrite evaluate'_SUC.
  destruct (mstep mc ms) as [r mc1|mc1 ms1|s conf ws n]; [discriminate H|exact (IH _ _ H)|discriminate H].
Qed.

(** A run that is not silent ends with one step after a silent run. *)
Lemma eval_to'_reach k mc ms :
  FST (eval_to' k mc ms) <> Div' ->
  exists i j mc0 ms0, k = i + N.succ j /\ eval_to' i mc ms = (Div', (mc0, ms0)) /\
    (forall mc' ms', mstep mc0 ms0 <> Run mc' ms').
Proof.
  revert mc ms; induction k as [|k IH] using N.peano_ind; intros mc ms H; [destruct (H eq_refl)|].
  rewrite eval_to'_SUC in H. destruct (mstep mc ms) as [r mc1|mc1 ms1|s conf ws n] eqn:E.
  - exists 0, k, mc, ms. split; [lia|]. split; [reflexivity|]. intros mc' ms'. congruence.
  - destruct (IH _ _ H) as (i & j & mc0 & ms0 & -> & K1 & K2). exists (N.succ i), j, mc0, ms0.
    split; [lia|]. split; [|exact K2]. rewrite eval_to'_SUC, E. exact K1.
  - exists 0, k, mc, ms. split; [lia|]. split; [reflexivity|]. intros mc' ms'. congruence.
Qed.

(** The run of [evaluate'] that corresponds to a run of [eval_to']. *)
Lemma eval_to'_evaluate' k mc ms ffi :
  match eval_to' k mc ms with
  | (Ret' r, (mc', ms')) => evaluate' mc ffi k ms = (machine_of (SOME r), (mc', (ms', ffi)))
  | (Div', (mc', ms')) => evaluate' mc ffi k ms = (TimeOut, (mc', (ms', ffi)))
  | (Vis' _ _, _) => forall res mc' ms', evaluate' mc ffi k ms = (res, (mc', (ms', ffi))) ->
      exists o, res = Halt (FFI_outcome o)
  end.
Proof.
  destruct (classic (FST (eval_to' k mc ms) = Div')) as [D|D].
  { destruct (eval_to' k mc ms) as [x [mc' ms']] eqn:E. cbn in D. subst x. exact (eval_to'_silent _ _ _ _ _ _ E). }
  destruct (eval_to'_reach k mc ms D) as (i & j & mc0 & ms0 & -> & K1 & K2).
  rewrite eval_to'_add_alt, K1, eval_to'_SUC, evaluate'_add_alt, (eval_to'_silent _ _ _ _ _ ffi K1), evaluate'_SUC.
  destruct (mstep mc0 ms0) as [r mc1|mc1 ms1|s conf ws n] eqn:E; [reflexivity|destruct (K2 _ _ eq_refl)|].
  intros res mc' ms' H. destruct (call_FFI ffi s conf ws) as [ffi1 l|o] eqn:Ec.
  - destruct (call_FFI_return_neq _ _ _ _ _ _ (mstep_Call_name _ _ _ _ _ _ E) Ec).
    apply (io_events_mono_antisym ffi1 ffi).
    split; [exact (evaluate'_io_events_mono _ _ _ _ _ _ _ _ H)|exact (call_FFI_io_events_mono _ _ _ _ _ _ Ec)].
  - injection H as <- _ _. eauto.
Qed.

Lemma eval_to'_evaluate'_iff k mc ms ffi r mc' ms' : (forall p out, r <> FinalFFI p out) ->
  (eval_to' k mc ms = (Ret' r, (mc', ms')) <-> evaluate' mc ffi k ms = (machine_of (SOME r), (mc', (ms', ffi)))).
Proof.
  intros Hr. pose proof (eval_to'_evaluate' k mc ms ffi) as H.
  assert (Hh : forall o, machine_of (SOME r) <> Halt (FFI_outcome o)).
  { intros o. destruct r as [| | |p f]; try discriminate. destruct (Hr _ _ eq_refl). }
  destruct (eval_to' k mc ms) as [[r0| |e f] [mc0 ms0]]; split; intros K.
  - injection K as -> -> ->. exact H.
  - rewrite H in K. injection K as K -> ->. injection (machine_of_11 (SOME r0) (SOME r) K) as ->. reflexivity.
  - discriminate K.
  - rewrite H in K. injection K as K _ _. discriminate (machine_of_11 NONE (SOME r) K).
  - discriminate K.
  - destruct (H _ _ _ K) as [o Ho]. destruct (Hh o Ho).
Qed.

(*! HOL "cakeml/compiler/backend/semantics/target_itreeEquivScript.sml" "eval_to'_evaluate'_halt_rel" *)
Theorem eval_to'_evaluate'_halt_rel : forall r h k mc ms mc' ms' ffi,
  halt_rel r h ->
  (eval_to' k mc ms = (Ret' r, (mc', ms')) <->
   evaluate' mc ffi k ms = (Halt h, (mc', (ms', ffi)))).
Proof.
  intros r h k mc ms mc' ms' ffi H. rewrite <- (machine_of_halt_rel r h H).
  apply eval_to'_evaluate'_iff, (halt_rel_imps r h H).
Qed.

(*! HOL "cakeml/compiler/backend/semantics/target_itreeEquivScript.sml" "eval_to'_evaluate'_error" *)
Theorem eval_to'_evaluate'_error : forall k mc ms mc' ms' ffi,
  eval_to' k mc ms = (Ret' Error, (mc', ms')) <->
  evaluate' mc ffi k ms = (targetSem.Error, (mc', (ms', ffi))).
Proof. intros k mc ms mc' ms' ffi. apply (eval_to'_evaluate'_iff k mc ms ffi Error). discriminate. Qed.

(*! HOL "cakeml/compiler/backend/semantics/target_itreeEquivScript.sml" "eval_to'_evaluate'_timeout" *)
Theorem eval_to'_evaluate'_timeout : forall k mc ms mc' ms' ffi,
  eval_to' k mc ms = (Div', (mc', ms')) <->
  evaluate' mc ffi k ms = (TimeOut, (mc', (ms', ffi))).
Proof.
  intros k mc ms mc' ms' ffi. split; [apply eval_to'_silent|]. intros K.
  pose proof (eval_to'_evaluate' k mc ms ffi) as H. destruct (eval_to' k mc ms) as [[r0| |e f] [mc0 ms0]].
  - rewrite H in K. injection K as K _ _. discriminate (machine_of_11 (SOME r0) NONE K).
  - congruence.
  - destruct (H _ _ _ K) as [o Ho]. discriminate Ho.
Qed.

(** ** [eval] and [evaluate] *)

Lemma evaluate_iff mc ffi k ms res ms' ffi' :
  evaluate mc ffi k ms = (res, (ms', ffi')) <-> exists mc', evaluate' mc ffi k ms = (res, (mc', (ms', ffi'))).
Proof.
  rewrite evaluate_evaluate'. destruct (evaluate' mc ffi k ms) as [x [mc1 [y z]]]. split.
  - intros H. injection H as -> -> ->. eauto.
  - intros [mc' H]. injection H as -> _ -> ->. reflexivity.
Qed.

Lemma eval_evaluate_iff mc ms ffi r : (forall p out, r <> FinalFFI p out) ->
  (eval (mc, ms) = Ret' r <-> exists k ms', evaluate mc ffi k ms = (machine_of (SOME r), (ms', ffi))).
Proof.
  intros Hr. rewrite eval_iff by discriminate. split.
  - intros [k H]. destruct (eval_to' k mc ms) as [x [mc' ms']] eqn:E. cbn in H. subst x.
    exists k, ms'. apply evaluate_iff. exists mc'. apply (eval_to'_evaluate'_iff k mc ms ffi r mc' ms' Hr), E.
  - intros (k & ms' & H). apply evaluate_iff in H as [mc' H]. exists k.
    rewrite (proj2 (eval_to'_evaluate'_iff k mc ms ffi r mc' ms' Hr) H). reflexivity.
Qed.

(*! HOL "cakeml/compiler/backend/semantics/target_itreeEquivScript.sml" "eval_evaluate_halt_rel" *)
Theorem eval_evaluate_halt_rel : forall r h mc ms ffi,
  halt_rel r h ->
  (eval (mc, ms) = Ret' r <->
   exists k ms', evaluate mc ffi k ms = (Halt h, (ms', ffi))).
Proof.
  intros r h mc ms ffi H. rewrite <- (machine_of_halt_rel r h H). apply eval_evaluate_iff, (halt_rel_imps r h H).
Qed.

(*! HOL "cakeml/compiler/backend/semantics/target_itreeEquivScript.sml" "eval_evaluate_error" *)
Theorem eval_evaluate_error : forall mc ms ffi,
  eval (mc, ms) = Ret' Error <->
  exists k ms', evaluate mc ffi k ms = (targetSem.Error, (ms', ffi)).
Proof. intros mc ms ffi. apply (eval_evaluate_iff mc ms ffi Error). discriminate. Qed.

(*! HOL "cakeml/compiler/backend/semantics/target_itreeEquivScript.sml" "eval_evaluate_timeout" *)
Theorem eval_evaluate_timeout : forall mc ms ffi,
  eval (mc, ms) = Div' <->
  forall k, exists ms', evaluate mc ffi k ms = (TimeOut, (ms', ffi)).
Proof.
  intros mc ms ffi. rewrite eval_Div_iff. split; intros H k.
  - specialize (H k). destruct (eval_to' k mc ms) as [x [mc' ms']] eqn:E. cbn in H. subst x.
    exists ms'. apply evaluate_iff. exists mc'. apply eval_to'_evaluate'_timeout, E.
  - destruct (H k) as [ms' K]. apply evaluate_iff in K as [mc' K]. apply eval_to'_evaluate'_timeout in K.
    rewrite K. reflexivity.
Qed.

(** ** FFI steps of [evaluate'] and [eval_to'] *)

(*! HOL "cakeml/compiler/backend/semantics/target_itreeEquivScript.sml" "evaluate'_1_ffi_changed_eval_to'" *)
Theorem evaluate'_1_ffi_changed_eval_to' : forall mc ffi ms res mc' ms' ffi',
  evaluate' mc ffi 1 ms = (res, (mc', (ms', ffi'))) /\ ffi' <> ffi ->
  exists s conf ws f ms'', eval_to' 1 mc ms = (Vis' (s, (conf, ws)) f, (mc', ms'')).
Proof.
  intros mc ffi ms res mc' ms' ffi' [H N0]. change 1 with (N.succ 0) in *.
  rewrite evaluate'_SUC in H. rewrite eval_to'_SUC.
  destruct (mstep mc ms) as [r mc1|mc1 ms1|s conf ws n];
    [injection H as _ _ _ K; destruct (N0 (eq_sym K))|injection H as _ _ _ K; destruct (N0 (eq_sym K))|].
  destruct (call_FFI ffi s conf ws) as [ffi1 l|o]; [|injection H as _ _ _ K; destruct (N0 (eq_sym K))].
  injection H as _ <- _ _. do 5 eexists. reflexivity.
Qed.

(*! HOL "cakeml/compiler/backend/semantics/target_itreeEquivScript.sml" "evaluate'_1_ffi_failed_eval_to'" *)
Theorem evaluate'_1_ffi_failed_eval_to' : forall mc ffi ms outcome mc' ms' ffi',
  evaluate' mc ffi 1 ms = (Halt (FFI_outcome outcome), (mc', (ms', ffi'))) ->
  exists s conf ws f mc'', eval_to' 1 mc ms = (Vis' (s, (conf, ws)) f, (mc'', ms')).
Proof.
  intros mc ffi ms outcome mc' ms' ffi' H. change 1 with (N.succ 0) in *.
  rewrite evaluate'_SUC in H. rewrite eval_to'_SUC.
  destruct (mstep mc ms) as [r mc1|mc1 ms1|s conf ws n] eqn:E; [|discriminate H|].
  - pose proof (mstep_Stop _ _ _ _ E) as K. destruct r as [| | |p f]; try discriminate H. destruct (K _ _ eq_refl).
  - destruct (call_FFI ffi s conf ws) as [ffi1 l|o]; [discriminate H|].
    injection H as _ _ <- _. do 5 eexists. reflexivity.
Qed.

(*! HOL "cakeml/compiler/backend/semantics/target_itreeEquivScript.sml" "eval_to'_1_ffi_evaluate" *)
Theorem eval_to'_1_ffi_evaluate : forall mc ms s conf ws f mc' ms' ffi,
  eval_to' 1 mc ms = (Vis' (s, (conf, ws)) f, (mc', ms')) ->
  (exists ms'' ffi', evaluate' mc ffi 1 ms = (TimeOut, (mc', (ms'', ffi'))) /\ ffi' <> ffi) \/
  (exists out mc'', evaluate' mc ffi 1 ms = (Halt (FFI_outcome out), (mc'', (ms', ffi)))).
Proof.
  intros mc ms s conf ws f mc' ms' ffi H. change 1 with (N.succ 0) in *.
  rewrite eval_to'_SUC in H. rewrite evaluate'_SUC.
  destruct (mstep mc ms) as [r mc1|mc1 ms1|s1 conf1 ws1 n] eqn:E; [discriminate H|discriminate H|].
  injection H as _ _ _ _ <- <-. destruct (call_FFI ffi s1 conf1 ws1) as [ffi1 l|o] eqn:Ec.
  - left. do 2 eexists. split; [reflexivity|].
    exact (call_FFI_return_neq _ _ _ _ _ _ (mstep_Call_name _ _ _ _ _ _ E) Ec).
  - right. do 2 eexists. reflexivity.
Qed.

(** ** Traces and runs *)

Definition mk_ffi ffi (oracle : ffi.oracle ffi_t) (st : ffi_t) : ffi_state ffi_t :=
  mk_ffi_state oracle st (io_events ffi).

(*! HOL "cakeml/compiler/backend/semantics/target_itreeEquivScript.sml" "mk_ffi_I" *)
Theorem mk_ffi_I : forall ffi, mk_ffi ffi (ffi_state_oracle ffi) (ffi_state_ffi_state ffi) = ffi.
Proof. intros [o s e]. reflexivity. Qed.

(** Playing the machine's tree against the oracle of [ffi]. *)
Local Abbreviation trace n ffi mc ms :=
  (trace_prefix n (ffi_state_oracle ffi, ffi_state_ffi_state ffi) (machine_sem_itree (mc, ms))).

(** Every prefix of the trace is that of some run. *)
Lemma trace_prefix_evaluate' n ffi mc ms io o :
  trace n ffi mc ms = (io, o) ->
  exists k mc' ms' ffi', evaluate' mc ffi k ms = (machine_of o, (mc', (ms', ffi'))) /\
    io_events ffi' = io_events ffi ++ io.
Proof.
  assert (Stay : forall ffi mc ms, exists k mc' ms' ffi',
    evaluate' mc ffi k ms = (machine_of NONE, (mc', (ms', ffi'))) /\ io_events ffi' = io_events ffi ++ []).
  { intros ffi0 mc0 ms0. exists 0, mc0, ms0, ffi0. split; [reflexivity|]. symmetry. apply app_nil_r. }
  revert ffi mc ms io o; induction n as [|n IH] using N.peano_ind; intros ffi mc ms io o H.
  { injection H as <- <-. apply Stay. }
  rewrite (proj2 (trace_prefix_machine_sem_itree _ _ mc ms n)) in H.
  destruct (eval (mc, ms)) as [r| |e f] eqn:Ev.
  - injection H as <- <-. apply (eval_iff mc ms (Ret' r)) in Ev as [k Ev]; [|discriminate].
    pose proof (eval_to'_evaluate' k mc ms ffi) as K.
    destruct (eval_to' k mc ms) as [x [mc' ms']]. cbn in Ev. subst x. exists k, mc', ms', ffi.
    split; [exact K|]. symmetry. apply app_nil_r.
  - injection H as <- <-. apply Stay.
  - apply (eval_iff mc ms (Vis' e f)) in Ev as [k Ev]; [|discriminate].
    destruct (eval_to'_reach k mc ms) as (i & j & mc0 & ms0 & -> & K1 & K2); [rewrite Ev; discriminate|].
    assert (R : forall j', evaluate' mc ffi (i + j') ms = evaluate' mc0 ffi j' ms0).
    { intros j'. rewrite evaluate'_add_alt, (eval_to'_silent _ _ _ _ _ ffi K1). reflexivity. }
    rewrite eval_to'_add_alt, K1, eval_to'_SUC in Ev.
    destruct (mstep mc0 ms0) as [r mc1|mc1 ms1|s conf ws m] eqn:E; [discriminate Ev|destruct (K2 _ _ eq_refl)|].
    cbn in Ev. injection Ev as <- <-.
    pose proof (mstep_Call_name _ _ _ _ _ _ E) as Hs.
    assert (Ec : call_FFI ffi s conf ws =
      match ffi_state_oracle ffi s (ffi_state_ffi_state ffi) conf ws with
      | Oracle_return st' l =>
          if LENGTH l =? LENGTH ws then
            FFI_return (mk_ffi_state (ffi_state_oracle ffi) st' (io_events ffi ++ [IO_event s conf (ZIP (ws, l))])) l
          else FFI_final (Final_event s conf ws FFI_failed)
      | Oracle_final out => FFI_final (Final_event s conf ws out)
      end).
    { unfold call_FFI, bool_decide. destruct (decide _) as [K|_]; [destruct (Hs K)|reflexivity]. }
    assert (Fin : forall out, call_FFI ffi s conf ws = FFI_final (Final_event s conf ws out) ->
      exists k mc' ms' ffi', evaluate' mc ffi k ms = (machine_of (SOME (FinalFFI (s, (conf, ws)) out)), (mc', (ms', ffi'))) /\
        io_events ffi' = io_events ffi ++ []).
    { intros out Hc. exists (i + N.succ 0), mc0, ms0, ffi. rewrite R, evaluate'_SUC, E, Hc.
      split; [reflexivity|]. symmetry. apply app_nil_r. }
    destruct (ffi_state_oracle ffi s (ffi_state_ffi_state ffi) conf ws) as [st' l|out].
    + rewrite N.eqb_sym in H. destruct (LENGTH l =? LENGTH ws); cbn [negb andb] in H.
      * destruct (trace_prefix n _ _) as [io1 o1] eqn:Et. injection H as <- <-.
        destruct (ffi_cont mc0 ms0 m l) as [mc1 ms1] eqn:Ef.
        destruct (IH (mk_ffi_state (ffi_state_oracle ffi) st' (io_events ffi ++ [IO_event s conf (ZIP (ws, l))]))
                    mc1 ms1 io1 o1 Et) as (k' & mc' & ms' & ffi' & K & Kio).
        exists (i + N.succ k'), mc', ms', ffi'. rewrite R, evaluate'_SUC, E, Ec, Ef.
        split; [exact K|]. rewrite Kio. cbn. rewrite <- app_assoc. reflexivity.
      * destruct (n =? 0); injection H as <- <-; [apply Stay|apply Fin, Ec].
    + destruct (n =? 0); injection H as <- <-; [apply Stay|apply Fin, Ec].
Qed.

(** Every run has the events and the result of some prefix of the trace. *)
Lemma evaluate'_trace_prefix k ffi mc ms res mc' ms' ffi' :
  evaluate' mc ffi k ms = (res, (mc', (ms', ffi'))) ->
  exists n io o, trace n ffi mc ms = (io, o) /\ res = machine_of o /\ io_events ffi' = io_events ffi ++ io.
Proof.
  revert ffi mc ms; induction k as [|k IH] using N.peano_ind; intros ffi mc ms H.
  { injection H as <- _ _ <-. exists 0, [], NONE. split; [reflexivity|]. split; [reflexivity|].
    symmetry. apply app_nil_r. }
  rewrite evaluate'_SUC in H. pose proof (eval_mstep mc ms) as Ev.
  destruct (mstep mc ms) as [r mc1|mc1 ms1|s conf ws m] eqn:E.
  - injection H as <- _ _ <-. exists (N.succ 0), [], (SOME r).
    rewrite (proj2 (trace_prefix_machine_sem_itree _ _ mc ms 0)), Ev.
    split; [reflexivity|]. split; [reflexivity|]. symmetry. apply app_nil_r.
  - rewrite (machine_sem_itree_eq _ _ _ _ Ev). exact (IH _ _ _ H).
  - pose proof (mstep_Call_name _ _ _ _ _ _ E) as Hs. destruct (call_FFI ffi s conf ws) as [ffi1 l|out] eqn:Ec.
    + apply call_FFI_step in Ec as [(K & _)|(_ & L & st' & Eo & ->)]; [destruct (Hs K)|].
      destruct (ffi_cont mc ms m l) as [mc1 ms1] eqn:Ef.
      destruct (IH _ _ _ H) as (n & io & o & Et & Er & Eio). cbn [ffi_state_oracle ffi_state_ffi_state io_events] in Et, Eio.
      exists (N.succ n), (IO_event s conf (ZIP (ws, l)) :: io), o.
      rewrite (proj2 (trace_prefix_machine_sem_itree _ _ mc ms n)), Ev, Eo, L, N.eqb_refl, Ef. cbn [negb andb].
      rewrite Et. split; [reflexivity|]. split; [exact Er|]. rewrite Eio, <- app_assoc. reflexivity.
    + injection H as <- _ _ <-. unfold call_FFI, bool_decide in Ec.
      destruct (decide _) as [K|_] in Ec; [destruct (Hs K)|]. cbn in Ec.
      assert (Fin : forall f, out = Final_event s conf ws f ->
        trace (N.succ (N.succ 0)) ffi mc ms = ([], SOME (FinalFFI (s, (conf, ws)) f)) ->
        exists n io o, trace n ffi mc ms = (io, o) /\ Halt (FFI_outcome out) = machine_of o /\
          io_events ffi = io_events ffi ++ io).
      { intros f -> Et. do 3 eexists. split; [exact Et|]. split; [reflexivity|]. symmetry. apply app_nil_r. }
      destruct (ffi_state_oracle ffi s (ffi_state_ffi_state ffi) conf ws) as [st' l|f] eqn:Eo.
      * destruct (LENGTH l =? LENGTH ws) eqn:El; [discriminate Ec|]. injection Ec as <-.
        apply (Fin FFI_failed); [reflexivity|].
        rewrite (proj2 (trace_prefix_machine_sem_itree _ _ mc ms (N.succ 0))), Ev, Eo, N.eqb_sym, El. reflexivity.
      * injection Ec as <-. apply (Fin f); [reflexivity|].
        rewrite (proj2 (trace_prefix_machine_sem_itree _ _ mc ms (N.succ 0))), Ev, Eo. reflexivity.
Qed.

Lemma trace_prefix_machine ffi mc ms io o :
  (exists n, trace n ffi mc ms = (io, o)) <->
  (exists k mc' ms' ffi', evaluate' mc ffi k ms = (machine_of o, (mc', (ms', ffi'))) /\
     io_events ffi' = io_events ffi ++ io).
Proof.
  split.
  - intros [n H]. exact (trace_prefix_evaluate' n ffi mc ms io o H).
  - intros (k & mc' & ms' & ffi' & H & Eio).
    destruct (evaluate'_trace_prefix _ _ _ _ _ _ _ _ H) as (n & io' & o' & Et & Er & Eio').
    apply machine_of_11 in Er as <-. rewrite Eio in Eio'. apply app_inv_head in Eio' as <-. eauto.
Qed.

(*! HOL "cakeml/compiler/backend/semantics/target_itreeEquivScript.sml" "trace_prefix_machine_error" *)
Theorem trace_prefix_machine_error : forall oracle ffi_st mc ms io ffi,
  (exists n, trace_prefix n (oracle, ffi_st) (machine_sem_itree (mc, ms)) = (io, SOME Error)) <->
  (exists k mc' ms' ffi',
     evaluate' mc (mk_ffi ffi oracle ffi_st) k ms = (targetSem.Error, (mc', (ms', ffi'))) /\
     io_events ffi' = io_events ffi ++ io).
Proof. intros. exact (trace_prefix_machine (mk_ffi ffi oracle ffi_st) mc ms io (SOME Error)). Qed.

(*! HOL "cakeml/compiler/backend/semantics/target_itreeEquivScript.sml" "trace_prefix_machine_halt" *)
Theorem trace_prefix_machine_halt : forall r h oracle ffi_st mc ms io ffi,
  halt_rel r h ->
  ((exists n, trace_prefix n (oracle, ffi_st) (machine_sem_itree (mc, ms)) = (io, SOME r)) <->
   (exists k mc' ms' ffi',
      evaluate' mc (mk_ffi ffi oracle ffi_st) k ms = (Halt h, (mc', (ms', ffi'))) /\
      io_events ffi' = io_events ffi ++ io)).
Proof.
  intros r h oracle ffi_st mc ms io ffi H. rewrite <- (machine_of_halt_rel r h H).
  exact (trace_prefix_machine (mk_ffi ffi oracle ffi_st) mc ms io (SOME r)).
Qed.

(*! HOL "cakeml/compiler/backend/semantics/target_itreeEquivScript.sml" "trace_prefix_machine_ffi_error" *)
Theorem trace_prefix_machine_ffi_error : forall oracle ffi_st mc ms io s conf ws out ffi,
  (exists n, trace_prefix n (oracle, ffi_st) (machine_sem_itree (mc, ms)) =
     (io, SOME (FinalFFI (s, (conf, ws)) out))) <->
  (exists k mc' ms' ffi',
     evaluate' mc (mk_ffi ffi oracle ffi_st) k ms =
       (Halt (FFI_outcome (Final_event s conf ws out)), (mc', (ms', ffi'))) /\
     io_events ffi' = io_events ffi ++ io).
Proof.
  intros. exact (trace_prefix_machine (mk_ffi ffi oracle ffi_st) mc ms io (SOME (FinalFFI (s, (conf, ws)) out))).
Qed.

(*! HOL "cakeml/compiler/backend/semantics/target_itreeEquivScript.sml" "trace_prefix_evaluate'_io_events" *)
Theorem trace_prefix_evaluate'_io_events : forall n oracle ffi ffi_st mc ms io,
  trace_prefix n (oracle, ffi_st) (machine_sem_itree (mc, ms)) = (io, NONE) ->
  exists k mc' ms' ffi',
    evaluate' mc (mk_ffi ffi oracle ffi_st) k ms = (TimeOut, (mc', (ms', ffi'))) /\
    io_events ffi' = io_events ffi ++ io.
Proof. intros n oracle ffi ffi_st mc ms io H. exact (trace_prefix_evaluate' n (mk_ffi ffi oracle ffi_st) mc ms io NONE H). Qed.

(*! HOL "cakeml/compiler/backend/semantics/target_itreeEquivScript.sml" "evaluate'_trace_prefix_io_events" *)
Theorem evaluate'_trace_prefix_io_events : forall k mc ffi ms mc' ms' ffi',
  evaluate' mc ffi k ms = (TimeOut, (mc', (ms', ffi'))) ->
  exists n io,
    trace_prefix n (ffi_state_oracle ffi, ffi_state_ffi_state ffi) (machine_sem_itree (mc, ms)) = (io, NONE) /\
    io_events ffi' = io_events ffi ++ io.
Proof.
  intros k mc ffi ms mc' ms' ffi' H. destruct (evaluate'_trace_prefix _ _ _ _ _ _ _ _ H) as (n & io & o & Et & Er & Eio).
  apply (machine_of_11 NONE o) in Er as <-. eauto.
Qed.

(*! HOL "cakeml/compiler/backend/semantics/target_itreeEquivScript.sml" "evaluate'_trace_prefix_diverge" *)
Theorem evaluate'_trace_prefix_diverge : forall oracle ffi_st mc ms ffi,
  (forall n, exists io, trace_prefix n (oracle, ffi_st) (machine_sem_itree (mc, ms)) = (io, NONE)) <->
  (forall k, exists mc' ms' ffi',
     evaluate' mc (mk_ffi ffi oracle ffi_st) k ms = (TimeOut, (mc', (ms', ffi')))).
Proof.
  intros oracle ffi_st mc ms ffi. split; intros H.
  - intros k. destruct (evaluate' mc (mk_ffi ffi oracle ffi_st) k ms) as [res [mc' [ms' ffi']]] eqn:E.
    destruct (evaluate'_trace_prefix _ _ _ _ _ _ _ _ E) as (n & io & o & Et & Er & _). cbn [mk_ffi ffi_state_oracle ffi_state_ffi_state] in Et.
    destruct (H n) as [io' H']. rewrite H' in Et. injection Et as _ <-. rewrite Er. do 3 eexists. reflexivity.
  - intros n. destruct (trace_prefix n (oracle, ffi_st) (machine_sem_itree (mc, ms))) as [io o] eqn:E.
    exists io. f_equal.
    destruct (trace_prefix_evaluate' n (mk_ffi ffi oracle ffi_st) mc ms io o E) as (k & mc1 & ms1 & ffi1 & K & _).
    destruct (H k) as (mc2 & ms2 & ffi2 & K'). rewrite K' in K. injection K as K _ _ _.
    symmetry. exact (machine_of_11 NONE o K).
Qed.

(*! HOL "cakeml/compiler/backend/semantics/target_itreeEquivScript.sml" "trace_prefix_machine_halt_alt" *)
Theorem trace_prefix_machine_halt_alt : forall r h mc ms io ffi,
  halt_rel r h ->
  ((exists n, trace_prefix n (ffi_state_oracle ffi, ffi_state_ffi_state ffi) (machine_sem_itree (mc, ms)) = (io, SOME r)) <->
   (exists k mc' ms' ffi',
      evaluate' mc ffi k ms = (Halt h, (mc', (ms', ffi'))) /\
      io_events ffi' = io_events ffi ++ io)).
Proof.
  intros r h mc ms io ffi H. pose proof (trace_prefix_machine_halt r h (ffi_state_oracle ffi) (ffi_state_ffi_state ffi) mc ms io ffi H) as K.
  rewrite mk_ffi_I in K. exact K.
Qed.

(*! HOL "cakeml/compiler/backend/semantics/target_itreeEquivScript.sml" "trace_prefix_machine_error_alt" *)
Theorem trace_prefix_machine_error_alt : forall mc ms io ffi,
  (exists n, trace_prefix n (ffi_state_oracle ffi, ffi_state_ffi_state ffi) (machine_sem_itree (mc, ms)) = (io, SOME Error)) <->
  (exists k mc' ms' ffi',
     evaluate' mc ffi k ms = (targetSem.Error, (mc', (ms', ffi'))) /\
     io_events ffi' = io_events ffi ++ io).
Proof. intros. exact (trace_prefix_machine ffi mc ms io (SOME Error)). Qed.

(*! HOL "cakeml/compiler/backend/semantics/target_itreeEquivScript.sml" "trace_prefix_machine_ffi_error_alt" *)
Theorem trace_prefix_machine_ffi_error_alt : forall mc ms io s conf ws out ffi,
  (exists n, trace_prefix n (ffi_state_oracle ffi, ffi_state_ffi_state ffi) (machine_sem_itree (mc, ms)) =
     (io, SOME (FinalFFI (s, (conf, ws)) out))) <->
  (exists k mc' ms' ffi',
     evaluate' mc ffi k ms = (Halt (FFI_outcome (Final_event s conf ws out)), (mc', (ms', ffi'))) /\
     io_events ffi' = io_events ffi ++ io).
Proof. intros. exact (trace_prefix_machine ffi mc ms io (SOME (FinalFFI (s, (conf, ws)) out))). Qed.

(*! HOL "cakeml/compiler/backend/semantics/target_itreeEquivScript.sml" "lprefix_chain_evaluate'" *)
Theorem lprefix_chain_evaluate' : forall mc (st : ffi_state ffi_t) ms,
  lprefix_chain
    (IMAGE (fun k => fromList (io_events (SND (SND (SND (evaluate' mc st k ms)))))) UNIV).
Proof.
  intros mc st ms l1 l2 [(k1 & -> & _) (k2 & -> & _)]. rewrite !LPREFIX_fromList, !toList_fromList.
  assert (M : forall i j, i <= j -> isPREFIX (io_events (SND (SND (SND (evaluate' mc st i ms)))))
                                             (io_events (SND (SND (SND (evaluate' mc st j ms)))))).
  { intros i j L. replace j with (i + (j - i)) by lia. rewrite evaluate'_add_alt.
    destruct (evaluate' mc st i ms) as [[o| |] [mc1 [ms1 st1]]]; try apply isPREFIX_REFL.
    destruct (evaluate' mc1 st1 (j - i) ms1) as [r [mc2 [ms2 st2]]] eqn:E.
    exact (proj1 (evaluate'_io_events_mono _ _ _ _ _ _ _ _ E)). }
  destruct (N.le_ge_cases k1 k2) as [L|L]; [left|right]; exact (M _ _ L).
Qed.

(** ** The machine semantics as traces of the tree *)

(*! HOL "cakeml/compiler/backend/semantics/target_itreeEquivScript.sml" "itree_machine_semantics" *)
Theorem itree_machine_semantics : forall mc ffi ms outcome io_list io_trace,
  (machine_sem mc ffi ms (Terminate outcome io_list) <->
    exists n io res,
      trace_prefix n (ffi_state_oracle ffi, ffi_state_ffi_state ffi)
        (machine_sem_itree (mc, ms)) = (io, SOME res) /\
      io_list = io_events ffi ++ io /\
      if classical_dec (outcome = Success) then res = Termination
      else if classical_dec (outcome = Resource_limit_hit) then res = OutOfMemory
      else exists s conf ws f,
             outcome = FFI_outcome (Final_event s conf ws f) /\
             res = FinalFFI (s, (conf, ws)) f) /\

  (machine_sem mc ffi ms (Diverge io_trace) <->
    (forall n, exists io, trace_prefix n (ffi_state_oracle ffi, ffi_state_ffi_state ffi)
                (machine_sem_itree (mc, ms)) = (io, NONE)) /\
    lprefix_lub
      (fun l => exists io, l = fromList (io_events ffi ++ io) /\
          exists n res, trace_prefix n (ffi_state_oracle ffi, ffi_state_ffi_state ffi)
                    (machine_sem_itree (mc, ms)) = (io, res))
      io_trace) /\

  (machine_sem mc ffi ms Fail <->
    exists n io, trace_prefix n (ffi_state_oracle ffi, ffi_state_ffi_state ffi)
            (machine_sem_itree (mc, ms)) = (io, SOME Error)).
Proof.
  intros mc ffi ms outcome io_list io_trace. split; [|split].
  - assert (O : forall res, Halt outcome = machine_of (SOME res) <->
      if classical_dec (outcome = Success) then res = Termination
      else if classical_dec (outcome = Resource_limit_hit) then res = OutOfMemory
      else exists s conf ws f, outcome = FFI_outcome (Final_event s conf ws f) /\ res = FinalFFI (s, (conf, ws)) f).
    { intros res. destruct (classical_dec _) as [->|N1]; [|destruct (classical_dec _) as [->|N2]].
      - split; [intros K; symmetry; injection (machine_of_11 (SOME Termination) (SOME res) K); auto|intros ->; reflexivity].
      - split; [intros K; symmetry; injection (machine_of_11 (SOME OutOfMemory) (SOME res) K); auto|intros ->; reflexivity].
      - split; [|intros (s & conf & ws & f & -> & ->); reflexivity].
        intros K. destruct res as [| | |[s [conf ws]] f]; cbn in K; try discriminate K; injection K as K; try contradiction.
        exists s, conf, ws, f. split; [exact K|reflexivity]. }
    cbn [machine_sem]. split.
    + intros (k & ms' & st' & H & <-). apply evaluate_iff in H as [mc' H].
      destruct (evaluate'_trace_prefix _ _ _ _ _ _ _ _ H) as (n & io & [res|] & Et & Er & Eio); [|discriminate Er].
      exists n, io, res. split; [exact Et|]. split; [exact Eio|]. apply O, Er.
    + intros (n & io & res & Et & -> & Hr). apply O in Hr.
      destruct (trace_prefix_evaluate' _ _ _ _ _ _ Et) as (k & mc' & ms' & ffi' & K & Kio).
      exists k, ms', ffi'. split; [|exact Kio]. apply evaluate_iff. exists mc'. rewrite Hr. exact K.
  - cbn [machine_sem]. match goal with |- (?p /\ ?q) <-> (?r /\ ?s) => enough ((p <-> r) /\ (q <-> s)) by tauto; split end.
    + pose proof (evaluate'_trace_prefix_diverge (ffi_state_oracle ffi) (ffi_state_ffi_state ffi) mc ms ffi) as D.
      rewrite mk_ffi_I in D. rewrite D. split; intros H k.
      * destruct (H k) as (ms' & st' & K). apply evaluate_iff in K as [mc' K]. eauto.
      * destruct (H k) as (mc' & ms' & st' & K). exists ms', st'. apply evaluate_iff. eauto.
    + match goal with |- lprefix_lub ?s1 _ <-> lprefix_lub ?s2 _ => replace s2 with s1; [reflexivity|] end.
      apply EXTENSION. intros l. split.
      * intros (k & -> & _). rewrite evaluate_evaluate'.
        destruct (evaluate' mc ffi k ms) as [res [mc' [ms' ffi']]] eqn:E.
        destruct (evaluate'_trace_prefix _ _ _ _ _ _ _ _ E) as (n & io & o & Et & _ & Eio).
        exists io. split; [cbn; rewrite Eio; reflexivity|eauto].
      * intros (io & -> & n & o & Et).
        destruct (trace_prefix_evaluate' _ _ _ _ _ _ Et) as (k & mc' & ms' & ffi' & K & Kio).
        exists k. split; [|exact I]. rewrite evaluate_evaluate', K. cbn. rewrite Kio. reflexivity.
  - cbn [machine_sem]. split.
    + intros [k H]. rewrite evaluate_evaluate' in H.
      destruct (evaluate' mc ffi k ms) as [res [mc' [ms' ffi']]] eqn:E. cbn in H. subst res.
      destruct (evaluate'_trace_prefix _ _ _ _ _ _ _ _ E) as (n & io & o & Et & Er & _).
      apply (machine_of_11 (SOME Error) o) in Er as <-. eauto.
    + intros (n & io & Et).
      destruct (trace_prefix_evaluate' _ _ _ _ _ _ Et) as (k & mc' & ms' & ffi' & K & _).
      exists k. rewrite evaluate_evaluate', K. reflexivity.
Qed.
End Equiv.
