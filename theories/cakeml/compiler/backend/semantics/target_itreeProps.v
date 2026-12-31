(** * CakeML [target_itreeProps]: properties of the target interaction trees

    Port of [cakeml/compiler/backend/semantics/target_itreePropsScript.sml].

    - [eval_to'] is [eval_to] which also returns the final configuration and
      state, as [(next, (mc, ms))]; like [eval_to] it iterates [mstep], and
      HOL's defining equation is [eval_to'_def].
    - HOL proves the clock lemmas by separate inductions over the equation;
      here they follow from [eval_to'_add_alt].
    - The two sides of [eval_to'_1_Vis] speak about one FFI step, which is
      [mstep_Call] (untagged; also used by [target_itreeEquiv]). *)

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
From Galette.cakeml.compiler.backend.semantics Require Import targetProps target_itreeSem.
From Galette.cakeml.semantics.alt_semantics.proofs Require Import itree_semanticsProps.
(* after [asm], which has its own [Div] *)
From Galette.HOL.src.coalgebras Require Import itree.
Open Scope N_scope.

(*! HOL "cakeml/compiler/backend/semantics/target_itreePropsScript.sml" "Sh_not_Ext" *)
Theorem Sh_not_Ext : forall x, (exists s, x = SharedMem s) <-> (forall s, x <> ExtCall s).
Proof. intros [n|op]; split; [intros [s H]; discriminate H|intros H; destruct (H n eq_refl)|discriminate|eauto]. Qed.

(*! HOL "cakeml/compiler/backend/semantics/target_itreePropsScript.sml" "not_Sh_Ext" *)
Theorem not_Sh_Ext : forall x, (forall s, x <> SharedMem s) <-> (exists s, x = ExtCall s).
Proof. intros [n|op]; split; [eauto|discriminate|intros H; destruct (H op eq_refl)|intros [s H]; discriminate H]. Qed.

Section Props.
Context {a : N} {B C : Type}.
Implicit Types (mc : machine_config a B C) (ms : B).

(** ** [machine_sem_itree] *)

(*! HOL "cakeml/compiler/backend/semantics/target_itreePropsScript.sml" "machine_sem_itree" *)
Theorem machine_sem_itree_thm : forall mc ms,
  machine_sem_itree (mc, ms) =
  match eval (mc, ms) with
  | Ret' r => Ret r
  | Div' => Div
  | Vis' (s, (ws1, ws2)) f =>
      Vis (s, (ws1, ws2)) (fun a =>
        match a with
        | inl x => Ret (FinalFFI (s, (ws1, ws2)) x)
        | inr y =>
            if LENGTH ws2 =? LENGTH y then machine_sem_itree (f y)
            else Ret (FinalFFI (s, (ws1, ws2)) FFI_failed)
        end)
  end.
Proof.
  intros mc ms. unfold machine_sem_itree at 1. rewrite itree_unfold_err_thm.
  destruct (eval (mc, ms)) as [r| |[s [ws1 ws2]] f]; [reflexivity|reflexivity|]. f_equal.
  apply functional_extensionality; intros [x|y]; [reflexivity|].
  destruct (_ =? _); [|reflexivity]. destruct (f y); reflexivity.
Qed.

(*! HOL "cakeml/compiler/backend/semantics/target_itreePropsScript.sml" "trace_prefix_machine_sem_itree" *)
Theorem trace_prefix_machine_sem_itree : forall {ffi_t} (oracle : ffi.oracle ffi_t) ffi_st mc ms n,
  trace_prefix 0 (oracle, ffi_st) (machine_sem_itree (mc, ms)) = ([], NONE) /\
  trace_prefix (N.succ n) (oracle, ffi_st) (machine_sem_itree (mc, ms)) =
    match eval (mc, ms) with
    | Ret' r => ([], SOME r)
    | Div' => ([], NONE)
    | Vis' (s, (conf, ws)) f =>
        match oracle s ffi_st conf ws with
        | Oracle_return ffi_st' ws' =>
            if negb (LENGTH ws =? LENGTH ws') && (n =? 0) then ([], NONE)
            else if negb (LENGTH ws =? LENGTH ws') then
              ([], SOME (FinalFFI (s, (conf, ws)) FFI_failed))
            else
              let '(io, res) := trace_prefix n (oracle, ffi_st') (machine_sem_itree (f ws')) in
              (IO_event s conf (ZIP (ws, ws')) :: io, res)
        | Oracle_final outcome =>
            if n =? 0 then ([], NONE)
            else ([], SOME (FinalFFI (s, (conf, ws)) outcome))
        end
    end.
Proof.
  intros ffi_t oracle ffi_st mc ms n. split; [reflexivity|]. rewrite machine_sem_itree_thm.
  destruct (eval (mc, ms)) as [r| |[s [conf ws]] f]; [apply trace_prefix_Ret|apply trace_prefix_Div|].
  rewrite trace_prefix_Vis.
  assert (K : forall st r, trace_prefix n (oracle, st) (Ret r : itree (ffi_outcome + list word8) _ result) =
                      if n =? 0 then ([], NONE) else ([], SOME r)).
  { intros st r. destruct n as [|m _] using N.peano_ind; [reflexivity|].
    rewrite trace_prefix_Ret, (proj2 (N.eqb_neq (N.succ m) 0)) by lia. reflexivity. }
  destruct (oracle s ffi_st conf ws) as [st' ws'|o]; [|apply K].
  destruct (LENGTH ws =? LENGTH ws'); cbn; [reflexivity|]. rewrite K. destruct (n =? 0); reflexivity.
Qed.

(*! HOL "cakeml/compiler/backend/semantics/target_itreePropsScript.sml" "machine_sem_itree_eq" *)
Theorem machine_sem_itree_eq : forall mc ms mc' ms',
  eval (mc, ms) = eval (mc', ms') ->
  machine_sem_itree (mc, ms) = machine_sem_itree (mc', ms').
Proof. intros mc ms mc' ms' H. rewrite !machine_sem_itree_thm, H. reflexivity. Qed.

(** ** One step *)

Lemma mstep_Stop mc ms r mc' : mstep mc ms = Stop r mc' -> forall p out, r <> FinalFFI p out.
Proof.
  unfold mstep, apply_oracle. intros H p out ->. revert H. split_all; discriminate.
Qed.

(** The FFI calls: a shared-memory read or write, or a named external call. *)
Lemma mstep_Call mc ms s conf ws n :
  mstep mc ms = Call s conf ws n <->
    get_pc mc.(target) ms NOTIN (mc.(prog_addresses) DIFF set mc.(ffi_entry_pcs)) /\
    get_pc mc.(target) ms <> mc.(halt_pc) /\
    get_pc mc.(target) ms <> mc.(ccache_pc) /\
    find_index (get_pc mc.(target) ms) mc.(ffi_entry_pcs) 0 = SOME n /\
    ((s = SharedMem MappedRead /\
      exists nb ad r off reg pc',
        ALOOKUP mc.(mmio_info) n = SOME (nb, (Addr r off, (reg, pc'))) /\
        ad = (get_reg mc.(target) ms r + off)%w /\
        (if decide (nb = n2w 0) then (w2n ad MOD (dimindex a DIV 8)) = 0 else True) /\
        ad IN mc.(shared_addresses) /\
        is_valid_mapped_read (get_pc mc.(target) ms) nb (Addr r off) reg
          pc' mc.(target) ms mc.(prog_addresses) /\
        conf = [nb] /\
        ws = word_to_bytes ad false) \/
     (s = SharedMem MappedWrite /\
      exists nb ad r off reg pc',
        ALOOKUP mc.(mmio_info) n = SOME (nb, (Addr r off, (reg, pc'))) /\
        ad = (get_reg mc.(target) ms r + off)%w /\
        (if decide (nb = n2w 0) then (w2n ad MOD (dimindex a DIV 8)) = 0 else True) /\
        ad IN mc.(shared_addresses) /\
        is_valid_mapped_write (get_pc mc.(target) ms) nb (Addr r off) reg
          pc' mc.(target) ms mc.(prog_addresses) /\
        conf = [nb] /\
        ws = (if decide (nb = n2w 0) then word_to_bytes (get_reg mc.(target) ms reg) false
              else word_to_bytes_aux (w2n nb) (get_reg mc.(target) ms reg) false) ++
             word_to_bytes ad false) \/
     (exists t, s = ExtCall t /\
        ALOOKUP mc.(mmio_info) n = NONE /\
        read_ffi_bytearrays mc ms = (SOME conf, SOME ws))) /\
    s <> ExtCall (strlit []) /\ s = EL n mc.(ffi_names).
Proof.
  unfold mstep, apply_oracle. split.
  - intros H.
    destruct (classical_dec _) as [K1|K1] in H.
    { destruct (classical_dec _) in H; [|discriminate H]. destruct (classical_dec _) in H; discriminate H. }
    destruct (decide _) as [K2|K2] in H; [destruct (decide _) in H; discriminate H|].
    destruct (decide _) as [K3|K3] in H; [discriminate H|].
    do 3 (split; [assumption|]).
    destruct (find_index _ _ _) as [i|] eqn:Ei; [|discriminate H].
    destruct (EL i _) as [nm|op] eqn:En.
    + destruct (ALOOKUP _ _) eqn:El; [discriminate H|].
      destruct (read_ffi_bytearrays mc ms) as [[bs|] [bs2|]] eqn:Er; try discriminate H.
      destruct (decide _) as [K4|K4] in H; [discriminate H|]. injection H as <- <- <- <-.
      split; [reflexivity|]. split; [right; right; exists nm; auto|]. split; [exact K4|congruence].
    + destruct (ALOOKUP _ _) as [[nb [ad [rg pc']]]|] eqn:El; [|discriminate H].
      destruct op, ad as [r off]; destruct (classical_dec _) as [K4|] in H; try discriminate H;
        destruct K4 as (K4 & K5 & K6); injection H as <- <- <- <-;
        (split; [reflexivity|]); (split; [|split; [discriminate|congruence]]).
      * left. split; [reflexivity|]. exists nb, (get_reg mc.(target) ms r + off)%w, r, off, rg, pc'. repeat split; assumption.
      * right; left. split; [reflexivity|]. exists nb, (get_reg mc.(target) ms r + off)%w, r, off, rg, pc'. repeat split; assumption.
  - intros (K1 & K2 & K3 & Ei & D & Hs & ->).
    destruct (classical_dec _) as [K|_]; [contradiction|].
    destruct (decide _) as [K|_]; [contradiction|]. destruct (decide _) as [K|_]; [contradiction|].
    rewrite Ei.
    destruct D as [(E & nb & ad & r & off & rg & pc' & El & -> & D1 & D2 & D3 & -> & ->)
                  |[(E & nb & ad & r & off & rg & pc' & El & -> & D1 & D2 & D3 & -> & ->)
                   |(t & E & El & Er)]].
    + rewrite E, El. destruct (classical_dec _) as [K|K]; [reflexivity|destruct K; auto].
    + rewrite E, El. destruct (classical_dec _) as [K|K]; [reflexivity|destruct K; auto].
    + destruct (decide (EL n (ffi_names mc) = _)) as [K|_]; [contradiction|]. rewrite E, El, Er. reflexivity.
Qed.

(** ** [eval_to'] *)

Local Abbreviation next_node :=
  (itree_next (list word8) (ffiname * (list word8 * list word8)) result (machine_config a B C * B)).

Definition eval_to' (k : N) mc ms : next_node * (machine_config a B C * B) :=
  num_rec (fun mc ms => (Div', (mc, ms)))
    (fun _ rec mc ms =>
       match mstep mc ms with
       | Stop r mc' => (Ret' r, (mc', ms))
       | Run mc' ms' => rec mc' ms'
       | Call s conf ws n =>
           (Vis' (s, (conf, ws)) (ffi_cont mc ms n), (set_ffi_interfer (shift_seq 1 mc.(ffi_interfer)) mc, ms))
       end) k mc ms.

Lemma eval_to'_SUC k mc ms :
  eval_to' (N.succ k) mc ms =
  match mstep mc ms with
  | Stop r mc' => (Ret' r, (mc', ms))
  | Run mc' ms' => eval_to' k mc' ms'
  | Call s conf ws n =>
      (Vis' (s, (conf, ws)) (ffi_cont mc ms n), (set_ffi_interfer (shift_seq 1 mc.(ffi_interfer)) mc, ms))
  end.
Proof. unfold eval_to'. rewrite num_rec_SUC. reflexivity. Qed.

(*! HOL "cakeml/compiler/backend/semantics/target_itreePropsScript.sml" "eval_to'_def" *)
Theorem eval_to'_def : forall k mc ms,
  eval_to' k mc ms =
  if k =? 0 then (Div', (mc, ms))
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
            eval_to' (k - 1) mc ms2
          else
            (Ret' Error, (mc, ms))
      else (Ret' Error, (mc, ms))
    else if decide (get_pc mc.(target) ms = mc.(halt_pc)) then
      (if decide (get_reg mc.(target) ms mc.(ptr_reg) = n2w 0)
       then (Ret' Termination, (mc, ms)) else (Ret' OutOfMemory, (mc, ms)))
    else if decide (get_pc mc.(target) ms = mc.(ccache_pc)) then
      let '(ms1, new_oracle) :=
        apply_oracle mc.(ccache_interfer)
          (get_reg mc.(target) ms mc.(ptr_reg),
           (get_reg mc.(target) ms mc.(len_reg),
            ms)) in
      let mc := set_ccache_interfer new_oracle mc in
        eval_to' (k - 1) mc ms1
    else
      match find_index (get_pc mc.(target) ms) mc.(ffi_entry_pcs) 0 with
      | NONE => (Ret' Error, (mc, ms))
      | SOME ffi_index =>
          match EL ffi_index mc.(ffi_names) with
          | SharedMem op =>
              match ALOOKUP mc.(mmio_info) ffi_index with
              | NONE => (Ret' Error, (mc, ms))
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
                          let mc1 := set_ffi_interfer (shift_seq 1 mc.(ffi_interfer)) mc in
                          (Vis' (SharedMem MappedRead, ([nb], (word_to_bytes ad false)))
                            (fun new_bytes => (mc1, mc.(ffi_interfer) 0 (ffi_index, (new_bytes, ms)))), (mc1, ms))
                        else (Ret' Error, (mc, ms))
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
                          let mc1 := set_ffi_interfer (shift_seq 1 mc.(ffi_interfer)) mc in
                          (Vis' (SharedMem MappedWrite, ([nb], ((let w := get_reg mc.(target) ms reg in if decide (nb = n2w 0) then word_to_bytes w false else word_to_bytes_aux (w2n nb) w false) ++ word_to_bytes ad false)))
                            (fun new_bytes => (mc1, mc.(ffi_interfer) 0 (ffi_index, (new_bytes, ms)))), (mc1, ms))
                        else (Ret' Error, (mc, ms))
                  end
              end
              end
          | ExtCall _ =>
              match ALOOKUP mc.(mmio_info) ffi_index with
              | SOME _ => (Ret' Error, (mc, ms))
              | NONE =>
                  match read_ffi_bytearrays mc ms with
                  | (SOME bytes, SOME bytes2) =>
                      let mc1 := set_ffi_interfer (shift_seq 1 mc.(ffi_interfer)) mc in
                        if decide (EL ffi_index mc.(ffi_names) = ExtCall (strlit [])) then
                          eval_to' (k - 1) mc1 (mc.(ffi_interfer) 0 (ffi_index, (bytes2, ms)))
                        else (Vis' (EL ffi_index mc.(ffi_names), (bytes, bytes2))
                            (fun new_bytes => (mc1, mc.(ffi_interfer) 0 (ffi_index, (new_bytes, ms)))), (mc1, ms))
                  | _ => (Ret' Error, (mc, ms))
                  end
              end
          end
      end.
Proof.
  intros k mc ms. destruct k as [|k _] using N.peano_ind; [reflexivity|].
  rewrite eval_to'_SUC, (proj2 (N.eqb_neq (N.succ k) 0)) by lia.
  replace (N.succ k - 1) with k by lia. unfold mstep, apply_oracle, ffi_cont. split_all; congruence.
Qed.

(*! HOL "cakeml/compiler/backend/semantics/target_itreePropsScript.sml" "eval_to'_0" *)
Theorem eval_to'_0 : forall mc ms, eval_to' 0 mc ms = (Div', (mc, ms)).
Proof. reflexivity. Qed.

(*! HOL "cakeml/compiler/backend/semantics/target_itreePropsScript.sml" "eval_to_eval_to'" *)
Theorem eval_to_eval_to' : forall k mc ms, eval_to k mc ms = FST (eval_to' k mc ms).
Proof.
  intros k; induction k as [|k IH] using N.peano_ind; intros mc ms; [reflexivity|].
  rewrite eval_to_SUC, eval_to'_SUC. destruct (mstep mc ms); [reflexivity|apply IH|reflexivity].
Qed.

(*! HOL "cakeml/compiler/backend/semantics/target_itreePropsScript.sml" "eval_to'_add_alt" *)
Theorem eval_to'_add_alt : forall mc ms a b,
  eval_to' (a + b) mc ms =
  match eval_to' a mc ms with
  | (Div', (mc', ms')) => eval_to' b mc' ms'
  | res => res
  end.
Proof.
  intros mc ms i j; revert mc ms. induction i as [|i IH] using N.peano_ind; intros mc ms; [reflexivity|].
  rewrite N.add_succ_l, !eval_to'_SUC. destruct (mstep mc ms); [reflexivity|apply IH|reflexivity].
Qed.

(*! HOL "cakeml/compiler/backend/semantics/target_itreePropsScript.sml" "eval_to'_add" *)
Theorem eval_to'_add : forall mc ms a b,
  eval_to' (a + b) mc ms =
  match eval_to' b mc ms with
  | (Div', (mc', ms')) => eval_to' a mc' ms'
  | res => res
  end.
Proof. intros mc ms i j. rewrite N.add_comm. apply eval_to'_add_alt. Qed.

(*! HOL "cakeml/compiler/backend/semantics/target_itreePropsScript.sml" "eval_to'_step" *)
Theorem eval_to'_step : forall mc ms n,
  eval_to' 0 mc ms = (Div', (mc, ms)) /\
  eval_to' (N.succ n) mc ms =
  match eval_to' 1 mc ms with
  | (Div', (mc', ms')) => eval_to' n mc' ms'
  | res => res
  end.
Proof. intros. split; [reflexivity|]. rewrite <- N.add_1_l. apply eval_to'_add_alt. Qed.

(*! HOL "cakeml/compiler/backend/semantics/target_itreePropsScript.sml" "eval_to'_step_alt" *)
Theorem eval_to'_step_alt : forall mc ms n,
  eval_to' 0 mc ms = (Div', (mc, ms)) /\
  eval_to' (N.succ n) mc ms =
  match eval_to' n mc ms with
  | (Div', (mc', ms')) => eval_to' 1 mc' ms'
  | res => res
  end.
Proof. intros. split; [reflexivity|]. rewrite <- N.add_1_r. apply eval_to'_add_alt. Qed.

(*! HOL "cakeml/compiler/backend/semantics/target_itreePropsScript.sml" "eval_to'_add_clock" *)
Theorem eval_to'_add_clock : forall k mc ms res k',
  eval_to' k mc ms = res /\ FST res <> Div' /\ k <= k' -> eval_to' k' mc ms = res.
Proof.
  intros k mc ms res k' (H & N0 & L). replace k' with (k + (k' - k)) by lia. rewrite eval_to'_add_alt, H.
  destruct res as [[r| |e f] [mc' ms']]; [reflexivity|destruct (N0 eq_refl)|reflexivity].
Qed.

(*! HOL "cakeml/compiler/backend/semantics/target_itreePropsScript.sml" "eval_to'_agree" *)
Theorem eval_to'_agree : forall k mc ms res1 res2 k',
  eval_to' k mc ms = res1 /\ eval_to' k' mc ms = res2 /\
  FST res1 <> Div' /\ FST res2 <> Div' -> res1 = res2.
Proof.
  intros k mc ms res1 res2 k' (H1 & H2 & N1 & N2). destruct (N.le_ge_cases k k') as [L|L].
  - rewrite <- H2. symmetry. exact (eval_to'_add_clock _ _ _ _ _ (conj H1 (conj N1 L))).
  - rewrite <- H1. exact (eval_to'_add_clock _ _ _ _ _ (conj H2 (conj N2 L))).
Qed.

(*! HOL "cakeml/compiler/backend/semantics/target_itreePropsScript.sml" "eval_to'_remove_clock" *)
Theorem eval_to'_remove_clock : forall k mc ms res k',
  eval_to' k mc ms = res /\ FST res = Div' /\ k' <= k -> FST (eval_to' k' mc ms) = Div'.
Proof.
  intros k mc ms res k' (H & D & L). apply NNPP. intros N0. apply N0.
  rewrite <- (eval_to'_add_clock k' mc ms (eval_to' k' mc ms) k (conj eq_refl (conj N0 L))), H. exact D.
Qed.

(*! HOL "cakeml/compiler/backend/semantics/target_itreePropsScript.sml" "eval_to'_min" *)
Theorem eval_to'_min : forall {F : Type} k mc (ffi : F) ms res,
  eval_to' k mc ms = res /\ FST res <> Div' ->
  exists k', k' <= k /\ eval_to' k' mc ms = res /\
    forall m, m < k' -> exists mc' ms', eval_to' m mc ms = (Div', (mc', ms')).
Proof.
  intros F k mc ffi ms res; induction k as [|k IH] using N.peano_ind; intros [H N0].
  { subst res. destruct (N0 eq_refl). }
  destruct (classic (FST (eval_to' k mc ms) = Div')) as [D|D].
  - exists (N.succ k). split; [lia|]. split; [exact H|]. intros m L.
    assert (Dm : FST (eval_to' m mc ms) = Div').
    { apply (eval_to'_remove_clock k mc ms (eval_to' k mc ms) m). split; [reflexivity|]. split; [exact D|lia]. }
    destruct (eval_to' m mc ms) as [x [mc' ms']]. cbn in Dm. subst x. eauto.
  - assert (E : eval_to' (N.succ k) mc ms = eval_to' k mc ms).
    { apply (eval_to'_add_clock k). split; [reflexivity|]. split; [exact D|lia]. }
    rewrite E in H. destruct (IH (conj H N0)) as (k' & L & K). exists k'. split; [lia|exact K].
Qed.

(*! HOL "cakeml/compiler/backend/semantics/target_itreePropsScript.sml" "eval_to'_Ret_FinalFFI" *)
Theorem eval_to'_Ret_FinalFFI : forall k mc ms p out mc' ms',
  eval_to' k mc ms <> (Ret' (FinalFFI p out), (mc', ms')).
Proof.
  intros k; induction k as [|k IH] using N.peano_ind; intros mc ms p out mc' ms'; [discriminate|].
  rewrite eval_to'_SUC. destruct (mstep mc ms) as [r mc1|mc1 ms1|s conf ws n] eqn:E; [|apply IH|discriminate].
  intros H. injection H as -> _ _. exact (mstep_Stop _ _ _ _ E _ _ eq_refl).
Qed.

(*! HOL "cakeml/compiler/backend/semantics/target_itreePropsScript.sml" "eval_to'_1_Vis" *)
Theorem eval_to'_1_Vis : forall mc ms s conf ws f mc' ms',
  eval_to' 1 mc ms = (Vis' (s, (conf, ws)) f, (mc', ms')) <->
    get_pc mc.(target) ms NOTIN (mc.(prog_addresses) DIFF set mc.(ffi_entry_pcs)) /\
    get_pc mc.(target) ms <> mc.(halt_pc) /\
    get_pc mc.(target) ms <> mc.(ccache_pc) /\
    exists n,
      find_index (get_pc mc.(target) ms) mc.(ffi_entry_pcs) 0 = SOME n /\
      ((s = SharedMem MappedRead /\
        exists nb ad r off reg pc',
          ALOOKUP mc.(mmio_info) n = SOME (nb, (Addr r off, (reg, pc'))) /\
          ad = (get_reg mc.(target) ms r + off)%w /\
          (if decide (nb = n2w 0) then (w2n ad MOD (dimindex a DIV 8)) = 0 else True) /\
          ad IN mc.(shared_addresses) /\
          is_valid_mapped_read (get_pc mc.(target) ms) nb (Addr r off) reg
            pc' mc.(target) ms mc.(prog_addresses) /\
          conf = [nb] /\
          ws = word_to_bytes ad false) \/
       (s = SharedMem MappedWrite /\
        exists nb ad r off reg pc',
          ALOOKUP mc.(mmio_info) n = SOME (nb, (Addr r off, (reg, pc'))) /\
          ad = (get_reg mc.(target) ms r + off)%w /\
          (if decide (nb = n2w 0) then (w2n ad MOD (dimindex a DIV 8)) = 0 else True) /\
          ad IN mc.(shared_addresses) /\
          is_valid_mapped_write (get_pc mc.(target) ms) nb (Addr r off) reg
            pc' mc.(target) ms mc.(prog_addresses) /\
          conf = [nb] /\
          ws = (if decide (nb = n2w 0) then word_to_bytes (get_reg mc.(target) ms reg) false
                else word_to_bytes_aux (w2n nb) (get_reg mc.(target) ms reg) false) ++
               word_to_bytes ad false) \/
       (exists t, s = ExtCall t /\
          ALOOKUP mc.(mmio_info) n = NONE /\
          read_ffi_bytearrays mc ms = (SOME conf, SOME ws))) /\
      s <> ExtCall (strlit []) /\ s = EL n mc.(ffi_names) /\
      mc' = set_ffi_interfer (shift_seq 1 mc.(ffi_interfer)) mc /\ ms' = ms /\
      f = (fun new_bytes => (mc', mc.(ffi_interfer) 0 (n, (new_bytes, ms)))).
Proof.
  intros mc ms s conf ws f mc' ms'. change 1 with (N.succ 0). rewrite eval_to'_SUC. split.
  - destruct (mstep mc ms) as [r mc1|mc1 ms1|s1 conf1 ws1 n] eqn:E; [discriminate|discriminate|].
    intros H. injection H as <- <- <- <- <- <-.
    apply mstep_Call in E as (K1 & K2 & K3 & Ei & D & Hs & Hn).
    do 3 (split; [assumption|]). exists n. do 4 (split; [assumption|]). repeat split.
  - intros (K1 & K2 & K3 & n & Ei & D & Hs & Hn & -> & -> & ->).
    rewrite (proj2 (mstep_Call mc ms s conf ws n)); [reflexivity|]. repeat (split; [assumption|]). exact Hn.
Qed.

(** ** [eval] *)

(** [eval] is the outcome at any large enough clock. *)
Lemma eval_SOME k mc ms : FST (eval_to' k mc ms) <> Div' -> eval (mc, ms) = FST (eval_to' k mc ms).
Proof.
  intros H. unfold eval. destruct (some _) as [k'|] eqn:E.
  - apply some_SOME in E. rewrite eval_to_eval_to' in E |- *. f_equal.
    exact (eval_to'_agree k' mc ms _ _ k (conj eq_refl (conj eq_refl (conj E H)))).
  - destruct (some_NONE _ E k). rewrite eval_to_eval_to'. exact H.
Qed.

Lemma eval_NONE mc ms : (forall k, FST (eval_to' k mc ms) = Div') -> eval (mc, ms) = Div'.
Proof.
  intros H. unfold eval. destruct (some _) as [k|]; [|reflexivity]. rewrite eval_to_eval_to'. apply H.
Qed.

Lemma eval_iff mc ms x : x <> Div' -> (eval (mc, ms) = x <-> exists k, FST (eval_to' k mc ms) = x).
Proof.
  intros Hx. split.
  - intros H. apply NNPP. intros N0. apply Hx. rewrite <- H. apply eval_NONE. intros k. apply NNPP. intros K.
    apply N0. exists k. rewrite <- H. symmetry. apply eval_SOME, K.
  - intros [k <-]. apply eval_SOME, Hx.
Qed.

Lemma eval_Div_iff mc ms : eval (mc, ms) = Div' <-> forall k, FST (eval_to' k mc ms) = Div'.
Proof.
  split; [|apply eval_NONE]. intros H k. apply NNPP. intros K. apply K. rewrite <- (eval_SOME k mc ms K). exact H.
Qed.

(*! HOL "cakeml/compiler/backend/semantics/target_itreePropsScript.sml" "eval_prefix" *)
Theorem eval_prefix : forall k mc ms mc' ms',
  eval_to' k mc ms = (Div', (mc', ms')) -> eval (mc, ms) = eval (mc', ms').
Proof.
  intros k mc ms mc' ms' H.
  assert (S1 : forall j, eval_to' (k + j) mc ms = eval_to' j mc' ms').
  { intros j. rewrite eval_to'_add_alt, H. reflexivity. }
  destruct (classic (forall j, FST (eval_to' j mc' ms') = Div')) as [D|D].
  - rewrite (eval_NONE mc' ms' D). apply eval_NONE. intros j.
    apply (eval_to'_remove_clock (k + j) mc ms (eval_to' (k + j) mc ms) j).
    split; [reflexivity|]. split; [rewrite S1; apply D|lia].
  - apply not_all_ex_not in D as [j D]. rewrite (eval_SOME j mc' ms' D), <- S1.
    apply eval_SOME. rewrite S1. exact D.
Qed.

Lemma eval_mstep mc ms :
  eval (mc, ms) =
  match mstep mc ms with
  | Stop r _ => Ret' r
  | Run mc' ms' => eval (mc', ms')
  | Call s conf ws n => Vis' (s, (conf, ws)) (ffi_cont mc ms n)
  end.
Proof.
  pose proof (eval_to'_SUC 0 mc ms) as H. destruct (mstep mc ms) as [r mc'|mc' ms'|s conf ws n].
  - rewrite (eval_SOME (N.succ 0)); rewrite H; [reflexivity|discriminate].
  - exact (eval_prefix _ _ _ _ _ H).
  - rewrite (eval_SOME (N.succ 0)); rewrite H; [reflexivity|discriminate].
Qed.

(*! HOL "cakeml/compiler/backend/semantics/target_itreePropsScript.sml" "eval" *)
Theorem eval_thm : forall mc ms,
  eval (mc, ms) =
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
            eval (mc, ms2)
          else
            Ret' Error
      else Ret' Error
    else if decide (get_pc mc.(target) ms = mc.(halt_pc)) then
      (if decide (get_reg mc.(target) ms mc.(ptr_reg) = n2w 0)
       then Ret' Termination else Ret' OutOfMemory)
    else if decide (get_pc mc.(target) ms = mc.(ccache_pc)) then
      let '(ms1, new_oracle) :=
        apply_oracle mc.(ccache_interfer)
          (get_reg mc.(target) ms mc.(ptr_reg),
           (get_reg mc.(target) ms mc.(len_reg),
            ms)) in
      let mc := set_ccache_interfer new_oracle mc in
        eval (mc, ms1)
    else
      match find_index (get_pc mc.(target) ms) mc.(ffi_entry_pcs) 0 with
      | NONE => Ret' Error
      | SOME ffi_index =>
          match EL ffi_index mc.(ffi_names) with
          | SharedMem op =>
              match ALOOKUP mc.(mmio_info) ffi_index with
              | NONE => Ret' Error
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
                          let mc1 := set_ffi_interfer (shift_seq 1 mc.(ffi_interfer)) mc in
                          Vis' (SharedMem MappedRead, ([nb], (word_to_bytes ad false)))
                            (fun new_bytes => (mc1, mc.(ffi_interfer) 0 (ffi_index, (new_bytes, ms))))
                        else Ret' Error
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
                          let mc1 := set_ffi_interfer (shift_seq 1 mc.(ffi_interfer)) mc in
                          Vis' (SharedMem MappedWrite, ([nb], ((let w := get_reg mc.(target) ms reg in if decide (nb = n2w 0) then word_to_bytes w false else word_to_bytes_aux (w2n nb) w false) ++ word_to_bytes ad false)))
                            (fun new_bytes => (mc1, mc.(ffi_interfer) 0 (ffi_index, (new_bytes, ms))))
                        else Ret' Error
                  end
              end
              end
          | ExtCall _ =>
              match ALOOKUP mc.(mmio_info) ffi_index with
              | SOME _ => Ret' Error
              | NONE =>
                  match read_ffi_bytearrays mc ms with
                  | (SOME bytes, SOME bytes2) =>
                      let mc1 := set_ffi_interfer (shift_seq 1 mc.(ffi_interfer)) mc in
                        if decide (EL ffi_index mc.(ffi_names) = ExtCall (strlit [])) then
                          eval (mc1, mc.(ffi_interfer) 0 (ffi_index, (bytes2, ms)))
                        else Vis' (EL ffi_index mc.(ffi_names), (bytes, bytes2))
                            (fun new_bytes => (mc1, mc.(ffi_interfer) 0 (ffi_index, (new_bytes, ms))))
                  | _ => Ret' Error
                  end
              end
          end
      end.
Proof.
  intros mc ms. rewrite eval_mstep. unfold mstep, apply_oracle, ffi_cont. split_all; congruence.
Qed.

(*! HOL "cakeml/compiler/backend/semantics/target_itreePropsScript.sml" "eval_alt_def" *)
Theorem eval_alt_def : forall mc ms,
  eval (mc, ms) =
  match some (fun k => forall mc' ms', eval_to' k mc ms <> (Div', (mc', ms'))) with
  | NONE => Div'
  | SOME k => let '(t, (mc', ms')) := eval_to' k mc ms in t
  end.
Proof.
  intros mc ms.
  assert (K : forall k, (forall mc' ms', eval_to' k mc ms <> (Div', (mc', ms'))) <-> FST (eval_to' k mc ms) <> Div').
  { intros k. destruct (eval_to' k mc ms) as [x [mc1 ms1]]; cbn. split.
    - intros H ->. exact (H _ _ eq_refl).
    - intros H mc' ms' E. injection E as -> _ _. exact (H eq_refl). }
  destruct (some _) as [k|] eqn:E.
  - apply some_SOME in E. apply K in E. rewrite (eval_SOME k mc ms E).
    destruct (eval_to' k mc ms) as [x [mc1 ms1]]; reflexivity.
  - apply eval_NONE. intros k. apply NNPP. intros N0. apply (some_NONE _ E k), K, N0.
Qed.
End Props.
