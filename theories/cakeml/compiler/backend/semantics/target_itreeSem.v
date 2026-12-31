(** * CakeML [target_itreeSem]: interaction-tree semantics of the target machine

    Port of [cakeml/compiler/backend/semantics/target_itreeSemScript.sml]:
    the machine code run as an interaction tree ([machine_sem_itree]).  Where
    [targetSem.evaluate] asks an FFI oracle, the tree has a [Vis] node with
    one branch for every answer.

    - [machine_config], its fields and [set_<f>], the right-nested tuples and
      the classical conditions are as in [targetSem.v].
    - All of HOL's functions here and in [target_itreeProps] /
      [target_itreeEquiv] repeat one case analysis on the machine state.
      Galette states it once, as [mstep] (untagged): the machine stops, runs
      on silently, or calls the FFI.  [eval_to] iterates [mstep] ([num_rec]
      on the clock); HOL's defining equation is [eval_to_def].
    - [eval] and [machine_sem_itree] take the pair [(mc, ms)], as in HOL.
    - The overload [get_ffi_string] (unused in the script) is not ported. *)

From Galette Require Import Base.
From Galette.HOL.src.num.theories Require Import arithmetic.
From Galette.HOL.src.n_bit Require Import words alignment byte.
From Galette.HOL.src.list.src Require Import list.
From Galette.HOL.src.list.src.list Require Import list_to_set.
From Galette.HOL.src.coretypes Require Import option.
From Galette.HOL.src.pred_set.src Require Import pred_set.
From Galette.HOL.src.finite_maps Require Import alist.
From Galette.HOL.src.coalgebras Require Import llist.
From Galette.cakeml.basis.pure Require Import mlstring.
From Galette.cakeml.misc Require Import misc.
From Galette.cakeml.semantics.ffi Require Import ffi.
From Galette.cakeml.compiler.encoders.asm Require Import asm asmProps.
From Galette.cakeml.compiler.backend.semantics Require Import targetSem.
(* after [asm], which has its own [Div] *)
From Galette.HOL.src.coalgebras Require Import itree.
Open Scope N_scope.

(*! HOL "cakeml/compiler/backend/semantics/target_itreeSemScript.sml" "result" *)
Inductive result : Type :=
| Termination : result
| OutOfMemory : result
| Error : result
| FinalFFI : ffiname * (list word8 * list word8) -> ffi_outcome -> result.

#[global] Instance result_inhabited : Inhabited result := Error.

(** Case analysis on everything a goal branches on. *)
Ltac split_all :=
  repeat match goal with
         | |- context [match ?x with _ => _ end] =>
             lazymatch x with
             | context [match _ with _ => _ end] => fail
             | _ => destruct x eqn:?
             end
         end.

Section Sem.
Context {a : N} {B C : Type}.
Implicit Types (mc : machine_config a B C) (ms : B).

(** What the machine does in one step: stop (with the configuration at that
    point), run on, or call the FFI entry [n]. *)
Inductive mstep_result : Type :=
| Stop : result -> machine_config a B C -> mstep_result
| Run : machine_config a B C -> B -> mstep_result
| Call : ffiname -> list word8 -> list word8 -> N -> mstep_result.

(** The machine after the FFI entry [n] has answered [new_bytes]. *)
Definition ffi_cont mc ms (n : N) (new_bytes : list word8) : machine_config a B C * B :=
  (set_ffi_interfer (shift_seq 1 mc.(ffi_interfer)) mc, mc.(ffi_interfer) 0 (n, (new_bytes, ms))).

Definition mstep mc ms : mstep_result :=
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
            Run mc ms2
          else
            Stop Error mc
      else Stop Error mc
    else if decide (get_pc mc.(target) ms = mc.(halt_pc)) then
      (if decide (get_reg mc.(target) ms mc.(ptr_reg) = n2w 0)
       then Stop Termination mc else Stop OutOfMemory mc)
    else if decide (get_pc mc.(target) ms = mc.(ccache_pc)) then
      let '(ms1, new_oracle) :=
        apply_oracle mc.(ccache_interfer)
          (get_reg mc.(target) ms mc.(ptr_reg),
           (get_reg mc.(target) ms mc.(len_reg),
            ms)) in
      let mc := set_ccache_interfer new_oracle mc in
        Run mc ms1
    else
      match find_index (get_pc mc.(target) ms) mc.(ffi_entry_pcs) 0 with
      | NONE => Stop Error mc
      | SOME ffi_index =>
          match EL ffi_index mc.(ffi_names) with
          | SharedMem op =>
              match ALOOKUP mc.(mmio_info) ffi_index with
              | NONE => Stop Error mc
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
                          Call (SharedMem MappedRead) [nb] (word_to_bytes ad false) ffi_index
                        else Stop Error mc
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
                          Call (SharedMem MappedWrite) [nb] ((let w := get_reg mc.(target) ms reg in if decide (nb = n2w 0) then word_to_bytes w false else word_to_bytes_aux (w2n nb) w false) ++ word_to_bytes ad false) ffi_index
                        else Stop Error mc
                  end
              end
              end
          | ExtCall _ =>
              match ALOOKUP mc.(mmio_info) ffi_index with
              | SOME _ => Stop Error mc
              | NONE =>
                  match read_ffi_bytearrays mc ms with
                  | (SOME bytes, SOME bytes2) =>
                      if decide (EL ffi_index mc.(ffi_names) = ExtCall (strlit [])) then
                        Run (set_ffi_interfer (shift_seq 1 mc.(ffi_interfer)) mc) (mc.(ffi_interfer) 0 (ffi_index, (bytes2, ms)))
                      else Call (EL ffi_index mc.(ffi_names)) bytes bytes2 ffi_index
                  | _ => Stop Error mc
                  end
              end
          end
      end.

Local Abbreviation next_node :=
  (itree_next (list word8) (ffiname * (list word8 * list word8)) result (machine_config a B C * B)).

Definition eval_to (k : N) mc ms : next_node :=
  num_rec (fun _ _ => Div')
    (fun _ rec mc ms =>
       match mstep mc ms with
       | Stop r _ => Ret' r
       | Run mc' ms' => rec mc' ms'
       | Call s conf ws n => Vis' (s, (conf, ws)) (ffi_cont mc ms n)
       end) k mc ms.

Lemma eval_to_SUC k mc ms :
  eval_to (N.succ k) mc ms =
  match mstep mc ms with
  | Stop r _ => Ret' r
  | Run mc' ms' => eval_to k mc' ms'
  | Call s conf ws n => Vis' (s, (conf, ws)) (ffi_cont mc ms n)
  end.
Proof. unfold eval_to. rewrite num_rec_SUC. reflexivity. Qed.

(*! HOL "cakeml/compiler/backend/semantics/target_itreeSemScript.sml" "eval_to_def" *)
Theorem eval_to_def : forall k mc ms,
  eval_to k mc ms =
  if k =? 0 then Div'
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
            eval_to (k - 1) mc ms2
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
        eval_to (k - 1) mc ms1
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
                          eval_to (k - 1) mc1 (mc.(ffi_interfer) 0 (ffi_index, (bytes2, ms)))
                        else Vis' (EL ffi_index mc.(ffi_names), (bytes, bytes2))
                            (fun new_bytes => (mc1, mc.(ffi_interfer) 0 (ffi_index, (new_bytes, ms))))
                  | _ => Ret' Error
                  end
              end
          end
      end.
Proof.
  intros k mc ms. destruct k as [|k _] using N.peano_ind; [reflexivity|].
  rewrite eval_to_SUC, (proj2 (N.eqb_neq (N.succ k) 0)) by lia.
  replace (N.succ k - 1) with k by lia. unfold mstep, apply_oracle, ffi_cont. split_all; congruence.
Qed.

(*! HOL "cakeml/compiler/backend/semantics/target_itreeSemScript.sml" "eval_def" *)
Definition eval (p : machine_config a B C * B) : next_node :=
  let '(mc, ms) := p in
  match some (fun k => eval_to k mc ms <> Div') with
  | NONE => Div'
  | SOME k => eval_to k mc ms
  end.

(*! HOL "cakeml/compiler/backend/semantics/target_itreeSemScript.sml" "machine_sem_itree_def" *)
Definition machine_sem_itree (p : machine_config a B C * B)
    : itree (ffi_outcome + list word8) (ffiname * (list word8 * list word8)) result :=
  let '(mc, ms) := p in
  itree_unfold_err eval
    (fun '(_, (_, ws)) r => LENGTH ws =? LENGTH r,
     (FinalFFI, fun e => FinalFFI e FFI_failed)) (mc, ms).
End Sem.
