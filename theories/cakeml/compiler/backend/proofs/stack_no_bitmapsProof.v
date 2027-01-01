(** * stackLang programs that do not use the bitmaps

    Galette-only (no HOL original in the reference checkout).  A stackLang
    program that uses neither the bitmaps nor the code and data buffers
    behaves the same for any contents of them, and of the store slots that
    hold their addresses ([semantics_swap]).

    The compiled code may contain one exception, called [stub] here:
    [word_to_stack] always emits the stub for [StoreConsts], which reads the
    bitmaps, also for programs that never call it.  The invariant [no_loc]
    says that the code address of this stub never appears at run time. *)
From Galette Require Import Base Classical.
From Galette.HOL.src.num.theories Require Import arithmetic.
From Galette.HOL.src.list.src Require Import list rich_list.
From Galette.HOL.src.coretypes Require Import option pair.
From Galette.HOL.src.combin Require Import combin.
From Galette.HOL.src.n_bit Require Import words alignment byte.
From Galette.HOL.src.pred_set.src Require Import pred_set.
From Galette.HOL.src.finite_maps Require Import finite_map.
From Galette.HOL.src.finite_maps Require sptree.
From Galette.cakeml.semantics.ffi Require Import ffi.
From Galette.cakeml.compiler.encoders.asm Require Import asm.
From Galette.cakeml.compiler.backend Require Import backend_common stackLang.
From Galette.cakeml.compiler.backend Require wordLang.
From Galette.cakeml.compiler.backend.semantics Require wordSem.
From Galette.cakeml.compiler.backend.semantics Require Import stackSem stackProps.
Import wordLang (word_loc, Word, Loc).
Import wordSem (buffer, mem_store_byte_aux, mem_store_32, write_bytearray).
Open Scope N_scope.

(** The store slots with the addresses of the bitmaps and the buffers. *)
Definition bitmap_slot (name : store_name) : Prop :=
  match name with
  | BitmapBase | BitmapBuffer | BitmapBufferEnd | CodeBuffer | CodeBufferEnd => True
  | _ => False
  end.

Section Syntax.
Context {a : N}.

(** No use of the bitmaps, the buffers and their store slots, and no
    reference to the code address of [stub]. *)
Fixpoint no_bitmaps (stub : N) (p : prog a) : Prop :=
  match p with
  | Get _ name => ~ bitmap_slot name
  | Set_ name _ => ~ bitmap_slot name
  | Alloc _ | StoreConsts _ _ _ | Install _ _ _ _ _ | CodeBufferWrite _ _
  | DataBufferWrite _ _ | BitmapLoad _ _ => False
  | Seq p1 p2 => no_bitmaps stub p1 /\ no_bitmaps stub p2
  | If _ _ _ p1 p2 => no_bitmaps stub p1 /\ no_bitmaps stub p2
  | Loop p => no_bitmaps stub p
  | Call ret dest h =>
      match dest with inl n => n <> stub | inr _ => True end /\
      match ret with
      | NONE => True
      | SOME (p, (_, (_, l2))) => no_bitmaps stub p /\ l2 <> 0
      end /\
      match h with NONE => True | SOME (p, _) => no_bitmaps stub p end
  | JumpLower _ _ dest => dest <> stub
  | RawCall dest => dest <> stub
  | LocValue _ l1 l2 => (l1, l2) <> (stub, 0)
  | _ => True
  end.

Definition no_bitmaps_code (stub : N) (code0 : sptree.spt (prog a)) : Prop :=
  forall n p, sptree.lookup n code0 = SOME p -> n <> stub -> no_bitmaps stub p.

End Syntax.

Section Swap.
Context {a : N} {c ffi_t : Type}.
Implicit Types s t : state a c ffi_t.
Local Open Scope word_scope.

(** Replace the bitmaps, the two buffers and the store. *)
Definition swap (b : list (word a)) cb db st s : state a c ffi_t :=
  set_store_fld st (set_data_buffer db (set_code_buffer cb (set_bitmaps b s))).

Definition same_slots (st1 st2 : fmap store_name (word_loc a)) : Prop :=
  forall name, ~ bitmap_slot name -> FLOOKUP st2 name = FLOOKUP st1 name.

(** The code address of the stub does not occur in the registers and the
    memory, and not in the state. *)
Definition no_loc_mem (stub : N) s : Prop :=
  (forall v, FLOOKUP (regs s) v <> SOME (Loc stub 0)) /\
  (forall ad, memory s ad <> Loc stub 0).

Definition no_loc (stub : N) s : Prop :=
  (forall v, FLOOKUP (regs s) v <> SOME (Loc stub 0)) /\
  (forall v, FLOOKUP (store s) v <> SOME (Loc stub 0)) /\
  (forall ad, memory s ad <> Loc stub 0) /\
  Forall (fun w => w <> Loc stub 0) (stack s).

Lemma inst_swap i b cb db st s :
  inst i (swap b cb db st s) = OPTION_MAP (swap b cb db st) (inst i s).
Proof.
  destruct i as [| | x | m r [ad w] | f]; [| | destruct x as [? ? ? []|? ? ? []| | | | | |]| destruct m | destruct f];
    cbn [inst]; unfold assign, get_fp_var, get_vars, get_var, mem_load, mem_store, swap;
    cbn [word_exp MAP]; stk_fields;
    repeat match goal with
           | |- context [match ?x with _ => _ end] =>
               lazymatch x with
               | context [match _ with _ => _ end] => fail
               | _ => destruct x eqn:?; cbn beta iota zeta
               end
           end; reflexivity.
Qed.

Lemma sh_mem_op_swap op r ad b cb db st s :
  sh_mem_op op r ad (swap b cb db st s) =
  (let '(res, s1) := sh_mem_op op r ad s in (res, swap b cb db st s1)).
Proof.
  destruct op; cbn [sh_mem_op];
    unfold sh_mem_load, sh_mem_store, sh_mem_load_byte, sh_mem_store_byte,
      sh_mem_load16, sh_mem_store16, sh_mem_load32, sh_mem_store32, get_var, swap; stk_fields;
    repeat match goal with
           | |- context [match ?x with _ => _ end] => destruct x eqn:?; cbn beta iota zeta
           end; reflexivity.
Qed.

(** *** [no_loc] is preserved *)

Lemma flookup_upd {K V} `{EqDecision K} (m : fmap K V) k x y :
  (forall v, FLOOKUP m v <> SOME y) -> x <> y -> forall v, FLOOKUP (m |+ (k, x)) v <> SOME y.
Proof. intros Hm Hx v; rewrite FLOOKUP_UPDATE; destruct (decide _); [congruence|apply Hm]. Qed.

Lemma flookup_restrict {K V} `{EqDecision K} (m : fmap K V) P y :
  (forall v, FLOOKUP m v <> SOME y) -> forall v, FLOOKUP (DRESTRICT m P) v <> SOME y.
Proof. intros Hm v; rewrite FLOOKUP_DRESTRICT; destruct (classical_dec _); [apply Hm|discriminate]. Qed.

Lemma byte_aux_no_loc stub m dm be0 (ad : word a) b m1 :
  (forall x, m x <> Loc stub 0) -> mem_store_byte_aux m dm be0 ad b = SOME m1 ->
  forall x, m1 x <> Loc stub 0.
Proof.
  unfold mem_store_byte_aux; intros Hm H x; stk_split H; try discriminate; injection H as <-.
  unfold UPDATE; destruct (decide _); [discriminate|apply Hm].
Qed.

Lemma store_32_no_loc stub m dm be0 (ad : word a) b m1 :
  (forall x, m x <> Loc stub 0) -> mem_store_32 m dm be0 ad b = SOME m1 ->
  forall x, m1 x <> Loc stub 0.
Proof.
  unfold mem_store_32; intros Hm H x; stk_split H; try discriminate; injection H as <-.
  unfold UPDATE; destruct (decide _); [discriminate|apply Hm].
Qed.

Lemma write_bytearray_no_loc stub dm be0 m : (forall x : word a, m x <> Loc stub 0) ->
  forall bs ad x, write_bytearray ad bs m dm be0 x <> Loc stub 0.
Proof.
  intros Hm; induction bs as [|b bs IH]; intros ad; cbn [write_bytearray]; [exact Hm|].
  destruct (mem_store_byte_aux _ _ _ _ _) eqn:E; [|exact Hm].
  exact (byte_aux_no_loc _ _ _ _ _ _ _ (IH _) E).
Qed.

(** *** [swap] and the operations of [evaluate] *)

Section Fields.
Variables (b : list (word a)) (cb : buffer a 8) (db : buffer a a) (st : fmap store_name (word_loc a)).
Notation sw := (swap b cb db st).
Lemma sw_regs s : regs (sw s) = regs s. Proof. reflexivity. Qed.
Lemma sw_store s : store (sw s) = st. Proof. reflexivity. Qed.
Lemma sw_stack s : stack (sw s) = stack s. Proof. reflexivity. Qed.
Lemma sw_stack_space s : stack_space (sw s) = stack_space s. Proof. reflexivity. Qed.
Lemma sw_memory s : memory (sw s) = memory s. Proof. reflexivity. Qed.
Lemma sw_mdomain s : mdomain (sw s) = mdomain s. Proof. reflexivity. Qed.
Lemma sw_use_stack s : use_stack (sw s) = use_stack s. Proof. reflexivity. Qed.
Lemma sw_use_store s : use_store (sw s) = use_store s. Proof. reflexivity. Qed.
Lemma sw_clock s : clock (sw s) = clock s. Proof. reflexivity. Qed.
Lemma sw_code s : code (sw s) = code s. Proof. reflexivity. Qed.
Lemma sw_ffi s : ffi (sw s) = ffi s. Proof. reflexivity. Qed.
Lemma sw_ffi_save_regs s : ffi_save_regs (sw s) = ffi_save_regs s. Proof. reflexivity. Qed.
Lemma sw_be s : be (sw s) = be s. Proof. reflexivity. Qed.
Lemma sw_get_var v s : get_var v (sw s) = get_var v s. Proof. reflexivity. Qed.
Lemma sw_get_var_imm ri s : get_var_imm ri (sw s) = get_var_imm ri s. Proof. destruct ri; reflexivity. Qed.
Lemma sw_set_var v x s : set_var v x (sw s) = sw (set_var v x s). Proof. reflexivity. Qed.
Lemma sw_dec_clock s : dec_clock (sw s) = sw (dec_clock s). Proof. reflexivity. Qed.
Lemma sw_empty_env s : empty_env (sw s) = sw (empty_env s). Proof. reflexivity. Qed.
Lemma sw_set_stack x s : set_stack x (sw s) = sw (set_stack x s). Proof. reflexivity. Qed.
Lemma sw_set_stack_space x s : set_stack_space x (sw s) = sw (set_stack_space x s). Proof. reflexivity. Qed.
Lemma sw_set_memory x s : set_memory x (sw s) = sw (set_memory x s). Proof. reflexivity. Qed.
Lemma sw_set_regs x s : set_regs x (sw s) = sw (set_regs x s). Proof. reflexivity. Qed.
Lemma sw_set_fp_regs x s : set_fp_regs x (sw s) = sw (set_fp_regs x s). Proof. reflexivity. Qed.
Lemma sw_set_ffi x s : set_ffi x (sw s) = sw (set_ffi x s). Proof. reflexivity. Qed.
Lemma sw_set_store n x s :
  set_store n x (sw s) = swap b cb db (st |+ (n, x)) (set_store n x s). Proof. reflexivity. Qed.
End Fields.

Lemma word_exp_swap_add b cb db st s v w :
  word_exp (swap b cb db st s) (wordLang.Op asm.Add [wordLang.Var v; wordLang.Const w]) =
  word_exp s (wordLang.Op asm.Add [wordLang.Var v; wordLang.Const w]).
Proof. reflexivity. Qed.

Lemma word_exp_swap_heap b cb db st s op v : same_slots (store s) st ->
  word_exp (swap b cb db st s) (wordLang.Op op [wordLang.Var v; wordLang.Lookup CurrHeap]) =
  word_exp s (wordLang.Op op [wordLang.Var v; wordLang.Lookup CurrHeap]).
Proof.
  intros H; cbn [word_exp MAP]; rewrite sw_store, sw_regs, (H CurrHeap) by exact (fun H => H).
  reflexivity.
Qed.

Lemma same_slots_upd (st1 st2 : fmap store_name (word_loc a)) n x :
  same_slots st1 st2 -> same_slots (st1 |+ (n, x)) (st2 |+ (n, x)).
Proof.
  intros H m Hm; rewrite !FLOOKUP_UPDATE; destruct (decide _); [reflexivity|exact (H m Hm)].
Qed.

Lemma find_code_no_bitmaps stub {K} (dest : N + K) (rs : fmap K (word_loc a)) (cd : sptree.spt (prog a)) p :
  find_code dest rs cd = SOME p -> no_bitmaps_code stub cd ->
  match dest with inl n => n <> stub | inr _ => True end ->
  (forall v, FLOOKUP rs v <> SOME (Loc stub 0)) -> no_bitmaps stub p.
Proof.
  unfold find_code; intros H Hc Hd Hr; destruct dest as [n|v]; [exact (Hc _ _ H Hd)|].
  specialize (Hr v); destruct (FLOOKUP rs v) as [[w|l m]|]; try discriminate.
  destruct (N.eqb_spec m 0) as [Em|Em]; [subst m|discriminate].
  apply (Hc _ _ H); intros ->; exact (Hr eq_refl).
Qed.

Lemma inst_no_loc_mem stub i s s1 : inst i s = SOME s1 -> no_loc_mem stub s ->
  no_loc_mem stub s1.
Proof.
  intros H (Hr & Hm).
  destruct i as [| | x | m r [ad w] | f]; [| | destruct x | destruct m | destruct f];
    cbn [inst] in H; unfold assign, mem_store, mem_load, get_var, get_fp_var in H; stk_split H; try discriminate;
    repeat match goal with
           | E : (if classical_dec _ then _ else _) = SOME _ |- _ =>
               destruct (classical_dec _); [injection E as <-|discriminate]
           end;
    injection H as <-; unfold no_loc_mem; stk_fields; split; try assumption;
    try (repeat (apply flookup_upd; [|first [discriminate|intros Ex; subst;
                   match goal with E : FLOOKUP (regs s) _ = SOME _ |- _ => exact (Hr _ E) end]]);
         assumption).
  - apply flookup_upd; [exact Hr|apply Hm].
  - intros x; unfold UPDATE; destruct (decide _); [|apply Hm].
    intros ->; match goal with E : FLOOKUP (regs s) _ = SOME _ |- _ => exact (Hr _ E) end.
  - match goal with E : mem_store_byte_aux _ _ _ _ _ = SOME _ |- _ => exact (byte_aux_no_loc _ _ _ _ _ _ _ Hm E) end.
  - match goal with E : mem_store_32 _ _ _ _ _ = SOME _ |- _ => exact (store_32_no_loc _ _ _ _ _ _ _ Hm E) end.
Qed.

Lemma inst_store i s s1 : inst i s = SOME s1 -> store s1 = store s /\ stack s1 = stack s.
Proof.
  intros H.
  destruct i as [| | x | m r [ad w] | f]; [| | destruct x | destruct m | destruct f];
    cbn [inst] in H; unfold assign, mem_store in H; stk_split H; try discriminate;
    repeat match goal with
           | E : (if classical_dec _ then _ else _) = SOME _ |- _ =>
               destruct (classical_dec _); [injection E as <-|discriminate]
           end;
    injection H as <-; split; reflexivity.
Qed.

Lemma inst_no_loc stub i s s1 : inst i s = SOME s1 -> no_loc stub s -> no_loc stub s1.
Proof.
  intros H (Hr & Hst & Hm & Hk).
  destruct (inst_no_loc_mem stub i s s1 H (conj Hr Hm)) as [Hr1 Hm1].
  destruct (inst_store i s s1 H) as [E1 E2].
  unfold no_loc; rewrite E1, E2; repeat split; assumption.
Qed.

Lemma sh_mem_op_no_loc stub op r ad s res s1 : sh_mem_op op r ad s = (res, s1) ->
  no_loc stub s -> no_loc stub s1.
Proof.
  intros H (Hr & Hst & Hm & Hk).
  destruct op; cbn [sh_mem_op] in H;
    unfold sh_mem_load, sh_mem_store, sh_mem_load_byte, sh_mem_store_byte,
      sh_mem_load16, sh_mem_store16, sh_mem_load32, sh_mem_store32, get_var in H;
    stk_split H; injection H as <- <-; unfold no_loc; stk_fields;
    (split; [|split; [exact Hst|split; [exact Hm|exact Hk]]]); try assumption;
    (apply flookup_upd; [exact Hr|discriminate]).
Qed.

Lemma Forall_LUPDATE {A} (P : A -> Prop) x : P x -> forall l n, Forall P l -> Forall P (LUPDATE x n l).
Proof.
  intros Hx; induction l as [|y l IH]; intros n H; [destruct n; exact H|].
  inversion H as [|? ? Hy Hl]; subst.
  cbn [LUPDATE]; destruct (n =? 0)%N; constructor; auto.
Qed.

Lemma Forall_EL {A} `{Inhabited A} (P : A -> Prop) : forall l n, Forall P l -> (n < LENGTH l)%N -> P (EL n l).
Proof.
  intros l n Hl Hn; rewrite Forall_forall in Hl; apply Hl.
  rewrite EL_nth by exact Hn; apply nth_In; rewrite LENGTH_length in Hn; lia.
Qed.

(** The stub's address is not written by a program without bitmaps, and the
    evaluation does not depend on the swapped parts of the state. *)
Definition swap_ok stub (x : prog a * state a c ffi_t) (r : option (result a)) s1 : Prop :=
  let '(p, s) := x in
  no_bitmaps stub p -> no_bitmaps_code stub (code s) -> no_loc stub s ->
  no_loc stub s1 /\ code s1 = code s /\
  forall b cb db st, same_slots (store s) st ->
    exists st1, evaluate (p, swap b cb db st s) = (r, swap b cb db st1 s1) /\
                same_slots (store s1) st1.

Lemma no_loc_dec_clock stub s : no_loc stub s -> no_loc stub (dec_clock s).
Proof. exact (fun H => H). Qed.

Lemma no_loc_empty_env stub s : no_loc stub s -> no_loc stub (empty_env s).
Proof.
  intros (Hr & Hst & Hm & Hk); unfold no_loc; stk_fields.
  repeat split; try assumption; [intros v; discriminate|constructor].
Qed.

Lemma no_loc_set_var stub v x s : x <> Loc stub 0 -> no_loc stub s -> no_loc stub (set_var v x s).
Proof.
  intros Hx (Hr & Hst & Hm & Hk); unfold no_loc; stk_fields.
  repeat split; try assumption; apply flookup_upd; assumption.
Qed.

Lemma no_loc_set_store stub v x s : x <> Loc stub 0 -> no_loc stub s -> no_loc stub (set_store v x s).
Proof.
  intros Hx (Hr & Hst & Hm & Hk); unfold no_loc; stk_fields.
  repeat split; try assumption; apply flookup_upd; assumption.
Qed.

Lemma no_loc_get_var stub v x s : get_var v s = SOME x -> no_loc stub s -> x <> Loc stub 0.
Proof. intros H (Hr & _) ->; exact (Hr _ H). Qed.

Lemma no_loc_EL stub n s : (n < LENGTH (stack s))%N -> no_loc stub s -> EL n (stack s) <> Loc stub 0.
Proof. intros Hn (_ & _ & _ & Hk); exact (Forall_EL _ _ _ Hk Hn). Qed.

Lemma no_loc_LUPDATE stub n x s : x <> Loc stub 0 -> no_loc stub s ->
  no_loc stub (set_stack (LUPDATE x n (stack s)) s).
Proof.
  intros Hx (Hr & Hst & Hm & Hk); unfold no_loc; stk_fields.
  repeat split; try assumption; apply Forall_LUPDATE; assumption.
Qed.

(** Programs without calls to [evaluate]. *)
Ltac sw_norm :=
  rewrite ?sw_regs, ?sw_store, ?sw_stack, ?sw_stack_space, ?sw_memory, ?sw_mdomain, ?sw_use_stack,
    ?sw_use_store, ?sw_clock, ?sw_code, ?sw_ffi, ?sw_ffi_save_regs, ?sw_be, ?sw_get_var, ?sw_get_var_imm,
    ?sw_dec_clock, ?sw_empty_env, ?sw_set_var, ?sw_set_stack, ?sw_set_stack_space, ?sw_set_memory,
    ?sw_set_regs, ?sw_set_fp_regs, ?sw_set_ffi, ?sw_set_store, ?word_exp_swap_add, ?inst_swap, ?sh_mem_op_swap.

(** Follow in the goal the case splits done in the hypotheses. *)
Ltac follow :=
  repeat (sw_norm; cbn beta iota zeta delta [OPTION_MAP option_map];
          match goal with
          | E : ?x = _ |- context [?x] => rewrite E
          | E : ?x = _ |- context [match ?y with _ => _ end] => change y with x; rewrite E
          end).

Lemma dest_Seq_no_bitmaps stub (q p1 p2 : prog a) :
  dest_Seq q = SOME (p1, p2) -> no_bitmaps stub q -> no_bitmaps stub p2.
Proof. destruct q; try discriminate; intros H [_ Hq]; injection H as _ <-; exact Hq. Qed.

(** Use the induction hypothesis for every recursive call in the hypotheses; [side]
    proves its conditions ... *)
Ltac side :=
  first
    [ assumption | exact Logic.I
    | progress (cbn [no_bitmaps STOP]); side
    | match goal with
      | |- _ /\ _ => split; side
      | |- no_loc _ (dec_clock _) => apply no_loc_dec_clock; side
      | |- no_loc _ (set_var _ _ _) => apply no_loc_set_var; [congruence|side]
      | |- no_bitmaps_code _ (code _) =>
          stk_fields; repeat match goal with E : code _ = _ |- _ => rewrite E end; assumption
      | E : find_code _ _ _ = SOME ?p |- no_bitmaps _ ?p =>
          apply (find_code_no_bitmaps _ _ _ _ _ E); side
      | E : sptree.lookup _ _ = SOME ?q, E1 : dest_Seq ?q = SOME (_, ?p2), Hc : no_bitmaps_code _ _ |- no_bitmaps _ ?p2 =>
          eapply (dest_Seq_no_bitmaps _ _ _ _ E1), (Hc _ _ E); assumption
      | |- forall v, FLOOKUP (regs _) v <> _ =>
          match goal with Hn : no_loc _ _ |- _ => exact (proj1 Hn) end
      | |- forall v, FLOOKUP (_ \\ _) v <> _ =>
          let Hv := fresh in
          intros ?; rewrite DOMSUB_FLOOKUP_THM; destruct (decide _); [discriminate|];
          match goal with Hn : no_loc _ _ |- _ => exact (proj1 Hn _) end
      end ].

Ltac use_ih IH stub :=
  repeat match goal with
         | E : evaluate (?p', ?s') = (?r', ?t) |- _ =>
             let Hi := fresh "Hi" in let Hct := fresh "Hct" in let Hnt := fresh "Hnt" in
             pose proof (evaluate_clock p' s' r' t E);
             pose proof (IH (p', s') ltac:(stk_eval_lt) r' t E) as Hi; clear E;
             specialize (Hi ltac:(side) ltac:(side) ltac:(side)); destruct Hi as (Hnt & Hct & Hi)
         end.

(** ... and for the same call in the goal. *)
Ltac rec_follow :=
  repeat first
    [ progress follow
    | rewrite fix_clock_evaluate
    | match goal with
      | Hi : forall b cb db st, same_slots (store ?s') st -> exists st1, evaluate (?p', _) = _ /\ _,
        Hst : same_slots ?st0 ?st |- context [evaluate (?p', swap ?b ?cb ?db ?st ?s')] =>
          let st1 := fresh "st1" in let E := fresh "E" in let Hs := fresh "Hs" in
          destruct (Hi b cb db st Hst) as (st1 & E & Hs); rewrite E; cbn beta iota zeta
      end ].

Ltac rec_case IH stub H :=
  stk_split H; try (injection H as <- <-); subst;
  repeat match goal with
         | E : fix_clock _ (evaluate _) = _ |- _ => rewrite fix_clock_evaluate in E
         end;
  use_ih IH stub;
  (split; [first [assumption|apply no_loc_empty_env; assumption]
          |split; [stk_fields; congruence|intros bm0 cb0 db0 st0 Hst; rewrite evaluate_eqn; cbn [evaluate_body];
             rewrite ?fix_clock_evaluate; rec_follow; eexists; split; [reflexivity|assumption]]]).

Theorem evaluate_swap_ok stub : forall x r s1, evaluate x = (r, s1) -> swap_ok stub x r s1.
Proof.
  intros x; induction x as [[p s] IH] using (well_founded_induction eval_lt_wf).
  intros r s1 H; unfold swap_ok; intros Hp Hc Hn.
  rewrite evaluate_eqn in H.
  destruct p; cbn [evaluate_body no_bitmaps] in H, Hp; try contradiction;
    rewrite ?fix_clock_evaluate in H.
  all: try (stk_split H; injection H as <- <-;
    (split; [|split; [reflexivity|intros bm0 cb0 db0 st0 Hst; rewrite evaluate_eqn; cbn [evaluate_body];
       follow; eexists; split; [reflexivity|first [exact Hst|apply same_slots_upd; exact Hst]]]]);
    first [ exact Hn | apply no_loc_empty_env; exact Hn
          | apply no_loc_set_var; [first [discriminate|eapply no_loc_get_var; eassumption|idtac]|exact Hn]
          | apply no_loc_set_store; [eapply no_loc_get_var; eassumption|exact Hn]]; fail).
  - destruct (inst i s) as [s2|] eqn:E; injection H as <- <-.
    + split; [exact (inst_no_loc _ _ _ _ E Hn)|]. split; [apply (inst_const _ _ _ E)|].
      intros b cb db st Hst; rewrite evaluate_eqn; cbn [evaluate_body]; rewrite inst_swap, E.
      exists st; split; [reflexivity|]. rewrite (proj1 (inst_store _ _ _ E)); exact Hst.
    + split; [exact Hn|]. split; [reflexivity|].
      intros b cb db st Hst; rewrite evaluate_eqn; cbn [evaluate_body]; rewrite inst_swap, E.
      exists st; split; [reflexivity|exact Hst].
  - stk_split H; injection H as <- <-;
    (split; [|split; [reflexivity|intros b cb db st Hst; rewrite evaluate_eqn; cbn [evaluate_body];
       sw_norm; rewrite ?(Hst _ Hp); follow; eexists; split; [reflexivity|exact Hst]]]); try exact Hn.
    apply no_loc_set_var; [intros ->; exact (proj1 (proj2 Hn) _ E0)|exact Hn].
  - destruct (use_store s) eqn:Eu; cbn [negb] in H.
    + destruct (word_exp s _) as [w|] eqn:E; injection H as <- <-;
      (split; [|split; [reflexivity|intros b0 cb db st Hst; rewrite evaluate_eqn; cbn [evaluate_body];
         rewrite sw_use_store, Eu, (word_exp_swap_heap _ _ _ _ _ _ _ Hst), E; exists st; split; [reflexivity|exact Hst]]]);
      [apply no_loc_set_var; [discriminate|exact Hn]|exact Hn].
    + injection H as <- <-; split; [exact Hn|split; [reflexivity|]].
      intros b0 cb db st Hst; rewrite evaluate_eqn; cbn [evaluate_body].
      rewrite sw_use_store, Eu; exists st; split; [reflexivity|exact Hst].
  - destruct Hp as (Hd & Hret & Hh).
    destruct o as [[rh [lr [l1 l2]]]|]; [destruct Hret as [Hret Hl2]|].
    + assert (Hl : Loc l1 l2 <> (Loc stub 0 : word_loc a)) by congruence.
      destruct o0 as [[h [h1 h2]]|]; rec_case IH stub H.
    + rec_case IH stub H.
  - destruct Hp; rec_case IH stub H.
  - destruct Hp; rec_case IH stub H.
  - rec_case IH stub H.
  - rec_case IH stub H.
  - (* FFI *)
    stk_split H; injection H as <- <-;
    (split; [|split; [reflexivity|intros b cb db st Hst; rewrite evaluate_eqn; cbn [evaluate_body];
       follow; eexists; split; [reflexivity|exact Hst]]]); try exact Hn.
    destruct Hn as (Hr & Hs & Hm & Hk); unfold no_loc; stk_fields.
    repeat split; try assumption; [apply flookup_restrict, Hr|apply write_bytearray_no_loc, Hm].
  - (* LocValue *)
    stk_split H; injection H as <- <-;
    (split; [|split; [reflexivity|intros b cb db st Hst; rewrite evaluate_eqn; cbn [evaluate_body];
       rewrite sw_code, E; sw_norm; eexists; split; [reflexivity|exact Hst]]]); try exact Hn.
    apply no_loc_set_var; [congruence|exact Hn].
  - (* ShMemOp *)
    destruct a0 as [ad w].
    destruct (word_exp s _) as [w1|] eqn:E; [destruct (clock s =? 0)%N eqn:E0|].
    1, 3: injection H as <- <-;
      (split; [first [exact Hn|apply no_loc_empty_env, Hn]|split; [reflexivity|intros b cb db st Hst; rewrite evaluate_eqn;
         cbn [evaluate_body]; rewrite word_exp_swap_add, E, ?sw_clock, ?E0;
         exists st; split; [reflexivity|exact Hst]]]).
    split; [exact (sh_mem_op_no_loc _ _ _ _ _ _ _ H Hn)|].
    assert (Hk : code s1 = code s /\ store s1 = store s).
    { destruct m; cbn [sh_mem_op] in H;
        unfold sh_mem_load, sh_mem_store, sh_mem_load_byte, sh_mem_store_byte,
          sh_mem_load16, sh_mem_store16, sh_mem_load32, sh_mem_store32 in H;
        stk_split H; injection H as <- <-; split; reflexivity. }
    split; [exact (proj1 Hk)|]. intros b cb db st Hst; rewrite evaluate_eqn; cbn [evaluate_body].
    rewrite word_exp_swap_add, E, sw_clock, E0, sw_dec_clock, sh_mem_op_swap, H.
    exists st; split; [reflexivity|rewrite (proj2 Hk); exact Hst].
  - (* RawCall *)
    rec_case IH stub H.
  - (* StackStore *)
    stk_split H; injection H as <- <-;
    (split; [|split; [reflexivity|intros b cb db st Hst; rewrite evaluate_eqn; cbn [evaluate_body];
       follow; eexists; split; [reflexivity|exact Hst]]]); try exact Hn; try (apply no_loc_empty_env, Hn).
    apply no_loc_LUPDATE; [eapply no_loc_get_var; eassumption|exact Hn].
  - (* StackStoreAny *)
    stk_split H; injection H as <- <-;
    (split; [|split; [reflexivity|intros b cb db st Hst; rewrite evaluate_eqn; cbn [evaluate_body];
       follow; eexists; split; [reflexivity|exact Hst]]]); try exact Hn; try (apply no_loc_empty_env, Hn).
    apply no_loc_LUPDATE; [eapply no_loc_get_var; eassumption|exact Hn].
  - (* StackLoad *)
    stk_split H; injection H as <- <-;
    (split; [|split; [reflexivity|intros b cb db st Hst; rewrite evaluate_eqn; cbn [evaluate_body];
       follow; eexists; split; [reflexivity|exact Hst]]]); try exact Hn; try (apply no_loc_empty_env, Hn).
    apply no_loc_set_var; [apply no_loc_EL; [apply N.ltb_lt; assumption|exact Hn]|exact Hn].
  - (* StackLoadAny *)
    stk_split H; injection H as <- <-;
    (split; [|split; [reflexivity|intros b cb db st Hst; rewrite evaluate_eqn; cbn [evaluate_body];
       follow; eexists; split; [reflexivity|exact Hst]]]); try exact Hn; try (apply no_loc_empty_env, Hn).
    match goal with E : (_ && _)%bool = true |- _ => apply Bool.andb_true_iff in E as [E _]; apply N.ltb_lt in E end.
    apply no_loc_set_var; [apply no_loc_EL; assumption|exact Hn].
Qed.

(** Clock-neutral code, such as the startup code, does not put the address of
    the stub in the registers or the memory either. *)
Lemma clock_neutral_no_loc_mem stub : forall p s r t,
  evaluate (p, s) = (r, t) -> clock_neutral p = true -> no_bitmaps stub p ->
  no_loc_mem stub s -> no_loc_mem stub t.
Proof.
  intros p; induction p as [ret dest h _ _|p1 p2 IH1 IH2|cmp r0 ri p1 p2 IH1 IH2|p _|p Hp] using prog_nested_ind;
    intros s r t H Hc Hb Hn; rewrite evaluate_eqn in H; cbn [evaluate_body clock_neutral no_bitmaps] in *;
    try discriminate.
  - apply andb_true_iff in Hc as [Hc1 Hc2]. destruct Hb as [Hb1 Hb2].
    rewrite fix_clock_evaluate in H. destruct (evaluate (p1, s)) as [[r1|] s1] eqn:E.
    + injection H as <- <-; exact (IH1 _ _ _ E Hc1 Hb1 Hn).
    + exact (IH2 _ _ _ H Hc2 Hb2 (IH1 _ _ _ E Hc1 Hb1 Hn)).
  - apply andb_true_iff in Hc as [Hc1 Hc2]. destruct Hb as [Hb1 Hb2].
    stk_split H; first [exact (IH1 _ _ _ H Hc1 Hb1 Hn)|exact (IH2 _ _ _ H Hc2 Hb2 Hn)|injection H as <- <-; exact Hn].
  - destruct p; try contradiction; try discriminate; cbn [evaluate_body] in H.
    + injection H as <- <-; exact Hn.
    + destruct (inst i s) eqn:E; injection H as <- <-; [exact (inst_no_loc_mem _ _ _ _ E Hn)|exact Hn].
    + destruct Hn as [Hr Hm]. stk_split H; injection H as <- <-; split; stk_fields; try assumption.
      all: first [apply flookup_upd; [exact Hr|congruence]|intros v; discriminate].
    + destruct Hn as [Hr Hm]. stk_split H; injection H as <- <-; split; stk_fields; try assumption.
      all: first [apply flookup_upd; [exact Hr|congruence]|intros v; discriminate].
Qed.

(** The behaviour does not depend on the bitmaps, the buffers and their
    store slots. *)
Theorem semantics_swap stub start b cb db st s :
  no_bitmaps_code stub (code s) -> no_loc stub s -> start <> stub -> same_slots (store s) st ->
  semantics start (swap b cb db st s) = semantics start s.
Proof.
  intros Hc Hn Hs Hst.
  assert (H : forall k, exists r s1 st1,
    evaluate (@Call a NONE (inl start) NONE, set_clock k s) = (r, s1) /\
    evaluate (@Call a NONE (inl start) NONE, set_clock k (swap b cb db st s)) = (r, swap b cb db st1 s1)).
  { intros k.
    destruct (evaluate (@Call a NONE (inl start) NONE, set_clock k s)) as [r s1] eqn:E.
    destruct (evaluate_swap_ok stub _ _ _ E) as (_ & _ & H); [repeat split; exact Hs|exact Hc|exact Hn|].
    destruct (H b cb db st Hst) as (st1 & E1 & _). exists r, s1, st1; split; [reflexivity|exact E1]. }
  assert (HF : forall k, FST (evaluate (@Call a NONE (inl start) NONE, set_clock k (swap b cb db st s))) =
                         FST (evaluate (@Call a NONE (inl start) NONE, set_clock k s)))
    by (intros k; destruct (H k) as (r & s1 & st1 & E1 & E2); rewrite E1, E2; reflexivity).
  assert (HI : forall k, ffi (SND (evaluate (@Call a NONE (inl start) NONE, set_clock k (swap b cb db st s)))) =
                         ffi (SND (evaluate (@Call a NONE (inl start) NONE, set_clock k s))))
    by (intros k; destruct (H k) as (r & s1 & st1 & E1 & E2); rewrite E1, E2; reflexivity).
  unfold semantics; cbv zeta.
  match goal with |- (if classical_dec ?P then _ else ?x) = (if classical_dec ?Q then _ else ?y) =>
    assert (HPQ : P = Q); [|rewrite HPQ; destruct (classical_dec Q); [reflexivity|]] end.
  { f_equal; apply functional_extensionality; intros k; rewrite HF; reflexivity. }
  match goal with |- match some ?F with _ => _ end = match some ?G with _ => _ end =>
    assert (HFG : F = G); [|rewrite HFG; destruct (some G); [reflexivity|]] end.
  { apply functional_extensionality; intros res; apply propositional_extensionality.
    split; intros (k & t & r & o & E & M & R); destruct (H k) as (r1 & s1 & st1 & E1 & E2).
    - rewrite E in E2; injection E2 as <- ->. exists k, s1, r, o; repeat split; assumption.
    - rewrite E in E1; injection E1 as <- <-. exists k, (swap b cb db st1 t), r, o; repeat split; assumption. }
  f_equal; f_equal; f_equal; apply functional_extensionality; intros k; rewrite HI; reflexivity.
Qed.

End Swap.
