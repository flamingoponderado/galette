(** * The startup code for a heap that starts with arbitrary words

    Galette-only (no HOL original in the reference checkout).  The startup
    code [stack_remove$init_code] reads five words at the start of the heap
    and puts them in the store slots for the bitmaps and the code and data
    buffers.  HOL's [make_init_semantics] assumes that these words are the
    right addresses.  [init_result_words] has no assumption about them; the
    program must not use the bitmaps and the buffers instead
    ([stack_no_bitmapsProof]).

    [init_result] states what the later proofs need about the startup code.
    Both theorems give it, so these proofs are shared. *)
From Galette Require Import Base Classical.
From Galette.HOL.src.num.theories Require Import arithmetic.
From Galette.HOL.src.list.src Require Import list rich_list.
From Galette.HOL.src.num.extra_theories Require Import bit.
From Galette.HOL.src.list.src.list Require Import extra.
From Galette.HOL.src.coretypes Require Import option pair.
From Galette.HOL.src.combin Require Import combin.
From Galette.HOL.src.n_bit Require Import words alignment byte.
From Galette.HOL.src.n_bit.words Require Import lemmas.
From Galette.HOL.src.pred_set.src Require Import pred_set.
From Galette.HOL.src.finite_maps Require Import finite_map alist.
From Galette.HOL.src.finite_maps Require sptree.
From Galette.HOL.examples.machine_code.hoare_triple Require Import set_sep.
From Galette.cakeml.misc Require Import misc.
From Galette.cakeml.semantics.ffi Require Import ffi.
From Galette.cakeml.compiler.encoders.asm Require Import asm.
From Galette.cakeml.compiler.backend Require Import backend_common stackLang.
From Galette.cakeml.compiler.backend Require wordLang stack_remove.
From Galette.cakeml.compiler.backend.semantics Require wordSem.
From Galette.cakeml.compiler.backend.semantics Require Import stackSem stackProps.
From Galette.cakeml.compiler.backend.proofs Require Import stack_no_bitmapsProof stack_removeProof.
From Galette.cakeml.semantics Require ast.
Import wordLang (word_loc, Word, Loc).
Import sptree (spt, lookup, domain, fromAList).
Open Scope N_scope.

Section Words.
Context {a : N} {c ffi_t : Type}.
Implicit Types s t : state a c ffi_t.
Local Open Scope word_scope.

(** Set the store slots of the two buffers to the addresses that the
    semantics gives to the buffers. *)
Definition set_slots s : state a c ffi_t :=
  set_store_fld
    (store s |+ (CodeBuffer, Word (wordSem.position (code_buffer s)))
             |+ (CodeBufferEnd, Word (wordSem.position (code_buffer s) + n2w (wordSem.space_left (code_buffer s))))
             |+ (BitmapBuffer, Word (wordSem.position (data_buffer s)))
             |+ (BitmapBufferEnd, Word (wordSem.position (data_buffer s) +
                                        bytes_in_word * n2w (wordSem.space_left (data_buffer s))))) s.

Lemma FLOOKUP_set_slots s name : ~ bitmap_slot name ->
  FLOOKUP (store (set_slots s)) name = FLOOKUP (store s) name.
Proof.
  intros Hn; unfold set_slots; cbn [store set_store_fld]. rewrite !FLOOKUP_UPDATE.
  repeat (destruct (decide _) as [<-|_]; [exfalso; apply Hn; exact Logic.I|]). reflexivity.
Qed.

Lemma set_slots_base s : FLOOKUP (store (set_slots s)) BitmapBase = FLOOKUP (store s) BitmapBase.
Proof. reflexivity. Qed.

Lemma set_store_fld_id s : set_store_fld (store s) s = s.
Proof. destruct s; reflexivity. Qed.

Lemma FUPDATE_same {K V} `{EqDecision K} (m : fmap K V) k v : FLOOKUP m k = SOME v -> m |+ (k, v) = m.
Proof.
  intros E; apply fmap_eq_flookup; intros x; rewrite FLOOKUP_UPDATE.
  destruct (decide _) as [<-|_]; [symmetry; exact E|reflexivity].
Qed.

Lemma set_slots_id gen_gc max_heap data_sp lim s :
  init_prop gen_gc max_heap data_sp lim s -> set_slots s = s.
Proof.
  intros (curr & other & bb & len & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H1 & H2 & H3 & H4 & _).
  unfold set_slots. rewrite (FUPDATE_same _ _ _ H1), (FUPDATE_same _ _ _ H2), (FUPDATE_same _ _ _ H3),
    (FUPDATE_same _ _ _ H4). apply set_store_fld_id.
Qed.

(** What the startup code does to the registers and the memory when it runs
    from [s] to [t]; the program then starts from [s1]. *)
Definition init_run_facts (max_heap k : N) s t s1 : Prop :=
  (exists w2 w3 w4 : word a,
     FLOOKUP (regs s) 2 = SOME (Word w2) /\ byte_aligned w2 /\
     FLOOKUP (regs t) (k + 2)%N = SOME (Word w2) /\
     FLOOKUP (regs s) 4 = SOME (Word w4) /\ byte_aligned w4 /\ w2 <+ w4 /\
     FLOOKUP (regs t) k = SOME (Word (w4 - bytes_in_word)) /\
     (w2 + n2w stack_remove.max_stack_alloc * bytes_in_word <=+ w3 /\
      w3 <=+ w4 - n2w stack_remove.max_stack_alloc * bytes_in_word /\
      (w2n (- n2w 1 * w2 + w3) <= max_heap * w2n (bytes_in_word : word a))%N /\
      (w2n (bytes_in_word : word a) * max_heap < dimword a)%N ->
      FLOOKUP (regs t) (k + 1)%N =
        SOME (Word (((w3 + - n2w 1 * w2) >>> (word_shift a + 1) << (word_shift a + 1)) + w2 +
                    bytes_in_word * n2w (LENGTH stack_remove.store_list)))) /\
     FLOOKUP (regs s) 3 = SOME (Word w3)) /\
  FLOOKUP (regs t) (k + 2)%N = FLOOKUP (store s1) CurrHeap /\
  ffi t = ffi s /\ mdomain s = mdomain t /\ sh_mdomain s = sh_mdomain t /\
  fun2set (stackSem.memory s, mdomain s1) = fun2set (stackSem.memory t, mdomain s1).

(** What is known about the state after the startup code: [s1] is the
    state from which the stackLang program runs. *)
Definition init_result (gen_gc : bool) (max_heap : N) (bitmaps0 : list (word a)) (data_sp : N)
    (coracle : N -> c * (list (N * prog a) * list (word a))) (jump : bool) (off : word a * word a)
    (k start : N) (code0 : spt (prog a)) s s1 : Prop :=
  (exists t, evaluate (stack_remove.init_code gen_gc max_heap k, s) = (NONE, t) /\
             s1 = set_slots (init_reduce gen_gc jump off k code0 bitmaps0 data_sp coracle t) /\
             init_run_facts max_heap k s t s1) /\
  init_prop gen_gc max_heap data_sp (get_stack_heap_limit max_heap (read_pointers s)) s1 /\
  (semantics start s1 <> Fail -> semantics 0 s = semantics start s1).

(** The bitmaps given to [init_reduce] are only recorded in two fields. *)
Lemma init_reduce_bitmaps gen_gc jump off k code0 bitmaps0 data_sp coracle t :
  exists db, wordSem.buffer_buffer db = [] /\
    init_reduce gen_gc jump off k code0 bitmaps0 data_sp coracle t =
      set_data_buffer db (set_bitmaps bitmaps0 (init_reduce gen_gc jump off k code0 [] 0 coracle t)).
Proof.
  exists (wordSem.mk_buffer (wordSem.theWord (FAPPLY (regs t) 3) << word_shift a + bytes_in_word * n2w (LENGTH bitmaps0))
            [] data_sp).
  split; [reflexivity|]. unfold init_reduce; cbv zeta.
  repeat match goal with |- context [read_mem ?x ?y ?z] => generalize (read_mem x y z); intros end.
  repeat match goal with |- context [addresses ?x ?y] => generalize (addresses x y); intros end.
  repeat match goal with |- context [?x |++ ?y] => generalize (x |++ y); intros end.
  match goal with |- context [(?x DIV ?y)%N] => generalize (x DIV y)%N; intros end.
  stk_fields. reflexivity.
Qed.

Lemma init_prop_set_slots gen_gc max_heap data_sp lim b0 b1 b2 b3 b4 jump off k code0 bitmaps0 coracle t :
  init_prop_words gen_gc max_heap 0 lim b0 b1 b2 b3 b4
    (init_reduce gen_gc jump off k code0 [] 0 coracle t) ->
  (LENGTH bitmaps0 + data_sp + 1 < dimword a)%N ->
  init_prop gen_gc max_heap data_sp lim
    (set_slots (init_reduce gen_gc jump off k code0 bitmaps0 data_sp coracle t)).
Proof.
  intros (curr & other & len & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & _ & _ & _ & _ &
          Hl & Hcb & _ & Hu1 & Hu2 & R0 & _ & Hs & He & Ha & HL & HS & HD & Hm & Hw) Hb.
  destruct (init_reduce_bitmaps gen_gc jump off k code0 bitmaps0 data_sp coracle t) as (db & Hdb & ->).
  generalize dependent (init_reduce gen_gc jump off k code0 [] 0 coracle t); intros s0 **.
  exists curr, other, b0, len.
  rewrite !FLOOKUP_set_slots, set_slots_base by exact (fun H => H).
  split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. split; [exact H4|]. split; [exact H5|]. split; [exact H6|]. split; [exact H7|].
  split; [exact H8|]. split; [exact H9|]. split; [exact H10|]. split; [exact H11|]. split; [exact H12|]. split; [exact H13|].
  do 4 (split; [reflexivity|]).
  split.
  { destruct lim as [l1 l2]; unfold stack_heap_limit_ok in *.
    rewrite FLOOKUP_set_slots by exact (fun H => H). exact Hl. }
  split; [exact Hcb|]. split; [exact Hdb|]. split; [assumption|]. split; [assumption|]. split; [exact R0|]. split; [exact Hb|].
  split; [exact Hs|]. split; [exact He|]. split; [exact Ha|]. split; [exact HL|]. split; [exact HS|]. split; [exact HD|]. split; [exact Hm|]. exact Hw.
Qed.

Lemma init_reduce_swap gen_gc jump off k code0 bitmaps0 data_sp coracle t :
  exists cb db st,
    set_slots (init_reduce gen_gc jump off k code0 bitmaps0 data_sp coracle t) =
      swap bitmaps0 cb db st (init_reduce gen_gc jump off k code0 [] 0 coracle t) /\
    same_slots (store (init_reduce gen_gc jump off k code0 [] 0 coracle t)) st.
Proof.
  destruct (init_reduce_bitmaps gen_gc jump off k code0 bitmaps0 data_sp coracle t) as (db & _ & ->).
  generalize (init_reduce gen_gc jump off k code0 [] 0 coracle t); intros s0.
  exists (code_buffer s0), db, (store (set_slots (set_data_buffer db (set_bitmaps bitmaps0 s0)))).
  split; [destruct s0; reflexivity|].
  intros name Hn. exact (FLOOKUP_set_slots (set_data_buffer db (set_bitmaps bitmaps0 s0)) name Hn).
Qed.

Lemma FLOOKUP_MAP_list {K V} `{EqDecision K} (f : K -> V) : forall (l : list K) (m : fmap K V) x v,
  FLOOKUP (m |++ MAP (fun n => (n, f n)) l) x = SOME v -> v = f x \/ FLOOKUP m x = SOME v.
Proof.
  induction l as [|y l IH]; intros m x v E0; [right; exact E0|].
  destruct (IH (m |+ (y, f y)) x v E0) as [->|E]; [left; reflexivity|].
  rewrite FLOOKUP_UPDATE in E; destruct (decide _) as [->|_]; [left; congruence|right; exact E].
Qed.

Lemma In_read_mem {V} (m : word a -> V) : forall n ad x, In x (read_mem ad m n) -> exists b, x = m b.
Proof.
  intros n; induction n as [|n IH] using N.peano_ind; intros ad x H; [contradiction|].
  rewrite (proj2 (read_mem_def ad m n)) in H; destruct H as [<-|H]; [eexists; reflexivity|exact (IH _ _ H)].
Qed.

Lemma init_reduce_store gen_gc jump off k code0 bitmaps0 data_sp coracle t :
  store (init_reduce gen_gc jump off k code0 bitmaps0 data_sp coracle t) =
    FEMPTY |++ MAP (fun n => match stack_remove.store_init gen_gc k n with
                             | inl w => (n, Word w)
                             | inr i => (n, FAPPLY (regs t) i)
                             end) (CurrHeap :: stack_remove.store_list).
Proof. unfold init_reduce; cbv zeta; cbn [store]; reflexivity. Qed.

Lemma init_reduce_stack gen_gc jump off k code0 bitmaps0 data_sp coracle t :
  exists ad n, stack (init_reduce gen_gc jump off k code0 bitmaps0 data_sp coracle t) =
               read_mem ad (stackSem.memory t) n.
Proof. do 2 eexists; unfold init_reduce; cbv zeta; cbn [stack]; reflexivity. Qed.

Lemma init_reduce_no_loc stub gen_gc max_heap data_sp lim b0 b1 b2 b3 b4 jump off k code0 bitmaps0 coracle t :
  no_loc_mem stub t ->
  init_prop_words gen_gc max_heap data_sp lim b0 b1 b2 b3 b4
    (init_reduce gen_gc jump off k code0 bitmaps0 data_sp coracle t) ->
  no_loc stub (init_reduce gen_gc jump off k code0 bitmaps0 data_sp coracle t).
Proof.
  intros [Hr Hm] (curr & other & len & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 &
                  H14 & H15 & H16 & H17 & _).
  split; [exact Hr|]. split; [|split; [exact Hm|]].
  - intros [| | | | | | | | | | | | | | | | |w]; try congruence.
    intros H; rewrite init_reduce_store in H.
    replace (fun n => match stack_remove.store_init gen_gc k n with
                      | inl w => (n, Word w) | inr i => (n, FAPPLY (regs t) i) end)
      with (fun n => (n, match stack_remove.store_init gen_gc k n with
                         | inl w => Word w | inr i => FAPPLY (regs t) i end)) in H
      by (apply functional_extensionality; intros n; destruct (stack_remove.store_init gen_gc k n); reflexivity).
    apply FLOOKUP_MAP_list in H as [H|H]; discriminate.
  - destruct (init_reduce_stack gen_gc jump off k code0 bitmaps0 data_sp coracle t) as (ad & n & ->).
    apply Forall_forall; intros x Hx. apply In_read_mem in Hx as [b ->]; apply Hm.
Qed.

Lemma init_code_no_bitmaps stub gen_gc max_heap k : stub <> 1%N ->
  no_bitmaps stub (@stack_remove.init_code a gen_gc max_heap k).
Proof.
  intros Hs.
  assert (HL : forall ps : list (prog a), Forall (no_bitmaps stub) ps -> no_bitmaps stub (list_Seq ps)).
  { intros ps H; induction H as [|p ps Hp H IH]; [exact Logic.I|].
    destruct ps; [exact Hp|exact (conj Hp IH)]. }
  assert (HS : forall (xs : list (word a + N)) n k, no_bitmaps stub (stack_remove.store_list_code n k xs)).
  { induction xs as [|[w|i] xs IH]; intros n k0; [exact Logic.I|..];
      (split; [apply HL; repeat apply Forall_cons; try apply Forall_nil; exact Logic.I|apply IH]). }
  unfold stack_remove.init_code; cbv zeta; apply HL.
  repeat apply Forall_cons; try apply Forall_nil; try exact Logic.I; try (split; exact Logic.I).
  all: try (unfold stack_remove.init_memory; apply HL;
            repeat apply Forall_cons; try apply Forall_nil; try exact Logic.I; apply HS).
  all: cbn [no_bitmaps]; first [intros E; injection E as E; congruence|repeat split].
Qed.

Lemma state_rel_CurrHeap jump off k s t : state_rel jump off k s t ->
  FLOOKUP (regs t) (k + 2)%N = FLOOKUP (store s) CurrHeap.
Proof.
  intros (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _); exact H.
Qed.

(** The fields of the state after the startup code. *)
Lemma init_result_fields gen_gc max_heap bitmaps0 data_sp coracle jump off k start code0 s s1 :
  init_result gen_gc max_heap bitmaps0 data_sp coracle jump off k start code0 s s1 ->
  use_stack s1 /\ use_store s1 /\ ~ use_alloc s1 /\ code s1 = code0 /\ compile_oracle s1 = coracle /\
  bitmaps s1 = bitmaps0 /\ wordSem.buffer_buffer (data_buffer s1) = [] /\
  wordSem.space_left (data_buffer s1) = data_sp /\ ffi s1 = ffi s /\ be s1 = be s /\
  (LENGTH (stack s1) * (dimindex a DIV 8) < dimword a)%N /\ (LENGTH bitmaps0 + data_sp + 1 < dimword a)%N.
Proof.
  intros ((t & E & Es & Hf) & Hp & _).
  destruct Hf as (_ & _ & Hffi & _).
  pose proof (evaluate_consts _ _ _ _ E) as (_ & _ & _ & Hbe & _).
  destruct Hp as (curr & other & bb & len & Hp).
  assert (Hb : bitmaps s1 = bitmaps0) by (rewrite Es; reflexivity).
  rewrite Hb in Hp.
  split; [rewrite Es; reflexivity|]. split; [rewrite Es; reflexivity|]. split; [rewrite Es; discriminate|].
  split; [rewrite Es; reflexivity|]. split; [rewrite Es; reflexivity|]. split; [exact Hb|].
  split; [rewrite Es; reflexivity|]. split; [rewrite Es; reflexivity|].
  split; [rewrite Es, <- Hffi; reflexivity|]. split; [rewrite Es, <- Hbe; reflexivity|]. tauto.
Qed.

(** The case of HOL's theorem: the heap starts with the right addresses. *)
Theorem make_init_result jump off gen_gc max_heap k start coracle code0 s2 bitmaps0 data_sp :
  discharge_these jump off gen_gc max_heap k start coracle code0 s2 -> propagate_these s2 bitmaps0 data_sp ->
  exists s1, make_init_opt gen_gc max_heap bitmaps0 data_sp coracle jump off k (fromAList code0) s2 = SOME s1 /\
             init_result gen_gc max_heap bitmaps0 data_sp coracle jump off k start (fromAList code0) s2 s1.
Proof.
  intros HD HP.
  destruct (make_init_semantics jump off gen_gc max_heap k start coracle code0 s2 bitmaps0 data_sp (conj HD HP))
    as (s1 & E & Hs).
  exists s1; split; [exact E|].
  destruct HD as (Hev & Horc & Hco & Hcode & Hk8 & H1 & Hfsr & Hus & Hust & Hua & Hmh).
  destruct HP as (Hg & ptr2 & ptr3 & ptr4 & bmp & R2 & R3 & R4 & M0 & M1 & M2 & M3 & M4 & Hcbb & Hle & Ha2 & Ha4 &
                  Hab & HL & Hmem).
  assert (Hpre : init_code_pre k bitmaps0 data_sp s2).
  { exists ptr2, ptr3, ptr4, bmp. do 21 (split; [assumption|]).
    replace (ptr4 - ptr2) with (- n2w 1 * ptr2 + ptr4) by wring. exact Hmem. }
  assert (Herr : lookup stack_remove.stack_err_lab (code s2) = SOME (stack_remove.halt_inst (n2w 2)))
    by (rewrite Hcode, sptree.lookup_fromAList; reflexivity).
  pose proof (init_code_thm gen_gc max_heap k bitmaps0 data_sp s2 jump off (fromAList code0) coracle
    (conj Hpre (conj (stack_removeProof.IMP_code_rel jump off k gen_gc max_heap start code0 (code s2) (conj Hev Hcode))
      (conj Hco (conj Horc (conj Herr Hmh)))))) as H.
  unfold make_init_opt in E.
  destruct (evaluate (stack_remove.init_code gen_gc max_heap k, s2)) as [[r|] t] eqn:Ei; [contradiction|].
  destruct H as (Hregs & Hsr & Hffi & Hip & Hmd & Hsh & Hm).
  destruct (classical_dec _) as [_|]; [|discriminate]. injection E as <-.
  split; [|split; assumption].
  exists t; split; [exact Ei|]. split; [symmetry; exact (set_slots_id _ _ _ _ _ Hip)|].
  split; [exact Hregs|]. split; [exact (state_rel_CurrHeap _ _ _ _ _ Hsr)|].
  split; [exact Hffi|]. split; [exact Hmd|]. split; [exact Hsh|exact Hm].
Qed.

(** The startup code for arbitrary heap words.  Programs must not use the
    bitmaps and the buffers, except in the code named [stub], which is never
    called. *)
Theorem init_result_words stub gen_gc max_heap bitmaps0 data_sp coracle jump off k start code0 bmp w0 w1 w2 w3 w4 s :
  lookup 0 (code s) = SOME (Seq (stack_remove.init_code gen_gc max_heap k) (Call NONE (inl start) NONE)) ->
  init_code_words_pre k [] 0 bmp w0 w1 w2 w3 w4 s -> (stack_remove.max_stack_alloc <= max_heap)%N ->
  (LENGTH bitmaps0 + data_sp + 1 < dimword a)%N ->
  no_bitmaps_code stub code0 -> start <> stub -> stub <> 1%N -> no_loc_mem stub s ->
  compile_oracle s = (I ## (MAP (stack_remove.prog_comp jump off k) ## I)) ∘ coracle ->
  (forall n i p, MEM (i, p) (FST (SND (coracle n))) -> reg_bound p k /\ (stack_num_stubs <= i + 1)%N) ->
  code_rel jump off k code0 (code s) ->
  lookup stack_remove.stack_err_lab (code s) = SOME (stack_remove.halt_inst (n2w 2)) ->
  exists s1, init_result gen_gc max_heap bitmaps0 data_sp coracle jump off k start code0 s s1.
Proof.
  intros Hl0 Hpre Hmh Hb Hnb Hst Hs1 Hnl Hco Horc Hcr Herr.
  pose proof (init_code_words_thm gen_gc max_heap k [] 0 bmp w0 w1 w2 w3 w4 s jump off code0 coracle
                (conj Hpre (conj Hcr (conj Hco (conj Horc (conj Herr Hmh)))))) as H.
  destruct (evaluate (stack_remove.init_code gen_gc max_heap k, s)) as [[r|] t] eqn:Ei; [contradiction|].
  destruct H as (Hregs & Hsr & Hffi & Hip & Hmd & Hsh & Hmem & _).
  exists (set_slots (init_reduce gen_gc jump off k code0 bitmaps0 data_sp coracle t)).
  split.
  { exists t; split; [exact Ei|]. split; [reflexivity|]. split; [exact Hregs|].
    destruct (init_reduce_bitmaps gen_gc jump off k code0 bitmaps0 data_sp coracle t) as (db & _ & ->).
    split; [rewrite FLOOKUP_set_slots by exact (fun H => H); exact (state_rel_CurrHeap _ _ _ _ _ Hsr)|].
    split; [exact Hffi|]. split; [exact Hmd|]. split; [exact Hsh|exact Hmem]. }
  split; [exact (init_prop_set_slots _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hip Hb)|].
  destruct (init_reduce_swap gen_gc jump off k code0 bitmaps0 data_sp coracle t) as (cb & db & st & E & Hss).
  rewrite E, (semantics_swap stub start bitmaps0 cb db st).
  - intros HF. rewrite (init_run_semantics gen_gc max_heap k start s t Hl0 Ei Hffi).
    exact (compile_semantics jump off k _ t start (conj Hsr HF)).
  - exact Hnb.
  - apply (init_reduce_no_loc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
             (clock_neutral_no_loc_mem stub _ _ _ _ Ei (clock_neutral_init_code _ _ _)
                (init_code_no_bitmaps stub _ _ _ Hs1) Hnl) Hip).
  - exact Hst.
  - exact Hss.
Qed.

(** [propagate_these] without the assumptions about the first five words.
    All memory is required to hold plain words, no code addresses. *)
Definition propagate_words s : Prop :=
  good_dimindex a /\
  (forall r x, FLOOKUP (regs s) r = SOME x -> exists w, x = Word w) /\
  (forall ad, exists w, stackSem.memory s ad = Word w) /\
  exists ptr2 ptr3 ptr4,
    FLOOKUP (regs s) 2 = SOME (Word ptr2) /\
    FLOOKUP (regs s) 3 = SOME (Word ptr3) /\
    FLOOKUP (regs s) 4 = SOME (Word ptr4) /\
    wordSem.buffer_buffer (code_buffer s) = [] /\
    ptr2 <=+ ptr4 /\ byte_aligned ptr2 /\ byte_aligned ptr4 /\
    n2w 1024 * bytes_in_word <=+ ptr4 - ptr2 /\
    word_list_exists ptr2 (w2n (- n2w 1 * ptr2 + ptr4) DIV w2n (bytes_in_word : word a))
      (fun2set (stackSem.memory s, mdomain s)).

Lemma lsr_base (w : word a) : good_dimindex a ->
  exists b, byte_aligned b /\ w >>> word_shift a = b >>> word_shift a.
Proof.
  intros Hg. exists (byte_align w). split; [apply aligned_align|].
  assert (E : LOG2 (dimindex a DIV 8) = word_shift a)
    by (unfold word_shift; destruct Hg as [E|E]; rewrite E; reflexivity).
  unfold byte_align, align. rewrite E.
  pose proof (w2n_lt w) as Hw.
  pose proof (N.Div0.mul_div_le (w2n w) (2 ^ word_shift a)) as Hd.
  rewrite (lsr_n2w (w2n w DIV 2 ^ word_shift a * 2 ^ word_shift a)) by (rewrite N.mul_comm; lia).
  rewrite N.div_mul by (apply N.pow_nonzero; discriminate).
  rewrite <- (n2w_w2n w) at 1. rewrite lsr_n2w by exact Hw. reflexivity.
Qed.

Theorem make_init_result_words stub jump off gen_gc max_heap k start coracle code0 s2 bitmaps0 data_sp :
  discharge_these jump off gen_gc max_heap k start coracle code0 s2 -> propagate_words s2 ->
  (LENGTH bitmaps0 + data_sp + 1 < dimword a)%N ->
  no_bitmaps_code stub (fromAList code0) -> start <> stub -> stub <> 1%N ->
  exists s1, init_result gen_gc max_heap bitmaps0 data_sp coracle jump off k start (fromAList code0) s2 s1.
Proof.
  intros (Hev & Horc & Hco & Hcode & Hk8 & H1 & Hfsr & Hus & Hust & Hua & Hmh)
    (Hg & Hrw & Hmw & ptr2 & ptr3 & ptr4 & R2 & R3 & R4 & Hcbb & Hle & Ha2 & Ha4 & HL & Hmem) Hb Hnb Hst Hs1.
  destruct (Hmw ptr2) as [w0 M0]. destruct (Hmw (ptr2 + bytes_in_word)) as [w1 M1].
  destruct (Hmw (ptr2 + n2w 2 * bytes_in_word)) as [w2 M2]. destruct (Hmw (ptr2 + n2w 3 * bytes_in_word)) as [w3 M3].
  destruct (Hmw (ptr2 + n2w 4 * bytes_in_word)) as [w4 M4].
  destruct (lsr_base w0 Hg) as (bmp & Hab & Hw0).
  apply (init_result_words stub gen_gc max_heap bitmaps0 data_sp coracle jump off k start (fromAList code0)
           bmp w0 w1 w2 w3 w4 s2); try assumption.
  - rewrite Hcode, sptree.lookup_fromAList; reflexivity.
  - exists ptr2, ptr3, ptr4. do 21 (split; [assumption|]). split; [exact Hcbb|].
    cbn [MAP word_list]. change (LENGTH (@nil (word a))) with 0%N.
    rewrite (proj1 (word_list_exists_thm _ 0)), !STAR_emp_l.
    replace (ptr4 - ptr2) with (- n2w 1 * ptr2 + ptr4).
    { exact Hmem. }
    wring.
  - split.
    + intros v H; destruct (Hrw _ _ H) as [w E]; discriminate.
    + intros ad H; destruct (Hmw ad) as [w E]; congruence.
  - exact (stack_removeProof.IMP_code_rel jump off k gen_gc max_heap start code0 (code s2) (conj Hev Hcode)).
  - rewrite Hcode, sptree.lookup_fromAList; reflexivity.
Qed.

End Words.
