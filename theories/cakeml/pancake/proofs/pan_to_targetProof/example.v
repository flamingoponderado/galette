(** * A concrete program for the compiler correctness theorem

    Galette-specific (no HOL original, hence untagged).  The part shared by
    [riscv_example], [arm8_example] and [x64_example], which show that the
    hypotheses of [pan_to_target_compile_semantics] are satisfiable together
    on each target.  The Pancake program is

      fun 1 main() { st8 @base, 72; @put(@base, 1, @base, 0); return 0; }

    This file fixes the memory layout, the initial Pancake state and the
    environment, and proves the hypotheses ([example_hypotheses_hold]) for
    any target that supplies an initial machine state and the facts listed in
    section [Example].  It also computes what the source program does
    ([ex_source_semantics]).

    What is chosen here rather than derived:
    - memory: code at 4096, the bitmap at 8192, the heap from 16384 to 32768
      and the stack from there to 65536; the words the run-time expects at the
      start of the heap; zero elsewhere.  There is no shared memory and no
      code buffer;
    - the environment: an FFI call returns the given bytes, and the machine
      then continues at the return address with those bytes written to the
      second array; nothing else interferes.  The return address is in the
      link register, or in register 0 on a target without one, as
      [ffi_interfer_ok] requires. *)

From Galette Require Import Base Classical.
From Galette.HOL.src.num.theories Require Import arithmetic.
From Galette.HOL.src.list.src Require Import list.
From Galette.HOL.src.list.src.list Require Import list_to_set.
From Galette.HOL.src.coretypes Require Import pair option.
From Galette.HOL.src.n_bit.words Require Import lemmas.
From Galette.HOL.src.n_bit Require Import words alignment byte.
From Galette.HOL.src.combin Require combin.
From Galette.HOL.examples.machine_code.hoare_triple Require Import set_sep.
From Galette.HOL.src.pred_set.src Require Import pred_set.
From Galette.HOL.src.finite_maps Require Import finite_map.
From Galette.HOL.src.string Require Import string.
From Galette.cakeml.misc Require Import misc.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.basis.pure Require Import mlstring.
From Galette.cakeml.semantics.ffi Require Import ffi.
From Galette.cakeml.semantics.proofs Require semanticsProps.
From Galette.cakeml.compiler.encoders.asm Require Import asm asmSem asmProps.
From Galette.cakeml.compiler.backend Require wordLang backend backend_common data_to_word stack_remove stack_to_lab lab_to_target.
From Galette.cakeml.compiler.backend.semantics Require Import targetSem.
From Galette.cakeml.compiler.backend.semantics Require targetProps.
From Galette.cakeml.compiler.backend.proofs Require backendProof stack_removeProof.
From Galette.cakeml.compiler.backend.proofs.lab_to_targetProof Require inst.
From Galette.cakeml.pancake Require Import panLang.
From Galette.cakeml.pancake Require pan_globals.
From Galette.cakeml.pancake.parser Require panPtreeConversion.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From Galette.cakeml.pancake.proofs Require pan_globalsProof pan_to_wordProof crep_to_loopProof.
From Galette.cakeml.pancake.proofs Require Import pan_to_targetProof.
Open Scope N_scope.

(** The instance in the statements of the target-specific corollaries. *)
#[global] Instance shape_eq_dec_cl : EqDecision shape := fun x y => classical_dec (x = y).

Ltac w_eq := apply word_eq_w2n; vm_compute; reflexivity.

(** ** The program *)

Definition ex_src : string :=
  "fun 1 main() { st8 @base, 72; @put(@base, 1, @base, 0); return 0; }"%hstring.

Definition ex_body : panLang.prog 64 :=
  Seq (Seq (Annot (strlit "location") (strlit "(1:17 1:25)"))
           (StoreByte BaseAddr (Const (n2w 72))))
   (Seq (Seq (Annot (strlit "location") (strlit "(1:26 1:45)"))
             (ExtCall (strlit "put") BaseAddr (Const (n2w 1)) BaseAddr (Const (n2w 0))))
        (Seq (Annot (strlit "location") (strlit "(1:53 1:54)"))
             (Return (Const (n2w 0))))).

Definition ex_prog : list (decl 64) :=
  match panPtreeConversion.parse_topdecs_to_ast ex_src with
  | inl p => p
  | inr _ => []
  end.

Lemma ex_prog_eq : ex_prog =
  [Function {| name := strlit "main"; inline := false; export := false; params := [];
               body := ex_body; fun_decl_return := One |}].
Proof. vm_compute. reflexivity. Qed.

(** ** Memory *)

Definition ex_pc : N := 4096.
Definition ex_bitmap : N := 8192.
Definition ex_base : N := 16384.
Definition ex_heap_end : N := 32768.
Definition ex_end : N := 65536.

Fixpoint words_of (n : nat) (bs : list word8) : list word64 :=
  match n with
  | O => []
  | Datatypes.S n => word_of_bytes false (n2w 0) (firstn 8 bs) :: words_of n (skipn 8 bs)
  end.

(** The initial memory, by words: [code] holds the [len] bytes of code. *)
Definition ex_word (code : list word64) (len : N) (ad : word64) : word64 :=
  let n := w2n ad in
  if n =? ex_base then n2w ex_bitmap
  else if n =? ex_base + 8 then n2w (ex_bitmap + 8)
  else if n =? ex_base + 16 then n2w (ex_bitmap + 8)
  else if n =? ex_base + 24 then n2w (ex_pc + len)
  else if n =? ex_base + 32 then n2w (ex_pc + len)
  else if n =? ex_bitmap then n2w 4
  else if (ex_pc <=? n) && (n <? ex_bitmap) then
    nth (N.to_nat ((n - ex_pc) / 8)) code (n2w 0)
  else n2w 0.

(** The two words that hold the end of the code. *)
Lemma ex_word_code_end code len ad : w2n ad = ex_base + 24 \/ w2n ad = ex_base + 32 ->
  ex_word code len ad = n2w (ex_pc + len).
Proof. intros H. unfold ex_word. destruct H as [-> | ->]; reflexivity. Qed.

Definition ex_mem (code : list word64) (len : N) (ad : word64) : word8 :=
  byte.get_byte ad (ex_word code len (byte_align ad)) false.

Definition ex_prog_addresses : word64 -> Prop := fun ad => ex_pc <= w2n ad /\ w2n ad < ex_end.

(** The code is in memory: a check of each byte. *)
Fixpoint code_at (m : word64 -> word8) (n : N) (bs : list word8) : bool :=
  match bs with
  | [] => true
  | b :: bs => bool_decide (m (n2w n) = b) && code_at m (n + 1) bs
  end.

(** ** The layout *)

Lemma w2n_small (n : N) : n < 2 ^ 64 -> w2n (n2w n : word64) = n.
Proof. intros H. rewrite w2n_n2w. apply N.mod_small, H. Qed.

Lemma w2n_align8 (ad : word64) : w2n (byte_align ad) = w2n ad / 8 * 8.
Proof.
  rewrite inst.byte_align_good by (right; reflexivity). change (dimindex 64 / 8) with 8.
  apply w2n_small. pose proof (w2n_lt ad) as H. change (dimword 64) with (2 ^ 64) in H.
  pose proof (N.Div0.mul_div_le (w2n ad) 8). lia.
Qed.

Lemma code_at_loaded (m : word64 -> word8) : forall bs n,
  code_at m n bs = true -> ex_pc <= n -> n + LENGTH bs <= ex_end ->
  read_bytearray (n2w n) (LENGTH bs)
    (fun ad => if classical_dec (ad IN ex_prog_addresses) then Some (m ad) else None) = Some bs.
Proof.
  intros bs; induction bs as [|b bs IH]; intros n H Hlo Hhi; [reflexivity|].
  cbn [LENGTH] in *. cbn [code_at] in H. apply andb_true_iff in H as [Hb H].
  apply bool_decide_spec in Hb. unfold ex_end in Hhi.
  rewrite (proj2 (read_bytearray_def _ _ _)).
  destruct (classical_dec _) as [_|C].
  2:{ exfalso; apply C. unfold pred_set.IN, ex_prog_addresses, ex_end. rewrite w2n_small by lia. lia. }
  rewrite Hb, word_add_n2w, IH; [reflexivity|exact H|lia|unfold ex_end; lia].
Qed.

Lemma code_at_in_mem (m : word64 -> word8) (dm : word64 -> Prop) : (forall ad, dm ad -> ex_bitmap <= w2n ad) ->
  forall bs n, code_at m n bs = true -> ex_pc <= n -> n + LENGTH bs <= ex_bitmap ->
  bytes_in_mem (n2w n) bs m ex_prog_addresses dm.
Proof.
  intros Hdm bs; induction bs as [|b bs IH]; intros n H Hlo Hhi; [exact I|].
  cbn [LENGTH] in *. cbn [code_at] in H. apply andb_true_iff in H as [Hb H].
  apply bool_decide_spec in Hb. unfold ex_pc, ex_bitmap in *. cbn [bytes_in_mem].
  split; [unfold ex_prog_addresses, ex_pc, ex_end; rewrite w2n_small by lia; lia|].
  split; [intros C; apply Hdm in C; rewrite w2n_small in C by lia; lia|].
  split; [exact Hb|]. rewrite word_add_n2w. apply IH; [exact H|lia|lia].
Qed.

(** The heap and stack, and the bitmaps. *)
Definition ex_heap_stack : word64 -> Prop :=
  fun w => word_ls (n2w ex_base) w /\ word_lo w (n2w ex_end).
Definition ex_bitmaps : word64 -> Prop := fun w => ex_bitmap <= w2n w /\ w2n w < ex_bitmap + 8.

Lemma ex_heap_stack_iff w : ex_heap_stack w <-> ex_base <= w2n w /\ w2n w < ex_end.
Proof.
  unfold ex_heap_stack, is_true. rewrite word_ls_w2n, word_lo_w2n, N.leb_le, N.ltb_lt.
  reflexivity.
Qed.

Lemma ex_dm_iff w : (ex_heap_stack UNION ex_bitmaps) w <->
  (ex_base <= w2n w /\ w2n w < ex_end) \/ (ex_bitmap <= w2n w /\ w2n w < ex_bitmap + 8).
Proof. unfold pred_set.UNION, pred_set.IN. rewrite ex_heap_stack_iff. reflexivity. Qed.

Lemma ex_dm_align ad :
  byte_align ad IN (ex_heap_stack UNION ex_bitmaps) -> ad IN (ex_heap_stack UNION ex_bitmaps).
Proof.
  intros H. apply ex_dm_iff in H. apply ex_dm_iff. rewrite w2n_align8 in H.
  pose proof (N.div_mod (w2n ad) 8 ltac:(discriminate)).
  pose proof (N.mod_lt (w2n ad) 8 ltac:(discriminate)).
  unfold ex_base, ex_bitmap, ex_end in *. lia.
Qed.

Lemma asm_write_bytearray_ext : forall bs (w ad : word64) m1 m2,
  m1 ad = m2 ad -> asm_write_bytearray w bs m1 ad = asm_write_bytearray w bs m2 ad.
Proof.
  intros bs; induction bs as [|b bs IH]; intros w ad m1 m2 H; [exact H|].
  cbn [asm_write_bytearray]. unfold combin.UPDATE. destruct (decide _); [reflexivity|].
  apply IH, H.
Qed.

(** HOL's [some x. P x] when exactly one value satisfies [P]. *)
Lemma some_unique {A} `{Inhabited A} (P : A -> Prop) v :
  P v -> (forall x, P x -> x = v) -> some P = Some v.
Proof.
  intros Hv Hu. unfold some. destruct (classical_dec _) as [Hx|C].
  - f_equal. apply Hu, select_spec, Hx.
  - exfalso. apply C. exists v. exact Hv.
Qed.

Lemma ex_mmio : mmio_pcs_min_index [ffi.ExtCall (strlit "put")] = Some 1.
Proof.
  unfold mmio_pcs_min_index. apply some_unique.
  - split; [vm_compute; discriminate|split].
    + intros j Hj. replace j with 0 by lia. exists (strlit "put"). reflexivity.
    + intros j [H1 H2]. cbn in H2. lia.
  - intros x (H1 & H2 & H3). cbn [LENGTH] in *.
    destruct (N.eq_dec x 1) as [E|E]; [exact E|]. exfalso.
    destruct (H3 0) as [op Hop]; [lia|]. discriminate Hop.
Qed.

(** The bitmap is the only word of its region. *)
Lemma ex_bitmap_star (m : word64 -> wordLang.word_loc 64) :
  m (n2w ex_bitmap) = wordLang.Word (n2w 4) ->
  STAR (word_list (n2w ex_bitmap) (MAP wordLang.Word [n2w 4]))
    (word_list_exists (n2w ex_bitmap + bytes_in_word * n2w (LENGTH [n2w 4 : word64]))%w 0)
    (fun2set (m, (fun w => byte_aligned w) INTER ex_bitmaps)).
Proof.
  intros Hm.
  assert (E : forall (p : word64 * wordLang.word_loc 64 -> Prop) q, (forall x, p x <-> q x) -> p = q).
  { intros p q H. apply functional_extensionality; intros x.
    apply propositional_extensionality, H. }
  set (S0 := (n2w ex_bitmap, wordLang.Word (n2w 4)) INSERT (EMPTY : word64 * wordLang.word_loc 64 -> Prop)).
  assert (HS : fun2set (m, (fun w => byte_aligned w) INTER ex_bitmaps) = S0).
  { apply E. intros [ad v]. unfold fun2set, S0, pred_set.INSERT, pred_set.INTER, pred_set.IN, EMPTY. split.
    - intros (a & H & Ha & Hb). injection H as -> ->. left.
      assert (a = n2w ex_bitmap) as ->; [|rewrite Hm; reflexivity].
      apply byte_align_aligned in Ha. apply (f_equal w2n) in Ha. rewrite w2n_align8 in Ha.
      apply word_eq_w2n. rewrite w2n_small by reflexivity. unfold ex_bitmaps, ex_bitmap in *. lia.
    - intros [H|[]]. injection H as -> ->. exists (n2w ex_bitmap). rewrite Hm.
      split; [reflexivity|]. split; [vm_compute; reflexivity|].
      unfold ex_bitmaps. rewrite w2n_small by reflexivity. split; [apply N.le_refl|reflexivity]. }
  rewrite HS.
  assert (U : S0 UNION EMPTY = S0).
  { apply E. intros x. unfold pred_set.UNION, pred_set.IN, EMPTY. tauto. }
  assert (D : forall s : word64 * wordLang.word_loc 64 -> Prop, DISJOINT s EMPTY).
  { intros s. apply E. intros x. unfold pred_set.INTER, pred_set.IN, EMPTY. tauto. }
  assert (U0 : (EMPTY : word64 * wordLang.word_loc 64 -> Prop) UNION EMPTY = EMPTY).
  { apply E. intros x. unfold pred_set.UNION, pred_set.IN, EMPTY. tauto. }
  exists S0, EMPTY. split; [split; [exact U|apply D]|]. split.
  - exists S0, EMPTY. split; [split; [exact U|apply D]|]. split; reflexivity.
  - exists []. exists EMPTY, EMPTY. split; [split; [exact U0|apply D]|].
    split; [reflexivity|]. split; reflexivity.
Qed.

(** ** The initial Pancake state *)

(** The FFI returns the bytes it is given. *)
Definition ex_ffi : ffi_state unit :=
  initial_ffi_state (fun _ st _ bytes => Oracle_return st bytes) tt.

Definition ex_s (code : list word64) (len : N) : panSem.state 64 unit :=
  panSem.mk_state FEMPTY FEMPTY [] FEMPTY FEMPTY
    (fun ad => panSem.Word (ex_word code len ad))
    (stack_removeProof.addresses (n2w ex_base) 2048) EMPTY 0 false ex_ffi
    (n2w ex_base) (n2w ex_heap_end).

(** ** The source semantics *)

(** The one observable event: [put] is called with the byte 72. *)
Definition ex_events : list io_event := [IO_event (ffi.ExtCall (strlit "put")) [n2w 72] []].

Lemma ex_base_in code len : (n2w ex_base : word64) IN panSem.memaddrs (ex_s code len).
Proof.
  cbn [panSem.memaddrs ex_s]. rewrite stack_removeProof.addresses_thm.
  exists 0. split; [w_eq|reflexivity].
Qed.

Lemma ex_base_align : byte_align (n2w ex_base) = (n2w ex_base : word64).
Proof. w_eq. Qed.

Lemma ex_body_run (s : panSem.state 64 unit) :
  panSem.memaddrs s = panSem.memaddrs (ex_s [] 0) -> panSem.be s = false -> panSem.ffi s = ex_ffi ->
  panSem.base_addr s = n2w ex_base ->
  exists s', panSem.evaluate (ex_body, s) = (Some (panSem.Return (panSem.Val (panSem.Word (n2w 0)))), s') /\
    io_events (panSem.ffi s') = ex_events.
Proof.
  intros Hd Hbe Hffi Hb. pose proof (ex_base_in [] 0) as Hin. rewrite <- Hd in Hin.
  assert (HSeq : forall c1 c2 (s : panSem.state 64 unit), panSem.evaluate (Seq c1 c2, s) =
      let '(res, s1) := panSem.evaluate (c1, s) in
      if ⌜res = None⌝ then panSem.evaluate (c2, s1) else (res, s1))
    by (intros; apply (@panSem.evaluate_def 64 unit)).
  assert (HSB : forall dst src (s : panSem.state 64 unit), panSem.evaluate (StoreByte dst src, s) =
      match panSem.eval s dst, panSem.eval s src with
      | Some (panSem.Val (panSem.Word adr)), Some (panSem.Val (panSem.Word w)) =>
          match panSem.mem_store_byte (panSem.memory s) (panSem.memaddrs s) (panSem.be s) adr (w2w w) with
          | Some m => (None, panSem.set_memory m s)
          | None => (Some panSem.Error, s)
          end
      | _, _ => (Some panSem.Error, s)
      end) by (intros; apply (@panSem.evaluate_def 64 unit)).
  assert (Hann : forall t u (s : panSem.state 64 unit), panSem.evaluate (Annot t u, s) = (None, s))
    by (intros; apply (@panSem.evaluate_def 64 unit)).
  assert (Hret : forall e (s : panSem.state 64 unit), panSem.evaluate (panLang.Return e, s) =
      match panSem.eval s e with
      | Some value =>
          if (panLang.size_of_sh_with_ctxt (panSem.structs s) (panSem.shape_of value) <=? 32)%N
          then (Some (panSem.Return value), panSem.empty_locals s)
          else (Some panSem.Error, s)
      | _ => (Some panSem.Error, s)
      end) by (intros; apply (@panSem.evaluate_def 64 unit)).
  assert (Hext : forall ffi_index ptr1 len1 ptr2 len2 (s : panSem.state 64 unit),
     panSem.evaluate (panLang.ExtCall ffi_index ptr1 len1 ptr2 len2, s) =
      match panSem.eval s ptr1, panSem.eval s len1, panSem.eval s ptr2, panSem.eval s len2 with
      | Some (panSem.Val (panSem.Word sz1)), Some (panSem.Val (panSem.Word ad1)),
        Some (panSem.Val (panSem.Word sz2)), Some (panSem.Val (panSem.Word ad2)) =>
          match read_bytearray sz1 (w2n ad1) (panSem.mem_load_byte (panSem.memory s) (panSem.memaddrs s) (panSem.be s)),
                read_bytearray sz2 (w2n ad2) (panSem.mem_load_byte (panSem.memory s) (panSem.memaddrs s) (panSem.be s)) with
          | Some bytes, Some bytes2 =>
              match call_FFI (panSem.ffi s) (ffi.ExtCall ffi_index) bytes bytes2 with
              | FFI_final outcome => (Some (panSem.FinalFFI outcome), panSem.empty_locals s)
              | FFI_return new_ffi new_bytes =>
                  let nmem := panSem.write_bytearray sz2 new_bytes (panSem.memory s) (panSem.memaddrs s) (panSem.be s) in
                  (None, panSem.set_ffi new_ffi (panSem.set_memory nmem s))
              end
          | _, _ => (Some panSem.Error, s)
          end
      | _, _, _, _ => (Some panSem.Error, s)
      end) by (intros; apply (@panSem.evaluate_def 64 unit)).
  assert (HN : ⌜@None (panSem.result 64) = None⌝ = true) by (apply bool_decide_spec; reflexivity).
  assert (Hval : forall w (s : panSem.state 64 unit),
      panSem.eval s (Const w) = Some (panSem.Val (panSem.Word w))) by reflexivity.
  assert (Hbase : forall s : panSem.state 64 unit,
      panSem.eval s BaseAddr = Some (panSem.Val (panSem.Word (panSem.base_addr s)))) by reflexivity.
  unfold ex_body. rewrite !HSeq, !Hann. cbv beta iota. rewrite !HN, HSB, Hval, Hbase, Hb.
  unfold panSem.mem_store_byte. rewrite ex_base_align, Hbe.
  destruct (panSem.memory s (n2w ex_base)) as [v] eqn:Ev.
  destruct (classical_dec _) as [_|C]; [|contradiction].
  rewrite !HN, !HSeq, !Hann. cbv beta iota. rewrite !HN, Hext, !Hval, !Hbase.
  cbn [panSem.base_addr panSem.memory panSem.memaddrs panSem.be panSem.ffi panSem.set_memory].
  rewrite Hb, Hbe, Hffi.
  change (w2n (n2w 1 : word64)) with (SUC 0). change (w2n (n2w 0 : word64)) with 0.
  rewrite !(proj1 (read_bytearray_def _ _ 0)), (proj2 (read_bytearray_def _ _ 0)).
  rewrite (proj1 (read_bytearray_def _ _ 0)).
  unfold panSem.mem_load_byte at 1. rewrite ex_base_align.
  unfold combin.UPDATE at 1. destruct (decide _) as [_|C]; [|contradiction].
  destruct (classical_dec _) as [_|C]; [|contradiction].
  rewrite get_byte_set_byte by (vm_compute; discriminate).
  replace (w2w (n2w 72 : word64)) with (n2w 72 : word8) by w_eq.
  change (call_FFI ex_ffi (ffi.ExtCall (strlit "put")) [n2w 72] [])
    with (FFI_return (mk_ffi_state (ffi_state_oracle ex_ffi) tt ex_events) []).
  cbv beta iota zeta. rewrite HN, HSeq, Hann. cbv beta iota. rewrite HN, Hret, Hval. cbn [panSem.shape_of].
  change (panLang.size_of_sh_with_ctxt _ One) with 1. change (1 <=? 32) with true. cbv iota.
  eexists. split; [reflexivity|]. reflexivity.
Qed.

Lemma ex_source_semantics code len :
  panSem.semantics_decls (ex_s code len) (strlit "main") ex_prog = Terminate Success ex_events.
Proof.
  rewrite ex_prog_eq. unfold panSem.semantics_decls.
  cbn [panSem.decs_stcnames panSem.evaluate_decls name params body fun_decl_return EVERY panLang.is_wf_shape andb].
  set (s0 := panSem.set_code _ _).
  assert (Hlk : panSem.lookup_code (panSem.code s0) (strlit "main") ([] : list (panSem.v 64)) =
    Some (ex_body, (FEMPTY, One))).
  { unfold panSem.lookup_code, s0. cbn [panSem.code panSem.set_code].
    rewrite FLOOKUP_UPDATE. destruct (decide _) as [_|C]; [|contradiction].
    replace (⌜LIST_REL _ [] []⌝) with true
      by (symmetry; apply bool_decide_spec; constructor).
    reflexivity. }
  assert (Hcd : forall k, panSem.code (panSem.set_clock k s0) = panSem.code s0)
    by (intros; unfold panSem.set_clock; cbn [panSem.code]; reflexivity).
  assert (Hck : forall k, panSem.clock (panSem.set_clock k s0) = k)
    by (intros; unfold panSem.set_clock; cbn [panSem.clock]; reflexivity).
  assert (HC : forall k, k <> 0 -> exists s', panSem.evaluate (panLang.Call None (strlit "main") [], panSem.set_clock k s0) =
      (Some (panSem.Return (panSem.Val (panSem.Word (n2w 0)))), s') /\ io_events (panSem.ffi s') = ex_events).
  { intros k Hk.
    destruct (ex_body_run (panSem.set_locals FEMPTY (panSem.dec_clock (panSem.set_clock k s0))))
      as (s' & E & Hio); [reflexivity..|].
    exists (panSem.empty_locals s'). split; [|exact Hio].
    etransitivity; [apply (@panSem.evaluate_def 64 unit)|].
    cbn [extra.OPT_MMAP]. rewrite Hcd, Hck, Hlk, (proj2 (N.eqb_neq k 0) Hk). rewrite E.
    rewrite (proj2 (bool_decide_spec (panSem.shape_of _ = One))) by reflexivity. reflexivity. }
  assert (H0 : exists s', panSem.evaluate (panLang.Call None (strlit "main") [], panSem.set_clock 0 s0) =
      (Some panSem.TimeOut, s')).
  { eexists. etransitivity; [apply (@panSem.evaluate_def 64 unit)|].
    cbn [extra.OPT_MMAP]. rewrite Hcd, Hlk. reflexivity. }
  unfold panSem.semantics. cbv zeta.
  destruct (classical_dec _) as [[k Hk]|_].
  { exfalso. destruct (N.eq_dec k 0) as [->|Hk0].
    - destruct H0 as [s' E]. rewrite E in Hk. exact Hk.
    - destruct (HC k Hk0) as (s' & E & _). rewrite E in Hk. exact Hk. }
  rewrite (some_unique _ (Terminate Success ex_events)); [reflexivity| |].
  - destruct (HC 1 ltac:(discriminate)) as (s' & E & Hio).
    exists 1, s', (Some (panSem.Return (panSem.Val (panSem.Word (n2w 0))))), Success.
    split; [exact E|]. split; [reflexivity|]. rewrite Hio. reflexivity.
  - intros r (k & t & r0 & o & E & Ho & ->). destruct (N.eq_dec k 0) as [->|Hk0].
    + destruct H0 as [s' E0]. rewrite E0 in E. injection E as <- _. destruct Ho.
    + destruct (HC k Hk0) as (s' & E0 & Hio). rewrite E0 in E. injection E as <- <-.
      rewrite Ho, Hio. reflexivity.
Qed.

(** ** Targets *)

Lemma compile_prog_max_target {B C} c (mc mc' : machine_config 64 B C) prog :
  target mc = target mc' -> compile_prog_max c mc prog = compile_prog_max c mc' prog.
Proof. intros H. unfold compile_prog_max. rewrite H. reflexivity. Qed.

(** The compiler reads only [config (target mc)] of its machine
    configuration, so the code is computed with a dummy one. *)
Definition compile_ex {B C} (t : asmProps.target 64 B C) (conf : backend.config) :=
  compile_prog_max conf
    (mk_machine_config (fun _ => False) (fun _ => False) [] [] 0 0 0 0
       (fun _ x => SND (SND x)) [] (fun _ ms => ms) (n2w 0) (n2w 0)
       (fun _ x => SND (SND x)) t []) ex_prog.

Definition bytes_of (r : option (list word8 * (list word64 * backend.config)) * option N)
    : list word8 :=
  match r with (Some (bs, _), _) => bs | _ => [] end.

(** What the layout depends on in the compiler's output [r]: one bitmap word,
    a stack bound of 2, and [put] as the only FFI name. *)
Definition compiled_ok (r : option (list word8 * (list word64 * backend.config)) * option N)
    : Prop :=
  match r with
  | (Some (_, (bm, c')), m) =>
      (bm, m, lab_to_target.ffi_names (backend.lab_conf c'),
       lab_to_target.shmem_extra (backend.lab_conf c'))
        = ([n2w 4], Some 2, Some [ffi.ExtCall (strlit "put")], [])
  | _ => False
  end.

Lemma compiled_ok_imp r : compiled_ok r -> exists c',
  r = (Some (bytes_of r, ([n2w 4], c')), Some 2) /\
  lab_to_target.ffi_names (backend.lab_conf c') = Some [ffi.ExtCall (strlit "put")] /\
  lab_to_target.shmem_extra (backend.lab_conf c') = [].
Proof.
  destruct r as [[[bs [bm c']]|] m]; [|intros []]. intros H.
  injection H as -> -> Hf Hs. exists c'. repeat split; assumption.
Qed.

Definition link {B C} (t : asmProps.target 64 B C) : N :=
  match link_reg (config t) with None => 0 | Some n => n end.

(** The machine configuration.  [set_mem_pc] replaces the memory and the
    program counter of a machine state. *)
Definition ex_mc {B C} (t : asmProps.target 64 B C)
    (set_mem_pc : (word64 -> word8) -> word64 -> B -> B)
    (ptr len ptr2 len2 : N) (callee : list N) : machine_config 64 B C := {|
  prog_addresses := ex_prog_addresses;
  shared_addresses := EMPTY;
  ffi_entry_pcs := [n2w (ex_pc - 48)];
  ffi_names := [ffi.ExtCall (strlit "put")];
  ptr_reg := ptr;
  len_reg := len;
  ptr2_reg := ptr2;
  len2_reg := len2;
  ffi_interfer := fun _ '(_, (new_bytes, ms)) =>
    set_mem_pc (asm_write_bytearray (get_reg t ms ptr2) new_bytes (asmProps.get_byte t ms))
      (get_reg t ms (link t)) ms;
  callee_saved_regs := callee;
  next_interfer := fun _ ms => ms;
  halt_pc := n2w (ex_pc - 16);
  ccache_pc := n2w (ex_pc - 32);
  ccache_interfer := fun _ '(_, (_, ms)) =>
    set_mem_pc (asmProps.get_byte t ms) (get_reg t ms (link t)) ms;
  target := t;
  mmio_info := [] |}.

(** The hypotheses of [pan_to_target_compile_semantics_riscv], [..._arm8]
    and [..._x64], in their order, except for the one on the machine
    configuration. *)
Definition correctness_hypotheses {B C ffi_t : Type} (c : backend.config)
    (mc : machine_config 64 B C) (pan_code : list (decl 64)) bytes bitmaps c' stack_max
    (s : panSem.state 64 ffi_t) ms globals_size heap_len adj_ptr2 adj_ptr4 ffi0 cbspace data_sp
    start : Prop :=
  compile_prog_max c mc pan_code = (SOME (bytes,(bitmaps,c')),stack_max) /\
  pancake_good_code pan_code /\
  pan_to_wordProof.distinct_params (functions pan_code) /\
  ALL_DISTINCT (MAP FST (functions pan_code)) /\
  panSem.code s = FEMPTY /\ panSem.locals s = FEMPTY /\ panSem.globals s = FEMPTY /\
  size_of_eids pan_code < dimword 64 /\ panSem.eshapes s = FEMPTY /\
  word_lo (n2w 0) (get_reg (target mc) ms (len_reg mc)) /\
  globals_size = (let dec_shs := pan_globals.dec_shapes pan_code in
    let struct_ctxt := panSem.decs_stcnames [] pan_code in
    SUM (MAP (size_of_sh_with_ctxt (THE struct_ctxt)) dec_shs)) /\
  word_lo (get_reg (target mc) ms (len_reg mc)) (get_reg (target mc) ms (ptr2_reg mc)) /\
  get_reg (target mc) ms (len_reg mc) = panSem.base_addr s /\
  pan_to_wordProof.globals_allocatable s pan_code /\
  heap_len = w2n (get_reg (target mc) ms (ptr2_reg mc) + word_2comp (n2w 1) * panSem.base_addr s)%w DIV (dimindex 64 DIV 8) /\
  panSem.top_addr s = (panSem.base_addr s + bytes_in_word * n2w heap_len - n2w (globals_size * dimindex 64 DIV 8))%w /\
  globals_size <= heap_len /\
  panSem.memaddrs s = stack_removeProof.addresses (get_reg (target mc) ms (len_reg mc)) (heap_len - globals_size) /\
  aligned (backend_common.word_shift 64 + 1) (get_reg (target mc) ms (ptr2_reg mc) + word_2comp (n2w 1) * get_reg (target mc) ms (len_reg mc))%w /\
  adj_ptr2 = (get_reg (target mc) ms (len_reg mc) + bytes_in_word * n2w stack_remove.max_stack_alloc)%w /\
  adj_ptr4 = (get_reg (target mc) ms (len2_reg mc) - bytes_in_word * n2w stack_remove.max_stack_alloc)%w /\
  word_ls adj_ptr2 (get_reg (target mc) ms (ptr2_reg mc)) /\
  word_ls (get_reg (target mc) ms (ptr2_reg mc)) adj_ptr4 /\
  w2n (get_reg (target mc) ms (ptr2_reg mc) + word_2comp (n2w 1) * get_reg (target mc) ms (len_reg mc))%w <=
    w2n (bytes_in_word : word 64) * (2 * data_to_word.max_heap_limit 64 (backend.data_conf c) - 1) /\
  panSem.ffi s = ffi0 /\ big_endian (asmProps.config (target mc)) = panSem.be s /\
  pan_installed bytes cbspace bitmaps data_sp (lab_to_target.ffi_names (backend.lab_conf c'))
    (backendProof.heap_regs (stack_to_lab.reg_names (backend.stack_conf c))) mc
    (lab_to_target.shmem_extra (backend.lab_conf c')) ms
    (fun x => crep_to_loopProof.wlab_wloc (panSem.memory s x)) (panSem.memaddrs s) (panSem.sh_memaddrs s) /\
  start = strlit "main" /\ panSem.semantics_decls s start pan_code <> Fail.

Section Example.
Context {B D : Type}.
Context (t : asmProps.target 64 B D) (conf : backend.config).
Context (set_mem_pc : (word64 -> word8) -> word64 -> B -> B).
Context (ptr len ptr2 len2 : N) (callee : list N) (bytes : list word8) (code : list word64) (ms : B).
Local Abbreviation mc := (ex_mc t set_mem_pc ptr len ptr2 len2 callee).
Local Abbreviation L := (LENGTH bytes).
Local Abbreviation s := (ex_s code L).

(** The target. *)
Hypothesis Hset_ok : forall m p x, state_ok t x -> alignment.aligned (code_alignment (config t)) p ->
  state_ok t (set_mem_pc m p x).
Hypothesis Hset_pc : forall m p x, get_pc t (set_mem_pc m p x) = p.
Hypothesis Hset_byte : forall m p x, asmProps.get_byte t (set_mem_pc m p x) = m.
Hypothesis Hset_reg : forall m p x, get_reg t (set_mem_pc m p x) = get_reg t x.
Hypothesis Hbe : big_endian (config t) = false.
Hypothesis Hal : (n2w (2 ** code_alignment (config t) - 1) && n2w ex_pc = (n2w 0 : word64))%w.
Hypothesis Hlink : link t < reg_count (config t) /\ ~ list.MEM (link t) (avoid_regs (config t)).
Hypothesis Hptr2 : ptr2 < reg_count (config t) /\ ~ list.MEM ptr2 (avoid_regs (config t)).

(** The initial state. *)
Hypothesis Hms_ok : state_ok t ms.
Hypothesis Hms_pc : get_pc t ms = n2w ex_pc.
Hypothesis Hms_mem : asmProps.get_byte t ms = ex_mem code L.
Hypothesis Hms_len : get_reg t ms len = n2w ex_base.
Hypothesis Hms_ptr2 : get_reg t ms ptr2 = n2w ex_heap_end.
Hypothesis Hms_len2 : get_reg t ms len2 = n2w ex_end.

(** The compiler. *)
Hypothesis Hcomp : compiled_ok (compile_ex t conf).
Hypothesis Hbytes : bytes = bytes_of (compile_ex t conf).
Hypothesis HL : L <= 4096.
Hypothesis Hcode : code_at (ex_mem code L) ex_pc bytes = true.
Hypothesis Hregs : backendProof.heap_regs (stack_to_lab.reg_names (backend.stack_conf conf)) = (len, len2).
Hypothesis Hheap : 16384 <=
  w2n (bytes_in_word : word64) * (2 * data_to_word.max_heap_limit 64 (backend.data_conf conf) - 1).

Definition ex_asm : asm_state 64 :=
  mk_asm_state (get_reg t ms) (get_fp_reg t ms) (ex_mem code L) ex_prog_addresses (n2w ex_pc)
    (link t) (code_alignment (config t)) false false.

Lemma ex_start_pc_ok : start_pc_ok mc (n2w ex_pc).
Proof.
  assert (O : forall n, n < ex_pc -> ~ ex_prog_addresses (n2w n)).
  { intros n Hn [H _]. unfold ex_pc in *. rewrite w2n_small in H by lia. lia. }
  unfold start_pc_ok. cbn [halt_pc ccache_pc prog_addresses shared_addresses ex_mc].
  split; [apply O; reflexivity|]. split; [apply O; reflexivity|].
  split; [intros []|]. split; [intros []|].
  split; [apply word_eq_w2n; vm_compute; reflexivity|].
  split; [apply word_eq_w2n; vm_compute; reflexivity|].
  split; [apply word_eq_w2n; vm_compute; reflexivity|].
  exists 1. split; [exact ex_mmio|]. split.
  - intros index Hi. replace index with 0 by lia.
    replace (n2w ex_pc - n2w ((3 + 0) * lab_to_target.ffi_offset))%w with (n2w (ex_pc - 48) : word64)
      by (apply word_eq_w2n; vm_compute; reflexivity).
    split; [apply O; reflexivity|]. split; [intros []|].
    split; [intros C; apply (f_equal w2n) in C; vm_compute in C; discriminate C|].
    split; [intros C; apply (f_equal w2n) in C; vm_compute in C; discriminate C|].
    vm_compute. reflexivity.
  - split; [|reflexivity]. intros index [H1 H2]. cbn in H1. lia.
Qed.

Lemma ex_ffi_interfer_ok : ffi_interfer_ok (n2w ex_pc) mc.
Proof.
  intros ms2 k index new_bytes t1 bs bs2 i (Hlen & Hi & Hdom).
  cbn [ffi_names ex_mc] in Hi, Hlen.
  rewrite ex_mmio in Hi. injection Hi as <-. cbn [LENGTH] in Hlen. split.
  - intros _ (_ & _ & _ & Hrel & Hal1). cbv zeta.
    cbn [target ffi_interfer ptr2_reg callee_saved_regs ex_mc] in *. fold (link t) in *.
    destruct Hrel as (Hok & _ & Hmem & Hreg & _). cbn [regs mem mem_domain set_pc] in *.
    rewrite (Hreg _ Hlink), (Hreg _ Hptr2), Hset_pc, Hset_byte, Hset_reg.
    split; [apply Hset_ok; assumption|]. split; [reflexivity|]. split.
    + intros ad Had. apply asm_write_bytearray_ext. exact (Hmem ad Had).
    + intros r (_ & Hr & Hav). exact (Hreg r (conj Hr Hav)).
  - intros [H _]. lia.
Qed.

Lemma ex_ccache_interfer_ok : ccache_interfer_ok (n2w ex_pc) mc.
Proof.
  intros ms2 t1 k a1 a2 (Hrel & Hal1). cbv zeta.
  cbn [target ccache_interfer ptr_reg callee_saved_regs ex_mc] in *. fold (link t) in *.
  destruct Hrel as (Hok & _ & Hmem & Hreg & _). cbn [regs mem mem_domain set_pc] in *.
  rewrite (Hreg _ Hlink), Hset_pc, Hset_byte, Hset_reg.
  split; [apply Hset_ok; assumption|]. split; [reflexivity|]. split.
  - intros ad Had. exact (Hmem ad Had).
  - intros r (_ & Hr & Hav). exact (Hreg r (conj Hr Hav)).
Qed.

Lemma ex_good_init_state :
  good_init_state mc ms bytes 0 ex_asm (fun ad => wordLang.Word (ex_word code L ad))
    (ex_heap_stack UNION ex_bitmaps) EMPTY.
Proof.
  assert (Hdom : forall ad, (ex_heap_stack UNION ex_bitmaps) ad -> ex_bitmap <= w2n ad).
  { intros ad H. apply ex_dm_iff in H. unfold ex_base, ex_bitmap in *. lia. }
  unfold good_init_state. cbn [target ex_mc pc align mem mem_domain ex_asm]. rewrite Hms_pc.
  split. { split; [exact Hms_ok|]. split; [exact Hms_pc|].
           split; [intros ad _; rewrite Hms_mem; reflexivity|].
           split; intros i _; reflexivity. }
  split. { split; [intros X; discriminate X|]. cbn [target ex_mc]. split; [symmetry; exact Hbe|].
           split; [reflexivity|]. split; [reflexivity|].
           cbn [lr ex_asm]. unfold link. destruct (link_reg (config t)); [reflexivity|exact I]. }
  split; [reflexivity|]. split; [exact ex_start_pc_ok|]. split; [exact Hal|].
  split; [intros i x; reflexivity|].
  split; [exact ex_ffi_interfer_ok|]. split; [exact ex_ccache_interfer_ok|].
  split. { unfold code_loaded. cbn [target ex_mc prog_addresses]. rewrite Hms_pc, Hms_mem.
           apply code_at_loaded; [exact Hcode|apply N.le_refl|unfold ex_pc, ex_end; lia]. }
  split. { apply (code_at_in_mem _ _ Hdom); [exact Hcode|apply N.le_refl|unfold ex_pc, ex_bitmap; lia]. }
  split. { intros ad H. apply ex_dm_iff in H. unfold pred_set.IN, ex_prog_addresses.
           unfold ex_pc, ex_end, ex_base, ex_bitmap in *. lia. }
  split; [exact ex_dm_align|].
  split; [reflexivity|]. split; [intros ad []|].
  split. { apply functional_extensionality; intros x; apply propositional_extensionality.
           split; [intros [_ []]|intros []]. }
  split. { intros ad. exists (ex_word code L (byte_align ad)). rewrite Hbe. split; reflexivity. }
  split; [intros n Hn; lia|]. change (dimword 64) with 18446744073709551616. lia.
Qed.

Lemma ex_pan_installed :
  pan_installed bytes 0 [n2w 4] 0 (Some [ffi.ExtCall (strlit "put")]) (len, len2) mc [] ms
    (fun x => crep_to_loopProof.wlab_wloc (panSem.memory s x)) (panSem.memaddrs s)
    (panSem.sh_memaddrs s).
Proof.
  exists ex_asm, (fun ad => wordLang.Word (ex_word code L ad)), (n2w ex_bitmap), ex_bitmaps, EMPTY.
  cbv zeta. cbn [regs ex_asm target ex_mc]. rewrite Hms_len, Hms_len2, Hms_pc.
  split; [intros ad _; reflexivity|].
  split; [exact ex_good_init_state|].
  split. { apply functional_extensionality; intros x; apply propositional_extensionality.
           split; [intros []|intros [[] _]]. }
  do 5 (split; [vm_compute; reflexivity|]).
  split. { apply functional_extensionality; intros x; apply propositional_extensionality.
           split; [|intros []]. intros [H1 H2]. apply ex_heap_stack_iff in H1.
           unfold pred_set.IN, ex_bitmaps, ex_base, ex_bitmap in *. lia. }
  assert (W : forall ad w, ex_word code L ad = w -> wordLang.Word (ex_word code L ad) = wordLang.Word w)
    by (intros ad w ->; reflexivity).
  do 3 (split; [apply W; w_eq|]).
  split. { rewrite word_add_n2w. apply W, ex_word_code_end. left. vm_compute. reflexivity. }
  split. { rewrite !word_add_n2w, N.add_0_r. apply W, ex_word_code_end.
           right. vm_compute. reflexivity. }
  split; [apply ex_bitmap_star, W; w_eq|].
  split; [reflexivity|].
  intros i Hi. cbn [ffi_names ex_mc] in Hi. rewrite ex_mmio in Hi. injection Hi as <-.
  split; [reflexivity|]. split; [reflexivity|].
  change (dimword 64) with 18446744073709551616. unfold lab_to_target.ffi_offset. lia.
Qed.

Lemma ex_dist : (n2w ex_heap_end + word_2comp (n2w 1) * n2w ex_base)%w = (n2w 16384 : word64).
Proof. w_eq. Qed.

Theorem example_hypotheses_hold : exists c',
  correctness_hypotheses conf mc ex_prog bytes [n2w 4] c' (Some 2) s ms 0 2048
    (n2w 18424) (n2w 63496) ex_ffi 0 0 (strlit "main").
Proof.
  destruct (compiled_ok_imp _ Hcomp) as (c' & Hc & Hf & Hs). exists c'.
  rewrite <- Hbytes in Hc. unfold correctness_hypotheses.
  rewrite Hf, Hs, Hregs. cbn [target ex_mc len_reg ptr2_reg len2_reg].
  rewrite Hms_len, Hms_ptr2, Hms_len2.
  split. { rewrite <- Hc. unfold compile_ex. apply compile_prog_max_target. reflexivity. }
  split. { rewrite ex_prog_eq. unfold pancake_good_code. cbn [EVERY pan_to_wordProof.good_panops body].
           unfold ex_body. cbn [panProps.exps_of app EVERY panProps.every_exp].
           repeat (apply andb_true_iff; split); try reflexivity;
             apply bool_decide_spec; intros op es C; discriminate C. }
  split; [rewrite ex_prog_eq; reflexivity|]. split; [rewrite ex_prog_eq; reflexivity|].
  do 3 (split; [reflexivity|]).
  split; [rewrite ex_prog_eq; reflexivity|]. split; [reflexivity|].
  split; [vm_compute; reflexivity|]. split; [rewrite ex_prog_eq; reflexivity|].
  split; [vm_compute; reflexivity|]. split; [reflexivity|].
  split. { rewrite ex_prog_eq. split; [discriminate|]. split; [|split].
    - apply functional_extensionality; intros x; apply propositional_extensionality.
      split; [intros [_ []]|intros []].
    - intros H. cbn [panSem.memaddrs ex_s] in H. rewrite stack_removeProof.addresses_thm in H.
      destruct H as (i & H & Hi). apply (f_equal w2n) in H. revert H.
      replace (panSem.top_addr s + bytes_in_word * n2w _)%w with (n2w ex_heap_end : word64) by w_eq.
      change (bytes_in_word : word64) with (n2w 8 : word64).
      rewrite word_mul_n2w, word_add_n2w, !w2n_small by (unfold ex_base, ex_heap_end; lia).
      unfold ex_base, ex_heap_end. lia.
    - vm_compute. reflexivity. }
  cbn [panSem.base_addr panSem.top_addr s]. rewrite ex_dist.
  split; [vm_compute; reflexivity|]. split; [w_eq|]. split; [discriminate|].
  split; [reflexivity|]. split; [vm_compute; reflexivity|].
  split; [w_eq|]. split; [w_eq|]. split; [vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|].
  split; [replace (w2n (n2w 16384 : word64)) with 16384 by (vm_compute; reflexivity); exact Hheap|].
  split; [reflexivity|]. split; [exact Hbe|]. split; [exact ex_pan_installed|].
  split; [reflexivity|]. rewrite ex_source_semantics. discriminate.
Qed.

End Example.

(** ** From the theorem's conclusion to a run *)

(** If [Terminate Success ex_events] is the only possible behaviour of a
    machine, the machine halts successfully after the one FFI call. *)
Lemma ex_runs {B C} (mc : machine_config 64 B C) ms :
  machine_sem mc ex_ffi ms SUBSET (fun b => b = Terminate Success ex_events) ->
  machine_sem mc ex_ffi ms = (fun b => b = Terminate Success ex_events) /\
  exists k ms' st',
    targetSem.evaluate mc ex_ffi k ms = (Halt Success, (ms', st')) /\
    io_events st' = [IO_event (ffi.ExtCall (strlit "put")) [n2w 72] []].
Proof.
  intros I.
  assert (H : machine_sem mc ex_ffi ms (Terminate Success ex_events)).
  { destruct (targetProps.machine_sem_total mc ex_ffi ms) as [b Hb].
    rewrite <- (I b Hb). exact Hb. }
  split; [|exact H].
  apply functional_extensionality; intros b; apply propositional_extensionality.
  split; [apply I|]. intros ->. exact H.
Qed.
