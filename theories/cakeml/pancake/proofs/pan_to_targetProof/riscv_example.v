(** * The RISC-V compiler correctness theorem applies to a concrete program

    Galette-specific (no HOL original, hence untagged).  The hypotheses of
    [pan_to_target_compile_semantics_riscv] are shown to be satisfiable
    together: for the Pancake program

      fun 1 main() { st8 @base, 72; @put(@base, 1, @base, 0); return 0; }

    this file gives a machine configuration [ex_mc], an initial RISC-V state
    [ex_ms] and an initial Pancake state [ex_s], and proves every hypothesis
    ([riscv_hypotheses_satisfiable]).  The theorem then yields a closed
    statement about the L3 machine ([riscv_example_runs]): started in
    [ex_ms], it halts successfully after the single FFI call [put] with the
    byte 72.

    The program is parsed and compiled by [vm_compute], so the code in
    memory is what [compile_prog_max] returns.

    What is chosen here rather than derived:
    - memory: code at 4096, the bitmap at 8192, the heap from 16384 to 32768
      and the stack from there to 65536; the words the run-time expects at the
      start of the heap; zero elsewhere.  There is no shared memory and no
      code buffer;
    - the environment: an FFI call returns the given bytes, and the machine
      then continues at the link register with those bytes written to the
      second array; nothing else interferes. *)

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
From Galette.HOL.examples.l3_machine_code.riscv.model Require Import riscv.
From Galette.cakeml.compiler.encoders.riscv Require Import riscv_target.
From Galette.cakeml.compiler.backend.riscv.proofs Require Import riscv_configProof riscv_pancake_config.
From Galette.cakeml.pancake.proofs Require Import pan_to_targetProof.
From Galette.cakeml.pancake.proofs.pan_to_targetProof Require Import riscv_instance.
Open Scope N_scope.

(** The instance in the statement of [pan_to_target_compile_semantics_riscv]. *)
#[local] Existing Instance riscv_instance.shape_eq_dec_cl.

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

(** ** The initial machine state *)

Definition ex_pc : N := 4096.
Definition ex_bitmap : N := 8192.
Definition ex_base : N := 16384.
Definition ex_heap_end : N := 32768.
Definition ex_end : N := 65536.

(** The compiler reads only [config (target mc)] of its machine
    configuration, so the code can be computed before [ex_mc] is defined. *)
Definition ex_compiled :=
  compile_prog_max pancake_riscv_backend_config
    (mk_machine_config (fun _ => False) (fun _ => False) [] [] 0 0 0 0
       (fun _ x => SND (SND x)) [] (fun _ ms => ms) (n2w 0) (n2w 0)
       (fun _ x => SND (SND x)) riscv_target []) ex_prog.

Definition ex_bytes : list word8 :=
  match ex_compiled with (Some (bs, _), _) => bs | _ => [] end.

Fixpoint words_of (n : nat) (bs : list word8) : list word64 :=
  match n with
  | O => []
  | Datatypes.S n => word_of_bytes false (n2w 0) (firstn 8 bs) :: words_of n (skipn 8 bs)
  end.

Definition ex_code_words : list word64 := words_of 135 ex_bytes.

(** The initial memory, by words. *)
Definition ex_word (ad : word64) : word64 :=
  let n := w2n ad in
  if n =? ex_base then n2w ex_bitmap
  else if n =? ex_base + 8 then n2w (ex_bitmap + 8)
  else if n =? ex_base + 16 then n2w (ex_bitmap + 8)
  else if n =? ex_base + 24 then n2w (ex_pc + 1076)
  else if n =? ex_base + 32 then n2w (ex_pc + 1076)
  else if n =? ex_bitmap then n2w 4
  else if (ex_pc <=? n) && (n <? ex_bitmap) then
    nth (N.to_nat ((n - ex_pc) / 8)) ex_code_words (n2w 0)
  else n2w 0.

Definition ex_mem (ad : word64) : word8 := byte.get_byte ad (ex_word (byte_align ad)) false.

Definition ex_reg (r : word5) : word64 :=
  let n := w2n r in
  if n =? 11 then n2w ex_base
  else if n =? 12 then n2w ex_heap_end
  else if n =? 13 then n2w ex_end
  else n2w 0.

Definition set_mcsr (m : mstatus) (i : mcpuid) (c : MachineCSR) : MachineCSR := {|
  MachineCSR_mbadaddr := MachineCSR_mbadaddr c;
  MachineCSR_mbase := MachineCSR_mbase c;
  MachineCSR_mbound := MachineCSR_mbound c;
  MachineCSR_mcause := MachineCSR_mcause c;
  MachineCSR_mcpuid := i;
  MachineCSR_mdbase := MachineCSR_mdbase c;
  MachineCSR_mdbound := MachineCSR_mdbound c;
  MachineCSR_mepc := MachineCSR_mepc c;
  MachineCSR_mfromhost := MachineCSR_mfromhost c;
  MachineCSR_mhartid := MachineCSR_mhartid c;
  MachineCSR_mibase := MachineCSR_mibase c;
  MachineCSR_mibound := MachineCSR_mibound c;
  MachineCSR_mie := MachineCSR_mie c;
  MachineCSR_mimpid := MachineCSR_mimpid c;
  MachineCSR_mip := MachineCSR_mip c;
  MachineCSR_mscratch := MachineCSR_mscratch c;
  MachineCSR_mstatus := m;
  MachineCSR_mtdeleg := MachineCSR_mtdeleg c;
  MachineCSR_mtime_delta := MachineCSR_mtime_delta c;
  MachineCSR_mtimecmp := MachineCSR_mtimecmp c;
  MachineCSR_mtohost := MachineCSR_mtohost c;
  MachineCSR_mtvec := MachineCSR_mtvec c |}.

(** Virtual memory off, RV64I. *)
Definition ex_mcsr : MachineCSR :=
  set_mcsr
    {| mstatus_MFS := n2w 0; mstatus_MIE := false; mstatus_MIE1 := false;
       mstatus_MIE2 := false; mstatus_MIE3 := false; mstatus_MMPRV := false;
       mstatus_MPRV := n2w 0; mstatus_MPRV1 := n2w 0; mstatus_MPRV2 := n2w 0;
       mstatus_MPRV3 := n2w 0; mstatus_MSD := false; mstatus_MXS := n2w 0;
       mstatus_VM := n2w 0; mstatus_mstatus'rst := n2w 0 |}
    {| mcpuid_ArchBase := n2w 2; mcpuid_I := true; mcpuid_M := true;
       mcpuid_S := false; mcpuid_U := false; mcpuid_mcpuid'rst := n2w 0 |}
    (inhabitant MachineCSR).

(** [s] with the given memory, program counter and registers. *)
Definition set_mem_pc (m : word64 -> word8) (pc0 : word64) (s : riscv_state) : riscv_state := {|
  riscv_state_MEM8 := m;
  riscv_state_c_ExitCode := riscv_state_c_ExitCode s;
  riscv_state_c_HCSR := riscv_state_c_HCSR s;
  riscv_state_c_MCSR := riscv_state_c_MCSR s;
  riscv_state_c_NextFetch := riscv_state_c_NextFetch s;
  riscv_state_c_PC := fun _ => pc0;
  riscv_state_c_ReserveLoad := riscv_state_c_ReserveLoad s;
  riscv_state_c_SCSR := riscv_state_c_SCSR s;
  riscv_state_c_Skip := riscv_state_c_Skip s;
  riscv_state_c_UCSR := riscv_state_c_UCSR s;
  riscv_state_c_cycles := riscv_state_c_cycles s;
  riscv_state_c_fpr := riscv_state_c_fpr s;
  riscv_state_c_gpr := riscv_state_c_gpr s;
  riscv_state_c_instret := riscv_state_c_instret s;
  riscv_state_c_tlb := riscv_state_c_tlb s;
  riscv_state_c_update := riscv_state_c_update s;
  riscv_state_clock := riscv_state_clock s;
  riscv_state_done := riscv_state_done s;
  riscv_state_exception := riscv_state_exception s;
  riscv_state_log := riscv_state_log s;
  riscv_state_procID := riscv_state_procID s;
  riscv_state_totalCore := riscv_state_totalCore s |}.

Definition ex_ms : riscv_state :=
  let s := inhabitant riscv_state in {|
  riscv_state_MEM8 := ex_mem;
  riscv_state_c_ExitCode := riscv_state_c_ExitCode s;
  riscv_state_c_HCSR := riscv_state_c_HCSR s;
  riscv_state_c_MCSR := fun _ => ex_mcsr;
  riscv_state_c_NextFetch := fun _ => None;
  riscv_state_c_PC := fun _ => n2w ex_pc;
  riscv_state_c_ReserveLoad := fun _ => None;
  riscv_state_c_SCSR := riscv_state_c_SCSR s;
  riscv_state_c_Skip := riscv_state_c_Skip s;
  riscv_state_c_UCSR := riscv_state_c_UCSR s;
  riscv_state_c_cycles := fun _ => n2w 0;
  riscv_state_c_fpr := fun _ _ => n2w 0;
  riscv_state_c_gpr := fun _ => ex_reg;
  riscv_state_c_instret := fun _ => n2w 0;
  riscv_state_c_tlb := fun _ _ => None;
  riscv_state_c_update := riscv_state_c_update s;
  riscv_state_clock := n2w 0;
  riscv_state_done := false;
  riscv_state_exception := NoException;
  riscv_state_log := [];
  riscv_state_procID := n2w 0;
  riscv_state_totalCore := 1 |}.

(** ** The machine configuration *)

Definition gpr (ms : riscv_state) (r : N) : word64 :=
  riscv_state_c_gpr ms (riscv_state_procID ms) (n2w r).

Definition ex_prog_addresses : word64 -> Prop := fun ad => ex_pc <= w2n ad /\ w2n ad < ex_end.

Definition ex_mc : machine_config 64 riscv_state riscv_proj_type := {|
  prog_addresses := ex_prog_addresses;
  shared_addresses := EMPTY;
  ffi_entry_pcs := [n2w (ex_pc - 48)];
  ffi_names := [ffi.ExtCall (strlit "put")];
  ptr_reg := 10;
  len_reg := 11;
  ptr2_reg := 12;
  len2_reg := 13;
  ffi_interfer := fun _ '(_, (new_bytes, ms)) =>
    set_mem_pc (asm_write_bytearray (gpr ms 12) new_bytes (riscv_state_MEM8 ms)) (gpr ms 1) ms;
  callee_saved_regs := [24; 25; 26];
  next_interfer := fun _ ms => ms;
  halt_pc := n2w (ex_pc - 16);
  ccache_pc := n2w (ex_pc - 32);
  ccache_interfer := fun _ '(_, (_, ms)) => set_mem_pc (riscv_state_MEM8 ms) (gpr ms 1) ms;
  target := riscv_target;
  mmio_info := [] |}.

(** ** The initial Pancake state *)

(** The FFI returns the bytes it is given. *)
Definition ex_ffi : ffi_state unit :=
  initial_ffi_state (fun _ st _ bytes => Oracle_return st bytes) tt.

Definition ex_s : panSem.state 64 unit :=
  panSem.mk_state FEMPTY FEMPTY [] FEMPTY FEMPTY
    (fun ad => panSem.Word (ex_word ad))
    (stack_removeProof.addresses (n2w ex_base) 2048) EMPTY 0 false ex_ffi
    (n2w ex_base) (n2w ex_heap_end).

(** ** Facts obtained by computation *)

Lemma ex_prog_eq : ex_prog =
  [Function {| name := strlit "main"; inline := false; export := false; params := [];
               body := ex_body; fun_decl_return := One |}].
Proof. vm_compute. reflexivity. Qed.

Lemma compile_prog_max_target {B C} c (mc mc' : machine_config 64 B C) prog :
  target mc = target mc' -> compile_prog_max c mc prog = compile_prog_max c mc' prog.
Proof. intros H. unfold compile_prog_max. rewrite H. reflexivity. Qed.

(** The parts of the compiler's output that the layout depends on. *)
Lemma ex_compiled_facts : exists c',
  compile_prog_max pancake_riscv_backend_config ex_mc ex_prog =
    (Some (ex_bytes, ([n2w 4], c')), Some 2) /\
  lab_to_target.ffi_names (backend.lab_conf c') = Some [ffi.ExtCall (strlit "put")] /\
  lab_to_target.shmem_extra (backend.lab_conf c') = [].
Proof.
  assert (H : match ex_compiled with
              | (Some (_, (bm, c')), m) =>
                  (bm, m, lab_to_target.ffi_names (backend.lab_conf c'),
                   lab_to_target.shmem_extra (backend.lab_conf c'))
                  = ([n2w 4], Some 2, Some [ffi.ExtCall (strlit "put")], [])
              | _ => False
              end) by (vm_compute; reflexivity).
  assert (E : compile_prog_max pancake_riscv_backend_config ex_mc ex_prog = ex_compiled)
    by (apply compile_prog_max_target; reflexivity).
  rewrite E. unfold ex_bytes. clear E. destruct ex_compiled as [[[bs [bm c']]|] m]; [|destruct H].
  injection H as -> -> Hf Hs. exists c'. repeat split; assumption.
Qed.

Lemma ex_bytes_LENGTH : LENGTH ex_bytes = 1076.
Proof. vm_compute. reflexivity. Qed.

(** The code is in memory: a check of each byte. *)
Fixpoint code_at (n : N) (bs : list word8) : bool :=
  match bs with
  | [] => true
  | b :: bs => bool_decide (ex_mem (n2w n) = b) && code_at (n + 1) bs
  end.

Lemma ex_code_at : code_at ex_pc ex_bytes = true.
Proof. vm_compute. reflexivity. Qed.

(** ** The layout *)

Lemma w2n_small (n : N) : n < 2 ^ 64 -> w2n (n2w n : word64) = n.
Proof. intros H. rewrite w2n_n2w. apply N.mod_small, H. Qed.

Lemma w2n_align8 (ad : word64) : w2n (byte_align ad) = w2n ad / 8 * 8.
Proof.
  rewrite inst.byte_align_good by (right; reflexivity). change (dimindex 64 / 8) with 8.
  apply w2n_small. pose proof (w2n_lt ad) as H. change (dimword 64) with (2 ^ 64) in H.
  pose proof (N.Div0.mul_div_le (w2n ad) 8). lia.
Qed.

Lemma code_at_loaded : forall bs n,
  code_at n bs = true -> ex_pc <= n -> n + LENGTH bs <= ex_end ->
  read_bytearray (n2w n) (LENGTH bs)
    (fun ad => if classical_dec (ad IN ex_prog_addresses) then Some (ex_mem ad) else None) = Some bs.
Proof.
  intros bs; induction bs as [|b bs IH]; intros n H Hlo Hhi; [reflexivity|].
  cbn [LENGTH] in *. cbn [code_at] in H. apply andb_true_iff in H as [Hb H].
  apply bool_decide_spec in Hb. unfold ex_end in Hhi.
  rewrite (proj2 (read_bytearray_def _ _ _)).
  destruct (classical_dec _) as [_|C].
  2:{ exfalso; apply C. unfold pred_set.IN, ex_prog_addresses, ex_end. rewrite w2n_small by lia. lia. }
  rewrite Hb, word_add_n2w, IH; [reflexivity|exact H|lia|unfold ex_end; lia].
Qed.

Lemma code_at_in_mem (dm : word64 -> Prop) : (forall ad, dm ad -> ex_bitmap <= w2n ad) ->
  forall bs n, code_at n bs = true -> ex_pc <= n -> n + LENGTH bs <= ex_bitmap ->
  bytes_in_mem (n2w n) bs ex_mem ex_prog_addresses dm.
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

(** ** The initial state is good *)

Definition ex_asm : asm_state 64 :=
  mk_asm_state (gpr ex_ms) (fun _ => n2w 0) ex_mem ex_prog_addresses (n2w ex_pc) 1 2 false false.

Lemma riscv_ok_set_mem_pc m p ms : riscv_ok ms -> aligned 2 p -> riscv_ok (set_mem_pc m p ms).
Proof.
  unfold riscv_ok, is_true. intros H Hp. rewrite !andb_true_iff in *. cbn in *. tauto.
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

Lemma ex_start_pc_ok : start_pc_ok ex_mc (n2w ex_pc).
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

(** Register [i] of a RISC-V state related to an ASM state. *)
Lemma rel_reg t1 (ms : riscv_state) i : target_state_rel riscv_target t1 ms ->
  i < 32 -> ~ list.MEM i [0; 2; 3; 4; 31] -> gpr ms i = regs t1 i.
Proof. intros (_ & _ & _ & H & _) Hi Hm. exact (H i (conj Hi Hm)). Qed.

Lemma ex_ffi_interfer_ok : ffi_interfer_ok (n2w ex_pc) ex_mc.
Proof.
  intros ms2 k index new_bytes t1 bytes bytes2 i (Hlen & Hi & Hdom).
  change (ffi_names ex_mc) with [ffi.ExtCall (strlit "put")] in Hi, Hlen.
  rewrite ex_mmio in Hi. injection Hi as <-. cbn in Hlen. split.
  - intros _ (_ & _ & _ & Hrel & Hal). cbv zeta.
    change (target ex_mc) with riscv_target in *.
    pose proof (rel_reg _ _ 1 Hrel eq_refl ltac:(intros C; discriminate C)) as R1.
    pose proof (rel_reg _ _ 12 Hrel eq_refl ltac:(intros C; discriminate C)) as R12.
    cbn [regs set_pc] in R1, R12.
    destruct Hrel as (Hok & _ & Hmem & Hreg & _).
    cbn [ffi_interfer ex_mc]. rewrite R1, R12.
    split; [apply riscv_ok_set_mem_pc; assumption|]. split; [reflexivity|]. split.
    + intros ad Had. apply asm_write_bytearray_ext. exact (Hmem ad Had).
    + intros r (_ & Hr & Hav). exact (Hreg r (conj Hr Hav)).
  - intros [H _]. lia.
Qed.

Lemma ex_ccache_interfer_ok : ccache_interfer_ok (n2w ex_pc) ex_mc.
Proof.
  intros ms2 t1 k a1 a2 (Hrel & Hal). cbv zeta.
  change (target ex_mc) with riscv_target in *.
  pose proof (rel_reg _ _ 1 Hrel eq_refl ltac:(intros C; discriminate C)) as R1.
  cbn [regs set_pc] in R1.
  destruct Hrel as (Hok & _ & Hmem & Hreg & _).
  cbn [ccache_interfer ex_mc]. rewrite R1.
  split; [apply riscv_ok_set_mem_pc; assumption|]. split; [reflexivity|]. split.
  - intros ad Had. exact (Hmem ad Had).
  - intros r (_ & Hr & Hav). exact (Hreg r (conj Hr Hav)).
Qed.

Lemma ex_good_init_state :
  good_init_state ex_mc ex_ms ex_bytes 0 ex_asm (fun ad => wordLang.Word (ex_word ad))
    (ex_heap_stack UNION ex_bitmaps) EMPTY.
Proof.
  pose proof ex_bytes_LENGTH as HL.
  assert (Hdom : forall ad, (ex_heap_stack UNION ex_bitmaps) ad -> ex_bitmap <= w2n ad).
  { intros ad H. apply ex_dm_iff in H. unfold ex_base, ex_bitmap in *. lia. }
  unfold good_init_state.
  split. { split; [vm_compute; reflexivity|]. split; [reflexivity|].
           split; [intros ad _; reflexivity|]. split; [intros i _; reflexivity|].
           intros i Hi. cbn in Hi. lia. }
  split. { split; [intros C; discriminate C|]. repeat split; reflexivity. }
  split; [reflexivity|]. split; [exact ex_start_pc_ok|].
  split; [apply word_eq_w2n; vm_compute; reflexivity|].
  split; [intros i ms; reflexivity|].
  split; [exact ex_ffi_interfer_ok|]. split; [exact ex_ccache_interfer_ok|].
  split. { apply code_at_loaded; [exact ex_code_at|apply N.le_refl|].
           rewrite HL. vm_compute. discriminate. }
  split. { apply (code_at_in_mem _ Hdom); [exact ex_code_at|apply N.le_refl|].
           rewrite HL. vm_compute. discriminate. }
  split. { intros ad H. apply ex_dm_iff in H. unfold pred_set.IN. cbn. unfold ex_prog_addresses.
           unfold ex_pc, ex_end, ex_base, ex_bitmap in *. lia. }
  split; [exact ex_dm_align|].
  split; [reflexivity|]. split; [intros ad []|].
  split. { apply functional_extensionality; intros x; apply propositional_extensionality.
           split; [intros [_ []]|intros []]. }
  split. { intros ad. exists (ex_word (byte_align ad)). split; reflexivity. }
  split; [intros n Hn; lia|]. rewrite HL. reflexivity.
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

Ltac w_eq := apply word_eq_w2n; vm_compute; reflexivity.

Lemma ex_pan_installed :
  pan_installed ex_bytes 0 [n2w 4] 0 (Some [ffi.ExtCall (strlit "put")]) (11, 13) ex_mc [] ex_ms
    (fun x => crep_to_loopProof.wlab_wloc (panSem.memory ex_s x)) (panSem.memaddrs ex_s)
    (panSem.sh_memaddrs ex_s).
Proof.
  pose proof ex_bytes_LENGTH as HL.
  exists ex_asm, (fun ad => wordLang.Word (ex_word ad)), (n2w ex_bitmap), ex_bitmaps, EMPTY.
  cbv zeta. rewrite HL.
  replace (regs ex_asm 11) with (n2w ex_base : word64) by w_eq.
  replace (regs ex_asm 13) with (n2w ex_end : word64) by w_eq.
  split; [intros ad _; reflexivity|].
  split; [exact ex_good_init_state|].
  split. { apply functional_extensionality; intros x; apply propositional_extensionality.
           split; [intros []|intros [[] _]]. }
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|].
  split. { apply functional_extensionality; intros x; apply propositional_extensionality.
           split; [|intros []]. intros [H1 H2]. apply ex_heap_stack_iff in H1.
           unfold pred_set.IN, ex_bitmaps, ex_base, ex_bitmap in *. lia. }
  do 5 (split; [f_equal; w_eq|]).
  split; [apply ex_bitmap_star; f_equal; w_eq|].
  split; [reflexivity|].
  intros i Hi. change (ffi_names ex_mc) with [ffi.ExtCall (strlit "put")] in Hi.
  rewrite ex_mmio in Hi. injection Hi as <-.
  split; [reflexivity|]. split; [reflexivity|]. vm_compute. reflexivity.
Qed.

(** ** The source semantics *)

(** The one observable event: [put] is called with the byte 72. *)
Definition ex_events : list io_event := [IO_event (ffi.ExtCall (strlit "put")) [n2w 72] []].

Lemma ex_base_in : (n2w ex_base : word64) IN panSem.memaddrs ex_s.
Proof.
  cbn [panSem.memaddrs ex_s]. rewrite stack_removeProof.addresses_thm.
  exists 0. split; [w_eq|reflexivity].
Qed.

Lemma ex_base_align : byte_align (n2w ex_base) = (n2w ex_base : word64).
Proof. w_eq. Qed.

Lemma ex_body_run (s : panSem.state 64 unit) :
  panSem.memaddrs s = panSem.memaddrs ex_s -> panSem.be s = false -> panSem.ffi s = ex_ffi ->
  panSem.base_addr s = n2w ex_base ->
  exists s', panSem.evaluate (ex_body, s) = (Some (panSem.Return (panSem.Val (panSem.Word (n2w 0)))), s') /\
    io_events (panSem.ffi s') = ex_events.
Proof.
  intros Hd Hbe Hffi Hb. pose proof ex_base_in as Hin. rewrite <- Hd in Hin.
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

Lemma ex_source_semantics :
  panSem.semantics_decls ex_s (strlit "main") ex_prog = Terminate Success ex_events.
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

(** ** The hypotheses hold together *)

Lemma ex_is_riscv : is_riscv_machine_config ex_mc.
Proof. repeat split. Qed.

Lemma ex_dist : (n2w ex_heap_end + word_2comp (n2w 1) * n2w ex_base)%w = (n2w 16384 : word64).
Proof. w_eq. Qed.

(** Every hypothesis of [pan_to_target_compile_semantics_riscv], in its
    order, at the example's values. *)
Theorem riscv_hypotheses_satisfiable : exists c',
  is_riscv_machine_config ex_mc /\
  compile_prog_max pancake_riscv_backend_config ex_mc ex_prog = (Some (ex_bytes,([n2w 4],c')), Some 2) /\
  pancake_good_code ex_prog /\
  pan_to_wordProof.distinct_params (functions ex_prog) /\
  ALL_DISTINCT (MAP FST (functions ex_prog)) /\
  panSem.code ex_s = FEMPTY /\ panSem.locals ex_s = FEMPTY /\ panSem.globals ex_s = FEMPTY /\
  size_of_eids ex_prog < dimword 64 /\ panSem.eshapes ex_s = FEMPTY /\
  word_lo (n2w 0) (get_reg (target ex_mc) ex_ms (len_reg ex_mc)) /\
  0 = (let dec_shs := pan_globals.dec_shapes ex_prog in
    let struct_ctxt := panSem.decs_stcnames [] ex_prog in
    SUM (MAP (size_of_sh_with_ctxt (THE struct_ctxt)) dec_shs)) /\
  word_lo (get_reg (target ex_mc) ex_ms (len_reg ex_mc)) (get_reg (target ex_mc) ex_ms (ptr2_reg ex_mc)) /\
  get_reg (target ex_mc) ex_ms (len_reg ex_mc) = panSem.base_addr ex_s /\
  pan_to_wordProof.globals_allocatable ex_s ex_prog /\
  2048 = w2n (get_reg (target ex_mc) ex_ms (ptr2_reg ex_mc) + word_2comp (n2w 1) * panSem.base_addr ex_s)%w DIV (dimindex 64 DIV 8) /\
  panSem.top_addr ex_s = (panSem.base_addr ex_s + bytes_in_word * n2w 2048 - n2w (0 * dimindex 64 DIV 8))%w /\
  0 <= 2048 /\
  panSem.memaddrs ex_s = stack_removeProof.addresses (get_reg (target ex_mc) ex_ms (len_reg ex_mc)) (2048 - 0) /\
  alignment.aligned (backend_common.word_shift 64 + 1) (get_reg (target ex_mc) ex_ms (ptr2_reg ex_mc) + word_2comp (n2w 1) * get_reg (target ex_mc) ex_ms (len_reg ex_mc))%w /\
  n2w 18424 = (get_reg (target ex_mc) ex_ms (len_reg ex_mc) + bytes_in_word * n2w stack_remove.max_stack_alloc)%w /\
  n2w 63496 = (get_reg (target ex_mc) ex_ms (len2_reg ex_mc) - bytes_in_word * n2w stack_remove.max_stack_alloc)%w /\
  word_ls (n2w 18424) (get_reg (target ex_mc) ex_ms (ptr2_reg ex_mc)) /\
  word_ls (get_reg (target ex_mc) ex_ms (ptr2_reg ex_mc)) (n2w 63496) /\
  w2n (get_reg (target ex_mc) ex_ms (ptr2_reg ex_mc) + word_2comp (n2w 1) * get_reg (target ex_mc) ex_ms (len_reg ex_mc))%w <=
    w2n (bytes_in_word : word 64) * (2 * data_to_word.max_heap_limit 64 (backend.data_conf pancake_riscv_backend_config) - 1) /\
  panSem.ffi ex_s = ex_ffi /\ big_endian (asmProps.config (target ex_mc)) = panSem.be ex_s /\
  pan_installed ex_bytes 0 [n2w 4] 0 (lab_to_target.ffi_names (backend.lab_conf c'))
    (backendProof.heap_regs (stack_to_lab.reg_names (backend.stack_conf pancake_riscv_backend_config))) ex_mc
    (lab_to_target.shmem_extra (backend.lab_conf c')) ex_ms
    (fun x => crep_to_loopProof.wlab_wloc (panSem.memory ex_s x)) (panSem.memaddrs ex_s) (panSem.sh_memaddrs ex_s) /\
  strlit "main" = strlit "main" /\ panSem.semantics_decls ex_s (strlit "main") ex_prog <> Fail.
Proof.
  destruct ex_compiled_facts as (c' & Hc & Hf & Hs). exists c'.
  rewrite Hf, Hs.
  replace (backendProof.heap_regs _) with (11, 13) by (vm_compute; reflexivity).
  replace (get_reg (target ex_mc) ex_ms (len_reg ex_mc)) with (n2w ex_base : word64) by w_eq.
  replace (get_reg (target ex_mc) ex_ms (ptr2_reg ex_mc)) with (n2w ex_heap_end : word64) by w_eq.
  replace (get_reg (target ex_mc) ex_ms (len2_reg ex_mc)) with (n2w ex_end : word64) by w_eq.
  split; [exact ex_is_riscv|]. split; [exact Hc|].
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
      replace (panSem.top_addr ex_s + bytes_in_word * n2w _)%w with (n2w ex_heap_end : word64) by w_eq.
      change (bytes_in_word : word64) with (n2w 8 : word64).
      rewrite word_mul_n2w, word_add_n2w, !w2n_small by (unfold ex_base, ex_heap_end; lia).
      unfold ex_base, ex_heap_end. lia.
    - vm_compute. reflexivity. }
  cbn [panSem.base_addr panSem.top_addr ex_s]. rewrite ex_dist.
  split; [vm_compute; reflexivity|]. split; [w_eq|]. split; [discriminate|].
  split; [reflexivity|]. split; [vm_compute; reflexivity|].
  split; [w_eq|]. split; [w_eq|]. split; [vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|]. split; [vm_compute; discriminate|].
  split; [reflexivity|]. split; [reflexivity|]. split; [exact ex_pan_installed|].
  split; [reflexivity|]. rewrite ex_source_semantics. discriminate.
Qed.

(** ** What the theorem says about the example *)

(** The static stack bound, 2, is below the available stack, so the
    resource-limit escape does not apply. *)
Lemma ex_stack_fits :
  option_lt (Some 2) (Some (FST (backendProof.read_limits (asmProps.config (target ex_mc))
    pancake_riscv_backend_config ex_mc ex_ms))).
Proof. vm_compute. reflexivity. Qed.

(** The only behaviour of the machine is the source program's. *)
Theorem riscv_example_machine_sem :
  machine_sem ex_mc ex_ffi ex_ms = (fun b => b = Terminate Success ex_events).
Proof.
  destruct riscv_hypotheses_satisfiable as (c' & Hmc & H).
  pose proof (pan_to_target_compile_semantics_riscv ex_mc ex_prog ex_bytes [n2w 4] c' (Some 2)
    ex_s ex_ms 0 2048 (n2w 18424) (n2w 63496) ex_ffi 0 0 (strlit "main") Hmc H) as R.
  rewrite (proj2 (bool_decide_spec _) ex_stack_fits), ex_source_semantics in R.
  assert (I : forall b, machine_sem ex_mc ex_ffi ex_ms b -> b = Terminate Success ex_events)
    by (intros b Hb; exact (R b Hb)).
  apply functional_extensionality; intros b; apply propositional_extensionality. split; [apply I|].
  intros ->. destruct (targetProps.machine_sem_total ex_mc ex_ffi ex_ms) as [b Hb].
  rewrite <- (I b Hb). exact Hb.
Qed.

(** The compiled program, run on the L3 RISC-V model, halts successfully
    after one FFI call, [put] with the byte 72. *)
Theorem riscv_example_runs : exists k ms' st',
  targetSem.evaluate ex_mc ex_ffi k ex_ms = (Halt Success, (ms', st')) /\
  io_events st' = [IO_event (ffi.ExtCall (strlit "put")) [n2w 72] []].
Proof.
  assert (H : machine_sem ex_mc ex_ffi ex_ms (Terminate Success ex_events))
    by (rewrite riscv_example_machine_sem; reflexivity).
  exact H.
Qed.
