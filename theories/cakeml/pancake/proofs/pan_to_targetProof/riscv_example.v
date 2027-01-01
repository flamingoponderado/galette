(** * The RISC-V compiler correctness theorem applies to a concrete program

    Galette-specific (no HOL original, hence untagged).  The hypotheses of
    [pan_to_target_compile_semantics_riscv] are shown to be satisfiable
    together ([riscv_hypotheses_satisfiable]) for the program of [example],
    whose header describes what is chosen.  This file adds the initial
    RISC-V state [riscv_ms] and the facts that depend on the target.  The
    theorem then yields a closed statement about the L3 machine
    ([riscv_example_runs]): started in [riscv_ms], it halts successfully after
    the single FFI call [put] with the byte 72.

    The program is parsed and compiled by [vm_compute], so the code in
    memory is what [compile_prog_max] returns. *)

From Galette Require Import Base.
From Galette.HOL.src.list.src Require Import list.
From Galette.HOL.src.coretypes Require Import pair option.
From Galette.HOL.src.n_bit Require Import words alignment.
From Galette.HOL.src.string Require Import string.
From Galette.HOL.src.pred_set.src Require Import pred_set.
From Galette.cakeml.pancake.proofs Require Import pan_to_targetProof.
From Galette.cakeml.basis.pure Require Import mlstring.
From Galette.cakeml.semantics.ffi Require Import ffi.
From Galette.cakeml.compiler.encoders.asm Require asmProps.
From Galette.cakeml.compiler.backend.semantics Require Import targetSem.
From Galette.cakeml.compiler.backend.proofs Require backendProof.
From Galette.HOL.examples.l3_machine_code.riscv.model Require Import riscv.
From Galette.cakeml.compiler.encoders.riscv Require Import riscv_target.
From Galette.cakeml.compiler.backend.riscv.proofs Require Import riscv_configProof riscv_pancake_config.
From Galette.cakeml.pancake.proofs.pan_to_targetProof Require Import riscv_instance.
From Galette.cakeml.pancake.proofs.pan_to_targetProof Require Import example.
Open Scope N_scope.

(** ** The code *)

Definition riscv_bytes : list word8 := bytes_of (compile_ex riscv_target pancake_riscv_backend_config).

Definition riscv_code : list word64 := words_of 135 riscv_bytes.

Definition riscv_mem : word64 -> word8 := ex_mem riscv_code (LENGTH riscv_bytes).

(** ** The initial machine state *)

Definition riscv_reg (r : word5) : word64 :=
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
Definition riscv_mcsr : MachineCSR :=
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

Definition riscv_ms : riscv_state :=
  let s := inhabitant riscv_state in {|
  riscv_state_MEM8 := riscv_mem;
  riscv_state_c_ExitCode := riscv_state_c_ExitCode s;
  riscv_state_c_HCSR := riscv_state_c_HCSR s;
  riscv_state_c_MCSR := fun _ => riscv_mcsr;
  riscv_state_c_NextFetch := fun _ => None;
  riscv_state_c_PC := fun _ => n2w ex_pc;
  riscv_state_c_ReserveLoad := fun _ => None;
  riscv_state_c_SCSR := riscv_state_c_SCSR s;
  riscv_state_c_Skip := riscv_state_c_Skip s;
  riscv_state_c_UCSR := riscv_state_c_UCSR s;
  riscv_state_c_cycles := fun _ => n2w 0;
  riscv_state_c_fpr := fun _ _ => n2w 0;
  riscv_state_c_gpr := fun _ => riscv_reg;
  riscv_state_c_instret := fun _ => n2w 0;
  riscv_state_c_tlb := fun _ _ => None;
  riscv_state_c_update := riscv_state_c_update s;
  riscv_state_clock := n2w 0;
  riscv_state_done := false;
  riscv_state_exception := NoException;
  riscv_state_log := [];
  riscv_state_procID := n2w 0;
  riscv_state_totalCore := 1 |}.

Definition riscv_mc : machine_config 64 riscv_state riscv_proj_type :=
  ex_mc riscv_target set_mem_pc 10 11 12 13 [24; 25; 26].

Definition riscv_s : panSem.state 64 unit := ex_s riscv_code (LENGTH riscv_bytes).

(** ** The hypotheses hold together *)

Lemma riscv_compiled_ok : compiled_ok (compile_ex riscv_target pancake_riscv_backend_config).
Proof. vm_compute. reflexivity. Qed.

Lemma riscv_bytes_LENGTH : LENGTH riscv_bytes <= 4096.
Proof. vm_compute. discriminate. Qed.

(** The code is in memory: a check of each byte. *)
Lemma riscv_code_at : code_at riscv_mem ex_pc riscv_bytes = true.
Proof. vm_compute. reflexivity. Qed.

Lemma riscv_ok_set_mem_pc m p x : riscv_ok x -> aligned 2 p -> riscv_ok (set_mem_pc m p x).
Proof. unfold riscv_ok, is_true. intros H Hp. cbv zeta in *. rewrite !andb_true_iff in *. cbn in *. tauto. Qed.

Theorem riscv_hypotheses_satisfiable : exists c',
  is_riscv_machine_config riscv_mc /\
  correctness_hypotheses pancake_riscv_backend_config riscv_mc ex_prog riscv_bytes [n2w 4] c' (Some 2)
    riscv_s riscv_ms 0 2048 (n2w 18424) (n2w 63496) ex_ffi 0 0 (strlit "main").
Proof.
  destruct (example_hypotheses_hold riscv_target pancake_riscv_backend_config set_mem_pc
    10 11 12 13 [24; 25; 26]
    riscv_bytes riscv_code riscv_ms) as [c' H].
  - exact riscv_ok_set_mem_pc.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - w_eq.
  - split; [reflexivity|intros C; discriminate C].
  - split; [reflexivity|intros C; discriminate C].
  - vm_compute. reflexivity.
  - reflexivity.
  - reflexivity.
  - w_eq.
  - w_eq.
  - w_eq.
  - exact riscv_compiled_ok.
  - reflexivity.
  - exact riscv_bytes_LENGTH.
  - exact riscv_code_at.
  - vm_compute. reflexivity.
  - vm_compute. discriminate.
  - exists c'. split; [repeat split|exact H].
Qed.

(** ** What the theorem says about the example *)

(** The static stack bound, 2, is below the available stack, so the
    resource-limit escape does not apply. *)
Lemma riscv_stack_fits :
  option_lt (Some 2) (Some (FST (backendProof.read_limits (asmProps.config (target riscv_mc))
    pancake_riscv_backend_config riscv_mc riscv_ms))).
Proof. vm_compute. reflexivity. Qed.

Lemma riscv_only_behaviour b :
  machine_sem riscv_mc ex_ffi riscv_ms b -> b = Terminate Success ex_events.
Proof.
  destruct riscv_hypotheses_satisfiable as (c' & Hmc & H).
  pose proof (pan_to_target_compile_semantics_riscv riscv_mc ex_prog riscv_bytes [n2w 4] c' (Some 2)
    riscv_s riscv_ms 0 2048 (n2w 18424) (n2w 63496) ex_ffi 0 0 (strlit "main") Hmc H) as R.
  unfold riscv_s in R.
  rewrite (proj2 (bool_decide_spec _) riscv_stack_fits), ex_source_semantics in R.
  exact (R b).
Qed.

(** The only behaviour of the machine is the source program's. *)
Theorem riscv_example_machine_sem :
  machine_sem riscv_mc ex_ffi riscv_ms = (fun b => b = Terminate Success ex_events).
Proof. exact (proj1 (ex_runs _ _ riscv_only_behaviour)). Qed.

(** The compiled program, run on the L3 RISC-V model, halts successfully
    after one FFI call, [put] with the byte 72. *)
Theorem riscv_example_runs : exists k ms' st',
  targetSem.evaluate riscv_mc ex_ffi k riscv_ms = (targetSem.Halt Success, (ms', st')) /\
  io_events st' = [IO_event (ffi.ExtCall (strlit "put")) [n2w 72] []].
Proof. exact (proj2 (ex_runs _ _ riscv_only_behaviour)). Qed.
