(** * The ARMv8 compiler correctness theorem applies to a concrete program

    Galette-specific (no HOL original, hence untagged).  The hypotheses of
    [pan_to_target_compile_semantics_arm8] are shown to be satisfiable
    together ([arm8_hypotheses_satisfiable]) for the program of [example],
    whose header describes what is chosen.  This file adds the initial
    ARMv8 state [arm8_ms] and the facts that depend on the target.  The
    theorem then yields a closed statement about the L3 machine
    ([arm8_example_runs]): started in [arm8_ms], it halts successfully after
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
From Galette.HOL.examples.l3_machine_code.arm8.model Require Import arm8.
From Galette.cakeml.compiler.encoders.arm8 Require Import arm8_target.
From Galette.cakeml.compiler.backend.arm8.proofs Require Import arm8_configProof arm8_pancake_config.
From Galette.cakeml.pancake.proofs.pan_to_targetProof Require Import arm8_instance.
From Galette.cakeml.pancake.proofs.pan_to_targetProof Require Import example.
Open Scope N_scope.

(** ** The code *)

Definition arm8_bytes : list word8 := bytes_of (compile_ex arm8_target pancake_arm8_backend_config).

Definition arm8_code : list word64 := words_of 135 arm8_bytes.

Definition arm8_mem : word64 -> word8 := ex_mem arm8_code (LENGTH arm8_bytes).

(** ** The initial machine state *)

Definition arm8_reg (r : word5) : word64 :=
  let n := w2n r in
  if n =? 1 then n2w ex_base
  else if n =? 2 then n2w ex_heap_end
  else if n =? 3 then n2w ex_end
  else n2w 0.

(** User mode, little-endian, no stack alignment check, no address tagging. *)
Definition arm8_pstate : ProcState := {|
  ProcState_C := false; ProcState_EL := n2w 0; ProcState_N := false;
  ProcState_SPS := false; ProcState_V := false; ProcState_Z := false |}.

Definition arm8_sctlr : SCTLRType := {|
  SCTLRType_A := false; SCTLRType_E0E := false; SCTLRType_EE := false;
  SCTLRType_SA := false; SCTLRType_SA0 := false; SCTLRType_sctlrtype'rst := n2w 0 |}.

Definition arm8_tcr : TCR_EL1 := {|
  TCR_EL1_TBI0 := false; TCR_EL1_TBI1 := false; TCR_EL1_tcr_el1'rst := n2w 0 |}.

(** [s] with the given memory and program counter. *)
Definition set_mem_pc (m : word64 -> word8) (pc0 : word64) (s : arm8_state) : arm8_state := {|
  arm8_state_MEM := m;
  arm8_state_PC := pc0;
  arm8_state_PSTATE := arm8_state_PSTATE s;
  arm8_state_REG := arm8_state_REG s;
  arm8_state_SCTLR_EL1 := arm8_state_SCTLR_EL1 s;
  arm8_state_SCTLR_EL2 := arm8_state_SCTLR_EL2 s;
  arm8_state_SCTLR_EL3 := arm8_state_SCTLR_EL3 s;
  arm8_state_SP_EL0 := arm8_state_SP_EL0 s;
  arm8_state_SP_EL1 := arm8_state_SP_EL1 s;
  arm8_state_SP_EL2 := arm8_state_SP_EL2 s;
  arm8_state_SP_EL3 := arm8_state_SP_EL3 s;
  arm8_state_TCR_EL1 := arm8_state_TCR_EL1 s;
  arm8_state_TCR_EL2 := arm8_state_TCR_EL2 s;
  arm8_state_TCR_EL3 := arm8_state_TCR_EL3 s;
  arm8_state_branch_hint := arm8_state_branch_hint s;
  arm8_state_exception := arm8_state_exception s |}.

(** Fields that [arm8_ok] does not constrain are arbitrary. *)
Definition arm8_ms : arm8_state := {|
  arm8_state_MEM := arm8_mem;
  arm8_state_PC := n2w ex_pc;
  arm8_state_PSTATE := arm8_pstate;
  arm8_state_REG := arm8_reg;
  arm8_state_SCTLR_EL1 := arm8_sctlr;
  arm8_state_SCTLR_EL2 := arm8_state_SCTLR_EL2 (inhabitant arm8_state);
  arm8_state_SCTLR_EL3 := arm8_state_SCTLR_EL3 (inhabitant arm8_state);
  arm8_state_SP_EL0 := arm8_state_SP_EL0 (inhabitant arm8_state);
  arm8_state_SP_EL1 := arm8_state_SP_EL1 (inhabitant arm8_state);
  arm8_state_SP_EL2 := arm8_state_SP_EL2 (inhabitant arm8_state);
  arm8_state_SP_EL3 := arm8_state_SP_EL3 (inhabitant arm8_state);
  arm8_state_TCR_EL1 := arm8_tcr;
  arm8_state_TCR_EL2 := arm8_state_TCR_EL2 (inhabitant arm8_state);
  arm8_state_TCR_EL3 := arm8_state_TCR_EL3 (inhabitant arm8_state);
  arm8_state_branch_hint := None;
  arm8_state_exception := NoException |}.

Definition arm8_mc : machine_config 64 arm8_state arm8_proj_type :=
  ex_mc arm8_target set_mem_pc 0 1 2 3 [19; 20; 21; 22; 23; 24; 25; 26; 27; 28].

Definition arm8_s : panSem.state 64 unit := ex_s arm8_code (LENGTH arm8_bytes).

(** ** The hypotheses hold together *)

Lemma arm8_compiled_ok : compiled_ok (compile_ex arm8_target pancake_arm8_backend_config).
Proof. vm_compute. reflexivity. Qed.

Lemma arm8_bytes_LENGTH : LENGTH arm8_bytes <= 4096.
Proof. vm_compute. discriminate. Qed.

(** The code is in memory: a check of each byte. *)
Lemma arm8_code_at : code_at arm8_mem ex_pc arm8_bytes = true.
Proof. vm_compute. reflexivity. Qed.

Lemma arm8_ok_set_mem_pc m p x : arm8_ok x -> aligned 2 p -> arm8_ok (set_mem_pc m p x).
Proof. unfold arm8_ok, is_true. intros H Hp. cbv zeta in *. rewrite !andb_true_iff in *. cbn in *. tauto. Qed.

Theorem arm8_hypotheses_satisfiable : exists c',
  is_arm8_machine_config arm8_mc /\
  correctness_hypotheses pancake_arm8_backend_config arm8_mc ex_prog arm8_bytes [n2w 4] c' (Some 2)
    arm8_s arm8_ms 0 2048 (n2w 18424) (n2w 63496) ex_ffi 0 0 (strlit "main").
Proof.
  destruct (example_hypotheses_hold arm8_target pancake_arm8_backend_config set_mem_pc
    0 1 2 3 [19; 20; 21; 22; 23; 24; 25; 26; 27; 28]
    arm8_bytes arm8_code arm8_ms) as [c' H].
  - exact arm8_ok_set_mem_pc.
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
  - exact arm8_compiled_ok.
  - reflexivity.
  - exact arm8_bytes_LENGTH.
  - exact arm8_code_at.
  - vm_compute. reflexivity.
  - vm_compute. discriminate.
  - exists c'. split; [repeat split|exact H].
Qed.

(** ** What the theorem says about the example *)

(** The static stack bound, 2, is below the available stack, so the
    resource-limit escape does not apply. *)
Lemma arm8_stack_fits :
  option_lt (Some 2) (Some (FST (backendProof.read_limits (asmProps.config (target arm8_mc))
    pancake_arm8_backend_config arm8_mc arm8_ms))).
Proof. vm_compute. reflexivity. Qed.

Lemma arm8_only_behaviour b :
  machine_sem arm8_mc ex_ffi arm8_ms b -> b = Terminate Success ex_events.
Proof.
  destruct arm8_hypotheses_satisfiable as (c' & Hmc & H).
  pose proof (pan_to_target_compile_semantics_arm8 arm8_mc ex_prog arm8_bytes [n2w 4] c' (Some 2)
    arm8_s arm8_ms 0 2048 (n2w 18424) (n2w 63496) ex_ffi 0 0 (strlit "main") Hmc H) as R.
  unfold arm8_s in R.
  rewrite (proj2 (bool_decide_spec _) arm8_stack_fits), ex_source_semantics in R.
  exact (R b).
Qed.

(** The only behaviour of the machine is the source program's. *)
Theorem arm8_example_machine_sem :
  machine_sem arm8_mc ex_ffi arm8_ms = (fun b => b = Terminate Success ex_events).
Proof. exact (proj1 (ex_runs _ _ arm8_only_behaviour)). Qed.

(** The compiled program, run on the L3 ARMv8 model, halts successfully
    after one FFI call, [put] with the byte 72. *)
Theorem arm8_example_runs : exists k ms' st',
  targetSem.evaluate arm8_mc ex_ffi k arm8_ms = (targetSem.Halt Success, (ms', st')) /\
  io_events st' = [IO_event (ffi.ExtCall (strlit "put")) [n2w 72] []].
Proof. exact (proj2 (ex_runs _ _ arm8_only_behaviour)). Qed.
