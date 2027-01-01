(** * The x86-64 compiler correctness theorem applies to a concrete program

    Galette-specific (no HOL original, hence untagged).  The hypotheses of
    [pan_to_target_compile_semantics_x64] are shown to be satisfiable
    together ([x64_hypotheses_satisfiable]) for the program of [example],
    whose header describes what is chosen.  This file adds the initial
    x86-64 state [x64_ms] and the facts that depend on the target.  The
    theorem then yields a closed statement about the L3 machine
    ([x64_example_runs]): started in [x64_ms], it halts successfully after
    the single FFI call [put] with the byte 72.

    The program is parsed and compiled by [vm_compute], so the code in
    memory is what [compile_prog_max] returns.

    x86-64 has no link register in CakeML's configuration, so after an FFI
    call the machine continues at the address in register 0 (RAX), as
    [ffi_interfer_ok] requires. *)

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
From Galette.HOL.examples.l3_machine_code.x64.model Require Import x64.
From Galette.cakeml.compiler.encoders.x64 Require Import x64_target.
From Galette.cakeml.compiler.backend.x64.proofs Require Import x64_configProof x64_pancake_config.
From Galette.cakeml.pancake.proofs.pan_to_targetProof Require Import x64_instance.
From Galette.cakeml.pancake.proofs.pan_to_targetProof Require Import example.
Open Scope N_scope.

(** ** The code *)

Definition x64_bytes : list word8 := bytes_of (compile_ex x64_target pancake_x64_backend_config).

Definition x64_code : list word64 := words_of 135 x64_bytes.

Definition x64_mem : word64 -> word8 := ex_mem x64_code (LENGTH x64_bytes).

(** ** The initial machine state *)

Definition x64_reg (r : Zreg) : word64 :=
  match r with
  | RSI => n2w ex_base
  | RDX => n2w ex_heap_end
  | RCX => n2w ex_end
  | _ => n2w 0
  end.

(** All floating-point exceptions masked, rounding to nearest. *)
Definition x64_mxcsr : MXCSR := {|
  MXCSR_DAZ := false; MXCSR_DE := false; MXCSR_DM := true; MXCSR_FZ := false;
  MXCSR_IE := false; MXCSR_IM := true; MXCSR_OE := false; MXCSR_OM := true;
  MXCSR_PE := false; MXCSR_PM := true; MXCSR_RC := n2w 0; MXCSR_Reserved := n2w 0;
  MXCSR_UE := false; MXCSR_UM := true; MXCSR_ZE := false; MXCSR_ZM := true |}.

(** [s] with the given memory and program counter. *)
Definition set_mem_pc (m : word64 -> word8) (pc0 : word64) (s : x64_state) : x64_state := {|
  x64_state_EFLAGS := x64_state_EFLAGS s;
  x64_state_MEM := m;
  x64_state_MXCSR := x64_state_MXCSR s;
  x64_state_REG := x64_state_REG s;
  x64_state_RIP := pc0;
  x64_state_XMM_REG := x64_state_XMM_REG s;
  x64_state_exception := x64_state_exception s |}.

(** The initial state; the flags are unknown. *)
Definition x64_ms : x64_state := {|
  x64_state_EFLAGS := fun _ => None;
  x64_state_MEM := x64_mem;
  x64_state_MXCSR := x64_mxcsr;
  x64_state_REG := x64_reg;
  x64_state_RIP := n2w ex_pc;
  x64_state_XMM_REG := fun _ => n2w 0;
  x64_state_exception := NoException |}.

Definition x64_mc : machine_config 64 x64_state x64_proj_type :=
  ex_mc x64_target set_mem_pc 7 6 2 1 [12; 13; 14].

Definition x64_s : panSem.state 64 unit := ex_s x64_code (LENGTH x64_bytes).

(** ** The hypotheses hold together *)

Lemma x64_compiled_ok : compiled_ok (compile_ex x64_target pancake_x64_backend_config).
Proof. vm_compute. reflexivity. Qed.

Lemma x64_bytes_LENGTH : LENGTH x64_bytes <= 4096.
Proof. vm_compute. discriminate. Qed.

(** The code is in memory: a check of each byte. *)
Lemma x64_code_at : code_at x64_mem ex_pc x64_bytes = true.
Proof. vm_compute. reflexivity. Qed.

Lemma x64_ok_set_mem_pc m p x : x64_ok x -> aligned 0 p -> x64_ok (set_mem_pc m p x).
Proof. unfold x64_ok, is_true. intros H Hp. cbv zeta in *. rewrite !andb_true_iff in *. cbn in *. tauto. Qed.

Theorem x64_hypotheses_satisfiable : exists c',
  is_x64_machine_config x64_mc /\
  correctness_hypotheses pancake_x64_backend_config x64_mc ex_prog x64_bytes [n2w 4] c' (Some 2)
    x64_s x64_ms 0 2048 (n2w 18424) (n2w 63496) ex_ffi 0 0 (strlit "main").
Proof.
  destruct (example_hypotheses_hold x64_target pancake_x64_backend_config set_mem_pc
    7 6 2 1 [12; 13; 14]
    x64_bytes x64_code x64_ms) as [c' H].
  - exact x64_ok_set_mem_pc.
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
  - exact x64_compiled_ok.
  - reflexivity.
  - exact x64_bytes_LENGTH.
  - exact x64_code_at.
  - vm_compute. reflexivity.
  - vm_compute. discriminate.
  - exists c'. split; [repeat split|exact H].
Qed.

(** ** What the theorem says about the example *)

(** The static stack bound, 2, is below the available stack, so the
    resource-limit escape does not apply. *)
Lemma x64_stack_fits :
  option_lt (Some 2) (Some (FST (backendProof.read_limits (asmProps.config (target x64_mc))
    pancake_x64_backend_config x64_mc x64_ms))).
Proof. vm_compute. reflexivity. Qed.

Lemma x64_only_behaviour b :
  machine_sem x64_mc ex_ffi x64_ms b -> b = Terminate Success ex_events.
Proof.
  destruct x64_hypotheses_satisfiable as (c' & Hmc & H).
  pose proof (pan_to_target_compile_semantics_x64 x64_mc ex_prog x64_bytes [n2w 4] c' (Some 2)
    x64_s x64_ms 0 2048 (n2w 18424) (n2w 63496) ex_ffi 0 0 (strlit "main") Hmc H) as R.
  unfold x64_s in R.
  rewrite (proj2 (bool_decide_spec _) x64_stack_fits), ex_source_semantics in R.
  exact (R b).
Qed.

(** The only behaviour of the machine is the source program's. *)
Theorem x64_example_machine_sem :
  machine_sem x64_mc ex_ffi x64_ms = (fun b => b = Terminate Success ex_events).
Proof. exact (proj1 (ex_runs _ _ x64_only_behaviour)). Qed.

(** The compiled program, run on the L3 x86-64 model, halts successfully
    after one FFI call, [put] with the byte 72. *)
Theorem x64_example_runs : exists k ms' st',
  targetSem.evaluate x64_mc ex_ffi k x64_ms = (targetSem.Halt Success, (ms', st')) /\
  io_events st' = [IO_event (ffi.ExtCall (strlit "put")) [n2w 72] []].
Proof. exact (proj2 (ex_runs _ _ x64_only_behaviour)). Qed.
