(** * RISC-V configuration for Pancake

    Flapjack-specific instantiation (no HOL original): the RISC-V
    configuration that Pancake compiles with, [pancake_backend_conf] of
    [riscv_backend_config], and the premises of
    [pan_to_target_compile_semantics] that depend only on the configuration.
    The ARMv8 counterpart is [arm8_pancake_config].

    Counterparts in Flapjack:
    [Flapjack/Compiler/Backend/RiscVConfig/PancakeConfigOk.lean]
    ([riscvPancakeBackendConfigOk], [riscvPancakeInitOk]) and
    [Flapjack/Pancake/Proofs/PanToTarget/RiscVInstance.lean]
    ([riscvPancakeHeapLimit_lt]).

    [pancake_backend_conf] changes only [data_conf.gc_kind], and neither
    [backend_config_ok] nor [mc_init_ok] reads that field, so both
    obligations follow from the [riscv_backend_config] ones by conversion. *)

From Galette Require Import Base Classical.
From Galette.HOL.src.num.theories Require Import arithmetic.
From Galette.HOL.src.n_bit Require Import words byte.
From Galette.HOL.examples.l3_machine_code.riscv.model Require Import riscv.
From Galette.cakeml.compiler.backend Require data_to_word.
From Galette.cakeml.compiler.backend Require Import backend.
From Galette.cakeml.compiler.backend.semantics Require Import targetSem.
From Galette.cakeml.compiler.backend.proofs Require Import backendProof.
From Galette.cakeml.compiler.encoders.riscv Require Import riscv_target.
From Galette.cakeml.compiler.backend.riscv Require Import riscv_config.
From Galette.cakeml.compiler.backend.riscv.proofs Require Import riscv_configProof.
From Galette.cakeml.compiler Require Import compiler.
Open Scope N_scope.

Definition pancake_riscv_backend_config : backend.config :=
  pancake_backend_conf riscv_backend_config.

Lemma riscv_backend_config_ok_pancake :
  backendProof.backend_config_ok riscv_config pancake_riscv_backend_config.
Proof.
  unfold pancake_riscv_backend_config, pancake_backend_conf, set_data_conf,
    backendProof.backend_config_ok.
  exact riscv_backend_config_ok.
Qed.

Lemma riscv_init_ok_pancake
    (mc : targetSem.machine_config 64 riscv_state riscv_proj_type) :
  is_riscv_machine_config mc ->
  backendProof.mc_init_ok riscv_config pancake_riscv_backend_config mc.
Proof.
  intros H.
  unfold pancake_riscv_backend_config, pancake_backend_conf, set_data_conf.
  exact (riscv_init_ok mc H).
Qed.

(** The heap bound that [pan_to_target_compile_semantics] assumes of the
    configuration. *)
Lemma riscv_pancake_heap_limit_lt :
  w2n (bytes_in_word : word64) *
    (2 * data_to_word.max_heap_limit 64 (backend.data_conf pancake_riscv_backend_config) - 1)
  < dimword 64.
Proof. vm_compute. reflexivity. Qed.
