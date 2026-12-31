(** * x86-64 configuration for Pancake

    Flapjack-specific instantiation (no HOL original): the x86-64
    configuration that Pancake compiles with, [pancake_backend_conf] of
    [x64_backend_config], and the configuration obligations it needs.

    Counterparts in Flapjack:
    [Flapjack/Compiler/Backend/X64Config/BackendConfig.lean]
    ([pancakeX64BackendConfig]),
    [Flapjack/Compiler/Backend/X64Config/BackendProof.lean]
    ([x64BackendConfigOk], [backendConfigOk_pancakeX64BackendConfig]) and
    [Flapjack/Compiler/Backend/X64Config/Proofs.lean]
    ([x64InitOk]).

    [pancake_backend_conf] changes only [data_conf.gc_kind], and neither
    [backend_config_ok] nor [mc_init_ok] reads that field, so both
    obligations follow from the [x64_backend_config] ones by conversion. *)

From Galette Require Import Base Classical.
From Galette.HOL.src.num.theories Require Import arithmetic.
From Galette.HOL.src.n_bit Require Import words byte.
From Galette.HOL.examples.l3_machine_code.x64.model Require Import x64.
From Galette.cakeml.compiler.backend Require data_to_word.
From Galette.cakeml.compiler.backend Require Import backend.
From Galette.cakeml.compiler.backend.semantics Require Import targetSem.
From Galette.cakeml.compiler.backend.proofs Require Import backendProof.
From Galette.cakeml.compiler.encoders.x64 Require Import x64_target.
From Galette.cakeml.compiler.backend.x64 Require Import x64_config.
From Galette.cakeml.compiler.backend.x64.proofs Require Import x64_configProof.
From Galette.cakeml.compiler Require Import compiler.
Open Scope N_scope.

(** Flapjack's [pancakeX64BackendConfig]. *)
Definition pancake_x64_backend_config : backend.config :=
  pancake_backend_conf x64_backend_config.

(** [backend_config_ok] does not read [data_conf.gc_kind], which is the only
    field [pancake_backend_conf] changes. *)
Lemma x64_backend_config_ok_pancake :
  backendProof.backend_config_ok x64_config pancake_x64_backend_config.
Proof.
  unfold pancake_x64_backend_config, pancake_backend_conf, set_data_conf,
    backendProof.backend_config_ok.
  exact x64_backend_config_ok.
Qed.

(** [mc_init_ok] reads only [stack_conf.reg_names] and [data_conf.be], both
    preserved by [pancake_backend_conf]. *)
Lemma x64_init_ok_pancake
    (mc : targetSem.machine_config 64 x64_state x64_proj_type) :
  is_x64_machine_config mc ->
  backendProof.mc_init_ok x64_config pancake_x64_backend_config mc.
Proof.
  intros H.
  unfold pancake_x64_backend_config, pancake_backend_conf, set_data_conf.
  exact (x64_init_ok mc H).
Qed.

(** The heap bound that [pan_to_target_compile_semantics] assumes of the
    configuration (Flapjack's [x64PancakeHeapLimit_lt]). *)
Lemma x64_pancake_heap_limit_lt :
  w2n (bytes_in_word : word64) *
    (2 * data_to_word.max_heap_limit 64 (backend.data_conf pancake_x64_backend_config) - 1)
  < dimword 64.
Proof. vm_compute. reflexivity. Qed.
