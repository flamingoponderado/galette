(** * [pan_to_target_compile_semantics] at RISC-V with Pancake's configuration

    Flapjack-specific corollary (no HOL original, hence untagged): HOL's
    [pan_to_targetProofScript] stops at the target-generic theorem.  This is
    that theorem at the RISC-V target with the configuration Pancake compiles
    with, [pancake_backend_conf riscv_backend_config].

    Counterpart in Flapjack: [panToTargetCompileSemanticsRiscV]
    ([Flapjack/Pancake/Proofs/PanToTarget/RiscVInstance.lean]).

    The premises that depend only on the configuration are discharged:
    [backend_config_ok], [mc_conf_ok], [mc_init_ok], [ISA <> Ag32], the
    configuration's heap bound and the condition on the (absent) initial FFI
    names.  [is_riscv_machine_config mc] replaces them.  Every other premise,
    and the conclusion, are those of [pan_to_target_compile_semantics].

    [pan_to_target_compile_semantics_words_riscv] is the same for
    [pan_to_target_compile_semantics_words].

    This is a statement about the logical compiler [compile_prog_max]; the
    machine model is the L3 one (see docs/SOUNDNESS.md). *)

From Galette Require Import Base Classical.
From Galette.HOL.src.num.theories Require Import arithmetic.
From Galette.HOL.src.list.src Require Import list.
From Galette.HOL.src.list.src.list Require Import list_to_set.
From Galette.HOL.src.coretypes Require Import pair option.
From Galette.HOL.src.n_bit.words Require Import lemmas.
From Galette.HOL.src.n_bit Require Import words alignment byte.
From Galette.HOL.examples.machine_code.hoare_triple Require Import set_sep.
From Galette.HOL.src.pred_set.src Require Import pred_set.
From Galette.HOL.src.finite_maps Require Import finite_map sptree alist.
From Galette.HOL.src.string Require Import string.
From Galette.cakeml.misc Require Import misc.
From Galette.cakeml.basis.pure Require Import mlstring.
From Galette.cakeml.semantics.ffi Require Import ffi.
From Galette.cakeml.semantics.proofs Require semanticsProps.
From Galette.cakeml.compiler.encoders.asm Require Import asm asmProps.
From Galette.cakeml.compiler.backend Require word_to_word word_to_stack stack_names.
From Galette.cakeml.compiler.backend.semantics Require labSem.
From Galette.cakeml.pancake Require pan_to_word.
From Galette.cakeml.compiler.backend Require backend backend_common data_to_word stack_remove stack_to_lab lab_to_target.
From Galette.cakeml.compiler.backend.semantics Require Import targetSem.
From Galette.cakeml.compiler.backend.proofs Require backendProof lab_to_targetProof word_depthProof.
From Galette.cakeml.pancake Require Import panLang.
From Galette.cakeml.pancake Require pan_globals.
From Galette.cakeml.pancake.semantics Require panSem.
From Galette.cakeml.pancake.proofs Require pan_to_wordProof crep_to_loopProof.
From Galette.HOL.examples.l3_machine_code.riscv.model Require Import riscv.
From Galette.cakeml.compiler.encoders.riscv Require Import riscv_target.
From Galette.cakeml.compiler.backend.riscv Require Import riscv_config.
From Galette.cakeml.compiler.backend.riscv.proofs Require Import riscv_configProof riscv_pancake_config.
From Galette.cakeml.pancake.proofs Require Import pan_to_targetProof.
Open Scope N_scope.

#[local] Instance shape_eq_dec_cl : EqDecision shape := fun x y => classical_dec (x = y).

Theorem pan_to_target_compile_semantics_riscv {ffi_t : Type}
    (mc : targetSem.machine_config 64 riscv_state riscv_proj_type)
    (pan_code : list (decl 64)) bytes bitmaps c' stack_max (s : panSem.state 64 ffi_t)
    ms globals_size heap_len adj_ptr2 adj_ptr4 ffi0 cbspace data_sp start :
  is_riscv_machine_config mc ->
  compile_prog_max pancake_riscv_backend_config mc pan_code = (SOME (bytes,(bitmaps,c')),stack_max) /\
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
    w2n (bytes_in_word : word 64) * (2 * data_to_word.max_heap_limit 64 (backend.data_conf pancake_riscv_backend_config) - 1) /\
  panSem.ffi s = ffi0 /\ big_endian (asmProps.config (target mc)) = panSem.be s /\
  pan_installed bytes cbspace bitmaps data_sp (lab_to_target.ffi_names (backend.lab_conf c'))
    (backendProof.heap_regs (stack_to_lab.reg_names (backend.stack_conf pancake_riscv_backend_config))) mc
    (lab_to_target.shmem_extra (backend.lab_conf c')) ms
    (fun x => crep_to_loopProof.wlab_wloc (panSem.memory s x)) (panSem.memaddrs s) (panSem.sh_memaddrs s) /\
  start = strlit "main" /\ panSem.semantics_decls s start pan_code <> Fail ->
  machine_sem mc ffi0 ms SUBSET semanticsProps.extend_with_resource_limit'
    (bool_decide (option_lt stack_max (SOME (FST (backendProof.read_limits (asmProps.config (target mc)) pancake_riscv_backend_config mc ms)))))
    (fun b => b = panSem.semantics_decls s start pan_code).
Proof.
  intros Hmc H.
  assert (Hcfg : asmProps.config (target mc) = riscv_config) by (rewrite (proj1 Hmc); reflexivity).
  apply (pan_to_target_compile_semantics pancake_riscv_backend_config mc pan_code bytes bitmaps c'
    stack_max s ms globals_size heap_len adj_ptr2 adj_ptr4 ffi0 cbspace data_sp start).
  repeat match type of H with _ /\ _ => let H1 := fresh "P" in destruct H as [H1 H] end.
  repeat match goal with |- _ /\ _ => split end; try assumption.
  - rewrite Hcfg. apply riscv_backend_config_ok_pancake.
  - exact (riscv_machine_config_ok mc Hmc).
  - rewrite Hcfg. apply riscv_init_ok_pancake, Hmc.
  - rewrite Hcfg. discriminate.
  - exact riscv_pancake_heap_limit_lt.
  - reflexivity.
Qed.

(** The same for any contents of the first five words of the heap:
    [pan_installed_words] instead of [pan_installed].  This is the version that
    fits the startup code Pancake exports, which does not write these words. *)
Theorem pan_to_target_compile_semantics_words_riscv {ffi_t : Type}
    (mc : targetSem.machine_config 64 riscv_state riscv_proj_type)
    (pan_code : list (decl 64)) bytes bitmaps c' stack_max (s : panSem.state 64 ffi_t)
    ms globals_size heap_len adj_ptr2 adj_ptr4 ffi0 cbspace data_sp start :
  is_riscv_machine_config mc ->
  compile_prog_max pancake_riscv_backend_config mc pan_code = (SOME (bytes,(bitmaps,c')),stack_max) /\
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
    w2n (bytes_in_word : word 64) * (2 * data_to_word.max_heap_limit 64 (backend.data_conf pancake_riscv_backend_config) - 1) /\
  panSem.ffi s = ffi0 /\ big_endian (asmProps.config (target mc)) = panSem.be s /\
  pan_installed_words bytes cbspace bitmaps data_sp (lab_to_target.ffi_names (backend.lab_conf c'))
    (backendProof.heap_regs (stack_to_lab.reg_names (backend.stack_conf pancake_riscv_backend_config))) mc
    (lab_to_target.shmem_extra (backend.lab_conf c')) ms
    (fun x => crep_to_loopProof.wlab_wloc (panSem.memory s x)) (panSem.memaddrs s) (panSem.sh_memaddrs s) /\
  start = strlit "main" /\ panSem.semantics_decls s start pan_code <> Fail ->
  machine_sem mc ffi0 ms SUBSET semanticsProps.extend_with_resource_limit'
    (bool_decide (option_lt stack_max (SOME (FST (backendProof.read_limits (asmProps.config (target mc)) pancake_riscv_backend_config mc ms)))))
    (fun b => b = panSem.semantics_decls s start pan_code).
Proof.
  intros Hmc H.
  assert (Hcfg : asmProps.config (target mc) = riscv_config) by (rewrite (proj1 Hmc); reflexivity).
  apply (pan_to_target_compile_semantics_words pancake_riscv_backend_config mc pan_code bytes bitmaps c'
    stack_max s ms globals_size heap_len adj_ptr2 adj_ptr4 ffi0 cbspace data_sp start).
  repeat match type of H with _ /\ _ => let H1 := fresh "P" in destruct H as [H1 H] end.
  repeat match goal with |- _ /\ _ => split end; try assumption.
  - rewrite Hcfg. apply riscv_backend_config_ok_pancake.
  - exact (riscv_machine_config_ok mc Hmc).
  - rewrite Hcfg. apply riscv_init_ok_pancake, Hmc.
  - rewrite Hcfg. discriminate.
  - exact riscv_pancake_heap_limit_lt.
  - reflexivity.
  - reflexivity.
Qed.
