(** * Correctness of what the [galette] command prints

    Galette-only (HOL has no theorem about its command-line driver).
    [pan_to_target_compile_semantics] is about the logical function
    [compile_prog_max].  The executable runs [checked_main.checked_main] (see
    [extraction/Extract.v]), which parses and checks the source, compiles it
    with [compile_prog] and renders the result as an assembly file.

    [riscv_command_output_correct], [arm8_command_output_correct] and
    [x64_command_output_correct] connect the two.  For a run that succeeds,
    prints something and gives none of the warnings about the source program,
    the output is the rendering of some bytes, bitmaps and configuration, and
    these satisfy the correctness theorem for the program that the parser
    returns ([checked_source_correctness]).

    The options may be any that keep the target's default configuration
    ([runs_default_compiler]), such as [--main_return=true].  Options that
    change the configuration, like [--jump=] or [--explore], and [--no_warn]
    are excluded.

    The theorems do not say that the parser or the rendering
    ([riscv_export] etc., with its startup code) is right, and the premises
    about the machine's initial state remain.

    Counterpart in Flapjack: [NativeCLICorrect.lean], [Arm8NativeCLICorrect.lean]
    and [X64NativeCLICorrect.lean] in [Flapjack/Pancake/Proofs/PanToTarget]. *)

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
From Galette.cakeml.compiler.backend Require presLang.
From Galette.cakeml.compiler.backend Require backend backend_common data_to_word stack_remove
  stack_to_lab lab_to_target word_to_word word_to_stack.
From Galette.cakeml.compiler.backend.semantics Require Import targetSem.
From Galette.cakeml.compiler.backend.proofs Require backendProof lab_to_targetProof.
From Galette.cakeml.pancake Require Import panLang.
From Galette.cakeml.pancake Require pan_globals pan_to_word pan_to_target pan_passes panStatic.
From Galette.cakeml.pancake.parser Require panPtreeConversion.
From Galette.cakeml.pancake.semantics Require panSem.
From Galette.cakeml.pancake.proofs Require pan_to_wordProof crep_to_loopProof.
From Galette.cakeml.pancake.proofs Require Import pan_to_targetProof.
From Galette.cakeml.pancake.pan_to_target Require Import source_premises.
From Galette.cakeml.pancake.proofs.pan_to_targetProof Require source_premises.
From Galette.cakeml.compiler Require compiler.
From Galette.cakeml.compiler.compiler Require Import checked_main.
From Galette.HOL.examples.l3_machine_code.riscv.model Require riscv.
From Galette.HOL.examples.l3_machine_code.arm8.model Require arm8.
From Galette.HOL.examples.l3_machine_code.x64.model Require x64.
From Galette.cakeml.compiler.encoders.riscv Require riscv_target.
From Galette.cakeml.compiler.encoders.arm8 Require arm8_target.
From Galette.cakeml.compiler.encoders.x64 Require x64_target.
From Galette.cakeml.compiler.backend.riscv Require riscv_config export_riscv.
From Galette.cakeml.compiler.backend.arm8 Require arm8_config export_arm8.
From Galette.cakeml.compiler.backend.x64 Require x64_config export_x64.
From Galette.cakeml.compiler.backend.riscv.proofs Require riscv_configProof riscv_pancake_config.
From Galette.cakeml.compiler.backend.arm8.proofs Require arm8_configProof arm8_pancake_config.
From Galette.cakeml.compiler.backend.x64.proofs Require x64_configProof x64_pancake_config.
Open Scope N_scope.
Open Scope hol_string_scope.

(** ** [compile_prog] and [compile_prog_max] *)

(** The executable's compiler gives the bytes, the bitmaps and the
    [lab_conf] of [compile_prog_max] on the reordered program.  The remaining
    fields of the configuration (names of symbols and the like) differ.
    [perf_calls] is the option [--perf_callgraph], for which
    [compile_prog_max] has no counterpart. *)
Lemma compile_prog_eq_max {a : N} {B C : Type} (c : backend.config) (mc : machine_config a B C)
    (prog : list (decl a)) bytes bitmaps c' :
  stack_to_lab.perf_calls (backend.stack_conf c) = false ->
  pan_to_target.compile_prog (asmProps.config (target mc)) c prog = SOME (bytes, (bitmaps, c')) ->
  exists c'', FST (compile_prog_max c mc (main_first prog)) = SOME (bytes, (bitmaps, c'')) /\
    backend.lab_conf c'' = backend.lab_conf c'.
Proof.
  intros Hperf H. rewrite compile_prog_main_first in H. unfold compile_prog_max. cbv zeta in H |- *.
  destruct (word_to_word.compile _ _ _) as [col wprog].
  unfold backend.from_word in H.
  cbn [backend.stack_conf backend.set_exported backend.set_word_to_word_conf] in H. rewrite Hperf in H.
  destruct (word_to_stack.compile _ _ _) as [bm [wc [fs p]]].
  unfold backend.from_stack, backend.from_lab, backend.attach_bitmaps in *.
  cbn [backend.stack_conf backend.data_conf backend.lab_conf backend.set_exported
    backend.set_word_to_word_conf backend.set_word_conf FST fst] in *.
  destruct (lab_to_target.compile _ _ _) as [[bs lc]|]; [|discriminate].
  injection H as <- <- <-. eexists. split; reflexivity.
Qed.

(** ** The correctness of a compiled program *)

(** What [pan_to_target_compile_semantics_checked] says about compiled code:
    its premises are those that do not concern the source program or the
    compiler's configuration, except that the program does not fail. *)
Definition checked_source_correctness {B C : Type} (is_config : machine_config 64 B C -> Prop)
    (c : backend.config) (prog : list (decl 64)) (bytes : list word8) (bitmaps : list word64)
    (c' : backend.config) : Prop :=
  forall (ffi_t : Type) (mc : machine_config 64 B C) stack_max (s : panSem.state 64 ffi_t)
    ms globals_size heap_len adj_ptr2 adj_ptr4 ffi0 cbspace data_sp start,
  is_config mc /\
  stack_max = SND (compile_prog_max c mc (main_first prog)) /\
  panSem.code s = FEMPTY /\ panSem.locals s = FEMPTY /\ panSem.globals s = FEMPTY /\
  panSem.eshapes s = FEMPTY /\
  word_lo (n2w 0) (get_reg (target mc) ms (len_reg mc)) /\
  globals_size = (let dec_shs := pan_globals.dec_shapes (main_first prog) in
    let struct_ctxt := panSem.decs_stcnames [] (main_first prog) in
    SUM (MAP (size_of_sh_with_ctxt (THE struct_ctxt)) dec_shs)) /\
  word_lo (get_reg (target mc) ms (len_reg mc)) (get_reg (target mc) ms (ptr2_reg mc)) /\
  get_reg (target mc) ms (len_reg mc) = panSem.base_addr s /\
  pan_to_wordProof.globals_allocatable s (main_first prog) /\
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
    w2n (bytes_in_word : word64) * (2 * data_to_word.max_heap_limit 64 (backend.data_conf c) - 1) /\
  panSem.ffi s = ffi0 /\ big_endian (asmProps.config (target mc)) = panSem.be s /\
  pan_installed_words bytes cbspace bitmaps data_sp (lab_to_target.ffi_names (backend.lab_conf c'))
    (backendProof.heap_regs (stack_to_lab.reg_names (backend.stack_conf c))) mc
    (lab_to_target.shmem_extra (backend.lab_conf c')) ms
    (fun x => crep_to_loopProof.wlab_wloc (panSem.memory s x)) (panSem.memaddrs s) (panSem.sh_memaddrs s) /\
  start = strlit "main" /\ panSem.semantics_decls s start prog <> Fail ->
  machine_sem mc ffi0 ms SUBSET semanticsProps.extend_with_resource_limit'
    (bool_decide (option_lt stack_max (SOME (FST (backendProof.read_limits (asmProps.config (target mc)) c mc ms)))))
    (fun b => b = panSem.semantics_decls s start prog).

(** The premises of the theorem about the configuration. *)
Definition config_ok {B C : Type} (is_config : machine_config 64 B C -> Prop)
    (aconf : asm_config 64) (c : backend.config) : Prop :=
  (forall mc, is_config mc -> asmProps.config (target mc) = aconf /\
     init_defs.mc_conf_ok mc /\ backendProof.mc_init_ok aconf c mc) /\
  backendProof.backend_config_ok aconf c /\ ISA aconf <> Ag32 /\
  w2n (bytes_in_word : word64) * (2 * data_to_word.max_heap_limit 64 (backend.data_conf c) - 1)
    < dimword 64 /\
  lab_to_target.ffi_names (backend.lab_conf c) = NONE /\
  data_to_word.gc_kind (backend.data_conf c) = data_to_word.gc_kind_None /\
  stack_to_lab.perf_calls (backend.stack_conf c) = false.

Lemma compile_prog_correct {B C : Type} (is_config : machine_config 64 B C -> Prop)
    (aconf : asm_config 64) (c : backend.config) (prog : list (decl 64)) bytes bitmaps c' :
  config_ok is_config aconf c ->
  failed_source_premises prog = [] ->
  pan_to_target.compile_prog aconf c prog = SOME (bytes, (bitmaps, c')) ->
  checked_source_correctness is_config c prog bytes bitmaps c'.
Proof.
  intros (Hmc & Hb & Hisa & Hheap & Hffi & Hgc & Hperf) Hck Hcomp.
  intros ffi_t mc stack_max s ms globals_size heap_len adj_ptr2 adj_ptr4 ffi0 cbspace data_sp start
    [Hc [Hmax H]].
  destruct (Hmc mc Hc) as (Hconf & Hok & Hinit). rewrite <- Hconf in *.
  destruct (compile_prog_eq_max c mc prog bytes bitmaps c' Hperf Hcomp) as (c'' & Hfst & Hlab).
  rewrite <- Hlab in H.
  apply (source_premises.pan_to_target_compile_semantics_checked c mc prog bytes bitmaps c''
    stack_max s ms globals_size heap_len adj_ptr2 adj_ptr4 ffi0 cbspace data_sp start).
  repeat match type of H with _ /\ _ => let H1 := fresh "P" in destruct H as [H1 H] end.
  repeat match goal with |- _ /\ _ => split end; try assumption.
  - destruct (compile_prog_max c mc (main_first prog)); cbn in *; congruence.
  - rewrite Hffi. reflexivity.
Qed.

(** ** The command *)

(** The command line [cl] compiles for the given target with its default
    configuration, and does not turn the warnings off. *)
Definition runs_default_compiler (cl : list mlstring) (conf : backend.config)
    (export : compiler.exporter) (aconf : asm_config 64) : Prop :=
  compiles cl = true /\
  compiler.parse_target_64 cl = inl (conf, (export, aconf)) /\
  compiler.extend_conf cl conf = inl conf /\
  MEM (strlit "--no_warn") cl = false.

(** [s] contains [t]. *)
Definition contains (s t : mlstring) : Prop :=
  exists before after, explode s = before ++ explode t ++ after.

(** A successful run that gives no warning about the source program: the
    stderr text [err] is not an error message (the exit code is 0), [out] is
    not empty and [err] has no [premise_warning]. *)
Definition covered_run (cl : list mlstring) (inp : string) (out : app_list mlstring) : Prop :=
  exists err, checked_main cl inp = (out, err) /\
    compiler.is_error_msg err = false /\ append out <> [] /\
    forall p, ~ contains err (premise_warning p).

(** What the command prints for a compiled program. *)
Definition rendered (export : compiler.exporter) (main_return : bool) (bytes : list word8)
    (bitmaps : list word64) (c' : backend.config) : app_list mlstring :=
  export (backend.ffinames_to_string_list
            (the [] (lab_to_target.ffi_names (backend.lab_conf c'))))
    bytes bitmaps (backend.symbols c') (backend.exported c') main_return true.

Lemma covered_run_compile cl inp out conf export aconf :
  runs_default_compiler cl conf export aconf ->
  presLang.explore_flag (backend.tap_conf conf) = false ->
  covered_run cl inp out ->
  exists prog bytes bitmaps c' main_return,
    panPtreeConversion.parse_topdecs_to_ast inp = inl prog /\
    failed_source_premises prog = [] /\
    pan_to_target.compile_prog aconf (compiler.pancake_backend_conf conf) prog =
      SOME (bytes, (bitmaps, c')) /\
    out = rendered export main_return bytes bitmaps c'.
Proof.
  intros (Hcomp & Htarget & Hext & Hwarn) Hexp (err & Hrun & Herr & Hout & Hnone).
  unfold checked_main in Hrun. rewrite Hcomp, Hwarn in Hrun.
  destruct (compiler.compiler_main cl inp) as [out0 err0] eqn:Hmain.
  injection Hrun as <- Hrun.
  assert (Herr0 : compiler.is_error_msg err0 = false).
  { destruct (compiler.is_error_msg err0) eqn:E; [|reflexivity]. cbn in Hrun. congruence. }
  rewrite Herr0 in Hrun. cbn [andb negb] in Hrun.
  assert (Hpan : compiler.compile_pancake_64 cl inp = (out0, err0)).
  { revert Hcomp Hmain. unfold compiles, compiler.compiler_main.
    destruct (compiler.has_help_flag cl); [discriminate|].
    destruct (compiler.has_version_flag cl); [discriminate|].
    destruct (compiler.parse_pancake_feature cl); [discriminate|].
    destruct (compiler.has_pancake_flag cl); [auto|discriminate]. }
  unfold compiler.compile_pancake_64 in Hpan. rewrite Htarget, Hext in Hpan.
  destruct (compiler.parse_top_config cl) as [(? & ? & ? & ? & ? & mainret & nowarn)|];
    [|injection Hpan as <- _; exfalso; apply Hout; reflexivity].
  unfold compiler.compile_pancake in Hpan.
  destruct (panPtreeConversion.parse_topdecs_to_ast inp) as [prog|] eqn:Hparse;
    [|injection Hpan as <- _; exfalso; apply Hout; reflexivity].
  destruct (panStatic.static_check prog) as [[[]|] warns];
    [|injection Hpan as <- _; exfalso; apply Hout; reflexivity].
  unfold pan_passes.pan_compile_tap in Hpan.
  change (backend.tap_conf (compiler.pancake_backend_conf conf)) with (backend.tap_conf conf) in Hpan.
  rewrite Hexp in Hpan.
  destruct (pan_to_target.compile_prog aconf (compiler.pancake_backend_conf conf) prog)
    as [[bytes [bitmaps c']]|] eqn:Hc;
    [|injection Hpan as <- _; exfalso; apply Hout; reflexivity].
  injection Hpan as <- _.
  exists prog, bytes, bitmaps, c', mainret. repeat split; try assumption.
  destruct (failed_source_premises prog) as [|p ps] eqn:Hf; [reflexivity|exfalso].
  apply (Hnone p). rewrite <- Hrun. unfold source_warnings. rewrite Hparse, Hf.
  unfold contains. exists (explode err0), (explode (concat (MAP premise_warning ps))).
  destruct err0 as [e0]. unfold concat, explode.
  cbn [MAP List.map FLAT]. rewrite app_nil_r. reflexivity.
Qed.

(** The theorem for any target. *)
Theorem command_output_correct {B C : Type} (is_config : machine_config 64 B C -> Prop)
    cl inp out conf export aconf :
  config_ok is_config aconf (compiler.pancake_backend_conf conf) ->
  presLang.explore_flag (backend.tap_conf conf) = false ->
  runs_default_compiler cl conf export aconf ->
  covered_run cl inp out ->
  exists prog bytes bitmaps c' main_return,
    panPtreeConversion.parse_topdecs_to_ast inp = inl prog /\
    out = rendered export main_return bytes bitmaps c' /\
    checked_source_correctness is_config (compiler.pancake_backend_conf conf) prog bytes bitmaps c'.
Proof.
  intros Hok Hexp Hcl Hrun.
  destruct (covered_run_compile _ _ _ _ _ _ Hcl Hexp Hrun)
    as (prog & bytes & bitmaps & c' & mr & Hparse & Hck & Hcomp & Hout).
  exists prog, bytes, bitmaps, c', mr. split; [exact Hparse|]. split; [exact Hout|].
  exact (compile_prog_correct _ _ _ _ _ _ _ Hok Hck Hcomp).
Qed.
(** ** RISC-V *)

Lemma riscv_config_ok :
  config_ok riscv_configProof.is_riscv_machine_config riscv_target.riscv_config
    riscv_pancake_config.pancake_riscv_backend_config.
Proof.
  split; [intros mc H|].
  - split; [rewrite (proj1 H); reflexivity|].
    split; [exact (riscv_configProof.riscv_machine_config_ok mc H)|].
    exact (riscv_pancake_config.riscv_init_ok_pancake mc H).
  - split; [exact riscv_pancake_config.riscv_backend_config_ok_pancake|]. split; [discriminate|].
    split; [exact riscv_pancake_config.riscv_pancake_heap_limit_lt|]. repeat split.
Qed.

Theorem riscv_command_output_correct : forall cl inp out,
  runs_default_compiler cl riscv_config.riscv_backend_config export_riscv.riscv_export riscv_target.riscv_config ->
  covered_run cl inp out ->
  exists prog bytes bitmaps c' main_return,
    panPtreeConversion.parse_topdecs_to_ast inp = inl prog /\
    out = rendered export_riscv.riscv_export main_return bytes bitmaps c' /\
    checked_source_correctness riscv_configProof.is_riscv_machine_config
      riscv_pancake_config.pancake_riscv_backend_config prog bytes bitmaps c'.
Proof.
  intros cl inp out. exact (command_output_correct _ cl inp out _ _ _ riscv_config_ok eq_refl).
Qed.

(** The usual command line satisfies the condition on the options. *)
Example riscv_command_line :
  runs_default_compiler [strlit "--pancake"; strlit "--target=riscv"]
    riscv_config.riscv_backend_config export_riscv.riscv_export riscv_target.riscv_config.
Proof. repeat split. Qed.

(** ** ARMv8 *)

Lemma arm8_config_ok :
  config_ok arm8_configProof.is_arm8_machine_config arm8_target.arm8_config
    arm8_pancake_config.pancake_arm8_backend_config.
Proof.
  split; [intros mc H|].
  - split; [rewrite (proj1 H); reflexivity|].
    split; [exact (arm8_configProof.arm8_machine_config_ok mc H)|].
    exact (arm8_pancake_config.arm8_init_ok_pancake mc H).
  - split; [exact arm8_pancake_config.arm8_backend_config_ok_pancake|]. split; [discriminate|].
    split; [exact arm8_pancake_config.arm8_pancake_heap_limit_lt|]. repeat split.
Qed.

Theorem arm8_command_output_correct : forall cl inp out,
  runs_default_compiler cl arm8_config.arm8_backend_config export_arm8.arm8_export arm8_target.arm8_config ->
  covered_run cl inp out ->
  exists prog bytes bitmaps c' main_return,
    panPtreeConversion.parse_topdecs_to_ast inp = inl prog /\
    out = rendered export_arm8.arm8_export main_return bytes bitmaps c' /\
    checked_source_correctness arm8_configProof.is_arm8_machine_config
      arm8_pancake_config.pancake_arm8_backend_config prog bytes bitmaps c'.
Proof.
  intros cl inp out. exact (command_output_correct _ cl inp out _ _ _ arm8_config_ok eq_refl).
Qed.

(** The usual command line satisfies the condition on the options. *)
Example arm8_command_line :
  runs_default_compiler [strlit "--pancake"; strlit "--target=arm8"]
    arm8_config.arm8_backend_config export_arm8.arm8_export arm8_target.arm8_config.
Proof. repeat split. Qed.

(** ** x86-64 *)

Lemma x64_config_ok :
  config_ok x64_configProof.is_x64_machine_config x64_target.x64_config
    x64_pancake_config.pancake_x64_backend_config.
Proof.
  split; [intros mc H|].
  - split; [rewrite (proj1 H); reflexivity|].
    split; [exact (x64_configProof.x64_machine_config_ok mc H)|].
    exact (x64_pancake_config.x64_init_ok_pancake mc H).
  - split; [exact x64_pancake_config.x64_backend_config_ok_pancake|]. split; [discriminate|].
    split; [exact x64_pancake_config.x64_pancake_heap_limit_lt|]. repeat split.
Qed.

Theorem x64_command_output_correct : forall cl inp out,
  runs_default_compiler cl x64_config.x64_backend_config export_x64.x64_export x64_target.x64_config ->
  covered_run cl inp out ->
  exists prog bytes bitmaps c' main_return,
    panPtreeConversion.parse_topdecs_to_ast inp = inl prog /\
    out = rendered export_x64.x64_export main_return bytes bitmaps c' /\
    checked_source_correctness x64_configProof.is_x64_machine_config
      x64_pancake_config.pancake_x64_backend_config prog bytes bitmaps c'.
Proof.
  intros cl inp out. exact (command_output_correct _ cl inp out _ _ _ x64_config_ok eq_refl).
Qed.

(** The usual command line satisfies the condition on the options. *)
Example x64_command_line :
  runs_default_compiler [strlit "--pancake"; strlit "--target=x64"]
    x64_config.x64_backend_config export_x64.x64_export x64_target.x64_config.
Proof. repeat split. Qed.


(** ** Example

    The premises about the command hold for a small program on each target, so
    the theorems are not vacuous there.  The runs are computed in the kernel.
    That the premises in [checked_source_correctness] can hold together is
    shown in [riscv_example.v], [arm8_example.v] and [x64_example.v]. *)

Lemma silent_run_covered cl inp :
  (let '(out, err) := checked_main cl inp in
   bool_decide (err = strlit "") && match append out with [] => false | _ => true end) = true ->
  covered_run cl inp (FST (checked_main cl inp)).
Proof.
  destruct (checked_main cl inp) as [out err] eqn:E. intros H.
  apply andb_true_iff in H as [H1 H2]. apply bool_decide_spec in H1 as ->.
  exists (strlit ""). split; [exact E|]. split; [reflexivity|]. split.
  - cbn [FST fst]. destruct (append out); [discriminate|]. intros K. discriminate.
  - intros p (b & t & K). destruct b; [destruct p; discriminate|discriminate].
Qed.

Example return_7_covered : Forall (fun cl => covered_run cl "fun 1 main() { return 7; }"
    (FST (checked_main cl "fun 1 main() { return 7; }")))
  [[strlit "--pancake"; strlit "--target=riscv"];
   [strlit "--pancake"; strlit "--target=arm8"];
   [strlit "--pancake"; strlit "--target=x64"]].
Proof. repeat constructor; apply silent_run_covered; vm_compute; reflexivity. Qed.

(** Options that are allowed besides the target. *)
Example main_return_allowed :
  runs_default_compiler [strlit "--pancake"; strlit "--target=riscv"; strlit "--main_return=true"]
    riscv_config.riscv_backend_config export_riscv.riscv_export riscv_target.riscv_config.
Proof. repeat split. Qed.
