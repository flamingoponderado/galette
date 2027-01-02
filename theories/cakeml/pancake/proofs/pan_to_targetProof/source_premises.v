(** * The compiler's check of the source program discharges the premises about it

    Galette-only (no HOL original).  If [failed_source_premises prog] is empty,
    the premises of [pan_to_target_compile_semantics] that concern only the
    program hold for [main_first prog], the program as [compile_prog] orders it
    ([source_premises_of_check]).  The order does not matter for the semantics
    of a program with a [main] function ([semantics_decls_main_first]).

    [pan_to_target_compile_semantics_checked] combines the two: it is
    [pan_to_target_compile_semantics_words] for a program that passes the
    check, without those premises, and about the program as written.

    Counterparts in Flapjack: [Proofs/PanToTarget/SourcePremises.lean] and
    [PanToTarget/MainFirstSemantics.lean] (under [Flapjack/Pancake]). *)

From Galette Require Import Base Classical.
From Galette.HOL.src.num.theories Require Import arithmetic.
From Galette.HOL.src.list.src Require Import list rich_list.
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
From Galette.cakeml.compiler.backend Require backend backend_common data_to_word stack_remove stack_to_lab lab_to_target.
From Galette.cakeml.compiler.backend.semantics Require Import targetSem.
From Galette.cakeml.compiler.backend.proofs Require backendProof lab_to_targetProof.
From Galette.cakeml.pancake Require Import panLang.
From Galette.cakeml.pancake Require pan_globals.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From Galette.cakeml.pancake.proofs Require pan_to_wordProof crep_to_loopProof pan_globalsProof.
From Galette.cakeml.pancake.proofs Require Import pan_to_targetProof.
From Galette.cakeml.pancake.pan_to_target Require Import source_premises.
Open Scope N_scope.

#[local] Instance shape_eq_dec_cl : EqDecision shape := fun x y => classical_dec (x = y).

Section Lists.
Context {A : Type}.

Lemma EVERY_app_eq (P : A -> bool) l1 l2 : EVERY P (l1 ++ l2) = EVERY P l1 && EVERY P l2.
Proof. induction l1 as [|x l IH]; cbn; [reflexivity|]. rewrite IH. apply andb_assoc. Qed.

Lemma EVERY_middle (P : A -> bool) l1 x l2 : EVERY P (x :: l1 ++ l2) = EVERY P (l1 ++ x :: l2).
Proof.
  rewrite EVERY_app_eq. change (P x && EVERY P (l1 ++ l2) = EVERY P l1 && (P x && EVERY P l2)).
  rewrite EVERY_app_eq. destruct (P x), (EVERY P l1); reflexivity.
Qed.

Lemma EVERY_ext (P Q : A -> bool) l : Forall (fun x => P x = Q x) l -> EVERY P l = EVERY Q l.
Proof. induction 1 as [|x l H _ IH]; cbn; [reflexivity|]. rewrite H, IH. reflexivity. Qed.

Lemma SPLITP_spec (P : A -> bool) l : forall xs ys, SPLITP P l = (xs, ys) ->
  l = xs ++ ys /\ Forall (fun x => P x = false) xs /\
  match ys with [] => True | y :: _ => P y = true end.
Proof.
  induction l as [|x l IH]; intros xs ys H; cbn in H.
  - injection H as <- <-. auto.
  - destruct (P x) eqn:E.
    + injection H as <- <-. auto.
    + destruct (SPLITP P l) as [xs0 ys0]. cbn in H. injection H as <- <-.
      destruct (IH _ _ eq_refl) as (-> & H1 & H2). auto.
Qed.

End Lists.

Section MainFirst.
Context {a : N}.

(** With a [main] function, [main_first] moves the first one to the front. *)
Lemma main_first_split (prog : list (decl a)) :
  EXISTS (fun f => bool_decide (FST f = strlit "main")) (functions prog) ->
  exists before fi rest,
    prog = before ++ Function fi :: rest /\
    Forall (fun d => match d with Function gi => name gi <> name fi | _ => True end) before /\
    main_first prog = Function fi :: before ++ rest.
Proof.
  intros Hm. unfold main_first.
  destruct (SPLITP _ prog) as [xs ys] eqn:E. apply SPLITP_spec in E as (-> & H1 & H2).
  destruct ys as [|y ys].
  - exfalso. rewrite app_nil_r in Hm. induction H1 as [|d l Hd _ IH]; [discriminate|].
    destruct d; cbn in Hm; try exact (IH Hm). rewrite Hd in Hm. exact (IH Hm).
  - destruct y as [fi| | |]; try discriminate. exists xs, fi, ys.
    apply bool_decide_spec in H2. split; [reflexivity|]. split.
    + eapply Forall_impl; [|exact H1]. intros [gi| | |] Hg; try exact Logic.I.
      intros Hn. rewrite H2 in Hn. cbn beta iota in Hg.
      rewrite (proj2 (bool_decide_spec _) Hn) in Hg. discriminate.
    + destruct xs; reflexivity.
Qed.

Lemma decs_stcnames_drop_function fi (rest : list (decl a)) : forall before ctxt,
  panSem.decs_stcnames ctxt (before ++ Function fi :: rest) = panSem.decs_stcnames ctxt (before ++ rest).
Proof.
  induction before as [|d before IH]; intros ctxt; [reflexivity|].
  destruct d; cbn [app panSem.decs_stcnames]; try apply IH.
  repeat match goal with |- context [match ?x with _ => _ end] =>
    lazymatch x with panSem.decs_stcnames _ _ => fail | _ => destruct x end end;
  first [reflexivity|apply IH].
Qed.

(** A function declaration commutes with any declaration that is not a
    function of the same name. *)
Lemma evaluate_decls_swap_function {ffi_t} (s : panSem.state a ffi_t) fi d ds :
  match d with Function gi => name gi <> name fi | _ => True end ->
  panSem.evaluate_decls s (d :: Function fi :: ds) = panSem.evaluate_decls s (Function fi :: d :: ds).
Proof.
  intros Hd. destruct d as [gi|sh v e|eid sh|nm flds].
  - cbn [panSem.evaluate_decls panSem.set_code panSem.structs panSem.code name].
    rewrite (FUPDATE_COMMUTES (panSem.code s) (name gi)) by exact Hd.
    destruct (EVERY _ (params gi) && _), (EVERY _ (params fi) && _); reflexivity.
  - apply pan_globalsProof.ev_decls_swap; cbn; auto.
  - apply pan_globalsProof.ev_decls_swap; cbn; auto.
  - reflexivity.
Qed.

Lemma evaluate_decls_move_function {ffi_t} fi (rest : list (decl a)) : forall before (s : panSem.state a ffi_t),
  Forall (fun d => match d with Function gi => name gi <> name fi | _ => True end) before ->
  panSem.evaluate_decls s (before ++ Function fi :: rest) =
  panSem.evaluate_decls s (Function fi :: before ++ rest).
Proof.
  induction before as [|d before IH]; intros s H; [reflexivity|].
  inversion H as [|? ? Hd Hb]; subst. cbn [app].
  rewrite <- evaluate_decls_swap_function by exact Hd.
  rewrite pan_globalsProof.ev_decls_cons, (pan_globalsProof.ev_decls_cons s d (Function fi :: _)).
  destruct (panSem.evaluate_decls s [d]); [apply IH, Hb|reflexivity].
Qed.

(** Moving the first [main] to the front does not change the semantics.
    Without a [main], [main_first] adds one, which does. *)
Theorem semantics_decls_main_first {ffi_t} (s : panSem.state a ffi_t) start (prog : list (decl a)) :
  EXISTS (fun f => bool_decide (FST f = strlit "main")) (functions prog) ->
  panSem.semantics_decls s start (main_first prog) = panSem.semantics_decls s start prog.
Proof.
  intros Hm. destruct (main_first_split prog Hm) as (before & fi & rest & -> & Hb & ->).
  unfold panSem.semantics_decls. rewrite decs_stcnames_drop_function.
  change (panSem.decs_stcnames [] (Function fi :: before ++ rest))
    with (panSem.decs_stcnames [] (before ++ rest)).
  destruct (panSem.decs_stcnames [] (before ++ rest)); [|reflexivity].
  rewrite evaluate_decls_move_function by exact Hb. reflexivity.
Qed.

End MainFirst.

(** ** The check of [Panop]s *)

Section Panops.
Context {a : N}.

Let two_panop (x : exp a) : bool := ⌜forall op es, x = Panop op es -> LENGTH es = 2⌝.

Lemma two_panop_Panop op (es : list (exp a)) : two_panop (Panop op es) = two_args es.
Proof.
  apply eq_true_iff_eq. unfold two_panop. rewrite bool_decide_spec. split.
  - intros H. specialize (H _ _ eq_refl). rewrite LENGTH_length in H.
    destruct es as [|? [|? [|? ?]]]; cbn in H; try lia; reflexivity.
  - intros H op' es' E. injection E as <- <-.
    destruct es as [|? [|? [|? ?]]]; try discriminate; reflexivity.
Qed.

Lemma two_panop_other (x : exp a) : match x with Panop _ _ => False | _ => True end -> two_panop x = true.
Proof. intros H. apply bool_decide_spec. intros op es ->. contradiction. Qed.

Lemma binary_exp_eq (e : exp a) : binary_exp e = panProps.every_exp two_panop e.
Proof.
  induction e using panProps.exp_nested_ind; cbn [binary_exp panProps.every_exp];
    rewrite ?two_panop_Panop; rewrite ?two_panop_other by exact Logic.I; cbn [andb];
    try reflexivity; try congruence; try (apply EVERY_ext; assumption).
  f_equal. apply EVERY_ext. assumption.
Qed.

Lemma EVERY_binary (es : list (exp a)) : EVERY binary_exp es = EVERY (panProps.every_exp two_panop) es.
Proof. apply EVERY_ext, Forall_forall. intros e _. apply binary_exp_eq. Qed.

Fixpoint binary_prog_eq (p : prog a) :
  binary_prog p = EVERY (panProps.every_exp two_panop) (panProps.exps_of p).
Proof.
  destruct p; cbn [binary_prog panProps.exps_of];
    try match goal with |- context [match ?o with Some _ => _ | None => _ end] =>
      destruct o as [[? [[? [? ?]]|]]|] end;
    rewrite ?EVERY_app_eq; cbn [EVERY];
    rewrite ?binary_prog_eq, ?EVERY_binary, ?binary_exp_eq, ?EVERY_app_eq, ?andb_true_r;
    reflexivity.
Qed.

Lemma binary_decl_eq (d : decl a) : binary_decl d = pan_to_wordProof.good_panops d.
Proof. destruct d; [apply binary_prog_eq|apply binary_exp_eq|reflexivity..]. Qed.

End Panops.

(** ** The premises about the source program *)

Theorem source_premises_of_check {a : N} (prog : list (decl a)) :
  failed_source_premises prog = [] ->
  EXISTS (fun f => bool_decide (FST f = strlit "main")) (functions prog) /\
  pancake_good_code (main_first prog) /\
  pan_to_wordProof.distinct_params (functions (main_first prog)) /\
  ALL_DISTINCT (MAP FST (functions (main_first prog))) /\
  size_of_eids (main_first prog) < dimword a.
Proof.
  intros H.
  assert (All : forall p, source_premise_holds prog p = true).
  { intros p. destruct (source_premise_holds prog p) eqn:E; [reflexivity|exfalso].
    assert (Hin : In p (failed_source_premises prog)).
    { apply filter_In. split; [destruct p; cbn; tauto|rewrite E; reflexivity]. }
    rewrite H in Hin. exact Hin. }
  pose proof (All HasMain) as Hm. cbn [source_premise_holds] in Hm. split; [exact Hm|].
  pose proof (All DistinctParams) as Hp. pose proof (All DistinctFunctions) as Hf.
  pose proof (All BinaryPanops) as Hb. pose proof (All ExceptionCount) as He. clear All H.
  destruct (main_first_split prog Hm) as (before & fi & rest & -> & _ & ->).
  cbn [source_premise_holds] in *.
  rewrite panProps.functions_append in Hp, Hf.
  cbn [functions] in *. rewrite panProps.functions_append.
  rewrite <- EVERY_middle in Hp. repeat split.
  - unfold pancake_good_code, is_true. rewrite EVERY_middle, <- Hb.
    apply EVERY_ext, Forall_forall. intros d _. symmetry. apply binary_decl_eq.
  - unfold pan_to_wordProof.distinct_params, is_true.
    apply EVERY_Forall. apply EVERY_Forall in Hp. eapply Forall_impl; [|exact Hp].
    intros [nm [ps b]] HD. cbn in HD |- *. apply ALL_DISTINCT_NoDup_list.
    apply ALL_DISTINCT_NoDup_list in HD. exact (NoDup_map_inv _ _ HD).
  - apply ALL_DISTINCT_NoDup_list. apply ALL_DISTINCT_NoDup_list in Hf.
    eapply Permutation.Permutation_NoDup; [|exact Hf].
    apply Permutation.Permutation_map. symmetry. apply Permutation.Permutation_middle.
  - apply N.ltb_lt in He. unfold size_of_eids in *. rewrite LENGTH_length in *.
    cbn [filter is_exn_decl]. rewrite filter_app in *. cbn [filter is_exn_decl] in He. exact He.
Qed.

Section Checked.
Context {a : N} {B C ffi_t : Type}.

(** [pan_to_target_compile_semantics_words] for a program that passes the
    compiler's check.  [prog] is the program as written, and
    [main_first prog] the one that is compiled.  What is still assumed
    concerns the configuration, the machine, the memory layout, the
    installation and the FFI, and that the program does not fail. *)
Theorem pan_to_target_compile_semantics_checked (c : backend.config) (mc : machine_config a B C)
    (prog : list (decl a)) bytes bitmaps c' stack_max (s : panSem.state a ffi_t)
    ms globals_size heap_len adj_ptr2 adj_ptr4 ffi0 cbspace data_sp start :
  failed_source_premises prog = [] /\
  compile_prog_max c mc (main_first prog) = (SOME (bytes,(bitmaps,c')),stack_max) /\
  panSem.code s = FEMPTY /\ panSem.locals s = FEMPTY /\ panSem.globals s = FEMPTY /\
  panSem.eshapes s = FEMPTY /\
  backendProof.backend_config_ok (asmProps.config (target mc)) c /\ init_defs.mc_conf_ok mc /\
  backendProof.mc_init_ok (asmProps.config (target mc)) c mc /\ ISA (asmProps.config (target mc)) <> Ag32 /\
  word_lo (n2w 0) (get_reg (target mc) ms (len_reg mc)) /\
  globals_size = (let dec_shs := pan_globals.dec_shapes (main_first prog) in
    let struct_ctxt := panSem.decs_stcnames [] (main_first prog) in
    SUM (MAP (size_of_sh_with_ctxt (THE struct_ctxt)) dec_shs)) /\
  word_lo (get_reg (target mc) ms (len_reg mc)) (get_reg (target mc) ms (ptr2_reg mc)) /\
  get_reg (target mc) ms (len_reg mc) = panSem.base_addr s /\
  pan_to_wordProof.globals_allocatable s (main_first prog) /\
  heap_len = w2n (get_reg (target mc) ms (ptr2_reg mc) + word_2comp (n2w 1) * panSem.base_addr s)%w DIV (dimindex a DIV 8) /\
  panSem.top_addr s = (panSem.base_addr s + bytes_in_word * n2w heap_len - n2w (globals_size * dimindex a DIV 8))%w /\
  globals_size <= heap_len /\
  panSem.memaddrs s = stack_removeProof.addresses (get_reg (target mc) ms (len_reg mc)) (heap_len - globals_size) /\
  aligned (backend_common.word_shift a + 1) (get_reg (target mc) ms (ptr2_reg mc) + word_2comp (n2w 1) * get_reg (target mc) ms (len_reg mc))%w /\
  adj_ptr2 = (get_reg (target mc) ms (len_reg mc) + bytes_in_word * n2w stack_remove.max_stack_alloc)%w /\
  adj_ptr4 = (get_reg (target mc) ms (len2_reg mc) - bytes_in_word * n2w stack_remove.max_stack_alloc)%w /\
  word_ls adj_ptr2 (get_reg (target mc) ms (ptr2_reg mc)) /\
  word_ls (get_reg (target mc) ms (ptr2_reg mc)) adj_ptr4 /\
  w2n (get_reg (target mc) ms (ptr2_reg mc) + word_2comp (n2w 1) * get_reg (target mc) ms (len_reg mc))%w <=
    w2n (bytes_in_word : word a) * (2 * data_to_word.max_heap_limit a (backend.data_conf c) - 1) /\
  w2n (bytes_in_word : word a) * (2 * data_to_word.max_heap_limit a (backend.data_conf c) - 1) < dimword a /\
  panSem.ffi s = ffi0 /\ big_endian (asmProps.config (target mc)) = panSem.be s /\
  OPTION_ALL (fun xs => EVERY (fun x => bool_decide (exists str, x = ffi.ExtCall str)) xs) (lab_to_target.ffi_names (backend.lab_conf c)) /\
  data_to_word.gc_kind (backend.data_conf c) = data_to_word.gc_kind_None /\
  pan_installed_words bytes cbspace bitmaps data_sp (lab_to_target.ffi_names (backend.lab_conf c'))
    (backendProof.heap_regs (stack_to_lab.reg_names (backend.stack_conf c))) mc
    (lab_to_target.shmem_extra (backend.lab_conf c')) ms
    (fun x => crep_to_loopProof.wlab_wloc (panSem.memory s x)) (panSem.memaddrs s) (panSem.sh_memaddrs s) /\
  start = strlit "main" /\ panSem.semantics_decls s start prog <> Fail ->
  machine_sem mc ffi0 ms SUBSET semanticsProps.extend_with_resource_limit'
    (bool_decide (option_lt stack_max (SOME (FST (backendProof.read_limits (asmProps.config (target mc)) c mc ms)))))
    (fun b => b = panSem.semantics_decls s start prog).
Proof.
  intros [Hck H]. destruct (source_premises_of_check prog Hck) as (Hm & Hg & Hp & Hf & He).
  rewrite <- (semantics_decls_main_first s start prog Hm) in *.
  apply (pan_to_target_compile_semantics_words c mc (main_first prog) bytes bitmaps c'
    stack_max s ms globals_size heap_len adj_ptr2 adj_ptr4 ffi0 cbspace data_sp start).
  repeat match type of H with _ /\ _ => let H1 := fresh "P" in destruct H as [H1 H] end.
  repeat match goal with |- _ /\ _ => split end; try assumption.
Qed.

End Checked.
