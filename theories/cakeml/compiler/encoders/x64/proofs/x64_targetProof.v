(** * CakeML [x64_targetProof]: the x86-64 encoder is correct

    Port of [cakeml/compiler/encoders/x64/proofs/x64_targetProofScript.sml]:
    [x64_encoder_correct], for the L3 model of [HOL/examples/l3-machine-code/x64].

    HOL's proof evaluates the model with the ML tools of [x64_stepLib] and
    [asmLib].  The files of [x64_targetProof/] (Galette-only) replace them:

    - [decode*.v]: the decoder inverts the encoder on the emitted
      instructions; [lengths.v]: lengths of encodings;
    - [sim.v]: fetching, one step, and simulation along a path with
      interference;
    - [sem.v]: the effect of the emitted integer instructions;
    - [sim_int.v], [sim_flags.v], [sim_mem.v], [sim_fp.v]: the simulation of
      each ASM instruction.

    HOL's [local] lemmas are not ported under their names, except for
    [x64_encoding], [x64_cmp_neq_p] and [x64_target_ok]. *)

From Galette Require Import Base.
From Galette.HOL.src.num.theories Require Import arithmetic.
From Galette.HOL.src.n_bit Require Import words bitstring.
From Galette.HOL.src.n_bit.words Require Import fcp_defs.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.integer Require Import integer_word.
From Galette.HOL.src.list.src Require Import list.
From Galette.HOL.src.combin Require Import combin.
From Galette.HOL.src.coretypes Require Import option.
From Galette.HOL.src.monad.more_monads Require Import state_transformer.
From Galette.HOL.src.floating_point Require Import binary_ieee machine_ieee.
From Galette.cakeml.compiler.encoders.asm Require Import asm asmSem asmProps encoderLib.
From Galette.HOL.examples.l3_machine_code.x64.model Require Import x64.
From Galette.cakeml.compiler.encoders.x64 Require Import x64_target.
From Galette.cakeml.compiler.encoders.x64.proofs.x64_targetProof Require Import decode decode_sse lengths sim sim_int sim_flags sim_mem sim_fp.
From Galette.HOL.src.pred_set.src Require Import pred_set.
From Galette.HOL.examples.machine_code.hoare_triple Require set_sep.
Open Scope N_scope.

(** ** Lengths *)

Lemma enc_len i : LENGTH (codes (x64_ast i)) <> 0 -> LENGTH (x64_enc i) = LENGTH (codes (x64_ast i)).
Proof.
  intros H. rewrite enc_codes, app_nil_r; [reflexivity|]. intros E. rewrite E in H. apply H. reflexivity.
Qed.

Lemma x64_enc_nonempty i : LENGTH (x64_enc i) <> 0.
Proof.
  unfold x64_enc. destruct (LIST_BIND (x64_ast i) x64_encode) as [|b l]; [discriminate|].
  cbn [LENGTH]. lia.
Qed.

(*! HOL "cakeml/compiler/encoders/x64/proofs/x64_targetProofScript.sml" "x64_encoding" *)
Theorem x64_encoding : forall i, x64_enc i <> [].
Proof. intros i E. apply (x64_enc_nonempty i). rewrite E. reflexivity. Qed.

(*! HOL "cakeml/compiler/encoders/x64/proofs/x64_targetProofScript.sml" "x64_cmp_neq_p" *)
Theorem x64_cmp_neq_p : forall cmp, x64_cmp cmp <> Z_P.
Proof. intros cmp. destruct cmp; discriminate. Qed.

Lemma x64_cmp_neq_always cmp : x64_cmp cmp <> Z_ALWAYS.
Proof. destruct cmp; discriminate. Qed.

Lemma jump_len a : jump_offset_ok x64_config a = true -> LENGTH (x64_enc (Jump a)) = 5.
Proof.
  intros H. assert (E : LENGTH (codes (x64_ast (Jump a))) = 5) by (cbn [x64_ast]; rewrite codes1; apply len_jmp, jump_in32, H).
  rewrite enc_len; rewrite E; [reflexivity|discriminate].
Qed.

Lemma loc_len r a : r < 16 -> loc_offset_ok x64_config a = true -> LENGTH (x64_enc (Loc r a)) = 7.
Proof.
  intros Hr H. assert (E : LENGTH (codes (x64_ast (Loc r a))) = 7).
  { cbn [x64_ast]. rewrite codes1. apply len_lea; [exact Hr|apply loc_in32, H]. }
  rewrite enc_len; rewrite E; [reflexivity|discriminate].
Qed.

Lemma jumpcmp_ast c r ri : exists j k, 9 <= k <= 13 /\
  forall a, x64_ast (JumpCmp c r ri a) = [j; Zjcc (x64_cmp c, word_sub a (n2w k))].
Proof.
  destruct ri as [r2|i].
  - do 2 eexists; split; [|intros a; reflexivity]. lia.
  - cbn [x64_ast]. cbv zeta. eexists.
    destruct (negb (asmSem.is_test c) && _ && _)%bool; [|destruct (r =? 0)];
      eexists; (split; [|intros a; reflexivity]); lia.
Qed.

Lemma jumpcmp_len c r ri a1 a2 : cjump_offset_ok x64_config a1 = true -> cjump_offset_ok x64_config a2 = true ->
  LENGTH (x64_enc (JumpCmp c r ri a1)) = LENGTH (x64_enc (JumpCmp c r ri a2)).
Proof.
  intros H1 H2. destruct (jumpcmp_ast c r ri) as (j & k & Hk & Ha).
  assert (E : forall a, cjump_offset_ok x64_config a = true ->
    LENGTH (codes (x64_ast (JumpCmp c r ri a))) = LENGTH (x64_encode j) + 6).
  { intros a H. rewrite Ha, codes_cons, codes1, LENGTH_app. f_equal.
    apply len_jcc; [apply x64_cmp_neq_always|apply x64_cmp_neq_p|apply cjump_in32; assumption]. }
  rewrite !enc_len; rewrite !E by assumption; [reflexivity|lia|lia].
Qed.

Lemma x64_enc_ok : enc_ok x64_config.
Proof.
  split; [reflexivity|split; [|split; [|split; [|split]]]].
  - intros w. cbn [asm.encode x64_config code_alignment]. split; [apply N.mod_1_r|apply x64_enc_nonempty].
  - intros w1 w2. unfold offset_monotonic; cbn [asm.encode x64_config asm_ok]. intros [H1 H2].
    rewrite !jump_len by assumption. split; intros _; lia.
  - intros cmp r ri w1 w2. unfold offset_monotonic; cbn [asm.encode asm_ok]. intros [H1 H2].
    apply Bool.andb_true_iff in H1 as [H1 _]. apply Bool.andb_true_iff in H2 as [H2 _].
    change (asm.encode x64_config) with x64_enc. rewrite (jumpcmp_len cmp r ri w1 w2 H1 H2). split; intros _; lia.
  - intros w1 w2 [H1 _]. discriminate H1.
  - intros w1 w2 r. unfold offset_monotonic; cbn [asm_ok]. intros [H1 H2].
    apply Bool.andb_true_iff in H1 as [Hr H1]. apply Bool.andb_true_iff in H2 as [_ H2]. apply reg_ok_iff in Hr as (Hr & _).
    change (asm.encode x64_config) with x64_enc. rewrite !loc_len by assumption. split; intros _; lia.
Qed.

(*! HOL "cakeml/compiler/encoders/x64/proofs/x64_targetProofScript.sml" "x64_target_ok" *)
Theorem x64_target_ok : target_ok x64_target.
Proof.
  split; [exact x64_enc_ok|].
  intros ms1 ms2 s Hp. unfold x64_target in *; cbn [proj state_ok get_pc get_byte] in *.
  unfold x64_proj in Hp. injection Hp as E1 E2 E3 E4 E5 E6 E7.
  assert (E8 : x64_ok ms1 = x64_ok ms2) by (unfold x64_ok; rewrite E6, E7; reflexivity).
  assert (E9 : forall ad, ad IN s.(mem_domain) -> x64_state_MEM ms1 ad = x64_state_MEM ms2 ad)
    by exact (proj1 (set_sep.fun2set_eq _ _ s.(mem_domain)) E4).
  split; [|split; [exact E8|split; [exact E1|exact E9]]].
  unfold target_state_rel; cbn [state_ok get_pc get_byte get_reg get_fp_reg config].
  rewrite E8, E1, E2, E3.
  split; intros (H1 & H2 & H3 & H4 & H5); (split; [exact H1|split; [exact H2|split; [|split; [exact H4|exact H5]]]]);
    intros ad Had; [rewrite <- E9 by exact Had|rewrite E9 by exact Had]; apply H3, Had.
Qed.

(** ** The main theorem *)

(*! HOL "cakeml/compiler/encoders/x64/proofs/x64_targetProofScript.sml" "word_extract_6" *)
Theorem word_extract_6 : forall w : word64,
  word_lo w (n2w 64) -> (word_extract 5 0 w : word6) = w2w w.
Proof.
  intros w H. apply lemmas.WORD_LO in H. change (w2n (n2w 64 : word64)) with 64 in H.
  apply word_eq_w2n. rewrite sh6 by exact H. unfold w2w. rewrite w2n_n2w. symmetry. apply N.mod_small. exact H.
Qed.

Ltac bin_tac Hok o ra :=
  and_facts Hok; split_ok; subst;
  eapply (sim_fpbin _ _ _ o); [reflexivity|discriminate|discriminate| | |apply ra| | |reflexivity]; assumption.

Lemma sim_all s1 i s2 ms :
  asm_step x64_config s1 i s2 -> target_state_rel x64_target s1 ms -> enc_goal s1 i s2 ms.
Proof.
  intros Hs Hr. destruct (hyp_facts _ _ _ _ Hs Hr) as (_ & Hasm & _ & Hok & _).
  destruct i as [ii| a | c r ri a | a | r | r a].
  - destruct ii as [| r w | ar | m r [r2 w] | f].
    + apply sim_skip; assumption.
    + apply sim_const; assumption.
    + destruct ar as [b r1 r2 [r3|w]|sh r1 r2 ri|r1 r2 r3|r1 r2 r3 r4|r1 r2 r3 r4 r5|r1 r2 r3 r4|r1 r2 r3 r4|r1 r2 r3 r4].
      * apply sim_binop_reg; assumption.
      * apply sim_binop_imm; assumption.
      * apply sim_shift; assumption.
      * exfalso. cbn [asm_ok inst_ok arith_ok] in Hok. cfg_simp Hok. rewrite Bool.andb_false_r in Hok. discriminate Hok.
      * apply sim_longmul; assumption.
      * apply sim_longdiv; assumption.
      * apply sim_addcarry; assumption.
      * apply (sim_ovf s1 s2 ms Add r1 r2 r3 r4); [left; split; reflexivity|assumption|assumption].
      * apply (sim_ovf s1 s2 ms Sub r1 r2 r3 r4); [right; split; reflexivity|assumption|assumption].
    + apply sim_mem; assumption.
    + destruct f as [r a b|r a b|r a b|a b|a b|a b|a b c|a b c|a b c|a b c|a b c|a b|r1 r2 d|d r1 r2|a b|a b];
        cbn [asm_ok inst_ok fp_ok] in Hok; cfg_simp Hok.
      * apply (sim_fcmp s1 s2 ms r a b Z_B (fun q => bool_decide (q = LT))); try reflexivity; try discriminate; try assumption.
        intros F c0 R p X q H1 H2 Hq m. unfold read_cond, CF, Eflag. cbn [St x64_state_EFLAGS cF]. rewrite H1. destruct q; try congruence; reflexivity.
      * apply (sim_fcmp s1 s2 ms r a b Z_NA (fun q => match q with LT => true | EQ => true | _ => false end)); try reflexivity; try discriminate; try assumption.
        intros F c0 R p X q H1 H2 Hq m. unfold read_cond. cbn [St x64_state_EFLAGS cF]. rewrite H1, H2. destruct q; try congruence; reflexivity.
      * apply (sim_fcmp s1 s2 ms r a b Z_E (fun q => bool_decide (q = EQ))); try reflexivity; try discriminate; try assumption.
        intros F c0 R p X q H1 H2 Hq m. unfold read_cond, ZF, Eflag. cbn [St x64_state_EFLAGS cF]. rewrite H2. destruct q; try congruence; reflexivity.
      * apply (sim_fpsign s1 s2 ms a b false); try reflexivity; assumption.
      * apply (sim_fpsign s1 s2 ms a b true); try reflexivity; assumption.
      * apply sim_fpsqrt; assumption.
      * bin_tac Hok sse_add constr:(ra_add).
      * bin_tac Hok sse_sub constr:(ra_sub).
      * bin_tac Hok sse_mul constr:(ra_mul).
      * bin_tac Hok sse_div constr:(ra_div).
      * exfalso. discriminate Hok.
      * apply sim_fpmov; assumption.
      * apply sim_fptoreg; assumption.
      * apply sim_fpfromreg; assumption.
      * apply sim_fptoint; assumption.
      * apply sim_fpfromint; assumption.
  - apply sim_jump; assumption.
  - apply sim_jumpcmp; assumption.
  - exfalso. discriminate Hok.
  - apply sim_jumpreg; assumption.
  - apply sim_loc; assumption.
Qed.

(*! HOL "cakeml/compiler/encoders/x64/proofs/x64_targetProofScript.sml" "x64_encoder_correct" *)
Theorem x64_encoder_correct : encoder_correct x64_target.
Proof.
  split; [exact x64_target_ok|].
  intros s1 i s2 ms [Hs Hr]. exact (sim_all s1 i s2 ms Hs Hr).
Qed.
