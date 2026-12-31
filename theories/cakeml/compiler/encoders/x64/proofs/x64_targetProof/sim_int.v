(** * [x64_targetProof], part 4: simulation of the integer instructions (Galette-only) *)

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
From Galette.cakeml.compiler.encoders.asm Require Import asm asmSem asmProps encoderLib.
From Galette.HOL.examples.l3_machine_code.x64.model Require Import x64.
From Galette.cakeml.compiler.encoders.x64 Require Import x64_target.
From Galette.cakeml.compiler.encoders.x64.proofs.x64_targetProof Require Import decode sim sem.
Open Scope N_scope.

(** ** Registers *)

Lemma rg_num r : r < 16 -> total_num2Zreg r = num2Zreg r.
Proof. intros H. unfold total_num2Zreg. apply N.ltb_lt in H. rewrite H. reflexivity. Qed.

Lemma num2Zreg_num r : r < 16 -> Zreg2num (num2Zreg r) = r.
Proof. intros H. all_of H; reflexivity. Qed.

Lemma rg_inj a b : a < 16 -> b < 16 -> (total_num2Zreg a = num2Zreg b <-> a = b).
Proof.
  intros H1 H2. rewrite rg_num by exact H1. split; [|intros ->; reflexivity].
  intros E. rewrite <- (num2Zreg_num a H1), E. apply num2Zreg_num, H2.
Qed.

Lemma reg_ok_iff r : reg_ok r x64_config = true <-> r < 16 /\ r <> 4 /\ r <> 5.
Proof.
  unfold reg_ok. cbn [reg_count avoid_regs x64_config]. rewrite Bool.andb_true_iff, N.ltb_lt.
  rewrite <- avoid_iff. unfold is_true. rewrite Bool.negb_true_iff, Bool.not_true_iff_false. reflexivity.
Qed.
Lemma fp_ok_iff d : fp_reg_ok d x64_config = true <-> d < 8.
Proof. apply N.ltb_lt. Qed.

Lemma regs_get R g r : regs_rel R g -> r < 16 -> r <> 4 -> r <> 5 -> R (total_num2Zreg r) = g r.
Proof. intros H H0 H1 H2. rewrite rg_num by exact H0. apply H; assumption. Qed.

Lemma regs_upd R g a v w : regs_rel R g -> a < 16 -> v = w -> regs_rel (UPDATE (total_num2Zreg a) v R) (UPDATE a w g).
Proof.
  intros H Ha -> r H0 H1 H2. unfold UPDATE.
  destruct (decide (total_num2Zreg a = num2Zreg r)) as [E|E]; destruct (decide (a = r)) as [E'|E'].
  - reflexivity.
  - apply rg_inj in E; [contradiction|assumption|assumption].
  - exfalso; apply E, rg_inj; assumption.
  - apply H; assumption.
Qed.

Lemma UPDATE_shadow {A B} `{EqDecision A} (a : A) (v w : B) f : UPDATE a v (UPDATE a w f) = UPDATE a v f.
Proof. extensionality x. unfold UPDATE. destruct (decide (a = x)); reflexivity. Qed.
Lemma UPDATE_same {A B} `{EqDecision A} (a : A) (v : B) f : UPDATE a v f a = v.
Proof. unfold UPDATE. destruct (decide (a = a)); congruence. Qed.
Lemma UPDATE_id {A B} `{EqDecision A} (a : A) (f : A -> B) : UPDATE a (f a) f = f.
Proof. extensionality x. unfold UPDATE. destruct (decide (a = x)); congruence. Qed.

Lemma bdE (P : Prop) (d : Decision P) : @bool_decide P d = true -> P.
Proof. apply bool_decide_spec. Qed.

Ltac and_facts H :=
  repeat match type of H with
  | (_ && _)%bool = true => apply Bool.andb_true_iff in H; let H1 := fresh "Hok" in destruct H as [H1 H]; and_facts H1
  | reg_ok _ _ = true => apply reg_ok_iff in H; destruct H as (? & ? & ?)
  | fp_reg_ok _ _ = true => apply fp_ok_iff in H
  | negb (bool_decide _) = true => apply nbd_true in H
  | bool_decide _ = true => apply bool_decide_spec in H
  end.

(** Evaluates the tests on the configuration. *)
Ltac cfg_simp H :=
  repeat match type of H with
  | context [bool_decide (ISA x64_config = ?y)] =>
      let v := eval vm_compute in (bool_decide (ISA x64_config = y)) in
      change (bool_decide (ISA x64_config = y)) with v in H
  | context [list.MEM (ISA x64_config) ?l] =>
      let v := eval vm_compute in (list.MEM (ISA x64_config) l) in
      change (list.MEM (ISA x64_config) l) with v in H
  | context [two_reg_arith x64_config] => change (two_reg_arith x64_config) with true in H
  | context [bool_decide (dimindex 64 = 32)] => change (bool_decide (dimindex 64 = 32)) with false in H
  end; cbn [implb orb andb] in H; rewrite ?Bool.andb_true_r in H.

Ltac start Hs Hr :=
  intros Hs Hr; destruct (hyp_facts _ _ _ _ Hs Hr) as (Hbe & Hasm & Hf & Hok & (Hc & Hpc & Hg & Hx) & HSt & Hm);
  cbn [asm_ok inst_ok arith_ok fp_ok cmp_ok reg_imm_ok] in Hok; cfg_simp Hok; and_facts Hok.

Ltac get_V V s1 ms Hg := assert (V : forall r, r < 16 -> r <> 4 -> r <> 5 ->
  cR (core_of ms) (total_num2Zreg r) = regs s1 r) by (intros; apply regs_get; assumption).
Ltac split_ok := repeat match goal with H : (_ && _)%bool = true |- _ => and_facts H end.

Ltac asm_unfold :=
  cbn [asmSem.asm inst arith_upd fp_upd binop_upd upd_reg upd_fp_reg upd_pc jump_to_offset set_regs set_fp_regs set_pc
       regs fp_regs pc mem read_reg read_fp_reg reg_imm word_shift assert set_failed fst snd].

(** ** Paths *)

Lemma exec1 j A F' c' R' p' X' :
  runs_as (x64_encode j) j -> okc c' = true ->
  (forall m, Run j (St m (Core (cF A) (cM A) (cR A) (word_add (cP A) (n2w (LENGTH (x64_encode j)))) (cX A))) = St m (Core F' c' R' p' X')) ->
  exec A [j] (Core F' c' R' p' X').
Proof. intros H1 H2 H3. apply exec_one. split; [exact H1|split; [exact H2|exact H3]]. Qed.

Lemma execS j l A B C :
  runs_as (x64_encode j) j -> okc (cM B) = true -> cP B = word_add (cP A) (n2w (LENGTH (x64_encode j))) ->
  (forall m, Run j (St m (Core (cF A) (cM A) (cR A) (word_add (cP A) (n2w (LENGTH (x64_encode j)))) (cX A))) = St m B) ->
  exec B l C -> exec A (j :: l) C.
Proof. intros H1 H2 H3 H4 H5. eapply exec_cons; [split; [exact H1|split; [exact H2|exact H4]]|exact H3|exact H5]. Qed.

(** The assembled code of an instruction whose translation is not empty. *)
Lemma enc_codes i : codes (x64_ast i) <> [] -> x64_enc i = codes (x64_ast i) ++ [].
Proof.
  intros H. rewrite app_nil_r. unfold x64_enc.
  change (LIST_BIND (x64_ast i) x64_encode) with (codes (x64_ast i)). destruct (codes (x64_ast i)); [congruence|reflexivity].
Qed.

Lemma codes1 j : codes [j] = x64_encode j.
Proof. apply app_nil_r. Qed.

(** An ASM instruction translated to a list of instructions, all of which
    are executed in order. *)
Lemma sim_all_of s1 i s2 ms l C : asm_step x64_config s1 i s2 -> target_state_rel x64_target s1 ms ->
  x64_ast i = l -> s2.(mem) = s1.(mem) -> exec (core_of ms) l C ->
  (LENGTH (x64_enc i) = LENGTH (codes l) -> QA_of s2 C) -> enc_goal s1 i s2 ms.
Proof.
  intros Hs Hr Ha Hme He HQ. pose proof (exec_len _ _ _ He) as Hl.
  assert (E : x64_enc i = codes l ++ []).
  { rewrite <- Ha. apply enc_codes. rewrite Ha. intros E. rewrite E in Hl. cbn in Hl. lia. }
  apply (sim_line s1 i s2 ms l [] C); try assumption. apply HQ. rewrite E, app_nil_r. reflexivity.
Qed.

(** The immediates of the configuration. *)
Lemma imm_in32 w : (word_le min32 w && word_le w max32)%bool = true <-> in32 w.
Proof.
  rewrite Bool.andb_true_iff, !word_le_w2i. change (w2i min32) with (-2147483648)%Z.
  change (w2i max32) with 2147483647%Z. reflexivity.
Qed.

(** ** One instruction, registers only *)

Lemma sim_reg1 s1 i s2 ms j r v : asm_step x64_config s1 i s2 -> target_state_rel x64_target s1 ms ->
  QA_of s1 (core_of ms) -> x64_ast i = [j] -> runs_as (x64_encode j) j -> r < 16 ->
  s2 = asmSem.set_pc (word_add s1.(pc) (n2w (LENGTH (x64_enc i)))) (upd_reg r v (set_failed s2.(failed) s1)) ->
  (exists F', forall m, Run j (St m (Core (cF (core_of ms)) (cM (core_of ms)) (cR (core_of ms)) (word_add (cP (core_of ms)) (n2w (LENGTH (x64_encode j)))) (cX (core_of ms)))) =
    St m (Core F' (cM (core_of ms)) (UPDATE (total_num2Zreg r) v (cR (core_of ms))) (word_add (cP (core_of ms)) (n2w (LENGTH (x64_encode j)))) (cX (core_of ms)))) ->
  enc_goal s1 i s2 ms.
Proof.
  intros Hs Hr (Hc & Hpc & Hg & Hx) Ha Hd Hr0 E2 (F' & HR).
  eapply (sim_all_of s1 i s2 ms [j]); [exact Hs|exact Hr|exact Ha|rewrite E2; reflexivity| |].
  - apply exec1; [exact Hd|exact Hc|exact HR].
  - intros El. rewrite E2. cbn [upd_reg asmSem.set_pc set_regs set_failed]. unfold QA_of; cbn [cM cP cR cX pc regs fp_regs].
    split; [exact Hc|split; [|split; [|exact Hx]]].
    + rewrite El, codes1, Hpc. reflexivity.
    + apply regs_upd; [exact Hg|exact Hr0|reflexivity].
Qed.

(** ** Word facts *)

Lemma top_of (i : word64) : word_extract 63 31 i = (n2w 0 : word 33) -> forall k, 31 <= k -> word_bit k i = false.
Proof.
  intros H k Hk. destruct (N.lt_ge_cases k 64) as [Hk'|Hk']; [|apply wb_high; exact Hk'].
  apply (f_equal (word_bit (k - 31))) in H. rewrite wb_extract, wb_n2w_lit, N.bits_0, Bool.andb_false_r in H.
  change (dimindex 33) with 33 in H. replace (k - 31 + 31) with k in H by lia.
  rewrite (proj2 (N.ltb_lt (k - 31) 33)), (proj2 (N.leb_le k 63)) in H by lia. exact H.
Qed.

Lemma low32 (i : word64) : (forall k, 31 <= k -> word_bit k i = false) ->
  w2w (word_extract 31 0 (word_and i (n2w 4294967295)) : word32) = i.
Proof.
  intros H. apply word_bit_ext; intros k Hk. rewrite !wb_fcp by exact Hk.
  rewrite wb_w2w, wb_extract, wb_and, wb_n2w_lit, N.add_0_r. change (dimindex 64) with 64 in *. change (dimindex 32) with 32.
  change 4294967295 with (N.ones 32).
  rewrite (proj2 (N.ltb_lt k 64)) by exact Hk. cbn [andb].
  destruct (N.ltb_spec k 32) as [L|L].
  - rewrite N.ones_spec_low by exact L. rewrite (proj2 (N.leb_le k 31)) by lia. cbn [andb]. apply Bool.andb_true_r.
  - symmetry; apply H. lia.
Qed.

Lemma top_in32 (i : word64) : word_extract 63 31 i = (n2w 0 : word 33) -> in32 i.
Proof.
  intros H. pose proof (top_of i H) as Ht. unfold in32.
  assert (E : i = w2w (word_extract 30 0 i : word 31)).
  { apply word_bit_ext; intros k Hk. rewrite !wb_fcp by exact Hk. change (dimindex 64) with 64 in Hk.
    rewrite wb_w2w, wb_extract, N.add_0_r. change (dimindex 64) with 64. change (dimindex 31) with 31.
    rewrite (proj2 (N.ltb_lt k 64)) by exact Hk. cbn [andb].
    destruct (N.ltb_spec k 31) as [L|L]; [rewrite (proj2 (N.leb_le k 30)) by lia; reflexivity|apply Ht; exact L]. }
  pose proof (w2n_lt (word_extract 30 0 i : word 31)) as Hb. change (dimword 31) with 2147483648 in Hb.
  rewrite E. clear E Ht H. set (y := (word_extract 30 0 i : word 31)) in *. clearbody y. unfold w2w.
  rewrite w2i_n2w_pos by (change (words.INT_MIN 64) with 9223372036854775808; lia).
  set (n := w2n y) in *. clearbody n. lia.
Qed.

Lemma xor_self (x : word64) : word_xor x x = n2w 0.
Proof.
  apply word_bit_ext; intros k Hk. rewrite !wb_fcp by exact Hk. rewrite wb_xor, wb_n2w_lit, N.bits_0, Bool.andb_false_r.
  apply Bool.xorb_nilpotent.
Qed.
Lemma or_self (x : word64) : word_or x x = x.
Proof. apply word_bit_ext; intros k Hk. rewrite !wb_fcp by exact Hk. rewrite wb_or. apply Bool.orb_diag. Qed.
Lemma xor_ones (x : word64) : word_1comp x = word_xor x (word_2comp (n2w 1)).
Proof.
  change (word_2comp (n2w 1) : word64) with (n2w (N.ones 64) : word64).
  apply word_bit_ext; intros k Hk. rewrite !wb_fcp by exact Hk. rewrite wb_not, wb_xor, wb_n2w_lit.
  rewrite N.ones_spec_low by exact Hk. rewrite (proj2 (N.ltb_lt _ _) Hk). cbn [andb]. symmetry; apply Bool.xorb_true_r.
Qed.

Lemma bit63 (w : word64) : word_bit 63 w = word_msb w.
Proof. reflexivity. Qed.

Lemma ovf_add (x y : word64) : word_signed_overflow_add (Z64, (x, y)) =
  negb (Z.eqb (w2i (word_add x y)) (w2i x + w2i y)).
Proof.
  unfold word_signed_overflow_add, word_size_msb. change (Zsize_width Z64 - 1) with 63. rewrite !bit63.
  pose proof (overflow x y) as H.
  destruct (Z.eqb_spec (w2i (word_add x y)) (w2i x + w2i y)) as [E|E]; cbn [negb].
  - apply Bool.not_true_iff_false. intros H'. apply Bool.andb_true_iff in H' as [H1 H2].
    apply bool_decide_spec in H1. apply nbd_true in H2. apply (proj2 H); [split; [exact H1|congruence]|exact E].
  - apply H in E as [E1 E2]. rewrite bdt by exact E1. rewrite bdf by congruence. reflexivity.
Qed.

Lemma ovf_sub (x y : word64) : word_signed_overflow_sub (Z64, (x, y)) =
  negb (Z.eqb (w2i (word_sub x y)) (w2i x - w2i y)).
Proof.
  unfold word_signed_overflow_sub, word_size_msb. change (Zsize_width Z64 - 1) with 63. rewrite !bit63.
  pose proof (sub_overflow x y) as H.
  destruct (Z.eqb_spec (w2i (word_sub x y)) (w2i x - w2i y)) as [E|E]; cbn [negb].
  - apply Bool.not_true_iff_false. intros H'. apply Bool.andb_true_iff in H' as [H1 H2].
    apply nbd_true in H1. apply nbd_true in H2. apply (proj2 H); [split; [exact H1|congruence]|exact E].
  - apply H in E as [E1 E2]. rewrite bdf by exact E1. rewrite bdf by congruence. reflexivity.
Qed.

(** The value of [mov r, 0; setcc r]. *)
Lemma set_val (b : bool) : bit_field_insert 7 0 (word_extract 7 0 (v2w [b] : word64) : word8)
  (w2w (word_extract 31 0 (word_and (n2w 0) (n2w 4294967295) : word64) : word32) : word64) = if b then n2w 1 else n2w 0.
Proof. apply word_eq_w2n. destruct b; vm_compute; reflexivity. Qed.

Lemma sh6 (w : word64) : w2n w < 64 -> w2n (word_extract 5 0 w : word6) = w2n w.
Proof.
  intros H. assert (E : (word_extract 5 0 w : word6) = w2w w).
  { apply word_bit_ext; intros k Hk. rewrite !wb_fcp by exact Hk. rewrite wb_extract, wb_w2w, N.add_0_r.
    change (dimindex 6) with 6 in *. rewrite (proj2 (N.leb_le k 5)) by lia. rewrite Bool.andb_true_r. reflexivity. }
  rewrite E. unfold w2w. rewrite w2n_n2w. apply N.mod_small. exact H.
Qed.

Lemma lo_1 (x : word64) : word_lo x (n2w 1) = bool_decide (x = n2w 0).
Proof.
  destruct (bool_decide (x = n2w 0)) eqn:E.
  - apply bool_decide_spec in E. subst. reflexivity.
  - apply Bool.not_true_iff_false in E. rewrite bool_decide_spec in E. apply Bool.not_true_iff_false. intros H.
    apply E. apply word_eq_w2n. change (w2n (n2w 0 : word64)) with 0.
    apply lemmas.WORD_LO in H. change (w2n (n2w 1 : word64)) with 1 in H. lia.
Qed.

(** ** Skip, constants and binary operations *)

Lemma sim_skip s1 s2 ms : asm_step x64_config s1 (Inst Skip) s2 -> target_state_rel x64_target s1 ms ->
  enc_goal s1 (Inst Skip) s2 ms.
Proof.
  start Hs Hr. eapply (sim_all_of s1 _ s2 ms [Znop 1]); [exact Hs|exact Hr|reflexivity|rewrite <- Hasm; reflexivity| |].
  - apply exec1; [apply ra_nop|exact Hc|intros m; apply run_nop].
  - intros El. rewrite <- Hasm, El, codes1. unfold QA_of; asm_unfold; cbn [cM cP cR cX]. rewrite Hpc.
    split; [exact Hc|split; [reflexivity|split; assumption]].
Qed.

Ltac by_reg1 Hs Hr Hasm r := eapply (sim_reg1 _ _ _ _ _ r);
  [exact Hs|exact Hr|repeat split; assumption| | | |rewrite <- Hasm; reflexivity|].

Lemma sim_const s1 s2 ms r i : asm_step x64_config s1 (Inst (Const r i)) s2 -> target_state_rel x64_target s1 ms ->
  enc_goal s1 (Inst (Const r i)) s2 ms.
Proof.
  start Hs Hr.
  destruct (bool_decide (i = n2w 0)) eqn:E0.
  { by_reg1 Hs Hr Hasm r; [cbn [x64_ast]; rewrite E0; reflexivity|apply ra_xor32; assumption|assumption|].
    apply bool_decide_spec in E0. subst i.
    match goal with |- context [Core ?F ?c ?R ?p ?X] => destruct (run_xor32 F c R p X (total_num2Zreg r)) as (F' & E) end.
    exists F'. intros m. unfold reg. rewrite E, xor_self. reflexivity. }
  destruct (bool_decide ((word_extract 63 31 i : word 33) = n2w 0)) eqn:E1.
  - by_reg1 Hs Hr Hasm r; [cbn [x64_ast]; rewrite E0, E1; reflexivity| |assumption|]; apply bool_decide_spec in E1.
    + apply ra_mov32; [assumption|]. apply top_in32, E1.
    + eexists. intros m. unfold reg. rewrite run_mov32, low32; [reflexivity|]. apply top_of, E1.
  - by_reg1 Hs Hr Hasm r; [cbn [x64_ast]; rewrite E0, E1; reflexivity| |assumption|].
    + apply ra_mov64; assumption.
    + eexists. intros m. apply run_mov64.
Qed.

Lemma sim_binop_reg s1 s2 ms b r1 r2 r3 :
  asm_step x64_config s1 (Inst (Arith (Binop b r1 r2 (Reg r3)))) s2 -> target_state_rel x64_target s1 ms ->
  enc_goal s1 (Inst (Arith (Binop b r1 r2 (Reg r3)))) s2 ms.
Proof.
  start Hs Hr.
  assert (V : forall r, r < 16 -> r <> 4 -> r <> 5 -> cR (core_of ms) (total_num2Zreg r) = regs s1 r) by (intros; apply regs_get; assumption).
  destruct (bool_decide (b = Or) && (r2 =? r3))%bool eqn:E.
  - pose proof E as E'. apply Bool.andb_true_iff in E' as [E1 E2]. apply bool_decide_spec in E1. apply N.eqb_eq in E2. subst b r3.
    by_reg1 Hs Hr Hasm r1; [cbn [x64_ast]; rewrite E; reflexivity|apply ra_mov_reg; assumption|assumption|].
    eexists. intros m. unfold reg. rewrite run_mov_reg. unfold reg_imm, read_reg. rewrite or_self, V by assumption. reflexivity.
  - assert (r1 = r2) as ->.
    { match goal with H : (_ || _)%bool = true |- _ => apply Bool.orb_true_iff in H; destruct H as [H|H]; [exact (bdE _ _ H)|];
        apply Bool.andb_true_iff in H; destruct H as [Q1 Q2] end.
      rewrite Q1 in E. apply bool_decide_spec in Q2. injection Q2 as ->.
      rewrite N.eqb_refl in E. discriminate E. }
    eapply (sim_reg1 _ _ _ _ _ r2 (match b with Add => word_add | Sub => word_sub | And => word_and
      | Or => word_or | Xor => word_xor end (regs s1 r2) (regs s1 r3)));
      [exact Hs|exact Hr|repeat split; assumption|cbn [x64_ast]; rewrite E; reflexivity
      |apply ra_alu_reg; [destruct b; cbn; tauto|assumption|assumption]|assumption|rewrite <- Hasm; destruct b; reflexivity|].
    match goal with |- context [Core ?F ?c ?R ?p ?X] =>
      destruct (run_bop F c R p X b (total_num2Zreg r2) (inl (total_num2Zreg r3))) as (F' & E' & _) end.
    cbn [sval src] in E'. rewrite !V in E' by assumption. exists F'. exact E'.
Qed.

Lemma sim_binop_imm s1 s2 ms b r1 r2 w :
  asm_step x64_config s1 (Inst (Arith (Binop b r1 r2 (Imm w)))) s2 -> target_state_rel x64_target s1 ms ->
  enc_goal s1 (Inst (Arith (Binop b r1 r2 (Imm w)))) s2 ms.
Proof.
  start Hs Hr.
  assert (r1 = r2) as ->.
  { match goal with H : (bool_decide (r1 = r2) || _)%bool = true |- _ => apply Bool.orb_true_iff in H; destruct H as [H|H]; [exact (bdE _ _ H)|];
      apply Bool.andb_true_iff in H; destruct H as [Q1 Q2] end. apply bool_decide_spec in Q2. discriminate Q2. }
  assert (V : cR (core_of ms) (total_num2Zreg r2) = regs s1 r2) by (apply regs_get; assumption).
  destruct (bool_decide (b = Xor) && bool_decide (w = word_2comp (n2w 1)))%bool eqn:E.
  - pose proof E as E'. apply Bool.andb_true_iff in E' as [E1 E2]. apply bool_decide_spec in E1. apply bool_decide_spec in E2. subst b w.
    by_reg1 Hs Hr Hasm r2; [cbn [x64_ast]; rewrite E; reflexivity|apply ra_not; assumption|assumption|].
    eexists. intros m. unfold reg. rewrite run_not. unfold reg_imm, read_reg. rewrite V, xor_ones. reflexivity.
  - assert (Hw : in32 w).
    { match goal with H : (_ || valid_imm _ _ _)%bool = true |- _ => apply Bool.orb_true_iff in H as [H|H]; [|apply imm_in32, H];
        apply Bool.andb_true_iff in H; destruct H as [Q1 Q2] end.
      apply bool_decide_spec in Q1. injection Q1 as ->. rewrite Q2 in E. discriminate E. }
    eapply (sim_reg1 _ _ _ _ _ r2 (match b with Add => word_add | Sub => word_sub | And => word_and
      | Or => word_or | Xor => word_xor end (regs s1 r2) w));
      [exact Hs|exact Hr|repeat split; assumption|cbn [x64_ast]; rewrite E; reflexivity
      |apply ra_alu_imm; [destruct b; cbn; tauto|assumption|exact Hw]|assumption|rewrite <- Hasm; destruct b; reflexivity|].
    match goal with |- context [Core ?F ?c ?R ?p ?X] =>
      destruct (run_bop F c R p X b (total_num2Zreg r2) (inr w)) as (F' & E' & _) end.
    cbn [sval src] in E'. rewrite !V in E'. exists F'. exact E'.
Qed.

(** ** Shifts, long multiplication and division *)

Lemma lt64_in8 (w : word64) : w2n w < 64 -> in8 w.
Proof.
  intros H. unfold in8. rewrite <- (n2w_w2n w). rewrite w2i_n2w_pos by (change (words.INT_MIN 64) with 9223372036854775808; lia). lia.
Qed.

Lemma sim_shift s1 s2 ms sh r1 r2 ri :
  asm_step x64_config s1 (Inst (Arith (Shift sh r1 r2 ri))) s2 -> target_state_rel x64_target s1 ms ->
  enc_goal s1 (Inst (Arith (Shift sh r1 r2 ri))) s2 ms.
Proof.
  start Hs Hr. match goal with H : r1 = r2 |- _ => subst r1 end.
  assert (V : cR (core_of ms) (total_num2Zreg r2) = regs s1 r2) by (apply regs_get; assumption).
  destruct ri as [r3|w].
  - and_facts Hok. match goal with H : r3 = 1 |- _ => subst r3 end.
    assert (V1 : cR (core_of ms) (total_num2Zreg 1) = regs s1 1) by (apply regs_get; lia || assumption).
    assert (Hlt : w2n (regs s1 1) < 64).
    { rewrite <- Hasm in Hf. cbn in Hf. apply Bool.orb_false_iff in Hf as [Hf _]. apply Bool.negb_false_iff, N.ltb_lt in Hf. exact Hf. }
    eapply (sim_reg1 _ _ _ _ _ r2 (word_shift sh (regs s1 r2) (w2n (regs s1 1))));
      [exact Hs|exact Hr|repeat split; assumption|reflexivity
      |apply (ra_shift_cl (x64_sh sh) r2); [destruct sh; cbn; tauto|assumption]|assumption|rewrite <- Hasm; reflexivity|].
    match goal with |- context [Core ?F ?c ?R ?p ?X] =>
      destruct (run_shift F c R p X sh (total_num2Zreg r2) (inl RCX)) as (F' & E') end.
    cbn [sval src] in E'. change RCX with (total_num2Zreg 1) in E' at 2. rewrite V, V1, sh6 in E' by exact Hlt.
    exists F'. exact E'.
  - and_facts Hok. apply N.ltb_lt in Hok. change (dimindex 64) with 64 in Hok.
    eapply (sim_reg1 _ _ _ _ _ r2 (word_shift sh (regs s1 r2) (w2n w)));
      [exact Hs|exact Hr|repeat split; assumption|reflexivity
      |apply (ra_shift_imm (x64_sh sh) r2); [destruct sh; cbn; tauto|assumption|apply lt64_in8, Hok]|assumption|rewrite <- Hasm; reflexivity|].
    match goal with |- context [Core ?F ?c ?R ?p ?X] =>
      destruct (run_shift F c R p X sh (total_num2Zreg r2) (inr w)) as (F' & E') end.
    cbn [sval src] in E'. rewrite V, sh6 in E' by exact Hok. exists F'. exact E'.
Qed.

Ltac fin_line Hc Hx := unfold QA_of; asm_unfold; cbn [cM cP cR cX];
  split; [exact Hc|split; [|split; [|exact Hx]]].

Lemma sim_longmul s1 s2 ms r1 r2 r3 r4 :
  asm_step x64_config s1 (Inst (Arith (LongMul r1 r2 r3 r4))) s2 -> target_state_rel x64_target s1 ms ->
  enc_goal s1 (Inst (Arith (LongMul r1 r2 r3 r4))) s2 ms.
Proof.
  start Hs Hr. repeat match goal with H : (_ && _)%bool = true |- _ => and_facts H end. subst r1 r2 r3.
  assert (V : forall r, r < 16 -> r <> 4 -> r <> 5 -> cR (core_of ms) (total_num2Zreg r) = regs s1 r) by (intros; apply regs_get; assumption).
  match goal with |- context [core_of ms] => idtac | _ => idtac end.
  destruct (run_mul (cF (core_of ms)) (cM (core_of ms)) (cR (core_of ms))
    (word_add (cP (core_of ms)) (n2w (LENGTH (x64_encode (Zmul (Z64, reg r4)))))) (cX (core_of ms)) (total_num2Zreg r4)) as (F' & E').
  eapply (sim_all_of s1 _ s2 ms [Zmul (Z64, reg r4)]); [exact Hs|exact Hr|reflexivity|rewrite <- Hasm; reflexivity| |].
  - apply exec1; [apply ra_mul; assumption|exact Hc|exact E'].
  - intros El. rewrite <- Hasm, El, codes1. fin_line Hc Hx; [rewrite Hpc; reflexivity|].
    change RDX with (total_num2Zreg 2). change (cR (core_of ms) RAX) with (cR (core_of ms) (total_num2Zreg 0)).
    change RAX with (total_num2Zreg 0).
    rewrite !V by (lia || assumption). rewrite UPDATE_COMMUTES by discriminate.
    apply regs_upd; [apply regs_upd; [exact Hg|lia|reflexivity]|lia|].
    rewrite <- lemmas.word_mul_n2w, !n2w_w2n. reflexivity.
Qed.

Lemma sim_longdiv s1 s2 ms r1 r2 r3 r4 r5 :
  asm_step x64_config s1 (Inst (Arith (LongDiv r1 r2 r3 r4 r5))) s2 -> target_state_rel x64_target s1 ms ->
  enc_goal s1 (Inst (Arith (LongDiv r1 r2 r3 r4 r5))) s2 ms.
Proof.
  start Hs Hr. repeat match goal with H : (_ && _)%bool = true |- _ => and_facts H end. subst r1 r2 r3 r4.
  assert (V : forall r, r < 16 -> r <> 4 -> r <> 5 -> cR (core_of ms) (total_num2Zreg r) = regs s1 r) by (intros; apply regs_get; assumption).
  rewrite <- Hasm in Hf. cbn in Hf. apply Bool.orb_false_iff in Hf as [Hf _]. apply Bool.negb_false_iff, Bool.andb_true_iff in Hf as [Hd Hq].
  apply Bool.negb_true_iff, N.eqb_neq in Hd. apply N.ltb_lt in Hq. unfold read_reg in Hd, Hq.
  rewrite <- (V r5) in Hd by assumption.
  rewrite <- (V r5), <- (V 0), <- (V 2) in Hq by (lia || assumption).
  destruct (run_div (cF (core_of ms)) (cM (core_of ms)) (cR (core_of ms))
    (word_add (cP (core_of ms)) (n2w (LENGTH (x64_encode (Zdiv (Z64, reg r5)))))) (cX (core_of ms)) (total_num2Zreg r5) Hd Hq) as (F' & E').
  eapply (sim_all_of s1 _ s2 ms [Zdiv (Z64, reg r5)]); [exact Hs|exact Hr|reflexivity|rewrite <- Hasm; reflexivity| |].
  - apply exec1; [apply ra_div; assumption|exact Hc|exact E'].
  - intros El. rewrite <- Hasm, El, codes1. fin_line Hc Hx; [rewrite Hpc; reflexivity|].
    change (cR (core_of ms) RDX) with (cR (core_of ms) (total_num2Zreg 2)).
    change (cR (core_of ms) RAX) with (cR (core_of ms) (total_num2Zreg 0)).
    change RDX with (total_num2Zreg 2). change RAX with (total_num2Zreg 0).
    rewrite !V by (lia || assumption). rewrite UPDATE_COMMUTES by discriminate.
    apply regs_upd; [apply regs_upd; [exact Hg|lia|reflexivity]|lia|reflexivity].
Qed.
