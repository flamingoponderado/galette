(** * [x64_targetProof], part 5: carries, overflow, jumps and [Loc] (Galette-only) *)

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
From Galette.cakeml.compiler.encoders.x64.proofs.x64_targetProof Require Import decode lengths sim sem sim_int.
Open Scope N_scope.

Lemma in32_0 : in32 (n2w 0).
Proof. unfold in32. change (w2i (n2w 0 : word64)) with 0%Z. lia. Qed.
Lemma in32_1 : in32 (n2w 1).
Proof. unfold in32. change (w2i (n2w 1 : word64)) with 1%Z. lia. Qed.

(** [mov r, 0; setcc r] stores the condition in [r]. *)
Lemma exec_flag k b r F c R p X : okc c = true -> r < 16 -> k <> Z_ALWAYS ->
  (forall R' p', cond_val F c R' p' X k b) ->
  exec (Core F c R p X) [Zmov (Z_ALWAYS, (Z32, Zrm_i (reg r, n2w 0))); Zset (k, (true, reg r))]
    (Core F c (UPDATE (total_num2Zreg r) (if b then n2w 1 else n2w 0) R)
      (word_add p (n2w (LENGTH (codes [Zmov (Z_ALWAYS, (Z32, Zrm_i (reg r, n2w 0))); Zset (k, (true, reg r))])))) X).
Proof.
  intros Hc Hr Hk Hv.
  eapply execS; [apply ra_mov32; [exact Hr|exact in32_0]| | |intros m; apply run_mov32|]; [exact Hc|reflexivity|].
  rewrite codes_cons, codes1, LENGTH_app, <- add_n2w_add.
  apply exec1; [apply ra_set; assumption|exact Hc|]. cbn [cF cM cR cP cX]. intros m.
  unfold reg at 1. rewrite (run_set _ _ _ _ _ k b) by apply Hv.
  rewrite UPDATE_same, UPDATE_shadow, set_val. reflexivity.
Qed.

Lemma codes_add (p : word64) i l : word_add (word_add p (n2w (LENGTH (x64_encode i)))) (n2w (LENGTH (codes l))) =
  word_add p (n2w (LENGTH (codes (i :: l)))).
Proof. rewrite codes_cons, LENGTH_app, add_n2w_add. reflexivity. Qed.

Lemma sim_ovf s1 s2 ms b r1 r2 r3 r4 (i : asm.asm 64) :
  (b = Add /\ i = Inst (Arith (AddOverflow r1 r2 r3 r4))) \/ (b = Sub /\ i = Inst (Arith (SubOverflow r1 r2 r3 r4))) ->
  asm_step x64_config s1 i s2 -> target_state_rel x64_target s1 ms -> enc_goal s1 i s2 ms.
Proof.
  intros [[-> ->]|[-> ->]]; start Hs Hr; split_ok; subst r1; get_V V s1 ms Hg.
  all: match goal with |- enc_goal _ ?i _ _ =>
    match eval cbn [x64_ast] in (x64_ast i) with ?j :: _ =>
      match j with Zbinop (?z, _) => let b := match z with Zadd => Add | Zsub => Sub end in
      destruct (run_bop (cF (core_of ms)) (cM (core_of ms)) (cR (core_of ms))
        (word_add (cP (core_of ms)) (n2w (LENGTH (x64_encode j)))) (cX (core_of ms)) b (total_num2Zreg r2) (inl (total_num2Zreg r3)))
        as (F' & E' & Ho) end end end.
  all: cbn [sval src] in E', Ho; rewrite !V in E', Ho by assumption; rewrite ?ovf_add, ?ovf_sub in Ho.
  all: eapply (sim_all_of s1 _ s2 ms); [exact Hs|exact Hr|reflexivity|rewrite <- Hasm; reflexivity| |].
  1, 3: eapply execS; [apply ra_alu_reg; [cbn; tauto|assumption|assumption]| | |exact E'|]; [exact Hc|reflexivity|];
    apply exec_flag; [exact Hc|assumption|discriminate|];
    intros R' p' m; unfold read_cond, OF, Eflag; cbn [St x64_state_EFLAGS cF]; rewrite Ho; reflexivity.
  all: intros El; rewrite <- Hasm, El; fin_line Hc Hx; [rewrite codes_add, Hpc; reflexivity|].
  all: unfold read_reg; apply regs_upd; [apply regs_upd; [exact Hg|assumption|reflexivity]|assumption|].
  all: match goal with |- (if ?b then _ else _) = (if ?c then _ else _) => change c with b; reflexivity end.
Qed.

Lemma sim_addcarry s1 s2 ms r1 r2 r3 r4 :
  asm_step x64_config s1 (Inst (Arith (AddCarry r1 r2 r3 r4))) s2 -> target_state_rel x64_target s1 ms ->
  enc_goal s1 (Inst (Arith (AddCarry r1 r2 r3 r4))) s2 ms.
Proof.
  start Hs Hr; split_ok; subst r1; get_V V s1 ms Hg.
  set (i1 := Zbinop (Zcmp, (Z64, Zrm_i (reg r4, n2w 1)))).
  set (i3 := Zbinop (Zadc, (Z64, Zrm_r (reg r2, total_num2Zreg r3)))).
  destruct (run_cmp (cF (core_of ms)) (cM (core_of ms)) (cR (core_of ms))
    (word_add (cP (core_of ms)) (n2w (LENGTH (x64_encode i1)))) (cX (core_of ms)) (total_num2Zreg r4) (inr (n2w 1)))
    as (F1 & E1 & Hcf & _).
  cbn [sval src] in E1, Hcf. rewrite lo_1, V in Hcf by assumption.
  set (k := negb (bool_decide (regs s1 r4 = n2w 0))) in *.
  destruct (run_adc (UPDATE Z_CF (Some k) F1) (cM (core_of ms)) (cR (core_of ms))
    (word_add (word_add (word_add (cP (core_of ms)) (n2w (LENGTH (x64_encode i1)))) (n2w (LENGTH (x64_encode Zcmc)))) (n2w (LENGTH (x64_encode i3))))
    (cX (core_of ms)) (total_num2Zreg r2) (total_num2Zreg r3) k (UPDATE_same _ _ _)) as (F3 & E3 & Hc3).
  rewrite !V in E3, Hc3 by assumption.
  eapply (sim_all_of s1 _ s2 ms); [exact Hs|exact Hr|reflexivity|rewrite <- Hasm; reflexivity| |].
  - eapply execS; [apply ra_alu_imm; [cbn; tauto|assumption|exact in32_1]| | |exact E1|]; [exact Hc|reflexivity|].
    eapply execS; [apply ra_cmc| | |intros m; apply (run_cmc _ _ _ _ _ _ Hcf)|]; [exact Hc|reflexivity|].
    eapply execS; [apply ra_alu_reg; [cbn; tauto|assumption|assumption]| | |exact E3|]; [exact Hc|reflexivity|].
    apply (exec_flag Z_B (2 ^ 64 <=? w2n (regs s1 r2) + w2n (regs s1 r3) + (if k then 1 else 0))); [exact Hc|assumption|discriminate|].
    intros R' p' m; unfold read_cond, CF, Eflag; cbn [St x64_state_EFLAGS cF]; rewrite Hc3; reflexivity.
  - intros El; rewrite <- Hasm, El; fin_line Hc Hx; [cbn [cP]; rewrite !codes_add, Hpc; reflexivity|].
    unfold read_reg.
    assert (Ek : (if bool_decide (regs s1 r4 = n2w 0) then 0 else 1) = (if k then 1 else 0))
      by (unfold k; destruct (bool_decide _); reflexivity).
    rewrite Ek. apply regs_upd; [apply regs_upd; [exact Hg|assumption|]|assumption|reflexivity].
    rewrite <- (n2w_w2n (regs s1 r2)) at 1. rewrite <- (n2w_w2n (regs s1 r3)) at 1.
    rewrite <- !lemmas.word_add_n2w. f_equal. destruct k; apply word_eq_w2n; vm_compute; reflexivity.
Qed.

(** ** Jumps and [Loc] *)

Lemma sub_w2i (a : word64) k lo hi : (0 <= k)%Z -> (-9223372036854775808 <= lo - k)%Z -> (hi <= 9223372036854775807)%Z ->
  (lo <= w2i a <= hi)%Z -> w2i (word_sub a (i2w k)) = (w2i a - k)%Z.
Proof.
  intros Hk Hl Hh Ha. rewrite <- (i2w_w2i a) at 1.
  replace (word_sub (i2w (w2i a)) (i2w k) : word64) with (i2w (w2i a - k) : word64).
  - apply w2i_i2w. change (INT_MIN 64) with (-9223372036854775808)%Z. change (INT_MAX 64) with 9223372036854775807%Z. lia.
  - replace (w2i a) with ((w2i a - k) + k)%Z at 2 by lia. rewrite <- (word_i2w_add (w2i a - k) k).
    symmetry. apply lemmas.WORD_ADD_SUB.
Qed.

Lemma off_in32 (a : word64) lo hi k : (word_le lo a && word_le a hi)%bool = true ->
  (0 <= Z.of_N k <= 13)%Z -> w2i lo = (-2147483648 + 13)%Z \/ (w2i lo = (-2147483648 + 7)%Z /\ k <= 7) ->
  (w2i hi <= 2147483647 + Z.of_N k)%Z -> in32 (word_sub a (n2w k)).
Proof.
  intros H Hk Hlo Hhi. apply Bool.andb_true_iff in H as [H1 H2]. apply word_le_w2i in H1. apply word_le_w2i in H2.
  unfold in32. rewrite <- (i2w_pos k). rewrite (sub_w2i a (Z.of_N k) (w2i lo) (w2i hi)); lia.
Qed.

Lemma offs (a : word64) k (lo hi : word64) : offset_ok 0 (lo, hi) a = true ->
  (0 <= Z.of_N k <= 13)%Z -> w2i lo = (-2147483648 + 13)%Z \/ (w2i lo = (-2147483648 + 7)%Z /\ k <= 7) ->
  (w2i hi <= 2147483647 + Z.of_N k)%Z -> in32 (word_sub a (n2w k)).
Proof. intros H. apply off_in32. unfold offset_ok in H. apply Bool.andb_true_iff in H as [H _]. exact H. Qed.

Lemma jump_in32 a : jump_offset_ok x64_config a = true -> in32 (word_sub a (n2w 5)).
Proof. intros H. eapply offs; [exact H|lia|left; reflexivity|vm_compute; discriminate]. Qed.
Lemma loc_in32 a : loc_offset_ok x64_config a = true -> in32 (word_sub a (n2w 7)).
Proof. intros H. eapply offs; [exact H|lia|right; split; [reflexivity|lia]|vm_compute; discriminate]. Qed.
Lemma cjump_in32 a k : cjump_offset_ok x64_config a = true -> 9 <= k <= 13 -> in32 (word_sub a (n2w k)).
Proof.
  intros H Hk. eapply offs; [exact H|lia|left; reflexivity|].
  match goal with |- (w2i ?x <= _)%Z => change (w2i x) with 2147483652%Z end. lia.
Qed.

Lemma skip_back (p a : word64) k : word_add (word_add p (n2w k)) (word_sub a (n2w k)) = word_add p a.
Proof.
  rewrite <- lemmas.WORD_ADD_ASSOC. f_equal. rewrite lemmas.WORD_ADD_COMM. apply lemmas.WORD_SUB_ADD.
Qed.

Lemma sim_jump s1 s2 ms a : asm_step x64_config s1 (Jump a) s2 -> target_state_rel x64_target s1 ms ->
  enc_goal s1 (Jump a) s2 ms.
Proof.
  start Hs Hr. apply jump_in32 in Hok.
  eapply (sim_all_of s1 _ s2 ms [Zjcc (Z_ALWAYS, word_sub a (n2w 5))]); [exact Hs|exact Hr|reflexivity|rewrite <- Hasm; reflexivity| |].
  - apply exec1; [apply ra_jcc; [discriminate|exact Hok]|exact Hc|].
    intros m. rewrite (run_jcc _ _ _ _ _ Z_ALWAYS true) by (intros m'; reflexivity). reflexivity.
  - intros _. rewrite <- Hasm. fin_line Hc Hx; [|exact Hg].
    rewrite len_jmp by exact Hok. rewrite skip_back, Hpc. reflexivity.
Qed.

Lemma sim_jumpreg s1 s2 ms r : asm_step x64_config s1 (JumpReg r) s2 -> target_state_rel x64_target s1 ms ->
  enc_goal s1 (JumpReg r) s2 ms.
Proof.
  start Hs Hr.
  eapply (sim_all_of s1 _ s2 ms [Zjmp (reg r)]); [exact Hs|exact Hr|reflexivity|rewrite <- Hasm; reflexivity| |].
  - apply exec1; [apply ra_jmp; assumption|exact Hc|intros m; apply run_jmp].
  - intros _. rewrite <- Hasm. fin_line Hc Hx; [|exact Hg]. apply regs_get; assumption.
Qed.

Lemma sim_loc s1 s2 ms r a : asm_step x64_config s1 (Loc r a) s2 -> target_state_rel x64_target s1 ms ->
  enc_goal s1 (Loc r a) s2 ms.
Proof.
  start Hs Hr; split_ok. match goal with H : loc_offset_ok _ _ = true |- _ => apply loc_in32 in H as Hw end.
  eapply (sim_all_of s1 _ s2 ms [Zlea (Z64, Zr_rm (total_num2Zreg r, Zm (None, (ZripBase, word_sub a (n2w 7)))))]); [exact Hs|exact Hr|reflexivity|rewrite <- Hasm; reflexivity| |].
  - apply exec1; [apply ra_lea; assumption|exact Hc|intros m; apply run_lea].
  - intros El. rewrite <- Hasm, El, codes1. fin_line Hc Hx; [rewrite Hpc; reflexivity|].
    apply regs_upd; [exact Hg|assumption|]. rewrite len_lea by assumption. rewrite Hpc.
    rewrite (lemmas.WORD_ADD_COMM (n2w 0)), add_n2w_0. apply skip_back.
Qed.

(** ** Conditional jumps *)

Lemma cmp_cond c0 (x y : word64) F c R p X : asmSem.is_test c0 = false ->
  F Z_CF = Some (word_lo x y) -> F Z_ZF = Some (bool_decide (word_sub x y = n2w 0)) ->
  F Z_SF = Some (word_bit 63 (word_sub x y)) -> F Z_OF = Some (word_signed_overflow_sub (Z64, (x, y))) ->
  cond_val F c R p X (x64_cmp c0) (word_cmp c0 x y).
Proof.
  intros Ht H1 H2 H3 H4 m. rewrite ovf_sub, <- bd_Zeq in H4. rewrite bit63 in H3.
  rewrite (bd_iff _ (x = y) (lemmas.WORD_EQ_SUB_ZERO y x)) in H2.
  pose proof (lt_flags x y) as Hlt.
  destruct c0; try discriminate Ht; unfold x64_cmp, word_cmp, read_cond, CF, ZF, SF, OF, Eflag;
    cbn [St x64_state_EFLAGS cF]; rewrite ?H1, ?H2, ?H3; cbv beta iota; cbn [St x64_state_EFLAGS cF]; rewrite ?H4; cbv beta iota; rewrite <- ?Hlt, ?Bool.negb_involutive; reflexivity.
Qed.

Lemma test_cond c0 (x y : word64) F c R p X : asmSem.is_test c0 = true ->
  F Z_ZF = Some (bool_decide (word_and x y = n2w 0)) ->
  cond_val F c R p X (x64_cmp c0) (word_cmp c0 x y).
Proof.
  intros Ht H m. destruct c0; try discriminate Ht; unfold x64_cmp, word_cmp, read_cond, ZF, Eflag;
    cbn [St x64_state_EFLAGS cF]; rewrite H; reflexivity.
Qed.

Definition tst (c : cmp) : Zbinop_name := if asmSem.is_test c then Ztest else Zcmp.

Lemma run_tst c0 F c R p X a o : exists F',
  (forall m, Run (Zbinop (tst c0, (Z64, src a o))) (St m (Core F c R p X)) = St m (Core F' c R p X)) /\
  forall R' p', cond_val F' c R' p' X (x64_cmp c0) (word_cmp c0 (R a) (sval R o)).
Proof.
  unfold tst. destruct (asmSem.is_test c0) eqn:E.
  - destruct (run_test F c R p X a o) as (F' & H1 & H2). exists F'. split; [exact H1|].
    intros; apply test_cond; assumption.
  - destruct (run_cmp F c R p X a o) as (F' & H1 & H2 & H3 & H4 & H5). exists F'. split; [exact H1|].
    intros; apply cmp_cond; assumption.
Qed.

(** Both forms: [o] is the second operand and [w] the length of the code. *)
Lemma sim_jc s1 s2 ms c r ri a o w :
  asm_step x64_config s1 (JumpCmp c r ri a) s2 -> target_state_rel x64_target s1 ms ->
  x64_ast (JumpCmp c r ri a) = [Zbinop (tst c, (Z64, src (total_num2Zreg r) o)); Zjcc (x64_cmp c, word_sub a (n2w w))] ->
  runs_as (x64_encode (Zbinop (tst c, (Z64, src (total_num2Zreg r) o)))) (Zbinop (tst c, (Z64, src (total_num2Zreg r) o))) ->
  LENGTH (x64_encode (Zbinop (tst c, (Z64, src (total_num2Zreg r) o)))) + 6 = w -> 9 <= w <= 13 ->
  sval (cR (core_of ms)) o = asmSem.reg_imm ri s1 ->
  enc_goal s1 (JumpCmp c r ri a) s2 ms.
Proof.
  start Hs Hr; unfold cmp_ok in Hok; split_ok. intros Ha Hd Hl Hw Ho.
  match goal with H : cjump_offset_ok _ _ = true |- _ => pose proof (cjump_in32 a w H Hw) as H32 end.
  assert (Hc1 : x64_cmp c <> Z_ALWAYS) by (destruct c; discriminate).
  assert (Hc2 : x64_cmp c <> Z_P) by (destruct c; discriminate).
  set (j := Zbinop (tst c, (Z64, src (total_num2Zreg r) o))) in *.
  destruct (run_tst c (cF (core_of ms)) (cM (core_of ms)) (cR (core_of ms))
    (word_add (cP (core_of ms)) (n2w (LENGTH (x64_encode j)))) (cX (core_of ms)) (total_num2Zreg r) o) as (F' & E' & Hv).
  rewrite Ho in Hv. rewrite (regs_get _ _ r Hg) in Hv by assumption.
  eapply (sim_all_of s1 _ s2 ms); [exact Hs|exact Hr|exact Ha|rewrite <- Hasm; cbn [asmSem.asm]; destruct (word_cmp _ _ _); reflexivity| |].
  - eapply execS; [exact Hd| | |exact E'|]; [exact Hc|reflexivity|].
    apply exec1; [apply ra_jcc; assumption|exact Hc|]. intros m. apply run_jcc. apply Hv.
  - intros El. rewrite <- Hasm. cbn [asmSem.asm]. unfold read_reg.
    rewrite El, codes_cons, codes1, LENGTH_app, (len_jcc _ _ Hc1 Hc2 H32), Hl.
    destruct (word_cmp _ _ _); fin_line Hc Hx; try exact Hg;
      rewrite add_n2w_add, Hl, Hpc; [apply skip_back|reflexivity].
Qed.

Lemma sim_jumpcmp s1 s2 ms c r ri a :
  asm_step x64_config s1 (JumpCmp c r ri a) s2 -> target_state_rel x64_target s1 ms ->
  enc_goal s1 (JumpCmp c r ri a) s2 ms.
Proof.
  intros Hs Hr. pose proof Hs as Hs'. pose proof Hr as Hr'. revert Hs' Hr'. start Hs0 Hr0; unfold cmp_ok in Hok; split_ok.
  destruct ri as [r2|i].
  - cbn [reg_imm_ok] in *. split_ok.
    match goal with H : reg_ok r2 _ = true |- _ => apply reg_ok_iff in H; destruct H as (? & ? & ?) | _ => idtac end.
    apply (sim_jc s1 s2 ms c r (Reg r2) a (inl (total_num2Zreg r2)) 9 Hs Hr).
    + reflexivity.
    + apply ra_alu_reg; [unfold tst; destruct (asmSem.is_test c); cbn; tauto|assumption|assumption].
    + unfold tst; destruct (asmSem.is_test c); cbn [src]; rewrite ?len_test_reg, ?len_cmp_reg by assumption; reflexivity.
    + lia.
    + cbn [sval]. apply regs_get; assumption.
  - assert (Hi : in32 i).
    { clear -Hok. unfold reg_imm_ok in Hok. apply Bool.orb_true_iff in Hok; destruct Hok as [H|H]; [|apply imm_in32, H].
      apply Bool.andb_true_iff in H; destruct H as [H _]. apply bool_decide_spec in H. discriminate H. }
    destruct (asmSem.is_test c) eqn:Et.
    + apply (sim_jc s1 s2 ms c r (Imm i) a (inr i) (if r =? 0 then 12 else 13) Hs Hr).
      * cbn [x64_ast]. unfold tst. rewrite Et. cbn [negb andb]. destruct (r =? 0); reflexivity.
      * unfold tst. rewrite Et. apply ra_test_imm; assumption.
      * unfold tst. rewrite Et. cbn [src]. rewrite len_test_imm by assumption. destruct (r =? 0); reflexivity.
      * destruct (r =? 0); lia.
      * reflexivity.
    + destruct (in8_dec i) as [H8|H8].
      * apply (sim_jc s1 s2 ms c r (Imm i) a (inr i) 10 Hs Hr).
        -- cbn [x64_ast]. unfold tst. rewrite Et. cbn [negb andb]. rewrite (proj2 (e_imm8_range i) H8). reflexivity.
        -- unfold tst. rewrite Et. apply ra_alu_imm; [cbn; tauto|assumption|assumption].
        -- unfold tst. rewrite Et. cbn [src]. rewrite len_cmp_imm8 by assumption. reflexivity.
        -- lia.
        -- reflexivity.
      * assert (E8 : (word_le (n2w 18446744073709551488) i && word_le i (n2w 127))%bool = false).
        { apply Bool.not_true_iff_false. intros E8. apply H8, e_imm8_range, E8. }
        apply (sim_jc s1 s2 ms c r (Imm i) a (inr i) (if r =? 0 then 12 else 13) Hs Hr).
        -- cbn [x64_ast]. unfold tst. rewrite Et. cbn [negb andb]. rewrite E8. destruct (r =? 0); reflexivity.
        -- unfold tst. rewrite Et. apply ra_alu_imm; [cbn; tauto|assumption|assumption].
        -- unfold tst. rewrite Et. cbn [src]. rewrite len_cmp_imm32 by assumption. destruct (r =? 0); reflexivity.
        -- destruct (r =? 0); lia.
        -- reflexivity.
Qed.
