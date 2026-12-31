(** * [x64_targetProof], part 6: loads and stores (Galette-only) *)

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
From Galette.cakeml.compiler.encoders.x64.proofs.x64_targetProof Require Import decode decode_mem decode_store sim sem sim_int.
Open Scope N_scope.

(** The instruction for each memory operation. *)
Definition mi (m : memop) (a b : N) (w : word64) : instruction :=
  match m with
  | asm.Load => Zmov (Z_ALWAYS, (Z64, ld a b w))
  | Load32 => Zmov (Z_ALWAYS, (Z32, ld a b w))
  | Load16 => Zmovzx (Z16, (ld a b w, Z64))
  | Load8 => Zmovzx (Z8 true, (ld a b w, Z64))
  | asm.Store => Zmov (Z_ALWAYS, (Z64, st a b w))
  | Store32 => Zmov (Z_ALWAYS, (Z32, st a b w))
  | Store16 => Zmov (Z_ALWAYS, (Z16, st a b w))
  | Store8 => Zmov (Z_ALWAYS, (Z8 (3 <? a), st a b w))
  end.

Lemma ast_mem m a b w : x64_ast (Inst (asm.Mem m a (Addr b w))) = [mi m a b w].
Proof. destruct m; reflexivity. Qed.

Lemma ra_mi m a b w : a < 16 -> b < 16 -> in32 w -> runs_as (x64_encode (mi m a b w)) (mi m a b w).
Proof.
  intros Ha Hb Hw. destruct m; [apply ra_ld64|apply ra_ld8|apply ra_ld16|apply ra_ld32|apply ra_st64|apply ra_st8|apply ra_st16|apply ra_st32]; assumption.
Qed.

(** ** Little-endian loads *)

Lemma aload_1 m a : aload 1 m a = w2w (m a).
Proof. change 1 with (SUC 0). rewrite aload_SUC. change (aload 0 m _) with (n2w 0 : word64). generalize (m a); intros b. wblast. Qed.

Lemma aload_pred n m a : n <> 0 ->
  aload n m a = word_or (word_lsl (aload (n - 1) m (word_add a (n2w 1))) 8) (w2w (m a)).
Proof. intros H. replace n with (SUC (n - 1)) at 1 by lia. apply aload_SUC. Qed.

Ltac aload_open :=
  repeat match goal with |- context [aload ?n ?m ?a] =>
    match n with
    | 0 => change (aload 0 m a) with (n2w 0 : word64)
    | _ => rewrite (aload_pred n m a) by discriminate; let k := eval vm_compute in (n - 1) in change (n - 1) with k
    end end.

Ltac nrm := repeat match goal with |- context [N.add ?x ?y] => closedN x; closedN y; let v := eval vm_compute in (x + y) in change (x + y) with v end.

Ltac gen_bytes m :=
  repeat match goal with |- context [m ?a] => let b := fresh "b" in generalize (m a); intros b end.

Lemma aload_2 (m : word64 -> word8) a : aload 2 m a = w2w (word_concat (m (word_add a (n2w 1))) (m a) : word16).
Proof. aload_open. gen_bytes m. wblast. Qed.

Lemma aload_split (m : word64 -> word8) a : aload 4 m a =
  word_or (aload 2 m a) (word_lsl (aload 2 m (word_add a (n2w 2))) 16).
Proof.
  rewrite !aload_2. aload_open. rewrite !add_n2w_add.
  nrm. gen_bytes m. wblast.
Qed.

Lemma aload_4 (m : word64 -> word8) a : aload 4 m a =
  w2w (word_concat (word_concat (m (word_add a (n2w 3))) (m (word_add a (n2w 2))) : word16)
    (word_concat (m (word_add a (n2w 1))) (m a) : word16) : word32).
Proof.
  rewrite aload_split, !aload_2, !add_n2w_add. nrm. gen_bytes m. wblast.
Qed.

Lemma aload_8 (m : word64 -> word8) a : aload 8 m a =
  word_concat
   (word_concat (word_concat (m (word_add a (n2w 7))) (m (word_add a (n2w 6))) : word16)
      (word_concat (m (word_add a (n2w 5))) (m (word_add a (n2w 4))) : word16) : word32)
   (word_concat (word_concat (m (word_add a (n2w 3))) (m (word_add a (n2w 2))) : word16)
      (word_concat (m (word_add a (n2w 1))) (m a) : word16) : word32).
Proof.
  aload_open. rewrite !add_n2w_add. nrm. gen_bytes m. wblast.
Qed.

(** ** Little-endian stores *)

Lemma upd_char {A} (a : word64) i (b : A) f x : i < 2 ^ 64 ->
  UPDATE (word_add a (n2w i)) b f x = if w2n (word_sub x a) =? i then b else f x.
Proof.
  intros Hi. unfold UPDATE. pose proof (add_n2w_eq a x i Hi) as H.
  destruct (decide (word_add a (n2w i) = x)) as [E|E], (N.eqb_spec (w2n (word_sub x a)) i) as [E'|E']; tauto.
Qed.

Lemma upd_char0 {A} (a : word64) (b : A) f x : UPDATE a b f x = if w2n (word_sub x a) =? 0 then b else f x.
Proof. rewrite <- (add_n2w_0 a) at 1. apply upd_char. reflexivity. Qed.

Ltac store_tac a :=
  apply functional_extensionality; intros x; rewrite astore_char by lia;
  rewrite ?add_n2w_add; cbn [N.add Pos.add Pos.succ Pos.add_carry];
  repeat rewrite upd_char by reflexivity; rewrite upd_char0;
  match goal with |- context [N.ltb (w2n (word_sub x a)) ?k] =>
    destruct (N.ltb_spec (w2n (word_sub x a)) k) as [Ht|Ht]; revert Ht; generalize (w2n (word_sub x a)); intros t Ht;
    [idx_cases Ht ltac:(cbn [N.eqb Pos.eqb N.mul Pos.mul Pos.add Pos.succ]; wblast)
    |repeat match goal with |- context [N.eqb t ?i] => destruct (N.eqb_spec t i); [lia|] end; reflexivity] end.

Lemma low32' (w : word32) : w2w (word_extract 31 0 (w2w w : word64) : word32) = (w2w w : word64).
Proof. wblast. Qed.

Lemma w8 (b : word8) a m A : write'mem8 (b, a) (St m A) = St (UPDATE a b m) A.
Proof. reflexivity. Qed.

Section Run.
Variables (m : word64 -> word8) (F : Zeflags -> option bool) (c : MXCSR) (R : Zreg -> word64) (p : word64) (X : word3 -> word 128).
Notation A := (Core F c R p X).

Lemma mem_eq a s : x64_state_MEM s = m ->
  mem8 a s = m a /\ mem16 a s = word_concat (m (word_add a (n2w 1))) (m a) /\
  mem32 a s = word_concat (word_concat (m (word_add a (n2w 3))) (m (word_add a (n2w 2))) : word16)
    (word_concat (m (word_add a (n2w 1))) (m a) : word16).
Proof.
  intros <-. unfold mem32, mem16, mem8. rewrite !add_n2w_add. repeat split.
Qed.

Lemma adr b w : word_add (word_add (n2w 0) (R b)) w = word_add (R b) w.
Proof. rewrite (lemmas.WORD_ADD_COMM (n2w 0)), add_n2w_0. reflexivity. Qed.

Lemma run_load k a b w : is_load k = true ->
  Run (mi k a b w) (St m A) =
    St m (Core F c (UPDATE (total_num2Zreg a) (aload (msize k) m (word_add (R (total_num2Zreg b)) w)) R) p X).
Proof.
  intros Hk. destruct (mem_eq (word_add (R (total_num2Zreg b)) w) (St m A) eq_refl) as (E1 & E2 & E3).
  destruct (mem_eq (word_add (word_add (R (total_num2Zreg b)) w) (n2w 4)) (St m A) eq_refl) as (_ & _ & E4).
  rewrite !add_n2w_add in E4.
  destruct k; try discriminate Hk; cbn [mi msize];
    unfold Run, dfn'Zmov, dfn'Zmovzx, ld; cbn [read_cond ea_Zsrc ea_Zdest ea_Zrm];
    unfold mem_addr, ea_index, ea_base; cbn [St x64_state_REG cR]; rewrite adr; unfold EA, mem64; fold (St m A).
  - rewrite E3, E4. rewrite aload_8. reflexivity.
  - rewrite E1. rewrite aload_1. reflexivity.
  - rewrite E2. rewrite aload_2. reflexivity.
  - rewrite E3. rewrite aload_4. unfold write'EA. rewrite low32'. reflexivity.
Qed.

Lemma byte_reg a : a < 16 -> EA (Zea_r (Z8 (3 <? a), total_num2Zreg a)) (St m A) = word_and (R (total_num2Zreg a)) (n2w 255).
Proof. intros H. all_of H; reflexivity. Qed.

Lemma run_store k a b w : is_load k = false -> a < 16 ->
  Run (mi k a b w) (St m A) =
    St (astore (msize k) (word_add (R (total_num2Zreg b)) w) (R (total_num2Zreg a)) m) A.
Proof.
  intros Hk Ha. pose proof (byte_reg a Ha) as E8.
  destruct k; try discriminate Hk; cbn [mi msize];
    unfold Run, dfn'Zmov, st; cbn [read_cond ea_Zsrc ea_Zdest ea_Zrm];
    unfold mem_addr, ea_index, ea_base; cbn [St x64_state_REG cR]; rewrite adr; fold (St m A); rewrite ?E8;
    unfold EA, restrictSize, write'EA, write'mem64, write'mem32, write'mem16;
    cbn [St x64_state_REG cR x64_state_MEM]; fold (St m A); rewrite !w8; f_equal;
    generalize (word_add (R (total_num2Zreg b)) w); intros ad; generalize (R (total_num2Zreg a)); intros v; store_tac ad.
Qed.
End Run.

Lemma rmw_fp n : forall (ad : word64) s, fp_regs (snd (read_mem_word ad n s)) = fp_regs s.
Proof.
  induction n as [|n IH] using N.peano_ind; intros ad s; [reflexivity|].
  rewrite (proj2 (read_mem_word_def ad n s)).
  specialize (IH (if be s then word_sub ad (n2w 1) else word_add ad (n2w 1)) s).
  destruct (read_mem_word _ n s) as [v s']. exact IH.
Qed.
Lemma wmw_fp n : forall (ad : word64) w s, fp_regs (write_mem_word ad n w s) = fp_regs s.
Proof.
  induction n as [|n IH] using N.peano_ind; intros ad w s; [reflexivity|].
  rewrite (proj2 (write_mem_word_def ad n w s)). cbv zeta. cbn [assert set_failed upd_mem set_mem fp_regs]. apply IH.
Qed.
Lemma mem_fp m r x pc' (s : asm_state 64) : fp_regs (asmSem.asm (Inst (asm.Mem m r x)) pc' s) = fp_regs s.
Proof.
  assert (HL : forall n, fp_regs (upd_pc pc' (mem_load n r x s)) = fp_regs s).
  { intros n. unfold mem_load. cbv zeta.
    pose proof (rmw_fp n (if be s then word_add (asmSem.addr x s) (n2w (n - 1)) else asmSem.addr x s) s) as H.
    destruct (read_mem_word _ n s) as [v s']. exact H. }
  assert (HS : forall n, fp_regs (upd_pc pc' (mem_store n r x s)) = fp_regs s) by (intros n; apply wmw_fp).
  destruct m; [rewrite asm_Load|rewrite asm_Load8|rewrite asm_Load16|rewrite asm_Load32
    |rewrite asm_Store|rewrite asm_Store8|rewrite asm_Store16|rewrite asm_Store32];
    [apply HL|apply HL|apply HL|apply HL|apply HS|apply HS|apply HS|apply HS].
Qed.

Lemma off32 w : offset_ok 0 (min32, max32) w = true -> in32 w.
Proof. intros H. unfold offset_ok in H. apply Bool.andb_true_iff in H; destruct H as [H _]. apply imm_in32, H. Qed.

Lemma sim_mem s1 s2 ms m r1 r2 w :
  asm_step x64_config s1 (Inst (asm.Mem m r1 (Addr r2 w))) s2 -> target_state_rel x64_target s1 ms ->
  enc_goal s1 (Inst (asm.Mem m r1 (Addr r2 w))) s2 ms.
Proof.
  start Hs Hr; split_ok.
  assert (Hw : in32 w).
  { destruct m; first [exact (off32 w Hok)|apply Bool.andb_true_iff in Hok; destruct Hok as [Hok _]; exact (off32 w Hok)]. }
  destruct (mem_facts _ _ _ _ _ _ _ Hbe Hasm Hf) as (Epc & _ & Hdom & Heff).
  get_V V s1 ms Hg.
  assert (Hra : runs_as (x64_encode (mi m r1 r2 w)) (mi m r1 r2 w)) by (apply ra_mi; assumption).
  assert (He : x64_enc (Inst (asm.Mem m r1 (Addr r2 w))) = x64_encode (mi m r1 r2 w)).
  { rewrite enc_codes; rewrite ast_mem, codes1; [apply app_nil_r|].
    destruct (ra_mi m r1 r2 w) as ((Hl & _) & _); try assumption. intros E; rewrite E in Hl; cbn in Hl; lia. }
  assert (Ea : after (mi m r1 r2 w) ms = Run (mi m r1 r2 w) (St (x64_state_MEM ms)
    (Core (cF (core_of ms)) (cM (core_of ms)) (cR (core_of ms)) (word_add (cP (core_of ms)) (n2w (LENGTH (x64_encode (mi m r1 r2 w))))) (cX (core_of ms))))).
  { unfold after. f_equal. rewrite HSt at 1 2. reflexivity. }
  assert (Efp : fp_regs s2 = fp_regs s1) by (rewrite <- Hasm; apply mem_fp).
  assert (Epc' : pc s2 = word_add (cP (core_of ms)) (n2w (LENGTH (x64_encode (mi m r1 r2 w))))) by (rewrite Epc, He, Hpc; reflexivity).
  destruct (is_load m) eqn:El; destruct Heff as [Em Er].
  - rewrite run_load in Ea by exact El.
    eapply (sim_one s1 _ s2 ms _ _ _ Hs Hr He Hra Ea).
    + unfold QA_of; cbn [cM cP cR cX]. rewrite Epc', Er, Efp. split; [exact Hc|split; [reflexivity|split; [|exact Hx]]].
      apply regs_upd; [exact Hg|assumption|]. rewrite V by assumption.
      apply aload_cong with (mem_domain s1); [exact Hdom|exact Hm].
    + rewrite Em. exact Hm.
    + reflexivity.
  - rewrite run_store in Ea by assumption.
    eapply (sim_one s1 _ s2 ms _ _ _ Hs Hr He Hra Ea).
    + unfold QA_of; cbn [cM cP cR cX]. rewrite Epc', Er, Efp. split; [exact Hc|split; [reflexivity|split; assumption]].
    + intros x Hx'. rewrite Em, !V by assumption. apply astore_cong with (mem_domain s1); assumption.
    + intros x Hx'. rewrite !V by assumption. apply astore_out with (mem_domain s1); assumption.
Qed.
