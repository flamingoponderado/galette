(** * [x64_targetProof], part 3: the effect of the emitted instructions (Galette-only)

    [Run] on a state [St m A], for the integer instructions in the image of
    [x64_ast] that do not touch memory.  Flags that no later instruction
    reads are left unspecified. *)

From Galette Require Import Base.
From Galette.HOL.src.num.theories Require Import arithmetic.
From Galette.HOL.src.n_bit Require Import words.
From Galette.HOL.src.integer Require Import integer_word.
From Galette.HOL.src.list.src Require Import list.
From Galette.HOL.src.combin Require Import combin.
From Galette.HOL.src.n_bit Require Import bitstring.
From Galette.cakeml.compiler.encoders.asm Require Import asm asmSem encoderLib.
From Galette.HOL.examples.l3_machine_code.x64.model Require Import x64.
From Galette.cakeml.compiler.encoders.x64 Require Import x64_target.
From Galette.cakeml.compiler.encoders.x64.proofs.x64_targetProof Require Import decode sim.
Open Scope N_scope.

(** Unfolds the model down to word operations. *)
Ltac crun := lazy beta iota zeta delta [Run St cF cM cR cP cX
  dfn'Zbinop dfn'Zmov dfn'Zset dfn'Zjcc dfn'Zjmp dfn'Zlea dfn'Zmul dfn'Zdiv dfn'Zmonop dfn'Zcmc dfn'Znop
  write_binop write_monop write_arith_eflags write_arith_eflags_except_CF_OF write_logical_eflags
  add_with_carry_out sub_with_borrow write_arith_result write_logical_result write_arith_result_no_CF_OF
  write_PF write_SF write_ZF write_result_erase_eflags erase_eflags read_dest_src_ea
  ea_Zrm ea_Zdest ea_Zsrc EA write'EA restrictSize mem_addr ea_base ea_index get_ea_address
  Eflag write'Eflag FlagUnspecified CF OF SF ZF PF AF write'CF write'OF write'SF write'ZF write'PF write'AF read_cond
  x64_state_EFLAGS x64_state_MEM x64_state_MXCSR x64_state_REG x64_state_RIP x64_state_XMM_REG x64_state_exception
  x64_state_EFLAGS_fupd x64_state_MEM_fupd x64_state_MXCSR_fupd x64_state_REG_fupd x64_state_RIP_fupd
  x64_state_XMM_REG_fupd x64_state_exception_fupd fst snd orb].

Section Run.
Variables (F : Zeflags -> option bool) (c : MXCSR) (R : Zreg -> word64) (p : word64) (X : word3 -> word 128).
Notation A := (Core F c R p X).

Lemma run_nop : forall m, Run (Znop 1) (St m A) = St m A.
Proof. reflexivity. Qed.

Lemma run_mov_reg a b : forall m, Run (Zmov (Z_ALWAYS, (Z64, Zrm_r (Zr a, b)))) (St m A) = St m (Core F c (UPDATE a (R b) R) p X).
Proof. reflexivity. Qed.

Lemma run_mov64 a w : forall m, Run (Zmov (Z_ALWAYS, (Z64, Zrm_i (Zr a, w)))) (St m A) = St m (Core F c (UPDATE a w R) p X).
Proof. reflexivity. Qed.

Lemma run_mov32 a w : forall m, Run (Zmov (Z_ALWAYS, (Z32, Zrm_i (Zr a, w)))) (St m A) =
  St m (Core F c (UPDATE a (w2w (word_extract 31 0 (word_and w (n2w 4294967295)) : word32)) R) p X).
Proof. reflexivity. Qed.

Lemma run_lea a w : forall m, Run (Zlea (Z64, Zr_rm (a, Zm (None, (ZripBase, w))))) (St m A) =
  St m (Core F c (UPDATE a (word_add (word_add (n2w 0) p) w) R) p X).
Proof. reflexivity. Qed.

Lemma run_jmp a : forall m, Run (Zjmp (Zr a)) (St m A) = St m (Core F c R (R a) X).
Proof. reflexivity. Qed.

Lemma run_not a : forall m, Run (Zmonop (Znot, (Z64, Zr a))) (St m A) = St m (Core F c (UPDATE a (word_1comp (R a)) R) p X).
Proof. reflexivity. Qed.

(** The second operand of a binary operation: a register or an immediate. *)
Definition src (a : Zreg) (o : Zreg + word64) : Zdest_src :=
  match o with inl b => Zrm_r (Zr a, b) | inr w => Zrm_i (Zr a, w) end.
Definition sval (o : Zreg + word64) : word64 := match o with inl b => R b | inr w => w end.

Ltac eff := intros m; cbn [src sval x64_bop x64_sh]; crun; reflexivity.

Lemma run_bop b a o : exists F',
  (forall m, Run (Zbinop (x64_bop b, (Z64, src a o))) (St m A) =
    St m (Core F' c (UPDATE a (match b with Add => word_add | Sub => word_sub | And => word_and
      | Or => word_or | Xor => word_xor end (R a) (sval o)) R) p X)) /\
  match b with
  | Add => F' Z_OF = Some (word_signed_overflow_add (Z64, (R a, sval o)))
  | Sub => F' Z_OF = Some (word_signed_overflow_sub (Z64, (R a, sval o)))
  | _ => True
  end.
Proof. destruct b, o; eexists; (split; [eff|first [exact Logic.I|reflexivity]]). Qed.

Lemma run_xor32 a : exists F', forall m,
  Run (Zbinop (Zxor, (Z32, Zrm_r (Zr a, a)))) (St m A) =
    St m (Core F' c (UPDATE a (w2w (word_extract 31 0 (word_xor (word_and (R a) (n2w 4294967295))
      (word_and (R a) (n2w 4294967295))) : word32)) R) p X).
Proof. eexists; eff. Qed.

Lemma run_cmp a o : exists F',
  (forall m, Run (Zbinop (Zcmp, (Z64, src a o))) (St m A) = St m (Core F' c R p X)) /\
  F' Z_CF = Some (word_lo (R a) (sval o)) /\
  F' Z_ZF = Some (bool_decide (word_sub (R a) (sval o) = n2w 0)) /\
  F' Z_SF = Some (word_bit 63 (word_sub (R a) (sval o))) /\
  F' Z_OF = Some (word_signed_overflow_sub (Z64, (R a, sval o))).
Proof. destruct o; eexists; (split; [eff|repeat split; reflexivity]). Qed.

Lemma run_test a o : exists F',
  (forall m, Run (Zbinop (Ztest, (Z64, src a o))) (St m A) = St m (Core F' c R p X)) /\
  F' Z_ZF = Some (bool_decide (word_and (R a) (sval o) = n2w 0)).
Proof. destruct o; eexists; (split; [eff|reflexivity]). Qed.

Lemma run_cmc b : F Z_CF = Some b ->
  forall m, Run Zcmc (St m A) = St m (Core (UPDATE Z_CF (Some (negb b)) F) c R p X).
Proof. intros H m. crun. rewrite H. reflexivity. Qed.

Lemma run_adc a b k : F Z_CF = Some k -> exists F',
  (forall m, Run (Zbinop (Zadc, (Z64, Zrm_r (Zr a, b)))) (St m A) =
    St m (Core F' c (UPDATE a (word_add (word_add (R a) (R b)) (v2w [k])) R) p X)) /\
  F' Z_CF = Some (2 ^ 64 <=? w2n (R a) + w2n (R b) + (if k then 1 else 0)).
Proof. intros H. eexists. split; [intros m; crun; rewrite H; reflexivity|reflexivity]. Qed.

Lemma run_shift sh a o : exists F', forall m, Run (Zbinop (x64_sh sh, (Z64, src a o))) (St m A) =
    St m (Core F' c (UPDATE a (word_shift sh (R a) (w2n (word_extract 5 0 (sval o) : word6))) R) p X).
Proof. destruct sh, o; eexists; eff. Qed.

Lemma run_mul a : exists F', forall m, Run (Zmul (Z64, Zr a)) (St m A) =
  St m (Core F' c (UPDATE RDX (n2w (w2n (R RAX) * w2n (R a) / 2 ^ 64)) (UPDATE RAX (word_mul (R RAX) (R a)) R)) p X).
Proof. eexists; eff. Qed.

Lemma run_div a : let n := w2n (R RDX) * 2 ^ 64 + w2n (R RAX) in let d := w2n (R a) in
  d <> 0 -> n / d < 2 ^ 64 ->
  exists F', forall m, Run (Zdiv (Z64, Zr a)) (St m A) =
    St m (Core F' c (UPDATE RDX (n2w (n mod d)) (UPDATE RAX (n2w (n / d)) R)) p X).
Proof.
  intros n d Hd Hq. exists (fun _ => None). intros m.
  assert (E : (bool_decide (d = 0) || (2 ^ 64 <=? n / d))%bool = false).
  { apply Bool.orb_false_iff; split; [apply bdf; exact Hd|apply N.leb_gt; exact Hq]. }
  unfold Run, dfn'Zdiv. cbv zeta.
  change (value_width Z64) with (2 ^ 64).
  change (w2n (EA (Zea_r (Z64, RDX)) (St m A)) * 2 ^ 64 + w2n (EA (Zea_r (Z64, RAX)) (St m A))) with n.
  change (w2n (EA (ea_Zrm (Z64, Zr a) (St m A)) (St m A))) with d.
  rewrite E. reflexivity.
Qed.

(** Conditional jumps and sets, given the value of the condition. *)
Definition cond_val (k : Zcond) (b : bool) : Prop := forall m, read_cond k (St m A) = (b, St m A).

Lemma run_jcc k b w : cond_val k b -> forall m,
  Run (Zjcc (k, w)) (St m A) = St m (Core F c R (if b then word_add p w else p) X).
Proof. intros H m. unfold Run, dfn'Zjcc. rewrite H. destruct b; reflexivity. Qed.

Lemma run_set k b a : cond_val k b -> forall m,
  Run (Zset (k, (true, Zr a))) (St m A) =
    St m (Core F c (UPDATE a (bit_field_insert 7 0 (word_extract 7 0 (v2w [b] : word64) : word8) (R a)) R) p X).
Proof. intros H m. unfold Run, dfn'Zset. rewrite H. reflexivity. Qed.

End Run.
