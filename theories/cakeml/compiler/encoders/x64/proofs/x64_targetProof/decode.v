(** * [x64_targetProof], part 1: decoding what the encoder emits (Galette-only)

    HOL evaluates the L3 decoder on each instruction with [x64_stepLib].
    Here [runs_as bs i] says that a stream starting with the bytes [bs]
    decodes to an instruction with the behaviour of [i], consuming exactly
    [bs]; the lemmas [ra_*] prove it for [x64_encode i], for every
    instruction form in the image of [x64_ast].  Registers are enumerated;
    immediates stay symbolic. *)

From Galette Require Import Base.
From Galette.HOL.src.num.theories Require Import arithmetic.
From Galette.HOL.src.n_bit Require Import words.
From Galette.HOL.src.integer Require Import integer_word.
From Galette.HOL.src.list.src Require Import list.
From Galette.HOL.src.pred_set.src Require Import pred_set.
From Galette.cakeml.compiler.encoders.asm Require Import encoderLib.
From Galette.HOL.examples.l3_machine_code.x64.model Require Import x64.
From Galette.cakeml.compiler.encoders.x64 Require Import x64_target.
Open Scope N_scope.

(** ** Enumerating registers *)

Lemma below16 (P : N -> Prop) :
  Forall P [0;1;2;3;4;5;6;7;8;9;10;11;12;13;14;15] -> forall r, r < 16 -> P r.
Proof.
  intros H r Hr. apply (proj1 (Forall_forall _ _) H). cbn [In].
  assert (r = 0 \/ r = 1 \/ r = 2 \/ r = 3 \/ r = 4 \/ r = 5 \/ r = 6 \/ r = 7 \/ r = 8 \/
          r = 9 \/ r = 10 \/ r = 11 \/ r = 12 \/ r = 13 \/ r = 14 \/ r = 15) by lia.
  intuition.
Qed.

Lemma below8 (P : N -> Prop) : Forall P [0;1;2;3;4;5;6;7] -> forall r, r < 8 -> P r.
Proof.
  intros H r Hr. apply (proj1 (Forall_forall _ _) H). cbn [In].
  assert (r = 0 \/ r = 1 \/ r = 2 \/ r = 3 \/ r = 4 \/ r = 5 \/ r = 6 \/ r = 7) by lia.
  intuition.
Qed.

Ltac all_of H :=
  match type of H with
  | ?r < 16 => revert r H; apply below16
  | ?r < 8 => revert r H; apply below8
  end; repeat (apply Forall_cons; [|]); try apply Forall_nil.

(** ** Immediates *)

(** The bytes of an immediate; kept folded while the decoder runs. *)
Definition by0 (w : word64) : word8 := word_extract 7 0 w.
Definition by1 (w : word64) : word8 := word_extract 15 8 w.
Definition by2 (w : word64) : word8 := word_extract 23 16 w.
Definition by3 (w : word64) : word8 := word_extract 31 24 w.
Definition by4 (w : word64) : word8 := word_extract 39 32 w.
Definition by5 (w : word64) : word8 := word_extract 47 40 w.
Definition by6 (w : word64) : word8 := word_extract 55 48 w.
Definition by7 (w : word64) : word8 := word_extract 63 56 w.

Definition in8 (w : word64) : Prop := (-128 <= w2i w <= 127)%Z.
Definition in32 (w : word64) : Prop := (-2147483648 <= w2i w <= 2147483647)%Z.

Lemma in8_in32 w : in8 w -> in32 w.
Proof. unfold in8, in32. lia. Qed.

Lemma e_imm8_range w : (word_le (n2w 18446744073709551488) w && word_le w (n2w 127))%bool = true <-> in8 w.
Proof.
  rewrite Bool.andb_true_iff, !word_le_w2i.
  change (w2i (n2w 18446744073709551488 : word64)) with (-128)%Z.
  change (w2i (n2w 127 : word64)) with 127%Z. reflexivity.
Qed.

Lemma e_imm32_range w : (word_le (n2w 18446744071562067968) w && word_le w (n2w 2147483647))%bool = true <-> in32 w.
Proof.
  rewrite Bool.andb_true_iff, !word_le_w2i.
  change (w2i (n2w 18446744071562067968 : word64)) with (-2147483648)%Z.
  change (w2i (n2w 2147483647 : word64)) with 2147483647%Z. reflexivity.
Qed.

Lemma e_imm8_in w : in8 w -> e_imm8 w = [by0 w].
Proof. intros H. unfold e_imm8. rewrite (proj2 (e_imm8_range w) H). reflexivity. Qed.
Lemma e_imm8_out w : ~ in8 w -> e_imm8 w = [].
Proof.
  intros H. unfold e_imm8. destruct (_ && _)%bool eqn:E; [|reflexivity].
  apply e_imm8_range in E. contradiction.
Qed.
Lemma e_imm32_in w : in32 w -> e_imm32 w = [by0 w; by1 w; by2 w; by3 w].
Proof. intros H. unfold e_imm32. rewrite (proj2 (e_imm32_range w) H). reflexivity. Qed.
Lemma e_imm64_all w : e_imm64 w = [by0 w; by1 w; by2 w; by3 w; by4 w; by5 w; by6 w; by7 w].
Proof. reflexivity. Qed.

Lemma imm8_dec w s : in8 w -> immediate8 (by0 w :: s) = (w, Some s).
Proof.
  intros H. unfold immediate8, oimmediate8. f_equal.
  replace (by0 w) with (w2w w : word8) by (unfold by0; wblast).
  apply sw2sw_w2w_id; [vm_compute; discriminate|]. exact H.
Qed.

Lemma oimm8_dec w s : in8 w -> oimmediate8 (Some (by0 w :: s)) = (w, Some s).
Proof. exact (imm8_dec w s). Qed.

Lemma imm32_dec w s : in32 w -> immediate32 (by0 w :: by1 w :: by2 w :: by3 w :: s) = (w, Some s).
Proof.
  intros H. unfold immediate32. f_equal.
  match goal with |- sw2sw ?x = _ => replace x with (w2w w : word32) by (unfold by0, by1, by2, by3; wblast) end.
  apply sw2sw_w2w_id; [vm_compute; discriminate|]. exact H.
Qed.

Lemma imm64_dec w s :
  immediate64 (by0 w :: by1 w :: by2 w :: by3 w :: by4 w :: by5 w :: by6 w :: by7 w :: s) = (w, Some s).
Proof.
  unfold immediate64. f_equal. unfold by0, by1, by2, by3, by4, by5, by6, by7. wblast.
Qed.

(** ** Decoding *)

Definition runs_as (bs : list word8) (i : instruction) : Prop :=
  (0 < LENGTH bs /\ LENGTH bs <= 20) /\
  forall s, exists p i', x64_decode (bs ++ s) = Zfull_inst (p, (i', Some s)) /\
    forall m, Run i' m = Run i m.

Ltac lz := lazy -[immediate8 oimmediate8 immediate32 immediate64 e_imm8 e_imm32 e_imm64
  by0 by1 by2 by3 by4 by5 by6 by7 classical_dec Run].

(** Runs the encoder and then the decoder on the bytes.  [imm] rewrites the
    encoder's and [dec] the decoder's immediates.  A legacy prefix is looked
    up in the empty set of prefixes seen so far. *)
Ltac no_dup := repeat match goal with |- context [classical_dec ?P] => destruct (classical_dec P) as [[]|_] end.
Ltac ra_dec dec :=
  split; [split; [reflexivity|intros H; discriminate H]|];
  intros s; do 2 eexists; split;
  [match goal with |- x64_decode ?l = _ =>
     let R := fresh in let x := open_constr:(_) in
     assert (R : readPrefixes l = x) by (lz; no_dup; lz; reflexivity);
     cbv beta delta [x64_decode]; rewrite R; clear R
   end; lz; dec; lz; reflexivity
  |intros; reflexivity].
Ltac ra_pre pre imm dec :=
  lazymatch goal with |- runs_as ?e _ =>
    let bs := open_constr:(_ : list word8) in
    let E := fresh in
    assert (E : e = bs) by (pre; lz; imm; lz; reflexivity);
    rewrite E; clear E
  end;
  ra_dec dec.
Ltac ra_with imm dec := ra_pre idtac imm dec.
Ltac ra := ra_with idtac idtac.
(** For instructions without symbolic immediates. *)
Ltac ra_conc :=
  lazymatch goal with |- runs_as ?e _ =>
    let bs := open_constr:(_ : list word8) in
    let E := fresh in
    assert (E : e = bs) by (lazy; reflexivity); rewrite E; clear E
  end;
  split; [split; [reflexivity|intros H; discriminate H]|];
  intros s; do 2 eexists; split;
  [match goal with |- x64_decode ?l = _ =>
     let R := fresh in let x := open_constr:(_) in
     assert (R : readPrefixes l = x) by (lz; no_dup; lz; reflexivity);
     cbv beta delta [x64_decode]; rewrite R; clear R
   end; lazy -[Run]; reflexivity
  |intros; reflexivity].

Notation rg r := (total_num2Zreg r).

Lemma ra_nop : runs_as (x64_encode (Znop 1)) (Znop 1).
Proof. ra. Qed.

Lemma ra_cmc : runs_as (x64_encode Zcmc) Zcmc.
Proof. ra. Qed.

Definition alu (b : Zbinop_name) : Prop := In b [Zadd; Zor; Zadc; Zand; Zsub; Zxor; Zcmp; Ztest].

Lemma ra_alu_reg b r1 r2 : alu b -> r1 < 16 -> r2 < 16 ->
  runs_as (x64_encode (Zbinop (b, (Z64, Zrm_r (Zr (rg r1), rg r2))))) (Zbinop (b, (Z64, Zrm_r (Zr (rg r1), rg r2)))).
Proof.
  intros Hb H1 H2. all_of H1; all_of H2; cbn in Hb;
    repeat destruct Hb as [<- | Hb]; try contradiction; ra.
Qed.

Lemma ra_xor32 r : r < 16 ->
  runs_as (x64_encode (Zbinop (Zxor, (Z32, Zrm_r (Zr (rg r), rg r))))) (Zbinop (Zxor, (Z32, Zrm_r (Zr (rg r), rg r)))).
Proof. intros H. all_of H; ra. Qed.

Lemma ra_mov_reg r1 r2 : r1 < 16 -> r2 < 16 ->
  runs_as (x64_encode (Zmov (Z_ALWAYS, (Z64, Zrm_r (Zr (rg r1), rg r2))))) (Zmov (Z_ALWAYS, (Z64, Zrm_r (Zr (rg r1), rg r2)))).
Proof. intros H1 H2. all_of H1; all_of H2; ra. Qed.

Lemma ra_mov32 r w : r < 16 -> in32 w ->
  runs_as (x64_encode (Zmov (Z_ALWAYS, (Z32, Zrm_i (Zr (rg r), w))))) (Zmov (Z_ALWAYS, (Z32, Zrm_i (Zr (rg r), w)))).
Proof. intros H Hw. all_of H; ra_with ltac:(rewrite (e_imm32_in w Hw)) ltac:(rewrite imm32_dec by exact Hw). Qed.

Lemma ra_mov64 r w : r < 16 ->
  runs_as (x64_encode (Zmov (Z_ALWAYS, (Z64, Zrm_i (Zr (rg r), w))))) (Zmov (Z_ALWAYS, (Z64, Zrm_i (Zr (rg r), w)))).
Proof. intros H. all_of H; ra_with ltac:(rewrite (e_imm64_all w)) ltac:(rewrite imm64_dec). Qed.

Definition alu_i (b : Zbinop_name) : Prop := In b [Zadd; Zor; Zand; Zsub; Zxor; Zcmp].

Lemma in8_dec w : in8 w \/ ~ in8 w.
Proof. unfold in8. lia. Qed.

Lemma ra_alu_imm b r w : alu_i b -> r < 16 -> in32 w ->
  runs_as (x64_encode (Zbinop (b, (Z64, Zrm_i (Zr (rg r), w))))) (Zbinop (b, (Z64, Zrm_i (Zr (rg r), w)))).
Proof.
  intros Hb H Hw. destruct (in8_dec w) as [H8|H8]; all_of H; cbn in Hb;
    repeat destruct Hb as [<- | Hb]; try contradiction.
  all: lazymatch type of H8 with
       | ~ _ => ra_with ltac:(rewrite (e_imm8_out w H8), (e_imm32_in w Hw)) ltac:(rewrite imm32_dec by exact Hw)
       | _ => ra_with ltac:(rewrite (e_imm8_in w H8)) ltac:(rewrite ?imm8_dec, ?oimm8_dec by exact H8)
       end.
Qed.

Lemma ra_test_imm r w : r < 16 -> in32 w ->
  runs_as (x64_encode (Zbinop (Ztest, (Z64, Zrm_i (Zr (rg r), w))))) (Zbinop (Ztest, (Z64, Zrm_i (Zr (rg r), w)))).
Proof. intros H Hw. all_of H; ra_with ltac:(rewrite (e_imm32_in w Hw)) ltac:(rewrite imm32_dec by exact Hw). Qed.

Definition shft (b : Zbinop_name) : Prop := In b [Zshl; Zshr; Zsar; Zror].

Lemma ra_shift_imm b r w : shft b -> r < 16 -> in8 w ->
  runs_as (x64_encode (Zbinop (b, (Z64, Zrm_i (Zr (rg r), w))))) (Zbinop (b, (Z64, Zrm_i (Zr (rg r), w)))).
Proof.
  intros Hb H H8. destruct (decide (w = n2w 1)) as [->|Hne].
  - all_of H; cbn in Hb; repeat destruct Hb as [<- | Hb]; try contradiction; ra.
  - assert (E : bool_decide (w = n2w 1) = false) by (apply bdf; exact Hne).
    all_of H; cbn in Hb; repeat destruct Hb as [<- | Hb]; try contradiction;
      ra_pre ltac:(unfold x64_encode, encode; rewrite E) ltac:(rewrite (e_imm8_in w H8)) ltac:(rewrite ?imm8_dec, ?oimm8_dec by exact H8).
Qed.

Lemma ra_shift_cl b r : shft b -> r < 16 ->
  runs_as (x64_encode (Zbinop (b, (Z64, Zrm_r (Zr (rg r), RCX))))) (Zbinop (b, (Z64, Zrm_r (Zr (rg r), RCX)))).
Proof. intros Hb H. all_of H; cbn in Hb; repeat destruct Hb as [<- | Hb]; try contradiction; ra. Qed.

Lemma ra_not r : r < 16 -> runs_as (x64_encode (Zmonop (Znot, (Z64, Zr (rg r))))) (Zmonop (Znot, (Z64, Zr (rg r)))).
Proof. intros H. all_of H; ra. Qed.
Lemma ra_mul r : r < 16 -> runs_as (x64_encode (Zmul (Z64, Zr (rg r)))) (Zmul (Z64, Zr (rg r))).
Proof. intros H. all_of H; ra. Qed.
Lemma ra_div r : r < 16 -> runs_as (x64_encode (Zdiv (Z64, Zr (rg r)))) (Zdiv (Z64, Zr (rg r))).
Proof. intros H. all_of H; ra. Qed.
Lemma ra_jmp r : r < 16 -> runs_as (x64_encode (Zjmp (Zr (rg r)))) (Zjmp (Zr (rg r))).
Proof. intros H. all_of H; ra. Qed.

Lemma ra_set c r : r < 16 -> c <> Z_ALWAYS ->
  runs_as (x64_encode (Zset (c, (true, Zr (rg r))))) (Zset (c, (true, Zr (rg r)))).
Proof. intros H Hc. destruct c; try congruence; clear Hc; all_of H; ra. Qed.

Lemma ra_lea r w : r < 16 -> in32 w ->
  runs_as (x64_encode (Zlea (Z64, Zr_rm (rg r, Zm (None, (ZripBase, w)))))) (Zlea (Z64, Zr_rm (rg r, Zm (None, (ZripBase, w))))).
Proof. intros H Hw. all_of H; ra_with ltac:(rewrite (e_imm32_in w Hw)) ltac:(rewrite imm32_dec by exact Hw). Qed.

Lemma ra_jcc c w : c <> Z_P -> in32 w -> runs_as (x64_encode (Zjcc (c, w))) (Zjcc (c, w)).
Proof.
  intros Hc Hw. destruct c; try congruence;
    ra_with ltac:(rewrite (e_imm32_in w Hw)) ltac:(rewrite imm32_dec by exact Hw).
Qed.
Lemma ra_jp : runs_as (x64_encode (Zjcc (Z_P, n2w 4))) (Zjcc (Z_P, n2w 4)).
Proof. ra_conc. Qed.

(** ** Memory operands [base + displacement]

    The displacement is absent, 8-bit or 32-bit. *)

Notation ma b w := (Zm (None, (ZregBase (rg b), w))).

Lemma e_disp8 w : in8 w -> e_imm_8_32 w = (1, [by0 w]).
Proof. intros H. unfold e_imm_8_32. rewrite e_imm8_in by exact H. reflexivity. Qed.
Lemma e_disp32 w : in32 w -> ~ in8 w -> e_imm_8_32 w = (4, [by0 w; by1 w; by2 w; by3 w]).
Proof. intros H H8. unfold e_imm_8_32. rewrite e_imm8_out, e_imm32_in by assumption. reflexivity. Qed.

Ltac ra_mem w Hw :=
  let H8 := fresh "H8" in let E := fresh "E" in
  destruct (decide (w = n2w 0)) as [->|E];
  [ra_conc
  |apply (bdf _) in E;
   destruct (in8_dec w) as [H8|H8];
   [ra_pre ltac:(cbv beta iota delta [x64_encode encode e_gen_rm_reg e_ModRM]; rewrite E, (e_disp8 w H8))
      idtac ltac:(rewrite ?imm8_dec, ?oimm8_dec by exact H8)
   |ra_pre ltac:(cbv beta iota delta [x64_encode encode e_gen_rm_reg e_ModRM]; rewrite E, (e_disp32 w Hw H8))
      idtac ltac:(rewrite imm32_dec by exact Hw)]].
