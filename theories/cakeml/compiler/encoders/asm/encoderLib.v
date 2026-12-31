(** * Shared proof infrastructure for the target encoders (Galette-only)

    No HOL original: a bit-blasting tactic for words with concrete bit
    indices ([wblast], in place of HOL's [blastLib]), and the effect of the
    ASM loads and stores as functions [aload]/[astore] of the memory.  Used by
    [arm8_targetProof] and [x64_targetProof]. *)

From Galette Require Import Base.
From Galette.HOL.src.num.theories Require Import arithmetic.
From Galette.HOL.src.num.extra_theories Require Import bit.
From Galette.HOL.src.n_bit Require Import words bitstring alignment.
From Galette.HOL.src.n_bit.words Require Import fcp_defs.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.integer Require Import integer_word.
From Galette.HOL.src.list.src Require Import list.
From Galette.HOL.src.pred_set.src Require Import pred_set.
From Galette.HOL.src.combin Require Import combin.
From Galette.HOL.src.coretypes Require Import option.
From Galette.HOL.src.marker Require Import marker.
From Galette.HOL.src.monad.more_monads Require Import state_transformer.
From Galette.HOL.examples.machine_code.hoare_triple Require set_sep.
From Galette.cakeml.misc Require Import misc.
From Galette.cakeml.compiler.encoders.asm Require Import asm asmSem asmProps.
Open Scope N_scope.

(** ** Bit lemmas and a bit-blasting tactic (Galette-only) *)

Section Bits.

Lemma fcp_index_w2w {a b : N} (w : word a) i : i < dimindex b -> fcp_index (w2w w : word b) i = fcp_index w i.
Proof. intros Hi; unfold w2w; rewrite fcp_index_n2w by exact Hi; rewrite BIT_testbit, fcp_index_testbit; reflexivity. Qed.

Lemma word_bit_alt {a : N} (w : word a) i : word_bit i w = (i <? dimindex a) && fcp_index w i.
Proof.
  unfold word_bit. pose proof (@dimindex_pos a) as H.
  destruct (N.leb_spec i (dimindex a - 1)), (N.ltb_spec i (dimindex a)); try reflexivity; lia.
Qed.

Lemma word_bit_concat {a b c : N} (v : word a) (w : word b) i :
  dimindex (a + b) = dimindex a + dimindex b -> i < dimindex c -> i < dimindex a + dimindex b ->
  word_bit i (word_concat v w : word c) =
  if i <? dimindex b then word_bit i w else word_bit (i - dimindex b) v.
Proof.
  intros Hd Hc Hab. rewrite !word_bit_alt.
  unfold word_concat, word_join; cbv zeta.
  rewrite fcp_index_w2w by exact Hc. rewrite fcp_index_word_or by lia.
  rewrite fcp_index_word_lsl by lia. rewrite !fcp_index_w2w by lia.
  destruct (N.ltb_spec i (dimindex c)); [|lia]. cbn [andb].
  destruct (N.ltb_spec i (dimindex b)) as [Hb|Hb].
  - destruct (N.leb_spec (dimindex b) i); [lia|]. cbn [andb orb].
    destruct (N.ltb_spec i (dimindex b)); [reflexivity|lia].
  - destruct (N.leb_spec (dimindex b) i); [|lia]. cbn [andb].
    rewrite (fcp_index_high w i) by lia. rewrite Bool.orb_false_r.
    destruct (N.ltb_spec (i - dimindex b) (dimindex a)); [reflexivity|lia].
Qed.

(** Bit-level characterisations of the word operations. *)

Lemma wb_high {a : N} (w : word a) i : dimindex a <= i -> word_bit i w = false.
Proof. intros H; rewrite word_bit_alt; destruct (N.ltb_spec i (dimindex a)); [lia|reflexivity]. Qed.

Lemma wb_fcp {a : N} (w : word a) i : i < dimindex a -> fcp_index w i = word_bit i w.
Proof. intros H; rewrite word_bit_alt; destruct (N.ltb_spec i (dimindex a)); [reflexivity|lia]. Qed.

Lemma wb_and {a : N} (v w : word a) i : word_bit i (word_and v w) = word_bit i v && word_bit i w.
Proof.
  rewrite !word_bit_alt; destruct (N.ltb_spec i (dimindex a)); [|reflexivity].
  rewrite fcp_index_word_and by assumption; reflexivity.
Qed.

Lemma wb_or {a : N} (v w : word a) i : word_bit i (word_or v w) = word_bit i v || word_bit i w.
Proof.
  rewrite !word_bit_alt; destruct (N.ltb_spec i (dimindex a)); [|reflexivity].
  rewrite fcp_index_word_or by assumption; reflexivity.
Qed.

Lemma wb_xor {a : N} (v w : word a) i : word_bit i (word_xor v w) = xorb (word_bit i v) (word_bit i w).
Proof.
  rewrite !word_bit_alt; destruct (N.ltb_spec i (dimindex a)); [|reflexivity].
  rewrite fcp_index_word_xor by assumption; cbn [andb].
  destruct (fcp_index v i), (fcp_index w i); reflexivity.
Qed.

Lemma wb_not {a : N} (w : word a) i : word_bit i (word_1comp w) = (i <? dimindex a) && negb (word_bit i w).
Proof.
  rewrite !word_bit_alt; destruct (N.ltb_spec i (dimindex a)); [|reflexivity].
  rewrite fcp_index_word_1comp by assumption; reflexivity.
Qed.

Lemma wb_lsl {a : N} (w : word a) n i :
  word_bit i (word_lsl w n) = (i <? dimindex a) && (n <=? i) && word_bit (i - n) w.
Proof.
  rewrite !word_bit_alt; destruct (N.ltb_spec i (dimindex a)); [|reflexivity].
  rewrite fcp_index_word_lsl by assumption; cbn [andb].
  destruct (N.leb_spec n i); [|reflexivity]; cbn [andb].
  destruct (N.ltb_spec (i - n) (dimindex a)); [reflexivity|lia].
Qed.

Lemma wb_lsr {a : N} (w : word a) n i :
  word_bit i (word_lsr w n) = (i <? dimindex a) && word_bit (i + n) w.
Proof.
  rewrite !word_bit_alt; destruct (N.ltb_spec i (dimindex a)); [|reflexivity].
  rewrite fcp_index_word_lsr by assumption; reflexivity.
Qed.

Lemma wb_asr {a : N} (w : word a) n i :
  word_bit i (word_asr w n) =
  (i <? dimindex a) &&
  (if i + n <? dimindex a then word_bit (i + n) w else word_bit (dimindex a - 1) w).
Proof.
  rewrite !word_bit_alt; destruct (N.ltb_spec i (dimindex a)); [|reflexivity].
  rewrite word_asr_def, fcp_index_FCP by assumption; cbn [andb].
  pose proof (@dimindex_pos a).
  destruct (N.leb_spec (dimindex a) (i + n)), (N.ltb_spec (i + n) (dimindex a)); try lia.
  - rewrite fcp_defs.word_msb_def.
    destruct (N.ltb_spec (dimindex a - 1) (dimindex a)); [reflexivity|lia].
  - reflexivity.
Qed.

Lemma wb_w2w {a b : N} (w : word a) i :
  word_bit i (w2w w : word b) = (i <? dimindex b) && word_bit i w.
Proof.
  rewrite !word_bit_alt; destruct (N.ltb_spec i (dimindex b)); [|reflexivity].
  rewrite fcp_index_w2w by assumption; cbn [andb].
  destruct (N.ltb_spec i (dimindex a)); [reflexivity|].
  apply fcp_index_high; lia.
Qed.

Lemma wb_extract {a b : N} (w : word a) h l i :
  word_bit i (word_extract h l w : word b) = (i <? dimindex b) && (i + l <=? h) && word_bit (i + l) w.
Proof.
  unfold word_extract. rewrite wb_w2w.
  destruct (N.ltb_spec i (dimindex b)); [|reflexivity]; cbn [andb].
  rewrite !word_bit_alt. destruct (N.ltb_spec i (dimindex a)) as [Ha|Ha]; cbn [andb].
  - rewrite fcp_index_word_bits by assumption. rewrite MIN_min.
    destruct (N.leb_spec (i + l) h), (N.ltb_spec (i + l) (dimindex a)), (N.leb_spec (i + l) (N.min h (dimindex a - 1))); cbn [andb]; try lia; try reflexivity.
  - destruct (N.leb_spec (i + l) h), (N.ltb_spec (i + l) (dimindex a)); try lia; reflexivity.
Qed.

Lemma wb_concat {a b c : N} (v : word a) (w : word b) i :
  dimindex (a + b) = dimindex a + dimindex b ->
  word_bit i (word_concat v w : word c) =
  (i <? dimindex c) && (if i <? dimindex b then word_bit i w else word_bit (i - dimindex b) v).
Proof.
  intros Hd. destruct (N.ltb_spec i (dimindex c)) as [Hc|Hc]; cbn [andb]; [|apply wb_high; lia].
  destruct (N.ltb_spec i (dimindex a + dimindex b)).
  - rewrite word_bit_concat by assumption; reflexivity.
  - unfold word_concat at 1. rewrite wb_w2w, (wb_high (word_join v w)) by lia.
    destruct (N.ltb_spec i (dimindex b)); [lia|]. rewrite Bool.andb_false_r. symmetry; apply wb_high; lia.
Qed.

Lemma testbit_ones k i : N.testbit (2 ^ k - 1) i = (i <? k).
Proof.
  rewrite N.sub_1_r, <- N.ones_equiv. destruct (N.ltb_spec i k).
  - apply N.ones_spec_low; lia.
  - apply N.ones_spec_high; lia.
Qed.

Lemma wb_sw2sw {a b : N} (w : word a) i :
  dimindex a <= dimindex b ->
  word_bit i (sw2sw w : word b) =
  (i <? dimindex b) && (if i <? dimindex a then word_bit i w else word_bit (dimindex a - 1) w).
Proof.
  intros Hab. pose proof (@dimindex_pos a) as Ha.
  rewrite word_bit_alt. destruct (N.ltb_spec i (dimindex b)) as [Hb|Hb]; [|reflexivity]. cbn [andb].
  unfold sw2sw. rewrite fcp_index_n2w, BIT_testbit by exact Hb.
  unfold SIGN_EXTEND; cbv zeta.
  pose proof (w2n_lt w) as Hw; rewrite dimword_pow in Hw.
  rewrite (N.mod_small (w2n w)) by exact Hw.
  replace (BIT (dimindex a - 1) (w2n w)) with (word_bit (dimindex a - 1) w)
    by (rewrite <- wb_fcp, fcp_index_testbit, BIT_testbit by lia; reflexivity).
  destruct (word_bit (dimindex a - 1) w) eqn:Hm.
  - replace (2 ** dimindex b - 2 ** dimindex a + w2n w) with
      (w2n w + (2 ^ (dimindex b - dimindex a) - 1) * 2 ^ dimindex a).
    2:{ rewrite N.mul_sub_distr_r, <- N.pow_add_r, N.mul_1_l.
        replace (dimindex b - dimindex a + dimindex a) with (dimindex b) by lia.
        assert (2 ^ dimindex a <= 2 ^ dimindex b) by (apply N.pow_le_mono_r; lia).
        unfold "**"; lia. }
    rewrite testbit_add_mul_pow by exact Hw.
    destruct (N.ltb_spec i (dimindex a)).
    + rewrite <- fcp_index_testbit, wb_fcp by lia; reflexivity.
    + rewrite testbit_ones. destruct (N.ltb_spec (i - dimindex a) (dimindex b - dimindex a)); [reflexivity|lia].
  - destruct (N.ltb_spec i (dimindex a)).
    + rewrite <- fcp_index_testbit, wb_fcp by lia; reflexivity.
    + apply testbit_lt_pow with (dimindex a); [exact Hw|lia].
Qed.

Lemma wb_v2w {n : N} (l : list bool) i :
  word_bit i (v2w l : word n) = (i <? dimindex n) && testbit i l.
Proof.
  rewrite word_bit_alt. destruct (N.ltb_spec i (dimindex n)); [|reflexivity].
  unfold v2w; rewrite fcp_index_FCP by assumption; reflexivity.
Qed.

Lemma testbit_nil i : testbit i [] = false.
Proof. unfold testbit; cbn [LENGTH]. destruct (N.ltb_spec i 0); [lia|reflexivity]. Qed.

Lemma testbit_cons i b l : testbit i (b :: l) = if i =? LENGTH l then b else testbit i l.
Proof.
  unfold testbit; cbn [LENGTH].
  destruct (N.eqb_spec i (LENGTH l)) as [->|Hne].
  - destruct (N.ltb_spec (LENGTH l) (SUC (LENGTH l))); [|lia]. cbn [andb].
    replace (SUC (LENGTH l) - 1 - LENGTH l) with 0 by lia. reflexivity.
  - destruct (N.ltb_spec i (SUC (LENGTH l))), (N.ltb_spec i (LENGTH l)); try lia; cbn [andb]; try reflexivity.
    replace (N.succ (LENGTH l) - 1 - i) with (SUC (LENGTH l - 1 - i)) by lia.
    unfold EL. rewrite num_rec_SUC. reflexivity.
Qed.

Lemma wb_n2w_lit {a : N} c i : word_bit i (n2w c : word a) = (i <? dimindex a) && N.testbit c i.
Proof.
  rewrite word_bit_alt. destruct (N.ltb_spec i (dimindex a)); [|reflexivity].
  rewrite fcp_index_n2w, BIT_testbit by assumption; reflexivity.
Qed.

Lemma wb_ror {a : N} (w : word a) k i :
  word_bit i (word_ror w k) = (i <? dimindex a) && word_bit ((i + k) mod dimindex a) w.
Proof.
  rewrite !word_bit_alt. destruct (N.ltb_spec i (dimindex a)); [|reflexivity]. cbn [andb].
  rewrite word_ror_def, fcp_index_FCP by assumption.
  pose proof (@dimindex_pos a). destruct (N.ltb_spec ((i + k) mod dimindex a) (dimindex a)); [reflexivity|].
  pose proof (N.mod_lt (i + k) (dimindex a)). lia.
Qed.

Lemma wb_bfi {a b : N} h l (x : word b) (w : word a) i :
  word_bit i (bit_field_insert h l x w) =
  (i <? dimindex a) && (if (l <=? i) && (i <=? h) then word_bit (i - l) x else word_bit i w).
Proof.
  rewrite word_bit_alt. destruct (N.ltb_spec i (dimindex a)); [|reflexivity]. cbn [andb].
  unfold bit_field_insert, word_modify. rewrite fcp_index_FCP by assumption.
  destruct ((l <=? i) && (i <=? h)); [|apply wb_fcp; assumption].
  rewrite word_bit_alt. destruct (N.ltb_spec (i - l) (dimindex b)); [reflexivity|].
  apply fcp_index_high. lia.
Qed.

End Bits.

(** *** A bit-blasting tactic for concrete bit indices (Galette-only)

    [wbs] rewrites [word_bit i (op ...)] for a numeral [i] into
    [word_bit]s of the operands, evaluates the closed index arithmetic and
    comparisons that this produces, and simplifies the boolean
    connectives. *)

Ltac is_pos p := match p with 1%positive => idtac | xO ?q => is_pos q | xI ?q => is_pos q end.
Ltac is_lit n := match n with 0%N => idtac | N.pos ?p => is_pos p end.
Ltac closedN e :=
  match e with
  | 0%N => idtac
  | N.pos ?p => is_pos p
  | ?x + ?y => closedN x; closedN y
  | ?x - ?y => closedN x; closedN y
  | ?x * ?y => closedN x; closedN y
  | N.add ?x ?y => closedN x; closedN y
  | N.sub ?x ?y => closedN x; closedN y
  | N.mul ?x ?y => closedN x; closedN y
  | N.pow ?x ?y => closedN x; closedN y
  | N.succ ?x => closedN x
  | N.max ?x ?y => closedN x; closedN y
  | N.min ?x ?y => closedN x; closedN y
  | N.modulo ?x ?y => closedN x; closedN y
  | N.div ?x ?y => closedN x; closedN y
  | dimindex ?x => closedN x
  | dimword ?x => closedN x
  end.
Ltac closedB e :=
  match e with
  | true => idtac | false => idtac
  | N.ltb ?x ?y => closedN x; closedN y
  | N.leb ?x ?y => closedN x; closedN y
  | N.eqb ?x ?y => closedN x; closedN y
  | N.testbit ?x ?y => closedN x; closedN y
  end.
Ltac list_len l :=
  lazymatch l with
  | nil => constr:(0%N)
  | _ :: ?t => let n := list_len t in constr:(N.succ n)
  end.

Ltac wb1 :=
  match goal with
  | |- context [N.ltb ?x ?y] => closedB (N.ltb x y); let v := eval vm_compute in (N.ltb x y) in change (N.ltb x y) with v
  | |- context [N.leb ?x ?y] => closedB (N.leb x y); let v := eval vm_compute in (N.leb x y) in change (N.leb x y) with v
  | |- context [N.eqb ?x ?y] => closedB (N.eqb x y); let v := eval vm_compute in (N.eqb x y) in change (N.eqb x y) with v
  | |- context [N.testbit ?x ?y] => closedB (N.testbit x y); let v := eval vm_compute in (N.testbit x y) in change (N.testbit x y) with v
  | |- context [LENGTH ?l] => let n := list_len l in let v := eval vm_compute in n in change (LENGTH l) with v
  | |- context [word_bit ?i _] => tryif is_lit i then fail else idtac; closedN i; let v := eval vm_compute in i in change i with v
  | |- context [@n2w ?a ?c] => tryif is_lit c then fail else idtac; closedN c; let v := eval vm_compute in c in change c with v
  | |- context [word_bit ?i (word_and ?v ?w)] => rewrite (wb_and v w i)
  | |- context [word_bit ?i (word_or ?v ?w)] => rewrite (wb_or v w i)
  | |- context [word_bit ?i (word_xor ?v ?w)] => rewrite (wb_xor v w i)
  | |- context [word_bit ?i (word_1comp ?w)] => is_lit i; rewrite (wb_not w i)
  | |- context [word_bit ?i (word_lsl ?w ?n)] => is_lit i; closedN n; rewrite (wb_lsl w n i)
  | |- context [word_bit ?i (word_lsr ?w ?n)] => is_lit i; closedN n; rewrite (wb_lsr w n i)
  | |- context [word_bit ?i (word_asr ?w ?n)] => is_lit i; closedN n; rewrite (wb_asr w n i)
  | |- context [word_bit ?i (@w2w ?a ?b ?w)] => is_lit i; rewrite (@wb_w2w a b w i)
  | |- context [word_bit ?i (@word_extract ?a ?b ?h ?l ?w)] => is_lit i; closedN h; closedN l; rewrite (@wb_extract a b w h l i)
  | |- context [word_bit ?i (@word_concat ?a ?b ?c ?v ?w)] => is_lit i; rewrite (@wb_concat a b c v w i) by (vm_compute; reflexivity)
  | |- context [word_bit ?i (@sw2sw ?a ?b ?w)] => is_lit i; rewrite (@wb_sw2sw a b w i) by (vm_compute; discriminate)
  | |- context [word_bit ?i (@v2w ?n ?l)] => is_lit i; rewrite (@wb_v2w n l i)
  | |- context [testbit ?i (?b :: ?l)] => is_lit i; rewrite (testbit_cons i b l)
  | |- context [testbit ?i []] => rewrite (testbit_nil i)
  | |- context [word_bit ?i (@n2w ?a ?c)] => is_lit i; closedN c; rewrite (@wb_n2w_lit a c i)
  | |- context [word_bit ?i (@word_ror ?a ?w ?k)] => is_lit i; closedN k; rewrite (@wb_ror a w k i)
  | |- context [word_bit ?i (@bit_field_insert ?a ?b ?h ?l ?x ?w)] => is_lit i; closedN h; closedN l;
      rewrite (@wb_bfi a b h l x w i)
  | |- context [@word_bit ?a ?i ?w] => is_lit i; closedN a;
      let c := eval vm_compute in (dimindex a <=? i) in
      lazymatch c with true => rewrite (@wb_high a w i) by (apply N.leb_le; reflexivity) end
  | |- context [word_bit ?i (@word_add ?a ?v ?w)] => fail
  end; cbn [andb orb negb xorb].

Ltac wbs := repeat wb1; rewrite ?Bool.andb_false_r, ?Bool.andb_true_r, ?Bool.orb_false_r, ?Bool.xorb_false_r, ?Bool.xorb_false_l.

Lemma lt_succ_cases i m : i < N.succ m -> i = m \/ i < m.
Proof. lia. Qed.

(** [idx_cases H tac]: [H : i < n] with [n] a numeral; runs [tac] on each
    goal [i := k] for the numerals [k < n]. *)
Ltac idx_cases H tac :=
  lazymatch type of H with
  | ?i < 0 => exfalso; apply (N.nlt_0_r i H)
  | ?i < ?n =>
      let m := eval vm_compute in (n - 1) in
      let H' := fresh in
      destruct (lt_succ_cases i m H) as [->|H']; [clear H; tac|clear H; idx_cases H' tac]
  end.

(** [wblast]: a word equation by bit extensionality and case analysis on
    the (concrete) bit index. *)
Ltac wblast :=
  apply word_bit_ext; let i := fresh "i" in let Hi := fresh "Hi" in intros i Hi;
  rewrite !wb_fcp by exact Hi;
  let d := lazymatch type of Hi with _ < ?d => d end in
  let v := eval vm_compute in d in change d with v in Hi;
  idx_cases Hi ltac:(wbs; try reflexivity).

(** ** Decisions and word arithmetic (Galette-only) *)

Lemma bdf (P : Prop) `{Decision P} : ~ P -> bool_decide P = false.
Proof. intros Hn. apply Bool.not_true_iff_false. rewrite bool_decide_spec. exact Hn. Qed.

Lemma bdt (P : Prop) `{Decision P} : P -> bool_decide P = true.
Proof. intros Hp. apply bool_decide_spec. exact Hp. Qed.

Lemma add_n2w_0 {a : N} (w : word a) : word_add w (n2w 0) = w.
Proof. apply (proj1 lemmas.WORD_ADD_0). Qed.

Lemma add_n2w_add {a : N} (w : word a) p q : word_add (word_add w (n2w p)) (n2w q) = word_add w (n2w (p + q)).
Proof. rewrite <- lemmas.WORD_ADD_ASSOC, lemmas.word_add_n2w. reflexivity. Qed.

Lemma bd_iff (P Q : Prop) `{Decision P} `{Decision Q} : (P <-> Q) -> bool_decide P = bool_decide Q.
Proof.
  intros Hi. destruct (bool_decide Q) eqn:E.
  - apply bdt, Hi. apply bool_decide_spec in E. exact E.
  - apply bdf. intros HP. apply Hi, (bdt Q) in HP. congruence.
Qed.

Lemma bdf' (P : Prop) (d : Decision P) : ~ P -> @bool_decide P d = false.
Proof. intros Hn. apply Bool.not_true_iff_false. rewrite bool_decide_spec. exact Hn. Qed.

Lemma bdt' (P : Prop) (d : Decision P) : P -> @bool_decide P d = true.
Proof. intros Hp. apply bool_decide_spec. exact Hp. Qed.

Lemma bd_Zeq (x y : Z) : bool_decide (x = y) = Z.eqb x y.
Proof. destruct (Z.eqb_spec x y); [apply bdt|apply bdf]; assumption. Qed.

Lemma word_le_w2i {a : N} (x y : word a) : word_le x y = true <-> (w2i x <= w2i y)%Z.
Proof. rewrite word_le_Z. apply Z.leb_le. Qed.

Lemma sw2sw_w2w_id {a b : N} (c : word a) :
  dimindex b <= dimindex a -> (INT_MIN b <= w2i c <= INT_MAX b)%Z ->
  (sw2sw (w2w c : word b) : word a) = c.
Proof.
  intros Hd Hr. replace (w2w c : word b) with (w2w (i2w (w2i c) : word a) : word b) by (rewrite i2w_w2i; reflexivity).
  rewrite (w2w_i2w (a := b) (b := a)) by exact Hd.
  rewrite sw2sw_i2w by (split; [lia|split; [lia|exact Hd]]). apply i2w_w2i.
Qed.

Lemma range_true (x y a : word64) : (word_le x a && word_le a y)%bool = true -> (w2i x <= w2i a <= w2i y)%Z.
Proof. rewrite Bool.andb_true_iff, !word_le_w2i. tauto. Qed.

Lemma range_false (x y a : word64) : (word_le x a && word_le a y)%bool = false -> (w2i a < w2i x \/ w2i y < w2i a)%Z.
Proof.
  intros H. destruct (word_le x a) eqn:E1, (word_le a y) eqn:E2; try discriminate.
  - right. rewrite word_le_Z in E2. apply Z.leb_gt in E2. lia.
  - left. rewrite word_le_Z in E1. apply Z.leb_gt in E1. lia.
  - left. rewrite word_le_Z in E1. apply Z.leb_gt in E1. lia.
Qed.

(** ** Little-endian loads and stores as functions of the memory (Galette-only) *)

Definition aload (n : N) (m : word64 -> word8) : word64 -> word64 :=
  num_rec (fun _ => n2w 0)
    (fun _ r a => word_or (word_lsl (r (word_add a (n2w 1))) 8) (w2w (m a))) n.

Definition astore (n : N) : word64 -> word64 -> (word64 -> word8) -> word64 -> word8 :=
  num_rec (fun _ _ m => m)
    (fun _ r a d m => UPDATE a (w2w d) (r (word_add a (n2w 1)) (word_lsr d 8) m)) n.

Lemma aload_SUC n m a :
  aload (SUC n) m a = word_or (word_lsl (aload n m (word_add a (n2w 1))) 8) (w2w (m a)).
Proof. unfold aload; rewrite num_rec_SUC; reflexivity. Qed.

Lemma aload_bit n m a j : n <= 8 ->
  word_bit j (aload n m a) = (j <? 8 * n) && word_bit (j mod 8) (m (word_add a (n2w (j / 8)))).
Proof.
  revert a j; induction n as [|n IH] using N.peano_ind; intros a j Hn.
  - unfold aload; rewrite num_rec_0, wb_n2w_lit, N.bits_0, Bool.andb_false_r.
    destruct (N.ltb_spec j (8 * 0)); [lia|reflexivity].
  - rewrite aload_SUC, wb_or, wb_lsl, wb_w2w, IH by lia.
    change (dimindex 64) with 64. change (dimindex 8) with 8.
    destruct (N.ltb_spec j 8) as [H8|H8].
    + destruct (N.leb_spec 8 j); [lia|]. destruct (N.ltb_spec j 64); [|lia].
      destruct (N.ltb_spec j (8 * N.succ n)); [|lia]. cbn [andb orb].
      rewrite N.mod_small, N.div_small, add_n2w_0 by lia. reflexivity.
    + destruct (N.leb_spec 8 j); [|lia].
      rewrite (wb_high (m a) j) by (change (dimindex 8) with 8; lia).
      destruct (N.ltb_spec j 64) as [H64|H64]; cbn [andb orb]; rewrite ?Bool.andb_false_r, ?Bool.orb_false_r.
      * replace ((j - 8) mod 8) with (j mod 8).
        2:{ replace j with ((j - 8) + 1 * 8) at 1 by lia. rewrite N.Div0.mod_add. reflexivity. }
        rewrite add_n2w_add.
        replace (1 + (j - 8) / 8) with (j / 8).
        2:{ replace j with ((j - 8) + 1 * 8) at 1 by lia. rewrite N.div_add by lia. lia. }
        destruct (N.ltb_spec (j - 8) (8 * n)), (N.ltb_spec j (8 * N.succ n)); try lia; reflexivity.
      * destruct (N.ltb_spec j (8 * N.succ n)); [lia|reflexivity].
Qed.

Lemma n2w_sub_add (x a : word64) : word_add a (n2w (w2n (word_sub x a))) = x.
Proof. rewrite n2w_w2n. rewrite lemmas.WORD_ADD_COMM. apply lemmas.WORD_SUB_ADD. Qed.

Lemma add_n2w_eq (a x : word64) i : i < 2 ^ 64 -> (word_add a (n2w i) = x <-> w2n (word_sub x a) = i).
Proof.
  intros Hi. split.
  - intros <-. rewrite lemmas.WORD_ADD_SUB2, w2n_n2w. apply N.mod_small. exact Hi.
  - intros <-. apply n2w_sub_add.
Qed.

Lemma astore_SUC n a d m :
  astore (SUC n) a d m = UPDATE a (w2w d) (astore n (word_add a (n2w 1)) (word_lsr d 8) m).
Proof. unfold astore; rewrite num_rec_SUC; reflexivity. Qed.

Lemma rmw_facts n : forall (ad : word64) s, s.(be) = false ->
  fst (read_mem_word ad n s) = aload n s.(mem) ad /\
  (snd (read_mem_word ad n s)).(regs) = s.(regs) /\ (snd (read_mem_word ad n s)).(mem) = s.(mem) /\
  (snd (read_mem_word ad n s)).(mem_domain) = s.(mem_domain) /\
  ((snd (read_mem_word ad n s)).(failed) = false ->
   s.(failed) = false /\ forall k, k < n -> s.(mem_domain) (word_add ad (n2w k))).
Proof.
  induction n as [|n IH] using N.peano_ind; intros ad s Hbe.
  - cbn. split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [reflexivity|]]]].
    intros Hf0; split; [exact Hf0|intros; lia].
  - rewrite (proj2 (read_mem_word_def ad n s)). rewrite Hbe.
    destruct (IH (word_add ad (n2w 1)) s Hbe) as (H1 & H2 & H3 & H4 & H5).
    destruct (read_mem_word (word_add ad (n2w 1)) n s) as [w s1] eqn:E. cbn [fst snd] in *.
    cbn [assert set_failed regs mem mem_domain failed]. unfold read_mem. rewrite aload_SUC, H1, H3.
    split; [reflexivity|split; [exact H2|split; [reflexivity|split; [exact H4|]]]].
    intros Hf. apply Bool.orb_false_iff in Hf as [Hd Hf]. apply H5 in Hf as [Hf Hk].
    split; [exact Hf|]. intros k Hk'.
    destruct (N.eq_dec k 0) as [->|Hk0].
    + rewrite add_n2w_0. destruct (classical_dec _) as [Hin|]; [rewrite <- H4; exact Hin|discriminate Hd].
    + replace k with (1 + (k - 1)) by lia. rewrite <- add_n2w_add. apply Hk. lia.
Qed.

Lemma wmw_facts n : forall (ad : word64) w s, s.(be) = false ->
  (write_mem_word ad n w s).(mem) = astore n ad w s.(mem) /\
  (write_mem_word ad n w s).(regs) = s.(regs) /\ (write_mem_word ad n w s).(mem_domain) = s.(mem_domain) /\
  ((write_mem_word ad n w s).(failed) = false ->
   s.(failed) = false /\ forall k, k < n -> s.(mem_domain) (word_add ad (n2w k))).
Proof.
  induction n as [|n IH] using N.peano_ind; intros ad w s Hbe.
  - cbn. split; [reflexivity|split; [reflexivity|split; [reflexivity|]]].
    intros Hf0; split; [exact Hf0|intros; lia].
  - rewrite (proj2 (write_mem_word_def ad n w s)). rewrite Hbe. cbv zeta.
    destruct (IH (word_add ad (n2w 1)) (word_lsr w 8) s Hbe) as (H1 & H2 & H3 & H4).
    cbn [assert set_failed upd_mem set_mem regs mem mem_domain failed].
    rewrite H1, astore_SUC. split; [reflexivity|split; [exact H2|split; [exact H3|]]].
    intros Hf. apply Bool.orb_false_iff in Hf as [Hd Hf]. apply H4 in Hf as [Hf Hk].
    split; [exact Hf|]. intros k Hk'.
    destruct (N.eq_dec k 0) as [->|Hk0].
    + rewrite add_n2w_0. destruct (classical_dec _) as [Hin|]; [rewrite <- H3; exact Hin|discriminate Hd].
    + replace k with (1 + (k - 1)) by lia. rewrite <- add_n2w_add. apply Hk. lia.
Qed.

Lemma load_facts n r1 r2 w pc' s1 s2 :
  s1.(be) = false -> upd_pc pc' (mem_load n r1 (Addr r2 w) s1) = s2 -> s2.(failed) = false ->
  s2.(pc) = pc' /\ s2.(mem) = s1.(mem) /\
  s2.(regs) = UPDATE r1 (aload n s1.(mem) (word_add (s1.(regs) r2) w)) s1.(regs) /\
  aligned (LOG2 n) (word_add (s1.(regs) r2) w) = true /\
  (forall k, k < n -> s1.(mem_domain) (word_add (word_add (s1.(regs) r2) w) (n2w k))).
Proof.
  intros Hbe <- Hf. unfold mem_load, addr, read_reg in *. cbv zeta in *. rewrite Hbe in *.
  pose proof (rmw_facts n (word_add (regs s1 r2) w) s1 Hbe) as (R1 & R2 & R3 & R4 & R5).
  destruct (read_mem_word (word_add (regs s1 r2) w) n s1) as [v s'] eqn:E. cbn [fst snd] in *.
  cbn [upd_pc set_pc assert set_failed upd_reg set_regs failed regs mem pc mem_domain] in Hf |- *.
  apply Bool.orb_false_iff in Hf as [Hal Hf]. apply Bool.negb_false_iff in Hal.
  apply R5 in Hf as [_ Hdom]. subst v. rewrite R2, R3.
  split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [exact Hal|exact Hdom]]]].
Qed.

Lemma store_facts n r1 r2 w pc' s1 s2 :
  s1.(be) = false -> upd_pc pc' (mem_store n r1 (Addr r2 w) s1) = s2 -> s2.(failed) = false ->
  s2.(pc) = pc' /\ s2.(mem) = astore n (word_add (s1.(regs) r2) w) (s1.(regs) r1) s1.(mem) /\
  s2.(regs) = s1.(regs) /\
  aligned (LOG2 n) (word_add (s1.(regs) r2) w) = true /\
  (forall k, k < n -> s1.(mem_domain) (word_add (word_add (s1.(regs) r2) w) (n2w k))).
Proof.
  intros Hbe <- Hf. unfold mem_store, addr, read_reg in *. cbv zeta in *. rewrite Hbe in *.
  pose proof (wmw_facts n (word_add (regs s1 r2) w) (regs s1 r1) s1 Hbe) as (W1 & W2 & W3 & W4).
  cbn [upd_pc set_pc assert set_failed failed regs mem pc mem_domain] in Hf |- *.
  apply Bool.orb_false_iff in Hf as [Hal Hf]. apply Bool.negb_false_iff in Hal.
  apply W4 in Hf as [_ Hdom].
  split; [reflexivity|split; [exact W1|split; [exact W2|split; [exact Hal|exact Hdom]]]].
Qed.

(** ** Further shared facts *)

Lemma LENGTH_app {A} (l1 l2 : list A) : LENGTH (l1 ++ l2) = LENGTH l1 + LENGTH l2.
Proof. induction l1 as [|x l1 IH]; cbn [app LENGTH]; [lia|rewrite IH; lia]. Qed.

Lemma msb_w2i (w : word64) : word_msb w = (w2i w <? 0)%Z.
Proof.
  rewrite w2i_msb_eq. pose proof (w2n_lt w). change (dimword 64) with (2 ^ 64) in *.
  destruct (word_msb w); symmetry; [apply Z.ltb_lt|apply Z.ltb_ge]; cbn in *; lia.
Qed.

Lemma lt_flags (x y : word64) :
  negb (bool_decide (word_msb (word_sub x y) = negb (bool_decide (w2i (word_sub x y) = (w2i x - w2i y)%Z)))) = word_lt x y.
Proof.
  rewrite word_lt_Z. pose proof (sub_overflow x y) as Ho. rewrite !msb_w2i in *.
  pose proof (w2i_bounds x); pose proof (w2i_bounds y); pose proof (w2i_bounds (word_sub x y)).
  change (INT_MIN 64) with (-9223372036854775808)%Z in *. change (INT_MAX 64) with 9223372036854775807%Z in *.
  destruct (bool_decide (w2i (word_sub x y) = (w2i x - w2i y)%Z)) eqn:E.
  - apply bool_decide_spec in E. rewrite E. cbn [negb].
    destruct (Z.ltb_spec (w2i x - w2i y) 0), (Z.ltb_spec (w2i x) (w2i y)); try lia; reflexivity.
  - apply Bool.not_true_iff_false in E. rewrite bool_decide_spec in E. apply Ho in E as [E1 E2]. cbn [negb].
    destruct (Z.ltb_spec (w2i x) 0), (Z.ltb_spec (w2i y) 0), (Z.ltb_spec (w2i (word_sub x y)) 0),
      (Z.ltb_spec (w2i x) (w2i y)); try congruence; try lia; reflexivity.
Qed.

Lemma nbd_true (P : Prop) `{Decision P} : negb (bool_decide P) = true -> ~ P.
Proof. intros H1 H2. apply (proj2 (bool_decide_spec P)) in H2. rewrite H2 in H1. discriminate. Qed.

(** ** The ASM side of loads and stores *)

Lemma sub_add1 (x a : word64) : x <> a -> w2n (word_sub x (word_add a (n2w 1))) = w2n (word_sub x a) - 1 /\ w2n (word_sub x a) <> 0.
Proof.
  intros Hne. assert (H0 : w2n (word_sub x a) <> 0).
  { intros E. apply lemmas.w2n_eq_0 in E. apply Hne. rewrite lemmas.WORD_EQ_SUB_ZERO in E. exact E. }
  split; [|exact H0].
  rewrite lemmas.WORD_SUB_PLUS, lemmas.word_sub_w2n.
  - rewrite w2n_n2w. reflexivity.
  - apply lemmas.WORD_LS. change (w2n (n2w 1 : word64)) with 1. lia.
Qed.

Lemma lsr_0 {a : N} (w : word a) : word_lsr w 0 = w.
Proof.
  apply word_bit_ext; intros i Hi. rewrite !wb_fcp by exact Hi. rewrite wb_lsr, N.add_0_r.
  destruct (N.ltb_spec i (dimindex a)); [reflexivity|lia].
Qed.

Lemma astore_char k : forall a d m x, k <= 8 ->
  astore k a d m x = if w2n (word_sub x a) <? k then w2w (word_lsr d (8 * w2n (word_sub x a))) else m x.
Proof.
  induction k as [|k IH] using N.peano_ind; intros a d m x Hk.
  - destruct (N.ltb_spec (w2n (word_sub x a)) 0); [lia|reflexivity].
  - rewrite astore_SUC. unfold UPDATE. destruct (decide (a = x)) as [<-|Hne].
    + rewrite lemmas.WORD_SUB_REFL, w2n_n2w, N.Div0.mod_0_l. rewrite N.mul_0_r, lsr_0. destruct (N.ltb_spec 0 (N.succ k)); [reflexivity|lia].
    + rewrite IH by lia. destruct (sub_add1 x a (not_eq_sym Hne)) as [E1 E2]. rewrite E1.
      rewrite lemmas.LSR_ADD.
      destruct (N.ltb_spec (w2n (word_sub x a) - 1) k), (N.ltb_spec (w2n (word_sub x a)) (N.succ k)); try lia; [|reflexivity].
      do 2 f_equal. lia.
Qed.

Lemma aload_cong dom n m m' p :
  (forall k, k < n -> dom (word_add p (n2w k))) -> (forall a, dom a -> m a = m' a) ->
  aload n m p = aload n m' p.
Proof.
  revert p; induction n as [|n IH] using N.peano_ind; intros p Hd Hm; [reflexivity|].
  rewrite !aload_SUC. f_equal.
  - f_equal. apply IH; [|exact Hm]. intros k Hk. rewrite add_n2w_add. apply Hd. lia.
  - f_equal. apply Hm. rewrite <- (add_n2w_0 p). apply Hd. lia.
Qed.

Lemma astore_cong dom n p d m m' x : (forall a, dom a -> m a = m' a) -> dom x ->
  astore n p d m x = astore n p d m' x.
Proof.
  revert p d; induction n as [|n IH] using N.peano_ind; intros p d Hm Hx; [apply Hm, Hx|].
  rewrite !astore_SUC. unfold UPDATE. destruct (decide (p = x)); [reflexivity|]. apply IH; assumption.
Qed.

Lemma astore_out dom n p d m x : (forall k, k < n -> dom (word_add p (n2w k))) -> ~ dom x ->
  astore n p d m x = m x.
Proof.
  revert p d; induction n as [|n IH] using N.peano_ind; intros p d Hd Hx; [reflexivity|].
  rewrite !astore_SUC. unfold UPDATE. destruct (decide (p = x)) as [<-|].
  - exfalso. apply Hx. rewrite <- (add_n2w_0 p). apply Hd. lia.
  - apply IH; [|exact Hx]. intros k Hk. rewrite add_n2w_add. apply Hd. lia.
Qed.

Definition msize (m : memop) : N :=
  match m with Load | Store => 8 | Load32 | Store32 => 4 | Load16 | Store16 => 2 | Load8 | Store8 => 1 end.

Definition mshift (m : memop) : N :=
  match m with Load | Store => 3 | Load32 | Store32 => 2 | Load16 | Store16 => 1 | Load8 | Store8 => 0 end.

Lemma log2_msize m : LOG2 (msize m) = mshift m.
Proof. destruct m; reflexivity. Qed.

Lemma asm_Load r1 a pc' (s : asm_state 64) : asmSem.asm (Inst (asm.Mem asm.Load r1 a)) pc' s = upd_pc pc' (mem_load 8 r1 a s).
Proof. reflexivity. Qed.

Lemma asm_Load8 r1 a pc' (s : asm_state 64) : asmSem.asm (Inst (asm.Mem Load8 r1 a)) pc' s = upd_pc pc' (mem_load 1 r1 a s).
Proof. reflexivity. Qed.

Lemma asm_Load16 r1 a pc' (s : asm_state 64) : asmSem.asm (Inst (asm.Mem Load16 r1 a)) pc' s = upd_pc pc' (mem_load 2 r1 a s).
Proof. reflexivity. Qed.

Lemma asm_Load32 r1 a pc' (s : asm_state 64) : asmSem.asm (Inst (asm.Mem Load32 r1 a)) pc' s = upd_pc pc' (mem_load 4 r1 a s).
Proof. reflexivity. Qed.

Lemma asm_Store r1 a pc' (s : asm_state 64) : asmSem.asm (Inst (asm.Mem asm.Store r1 a)) pc' s = upd_pc pc' (mem_store 8 r1 a s).
Proof. reflexivity. Qed.

Lemma asm_Store8 r1 a pc' (s : asm_state 64) : asmSem.asm (Inst (asm.Mem Store8 r1 a)) pc' s = upd_pc pc' (mem_store 1 r1 a s).
Proof. reflexivity. Qed.

Lemma asm_Store16 r1 a pc' (s : asm_state 64) : asmSem.asm (Inst (asm.Mem Store16 r1 a)) pc' s = upd_pc pc' (mem_store 2 r1 a s).
Proof. reflexivity. Qed.

Lemma asm_Store32 r1 a pc' (s : asm_state 64) : asmSem.asm (Inst (asm.Mem Store32 r1 a)) pc' s = upd_pc pc' (mem_store 4 r1 a s).
Proof. reflexivity. Qed.

Lemma mem_facts m r1 r2 w pc' s1 s2 : be s1 = false -> asmSem.asm (Inst (asm.Mem m r1 (Addr r2 w))) pc' s1 = s2 ->
  failed s2 = false ->
  s2.(pc) = pc' /\ aligned (mshift m) (word_add (s1.(regs) r2) w) = true /\
  (forall k, k < msize m -> s1.(mem_domain) (word_add (word_add (s1.(regs) r2) w) (n2w k))) /\
  (if is_load m then s2.(mem) = s1.(mem) /\ s2.(regs) = UPDATE r1 (aload (msize m) s1.(mem) (word_add (s1.(regs) r2) w)) s1.(regs)
   else s2.(mem) = astore (msize m) (word_add (s1.(regs) r2) w) (s1.(regs) r1) s1.(mem) /\ s2.(regs) = s1.(regs)).
Proof.
  intros Hbe Hasm Hf. rewrite <- (log2_msize m).
  destruct m;
    first [ rewrite asm_Load in Hasm | rewrite asm_Load8 in Hasm | rewrite asm_Load16 in Hasm | rewrite asm_Load32 in Hasm
          | rewrite asm_Store in Hasm | rewrite asm_Store8 in Hasm | rewrite asm_Store16 in Hasm | rewrite asm_Store32 in Hasm ];
    cbn [is_load msize];
    lazymatch type of Hasm with
    | upd_pc _ (mem_load _ _ _ _) = _ => destruct (load_facts _ _ _ _ _ _ _ Hbe Hasm Hf) as (F1 & F2 & F3 & F4 & F5)
    | upd_pc _ (mem_store _ _ _ _) = _ => destruct (store_facts _ _ _ _ _ _ _ Hbe Hasm Hf) as (F1 & F2 & F3 & F4 & F5)
    end;
    exact (conj F1 (conj F4 (conj F5 (conj F2 F3)))).
Qed.
