(** * Compiled Pancake programs do not use the bitmaps and the buffers

    Galette-only (no HOL original in the reference checkout).  The stackLang
    code of a Pancake program satisfies [no_bitmaps_code]
    ([pan_to_stack_no_bitmaps_code]): it uses neither the bitmaps nor the
    code and data buffers, and never mentions the code address of the stub
    for [StoreConsts], the only code that reads the bitmaps.

    The proof follows the compiler.  crepLang calls only functions that have
    a label, and labels start at [first_name], above the stub; the passes of
    loopLang and wordLang keep this ([loop_nb], [word_nb]). *)
From Galette Require Import Base Classical.
From Galette.HOL.src.num.theories Require Import arithmetic.
From Galette.HOL.src.list.src Require Import list rich_list.
From Galette.HOL.src.list.src.list Require Import extra.
From Galette.HOL.src.coretypes Require Import option pair.
From Galette.HOL.src.combin Require combin.
From Galette.HOL.src.n_bit Require Import words.
From Galette.HOL.src.finite_maps Require Import sptree alist.
From Galette.HOL.src.finite_maps Require finite_map.
Import -(notations) finite_map.
From Galette.cakeml.basis.pure Require Import mlstring.
From Galette.cakeml.misc Require Import misc.
From Galette.cakeml.compiler.encoders.asm Require Import asm.
From Galette.cakeml.compiler.backend Require Import backend_common stackLang.
From Galette.cakeml.compiler.backend Require wordLang word_to_word word_to_stack stack_rawcall
  stack_alloc data_to_word.
From Galette.cakeml.compiler.backend.semantics Require wordConvs stackProps.
From Galette.cakeml.compiler.backend.proofs Require Import stack_no_bitmapsProof word_no_bitmapsProof.
From Galette.cakeml.compiler.backend.proofs Require stack_rawcallProof stack_allocProof.
From Galette.cakeml.compiler.backend.proofs.word_to_stackProof Require syntax.
From Galette.cakeml.pancake Require crepLang loopLang crep_arith loop_call loop_live crep_to_loop
  loop_to_word pan_to_word panLang.
From Galette.cakeml.pancake.semantics Require crepProps loopProps.
From Galette.cakeml.pancake.proofs Require crep_to_loopProof.
Open Scope N_scope.

(** ** crepLang to loopLang *)

Section Loop.
Context {a : N}.
Variable stub : N.

Definition loop_nb (p : loopLang.prog a) : Prop :=
  match p with
  | loopLang.Call _ dest _ _ => dest <> SOME stub
  | loopLang.LocValue _ l => l <> stub
  | _ => True
  end.

Abbreviation nb := (loopProps.every_prog loop_nb).

Ltac simp := cbn [FST fst SND snd loopProps.every_prog loop_nb] in *.

Lemma nb_nested_seq (ps : list (loopLang.prog a)) : Forall nb ps -> nb (loopLang.nested_seq ps).
Proof. induction 1; cbn [loopLang.nested_seq]; simp; auto. Qed.

Lemma nb_MAPi les : forall i tmp,
  Forall nb (crep_to_loop.MAPi_from i (fun n => loopLang.Assign (tmp + n)) les).
Proof. induction les as [|e les IH]; intros i tmp; cbn; constructor; [exact Logic.I|apply IH]. Qed.

Lemma nb_MAP2 : forall (xs : list N) (les : list (loopLang.exp a)),
  Forall nb (MAP2 loopLang.Assign xs les).
Proof. induction xs as [|x xs IH]; intros [|e les]; cbn; constructor; [exact Logic.I|apply IH]. Qed.

Lemma nb_exps ctxt : forall es : list (crepLang.exp a),
  Forall (fun e => forall n ns, Forall nb (FST (crep_to_loop.compile_exp ctxt n ns e))) es ->
  forall n ns, Forall nb (FST (crep_to_loop.compile_exps ctxt n ns es)).
Proof.
  induction es as [|e es IH]; intros HI n ns; cbn [crep_to_loop.compile_exps]; [constructor|].
  inversion HI as [|? ? He HI']; subst. specialize (He n ns).
  destruct (crep_to_loop.compile_exp ctxt n ns e) as [p [le [tmp l]]].
  specialize (IH HI' tmp l).
  destruct (crep_to_loop.compile_exps ctxt tmp l es) as [p1 [les [tmp' l']]].
  cbn [FST fst] in *. apply Forall_app; split; assumption.
Qed.

Ltac nb_list :=
  repeat first [ assumption | apply nb_MAPi | apply nb_MAP2 | apply Forall_app; split
               | apply Forall_cons | apply Forall_nil | progress simp | exact Logic.I | split ].

Lemma nb_exp ctxt : forall (e : crepLang.exp a) n ns,
  Forall nb (FST (crep_to_loop.compile_exp ctxt n ns e)).
Proof.
  intros e; induction e as [w|v0|e IH|e IH|e IH|g|op es IH|op es IH|cm e1 e2 IH1 IH2|sh e1 e2 IH1 IH2| |]
    using crepProps.cexp_nested_ind; intros n ns; cbn [crep_to_loop.compile_exp]; try (constructor; fail).
  1-3: specialize (IH n ns); destruct (crep_to_loop.compile_exp ctxt n ns e) as [p [le [tmp l]]]; simp; nb_list.
  - rewrite crep_to_loop.compile_exps_nested. pose proof (nb_exps ctxt es IH n ns) as Hp.
    destruct (crep_to_loop.compile_exps ctxt n ns es) as [p [les [tmp l]]]; exact Hp.
  - rewrite crep_to_loop.compile_exps_nested. pose proof (nb_exps ctxt es IH n ns) as Hp.
    destruct (crep_to_loop.compile_exps ctxt n ns es) as [p [les [tmp l]]]. simp.
    destruct op; unfold crep_to_loop.compile_crepop.
    destruct (decide _); cbn [FST fst]; nb_list.
  - specialize (IH1 n ns). destruct (crep_to_loop.compile_exp ctxt n ns e1) as [p [le [tmp l]]].
    specialize (IH2 tmp l). destruct (crep_to_loop.compile_exp ctxt tmp l e2) as [p' [le' [tmp' l']]].
    simp. unfold crep_to_loop.prog_if. nb_list.
  - specialize (IH1 n ns). destruct (crep_to_loop.compile_exp ctxt n ns e1) as [p [le [tmp l]]].
    specialize (IH2 tmp l). destruct (crep_to_loop.compile_exp ctxt tmp l e2) as [p' [le' [tmp' l']]].
    simp. nb_list.
Qed.

Lemma nb_all_exps ctxt (es : list (crepLang.exp a)) n ns :
  Forall nb (FST (crep_to_loop.compile_exps ctxt n ns es)).
Proof. apply nb_exps, Forall_forall; intros e _; apply nb_exp. Qed.

Ltac get_exps :=
  repeat match goal with
  | |- context [crep_to_loop.compile_exp ?c ?n ?l ?e] =>
      let H := fresh "He" in pose proof (nb_exp c e n l) as H;
      destruct (crep_to_loop.compile_exp c n l e) as [? [? [? ?]]]; cbn [FST fst] in H
  | |- context [crep_to_loop.compile_exps ?c ?n ?l ?e] =>
      let H := fresh "He" in pose proof (nb_all_exps c e n l) as H;
      destruct (crep_to_loop.compile_exps c n l e) as [? [? [? ?]]]; cbn [FST fst] in H
  end.

Lemma nb_compile : forall (body : crepLang.prog a) ctxt ns,
  (forall f, crep_to_loop.find_lab ctxt f <> stub) -> nb (crep_to_loop.compile ctxt ns body).
Proof.
  induction body as [|v e p IH|v e|l op r|e1 e2|e1 e2|e1 e2|g e|p q IHp IHq|e p q IHp IHq|e p IH
                    |n|n|o f es Hc|f p1 l1 p2 l2|w|es|op v e|]
    using crepProps.cprog_nested_ind;
    intros ctxt ns HL; cbn [crep_to_loop.compile]; get_exps; simp; try exact Logic.I.
  - split; [exact Logic.I|]. split; [apply nb_nested_seq; assumption|]. split; [exact Logic.I|].
    split; [exact Logic.I|]. apply IH; exact HL.
  - destruct (FLOOKUP _ _); [apply nb_nested_seq; nb_list|exact Logic.I].
  - destruct (OPT_MMAP _ _); [|exact Logic.I]. destruct (OPT_MMAP _ _); exact Logic.I.
  - apply nb_nested_seq; nb_list.
  - apply nb_nested_seq; nb_list.
  - apply nb_nested_seq; nb_list.
  - apply nb_nested_seq; nb_list.
  - auto.
  - apply nb_nested_seq; nb_list; auto.
  - split; [exact Logic.I|]. apply nb_nested_seq; nb_list; auto.
  - match goal with |- context [let '(rt1, rt2) := ?m in _] => destruct m as [rt1 rt2] eqn:Ert end.
    apply nb_nested_seq, Forall_app. split; [assumption|].
    apply Forall_app. split; [apply nb_MAP2|]. constructor; [|constructor]. simp.
    split; [intros E; injection E; apply HL|].
    destruct o as [[rts hdl]|]; [|injection Ert as <- <-; exact Logic.I].
    injection Ert as <- <-. cbv zeta. split; [|exact Logic.I].
    destruct hdl as [[eid ep]|]; simp; [|exact Logic.I].
    repeat (split; [exact Logic.I|]). exact (Hc rts eid ep eq_refl ctxt ns HL).
  - repeat (destruct (FLOOKUP _ _); [|exact Logic.I]); exact Logic.I.
  - auto.
  - apply nb_nested_seq; nb_list.
  - destruct (FLOOKUP _ _); [apply nb_nested_seq; nb_list|exact Logic.I].
Qed.

(** *** The loopLang passes *)

Definition map_nb (l : num_map N) : Prop := forall n m, lookup n l = SOME m -> m <> stub.

Lemma map_nb_LN : map_nb LN.
Proof. intros n m H; discriminate H. Qed.
Lemma map_nb_delete n l : map_nb l -> map_nb (delete n l).
Proof. intros H k m E; rewrite lookup_delete in E; destruct (decide _) in E; [discriminate|exact (H _ _ E)]. Qed.
Lemma map_nb_insert n x l : map_nb l -> x <> stub -> map_nb (insert n x l).
Proof. intros H Hx k m E; rewrite lookup_insert in E; destruct (decide _) in E; [congruence|exact (H _ _ E)]. Qed.
Lemma map_nb_list_delete ks : forall l, map_nb l -> map_nb (list_delete ks l).
Proof. induction ks as [|k ks IH]; intros l H; cbn [list_delete]; auto using map_nb_delete. Qed.

Ltac map_split :=
  repeat match goal with
  | |- map_nb (match ?x with _ => _ end) =>
      lazymatch x with context [match _ with _ => _ end] => fail | _ => destruct x eqn:? end
  end;
  repeat first [ exact map_nb_LN | assumption | apply map_nb_delete | apply map_nb_list_delete
               | apply map_nb_insert ];
  try match goal with Hl : map_nb ?l, E : lookup _ ?l = SOME _ |- _ <> stub => exact (Hl _ _ E) end.

Lemma nb_call : forall (prog : loopLang.prog a) l,
  nb prog -> map_nb l -> nb (FST (loop_call.comp l prog)) /\ map_nb (SND (loop_call.comp l prog)).
Proof.
  induction prog using loopProps.prog_nested_ind; intros l0 Hp Hl; cbn [loop_call.comp];
    try (simp; split; [exact Hp|map_split]; fail).
  - destruct e; (split; [exact Logic.I|]); simp; map_split.
  - simp. destruct Hp as (_ & H1 & H2). specialize (IHprog1 l0 H1 Hl).
    destruct (loop_call.comp l0 prog1) as [np nl]. simp. specialize (IHprog2 nl H2 (proj2 IHprog1)).
    destruct (loop_call.comp nl prog2) as [nq nl']. simp. pose proof map_nb_LN; tauto.
  - simp. destruct Hp as (_ & H1 & H2). specialize (IHprog1 l0 H1 Hl). specialize (IHprog2 l0 H2 Hl).
    destruct (loop_call.comp l0 prog1) as [np nl], (loop_call.comp l0 prog2) as [nq nl'].
    simp. pose proof map_nb_LN; tauto.
  - simp. specialize (IHprog LN (proj2 Hp) map_nb_LN). destruct (loop_call.comp LN prog) as [np nl].
    simp. pose proof map_nb_LN; tauto.
  - simp. specialize (IHprog l0 (proj2 Hp) Hl). destruct (loop_call.comp l0 prog) as [np nl]. simp. tauto.
  - split; [|exact map_nb_LN]. destruct dest; [exact Hp|]. destruct args; [exact Logic.I|].
    destruct (lookup _ l0) eqn:E; [|exact Hp].
    simp. split; [intros G; injection G; exact (Hl _ _ E)|exact (proj2 Hp)].
Qed.

Lemma nb_shrink : forall (prog : loopLang.prog a) lt l,
  nb prog -> nb (FST (loop_live.shrink lt prog l)).
Proof.
  induction prog using loopProps.prog_nested_ind; intros lt l0 Hev; cbn [loop_live.shrink]; simp;
    try exact Hev; try exact Logic.I.
  - destruct (lookup n l0); exact Logic.I.
  - destruct (loop_live.shrink lt prog2 l0) as [p2 l2] eqn:E2.
    destruct (loop_live.shrink lt prog1 l2) as [p1 l1] eqn:E1. simp.
    pose proof (IHprog1 lt l2 (proj1 (proj2 Hev))) as H1. pose proof (IHprog2 lt l0 (proj2 (proj2 Hev))) as H2.
    rewrite E1 in H1. rewrite E2 in H2. simp. tauto.
  - destruct (loop_live.shrink lt prog1 _) as [p1 l1] eqn:E1.
    destruct (loop_live.shrink lt prog2 _) as [p2 l2] eqn:E2. simp.
    pose proof (IHprog1 lt (inter l0 l) (proj1 (proj2 Hev))) as H1.
    pose proof (IHprog2 lt (inter l0 l) (proj2 (proj2 Hev))) as H2.
    rewrite E1 in H1. rewrite E2 in H2. simp. tauto.
  - change (loop_live.fixedpoint_f (fun lt0 l1 => loop_live.shrink lt0 prog l1)
              (loop_live.fixedpoint_fuel l1 LN) lt l1 LN (union l1 (inter l2 l0)))
      with (loop_live.fixedpoint lt l1 LN (union l1 (inter l2 l0)) prog).
    destruct (loop_live.fixedpoint lt l1 LN (union l1 (inter l2 l0)) prog) as [[b l3]|] eqn:Ef.
    + apply loop_live.fixedpoint_thm in Ef. simp.
      match type of Ef with loop_live.shrink ?x prog ?y = _ =>
        pose proof (IHprog x y (proj2 Hev)) as H1 end. rewrite Ef in H1. simp. tauto.
    + destruct (loop_live.shrink _ prog _) as [b l3] eqn:E. simp.
      match type of E with loop_live.shrink ?x prog ?y = _ =>
        pose proof (IHprog x y (proj2 Hev)) as H1 end. rewrite E in H1. simp. tauto.
  - exact (IHprog _ _ (proj2 Hev)).
  - destruct (lookup n l0); [exact Hev|exact Logic.I].
  - destruct ret as [[ns l1]|]; [|simp; tauto].
    destruct h as [[e [hp [rp lo]]]|]; [|simp; tauto].
    destruct H as [IH1 IH2].
    destruct (loop_live.shrink lt rp l0) as [r' l2] eqn:E2.
    destruct (loop_live.shrink lt hp l0) as [h' l3] eqn:E3. simp.
    destruct Hev as [Hd [Hh Hr]].
    pose proof (IH1 lt l0 Hh) as H1. pose proof (IH2 lt l0 Hr) as H2.
    rewrite E3 in H1. rewrite E2 in H2. simp. tauto.
Qed.

Lemma nb_mark_all : forall prog : loopLang.prog a, nb prog -> nb (FST (loop_live.mark_all prog)).
Proof.
  induction prog using loopProps.prog_nested_ind; intros Hev; cbn [loop_live.mark_all]; simp;
    try (split; [exact Logic.I|exact Hev]).
  - destruct (loop_live.mark_all prog1) as [p1 t1] eqn:E1.
    destruct (loop_live.mark_all prog2) as [p2 t2] eqn:E2.
    pose proof (IHprog1 (proj1 (proj2 Hev))) as H1. pose proof (IHprog2 (proj2 (proj2 Hev))) as H2.
    try rewrite E1 in H1; try rewrite E2 in H2. destruct (t1 && t2); simp; tauto.
  - destruct (loop_live.mark_all prog1) as [p1 t1] eqn:E1.
    destruct (loop_live.mark_all prog2) as [p2 t2] eqn:E2.
    pose proof (IHprog1 (proj1 (proj2 Hev))) as H1. pose proof (IHprog2 (proj2 (proj2 Hev))) as H2.
    try rewrite E1 in H1; try rewrite E2 in H2. destruct (t1 && t2); simp; tauto.
  - destruct (loop_live.mark_all prog) as [p1 t1] eqn:E1.
    pose proof (IHprog (proj2 Hev)) as H1. try rewrite E1 in H1. simp. tauto.
  - exact (IHprog (proj2 Hev)).
  - destruct h as [[ns [p1 [p2 l]]]|]; [|simp; tauto].
    destruct H as [IH1 IH2]. destruct Hev as [Hd [Hp1 Hp2]].
    destruct (loop_live.mark_all p1) as [q1 t1] eqn:E1.
    destruct (loop_live.mark_all p2) as [q2 t2] eqn:E2.
    pose proof (IH1 Hp1) as H1. pose proof (IH2 Hp2) as H2.
    try rewrite E1 in H1; try rewrite E2 in H2. destruct (t1 && t2); simp; tauto.
Qed.

Lemma nb_optimise (prog : loopLang.prog a) : nb prog -> nb (loop_live.optimise prog).
Proof.
  intros H; unfold loop_live.optimise, loop_live.comp.
  apply nb_mark_all, nb_shrink, nb_call; [exact H|exact map_nb_LN].
Qed.

Lemma find_lab_nb {X D} target vmap (prog : list (mlstring * (list X * D))) vmax f :
  stub < crep_to_loop.first_name -> stub <> 0 ->
  crep_to_loop.find_lab (crep_to_loop.mk_ctxt target vmap (crep_to_loop.make_funcs prog) vmax) f <> stub.
Proof.
  intros H1 H0. unfold crep_to_loop.find_lab, crep_to_loop.mk_ctxt; cbn [crep_to_loop.funcs].
  destruct (FLOOKUP _ f) as [[n r]|] eqn:E; [|lia].
  rewrite crep_to_loopProof.make_funcs_mf in E. apply crep_to_loopProof.mf_list_ge in E. lia.
Qed.

Lemma Forall_MAP2_all {A B C} (P : C -> Prop) (f : A -> B -> C) : (forall x y, P (f x y)) ->
  forall xs ys, Forall P (MAP2 f xs ys).
Proof. intros H; induction xs as [|x xs IH]; intros [|y ys]; cbn; constructor; auto. Qed.

Theorem nb_compile_prog isa (prog : list (mlstring * (list N * crepLang.prog a))) :
  stub < crep_to_loop.first_name -> stub <> 0 ->
  Forall (fun '(n, (params, body)) => nb body) (crep_to_loop.compile_prog isa prog).
Proof.
  intros H1 H2. unfold crep_to_loop.compile_prog; cbv zeta.
  apply Forall_MAP2_all. intros n [nm [ps b]].
  apply nb_optimise. unfold crep_to_loop.comp_func; cbv zeta.
  apply nb_compile; intros f; apply find_lab_nb; assumption.
Qed.

(** ** loopLang to wordLang *)

Definition nb_P (p : wordLang.prog a) : Prop :=
  match p with
  | wordLang.Alloc _ _ | wordLang.Install _ _ _ _ _ => False
  | wordLang.Call _ dest _ _ => dest <> SOME stub
  | wordLang.LocValue _ l => l <> stub
  | _ => True
  end.

Definition word_nb (p : wordLang.prog a) : Prop :=
  slots_ok p /\ wordConvs.not_created_subprogs nb_P p.

Lemma comp_exp_slots ctxt (e : loopLang.exp a) : exp_slots_ok (loop_to_word.comp_exp ctxt e).
Proof.
  induction e using loopProps.exp_nested_ind; cbn [loop_to_word.comp_exp]; try exact Logic.I; try (intros H; exact H).
  - exact IHe.
  - apply exp_slots_ok_Op, Forall_map; assumption.
  - split; assumption.
  - cbn; tauto.
Qed.

Lemma comp_word_nb ctxt : forall (prog : loopLang.prog a) l wprog l2,
  nb prog -> loop_to_word.comp ctxt prog l = (wprog, l2) -> word_nb wprog.
Proof.
  unfold word_nb.
  induction prog using loopProps.prog_nested_ind; intros l0 wprog lr Hn Hcp; cbn [loop_to_word.comp] in Hcp.
  all: repeat match type of Hcp with
       | context [match ?x with _ => _ end] =>
           lazymatch x with context [match _ with _ => _ end] => fail | _ => destruct x eqn:? end
       end.
  all: cbv zeta in Hcp.
  all: repeat match type of Hcp with
       | context [match ?x with _ => _ end] =>
           lazymatch x with context [match _ with _ => _ end] => fail | _ => destruct x eqn:? end
       end.
  all: try (injection Hcp as <- <-).
  all: simp; repeat match goal with H : _ /\ _ |- _ => destruct H end.
  all: repeat match goal with
       | IH : forall l w l2, nb ?q -> _, E : loop_to_word.comp _ ?q _ = _ |- _ =>
           pose proof (IH _ _ _ ltac:(assumption) E); clear IH
       end.
  all: cbn [slots_ok wordConvs.not_created_subprogs nb_P bitmap_slot exp_slots_ok];
    repeat split; try exact Logic.I; try (intros HF; exact HF); try apply comp_exp_slots; try tauto; try assumption.
  match goal with |- let (_, _) := ?x in _ => destruct x end. split; [discriminate|tauto].
Qed.

End Loop.

Theorem pan_to_word_nb {a : N} stub isa (pan_code : list (panLang.decl a)) :
  stub < crep_to_loop.first_name -> stub <> 0 ->
  Forall (fun '(_, (_, p)) => word_nb stub p) (pan_to_word.compile_prog isa pan_code).
Proof.
  intros H1 H2. unfold pan_to_word.compile_prog, loop_to_word.compile, loop_to_word.compile_prog; cbv zeta.
  rewrite Forall_map. eapply Forall_impl; [|apply (nb_compile_prog stub); assumption].
  intros [n [ps b]] Hb. unfold loop_to_word.comp_func; cbv zeta.
  match goal with |- context [loop_to_word.comp ?ct b ?l] => destruct (loop_to_word.comp ct b l) as [p' l'] eqn:E end.
  exact (comp_word_nb stub _ _ _ _ _ Hb E).
Qed.

(** ** wordLang to stackLang *)

Section Stack.
Context {a : N}.
Variable stub : N.

Abbreviation snb := (@no_bitmaps a stub).

Lemma snb_stack_move n st off i (p : prog a) : snb p -> snb (word_to_stack.stack_move n st off i p).
Proof.
  intros H; revert n st; apply (syntax.stack_move_ind snb); [exact H|]. intros q st Hq; cbn; auto.
Qed.

Lemma snb_copy_ret perf b kf vs (kont : prog a) : snb kont -> snb (word_to_stack.copy_ret perf b kf vs kont).
Proof.
  intros H; destruct kf as [k [f f']]; unfold word_to_stack.copy_ret, word_to_stack.SeqStackFree; cbv zeta.
  destruct (_ =? 0); [exact H|]. cbn [no_bitmaps]. split.
  - apply (syntax.copy_ret_aux_ind snb); [exact Logic.I|]. intros n q Hq; cbn; auto.
  - exact (conj Logic.I H).
Qed.

Lemma snb_wStackLoad l (p : prog a) : snb p -> snb (word_to_stack.wStackLoad l p).
Proof. induction l as [|[r i] l IH]; intros H; [exact H|]. exact (conj Logic.I (IH H)). Qed.

Lemma snb_wMove l kf : snb (word_to_stack.wMove l kf).
Proof.
  destruct kf as [k [f f']]; unfold word_to_stack.wMove. generalize (k, (f, f')) as kf; intros kf.
  match goal with |- snb (word_to_stack.wMoveAux ?x _) => generalize x end. clear l; intros l.
  induction l as [|xy l IH]; [exact Logic.I|].
  assert (Hs : snb (word_to_stack.wMoveSingle xy kf)).
  { destruct kf as [k0 [f0 f0']], xy as [[x|x] [y|y]]; cbn; auto. }
  destruct l as [|xy' l']; cbn [word_to_stack.wMoveAux] in *; [exact Hs|exact (conj Hs IH)].
Qed.

Lemma snb_wLive live bs kf : snb (FST (word_to_stack.wLive live bs kf)).
Proof. destruct kf as [k [f f']]. unfold word_to_stack.wLive. syntax.split_goal; cbn; auto. Qed.

Lemma snb_call_dest dest args kf : wordLang.raise_stub_location <> stub -> dest <> SOME stub ->
  snb (FST (word_to_stack.call_dest dest args kf)) /\
  match SND (@word_to_stack.call_dest a dest args kf) with inl n => n <> stub | inr _ => True end.
Proof.
  intros Hr Hd; destruct kf as [k [f f']]. unfold word_to_stack.call_dest, word_to_stack.wReg2.
  syntax.split_goal; cbn [FST fst SND snd] in *;
    repeat match goal with E : inl _ = inl _ |- _ => injection E as <- end; split;
    first [exact Logic.I | exact Hr | congruence | apply snb_wStackLoad; exact Logic.I].
Qed.

Lemma comp_snb ac kf : wordLang.raise_stub_location <> stub -> forall (p : wordLang.prog a) bs,
  word_nb stub p -> Forall (fun '(_, l2) => l2 <> 0) (wordConvs.extract_labels p) ->
  snb (FST (word_to_stack.comp ac false p bs kf)).
Proof.
  intros Hr; unfold word_nb; destruct kf as [k [f f']].
  induction p using wordConvs.prog_nested_ind; intros bs0 [Hs Hc] Hl; cbn [word_to_stack.comp];
    cbn [slots_ok wordConvs.not_created_subprogs nb_P wordConvs.extract_labels] in Hs, Hc, Hl;
    try contradiction.
  all: cbn [app] in Hl; rewrite ?Forall_cons_iff, ?Forall_app in Hl.
  all: unfold word_to_stack.wShareInst, word_to_stack.wInst, word_to_stack.wRegWrite1,
    word_to_stack.wRegWrite2, word_to_stack.wReg1, word_to_stack.wReg2; syntax.split_goal;
    cbn beta iota in *; cbn [FST fst app] in *; rewrite ?Forall_cons_iff, ?Forall_app in Hl.
  all: repeat match goal with
       | E : word_to_stack.wLive ?l ?b ?kf = (?q, _) |- _ =>
           let H := fresh "Hq" in pose proof (snb_wLive l b kf) as H; rewrite E in H; cbn [FST fst] in H; clear E
       | E : word_to_stack.call_dest ?d ?ar ?kf = (?q, ?d') |- _ =>
           let H := fresh "Hq" in
           assert (H := snb_call_dest d ar kf Hr ltac:(tauto)); rewrite E in H; cbn [FST fst SND snd] in H; clear E
       | E : word_to_stack.comp _ _ ?p ?b _ = (?q, _), IH : forall bs, slots_ok ?p /\ _ -> _ |- _ =>
           let H := fresh "Hq" in
           assert (H := IH b ltac:(tauto) ltac:(tauto));
           rewrite E in H; cbn [FST fst] in H; clear E
       end.
  all: unfold word_to_stack.SeqStackFree, word_to_stack.StackHandlerArgs, word_to_stack.StackArgs,
    word_to_stack.PushHandler, word_to_stack.PopHandler; syntax.split_goal; cbn [app].
  all: repeat match goal with H : _ /\ _ |- _ => destruct H end.
  all: repeat first
    [ exact Logic.I | assumption | apply snb_wStackLoad | apply snb_wMove | apply snb_copy_ret
    | apply snb_stack_move | match goal with IH : forall bs, _ -> _ -> snb _ |- _ => apply IH end
    | progress cbn [no_bitmaps list_Seq bitmap_slot] | split | congruence | intros HF; exact HF ].
Qed.

Lemma rawcall_comp_snb i : forall p : prog a, snb p -> snb (stack_rawcall.comp i p).
Proof.
  intros e; induction e as [e IH] using stack_rawcallProof.psz_ind; intros H.
  destruct e; cbn [stack_rawcall.comp]; try exact H.
  - destruct o as [[p1 [lr [l1 l2]]]|]; [|exact H].
    destruct o0 as [[p2 [k1 k2]]|]; cbn [no_bitmaps] in *;
      (split; [tauto|]); (split; [split; [|tauto]|]); try exact Logic.I;
      (apply IH; [cbn [stack_rawcallProof.psz]; lia|tauto]).
  - unfold stack_rawcall.comp_seq. cbn [no_bitmaps] in H.
    assert (Hd : snb (Seq (stack_rawcall.comp i e1) (stack_rawcall.comp i e2)))
      by (split; (apply IH; [cbn [stack_rawcallProof.psz]; lia|tauto])).
    destruct (stack_rawcall.dest_case e1 e2) as [[k dest]|] eqn:Ed; [|exact Hd].
    apply stack_rawcallProof.dest_case_SOME in Ed as [-> ->].
    destruct (lookup dest i) as [l|]; [|exact Hd]. cbn [no_bitmaps] in H.
    destruct (l =? k); [|destruct (l <? k)]; cbn [no_bitmaps]; tauto.
  - cbn [no_bitmaps] in *; split; (apply IH; [cbn [stack_rawcallProof.psz]; lia|tauto]).
  - cbn [no_bitmaps] in *; apply IH; [cbn [stack_rawcallProof.psz]; lia|exact H].
Qed.

Lemma rawcall_top_snb i (p : prog a) : snb p -> snb (stack_rawcall.comp_top i p).
Proof.
  intros H; destruct p; try exact (rawcall_comp_snb i _ H).
  destruct H; split; apply rawcall_comp_snb; assumption.
Qed.

Lemma alloc_comp_snb n : forall (p : prog a) m, m <> 0 -> snb p ->
  snb (fst (stack_alloc.comp n m p)) /\ snd (stack_alloc.comp n m p) <> 0.
Proof.
  intros p; induction p as [ret dest h Hr Hh|p1 p2 IH1 IH2|c0 r ri p1 p2 IH1 IH2|p IH|p Hp]
    using stackProps.prog_nested_ind; intros m Hm H.
  - destruct ret as [[p1 [lr [l1 l2]]]|]; cbn [stack_alloc.comp no_bitmaps fst snd] in *; [|tauto].
    specialize (Hr p1 _ eq_refl m Hm ltac:(tauto)).
    destruct (stack_alloc.comp n m p1) as [q1 m1]. cbn [fst snd] in Hr.
    destruct h as [[p2 [k1 k2]]|]; [|cbn [no_bitmaps fst snd]; tauto].
    specialize (Hh p2 _ eq_refl m1 ltac:(tauto) ltac:(tauto)).
    destruct (stack_alloc.comp n m1 p2) as [q2 m2]. cbn [no_bitmaps fst snd] in *; tauto.
  - cbn [stack_alloc.comp no_bitmaps] in *. specialize (IH1 m Hm (proj1 H)).
    destruct (stack_alloc.comp n m p1) as [q1 m1]. specialize (IH2 m1 (proj2 IH1) (proj2 H)).
    destruct (stack_alloc.comp n m1 p2) as [q2 m2]. cbn [no_bitmaps fst snd] in *; tauto.
  - cbn [stack_alloc.comp no_bitmaps] in *. specialize (IH1 m Hm (proj1 H)).
    destruct (stack_alloc.comp n m p1) as [q1 m1]. specialize (IH2 m1 (proj2 IH1) (proj2 H)).
    destruct (stack_alloc.comp n m1 p2) as [q2 m2]. cbn [no_bitmaps fst snd] in *; tauto.
  - cbn [stack_alloc.comp no_bitmaps] in *. specialize (IH m Hm H).
    destruct (stack_alloc.comp n m p) as [q1 m1]. exact IH.
  - destruct p; try contradiction; exact (conj H Hm).
Qed.

End Stack.

Lemma next_lab_ge {a : N} : forall (p : prog a) n, n <= stack_alloc.next_lab p n.
Proof.
  intros p; induction p as [ret dest h Hr Hh|p1 p2 IH1 IH2|c0 r ri p1 p2 IH1 IH2|p IH|p Hp]
    using stackProps.prog_nested_ind; intros n; cbn [stack_alloc.next_lab].
  - assert (HM : forall x y, x <= MAX x y /\ y <= MAX x y)
      by (intros x y; unfold MAX; destruct (N.ltb_spec x y); lia).
    destruct ret as [[p1 [lr [l1 l2]]]|]; [specialize (Hr p1 _ eq_refl)|];
      (destruct h as [[p2 [k1 k2]]|]; [specialize (Hh p2 _ eq_refl)|]).
    + pose proof (HM (MAX l2 k2 + 2) n). specialize (Hh (MAX (MAX l2 k2 + 2) n)).
      specialize (Hr (stack_alloc.next_lab p2 (MAX (MAX l2 k2 + 2) n))). lia.
    + pose proof (HM n (l2 + 2)). specialize (Hr (MAX n (l2 + 2))). lia.
    + apply HM.
    + lia.
  - specialize (IH2 n). specialize (IH1 (stack_alloc.next_lab p2 n)). lia.
  - specialize (IH2 n). specialize (IH1 (stack_alloc.next_lab p2 n)). lia.
  - apply IH.
  - destruct p; try contradiction; cbn [stack_alloc.next_lab]; lia.
Qed.

Theorem pan_to_stack_no_bitmaps_code {a : N} isa wc (ac : asm_config a) pan_code col wprog bm c fs p dc :
  word_to_word.compile wc ac (pan_to_word.compile_prog isa pan_code) = (col, wprog) ->
  Forall (fun '(_, (_, p)) => Forall (fun '(_, l2) => l2 <> 0) (wordConvs.extract_labels p)) wprog ->
  word_to_stack.compile ac false wprog = (bm, (c, (fs, p))) ->
  data_to_word.gc_kind dc = data_to_word.gc_kind_None ->
  no_bitmaps_code wordLang.store_consts_stub_location
    (fromAList (stack_alloc.compile dc (stack_rawcall.compile p))).
Proof.
  intros HW HL HS Hgc. set (stub := wordLang.store_consts_stub_location).
  assert (Hr : wordLang.raise_stub_location <> stub) by (vm_compute; discriminate).
  assert (H1 : Forall (fun '(_, (_, p)) => word_nb stub p) wprog).
  { apply (word_to_word_slots_ok (nb_P stub) _ _ _ _ _ HW), pan_to_word_nb; vm_compute; congruence. }
  assert (H2 : Forall (fun '(_, (_, p)) => word_nb stub p /\
                 Forall (fun '(_, l2) => l2 <> 0) (wordConvs.extract_labels p)) wprog).
  { rewrite Forall_forall in *; intros [n [m q]] Hi; exact (conj (H1 _ Hi) (HL _ Hi)). }
  unfold word_to_stack.compile in HS; cbv zeta in HS.
  destruct (word_to_stack.compile_word_to_stack _ _ _ _ _) as [progs [fs0 bm0]] eqn:Ew.
  injection HS as _ _ _ <-.
  assert (H3 : Forall (fun '(_, q) => no_bitmaps stub q) progs).
  { refine (syntax.compile_word_to_stack_Forall (no_bitmaps stub) _ _ _ _ _ _ _ _ _ Ew H2).
    intros m q bs f f' [Hq Hl]. exact (conj Logic.I (comp_snb stub _ _ Hr q bs Hq Hl)). }
  intros n q Hq Hn. rewrite lookup_fromAList in Hq. apply ALOOKUP_MEM in Hq. apply MEM_In in Hq.
  unfold stack_alloc.compile, stack_alloc.stubs in Hq. apply in_app_or in Hq as [[Hq|[]]|Hq].
  { injection Hq as <- <-. unfold stack_alloc.word_gc_code; rewrite Hgc. cbn; repeat split; auto. }
  apply in_map_iff in Hq as ([n1 q1] & E & Hq). injection E as <- <-.
  apply alloc_comp_snb; [pose proof (next_lab_ge q1 2); lia|].
  unfold stack_rawcall.compile in Hq; cbv zeta in Hq.
  apply in_map_iff in Hq as ([n2 q2] & E & Hq). injection E as <- <-. apply rawcall_top_snb.
  destruct Hq as [E|[E|Hq]].
  - injection E as <- <-. cbn; repeat split; auto.
  - injection E as <- _. contradiction Hn; reflexivity.
  - rewrite Forall_forall in H3. exact (H3 _ Hq).
Qed.
