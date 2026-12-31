(** * CakeML Pancake [pan_itreeEquivProof]: the interaction-tree semantics agrees with [panSem]'s

    Port of [cakeml/pancake/proofs/pan_itreeEquivProofScript.sml]: the
    behaviour of a program under the functional big-step semantics is that of
    its interaction tree run against the same FFI oracle
    ([evaluate_to_itree]), and the lemmas on the way.

    - HOL proves most of these theorems by separate inductions.  Here one
      simulation, [evaluate_sim], relates each run of [evaluate] to a run of
      the tree ([run]) with the same events, FFI state and result, that takes
      at least as many steps as the clock went down (up to one).  The
      theorems follow from it.
    - A HOL type variable for the FFI state is an argument with an
      [Inhabited] instance where the statement uses [comp_ffi] or a choice.
    - HOL's [s with clock := k] is [set_clock k s]. *)

From Galette Require Import Base Classical.
From Galette.HOL.src.num.theories Require Import arithmetic.
From Galette.HOL.src.list.src Require Import list rich_list.
From Galette.HOL.src.list.src.list Require Import extra.
From Galette.HOL.src.coretypes Require Import option pair.
From Galette.HOL.src.n_bit Require Import words alignment byte.
From Galette.HOL.src.pred_set.src Require Import pred_set.
From Galette.HOL.src.finite_maps Require Import finite_map alist.
From Galette.HOL.src.coalgebras Require Import itreeTau llist.
From Galette.HOL.src.coalgebras.llist Require Import lflatten.
From Galette.HOL.examples.pl_semantics.lprefix_lub Require Import lprefix_lub.
From Galette.cakeml.basis.pure Require Import mlstring.
From Galette.cakeml.misc Require Import misc.
From Galette.cakeml.semantics.ffi Require Import ffi.
From Galette.cakeml.pancake Require Import panLang.
From Galette.cakeml.pancake.semantics Require Import panSem pan_itreeSem pan_itreeProps.
From Galette.cakeml.pancake.semantics Require panProps.
Open Scope N_scope.

(** ** Runs of a tree against an oracle *)

Section Run.
Context {a : N} {B : Type}.
Implicit Types (t u : ptree a) (k : answer a -> ptree a) (st : B) (l : list io_event).

(** The oracle's answer to an event, its next state, and the events recorded. *)
Definition visit (f : oracle B) st (e : ev) : (ffi_outcome + list word8) * B * list io_event :=
  let '(s, (c, ws)) := e in
  match f s st c ws with
  | Oracle_return st' ws' =>
      if LENGTH ws =? LENGTH ws' then (inr ws', st', [IO_event s c (ZIP (ws, ws'))])
      else (inl FFI_failed, st, [])
  | Oracle_final o => (inl o, st, [])
  end.

(** [run f n c st t l st' t']: from the FFI state [st], [t] becomes [t'] in
    [n] steps, with the events [l]; [c] says that all steps were silent. *)
Inductive run (f : oracle B) : N -> bool -> B -> ptree a -> list io_event -> B -> ptree a -> Prop :=
| run_0 st t : run f 0 true st t [] st t
| run_Tau n c st t l st' t' : run f n c st t l st' t' -> run f (SUC n) c st (Tau t) l st' t'
| run_Vis n c st e k l st' t' :
    run f n c (snd (fst (visit f st e))) (k (inl (fst (fst (visit f st e))))) l st' t' ->
    run f (SUC n) false st (Vis e k) (snd (visit f st e) ++ l) st' t'.

Lemma run_trans f n1 c1 st1 t1 l1 st2 t2 n2 c2 l2 st3 t3 :
  run f n1 c1 st1 t1 l1 st2 t2 -> run f n2 c2 st2 t2 l2 st3 t3 ->
  run f (n1 + n2) (andb c1 c2) st1 t1 (l1 ++ l2) st3 t3.
Proof.
  intros H1 H2. induction H1 as [st t|n c st t l st' t' _ IH|n c st e k l st' t' _ IH].
  - exact H2.
  - replace (SUC n + n2) with (SUC (n + n2)) by lia. constructor. auto.
  - replace (SUC n + n2) with (SUC (n + n2)) by lia. rewrite <- app_assoc. econstructor. auto.
Qed.

Lemma run_bind f n c st t l st' t' k :
  run f n c st t l st' t' -> run f n c st (itree_bind t k) l st' (itree_bind t' k).
Proof.
  induction 1 as [st t|n c st t l st' t' _ IH|n c st e g l st' t' _ IH].
  - constructor.
  - rewrite itree_bind_Tau. constructor. exact IH.
  - rewrite itree_bind_Vis. econstructor. exact IH.
Qed.

Lemma run_silent f n c st t l st' t' : run f n c st t l st' t' -> c = true -> t = FUNPOW Tau n t'.
Proof.
  induction 1 as [st t|n c st t l st' t' _ IH|n c st e g l st' t' _ IH]; intros E; [reflexivity| |discriminate E].
  rewrite FUNPOW_SUC, <- IH by exact E. reflexivity.
Qed.

Lemma run_visit_ltree {A E} f st e k :
  (ltree (f, st) (Vis e k) : itree A E _) =
  Tau (ltree (f, snd (fst (visit f st e))) (k (inl (fst (fst (visit f st e)))))).
Proof.
  destruct e as [s [c ws]]. rewrite ltree_Vis. cbn [fst snd visit].
  destruct (f s st c ws) as [st' ws'|o]; [destruct (_ =? _)|]; reflexivity.
Qed.

Lemma run_ltree {A E} f n c st t l st' t' : run f n c st t l st' t' ->
  (ltree (f, st) t : itree A E _) = FUNPOW Tau n (ltree (f, st') t').
Proof.
  induction 1 as [st t|n c st t l st' t' _ IH|n c st e g l st' t' _ IH]; [reflexivity| |];
    rewrite FUNPOW_SUC, <- IH; [apply ltree_Tau|apply run_visit_ltree].
Qed.

Lemma run_comp_ffi `{Inhabited B} f n c st t l st' t' : run f n c st t l st' t' ->
  comp_ffi (f, st) t = comp_ffi (f, st') t'.
Proof.
  induction 1 as [st t|n c st t l st' t' _ IH|n c st e g l st' t' _ IH]; [reflexivity| |];
    rewrite <- IH; [apply comp_ffi_Tau|].
  destruct e as [s [c' ws]]. rewrite comp_ffi_Vis. cbn [fst snd visit].
  destruct (f s st c' ws) as [st1 ws'|o]; [destruct (_ =? _)|]; reflexivity.
Qed.

Lemma run_trace f n c st t l st' t' : run f n c st t l st' t' ->
  trace_prefix (f, st) t = LAPPEND (fromList l) (trace_prefix (f, st') t').
Proof.
  induction 1 as [st t|n c st t l st' t' _ IH|n c st e g l st' t' _ IH].
  - symmetry. apply (proj1 LAPPEND_thm).
  - rewrite trace_prefix_Tau. exact IH.
  - rewrite <- LAPPEND_fromList, LAPPEND_ASSOC, <- IH.
    destruct e as [s [c' ws]]. rewrite trace_prefix_Vis. cbn [fst snd visit].
    destruct (f s st c' ws) as [st1 ws'|o]; [destruct (_ =? _)|]; cbn [negb fst snd fromList];
      rewrite ?(proj2 LAPPEND_thm), (proj1 LAPPEND_thm); reflexivity.
Qed.

Lemma run_Tau_inv f n c st t l st' t' : run f n c st (Tau t) l st' t' ->
  n = 0 \/ exists m, n = SUC m /\ run f m c st t l st' t'.
Proof.
  intros H. remember (Tau t) as u eqn:E. destruct H as [st u|n c st u l st' t' H|n c st e k l st' t' H].
  - auto.
  - apply (proj1 (Tau_11 _ _)) in E as ->. eauto.
  - destruct (Tau_ne_Vis _ _ _ (eq_sym E)).
Qed.

Lemma run_Vis_inv f n c st e k l st' t' : run f n c st (Vis e k) l st' t' ->
  n = 0 \/ exists m c' l', n = SUC m /\ c = false /\ l = snd (visit f st e) ++ l' /\
    run f m c' (snd (fst (visit f st e))) (k (inl (fst (fst (visit f st e))))) l' st' t'.
Proof.
  intros H. remember (Vis e k) as u eqn:E. destruct H as [st u|n c st u l st' t' H|n c st e' k' l st' t' H].
  - auto.
  - destruct (Tau_ne_Vis _ _ _ E).
  - apply (proj1 (Vis_11 _ _ _ _)) in E as [-> ->]. right. exists n, c, l. auto.
Qed.

(** Runs are deterministic: the longer one continues the shorter one. *)
Lemma run_det f n1 c1 st t l1 st1 t1 : run f n1 c1 st t l1 st1 t1 ->
  forall n2 c2 l2 st2 t2, run f n2 c2 st t l2 st2 t2 -> n1 <= n2 ->
  exists c l, l2 = l1 ++ l /\ c2 = andb c1 c /\ run f (n2 - n1) c st1 t1 l st2 t2.
Proof.
  induction 1 as [st t|n c st t l st' t' _ IH|n c st e g l st' t' _ IH]; intros n2 c2 l2 st2 t2 R L.
  - exists c2, l2. rewrite N.sub_0_r. auto.
  - apply run_Tau_inv in R as [->|(m & -> & R)]; [lia|].
    destruct (IH _ _ _ _ _ R) as (c3 & l3 & -> & -> & R3); [lia|].
    exists c3, l3. replace (SUC m - SUC n) with (m - n) by lia. auto.
  - apply run_Vis_inv in R as [->|(m & c' & l' & -> & -> & -> & R)]; [lia|].
    destruct (IH _ _ _ _ _ R) as (c3 & l3 & -> & -> & R3); [lia|].
    exists c3, l3. replace (SUC m - SUC n) with (m - n) by lia. rewrite app_assoc. auto.
Qed.

Lemma run_FUNPOW f n st t : run f n true st (FUNPOW Tau n t) [] st t.
Proof.
  induction n as [|n IH] using N.peano_ind; [constructor|]. change (N.succ n) with (SUC n).
  rewrite FUNPOW_SUC. constructor. exact IH.
Qed.

End Run.

(** ** The simulation *)

Section Sim.
Context {a : N} {ffi_t : Type}.
Implicit Types (s t : panSem.state a ffi_t) (T : ptree a) (f : oracle ffi_t) (res : option (result a)).

Definition fst_of (s : panSem.state a ffi_t) : ffi_t := ffi_state_ffi_state (panSem.ffi s).
Definition orc (s : panSem.state a ffi_t) : oracle ffi_t := ffi_state_oracle (panSem.ffi s).
Definition ios (s : panSem.state a ffi_t) : list io_event := io_events (panSem.ffi s).

(** A run of [evaluate] from [s] to [(res, t)] corresponds to a run of the
    tree [T], with up to [d] fewer steps than the clock went down. *)
Definition sim (d : N) s T res t : Prop :=
  exists n c l T',
    run (orc s) n c (fst_of s) T l (fst_of t) T' /\
    orc t = orc s /\
    ios t = ios s ++ l /\
    panSem.clock s <= panSem.clock t + n + d /\
    (l = [] -> (forall fe, res <> SOME (FinalFFI fe)) -> c = true) /\
    (forall fe, res = SOME (FinalFFI fe) -> c = false) /\
    (res = SOME TimeOut -> panSem.clock t = 0) /\
    (res <> SOME TimeOut -> T' = Ret (inr (res, bst t))).

Lemma sim_Ret d s T res t :
  T = Ret (inr (res, bst t)) -> panSem.ffi t = panSem.ffi s -> res <> SOME TimeOut -> (forall fe, res <> SOME (FinalFFI fe)) ->
  panSem.clock s <= panSem.clock t + d -> sim d s T res t.
Proof.
  intros -> Hf Hr Hn Hc. exists 0, true, [], (Ret (inr (res, bst t))). unfold orc, fst_of, ios. rewrite Hf, app_nil_r.
  repeat split; auto; try lia; [constructor|intros fe E; destruct (Hn fe E)|contradiction].
Qed.

Lemma sim_TimeOut d s T t :
  panSem.ffi t = panSem.ffi s -> panSem.clock s = 0 -> panSem.clock t = 0 -> sim d s T (SOME TimeOut) t.
Proof.
  intros Hf Hc Ht. exists 0, true, [], T. unfold orc, fst_of, ios. rewrite Hf, app_nil_r.
  repeat split; auto; try lia; [constructor|discriminate|congruence].
Qed.

Lemma sim_Tau d d' s s0 T res t :
  sim d s0 T res t -> panSem.ffi s0 = panSem.ffi s -> panSem.clock s + d <= panSem.clock s0 + 1 + d' ->
  sim d' s (Tau T) res t.
Proof.
  intros (n & c & l & T' & R & Ho & Hi & Hc & Hl & Hn & Ht & HT) Hf Hd. exists (SUC n), c, l, T'.
  unfold orc, fst_of, ios in *. rewrite Hf in *. repeat split; auto; [constructor; exact R|lia].
Qed.

Lemma sim_bind d1 d2 s T k r1 s1 res t :
  sim d1 s T r1 s1 -> r1 <> SOME TimeOut -> (forall fe, r1 <> SOME (FinalFFI fe)) ->
  sim d2 s1 (k (inr (r1, bst s1))) res t -> sim (d1 + d2) s (itree_bind T k) res t.
Proof.
  intros (n & c & l & T' & R & Ho & Hi & Hc & Hl & Hn & Ht & HT) Hr Hf
    (n2 & c2 & l2 & T2 & R2 & Ho2 & Hi2 & Hc2 & Hl2 & Hn2 & Ht2 & HT2).
  exists (n + n2), (andb c c2), (l ++ l2), T2. rewrite Ho in *. repeat split; auto.
  - eapply run_trans; [apply run_bind, R|]. rewrite (HT Hr), itree_bind_Ret. exact R2.
  - rewrite Hi2, Hi, app_assoc. reflexivity.
  - lia.
  - intros E K. apply app_eq_nil in E as [E1 E2]. rewrite (Hl E1 Hf), (Hl2 E2 K). reflexivity.
  - intros fe E. rewrite (Hn2 fe E). apply Bool.andb_false_r.
Qed.

(** The continuation passes the result on. *)
Lemma sim_bind_ret d s T k res s1 t :
  sim d s T res s1 -> res <> SOME TimeOut -> k (inr (res, bst s1)) = Ret (inr (res, bst t)) ->
  panSem.ffi t = panSem.ffi s1 -> panSem.clock t = panSem.clock s1 -> sim d s (itree_bind T k) res t.
Proof.
  intros (n & c & l & T' & R & Ho & Hi & Hc & Hl & Hn & Ht & HT) Hr Hk Hf Hck.
  exists n, c, l, (itree_bind T' k). unfold orc, fst_of, ios in *. rewrite Hf, Hck. repeat split; auto.
  - apply run_bind, R.
  - intros _. rewrite (HT Hr), itree_bind_Ret. exact Hk.
Qed.

Lemma sim_bind_TimeOut d s T k t t' :
  sim d s T (SOME TimeOut) t -> panSem.ffi t' = panSem.ffi t -> panSem.clock t' = panSem.clock t ->
  sim d s (itree_bind T k) (SOME TimeOut) t'.
Proof.
  intros (n & c & l & T' & R & Ho & Hi & Hc & Hl & Hn & Ht & HT) Hf Hk. exists n, c, l, (itree_bind T' k).
  unfold orc, fst_of, ios in *. rewrite Hf, Hk. repeat split; auto; [apply run_bind, R|contradiction].
Qed.

(** An event: the tree's continuation is that of [call_FFI]'s result. *)
Lemma sim_Vis d s nm c ws (k : answer a -> ptree a) res t :
  nm <> ffi.ExtCall (strlit []) ->
  match call_FFI (panSem.ffi s) nm c ws with
  | FFI_return f' ws' => panSem.ffi t = f' /\ (LENGTH ws' = LENGTH ws -> k (inl (inr ws')) = Tau (Ret (inr (res, bst t))))
  | FFI_final fe => panSem.ffi t = panSem.ffi s /\ res = SOME (FinalFFI fe) /\
      forall o, fe = Final_event nm c ws o -> k (inl (inl o)) = Tau (Ret (inr (res, bst t)))
  end ->
  res <> SOME TimeOut -> panSem.clock s <= panSem.clock t + d ->
  sim d s (Vis (nm, (c, ws)) k) res t.
Proof.
  intros Hn H Hr Hc. unfold call_FFI in H.
  destruct (bool_decide _) eqn:En in H; [destruct (Hn (proj1 (bool_decide_spec _) En))|]. cbn [negb] in H.
  pose proof (run_Vis (orc s) 1 true (fst_of s) (nm, (c, ws)) k []) as RV.
  cbn [visit] in RV. fold (orc s) (fst_of s) in H.
  destruct (orc s nm (fst_of s) c ws) as [st' ws'|o].
  - rewrite (N.eqb_sym (LENGTH ws) (LENGTH ws')) in RV. destruct (N.eqb_spec (LENGTH ws') (LENGTH ws)) as [El|_].
    + destruct H as [Hf Hk]. specialize (Hk El). cbn [fst snd] in RV. rewrite Hk in RV.
      exists (SUC 1), false, [IO_event nm c (ZIP (ws, ws'))], (Ret (inr (res, bst t))).
      unfold orc, fst_of, ios in *. rewrite Hf. cbn. repeat split; auto; try lia; try congruence.
      apply (RV st' _). apply (run_Tau _ 0), run_0.
    + destruct H as (Hf & -> & Hk). specialize (Hk _ eq_refl). cbn [fst snd] in RV. rewrite Hk in RV.
      eexists (SUC 1), false, [], _. unfold orc, fst_of, ios in *. rewrite Hf, app_nil_r.
      repeat split; auto; try lia.
      * apply (RV _ _). apply (run_Tau _ 0), run_0.
      * intros _ K. destruct (K _ eq_refl).
      * congruence.
  - destruct H as (Hf & -> & Hk). specialize (Hk _ eq_refl). cbn [fst snd] in RV. rewrite Hk in RV.
    eexists (SUC 1), false, [], _. unfold orc, fst_of, ios in *. rewrite Hf, app_nil_r.
    repeat split; auto; try lia.
    + apply (RV _ _). apply (run_Tau _ 0), run_0.
    + intros _ K. destruct (K _ eq_refl).
    + congruence.
Qed.

End Sim.

Section EvaluateSim.
Context {a : N} {ffi_t : Type}.
Implicit Types (s t : panSem.state a ffi_t) (p : prog a) (res : option (result a)).
#[local] Abbreviation h_prog := (@h_prog a (ffi_outcome + list word8)).

Lemma lookup_kvar_bst vk v0 s : lookup_kvar vk v0 (bst s) = panSem.lookup_kvar vk v0 s.
Proof. destruct vk; reflexivity. Qed.
Lemma is_valid_value_bst vk v0 (x : v a) s : is_valid_value (bst s) vk v0 x = panSem.is_valid_value s vk v0 x.
Proof. destruct vk; reflexivity. Qed.
Lemma set_kvar_bst vk v0 x s : set_kvar vk v0 x (bst s) = bst (panSem.set_kvar vk v0 x s).
Proof. destruct vk; reflexivity. Qed.
Lemma ffi_set_kvar vk v0 x s : panSem.ffi (panSem.set_kvar vk v0 x s) = panSem.ffi s.
Proof. destruct vk; reflexivity. Qed.
Lemma clock_set_kvar vk v0 x s : panSem.clock (panSem.set_kvar vk v0 x s) = panSem.clock s.
Proof. destruct vk; reflexivity. Qed.

Lemma call_FFI_nil {B} (f : ffi_state B) c ws : call_FFI f (ffi.ExtCall (strlit [])) c ws = FFI_return f ws.
Proof. unfold call_FFI. rewrite (proj2 (bool_decide_spec _) eq_refl). reflexivity. Qed.
Lemma LENGTH_app {X} (l1 l2 : list X) : LENGTH (l1 ++ l2) = LENGTH l1 + LENGTH l2.
Proof. induction l1 as [|x l1 IH]; [reflexivity|]. cbn [app LENGTH]. rewrite IH. lia. Qed.

(** Split the tests of [H] on which it is not a call of [evaluate]. *)
Ltac split_tests H :=
  repeat match type of H with
    | context [match ?x with _ => _ end] =>
        lazymatch x with
        | context [match _ with _ => _ end] => fail
        | evaluate _ => fail
        | _ => destruct x eqn:?; cbn beta iota zeta in H |- *
        end
    end.
Ltac leaf H :=
  injection H as <- <-;
  apply sim_Ret; [reflexivity|rewrite ?ffi_set_kvar; reflexivity|discriminate|discriminate|rewrite ?clock_set_kvar; cbn; lia].
Ltac triv_tree := cbn [pan_itreeSem.h_prog]; rewrite mrec_Ret.
Ltac norm_bst := repeat match goal with
  | |- context [memory (bst ?x)] => change (memory (bst x)) with (panSem.memory x)
  | |- context [memaddrs (bst ?x)] => change (memaddrs (bst x)) with (panSem.memaddrs x)
  | |- context [sh_memaddrs (bst ?x)] => change (sh_memaddrs (bst x)) with (panSem.sh_memaddrs x)
  | |- context [be (bst ?x)] => change (be (bst x)) with (panSem.be x)
  | |- context [eshapes (bst ?x)] => change (eshapes (bst x)) with (panSem.eshapes x)
  | |- context [structs (bst ?x)] => change (structs (bst x)) with (panSem.structs x)
  | |- context [code (bst ?x)] => change (code (bst x)) with (panSem.code x)
  end.
Ltac simple_case H := norm_bst; split_tests H; rewrite ?set_kvar_bst; leaf H.
Ltac call_ih IH E := let HS := fresh "HS" in
  match type of E with evaluate (?p', ?s') = (?r', ?t') =>
    pose proof (IH (p', s') ltac:(panProps.prove_lt) r' t' E) as HS; cbn [fst snd] in HS end.

(** A result [r1] that ends the command, known not to be [TimeOut]. *)
Ltac leaf_ne H Hr := first
  [ destruct (Hr eq_refl)
  | match goal with K : ~ (exists fe, _ = SOME (FinalFFI fe)) |- _ => destruct (K (ex_intro _ _ eq_refl)) end
  | injection H as <- <-; apply sim_Ret; [reflexivity|reflexivity|discriminate|discriminate|cbn; lia] ].
(** The last command of a composite one, whose result is passed on. *)
Ltac ret_bind HS :=
  match type of HS with sim _ ?s0 _ ?r _ =>
    let Hr := fresh "Hr" in
    match goal with |- sim ?d _ _ _ _ => apply (sim_Tau 1 d _ s0); [|reflexivity|cbn; lia] end;
    destruct (decide (r = SOME TimeOut)) as [->|Hr];
    [ eapply sim_bind_TimeOut; [exact HS|reflexivity|reflexivity]
    | eapply sim_bind_ret; [exact HS|exact Hr|cbn beta iota; rewrite ?mrec_Ret; reflexivity|reflexivity|reflexivity] ]
  end.
Ltac sh_mem_tac H :=
  apply sim_Vis; [discriminate| | |];
  [ destruct (call_FFI _ _ _ _) as [f' ws'|fe] eqn:EF; injection H as <- <-;
    [ split; [reflexivity|]; intros El; rewrite mrec_Ret, El;
      rewrite ?LENGTH_app, ?LENGTH_word_to_bytes;
      replace (dimindex a DIV 8 + dimindex a DIV 8) with (2 * (dimindex a DIV 8)) by lia;
      rewrite N.eqb_refl, ?set_kvar_bst; reflexivity
    | split; [reflexivity|]; split; [reflexivity|]; intros o' ->; rewrite mrec_Ret; reflexivity ]
  | destruct (call_FFI _ _ _ _); injection H as <- _; discriminate
  | destruct (call_FFI _ _ _ _); injection H as _ <-; cbn; rewrite ?clock_set_kvar; cbn; lia ].

Lemma bool_decide_dec_explode (f : funname) :
  (f = strlit [] /\ bool_decide (explode f = []) = true) \/
  (ffi.ExtCall f <> ffi.ExtCall (strlit []) /\ bool_decide (explode f = []) = false).
Proof.
  destruct (bool_decide _) eqn:E.
  - left. apply (proj1 (bool_decide_spec _)) in E. destruct f as [cs]. cbn in E. subst. auto.
  - right. split; [|reflexivity]. intros K. injection K as ->.
    pose proof (proj2 (bool_decide_spec (explode (strlit []) = [])) eq_refl). congruence.
Qed.

Theorem evaluate_sim : forall p s res t,
  evaluate (p, s) = (res, t) -> sim 1 s (mrec h_prog (h_prog (p, bst s))) res t.
Proof.
  enough (G : forall x : prog a * panSem.state a ffi_t, forall res t,
            evaluate x = (res, t) -> sim 1 (snd x) (mrec h_prog (h_prog (fst x, bst (snd x)))) res t)
    by (intros p s res t H; exact (G (p, s) res t H)).
  intros x; induction x as [[p s] IH] using (well_founded_induction eval_lt_wf).
  intros res t H; cbn [fst snd]. rewrite panProps.evaluate_unfold in H.
  destruct p; cbn [evaluate_body] in H; rewrite ?fix_clock_evaluate in H.
  - (* Skip *) triv_tree. leaf H.
  - (* Dec *) rewrite mrec_Dec, eval_bst. destruct (panSem.eval s e) as [v0|]; [|leaf H].
    rewrite (bool_decide_sym (shape_of v0) s0 (d2 := _)). destruct (bool_decide _); [|leaf H].
    match type of H with context [evaluate ?y] => destruct (evaluate y) as [r1 t1] eqn:E end.
    injection H as <- <-. call_ih IH E. eapply sim_Tau; [|reflexivity|cbn; instantiate (1 := 1); lia].
    destruct (decide (r1 = SOME TimeOut)) as [->|Hr]; [eapply sim_bind_TimeOut; [exact HS|reflexivity|reflexivity]|].
    eapply sim_bind_ret; [exact HS|exact Hr|reflexivity|reflexivity|reflexivity].
  - (* Assign *) rewrite mrec_Assign, eval_bst. destruct (panSem.eval s e) as [v0|]; [|leaf H].
    rewrite is_valid_value_bst. simple_case H.
  - (* Primitive *) rewrite mrec_Primitive, opt_mmap_eval_bst. destruct (OPT_MMAP _ _); [|leaf H].
    destruct (pan_primop _ _); [|leaf H]. rewrite is_valid_value_bst. simple_case H.
  - (* Store *) rewrite mrec_Store, !eval_bst. simple_case H.
  - (* Store32 *) rewrite mrec_Store32, !eval_bst. simple_case H.
  - (* StoreByte *) rewrite mrec_StoreByte, !eval_bst. simple_case H.
  - (* Seq *) rewrite mrec_Seq. destruct (evaluate (p1, s)) as [r1 s1] eqn:E.
    call_ih IH E. eapply sim_Tau; [|reflexivity|instantiate (1 := 1); lia].
    destruct (decide (r1 = SOME TimeOut)) as [->|Hr].
    { injection H as <- <-. eapply sim_bind_TimeOut; [exact HS|reflexivity|reflexivity]. }
    destruct (classic (exists fe, r1 = SOME (FinalFFI fe))) as [[fe ->]|Hn].
    { injection H as <- <-.
      eapply sim_bind_ret; [exact HS|discriminate| |reflexivity|reflexivity]; cbn beta iota.
      rewrite ?mrec_h_handle_call_ret_lemma, ?mrec_h_handle_deccall_ret_lemma. reflexivity. }
    change 1 with (1 + 0) at 1. eapply sim_bind; [exact HS|exact Hr| |]; cbn beta iota.
    + intros fe E'. apply Hn. eauto.
    + destruct r1 as [r1|]; [injection H as <- <-; apply sim_Ret; [reflexivity|reflexivity|exact Hr|intros fe E'; apply Hn; eauto|lia]|].
      call_ih IH H. apply (sim_Tau 1 0 _ s1); [|reflexivity|lia].
      destruct (decide (res = SOME TimeOut)) as [->|Hr2]; [eapply sim_bind_TimeOut; [exact HS0|reflexivity|reflexivity]|].
      eapply sim_bind_ret; [exact HS0|exact Hr2|cbn beta iota; destruct res; reflexivity|reflexivity|reflexivity].
  - (* If *) rewrite mrec_If, eval_bst. destruct (panSem.eval s e) as [[[w]| |]|]; try leaf H.
    assert (E : evaluate (if negb (bool_decide (w = n2w 0)) then p1 else p2, s) = (res, t))
      by (destruct (negb _); exact H).
    assert (HS : sim 1 s (mrec h_prog (h_prog (if negb (bool_decide (w = n2w 0)) then p1 else p2, bst s))) res t).
    { clear E. destruct (negb _); call_ih IH H; exact HS. }
    ret_bind HS.
  - (* While *) rewrite mrec_While, eval_bst. destruct (panSem.eval s e) as [[[w]| |]|]; try leaf H.
    destruct (bool_decide _); cbn [negb] in H; [leaf H|].
    destruct (N.eqb_spec (panSem.clock s) 0) as [Ec|Ec].
    { injection H as <- <-. apply sim_TimeOut; [reflexivity|exact Ec|exact Ec]. }
    destruct (evaluate (p, dec_clock s)) as [r1 s1] eqn:E. apply N.eqb_neq in Ec. call_ih IH E.
    pose proof Ec as Ec'. apply N.eqb_neq in Ec'.
    eapply (sim_Tau 1 1 _ (dec_clock s)); [|reflexivity|cbn; lia].
    change (bst s) with (bst (dec_clock s)) at 1.
    destruct (decide (r1 = SOME TimeOut)) as [->|Hr].
    { injection H as <- <-. eapply sim_bind_TimeOut; [exact HS|reflexivity|reflexivity]. }
    destruct (classic (exists fe, r1 = SOME (FinalFFI fe))) as [[fe ->]|Hn].
    { injection H as <- <-.
      eapply sim_bind_ret; [exact HS|discriminate| |reflexivity|reflexivity]; cbn beta iota.
      rewrite ?mrec_h_handle_call_ret_lemma, ?mrec_h_handle_deccall_ret_lemma. reflexivity. }
    change 1 with (1 + 0) at 1. eapply sim_bind; [exact HS|exact Hr| |]; cbn beta iota.
    + intros fe E'. apply Hn. eauto.
    + destruct r1 as [[]|]; try leaf_ne H Hr;
        (call_ih IH H; eapply sim_Tau; [exact HS0|reflexivity|lia]).
  - (* Break *) triv_tree. leaf H.
  - (* Continue *) triv_tree. leaf H.
  - (* Call *) rewrite mrec_Call, opt_mmap_eval_bst. destruct (OPT_MMAP _ _) as [args|]; [|leaf H]. norm_bst. destruct (lookup_code _ _ _) as [[q [nl rsh]]|]; [|leaf H].
    destruct (N.eqb_spec (panSem.clock s) 0) as [Ec|Ec].
    { injection H as <- <-. apply sim_TimeOut; [reflexivity|exact Ec|exact Ec]. }
    rewrite fix_clock_evaluate in H. destruct (evaluate (q, _)) as [r1 s1] eqn:E. apply N.eqb_neq in Ec. call_ih IH E.
    pose proof Ec as Ec'. apply N.eqb_neq in Ec'.
    eapply (sim_Tau 1 1 _ (panSem.set_locals nl (dec_clock s))); [|reflexivity|cbn; lia].
    change (set_locals nl (bst s)) with (bst (panSem.set_locals nl (dec_clock s))).
    destruct (decide (r1 = SOME TimeOut)) as [->|Hr].
    { injection H as <- <-. eapply sim_bind_TimeOut; [exact HS|reflexivity|reflexivity]. }
    destruct (classic (exists fe, r1 = SOME (FinalFFI fe))) as [[fe ->]|Hn].
    { injection H as <- <-.
      eapply sim_bind_ret; [exact HS|discriminate| |reflexivity|reflexivity]; cbn beta iota.
      rewrite ?mrec_h_handle_call_ret_lemma, ?mrec_h_handle_deccall_ret_lemma. reflexivity. }
    change 1 with (1 + 0) at 1. eapply sim_bind; [exact HS|exact Hr| |]; cbn beta iota.
    + intros fe E'. apply Hn. eauto.
    + rewrite mrec_h_handle_call_ret_lemma. destruct r1 as [[]|]; try leaf_ne H Hr.
      * (* Return *) destruct (negb _); [leaf H|].
        destruct o as [[[[rk rt]|] h]|]; try leaf H.
        rewrite is_valid_value_bst. destruct (panSem.is_valid_value _ _ _ _); [|leaf H].
        change (set_locals (locals (bst s)) (bst s1)) with (bst (panSem.set_locals (panSem.locals s) s1)).
        rewrite set_kvar_bst. leaf H.
      * (* Exception *) destruct o as [[r2 [[eid' [evar h]]|]]|]; try leaf H.
        match type of H with context [@bool_decide (?x = eid') ?d] => rewrite (@bool_decide_sym _ x eid' d _) in H end.
        destruct (bool_decide (eid' = _)); [|leaf H]. norm_bst. destruct (FLOOKUP _ _) as [sh|]; [|leaf H].
        rewrite is_valid_value_bst. destruct (andb _ _); [|leaf H]. call_ih IH H. ret_bind HS0.
  - (* DecCall *) rewrite mrec_DecCall, opt_mmap_eval_bst. destruct (OPT_MMAP _ _) as [args|]; [|leaf H]. norm_bst. destruct (lookup_code _ _ _) as [[q [nl rsh]]|]; [|leaf H].
    destruct (N.eqb_spec (panSem.clock s) 0) as [Ec|Ec].
    { injection H as <- <-. apply sim_TimeOut; [reflexivity|exact Ec|exact Ec]. }
    rewrite fix_clock_evaluate in H. destruct (evaluate (q, _)) as [r1 s1] eqn:E. apply N.eqb_neq in Ec. call_ih IH E.
    pose proof Ec as Ec'. apply N.eqb_neq in Ec'.
    eapply (sim_Tau 1 1 _ (panSem.set_locals nl (dec_clock s))); [|reflexivity|cbn; lia].
    change (set_locals nl (bst s)) with (bst (panSem.set_locals nl (dec_clock s))).
    destruct (decide (r1 = SOME TimeOut)) as [->|Hr].
    { injection H as <- <-. eapply sim_bind_TimeOut; [exact HS|reflexivity|reflexivity]. }
    destruct (classic (exists fe, r1 = SOME (FinalFFI fe))) as [[fe ->]|Hn].
    { injection H as <- <-.
      eapply sim_bind_ret; [exact HS|discriminate| |reflexivity|reflexivity]; cbn beta iota.
      rewrite ?mrec_h_handle_call_ret_lemma, ?mrec_h_handle_deccall_ret_lemma. reflexivity. }
    change 1 with (1 + 0) at 1. eapply sim_bind; [exact HS|exact Hr| |]; cbn beta iota.
    + intros fe E'. apply Hn. eauto.
    + rewrite mrec_h_handle_deccall_ret_lemma. destruct r1 as [[]|]; try leaf_ne H Hr.
      destruct (andb _ _); [|leaf H]. destruct (evaluate (p, _)) as [r2 s2] eqn:E2. injection H as <- <-.
      call_ih IH E2. ret_bind HS0.
  - (* ExtCall *) rewrite mrec_ExtCall, !eval_bst.
    destruct (panSem.eval s e) as [[[c3]| |]|]; try leaf H. destruct (panSem.eval s e0) as [[[c2]| |]|]; try leaf H.
    destruct (panSem.eval s e1) as [[[c1]| |]|]; try leaf H. destruct (panSem.eval s e2) as [[[c0]| |]|]; try leaf H.
    norm_bst.
    destruct (read_bytearray c3 _ _) as [bs1|]; [|leaf H]. destruct (read_bytearray c1 _ _) as [bs2|]; [|leaf H].
    match goal with |- context [explode ?f] => destruct (bool_decide_dec_explode f) as [[-> Eb]|[Hf Eb]] end; rewrite Eb; cbn [negb].
    { rewrite call_FFI_nil in H. leaf H. }
    apply sim_Vis; [exact Hf| | |].
    + destruct (call_FFI _ _ _ _) as [f' ws'|fe] eqn:EF; injection H as <- <-.
      * split; [reflexivity|]. intros El. rewrite mrec_Ret, El, N.eqb_refl. reflexivity.
      * split; [reflexivity|]. split; [reflexivity|]. intros o ->. rewrite mrec_Ret. reflexivity.
    + destruct (call_FFI _ _ _ _); injection H as <- _; discriminate.
    + destruct (call_FFI _ _ _ _); injection H as _ <-; cbn; lia.
  - (* Raise *) rewrite mrec_Raise, eval_bst. norm_bst. norm_bst. simple_case H.
  - (* Return *) rewrite mrec_Return, eval_bst. norm_bst. simple_case H.
  - (* ShMemLoad *) rewrite mrec_ShMemLoad, eval_bst. destruct (panSem.eval s e) as [[[ad]| |]|]; try leaf H.
    rewrite lookup_kvar_bst. destruct (panSem.lookup_kvar _ _ _) as [[[w']| |]|]; try leaf H.
    unfold sh_mem_load in H. norm_bst.
    destruct (N.eqb_spec (nb_op o) 0) as [En|_]; [rewrite En in H|]; (destruct (classical_dec _); [|leaf H]);
      sh_mem_tac H.
  - (* ShMemStore *) rewrite mrec_ShMemStore, !eval_bst. destruct (panSem.eval s e) as [[[ad]| |]|]; try leaf H.
    destruct (panSem.eval s e0) as [[[w]| |]|]; try leaf H.
    unfold sh_mem_store in H. norm_bst.
    destruct (N.eqb_spec (nb_op o) 0) as [En|_]; [rewrite En in H|]; (destruct (classical_dec _); [|leaf H]);
      sh_mem_tac H.
  - (* Tick *) triv_tree. destruct (N.eqb_spec (panSem.clock s) 0) as [Ec|Ec].
    { injection H as <- <-. apply sim_TimeOut; [reflexivity|exact Ec|exact Ec]. }
    leaf H.
  - (* Annot *) triv_tree. leaf H.
Qed.

Lemma evaluate_ios p s res t : evaluate (p, s) = (res, t) -> exists l, ios t = ios s ++ l.
Proof. intros H. destruct (evaluate_sim _ _ _ _ H) as (n & c & l & T' & _ & _ & E & _). eauto. Qed.

Lemma call_FFI_no_event {B} (f : ffi_state B) nm c ws f' ws' :
  call_FFI f nm c ws = FFI_return f' ws' -> io_events f' = io_events f ->
  forall g : ffi_state B, call_FFI g nm c ws = FFI_return g ws'.
Proof.
  unfold call_FFI. destruct (negb _); [|congruence]. destruct (ffi_state_oracle f _ _ _ _) as [st1 ws1|o]; [|discriminate].
  destruct (_ =? _); [|discriminate]. intros H K. injection H as <- <-. cbn in K.
  rewrite <- (app_nil_r (io_events f)) in K at 2. apply app_inv_head in K. discriminate K.
Qed.

(** A run without events does not depend on the FFI state. *)
Lemma evaluate_ffi_indep : forall p s res t (g : ffi_state ffi_t),
  evaluate (p, s) = (res, t) -> ios t = ios s -> (forall fe, res <> SOME (FinalFFI fe)) ->
  evaluate (p, set_ffi g s) = (res, set_ffi g t).
Proof.
  enough (G : forall x : prog a * panSem.state a ffi_t, forall res t (g : ffi_state ffi_t),
            evaluate x = (res, t) -> ios t = ios (snd x) -> (forall fe, res <> SOME (FinalFFI fe)) ->
            evaluate (fst x, set_ffi g (snd x)) = (res, set_ffi g t))
    by (intros p s res t g H1 H2 H3; exact (G (p, s) res t g H1 H2 H3)).
  intros x; induction x as [[p s] IH] using (well_founded_induction eval_lt_wf).
  intros res t g H Hio Hres; cbn [fst snd] in *.
  assert (Hv : forall vk v0 (x : v a), panSem.is_valid_value (set_ffi g s) vk v0 x = panSem.is_valid_value s vk v0 x)
    by (intros []; reflexivity).
  assert (Hl : forall vk v0, panSem.lookup_kvar vk v0 (set_ffi g s) = panSem.lookup_kvar vk v0 s)
    by (intros []; reflexivity).
  assert (Hkf : forall vk v0 x (s' : panSem.state a ffi_t), panSem.ffi (panSem.set_kvar vk v0 x s') = panSem.ffi s')
    by (intros []; reflexivity).
  rewrite panProps.evaluate_unfold in H |- *.
  destruct p; cbn [evaluate_body] in H |- *; rewrite ?panProps.eval_set_ffi;
    unfold sh_mem_load, sh_mem_store in *.
  all: repeat first
    [ progress (rewrite ?fix_clock_evaluate in H; rewrite ?fix_clock_evaluate, ?Hv, ?Hl)
    | progress panProps.state_cbn_goal
    | match type of H with
      | (?r1, ?s1) = (_, _) => injection H as <- <-; first [reflexivity | repeat match goal with vk : varkind |- _ => destruct vk end; reflexivity]
      | evaluate (?p', ?s') = _ => exact (IH (p', s') ltac:(panProps.prove_lt) res t g H Hio Hres)
      end
    | match type of H with
      | context [match call_FFI ?f ?nm ?c ?ws with _ => _ end] =>
          let E := fresh "E" in destruct (call_FFI f nm c ws) as [f' ws'|fe] eqn:E;
          [ rewrite (call_FFI_no_event _ _ _ _ _ _ E)
              by (injection H as _ <-; unfold ios in Hio; cbn in Hio; exact Hio);
            injection H as <- <-; first [reflexivity | repeat match goal with vk : varkind |- _ => destruct vk end; reflexivity]
          | injection H as <- <-; destruct (Hres _ eq_refl) ]
      end
    | panProps.split_nonrec H
    | match type of H with
      | context [match evaluate (?p', ?s') with _ => _ end] =>
          let r := fresh "r" in let t1 := fresh "t" in let E := fresh "E" in let Hn := fresh "Hn" in
          let K := fresh "K" in
          destruct (evaluate (p', s')) as [r t1] eqn:E;
          destruct (classic (exists fe, r = SOME (FinalFFI fe))) as [[fe ->]|Hn];
          [ first [ injection H as <- _; destruct (Hres _ eq_refl) ]
          | assert (K : ios t1 = ios s');
            [ destruct (evaluate_ios _ _ _ _ E) as [lx1 Eio1];
              assert (Kio2 : exists l2, ios t = ios t1 ++ l2);
              [ clear - H Hkf;
                repeat match type of H with context [match ?x with _ => _ end] =>
                  lazymatch x with context [match _ with _ => _ end] => fail
                  | _ => let E := fresh "E" in destruct x eqn:E end end;
                first
                 [ injection H as _ <-; unfold ios; rewrite ?Hkf; exists []; symmetry; apply app_nil_r
                 | apply evaluate_ios in H; exact H
                 | injection H as _ <-;
                   match goal with E2 : evaluate _ = _ |- _ => apply evaluate_ios in E2; exact E2 end ]
              | destruct Kio2 as [lx2 Kio2]; 
                match type of Hio with _ = ?q => change q with (ios s') in Hio end; rewrite Kio2, Eio1, <- app_assoc in Hio;
                rewrite <- (app_nil_r (ios s')) in Hio at 2; apply app_inv_head, app_eq_nil in Hio as [-> _];
                rewrite Eio1; apply app_nil_r ]
            | pose proof (IH (p', s') ltac:(panProps.prove_lt) r t1 g E K (fun fe e => Hn (ex_intro _ fe e))) as HI;
              cbn [fst snd] in HI;
              match goal with |- context [evaluate (p', ?s2)] => change s2 with (set_ffi g s') end;
              rewrite HI; clear HI; assert (Hio' : ios t = ios t1) by (rewrite K; exact Hio);
              clear Hio; rename Hio' into Hio;
              cbn beta iota zeta in H |- * ] ]
      end ].
Qed.
End EvaluateSim.

(** ** Facts about runs used below *)

Section RunFacts.
Context {a : N} {ffi_t : Type}.
Implicit Types (s t : panSem.state a ffi_t) (p : prog a).
#[local] Abbreviation h_prog := (@h_prog a (ffi_outcome + list word8)).

Lemma run_Ret_inv (f : oracle ffi_t) n c st (r : answer a) l st' (t' : ptree a) :
  run f n c st (Ret r) l st' t' -> n = 0 /\ c = true /\ l = [] /\ st' = st /\ t' = Ret r.
Proof.
  intros H. remember (Ret r) as u eqn:E. destruct H as [st u|n c st u l st' t' H|n c st e k l st' t' H]; [auto| |].
  - destruct (Ret_ne_Tau _ _ (eq_sym E)).
  - destruct (Ret_ne_Vis _ _ _ (eq_sym E)).
Qed.

Lemma run_ltree_Ret (f : oracle ffi_t) n c st (u : ptree a) l st' r :
  run f n c st u l st' (Ret r) -> (ltree (f, st) u : ptree a) = FUNPOW Tau n (Ret r).
Proof. intros R. etransitivity; [exact (run_ltree _ _ _ _ _ _ _ _ R)|]. f_equal. apply ltree_Ret. Qed.

Lemma run_comp_Ret `{Inhabited ffi_t} (f : oracle ffi_t) n c st (u : ptree a) l st' r :
  run f n c st u l st' (Ret r) -> SND (comp_ffi (f, st) u) = st'.
Proof. intros R. rewrite (run_comp_ffi _ _ _ _ _ _ _ _ R). exact (f_equal SND (comp_ffi_Ret (f, st') r)). Qed.
Lemma run_trace_Ret (f : oracle ffi_t) n c st (u : ptree a) l st' r :
  run f n c st u l st' (Ret r) -> trace_prefix (f, st) u = fromList l.
Proof.
  intros R. rewrite (run_trace _ _ _ _ _ _ _ _ R). transitivity (LAPPEND (fromList l) (fromList [])).
  - f_equal. apply (trace_prefix_Ret (f, st')).
  - rewrite LAPPEND_fromList, app_nil_r. reflexivity.
Qed.

(** If the tree returns within [n] steps, so does [evaluate] with a larger clock. *)
Lemma nondiv_no_TimeOut p s k res t n r :
  (ltree (orc s, fst_of s) (mrec h_prog (h_prog (p, bst s))) : ptree a) = FUNPOW Tau n (Ret r) ->
  evaluate (p, set_clock k s) = (res, t) -> n + 2 <= k -> res <> SOME TimeOut.
Proof.
  intros HL HE Hk ->. destruct (evaluate_sim _ _ _ _ HE) as (m & c & l & T' & R & _ & _ & Hc & _ & _ & Ht & _).
  specialize (Ht eq_refl). rewrite Ht in Hc. change (panSem.clock (set_clock k s)) with k in Hc.
  pose proof (run_ltree (A := answer a) (E := ev) _ _ _ _ _ _ _ _ R) as HL'.
  change (orc (set_clock k s)) with (orc s) in HL'. change (fst_of (set_clock k s)) with (fst_of s) in HL'.
  change (bst (set_clock k s)) with (bst s) in HL'. rewrite HL in HL'. symmetry in HL'.
  apply FUNPOW_Ret_strip in HL' as [L _]. lia.
Qed.

(** A terminating run: what it says of the tree. *)
Lemma term_sim p s k res t :
  evaluate (p, set_clock k s) = (res, t) -> res <> SOME TimeOut ->
  exists n c l,
    run (orc s) n c (fst_of s) (mrec h_prog (h_prog (p, bst s))) l (fst_of t) (Ret (inr (res, bst t))) /\
    orc t = orc s /\ ios t = ios s ++ l /\ k <= panSem.clock t + n + 1 /\
    (l = [] -> (forall fe, res <> SOME (FinalFFI fe)) -> c = true) /\
    (forall fe, res = SOME (FinalFFI fe) -> c = false).
Proof.
  intros HE Hr. destruct (evaluate_sim _ _ _ _ HE) as (n & c & l & T' & R & Ho & Hi & Hc & Hl & Hn & _ & HT).
  rewrite (HT Hr) in R. exists n, c, l. auto 7.
Qed.

(** A tree that reaches an event: with a clock beyond it, [evaluate] passes
    the event, and records what [visit] does. *)
Lemma vis_run p s n e (g : answer a -> ptree a) res t :
  mrec h_prog (h_prog (p, bst s)) = FUNPOW Tau n (Vis e g) ->
  evaluate (p, set_clock (n + 3) s) = (res, t) ->
  (exists l, ios t = ios s ++ snd (visit (orc s) (fst_of s) e) ++ l) /\
  (ios t = ios s -> exists fe, res = SOME (FinalFFI fe)).
Proof.
  intros HT HE. destruct (evaluate_sim _ _ _ _ HE) as (m & c & l & T' & R & Ho & Hi & Hc & Hl & Hn & Ht & HR).
  change (panSem.clock (set_clock (n + 3) s)) with (n + 3) in Hc.
  change (run (orc s) m c (fst_of s) (mrec h_prog (h_prog (p, bst s))) l (fst_of t) T') in R.
  rewrite HT in R. pose proof (run_FUNPOW (orc s) n (fst_of s) (Vis e g)) as R0.
  assert (L : n < m).
  { destruct (decide (res = SOME TimeOut)) as [E|E]; [rewrite (Ht E) in Hc; lia|].
    destruct (N.lt_ge_cases n m) as [L|L]; [exact L|]. exfalso. rewrite (HR E) in R.
    destruct (run_det _ _ _ _ _ _ _ _ R _ _ _ _ _ R0 L) as (c' & l' & _ & _ & R').
    apply run_Ret_inv in R' as (_ & _ & _ & _ & K). exact (Ret_ne_Vis _ _ _ (eq_sym K)). }
  destruct (run_det _ _ _ _ _ _ _ _ R0 _ _ _ _ _ R ltac:(lia)) as (c1 & l1 & -> & -> & R1).
  apply run_Vis_inv in R1 as [E|(m1 & c2 & l2 & _ & -> & -> & _)]; [lia|].
  change (ios (set_clock (n + 3) s)) with (ios s) in Hi. split; [exists l2; exact Hi|].
  intros E. rewrite E in Hi. rewrite <- (app_nil_r (ios s)) in Hi at 1. apply app_inv_head in Hi.
  apply NNPP. intros K. discriminate Hl; [symmetry; exact Hi|]. intros fe F. apply K. eauto.
Qed.

(** If the trace is not empty, a run reaches its first event. *)
Lemma trace_reach (f : oracle ffi_t) st (t : ptree a) :
  trace_prefix (f, st) t <> LNIL -> exists n c l st' (t' : ptree a), run f n c st t l st' t' /\ l <> [].
Proof.
  intros H. apply NNPP. intros K. apply H. clear H. unfold trace_prefix. apply LFLATTEN_all_nil.
  set (F := fun _ => _).
  apply (every_coind _ (fun ll => exists st1 (t1 : ptree a) n c,
    run f n c st t [] st1 t1 /\ ll = LUNFOLD F (st1, t1))); [|exists st, t, 0, true; split; [constructor|reflexivity]].
  intros h tl (st1 & t1 & n & c & R & E).
  destruct (itree_cases t1) as [[r ->]|[[u ->]|[e [g ->]]]].
  - rewrite LUNFOLD_NONE in E by (unfold F; rewrite itree_CASE_Ret; reflexivity). destruct (LCONS_not_LNIL _ _ E).
  - rewrite (LUNFOLD_SOME F _ (st1, u) LNIL) in E by (unfold F; rewrite itree_CASE_Tau; reflexivity).
    apply LCONS_inj in E as [-> ->]. split; [reflexivity|]. exists st1, u. do 2 eexists. split; [|reflexivity].
    apply (run_trans _ _ _ _ _ [] _ _ _ _ [] _ _ R (run_Tau _ _ _ _ _ _ _ _ (run_0 _ st1 u))).
  - pose proof (run_trans _ _ _ _ _ _ _ _ _ _ _ _ _ R (run_Vis _ _ _ _ e g _ _ _ (run_0 _ _ _))) as R'.
    assert (Hv : snd (visit f st1 e) = []).
    { destruct (snd (visit f st1 e)) as [|x xs] eqn:Ev; [reflexivity|]. exfalso. apply K.
      do 5 eexists. split; [exact R'|]. discriminate. }
    rewrite Hv in R'. rewrite (LUNFOLD_SOME F _ (snd (fst (visit f st1 e)), g (inl (fst (fst (visit f st1 e))))) LNIL) in E.
    + apply LCONS_inj in E as [-> ->]. split; [reflexivity|]. do 4 eexists. split; [exact R'|reflexivity].
    + unfold F. rewrite itree_CASE_Vis. destruct e as [nm [c' ws]]. cbn [visit fst snd] in *.
      destruct (f nm st1 c' ws) as [st2 ws'|o]; [destruct (_ =? _)|]; cbn in *; [discriminate Hv|reflexivity|reflexivity].
Qed.

Lemma LLENGTH_fromList' {A} (l : list A) : LLENGTH (fromList l) = SOME (LENGTH l).
Proof.
  induction l as [|y l IH]; cbn [fromList LENGTH]; [apply LLENGTH_THM|]. rewrite (proj2 LLENGTH_THM), IH. reflexivity.
Qed.

(** Every position of the trace is reached by a run. *)
Lemma trace_reach_nth (f : oracle ffi_t) i : forall st (t : ptree a) x,
  LNTH i (trace_prefix (f, st) t) = SOME x ->
  exists n c l st' (t' : ptree a), run f n c st t l st' t' /\ i < LENGTH l.
Proof.
  pattern i. apply (well_founded_ind N.lt_wf_0). clear i. intros i IH st t x H.
  destruct (trace_reach f st t) as (n & c & l & st1 & t1 & R & Hl).
  { intros E. rewrite E, (proj1 LNTH_THM) in H. discriminate H. }
  destruct (N.lt_ge_cases i (LENGTH l)) as [L|L]; [eauto 8|].
  rewrite (run_trace _ _ _ _ _ _ _ _ R), LNTH_LAPPEND in H.
  rewrite LLENGTH_fromList' in H. rewrite (proj2 (N.ltb_ge _ _) L) in H.
  assert (0 < LENGTH l) by (destruct l; [congruence|cbn [LENGTH]; lia]).
  destruct (IH (i - LENGTH l) ltac:(lia) _ _ _ H) as (n2 & c2 & l2 & st2 & t2 & R2 & L2).
  do 5 eexists. split; [exact (run_trans _ _ _ _ _ _ _ _ _ _ _ _ _ R R2)|]. rewrite LENGTH_app. lia.
Qed.
End RunFacts.

(** ** HOL's theorems *)

Section Equiv.
Context {a : N} {ffi_t : Type}.
Implicit Types (s t : panSem.state a ffi_t) (p : prog a) (fs : oracle_fst ffi_t) (res : option (result a)).
#[local] Abbreviation h_prog := (@h_prog a (ffi_outcome + list word8)).
(** HOL's [(s.ffi.oracle, s.ffi.ffi_state)]. *)
#[local] Abbreviation fs_of s := (ffi_state_oracle (panSem.ffi s), ffi_state_ffi_state (panSem.ffi s)).

(*! HOL "cakeml/pancake/proofs/pan_itreeEquivProofScript.sml" "evaluate_invariant_oracle" *)
Theorem evaluate_invariant_oracle : forall p t res st,
  evaluate (p, t) = (res, st) -> ffi_state_oracle (panSem.ffi st) = ffi_state_oracle (panSem.ffi t).
Proof. intros p t res st H. apply panProps.evaluate_invariants in H. tauto. Qed.

(*! HOL "cakeml/pancake/proofs/pan_itreeEquivProofScript.sml" "explode_eq_implode" *)
Theorem explode_eq_implode : forall x y, explode x = y <-> x = implode y.
Proof. intros [x] y. cbn. split; [intros ->; reflexivity|intros H; injection H; auto]. Qed.

(*! HOL "cakeml/pancake/proofs/pan_itreeEquivProofScript.sml" "nondiv_evaluate" *)
Theorem nondiv_evaluate `{Inhabited ffi_t} : forall p s t n r k res,
  (ltree (fs_of s) (mrec h_prog (h_prog (p, bst s))) : ptree a) = FUNPOW Tau n (Ret (inr r)) /\
  evaluate (p, set_clock k s) = (res, t) /\ res <> SOME TimeOut ->
  res = FST r /\ bst t = SND r /\
  ffi_state_ffi_state (panSem.ffi t) = SND (comp_ffi (fs_of s) (mrec h_prog (h_prog (p, bst s)))).
Proof.
  intros p s t n r k res (HL & HE & Hr). destruct (term_sim _ _ _ _ _ HE Hr) as (m & c & l & R & _).
  pose proof (run_ltree_Ret _ _ _ _ _ _ _ _ R) as HL'.
  unfold orc, fst_of in *. rewrite HL in HL'. apply FUNPOW_Tau_Ret_eq in HL' as [_ E]. injection E as ->.
  split; [reflexivity|]. split; [reflexivity|]. symmetry. exact (run_comp_Ret _ _ _ _ _ _ _ _ R).
Qed.

(*! HOL "cakeml/pancake/proofs/pan_itreeEquivProofScript.sml" "nondiv_evaluate'" *)
Theorem nondiv_evaluate' `{Inhabited ffi_t} : forall fs p s t n r k res,
  (ltree fs (mrec h_prog (h_prog (p, bst s))) : ptree a) = FUNPOW Tau n (Ret (inr r)) /\
  evaluate (p, set_clock k s) = (res, t) /\ res <> SOME TimeOut /\
  FST fs = ffi_state_oracle (panSem.ffi s) /\ SND fs = ffi_state_ffi_state (panSem.ffi s) ->
  res = FST r /\ bst t = SND r /\
  ffi_state_ffi_state (panSem.ffi t) = SND (comp_ffi (fs_of s) (mrec h_prog (h_prog (p, bst s)))).
Proof. intros [f st] p s t n r k res (HL & HE & Hr & Hf & Hs). cbn in Hf, Hs. subst. eapply nondiv_evaluate; eauto. Qed.

Lemma bst_ext (s : bstate a) k (g : ffi_state ffi_t) : bst (ext s k g) = s.
Proof. destruct s; reflexivity. Qed.

Lemma term_ltree p s k res t :
  evaluate (p, set_clock k s) = (res, t) -> res <> SOME TimeOut ->
  exists n, (ltree (fs_of s) (mrec h_prog (h_prog (p, bst s))) : ptree a) = FUNPOW Tau n (Ret (inr (res, bst t))).
Proof.
  intros HE Hr. destruct (term_sim _ _ _ _ _ HE Hr) as (m & c & l & R & _). exists m.
  exact (run_ltree_Ret _ _ _ _ _ _ _ _ R).
Qed.

(*! HOL "cakeml/pancake/proofs/pan_itreeEquivProofScript.sml" "evaluate_imp_nondiv" *)
Theorem evaluate_imp_nondiv : forall p s res t,
  evaluate (p, s) = (res, t) /\ res <> SOME TimeOut ->
  exists n, (ltree (fs_of s) (mrec h_prog (h_prog (p, bst s))) : ptree a) = FUNPOW Tau n (Ret (inr (res, bst t))).
Proof. intros p s res t [HE Hr]. rewrite <- (panProps.set_clock_id s) in HE. exact (term_ltree _ _ _ _ _ HE Hr). Qed.

(*! HOL "cakeml/pancake/proofs/pan_itreeEquivProofScript.sml" "nondiv_imp_evaluate" *)
Theorem nondiv_imp_evaluate : forall p s n res (t : bstate a),
  (ltree (fs_of s) (mrec h_prog (h_prog (p, bst s))) : ptree a) = FUNPOW Tau n (Ret (inr (res, t))) ->
  exists k t', evaluate (p, set_clock k s) = (res, t') /\ bst t' = t /\ res <> SOME TimeOut.
Proof.
  intros p s n res t HL. exists (n + 2). destruct (evaluate (p, set_clock (n + 2) s)) as [res' t'] eqn:HE.
  pose proof (nondiv_no_TimeOut _ _ _ _ _ _ _ HL HE ltac:(lia)) as Hr. exists t'.
  destruct (term_ltree _ _ _ _ _ HE Hr) as [m HL']. rewrite HL in HL'.
  apply FUNPOW_Tau_Ret_eq in HL' as [_ E]. injection E as -> ->. auto.
Qed.

(*! HOL "cakeml/pancake/proofs/pan_itreeEquivProofScript.sml" "nondiv_not_timeout" *)
Theorem nondiv_not_timeout : forall fs p (s : bstate a) n res (t : bstate a),
  (ltree fs (mrec h_prog (h_prog (p, s))) : ptree a) = FUNPOW Tau n (Ret (inr (res, t))) -> res <> SOME TimeOut.
Proof.
  intros [f st] p s n res t HL.
  destruct (nondiv_imp_evaluate p (ext s 0 (mk_ffi_state f st [])) n res t) as (k & t' & _ & _ & Hr); [|exact Hr].
  rewrite bst_ext. exact HL.
Qed.

(*! HOL "cakeml/pancake/proofs/pan_itreeEquivProofScript.sml" "nondiv_imp_evaluate'" *)
Theorem nondiv_imp_evaluate' : forall fs p s n res (t : bstate a),
  (ltree fs (mrec h_prog (h_prog (p, bst s))) : ptree a) = FUNPOW Tau n (Ret (inr (res, t))) /\
  FST fs = ffi_state_oracle (panSem.ffi s) /\ SND fs = ffi_state_ffi_state (panSem.ffi s) ->
  exists k t', evaluate (p, set_clock k s) = (res, t') /\ bst t' = t /\ res <> SOME TimeOut.
Proof. intros [f st] p s n res t (HL & Hf & Hs). cbn in Hf, Hs. subst. eapply nondiv_imp_evaluate; eauto. Qed.

(*! HOL "cakeml/pancake/proofs/pan_itreeEquivProofScript.sml" "div_imp_timeout" *)
Theorem div_imp_timeout : forall fs p s,
  div fs (mrec h_prog (h_prog (p, bst s))) /\
  FST fs = ffi_state_oracle (panSem.ffi s) /\ SND fs = ffi_state_ffi_state (panSem.ffi s) ->
  forall k, exists t, evaluate (p, set_clock k s) = (SOME TimeOut, t).
Proof.
  intros [f st] p s (HD & Hf & Hs) k. cbn in Hf, Hs. subst.
  destruct (evaluate (p, set_clock k s)) as [res t] eqn:HE. exists t. f_equal. apply NNPP. intros Hr.
  destruct (term_ltree _ _ _ _ _ HE Hr) as [n HL]. exact (HD _ _ HL).
Qed.

(*! HOL "cakeml/pancake/proofs/pan_itreeEquivProofScript.sml" "evaluate_nondiv_trace_eq" *)
Theorem evaluate_nondiv_trace_eq : forall p s r t,
  evaluate (p, s) = (r, t) /\ r <> SOME TimeOut ->
  fromList (io_events (panSem.ffi t)) =
  LAPPEND (fromList (io_events (panSem.ffi s))) (trace_prefix (fs_of s) (mrec h_prog (h_prog (p, bst s)))).
Proof.
  intros p s r t [HE Hr]. rewrite <- (panProps.set_clock_id s) in HE.
  destruct (term_sim _ _ _ _ _ HE Hr) as (m & c & l & R & _ & Hi & _).
  apply run_trace_Ret in R. unfold orc, fst_of, ios in *. rewrite R, Hi. symmetry. apply LAPPEND_fromList.
Qed.

(*! HOL "cakeml/pancake/proofs/pan_itreeEquivProofScript.sml" "nondiv_timeout_add_clock" *)
Theorem nondiv_timeout_add_clock : forall fs p s t n r,
  evaluate (p, s) = (SOME TimeOut, t) /\
  (ltree fs (mrec h_prog (h_prog (p, bst s)) : ptree a) : ptree a) = FUNPOW Tau n (Ret r) /\
  FST fs = ffi_state_oracle (panSem.ffi s) /\ SND fs = ffi_state_ffi_state (panSem.ffi s) ->
  exists k q t', evaluate (p, set_clock (panSem.clock s + k) s) = (q, t') /\
    r = inr (q, bst t') /\ q <> SOME TimeOut /\
    exists l, io_events (panSem.ffi t') = io_events (panSem.ffi t) ++ l.
Proof.
  intros [f st] p s t n r (HE & HL & Hf & Hs). cbn in Hf, Hs. subst. exists (n + 2).
  destruct (evaluate (p, set_clock (panSem.clock s + (n + 2)) s)) as [q t'] eqn:HE'. exists q, t'.
  pose proof (nondiv_no_TimeOut _ _ _ _ _ _ _ HL HE' ltac:(lia)) as Hr.
  destruct (term_ltree _ _ _ _ _ HE' Hr) as [m HL']. rewrite HL in HL'.
  apply FUNPOW_Tau_Ret_eq in HL' as [_ ->]. split; [reflexivity|]. split; [reflexivity|]. split; [exact Hr|].
  rewrite <- (panProps.set_clock_id s) in HE.
  destruct (evaluate_sim _ _ _ _ HE) as (m1 & c1 & l1 & T1 & R1 & _ & Hi1 & Hc1 & _ & _ & Ht1 & _).
  destruct (evaluate_sim _ _ _ _ HE') as (m2 & c2 & l2 & T2 & R2 & _ & Hi2 & Hc2 & _ & _ & _ & HR2).
  destruct (N.le_ge_cases m1 m2) as [L|L].
  - destruct (run_det _ _ _ _ _ _ _ _ R1 _ _ _ _ _ R2 L) as (c & l & -> & _ & _).
    exists l. unfold ios in *. rewrite Hi2, Hi1, app_assoc. reflexivity.
  - destruct (run_det _ _ _ _ _ _ _ _ R2 _ _ _ _ _ R1 L) as (c & l & -> & _ & R).
    rewrite (HR2 Hr) in R. apply run_Ret_inv in R as (_ & _ & -> & _). exists [].
    unfold ios in *. rewrite Hi2, Hi1, !app_nil_r. reflexivity.
Qed.

(** The events of any run are a prefix of those of the tree. *)
Lemma evaluate_LPREFIX p s k :
  LPREFIX (fromList (ios (SND (evaluate (p, set_clock k s)))))
    (LAPPEND (fromList (ios s)) (trace_prefix (fs_of s) (mrec h_prog (h_prog (p, bst s))))).
Proof.
  destruct (evaluate (p, set_clock k s)) as [r t] eqn:HE.
  destruct (evaluate_sim _ _ _ _ HE) as (m & c & l & T & R & _ & Hi & _). cbn [SND].
  apply LPREFIX_APPEND. exists (trace_prefix (orc s, fst_of t) T). apply run_trace in R.
  change (ios (set_clock k s)) with (ios s) in Hi. rewrite Hi, <- LAPPEND_fromList, LAPPEND_ASSOC. f_equal. exact R.
Qed.

(*! HOL "cakeml/pancake/proofs/pan_itreeEquivProofScript.sml" "timeout_div_LPREFIX" *)
Theorem timeout_div_LPREFIX : forall p s t,
  evaluate (p, s) = (SOME TimeOut, t) /\ div (fs_of s) (mrec h_prog (h_prog (p, bst s))) ->
  LPREFIX (fromList (io_events (panSem.ffi t)))
    (LAPPEND (fromList (io_events (panSem.ffi s)))
       (trace_prefix (fs_of s) (mrec h_prog (h_prog (p, bst s)) : ptree a))).
Proof.
  intros p s t [HE _]. pose proof (evaluate_LPREFIX p s (panSem.clock s)) as H.
  rewrite panProps.set_clock_id, HE in H. exact H.
Qed.

Lemma isPREFIX_ex {A} `{EqDecision A} (l1 l2 : list A) : is_true (isPREFIX l1 l2) -> exists l, l2 = l1 ++ l.
Proof.
  revert l2. induction l1 as [|x l1 IH]; intros l2 K; [exists l2; reflexivity|].
  destruct l2 as [|y l2]; [discriminate K|]. cbn in K. apply andb_prop in K as [E K].
  apply (proj1 (bool_decide_spec _)) in E as ->. destruct (IH _ K) as [l ->]. exists l. reflexivity.
Qed.

Lemma bounded_mono_const (f : N -> N) b : (forall i j, i <= j -> f i <= f j) -> (forall i, f i <= b) ->
  exists k', forall k, k' <= k -> f k = f k'.
Proof.
  intros Hm Hb. assert (G : forall d k0, b - f k0 <= d -> exists k', forall k, k' <= k -> f k = f k').
  { induction d as [|d IH] using N.peano_ind; intros k0 Hd.
    - exists k0. intros k L. pose proof (Hm _ _ L). pose proof (Hb k). lia.
    - destruct (classic (exists k, k0 <= k /\ f k <> f k0)) as [(k & L & E)|K].
      + apply (IH k). pose proof (Hm _ _ L). lia.
      + exists k0. intros k L. apply NNPP. eauto. }
  exact (G _ 0 (N.le_refl _)).
Qed.

(*! HOL "cakeml/pancake/proofs/pan_itreeEquivProofScript.sml" "not_less_opt_lemma" *)
Theorem not_less_opt_lemma : forall n (prog0 : prog a) s,
  (forall k, ~ less_opt n (SOME (LENGTH (io_events (panSem.ffi (SND (evaluate (prog0, set_clock k s)))))))) ->
  exists k', forall k, k' <= k ->
    LENGTH (io_events (panSem.ffi (SND (evaluate (prog0, set_clock k s))))) =
    LENGTH (io_events (panSem.ffi (SND (evaluate (prog0, set_clock k' s))))).
Proof.
  intros n p s H.
  apply (bounded_mono_const (fun k => LENGTH (io_events (panSem.ffi (SND (evaluate (p, set_clock k s)))))) n).
  - intros i j L.
    destruct (evaluate (p, set_clock i s)) as [r1 t1] eqn:E1. destruct (evaluate (p, set_clock j s)) as [r2 t2] eqn:E2.
    pose proof (panProps.evaluate_add_clock_io_events_mono p (set_clock i s) (j - i)) as M.
    rewrite panProps.set_clock_set_clock in M. cbn [panSem.clock set_clock] in M.
    replace (i + (j - i)) with j in M by lia. rewrite E1, E2 in M. cbn [SND] in *.
    apply isPREFIX_ex in M as [l ->]. rewrite LENGTH_app. lia.
  - intros k. specialize (H k). unfold less_opt in H. apply N.nlt_ge. intros L. apply H. apply N.ltb_lt, L.
Qed.

(** ** Runs without events *)

(*! HOL "cakeml/pancake/proofs/pan_itreeEquivProofScript.sml" "mrec_FUNPOW_Ret_evaluate" *)
Theorem mrec_FUNPOW_Ret_evaluate : forall p (s : bstate a) n res (t : bstate a),
  mrec h_prog (h_prog (p, s)) = FUNPOW Tau n (Ret (inr (res, t))) ->
  exists k k', (forall g : ffi_state ffi_t, evaluate (p, ext s k g) = (res, ext t k' g)) /\ k' <= k /\
    res <> SOME TimeOut /\ (forall fe, res <> SOME (FinalFFI fe)).
Proof.
  intros p s n res t HT.
  assert (G : forall B (g : ffi_state B), exists k', evaluate (p, ext s (n + 2) g) = (res, ext t k' g) /\
    k' <= n + 2 /\ res <> SOME TimeOut /\ (forall fe, res <> SOME (FinalFFI fe))).
  { intros B g. destruct (evaluate (p, ext s (n + 2) g)) as [r u] eqn:HE.
    destruct (evaluate_sim _ _ _ _ HE) as (m & c & l & T' & R & Ho & Hi & Hc & Hl & Hn & Ht & HR).
    replace (bst (ext s (n + 2) g)) with s in R by (destruct s; reflexivity). rewrite HT in R.
    change (panSem.clock (ext s (n + 2) g)) with (n + 2) in Hc.
    pose proof (run_FUNPOW (orc (ext s (n + 2) g)) n (fst_of (ext s (n + 2) g)) (Ret (inr (res, t)))) as R0.
    assert (Hr : r <> SOME TimeOut).
    { intros E. rewrite (Ht E) in Hc. destruct (run_det _ _ _ _ _ _ _ _ R0 _ _ _ _ _ R ltac:(lia)) as (? & ? & _ & _ & R1).
      apply run_Ret_inv in R1 as (E1 & _). lia. }
    assert (L : n <= m).
    { rewrite (HR Hr) in R. destruct (N.le_ge_cases n m) as [L|L]; [exact L|].
      destruct (run_det _ _ _ _ _ _ _ _ R _ _ _ _ _ R0 L) as (? & ? & _ & _ & R1). apply run_Ret_inv in R1 as (E & _). lia. }
    destruct (run_det _ _ _ _ _ _ _ _ R0 _ _ _ _ _ R L) as (c1 & l1 & -> & -> & R1).
    apply run_Ret_inv in R1 as (Em & -> & -> & Ef & ET).
    rewrite (HR Hr) in ET. apply (proj1 (Ret_11 _ _)) in ET. injection ET as -> <-.
    assert (Hf : forall fe, res <> SOME (FinalFFI fe)) by (intros fe E; discriminate (Hn fe E)).
    assert (Eg : panSem.ffi u = g).
    { destruct u as [? ? ? ? ? ? ? ? ? ? [o1 s1 i1] ? ?], g as [o2 s2 i2]. unfold orc, fst_of, ios in *.
      cbn in *. rewrite app_nil_r in Hi. congruence. }
    exists (panSem.clock u). split; [|split; [exact (evaluate_clock _ _ _ _ HE)|auto]].
    f_equal. destruct u. cbn in *. subst. reflexivity. }
  destruct (classic (inhabited (ffi_state ffi_t))) as [[g0]|Hno].
  - destruct (G _ g0) as (k' & HE & L & Hr & Hf). exists (n + 2), k'. split; [|auto].
    intros g. exact (evaluate_ffi_indep _ _ _ _ g HE eq_refl Hf).
  - destruct (G unit (mk_ffi_state (fun _ _ _ _ => Oracle_final FFI_failed) tt [])) as (k' & _ & _ & Hr & Hf).
    exists 0, 0. split; [intros g; destruct (Hno (inhabits g))|]. split; [lia|auto].
Qed.

(*! HOL "cakeml/pancake/proofs/pan_itreeEquivProofScript.sml" "mrec_Ret_evaluate" *)
Theorem mrec_Ret_evaluate : forall p (s : bstate a) res (t : bstate a),
  mrec h_prog (h_prog (p, s)) = Ret (inr (res, t)) ->
  exists k k', forall g : ffi_state ffi_t,
    evaluate (p, ext s k g) = (res, ext t k' g) /\
    res <> SOME TimeOut /\ (forall fe, res <> SOME (FinalFFI fe)) /\ k' <= k.
Proof.
  intros p s res t H. destruct (mrec_FUNPOW_Ret_evaluate p s 0 res t H) as (k & k' & HE & L & Hr & Hf).
  exists k, k'. auto.
Qed.

(*! HOL "cakeml/pancake/proofs/pan_itreeEquivProofScript.sml" "LFINITE_LAPPEND_EQ_NIL" *)
Theorem LFINITE_LAPPEND_EQ_NIL : forall {A} (ll l1 : llist A), LFINITE ll -> (LAPPEND ll l1 = ll <-> l1 = LNIL).
Proof.
  intros A ll l1 H. split; [apply LFINITE_LAPPEND_IMP_NIL, H|]. intros ->. apply LFINITE_fromList_ex in H as [xs ->].
  change (@LNIL A) with (fromList (@nil A)). rewrite LAPPEND_fromList, app_nil_r. reflexivity.
Qed.

(*! HOL "cakeml/pancake/proofs/pan_itreeEquivProofScript.sml" "mrec_Vis_no_trace_lemma" *)
Theorem mrec_Vis_no_trace_lemma : forall fs p s n (e : ev) (g : answer a -> ptree a) X,
  mrec h_prog (h_prog (p, bst s)) = FUNPOW Tau n (Vis e g) /\
  (forall k, io_events (panSem.ffi s) =
     io_events (panSem.ffi (SND (evaluate (p, set_clock (k + panSem.clock s) s))))) /\
  FST fs = ffi_state_oracle (panSem.ffi s) /\ SND fs = ffi_state_ffi_state (panSem.ffi s) /\ panSem.clock s = 0 /\
  (FST fs) (FST e) (SND fs) (FST (SND e)) (SND (SND e)) = X ->
  (exists f l, X = Oracle_return f l /\ LENGTH (SND (SND e)) <> LENGTH l) \/ (exists f, X = Oracle_final f).
Proof.
  intros [f st] p s n [nm [c ws]] g X (HT & Hio & Hf & Hs & Hc & <-). cbn [FST SND fst snd] in *. subst f st.
  destruct (evaluate (p, set_clock (n + 3) s)) as [res t] eqn:HE.
  destruct (vis_run _ _ _ _ _ _ _ HT HE) as [[l Hl] _].
  specialize (Hio (n + 3)). rewrite Hc, N.add_0_r, HE in Hio. cbn [SND snd] in Hio.
  unfold ios in Hl. rewrite <- Hio in Hl. rewrite <- (app_nil_r (io_events (panSem.ffi s))) in Hl at 1.
  apply app_inv_head in Hl. symmetry in Hl. apply app_eq_nil in Hl as [Hl _].
  unfold visit, orc, fst_of in Hl. destruct (ffi_state_oracle (panSem.ffi s) nm _ c ws) as [st' ws'|o]; [left|right; eauto].
  exists st', ws'. split; [reflexivity|]. destruct (N.eqb_spec (LENGTH ws) (LENGTH ws')); [discriminate Hl|assumption].
Qed.

(*! HOL "cakeml/pancake/proofs/pan_itreeEquivProofScript.sml" "evaluate_mrec_FUNPOW_Ret_io_events" *)
Theorem evaluate_mrec_FUNPOW_Ret_io_events : forall p s0 res t (s : bstate a) k (g : ffi_state ffi_t),
  evaluate (p, s0) = (res, t) /\ s0 = ext s k g /\ io_events (panSem.ffi t) = io_events g /\
  (forall fe, res <> SOME (FinalFFI fe)) /\ res <> SOME TimeOut ->
  exists n, mrec h_prog (h_prog (p, s)) = FUNPOW Tau n (Ret (inr (res, bst t))).
Proof.
  intros p s0 res t s k g (HE & -> & Hio & Hf & Hr).
  destruct (evaluate_sim _ _ _ _ HE) as (n & c & l & T' & R & _ & Hi & _ & Hl & _ & _ & HR).
  rewrite bst_ext, (HR Hr) in R. exists n. refine (run_silent _ _ _ _ _ _ _ _ R (Hl _ Hf)).
  unfold ios in Hi. rewrite Hio in Hi. change (panSem.ffi (ext s k g)) with g in Hi.
  rewrite <- (app_nil_r (io_events g)) in Hi at 1. apply app_inv_head in Hi. auto.
Qed.

(*! HOL "cakeml/pancake/proofs/pan_itreeEquivProofScript.sml" "evaluate_mrec_FUNPOW_Ret" *)
Theorem evaluate_mrec_FUNPOW_Ret : forall p s res t,
  evaluate (p, s) = (res, t) /\ panSem.ffi t = panSem.ffi s /\
  (forall fe, res <> SOME (FinalFFI fe)) /\ res <> SOME TimeOut ->
  exists n, mrec h_prog (h_prog (p, bst s)) = FUNPOW Tau n (Ret (inr (res, bst t))).
Proof.
  intros p s res t (HE & Hf & Hn & Hr).
  apply (evaluate_mrec_FUNPOW_Ret_io_events p s res t (bst s) (panSem.clock s) (panSem.ffi s)).
  rewrite Hf. repeat split; auto. destruct s; reflexivity.
Qed.

(*! HOL "cakeml/pancake/proofs/pan_itreeEquivProofScript.sml" "mrec_Vis_nondiv_lemma" *)
Theorem mrec_Vis_nondiv_lemma : forall fs p s n (e : ev) (g : answer a -> ptree a),
  mrec h_prog (h_prog (p, bst s)) = FUNPOW Tau n (Vis e g) /\
  (forall k, io_events (panSem.ffi s) =
     io_events (panSem.ffi (SND (evaluate (p, set_clock (k + panSem.clock s) s))))) /\
  FST fs = ffi_state_oracle (panSem.ffi s) /\ SND fs = ffi_state_ffi_state (panSem.ffi s) /\ panSem.clock s = 0 ->
  ~ div fs (mrec h_prog (h_prog (p, bst s))).
Proof.
  intros fs p s n e g (HT & Hio & Hf & Hs & Hc) HD.
  destruct (div_imp_timeout fs p s (conj HD (conj Hf Hs)) (n + 3)) as [t HE].
  destruct (vis_run _ _ _ _ _ _ _ HT HE) as [_ K].
  specialize (Hio (n + 3)). rewrite Hc, N.add_0_r, HE in Hio. destruct (K (eq_sym Hio)) as [fe E]. discriminate E.
Qed.

(*! HOL "cakeml/pancake/proofs/pan_itreeEquivProofScript.sml" "div_no_trace_LNIL" *)
Theorem div_no_trace_LNIL : forall fs p s,
  div fs (mrec h_prog (h_prog (p, bst s)) : ptree a) /\
  (forall k, io_events (panSem.ffi s) =
     io_events (panSem.ffi (SND (evaluate (p, set_clock (k + panSem.clock s) s))))) /\
  FST fs = ffi_state_oracle (panSem.ffi s) /\ SND fs = ffi_state_ffi_state (panSem.ffi s) /\ panSem.clock s = 0 ->
  trace_prefix fs (mrec h_prog (h_prog (p, bst s))) = LNIL.
Proof.
  intros fs p s (HD & Hio & Hf & Hs & Hc).
  destruct (itree_shape (mrec h_prog (h_prog (p, bst s)))) as [(n & r & E)|[(n & e & g & E)|E]].
  - exfalso. rewrite E in HD. apply (HD n r). etransitivity; [apply ltree_FUNPOW_Tau|]. f_equal. apply ltree_Ret.
  - destruct (mrec_Vis_nondiv_lemma fs p s n e g ltac:(auto) HD).
  - rewrite E. apply trace_prefix_spin.
Qed.

(** A diverging program reaches every position of its trace with some clock. *)
Lemma div_reach p s i x :
  div (fs_of s) (mrec h_prog (h_prog (p, bst s))) ->
  LNTH i (trace_prefix (fs_of s) (mrec h_prog (h_prog (p, bst s)))) = SOME x ->
  exists k0, forall k, k0 <= k -> LENGTH (ios s) + i < LENGTH (ios (SND (evaluate (p, set_clock k s)))).
Proof.
  intros HD H. destruct (trace_reach_nth _ _ _ _ _ H) as (n & c & l & st' & T & R & L).
  exists (n + 1). intros k Hk. destruct (div_imp_timeout _ p s (conj HD (conj eq_refl eq_refl)) k) as [t HE].
  rewrite HE. cbn [SND snd]. destruct (evaluate_sim _ _ _ _ HE) as (m & c1 & l1 & T1 & R1 & _ & Hi & Hc & _ & _ & Ht & _).
  rewrite (Ht eq_refl) in Hc. change (panSem.clock (set_clock k s)) with k in Hc.
  destruct (run_det _ _ _ _ _ _ _ _ R _ _ _ _ _ R1 ltac:(lia)) as (c2 & l2 & -> & _ & _).
  change (ios (set_clock k s)) with (ios s) in Hi. rewrite Hi, !LENGTH_app. lia.
Qed.

(*! HOL "cakeml/pancake/proofs/pan_itreeEquivProofScript.sml" "bounded_trace_eq" *)
Theorem bounded_trace_eq : forall p s,
  (forall k', io_events (panSem.ffi (SND (evaluate (p, s)))) =
     io_events (panSem.ffi (SND (evaluate (p, set_clock (k' + panSem.clock s) s))))) /\
  div (fs_of s) (mrec h_prog (h_prog (p, bst s))) ->
  LAPPEND (fromList (io_events (panSem.ffi s))) (trace_prefix (fs_of s) (mrec h_prog (h_prog (p, bst s)))) =
  fromList (io_events (panSem.ffi (SND (evaluate (p, s))))).
Proof.
  intros p s [Hio HD]. symmetry. pose proof (evaluate_LPREFIX p s (panSem.clock s)) as HP.
  rewrite panProps.set_clock_id in HP. apply LPREFIX_pfx in HP. fold (ios s) in *.
  apply llist_ext_LNTH. intros i. unfold ios in HP at 1.
  destruct (LNTH i (fromList (io_events (panSem.ffi (SND (evaluate (p, s))))))) as [x|] eqn:E1.
  { symmetry. apply HP, E1. }
  destruct (LNTH i (LAPPEND (fromList (ios s)) _)) as [x|] eqn:E2; [exfalso|reflexivity].
  rewrite LNTH_fromList in E1. destruct (N.ltb_spec i (LENGTH (io_events (panSem.ffi (SND (evaluate (p, s))))))) as [L|L]; [discriminate E1|].
  destruct (evaluate_ios p s _ _ (surjective_pairing _)) as [l El]. fold (ios (snd (evaluate (p, s)))) in L.
  rewrite El, LENGTH_app in L. rewrite LNTH_LAPPEND, LLENGTH_fromList' in E2.
  destruct (N.ltb_spec i (LENGTH (ios s))) as [L'|L']; [lia|].
  destruct (div_reach p s _ _ HD E2) as [k0 K]. specialize (K (k0 + panSem.clock s) ltac:(lia)).
  specialize (Hio k0).
  match type of Hio with _ = io_events (panSem.ffi ?u) => change (ios u) with (io_events (panSem.ffi u)) in K end.
  rewrite <- Hio in K. change (io_events (panSem.ffi (SND (evaluate (p, s))))) with (ios (snd (evaluate (p, s)))) in K.
  rewrite El, LENGTH_app in K. lia.
Qed.

(** ** The behaviours *)

#[local] Instance behaviour_inhabited : Inhabited behaviour := Fail.

(*! HOL "cakeml/pancake/proofs/pan_itreeEquivProofScript.sml" "evaluate_behaviour_def" *)
Definition evaluate_behaviour (ps : prog a * panSem.state a ffi_t) : behaviour :=
  let '(prog0, s) := ps in
  if classical_dec (exists k,
       match FST (evaluate (prog0, set_clock k s)) with
       | SOME TimeOut => False
       | SOME (FinalFFI _) => False
       | SOME (Return _) => False
       | _ => True
       end)
  then Fail
  else
    match some (fun res : behaviour => exists k t r outcome,
             evaluate (prog0, set_clock k s) = (r, t) /\
             match r with
             | SOME (FinalFFI e) => outcome = FFI_outcome e
             | SOME (Return _) => outcome = Success
             | _ => False
             end /\
             res = Terminate outcome (io_events (panSem.ffi t))) with
    | SOME res => res
    | NONE =>
        Diverge (build_lprefix_lub
                   (IMAGE (fun k => fromList (io_events (panSem.ffi (SND (evaluate (prog0, set_clock k s))))))
                          UNIV))
    end.

(*! HOL "cakeml/pancake/proofs/pan_itreeEquivProofScript.sml" "itree_behaviour_def" *)
Definition itree_behaviour (pre : list io_event) fs (ps : prog a * bstate a) : behaviour :=
  let '(prog0, s) := ps in
  let trace := trace_prefix0 fs (itree_evaluate (prog0, s)) in
  match some (fun r => exists n (s' : bstate a), (ltree fs (mrec h_prog (h_prog (prog0, s))) : ptree a) = FUNPOW Tau n (Ret (inr (r, s')))) with
  | SOME r =>
      match r with
      | SOME (FinalFFI e) =>
          match toList trace with
          | NONE => Fail
          | SOME io => Terminate (FFI_outcome e) (pre ++ io)
          end
      | SOME (Return _) =>
          match toList trace with
          | NONE => Fail
          | SOME io => Terminate Success (pre ++ io)
          end
      | _ => Fail
      end
  | NONE => Diverge (LAPPEND (fromList pre) trace)
  end.

Lemma some_unique {A} `{Inhabited A} (P : A -> Prop) x : P x -> (forall y, P y -> y = x) -> some P = SOME x.
Proof.
  intros Hx Hu. unfold some. destruct (classical_dec _) as [K|K]; [|destruct K; eauto].
  f_equal. apply Hu, select_spec, K.
Qed.
Lemma some_none {A} `{Inhabited A} (P : A -> Prop) : (forall y, ~ P y) -> some P = NONE.
Proof. intros H'. unfold some. destruct (classical_dec _) as [[x K]|_]; [destruct (H' x K)|reflexivity]. Qed.

(** All runs that do not time out have the same result and events. *)
Lemma term_unique p s k1 r1 t1 k2 r2 t2 :
  evaluate (p, set_clock k1 s) = (r1, t1) -> r1 <> SOME TimeOut ->
  evaluate (p, set_clock k2 s) = (r2, t2) -> r2 <> SOME TimeOut -> r2 = r1 /\ io_events (panSem.ffi t2) = io_events (panSem.ffi t1).
Proof.
  intros E1 H1 E2 H2. destruct (term_ltree _ _ _ _ _ E1 H1) as [n1 L1]. destruct (term_ltree _ _ _ _ _ E2 H2) as [n2 L2].
  rewrite L1 in L2. apply FUNPOW_Tau_Ret_eq in L2 as [_ L2]. split; [congruence|].
  destruct (term_sim _ _ _ _ _ E1 H1) as (m1 & c1 & l1 & R1 & _ & I1 & _).
  destruct (term_sim _ _ _ _ _ E2 H2) as (m2 & c2 & l2 & R2 & _ & I2 & _).
  apply run_trace_Ret in R1, R2. rewrite R1 in R2. apply (f_equal toList) in R2. rewrite !toList_fromList in R2.
  unfold ios in *. congruence.
Qed.

(*! HOL "cakeml/pancake/proofs/pan_itreeEquivProofScript.sml" "evaluate_to_itree" *)
Theorem evaluate_to_itree : forall (prog0 : prog a) s,
  evaluate_behaviour (prog0, s) = itree_behaviour (io_events (panSem.ffi s)) (fs_of s) (prog0, bst s).
Proof.
  intros p s. unfold evaluate_behaviour, itree_behaviour. rewrite trace_prefix0_eq_trace_prefix. cbv zeta.
  destruct (classic (exists k r t, evaluate (p, set_clock k s) = (r, t) /\ r <> SOME TimeOut)) as [(k & r & t & HE & Hr)|HN].
  - (* the program terminates *)
    destruct (term_sim _ _ _ _ _ HE Hr) as (m & c & l & R & _ & Hi & _). apply run_trace_Ret in R.
    unfold orc, fst_of in R. rewrite R, toList_fromList.
    destruct (term_ltree _ _ _ _ _ HE Hr) as [n HL].
    rewrite (some_unique _ r) by
      (first [ exists n, (bst t); exact HL
             | intros r' (n' & s' & HL'); rewrite HL in HL'; apply FUNPOW_Tau_Ret_eq in HL' as [_ HL']; congruence ]).
    unfold ios in Hi. rewrite <- Hi.
    assert (HB : forall k', FST (evaluate (p, set_clock k' s)) = SOME TimeOut \/ FST (evaluate (p, set_clock k' s)) = r).
    { intros k'. destruct (evaluate (p, set_clock k' s)) as [r' t'] eqn:HE'. cbn [FST fst].
      destruct (classic (r' = SOME TimeOut)) as [E|E]; [auto|right]. exact (proj1 (term_unique _ _ _ _ _ _ _ _ HE Hr HE' E)). }
    assert (HF : match r with SOME (FinalFFI _) | SOME (Return _) => False | _ => True end -> exists k,
       match FST (evaluate (p, set_clock k s)) with
       | SOME TimeOut => False | SOME (FinalFFI _) => False | SOME (Return _) => False | _ => True end).
    { intros K. exists k. rewrite HE. cbn [FST fst]. destruct r as [[]|]; auto. }
    assert (HU : forall oc, match r with SOME (FinalFFI e) => oc = FFI_outcome e | SOME (Return _) => oc = Success | _ => False end ->
      some (fun res : behaviour => exists k t r outcome, evaluate (p, set_clock k s) = (r, t) /\
             match r with SOME (FinalFFI e) => outcome = FFI_outcome e | SOME (Return _) => outcome = Success | _ => False end /\
             res = Terminate outcome (io_events (panSem.ffi t))) = SOME (Terminate oc (io_events (panSem.ffi t)))).
    { intros oc Hoc. apply some_unique; [exists k, t, r, oc; auto|].
      intros y (k' & t' & r' & oc' & HE' & Hoc' & ->).
      assert (Hr' : r' <> SOME TimeOut) by (intros ->; exact Hoc').
      destruct (term_unique _ _ _ _ _ _ _ _ HE Hr HE' Hr') as [-> ->]. f_equal. destruct r as [[]|]; try contradiction; congruence. }
    destruct (classical_dec _) as [K|K].
    + destruct K as [k' K]. destruct (HB k') as [E|E]; rewrite E in K; [destruct K|]. destruct r as [[]|]; tauto || reflexivity.
    + destruct r as [[]|]; try (destruct (K (HF Logic.I))); rewrite (HU _ eq_refl); reflexivity.
  - (* it diverges *)
    assert (HT : forall k, exists t, evaluate (p, set_clock k s) = (SOME TimeOut, t)).
    { intros k. destruct (evaluate (p, set_clock k s)) as [r t] eqn:HE. exists t. f_equal. apply NNPP. intros Hr. apply HN.
      exists k, r, t. auto. }
    destruct (classical_dec _) as [[k K]|_]; [destruct (HT k) as [t E]; rewrite E in K; destruct K|].
    rewrite some_none by (intros y (k & t & r & oc & HE & K & _); destruct (HT k) as [t' E]; rewrite E in HE;
      injection HE as <- _; exact K).
    rewrite some_none by (intros r (n & s' & HL); apply nondiv_imp_evaluate in HL as (k & t' & HE & _ & Hr);
      apply HN; exists k, r, t'; auto).
    f_equal. symmetry. apply (proj1 (build_prefix_lub_intro _ _ (panProps.evaluate_io_events_lprefix_chain p s))).
    assert (HD : div (fs_of s) (mrec h_prog (h_prog (p, bst s)))).
    { intros n r HL. pose proof (HT (n + 2)) as [t HE]. exact (nondiv_no_TimeOut _ _ _ _ _ _ _ HL HE (N.le_refl _) eq_refl). }
    split.
    + intros ll K. apply IN_IMAGE in K as (k & -> & _). apply evaluate_LPREFIX.
    + intros ub Hub. apply LPREFIX_pfx. intros i x Hx.
      assert (K : exists k, i < LENGTH (ios (SND (evaluate (p, set_clock k s))))).
      { rewrite LNTH_LAPPEND, LLENGTH_fromList' in Hx. fold (ios s) in *. destruct (N.ltb_spec i (LENGTH (ios s))) as [L|L].
        - exists 0. destruct (evaluate_ios p (set_clock 0 s) _ _ (surjective_pairing _)) as [l0 E].
          change (SND (evaluate (p, set_clock 0 s))) with (snd (evaluate (p, set_clock 0 s))).
          rewrite E, LENGTH_app. change (ios (set_clock 0 s)) with (ios s). lia.
        - destruct (div_reach p s _ _ HD Hx) as [k K]. exists k. specialize (K k (N.le_refl k)). lia. }
      destruct K as [k K].
      assert (Hy : LNTH i (fromList (ios (SND (evaluate (p, set_clock k s))))) =
                   SOME (EL i (ios (SND (evaluate (p, set_clock k s)))))).
      { rewrite LNTH_fromList, (proj2 (N.ltb_lt _ _) K). reflexivity. }
      pose proof (proj1 (LPREFIX_pfx _ _) (evaluate_LPREFIX p s k) _ _ Hy) as Hx'. unfold ios in Hx' at 1. rewrite Hx in Hx'.
      injection Hx' as ->. refine (proj1 (LPREFIX_pfx _ _) (Hub _ _) _ _ Hy). apply IN_IMAGE. exists k. split; [reflexivity|exact Logic.I].
Qed.

End Equiv.
