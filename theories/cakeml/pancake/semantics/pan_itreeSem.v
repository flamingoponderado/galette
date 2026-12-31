(** * CakeML Pancake [pan_itreeSem]: an interaction-tree semantics

    Port of [cakeml/pancake/semantics/pan_itreeSemScript.sml]: the state
    [bstate] ([panSem]'s without the clock and the FFI state), the handlers
    [h_prog_*], [mrec], [itree_evaluate], the conversions [ext]/[bst], the
    equations of [mrec h_prog], and [ltree], [comp_ffi], [div] and
    [trace_prefix], which run a tree against an FFI oracle.

    - Fields of [bstate] have the names of [panSem.state]'s; this file refers
      to the latter as [panSem.locals], ....  HOL's [s with f := v] is
      [set_<f> v s] here too.
    - HOL's sum injections [INL]/[INR] are [inl]/[inr].
    - [eval] recurses structurally, as in [panSem]; [eval_def] is HOL's
      equation.
    - Conjunctions such as HOL's [ext_access] keep HOL's order.
    - The conjunctions that HOL's ML code builds from other theorems
      ([kvar_defs2], [h_prog_simple_defs], [mrec_prog_simps],
      [mrec_prog_nonrec], ...) are written out.
    - Definitions have HOL's inferred types: the handlers are general in the
      types of the programs, answers, events and results that they do not
      use, [is_valid_value] in the width of the value, and [trace_prefix0]
      and [ltree] in the types of answers and events. *)

From Galette Require Import Base Classical.
From Galette.HOL.src.num.theories Require Import arithmetic While.
From Galette.HOL.src.list.src Require Import list rich_list.
From Galette.HOL.src.list.src.list Require Import extra.
From Galette.HOL.src.coretypes Require Import option pair.
From Galette.HOL.src.n_bit Require Import words alignment byte.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.pred_set.src Require Import pred_set.
From Galette.HOL.src.finite_maps Require Import finite_map alist.
From Galette.HOL.src.coalgebras Require Import itreeTau llist.
From Galette.HOL.src.coalgebras.llist Require Import lflatten.
From Galette.cakeml.basis.pure Require Import mlstring.
From Galette.cakeml.misc Require Import misc.
From Galette.cakeml.semantics.ffi Require Import ffi.
From Galette.cakeml.compiler.encoders.asm Require Import asm.
From Galette.cakeml.compiler.backend Require wordLang.
From Galette.cakeml.pancake Require Import panLang.
From Galette.cakeml.pancake.semantics Require Import panSem.
From Galette.cakeml.pancake.semantics Require panProps.
Open Scope N_scope.

(*! HOL "cakeml/pancake/semantics/pan_itreeSemScript.sml" "bstate" *)
Record bstate (a : N) : Type := mk_bstate {
  locals : fmap varname (v a);
  globals : fmap varname (v a);
  structs : list (stcname * struct_info);
  code : fmap funname (list (varname * shape) * (prog a * shape));
    (* arguments (with shape), body, return shape *)
  eshapes : fmap eid shape;
  memory : word a -> word_lab a;
  memaddrs : word a -> Prop;
  sh_memaddrs : word a -> Prop;
  be : bool;
  base_addr : word a;
  top_addr : word a
}.
Arguments mk_bstate {a}.
Arguments locals {a}. Arguments globals {a}. Arguments structs {a}.
Arguments code {a}. Arguments eshapes {a}. Arguments memory {a}.
Arguments memaddrs {a}. Arguments sh_memaddrs {a}. Arguments be {a}.
Arguments base_addr {a}. Arguments top_addr {a}.

Section Defs.
Context {a : N}.

(** HOL [s with f := x]. *)
Definition set_locals x (s : bstate a) := mk_bstate x s.(globals) s.(structs) s.(code) s.(eshapes) s.(memory) s.(memaddrs) s.(sh_memaddrs) s.(be) s.(base_addr) s.(top_addr).
Definition set_globals x (s : bstate a) := mk_bstate s.(locals) x s.(structs) s.(code) s.(eshapes) s.(memory) s.(memaddrs) s.(sh_memaddrs) s.(be) s.(base_addr) s.(top_addr).
Definition set_memory x (s : bstate a) := mk_bstate s.(locals) s.(globals) s.(structs) s.(code) s.(eshapes) x s.(memaddrs) s.(sh_memaddrs) s.(be) s.(base_addr) s.(top_addr).

(*! HOL "cakeml/pancake/semantics/pan_itreeSemScript.sml" "empty_locals_def" *)
Definition empty_locals (s : bstate a) : bstate a := set_locals FEMPTY s.

(*! HOL "cakeml/pancake/semantics/pan_itreeSemScript.sml" "set_var_def" *)
Definition set_var (v0 : varname) (value : v a) (s : bstate a) : bstate a :=
  set_locals (locals s |+ (v0, value)) s.

(*! HOL "cakeml/pancake/semantics/pan_itreeSemScript.sml" "set_global_def" *)
Definition set_global (v0 : varname) (value : v a) (s : bstate a) : bstate a :=
  set_globals (globals s |+ (v0, value)) s.

(*! HOL "cakeml/pancake/semantics/pan_itreeSemScript.sml" "set_kvar_def" *)
Definition set_kvar (vk : varkind) (v0 : varname) (value : v a) (s : bstate a) : bstate a :=
  match vk with Local => set_var v0 value s | Global => set_global v0 value s end.

(*! HOL "cakeml/pancake/semantics/pan_itreeSemScript.sml" "lookup_kvar_def" *)
Definition lookup_kvar (vk : varkind) (v0 : varname) (s : bstate a) : option (v a) :=
  match vk with Local => FLOOKUP (locals s) v0 | Global => FLOOKUP (globals s) v0 end.

(*! HOL "cakeml/pancake/semantics/pan_itreeSemScript.sml" "is_valid_value_def" *)
Definition is_valid_value {b : N} (s : bstate a) (vk : varkind) (v0 : varname) (value : v b) : bool :=
  match lookup_kvar vk v0 s with
  | SOME w => bool_decide (shape_of value = shape_of w)
  | NONE => false
  end.

(** Structural version; see [eval_def]. *)
Fixpoint eval (s : bstate a) (e : exp a) {struct e} : option (v a) :=
  match e with
  | Const w => SOME (ValWord w)
  | Var Local v => FLOOKUP (locals s) v
  | Var Global v => FLOOKUP (globals s) v
  | panLang.RStruct es =>
      match OPT_MMAP (eval s) es with SOME vs => SOME (RStruct vs) | NONE => NONE end
  | RField index e =>
      match eval s e with
      | SOME (RStruct vs) => if (index <? LENGTH vs)%N then SOME (EL index vs) else NONE
      | _ => NONE
      end
  | panLang.NStruct nm eflds =>
      let field_names := MAP fst eflds in
      match ALOOKUP (structs s) nm with
      | SOME info =>
          let '(field_names', field_shapes) := UNZIP (fields info) in
          if bool_decide (field_names' = field_names) then
            match OPT_MMAP (fun p => eval s (snd p)) eflds with
            | SOME field_vals =>
                if EVERY (fun '(s, v) => bool_decide (s = shape_of v)) (ZIP (field_shapes, field_vals))
                then SOME (NStruct nm (ZIP (field_names, field_vals)))
                else NONE
            | NONE => NONE
            end
          else NONE
      | NONE => NONE
      end
  | NField fld e =>
      match eval s e with
      | SOME (NStruct nm vflds) =>
          if negb (bool_decide (ALOOKUP (structs s) nm = NONE)) then ALOOKUP vflds fld else NONE
      | _ => NONE
      end
  | Load shape addr =>
      if is_wf_shape (structs s) shape then
        match eval s addr with
        | SOME (Val (Word w)) => mem_load shape w (memaddrs s) (memory s) (structs s)
        | _ => NONE
        end
      else NONE
  | Load32 addr =>
      match eval s addr with
      | SOME (Val (Word w)) =>
          match mem_load_32 (memory s) (memaddrs s) (be s) w with
          | NONE => NONE
          | SOME w => SOME (ValWord (w2w w))
          end
      | _ => NONE
      end
  | LoadByte addr =>
      match eval s addr with
      | SOME (Val (Word w)) =>
          match mem_load_byte (memory s) (memaddrs s) (be s) w with
          | NONE => NONE
          | SOME w => SOME (ValWord (w2w w))
          end
      | _ => NONE
      end
  | Op op es =>
      match OPT_MMAP (eval s) es with
      | SOME ws =>
          if EVERY (fun w => match w with Val (Word _) => true | _ => false end) ws
          then OPTION_MAP ValWord
                 (wordLang.word_op op (MAP (fun w => match w with Val (Word n) => n | _ => ARB end) ws))
          else NONE
      | _ => NONE
      end
  | Panop op es =>
      match OPT_MMAP (eval s) es with
      | SOME ws =>
          if EVERY (fun w => match w with Val (Word _) => true | _ => false end) ws
          then OPTION_MAP ValWord
                 (pan_op op (MAP (fun w => match w with Val (Word n) => n | _ => ARB end) ws))
          else NONE
      | _ => NONE
      end
  | Cmp cmp e1 e2 =>
      match eval s e1, eval s e2 with
      | SOME (Val (Word w1)), SOME (Val (Word w2)) =>
          SOME (ValWord (if word_cmp cmp w1 w2 then n2w 1 else n2w 0))
      | _, _ => NONE
      end
  | Shift sh e1 e2 =>
      match eval s e1, eval s e2 with
      | SOME (Val (Word w1)), SOME (Val (Word w2)) =>
          OPTION_MAP ValWord (wordLang.word_sh sh w1 (w2n w2))
      | _, _ => NONE
      end
  | BaseAddr => SOME (ValWord (base_addr s))
  | TopAddr => SOME (ValWord (top_addr s))
  | BytesInWord => SOME (ValWord bytes_in_word)
  end.

(*! HOL "cakeml/pancake/semantics/pan_itreeSemScript.sml" "eval_def" *)
Theorem eval_def :
  (forall (s : bstate a) w,
     eval s (Const w) = SOME (ValWord w)) /\
  (forall (s : bstate a) v,
     eval s (Var Local v) = FLOOKUP (locals s) v) /\
  (forall (s : bstate a) v,
     eval s (Var Global v) = FLOOKUP (globals s) v) /\
  (forall (s : bstate a) es,
     eval s (panLang.RStruct es) =
      match OPT_MMAP (eval s) es with SOME vs => SOME (RStruct vs) | NONE => NONE end) /\
  (forall (s : bstate a) index e,
     eval s (RField index e) =
      match eval s e with
      | SOME (RStruct vs) => if (index <? LENGTH vs)%N then SOME (EL index vs) else NONE
      | _ => NONE
      end) /\
  (forall (s : bstate a) nm eflds,
     eval s (panLang.NStruct nm eflds) =
      let '(field_names, field_exps) := UNZIP eflds in
      match ALOOKUP (structs s) nm with
      | SOME info =>
          let '(field_names', field_shapes) := UNZIP (fields info) in
          if bool_decide (field_names' = field_names) then
            match OPT_MMAP (eval s) field_exps with
            | SOME field_vals =>
                if EVERY (fun '(s, v) => bool_decide (s = shape_of v)) (ZIP (field_shapes, field_vals))
                then SOME (NStruct nm (ZIP (field_names, field_vals)))
                else NONE
            | NONE => NONE
            end
          else NONE
      | NONE => NONE
      end) /\
  (forall (s : bstate a) fld e,
     eval s (NField fld e) =
      match eval s e with
      | SOME (NStruct nm vflds) =>
          if negb (bool_decide (ALOOKUP (structs s) nm = NONE)) then ALOOKUP vflds fld else NONE
      | _ => NONE
      end) /\
  (forall (s : bstate a) shape addr,
     eval s (Load shape addr) =
      if is_wf_shape (structs s) shape then
        match eval s addr with
        | SOME (Val (Word w)) => mem_load shape w (memaddrs s) (memory s) (structs s)
        | _ => NONE
        end
      else NONE) /\
  (forall (s : bstate a) addr,
     eval s (Load32 addr) =
      match eval s addr with
      | SOME (Val (Word w)) =>
          match mem_load_32 (memory s) (memaddrs s) (be s) w with
          | NONE => NONE
          | SOME w => SOME (ValWord (w2w w))
          end
      | _ => NONE
      end) /\
  (forall (s : bstate a) addr,
     eval s (LoadByte addr) =
      match eval s addr with
      | SOME (Val (Word w)) =>
          match mem_load_byte (memory s) (memaddrs s) (be s) w with
          | NONE => NONE
          | SOME w => SOME (ValWord (w2w w))
          end
      | _ => NONE
      end) /\
  (forall (s : bstate a) op es,
     eval s (Op op es) =
      match OPT_MMAP (eval s) es with
      | SOME ws =>
          if EVERY (fun w => match w with Val (Word _) => true | _ => false end) ws
          then OPTION_MAP ValWord
                 (wordLang.word_op op (MAP (fun w => match w with Val (Word n) => n | _ => ARB end) ws))
          else NONE
      | _ => NONE
      end) /\
  (forall (s : bstate a) op es,
     eval s (Panop op es) =
      match OPT_MMAP (eval s) es with
      | SOME ws =>
          if EVERY (fun w => match w with Val (Word _) => true | _ => false end) ws
          then OPTION_MAP ValWord
                 (pan_op op (MAP (fun w => match w with Val (Word n) => n | _ => ARB end) ws))
          else NONE
      | _ => NONE
      end) /\
  (forall (s : bstate a) cmp e1 e2,
     eval s (Cmp cmp e1 e2) =
      match eval s e1, eval s e2 with
      | SOME (Val (Word w1)), SOME (Val (Word w2)) =>
          SOME (ValWord (if word_cmp cmp w1 w2 then n2w 1 else n2w 0))
      | _, _ => NONE
      end) /\
  (forall (s : bstate a) sh e1 e2,
     eval s (Shift sh e1 e2) =
      match eval s e1, eval s e2 with
      | SOME (Val (Word w1)), SOME (Val (Word w2)) =>
          OPTION_MAP ValWord (wordLang.word_sh sh w1 (w2n w2))
      | _, _ => NONE
      end) /\
  (forall (s : bstate a) ,
     eval s (BaseAddr) = SOME (ValWord (base_addr s))) /\
  (forall (s : bstate a) ,
     eval s (TopAddr) = SOME (ValWord (top_addr s))) /\
  (forall (s : bstate a) ,
     eval s (BytesInWord) = SOME (ValWord bytes_in_word)).
Proof.
  repeat split; intros; try reflexivity.
  cbn [eval]; rewrite UNZIP_MAP, OPT_MMAP_MAP; reflexivity.
Qed.

End Defs.

(** ** HOL's bundles of definitions

    The definitions of [panSem] and those above, paired for the simplifier. *)

Section Bundles.
Context {a : N} {ffi_t : Type}.

(*! HOL "cakeml/pancake/semantics/pan_itreeSemScript.sml" "empty_locals_defs" *)
Theorem empty_locals_defs :
  (forall (s : state a ffi_t), panSem.empty_locals s = panSem.set_locals FEMPTY s) /\
  (forall (s : bstate a), empty_locals s = set_locals FEMPTY s).
Proof. split; reflexivity. Qed.

(*! HOL "cakeml/pancake/semantics/pan_itreeSemScript.sml" "set_var_defs" *)
Theorem set_var_defs :
  (forall v0 value (s : state a ffi_t),
     panSem.set_var v0 value s = panSem.set_locals (panSem.locals s |+ (v0, value)) s) /\
  (forall v0 value (s : bstate a), set_var v0 value s = set_locals (locals s |+ (v0, value)) s).
Proof. split; reflexivity. Qed.

(*! HOL "cakeml/pancake/semantics/pan_itreeSemScript.sml" "set_global_defs" *)
Theorem set_global_defs :
  (forall v0 value (s : state a ffi_t),
     panSem.set_global v0 value s = panSem.set_globals (panSem.globals s |+ (v0, value)) s) /\
  (forall v0 value (s : bstate a), set_global v0 value s = set_globals (globals s |+ (v0, value)) s).
Proof. split; reflexivity. Qed.

(*! HOL "cakeml/pancake/semantics/pan_itreeSemScript.sml" "set_kvar_defs" *)
Theorem set_kvar_defs :
  (forall vk v0 value (s : state a ffi_t),
     panSem.set_kvar vk v0 value s =
     match vk with Local => panSem.set_var v0 value s | Global => panSem.set_global v0 value s end) /\
  (forall vk v0 value (s : bstate a),
     set_kvar vk v0 value s =
     match vk with Local => set_var v0 value s | Global => set_global v0 value s end).
Proof. split; reflexivity. Qed.

(*! HOL "cakeml/pancake/semantics/pan_itreeSemScript.sml" "lookup_kvar_defs" *)
Theorem lookup_kvar_defs :
  (forall vk v0 (s : state a ffi_t),
     panSem.lookup_kvar vk v0 s =
     match vk with Local => FLOOKUP (panSem.locals s) v0 | Global => FLOOKUP (panSem.globals s) v0 end) /\
  (forall vk v0 (s : bstate a),
     lookup_kvar vk v0 s =
     match vk with Local => FLOOKUP (locals s) v0 | Global => FLOOKUP (globals s) v0 end).
Proof. split; reflexivity. Qed.

(*! HOL "cakeml/pancake/semantics/pan_itreeSemScript.sml" "is_valid_value_defs" *)
Theorem is_valid_value_defs : forall {b c : N},
  (forall (s : state a ffi_t) vk v0 (value : v c),
     panSem.is_valid_value s vk v0 value =
     match panSem.lookup_kvar vk v0 s with NONE => false | SOME w => bool_decide (shape_of value = shape_of w) end) /\
  (forall (s : bstate a) vk v0 (value : v b),
     is_valid_value s vk v0 value =
     match lookup_kvar vk v0 s with NONE => false | SOME w => bool_decide (shape_of value = shape_of w) end).
Proof. intros. split; reflexivity. Qed.

(*! HOL "cakeml/pancake/semantics/pan_itreeSemScript.sml" "kvar_defs2" *)
Theorem kvar_defs2 : forall {b c : N} {F : Type},
  ((forall (s : state a F) vk v0 (value : v c),
      panSem.is_valid_value s vk v0 value =
      match panSem.lookup_kvar vk v0 s with NONE => false | SOME w => bool_decide (shape_of value = shape_of w) end) /\
   (forall (s : bstate a) vk v0 (value : v b),
      is_valid_value s vk v0 value =
      match lookup_kvar vk v0 s with NONE => false | SOME w => bool_decide (shape_of value = shape_of w) end)) /\
  ((forall vk v0 value (s : state a ffi_t),
      panSem.set_kvar vk v0 value s =
      match vk with Local => panSem.set_var v0 value s | Global => panSem.set_global v0 value s end) /\
   (forall vk v0 value (s : bstate a),
      set_kvar vk v0 value s =
      match vk with Local => set_var v0 value s | Global => set_global v0 value s end)) /\
  ((forall v0 value (s : state a ffi_t),
      panSem.set_var v0 value s = panSem.set_locals (panSem.locals s |+ (v0, value)) s) /\
   (forall v0 value (s : bstate a), set_var v0 value s = set_locals (locals s |+ (v0, value)) s)) /\
  ((forall v0 value (s : state a ffi_t),
      panSem.set_global v0 value s = panSem.set_globals (panSem.globals s |+ (v0, value)) s) /\
   (forall v0 value (s : bstate a), set_global v0 value s = set_globals (globals s |+ (v0, value)) s)) /\
  ((forall vk v0 (s : state a ffi_t),
      panSem.lookup_kvar vk v0 s =
      match vk with Local => FLOOKUP (panSem.locals s) v0 | Global => FLOOKUP (panSem.globals s) v0 end) /\
   (forall vk v0 (s : bstate a),
      lookup_kvar vk v0 s =
      match vk with Local => FLOOKUP (locals s) v0 | Global => FLOOKUP (globals s) v0 end)).
Proof. intros. repeat split; reflexivity. Qed.

End Bundles.

(*! HOL "cakeml/pancake/semantics/pan_itreeSemScript.sml" "ev" *)
Definition ev : Type := (ffiname * (list word8 * list word8))%type.

(** ** [mrec] *)

(*! HOL "cakeml/pancake/semantics/pan_itreeSemScript.sml" "mrec_def" *)
Definition mrec {A D E R} (rh : D -> itree A (D + E) A) : itree A (D + E) R -> itree A E R :=
  itree_iter (fun t => itree_CASE t
    (fun r => Ret (inr r))
    (fun t => Ret (inl t))
    (fun e k => match e with
                | inl d => Ret (inl (itree_bind (rh d) k))
                | inr e => Vis e (fun x => Ret (inl (k x)))
                end)).

Section Mrec.
Context {A D E R : Type}.
Variable rh : D -> itree A (D + E) A.

Lemma mrec_Ret (r : R) : mrec rh (Ret r) = Ret r.
Proof. unfold mrec. rewrite itree_iter_thm, itree_CASE_Ret, itree_bind_Ret. reflexivity. Qed.
Lemma mrec_Tau (u : itree A (D + E) R) : mrec rh (Tau u) = Tau (mrec rh u).
Proof. unfold mrec at 1. rewrite itree_iter_thm, itree_CASE_Tau, itree_bind_Ret. reflexivity. Qed.
Lemma mrec_Vis_inl seed (k : A -> itree A (D + E) R) :
  mrec rh (Vis (inl seed) k) = Tau (mrec rh (itree_bind (rh seed) k)).
Proof. unfold mrec at 1. rewrite itree_iter_thm, itree_CASE_Vis, itree_bind_Ret. reflexivity. Qed.
Lemma mrec_Vis_inr e (k : A -> itree A (D + E) R) :
  mrec rh (Vis (inr e) k) = Vis e (fun x => Tau (mrec rh (k x))).
Proof.
  unfold mrec at 1. rewrite itree_iter_thm, itree_CASE_Vis, itree_bind_Vis. f_equal.
  apply functional_extensionality; intros x. rewrite itree_bind_Ret. reflexivity.
Qed.

End Mrec.

(** The result types of [r], [u] and [k] are independent, as in HOL. *)
(*! HOL "cakeml/pancake/semantics/pan_itreeSemScript.sml" "mrec_simps" *)
Theorem mrec_simps : forall {A D E R1 R2 R3} (rh : D -> itree A (D + E) A)
    (r : R1) (u : itree A (D + E) R2) seed e (k : A -> itree A (D + E) R3),
  mrec rh (Ret r) = Ret r /\
  mrec rh (Tau u) = Tau (mrec rh u) /\
  mrec rh (Vis (inl seed) k) = Tau (mrec rh (itree_bind (rh seed) k)) /\
  mrec rh (Vis (inr e) k) = Vis e (fun x => Tau (mrec rh (k x))).
Proof. intros. rewrite mrec_Ret, mrec_Tau, mrec_Vis_inl, mrec_Vis_inr. auto. Qed.

(*! HOL "cakeml/pancake/semantics/pan_itreeSemScript.sml" "mrec_bind" *)
Theorem mrec_bind : forall {A D E} (rh : D -> itree A (D + E) A) (ht : itree A (D + E) A) (k : A -> itree A (D + E) A),
  mrec rh (itree_bind ht k) = itree_bind (mrec rh ht) (fun x => mrec rh (k x)).
Proof.
  intros. apply itree_strong_bisimulation.
  exists (fun x y =>
    (exists (ht : itree A (D + E) A) (k : A -> itree A (D + E) A), x = mrec rh (itree_bind ht k) /\ y = itree_bind (mrec rh ht) (fun x => mrec rh (k x))) \/
    (exists (ht : itree A (D + E) A) (k : A -> itree A (D + E) A), x = Tau (mrec rh (itree_bind ht k)) /\
                  y = Tau (itree_bind (mrec rh ht) (fun x => mrec rh (k x))))).
  split; [left; eauto|]. clear ht k.
  split; [|split].
  - intros x t [(ht & k & H & ->)|(ht & k & H & _)]; [|itree_inv]. destruct (itree_cases ht) as [[r ->]|[[t0 ->]|[[d|e'] [g ->]]]].
    + rewrite itree_bind_Ret in H. rewrite mrec_Ret, itree_bind_Ret. auto.
    + rewrite itree_bind_Tau, mrec_Tau in H. itree_inv.
    + rewrite itree_bind_Vis, mrec_Vis_inl in H. itree_inv.
    + rewrite itree_bind_Vis, mrec_Vis_inr in H. itree_inv.
  - intros u t [(ht & k & H & ->)|(ht & k & H & ->)].
    + destruct (itree_cases ht) as [[r ->]|[[t0 ->]|[[d|e'] [g ->]]]].
      * rewrite itree_bind_Ret in H. rewrite mrec_Ret, itree_bind_Ret, <- H. eauto.
      * rewrite itree_bind_Tau, mrec_Tau in H. apply Tau_11 in H as ->.
        rewrite mrec_Tau, itree_bind_Tau. eexists. split; [reflexivity|]. left. left. eauto.
      * rewrite itree_bind_Vis, mrec_Vis_inl in H. apply Tau_11 in H as ->.
        rewrite mrec_Vis_inl, itree_bind_Tau. eexists. split; [reflexivity|]. left. left.
        exists (itree_bind (rh d) g), k. rewrite itree_bind_assoc. auto.
      * rewrite itree_bind_Vis, mrec_Vis_inr in H. itree_inv.
    + apply Tau_11 in H as ->. eexists. split; [reflexivity|]. left. left. eauto.
  - intros e f t [(ht & k & H & ->)|(ht & k & H & _)]; [|itree_inv]. destruct (itree_cases ht) as [[r ->]|[[t0 ->]|[[d|e'] [g ->]]]].
    + rewrite itree_bind_Ret in H. rewrite mrec_Ret, itree_bind_Ret, <- H. eauto.
    + rewrite itree_bind_Tau, mrec_Tau in H. itree_inv.
    + rewrite itree_bind_Vis, mrec_Vis_inl in H. itree_inv.
    + rewrite itree_bind_Vis, mrec_Vis_inr in H. apply Vis_11 in H as [-> ->].
      rewrite mrec_Vis_inr, itree_bind_Vis. eexists. split; [reflexivity|]. intros x. left. right.
      exists (g x), k. rewrite itree_bind_Tau. auto.
Qed.

(** ** The handlers *)

(** Answers to events: the environment's (left) or a result (right). *)
Definition answer (a : N) : Type :=
  ((ffi_outcome + list word8) + (option (result a) * bstate a))%type.

(*! HOL "cakeml/pancake/semantics/pan_itreeSemScript.sml" "ptree" *)
Definition ptree (a : N) : Type := itree (answer a) ev (answer a).

(** The types of the handlers are HOL's inferred ones.  A handler that only
    passes a program on takes any type [P] for it, and the parts of its
    answers, events and results that it does not use are arbitrary ([L], [E],
    [X]).  [h_prog] combines them at one type of answers and events. *)
Section Handlers.
Context {a : N}.

(*! HOL "cakeml/pancake/semantics/pan_itreeSemScript.sml" "h_prog_dec_def" *)
Definition h_prog_dec {b : N} {P L E X : Type} (vname : varname) (sh : shape) (e : exp a) (p : P) (s : bstate a)
    : itree (L + (option (result b) * bstate a)) ((P * bstate a) + E) (X + (option (result b) * bstate a)) :=
  match eval s e with
  | SOME value =>
      if bool_decide (sh = shape_of value) then
        Vis (inl (p, set_locals (locals s |+ (vname, value)) s))
          (fun a => Ret (inr (match a with
             | inl _ => (SOME Error, s)
             | inr (res, s') =>
                 (res, set_locals (res_var (locals s') (vname, FLOOKUP (locals s) vname)) s')
             end)))
      else Ret (inr (SOME Error, s))
  | NONE => Ret (inr (SOME Error, s))
  end.

(*! HOL "cakeml/pancake/semantics/pan_itreeSemScript.sml" "h_prog_seq_def" *)
Definition h_prog_seq {b : N} {P L E X : Type} (p1 p2 : P) (s : bstate a)
    : itree (L + (option (result b) * bstate a)) ((P * bstate a) + E) (X + (option (result b) * bstate a)) :=
  Vis (inl (p1, s))
    (fun a => match a with
     | inl _ => Ret (inr (SOME Error, s))
     | inr (res, s') =>
         match res with
         | NONE => Vis (inl (p2, s'))
                     (fun a => Ret (inr (match a with
                        | inl _ => (SOME Error, s)
                        | inr (res, s') => (res, s')
                        end)))
         | _ => Ret (inr (res, s'))
         end
     end).

(*! HOL "cakeml/pancake/semantics/pan_itreeSemScript.sml" "h_prog_assign_def" *)
Definition h_prog_assign {b : N} {A E X : Type} (vk : varkind) (vname : varname) (e : exp a) (s : bstate a)
    : itree A E (X + (option (result b) * bstate a)) :=
  Ret (inr (match eval s e with
            | SOME value =>
                if is_valid_value s vk vname value then (NONE, set_kvar vk vname value s)
                else (SOME Error, s)
            | NONE => (SOME Error, s)
            end)).

(*! HOL "cakeml/pancake/semantics/pan_itreeSemScript.sml" "h_prog_primitive_def" *)
Definition h_prog_primitive {b : N} {A E X : Type} (vname : varname) (pop : primop) (es : list (exp a)) (s : bstate a)
    : itree A E (X + (option (result b) * bstate a)) :=
  Ret (inr (match OPT_MMAP (eval s) es with
            | SOME vs =>
                match pan_primop pop vs with
                | SOME value =>
                    if is_valid_value s Local vname value then (NONE, set_var vname value s)
                    else (SOME Error, s)
                | NONE => (SOME Error, s)
                end
            | _ => (SOME Error, s)
            end)).

(*! HOL "cakeml/pancake/semantics/pan_itreeSemScript.sml" "h_prog_store_def" *)
Definition h_prog_store {b : N} {A E X : Type} (dst src : exp a) (s : bstate a)
    : itree A E (X + (option (result b) * bstate a)) :=
  Ret (inr (match eval s dst, eval s src with
            | SOME (Val (Word addr)), SOME value =>
                match mem_stores addr (flatten value) (memaddrs s) (memory s) with
                | SOME m => (NONE, set_memory m s)
                | NONE => (SOME Error, s)
                end
            | _, _ => (SOME Error, s)
            end)).

(*! HOL "cakeml/pancake/semantics/pan_itreeSemScript.sml" "h_prog_store_byte_def" *)
Definition h_prog_store_byte {b : N} {A E X : Type} (dst src : exp a) (s : bstate a)
    : itree A E (X + (option (result b) * bstate a)) :=
  Ret (inr (match eval s dst, eval s src with
            | SOME (Val (Word addr)), SOME (Val (Word w)) =>
                match mem_store_byte (memory s) (memaddrs s) (be s) addr (w2w w) with
                | SOME m => (NONE, set_memory m s)
                | NONE => (SOME Error, s)
                end
            | _, _ => (SOME Error, s)
            end)).

(*! HOL "cakeml/pancake/semantics/pan_itreeSemScript.sml" "h_prog_store_32_def" *)
Definition h_prog_store_32 {b : N} {A E X : Type} (dst src : exp a) (s : bstate a)
    : itree A E (X + (option (result b) * bstate a)) :=
  Ret (inr (match eval s dst, eval s src with
            | SOME (Val (Word addr)), SOME (Val (Word w)) =>
                match mem_store_32 (memory s) (memaddrs s) (be s) addr (w2w w) with
                | SOME m => (NONE, set_memory m s)
                | NONE => (SOME Error, s)
                end
            | _, _ => (SOME Error, s)
            end)).

(*! HOL "cakeml/pancake/semantics/pan_itreeSemScript.sml" "h_prog_cond_def" *)
Definition h_prog_cond {b : N} {P L E X : Type} (gexp : exp a) (p1 p2 : P) (s : bstate a)
    : itree (L + (option (result b) * bstate a)) ((P * bstate a) + E) (X + (option (result b) * bstate a)) :=
  match eval s gexp with
  | SOME (Val (Word g)) =>
      Vis (inl (if negb (bool_decide (g = n2w 0)) then p1 else p2, s))
        (fun a => Ret (inr (match a with
           | inl _ => (SOME Error, s)
           | inr (res, s') => (res, s')
           end)))
  | _ => Ret (inr (SOME Error, s))
  end.

(*! HOL "cakeml/pancake/semantics/pan_itreeSemScript.sml" "h_prog_while_def" *)
Definition h_prog_while {b : N} {P L E X : Type} (g : exp a) (p : P) (s : bstate a)
    : itree (L + (option (result b) * bstate a)) ((P * bstate a) + E) (X + (option (result b) * bstate a)) :=
  itree_iter
    (fun '(p, s) => match eval s g with
       | SOME (Val (Word w)) =>
           if negb (bool_decide (w = n2w 0)) then
             Vis (inl (p, s))
               (fun a => Ret (match a with
                  | inl _ => inr (inr (SOME Error, s))
                  | inr (res, s') =>
                      match res with
                      | SOME Break => inr (inr (NONE, s'))
                      | SOME Continue => inl (p, s')
                      | NONE => inl (p, s')
                      | _ => inr (inr (res, s'))
                      end
                  end))
           else Ret (inr (inr (NONE, s)))
       | _ => Ret (inr (inr (SOME Error, s)))
       end)
    (p, s).

(*! HOL "cakeml/pancake/semantics/pan_itreeSemScript.sml" "h_handle_call_ret_def" *)
Definition h_handle_call_ret {P L E X Y : Type}
    (calltyp : option (option (varkind * varname) * option (eid * (varname * P))))
    (rsh : shape) (s : bstate a) (r : Y + (option (result a) * bstate a))
    : itree (L + (option (result a) * bstate a)) ((P * bstate a) + E) (X + (option (result a) * bstate a)) :=
  match r with
  | inl _ => Ret (inr (SOME Error, s))
  | inr (NONE, s') => Ret (inr (SOME Error, s'))
  | inr (SOME Break, s') => Ret (inr (SOME Error, s'))
  | inr (SOME Continue, s') => Ret (inr (SOME Error, s'))
  | inr (SOME (Return retv), s') =>
      if negb (bool_decide (shape_of retv = rsh)) then Ret (inr (SOME Error, s')) else
      match calltyp with
      | NONE => Ret (inr (SOME (Return retv), empty_locals s'))
      | SOME (NONE, _) => Ret (inr (NONE, set_locals (locals s) s'))
      | SOME (SOME (rk, rt), _) =>
          if is_valid_value s rk rt retv
          then Ret (inr (NONE, set_kvar rk rt retv (set_locals (locals s) s')))
          else Ret (inr (SOME Error, s'))
      end
  | inr (SOME (Exception eid exn), s') =>
      match calltyp with
      | NONE => Ret (inr (SOME (Exception eid exn), empty_locals s'))
      | SOME (_, NONE) => Ret (inr (SOME (Exception eid exn), empty_locals s'))
      | SOME (_, SOME (eid', (evar, p))) =>
          if bool_decide (eid = eid') then
            match FLOOKUP (eshapes s) eid with
            | SOME sh =>
                if andb (bool_decide (shape_of exn = sh)) (is_valid_value s Local evar exn)
                then Vis (inl (p, set_var evar exn (set_locals (locals s) s')))
                       (fun a => Ret (inr (match a with
                          | inl _ => (SOME Error, s')
                          | inr (res, s') => (res, s')
                          end)))
                else Ret (inr (SOME Error, s'))
            | NONE => Ret (inr (SOME Error, s'))
            end
          else Ret (inr (SOME (Exception eid exn), empty_locals s'))
      end
  | inr (res, s') => Ret (inr (res, empty_locals s'))
  end.

(*! HOL "cakeml/pancake/semantics/pan_itreeSemScript.sml" "h_prog_call_def" *)
Definition h_prog_call {L E X : Type}
    (calltyp : option (option (varkind * varname) * option (eid * (varname * prog a))))
    (fname : funname) (argexps : list (exp a)) (s : bstate a)
    : itree (L + (option (result a) * bstate a)) ((prog a * bstate a) + E) (X + (option (result a) * bstate a)) :=
  match OPT_MMAP (eval s) argexps with
  | SOME args =>
      match lookup_code (code s) fname args with
      | SOME (callee_prog, (newlocals, rshape)) =>
          Vis (inl (callee_prog, set_locals newlocals s)) (h_handle_call_ret calltyp rshape s)
      | _ => Ret (inr (SOME Error, s))
      end
  | _ => Ret (inr (SOME Error, s))
  end.

(*! HOL "cakeml/pancake/semantics/pan_itreeSemScript.sml" "h_handle_deccall_ret_def" *)
Definition h_handle_deccall_ret {P L E X Y : Type} (rt : varname) (shape : shape) (prog1 : P) (rsh : panLang.shape)
    (s : bstate a) (r : Y + (option (result a) * bstate a))
    : itree (L + (option (result a) * bstate a)) ((P * bstate a) + E) (X + (option (result a) * bstate a)) :=
  match r with
  | inl _ => Ret (inr (SOME Error, s))
  | inr (NONE, s') => Ret (inr (SOME Error, s'))
  | inr (SOME Break, s') => Ret (inr (SOME Error, s'))
  | inr (SOME Continue, s') => Ret (inr (SOME Error, s'))
  | inr (SOME (Return retv), s') =>
      if andb (bool_decide (shape_of retv = shape)) (bool_decide (shape_of retv = rsh)) then
        Vis (inl (prog1, set_var rt retv (set_locals (locals s) s')))
          (fun a => Ret (inr (match a with
             | inl _ => (SOME Error, s')
             | inr (res', s') =>
                 (res', set_locals (res_var (locals s') (rt, FLOOKUP (locals s) rt)) s')
             end)))
      else Ret (inr (SOME Error, s'))
  | inr (res, s') => Ret (inr (res, empty_locals s'))
  end.

(*! HOL "cakeml/pancake/semantics/pan_itreeSemScript.sml" "h_prog_deccall_def" *)
Definition h_prog_deccall {L E X : Type} (rt : varname) (shape : shape) (fname : funname) (argexps : list (exp a))
    (prog1 : prog a) (s : bstate a)
    : itree (L + (option (result a) * bstate a)) ((prog a * bstate a) + E) (X + (option (result a) * bstate a)) :=
  match OPT_MMAP (eval s) argexps with
  | SOME args =>
      match lookup_code (code s) fname args with
      | SOME (callee_prog, (newlocals, rshape)) =>
          Vis (inl (callee_prog, set_locals newlocals s)) (h_handle_deccall_ret rt shape prog1 rshape s)
      | _ => Ret (inr (SOME Error, s))
      end
  | _ => Ret (inr (SOME Error, s))
  end.

(*! HOL "cakeml/pancake/semantics/pan_itreeSemScript.sml" "h_prog_ext_call_def" *)
Definition h_prog_ext_call {b : N} {L E X : Type} (ffi_name : funname) (conf_ptr conf_len array_ptr array_len : exp a)
    (s : bstate a)
    : itree ((ffi_outcome + list word8) + L) (E + ev) (X + (option (result b) * bstate a)) :=
  match eval s conf_ptr, eval s conf_len, eval s array_ptr, eval s array_len with
  | SOME (Val (Word conf_ptr_adr)), SOME (Val (Word conf_sz)),
    SOME (Val (Word array_ptr_adr)), SOME (Val (Word array_sz)) =>
      match read_bytearray conf_ptr_adr (w2n conf_sz) (mem_load_byte (memory s) (memaddrs s) (be s)),
            read_bytearray array_ptr_adr (w2n array_sz) (mem_load_byte (memory s) (memaddrs s) (be s)) with
      | SOME conf_bytes, SOME array_bytes =>
          if negb (bool_decide (explode ffi_name = [])) then
            Vis (inr (ffi.ExtCall ffi_name, (conf_bytes, array_bytes)))
              (fun res => Ret (inr
                (match res with
                 | inl x =>
                     match x with
                     | inl outcome =>
                         (SOME (FinalFFI (Final_event (ffi.ExtCall ffi_name) conf_bytes array_bytes outcome)), empty_locals s)
                     | inr new_bytes =>
                         if LENGTH new_bytes =? LENGTH array_bytes then
                           let nmem := write_bytearray array_ptr_adr new_bytes (memory s) (memaddrs s) (be s) in
                           (NONE, set_memory nmem s)
                         else
                           (SOME (FinalFFI (Final_event (ffi.ExtCall ffi_name) conf_bytes array_bytes FFI_failed)), empty_locals s)
                     end
                 | inr _ => (SOME Error, s)
                 end)))
          else Ret (inr (NONE, set_memory (write_bytearray array_ptr_adr array_bytes (memory s) (memaddrs s) (be s)) s))
      | _, _ => Ret (inr (SOME Error, s))
      end
  | _, _, _, _ => Ret (inr (SOME Error, s))
  end.

(*! HOL "cakeml/pancake/semantics/pan_itreeSemScript.sml" "h_prog_raise_def" *)
Definition h_prog_raise {A E X : Type} (eid : eid) (e : exp a) (s : bstate a)
    : itree A E (X + (option (result a) * bstate a)) :=
  Ret (inr (match FLOOKUP (eshapes s) eid, eval s e with
            | SOME sh, SOME value =>
                if andb (bool_decide (shape_of value = sh))
                        (size_of_sh_with_ctxt (structs s) (shape_of value) <=? 32)
                then (SOME (Exception eid value), empty_locals s)
                else (SOME Error, s)
            | _, _ => (SOME Error, s)
            end)).

(*! HOL "cakeml/pancake/semantics/pan_itreeSemScript.sml" "h_prog_return_def" *)
Definition h_prog_return {A E X : Type} (e : exp a) (s : bstate a)
    : itree A E (X + (option (result a) * bstate a)) :=
  Ret (inr (match eval s e with
            | SOME value =>
                if size_of_sh_with_ctxt (structs s) (shape_of value) <=? 32
                then (SOME (Return value), empty_locals s)
                else (SOME Error, s)
            | _ => (SOME Error, s)
            end)).

(*! HOL "cakeml/pancake/semantics/pan_itreeSemScript.sml" "h_prog_sh_mem_load_def" *)
Definition h_prog_sh_mem_load {b c : N} {L E X : Type} (op : opsize) (vk : varkind) (v0 : varname) (ad : exp a) (s : bstate a)
    : itree ((ffi_outcome + list word8) + L) (E + (ffiname * (list (word c) * list word8))) (X + (option (result b) * bstate a)) :=
  match eval s ad with
  | SOME (Val (Word addr)) =>
      match lookup_kvar vk v0 s with
      | SOME (Val _) =>
          let nb := nb_op op in
          let bytes := word_to_bytes addr false in
          if nb =? 0 then
            (if classical_dec (addr IN sh_memaddrs s) then
               Vis (inr (SharedMem MappedRead, ([n2w nb], bytes)))
                 (fun res => Ret (inr
                   (match res with
                    | inl x =>
                        match x with
                        | inl outcome =>
                            (SOME (FinalFFI (Final_event (SharedMem MappedRead) [n2w nb] bytes outcome)), empty_locals s)
                        | inr new_bytes =>
                            if LENGTH new_bytes =? LENGTH bytes
                            then (NONE, set_kvar vk v0 (ValWord (word_of_bytes false (n2w 0) new_bytes)) s)
                            else (SOME (FinalFFI (Final_event (SharedMem MappedRead) [n2w nb] bytes FFI_failed)), empty_locals s)
                        end
                    | inr _ => (SOME Error, s)
                    end)))
             else Ret (inr (SOME Error, s)))
          else
            (if classical_dec (byte_align addr IN sh_memaddrs s) then
               Vis (inr (SharedMem MappedRead, ([n2w nb], bytes)))
                 (fun res => Ret (inr
                   (match res with
                    | inl x =>
                        match x with
                        | inl outcome =>
                            (SOME (FinalFFI (Final_event (SharedMem MappedRead) [n2w nb] bytes outcome)), empty_locals s)
                        | inr new_bytes =>
                            if LENGTH new_bytes =? LENGTH bytes
                            then (NONE, set_kvar vk v0 (ValWord (word_of_bytes false (n2w 0) new_bytes)) s)
                            else (SOME (FinalFFI (Final_event (SharedMem MappedRead) [n2w nb] bytes FFI_failed)), empty_locals s)
                        end
                    | inr _ => (SOME Error, s)
                    end)))
             else Ret (inr (SOME Error, s)))
      | _ => Ret (inr (SOME Error, s))
      end
  | _ => Ret (inr (SOME Error, s))
  end.

(*! HOL "cakeml/pancake/semantics/pan_itreeSemScript.sml" "h_prog_sh_mem_store_def" *)
Definition h_prog_sh_mem_store {b c : N} {T L E X : Type} (op : opsize) (ad e : exp a) (s : bstate a)
    : itree ((ffi_outcome + list T) + L) (E + (ffiname * (list (word c) * list word8))) (X + (option (result b) * bstate a)) :=
  match eval s ad, eval s e with
  | SOME (Val (Word addr)), SOME (Val (Word w)) =>
      let nb := nb_op op in
      if nb =? 0 then
        (if classical_dec (addr IN sh_memaddrs s) then
           let bytes := word_to_bytes w false ++ word_to_bytes addr false in
           Vis (inr (SharedMem MappedWrite, ([n2w nb], bytes)))
             (fun res => Ret (inr
               (match res with
                | inl x =>
                    match x with
                    | inl outcome =>
                        (SOME (FinalFFI (Final_event (SharedMem MappedWrite) [n2w nb] bytes outcome)), s)
                    | inr new_bytes =>
                        if LENGTH new_bytes =? LENGTH bytes then (NONE, s)
                        else (SOME (FinalFFI (Final_event (SharedMem MappedWrite) [n2w nb] bytes FFI_failed)), s)
                    end
                | inr _ => (SOME Error, s)
                end)))
         else Ret (inr (SOME Error, s)))
      else
        (if classical_dec (byte_align addr IN sh_memaddrs s) then
           let bytes := TAKE nb (word_to_bytes w false) ++ word_to_bytes addr false in
           Vis (inr (SharedMem MappedWrite, ([n2w nb], bytes)))
             (fun res => Ret (inr
               (match res with
                | inl x =>
                    match x with
                    | inl outcome =>
                        (SOME (FinalFFI (Final_event (SharedMem MappedWrite) [n2w nb] bytes outcome)), s)
                    | inr new_bytes =>
                        if LENGTH new_bytes =? LENGTH bytes then (NONE, s)
                        else (SOME (FinalFFI (Final_event (SharedMem MappedWrite) [n2w nb] bytes FFI_failed)), s)
                    end
                | inr _ => (SOME Error, s)
                end)))
         else Ret (inr (SOME Error, s)))
  | _, _ => Ret (inr (SOME Error, s))
  end.

(*! HOL "cakeml/pancake/semantics/pan_itreeSemScript.sml" "h_prog_def" *)
Definition h_prog {X : Type} (ps : prog a * bstate a)
    : itree (answer a) ((prog a * bstate a) + ev) (X + (option (result a) * bstate a)) :=
  let '(p, s) := ps in
  match p with
  | Skip => Ret (inr (NONE, s))
  | Annot _ _ => Ret (inr (NONE, s))
  | Dec vname sh e p => h_prog_dec vname sh e p s
  | Assign vk vname e => h_prog_assign vk vname e s
  | Primitive vname pop es => h_prog_primitive vname pop es s
  | Store dst src => h_prog_store dst src s
  | Store32 dst src => h_prog_store_32 dst src s
  | StoreByte dst src => h_prog_store_byte dst src s
  | ShMemLoad op vk v0 ad => h_prog_sh_mem_load op vk v0 ad s
  | ShMemStore op ad e => h_prog_sh_mem_store op ad e s
  | Seq p1 p2 => h_prog_seq p1 p2 s
  | If gexp p1 p2 => h_prog_cond gexp p1 p2 s
  | While gexp p => h_prog_while gexp p s
  | panLang.Break => Ret (inr (SOME Break, s))
  | panLang.Continue => Ret (inr (SOME Continue, s))
  | Call calltyp tgtexp argexps => h_prog_call calltyp tgtexp argexps s
  | DecCall rt shape tgtexp argexps prog1 => h_prog_deccall rt shape tgtexp argexps prog1 s
  | panLang.ExtCall ffi_name conf_ptr conf_len array_ptr array_len =>
      h_prog_ext_call ffi_name conf_ptr conf_len array_ptr array_len s
  | Raise eid e => h_prog_raise eid e s
  | panLang.Return e => h_prog_return e s
  | Tick => Ret (inr (NONE, s))
  end.

(*! HOL "cakeml/pancake/semantics/pan_itreeSemScript.sml" "h_prog_simple_defs" *)
Theorem h_prog_simple_defs : forall {B C D : Type} {b : N},
  (forall (vname : varname) vk v1 v2 v0 tgtexp shape sh rt (p p1 p2 prog1 : prog a) pop op gexp ffi_name es eid (e src dst ad : exp a) conf_ptr conf_len calltyp array_ptr array_len argexps (s : bstate a),
     h_prog (X := B) (Skip, s) = Ret (inr (NONE, s)) /\
     h_prog (X := B) (Annot v1 v2, s) = Ret (inr (NONE, s)) /\
     h_prog (X := B) (Dec vname sh e p, s) = h_prog_dec vname sh e p s /\
     h_prog (X := B) (Assign vk vname e, s) = h_prog_assign vk vname e s /\
     h_prog (X := B) (Primitive vname pop es, s) = h_prog_primitive vname pop es s /\
     h_prog (X := B) (Store dst src, s) = h_prog_store dst src s /\
     h_prog (X := B) (Store32 dst src, s) = h_prog_store_32 dst src s /\
     h_prog (X := B) (StoreByte dst src, s) = h_prog_store_byte dst src s /\
     h_prog (X := B) (ShMemLoad op vk v0 ad, s) = h_prog_sh_mem_load op vk v0 ad s /\
     h_prog (X := B) (ShMemStore op ad e, s) = h_prog_sh_mem_store op ad e s /\
     h_prog (X := B) (Seq p1 p2, s) = h_prog_seq p1 p2 s /\
     h_prog (X := B) (If gexp p1 p2, s) = h_prog_cond gexp p1 p2 s /\
     h_prog (X := B) (While gexp p, s) = h_prog_while gexp p s /\
     h_prog (X := B) (panLang.Break, s) = Ret (inr (SOME Break, s)) /\
     h_prog (X := B) (panLang.Continue, s) = Ret (inr (SOME Continue, s)) /\
     h_prog (X := B) (Call calltyp tgtexp argexps, s) = h_prog_call calltyp tgtexp argexps s /\
     h_prog (X := B) (DecCall rt shape tgtexp argexps prog1, s) = h_prog_deccall rt shape tgtexp argexps prog1 s /\
     h_prog (X := B) (panLang.ExtCall ffi_name conf_ptr conf_len array_ptr array_len, s) = h_prog_ext_call ffi_name conf_ptr conf_len array_ptr array_len s /\
     h_prog (X := B) (Raise eid e, s) = h_prog_raise eid e s /\
     h_prog (X := B) (panLang.Return e, s) = h_prog_return e s /\
     h_prog (X := B) (Tick, s) = Ret (inr (NONE, s))) /\
  (forall vk vname e (s : bstate a),
     h_prog_assign (b := b) (A := B) (E := C) (X := D) vk vname e s =
     Ret (inr (match eval s e with
               | SOME value =>
                   if is_valid_value s vk vname value then (NONE, set_kvar vk vname value s)
                   else (SOME Error, s)
               | NONE => (SOME Error, s)
               end))) /\
  (forall vname pop es (s : bstate a),
     h_prog_primitive (b := b) (A := B) (E := C) (X := D) vname pop es s =
     Ret (inr (match OPT_MMAP (eval s) es with
               | SOME vs =>
                   match pan_primop pop vs with
                   | SOME value =>
                       if is_valid_value s Local vname value then (NONE, set_var vname value s)
                       else (SOME Error, s)
                   | NONE => (SOME Error, s)
                   end
               | _ => (SOME Error, s)
               end))) /\
  (forall dst src (s : bstate a),
     h_prog_store (b := b) (A := B) (E := C) (X := D) dst src s =
     Ret (inr (match eval s dst, eval s src with
               | SOME (Val (Word addr)), SOME value =>
                   match mem_stores addr (flatten value) (memaddrs s) (memory s) with
                   | SOME m => (NONE, set_memory m s)
                   | NONE => (SOME Error, s)
                   end
               | _, _ => (SOME Error, s)
               end))) /\
  (forall dst src (s : bstate a),
     h_prog_store_32 (b := b) (A := B) (E := C) (X := D) dst src s =
     Ret (inr (match eval s dst, eval s src with
               | SOME (Val (Word addr)), SOME (Val (Word w)) =>
                   match mem_store_32 (memory s) (memaddrs s) (be s) addr (w2w w) with
                   | SOME m => (NONE, set_memory m s)
                   | NONE => (SOME Error, s)
                   end
               | _, _ => (SOME Error, s)
               end))) /\
  (forall dst src (s : bstate a),
     h_prog_store_byte (b := b) (A := B) (E := C) (X := D) dst src s =
     Ret (inr (match eval s dst, eval s src with
               | SOME (Val (Word addr)), SOME (Val (Word w)) =>
                   match mem_store_byte (memory s) (memaddrs s) (be s) addr (w2w w) with
                   | SOME m => (NONE, set_memory m s)
                   | NONE => (SOME Error, s)
                   end
               | _, _ => (SOME Error, s)
               end))) /\
  (forall eid e (s : bstate a),
     h_prog_raise (A := B) (E := C) (X := D) eid e s =
     Ret (inr (match FLOOKUP (eshapes s) eid, eval s e with
               | SOME sh, SOME value =>
                   if andb (bool_decide (shape_of value = sh))
                           (size_of_sh_with_ctxt (structs s) (shape_of value) <=? 32)
                   then (SOME (Exception eid value), empty_locals s)
                   else (SOME Error, s)
               | _, _ => (SOME Error, s)
               end))) /\
  (forall e (s : bstate a),
     h_prog_return (A := B) (E := C) (X := D) e s =
     Ret (inr (match eval s e with
               | SOME value =>
                   if size_of_sh_with_ctxt (structs s) (shape_of value) <=? 32
                   then (SOME (Return value), empty_locals s)
                   else (SOME Error, s)
               | _ => (SOME Error, s)
               end))).
Proof. intros. repeat split; reflexivity. Qed.

(*! HOL "cakeml/pancake/semantics/pan_itreeSemScript.sml" "itree_evaluate_def" *)
Definition itree_evaluate (ps : prog a * bstate a)
    : itree (ffi_outcome + list word8) ev (option (result a) * bstate a) :=
  let '(p, s) := ps in
  let g := fun x : answer a => match x with inr r => r | inl l => (SOME Error, s) end in
  itree_unfold (fun x : ptree a => itree_CASE x
      (fun r => Ret' (g r)) (fun t => Tau' t) (fun e f => Vis' e (fun x => f (inl x))))
    (mrec h_prog (h_prog (p, s))).

(*! HOL "cakeml/pancake/semantics/pan_itreeSemScript.sml" "mrec_sem" *)
Definition mrec_sem {X : Type} (p : prog a) (s : bstate a) : itree (answer a) ev (X + (option (result a) * bstate a)) := mrec h_prog (h_prog (p, s)).

End Handlers.

(** ** [FUNPOW Tau] and [itree_bind]

    HOL marks these to be moved to [itreeTau]. *)

(*! HOL "cakeml/pancake/semantics/pan_itreeSemScript.sml" "itree_unfold_FUNPOW_Tau" *)
Theorem itree_unfold_FUNPOW_Tau : forall {A E R A' E' R'} (f : itree A E R -> itree_next A' E' R' (itree A E R)) n t,
  (forall u, f (Tau u) = Tau' u) ->
  itree_unfold f (FUNPOW Tau n t) = FUNPOW Tau n (itree_unfold f t).
Proof.
  intros * H. induction n as [|n IH] using N.peano_ind; [reflexivity|]. change (N.succ n) with (SUC n).
  rewrite !FUNPOW_SUC, itree_unfold_thm, H, IH. reflexivity.
Qed.

Section Silent.
Context {A E R : Type}.
Implicit Types t u : itree A E R.

Definition no_tau u : Prop := forall v, u <> Tau v.
Lemma no_tau_Ret x : no_tau (Ret x).
Proof. intros v H. exact (Ret_ne_Tau _ _ H). Qed.
Lemma no_tau_Vis e g : no_tau (Vis e g).
Proof. intros v H. exact (Tau_ne_Vis _ _ _ (eq_sym H)). Qed.

Lemma FUNPOW_Tau_strip n m t u : no_tau u ->
  FUNPOW Tau n t = FUNPOW Tau m u -> n <= m /\ t = FUNPOW Tau (m - n) u.
Proof.
  intros Hu H. destruct (N.le_gt_cases n m) as [L|L].
  - split; [exact L|]. apply (FUNPOW_Tau_inj n). rewrite H, <- FUNPOW_ADD. f_equal. lia.
  - replace n with (m + SUC (n - m - 1)) in H by lia. rewrite FUNPOW_ADD in H.
    apply FUNPOW_Tau_inj in H. rewrite FUNPOW_SUC in H. destruct (Hu _ (eq_sym H)).
Qed.

Lemma FUNPOW_Tau_strip_iff n m t u : no_tau u ->
  FUNPOW Tau n t = FUNPOW Tau m u <-> n <= m /\ t = FUNPOW Tau (m - n) u.
Proof.
  intros Hu. split; [apply FUNPOW_Tau_strip, Hu|]. intros [L ->]. rewrite <- FUNPOW_ADD. f_equal. lia.
Qed.

Lemma spin_not_FUNPOW n u : no_tau u -> spin <> FUNPOW Tau n u.
Proof.
  intros Hu H. rewrite (spin_FUNPOW_Tau n) in H. apply FUNPOW_Tau_inj in H. rewrite spin_thm in H.
  exact (Hu _ (eq_sym H)).
Qed.

(** Every tree is a number of silent steps before a [Ret] or a [Vis], or
    [spin]. *)
Lemma itree_shape t :
  (exists n r, t = FUNPOW Tau n (Ret r)) \/ (exists n e g, t = FUNPOW Tau n (Vis e g)) \/ t = spin.
Proof.
  destruct (classic (exists u, strip_tau t u)) as [[u H]|H].
  - destruct (strip_tau_FUNPOW _ _ H) as [n ->]. destruct (itree_cases u) as [[r ->]|[[v ->]|[e [g ->]]]]; eauto 6.
    apply strip_tau_to_Tau in H as [].
  - right; right. apply strip_tau_spin. intros u K. apply H. exists u. exact K.
Qed.

(*! HOL "cakeml/pancake/semantics/pan_itreeSemScript.sml" "FUNPOW_Ret_strip" *)
Theorem FUNPOW_Ret_strip : forall n m t x,
  FUNPOW Tau n t = FUNPOW Tau m (Ret x) -> n <= m /\ t = FUNPOW Tau (m - n) (Ret x).
Proof. intros n m t x. apply FUNPOW_Tau_strip, no_tau_Ret. Qed.

(*! HOL "cakeml/pancake/semantics/pan_itreeSemScript.sml" "FUNPOW_Ret_simp" *)
Theorem FUNPOW_Ret_simp : forall n m t x,
  FUNPOW Tau n t = FUNPOW Tau m (Ret x) <-> n <= m /\ t = FUNPOW Tau (m - n) (Ret x).
Proof. intros n m t x. apply FUNPOW_Tau_strip_iff, no_tau_Ret. Qed.

(*! HOL "cakeml/pancake/semantics/pan_itreeSemScript.sml" "FUNPOW_Tau_Ret_eq_simp" *)
Theorem FUNPOW_Tau_Ret_eq_simp : forall n m x y,
  FUNPOW Tau n (Ret x : itree A E R) = FUNPOW Tau m (Ret y) <-> n = m /\ x = y.
Proof. intros. split; [apply FUNPOW_Tau_Ret_eq|intros [-> ->]; reflexivity]. Qed.

(*! HOL "cakeml/pancake/semantics/pan_itreeSemScript.sml" "FUNPOW_Tau_Vis_eq_simp" *)
Theorem FUNPOW_Tau_Vis_eq_simp : forall n m e k e' k',
  FUNPOW Tau n (Vis e k : itree A E R) = FUNPOW Tau m (Vis e' k') <-> n = m /\ e = e' /\ k = k'.
Proof. intros. split; [apply FUNPOW_Tau_Vis_eq|intros [-> [-> ->]]; reflexivity]. Qed.

(*! HOL "cakeml/pancake/semantics/pan_itreeSemScript.sml" "FUNPOW_Vis_strip" *)
Theorem FUNPOW_Vis_strip : forall n m t e k,
  FUNPOW Tau n t = FUNPOW Tau m (Vis e k) -> n <= m /\ t = FUNPOW Tau (m - n) (Vis e k).
Proof. intros n m t e k. apply FUNPOW_Tau_strip, no_tau_Vis. Qed.

(*! HOL "cakeml/pancake/semantics/pan_itreeSemScript.sml" "FUNPOW_Vis_simp" *)
Theorem FUNPOW_Vis_simp : forall n m t e k,
  FUNPOW Tau n t = FUNPOW Tau m (Vis e k) <-> n <= m /\ t = FUNPOW Tau (m - n) (Vis e k).
Proof. intros n m t e k. apply FUNPOW_Tau_strip_iff, no_tau_Vis. Qed.
Lemma FUNPOW_Ret_eq_Ret n (x r : R) : FUNPOW Tau n (Ret x : itree A E R) = Ret r <-> n = 0 /\ x = r.
Proof. rewrite <- (FUNPOW_0 Tau (Ret r)). apply FUNPOW_Tau_Ret_eq_simp. Qed.
End Silent.

(*! HOL "cakeml/pancake/semantics/pan_itreeSemScript.sml" "FUNPOW_Ret_simp2" *)
Theorem FUNPOW_Ret_simp2 : forall {A E A' E' R} n (x r : R),
  (FUNPOW Tau n (Ret x : itree A E R) = Ret r <-> n = 0 /\ x = r) /\
  (Ret r = FUNPOW Tau n (Ret x : itree A' E' R) <-> n = 0 /\ r = x).
Proof.
  intros. split; [apply FUNPOW_Ret_eq_Ret|].
  split; [intros H; symmetry in H; apply FUNPOW_Ret_eq_Ret in H|intros H; symmetry; apply FUNPOW_Ret_eq_Ret]; intuition.
Qed.

(*! HOL "cakeml/pancake/semantics/pan_itreeSemScript.sml" "itree_bind_cases" *)
Theorem itree_bind_cases : forall {A E R R'} (t : itree A E R) (k : R -> itree A E R') t',
  itree_bind t k = t' <->
  (exists r n, t = FUNPOW Tau n (Ret r) /\ t' = FUNPOW Tau n (k r)) \/
  (exists a g n, t = FUNPOW Tau n (Vis a g) /\ t' = FUNPOW Tau n (Vis a (fun x => itree_bind (g x) k))) \/
  (t = spin /\ t' = spin).
Proof.
  intros. split.
  - intros <-. destruct (itree_shape t) as [(n & r & ->)|[(n & e & g & ->)| ->]].
    + left. exists r, n. rewrite FUNPOW_Tau_bind, itree_bind_Ret. auto.
    + right; left. exists e, g, n. rewrite FUNPOW_Tau_bind, itree_bind_Vis. auto.
    + right; right. rewrite spin_bind. auto.
  - intros [(r & n & -> & ->)|[(a & g & n & -> & ->)|[-> ->]]].
    + rewrite FUNPOW_Tau_bind, itree_bind_Ret. reflexivity.
    + rewrite FUNPOW_Tau_bind, itree_bind_Vis. reflexivity.
    + apply spin_bind.
Qed.

(*! HOL "cakeml/pancake/semantics/pan_itreeSemScript.sml" "bind_FUNPOW_Ret" *)
Theorem bind_FUNPOW_Ret : forall {A E R R'} (ht : itree A E R) (k : R -> itree A E R') n x,
  itree_bind ht k = FUNPOW Tau n (Ret x) ->
  exists r n' m, ht = FUNPOW Tau n' (Ret r) /\ k r = FUNPOW Tau m (Ret x) /\ n = n' + m.
Proof.
  intros * H. apply itree_bind_cases in H as [(r & m & -> & H)|[(a & g & m & -> & H)|[-> H]]].
  - symmetry in H. apply FUNPOW_Ret_strip in H as [L H]. exists r, m, (n - m). split; [reflexivity|]. split; [exact H|lia].
  - destruct (FUNPOW_Tau_neq2 _ _ _ _ _ H).
  - symmetry in H. destruct (spin_not_FUNPOW _ _ (no_tau_Ret x) H).
Qed.

(*! HOL "cakeml/pancake/semantics/pan_itreeSemScript.sml" "bind_FUNPOW_Vis" *)
Theorem bind_FUNPOW_Vis : forall {A E R R'} (ht : itree A E R) (t : R -> itree A E R') n e k,
  itree_bind ht t = FUNPOW Tau n (Vis e k) ->
  (exists g, ht = FUNPOW Tau n (Vis e g) /\ k = (fun x => itree_bind (g x) t)) \/
  (exists x m, ht = FUNPOW Tau m (Ret x) /\ t x = FUNPOW Tau (n - m) (Vis e k) /\ m <= n).
Proof.
  intros * H. apply itree_bind_cases in H as [(r & m & -> & H)|[(a & g & m & -> & H)|[-> H]]].
  - symmetry in H. apply FUNPOW_Vis_strip in H as [L H]. right. exists r, m. auto.
  - apply FUNPOW_Tau_Vis_eq in H as (-> & -> & ->). left. eauto.
  - symmetry in H. destruct (spin_not_FUNPOW _ _ (no_tau_Vis e k) H).
Qed.

(** ** [ext] and [bst]: between [bstate] and [panSem]'s [state] *)

Section Conv.
Context {a : N} {ffi_t : Type}.
Implicit Types (s : bstate a) (ffi : ffi_state ffi_t) (t : panSem.state a ffi_t).

(*! HOL "cakeml/pancake/semantics/pan_itreeSemScript.sml" "ext_def" *)
Definition ext s (k : num) ffi : panSem.state a ffi_t :=
  {| panSem.locals := locals s; panSem.globals := globals s; panSem.structs := structs s;
     panSem.code := code s; panSem.eshapes := eshapes s; panSem.memory := memory s;
     panSem.memaddrs := memaddrs s; panSem.sh_memaddrs := sh_memaddrs s; panSem.clock := k;
     panSem.be := be s; panSem.ffi := ffi; panSem.base_addr := base_addr s;
     panSem.top_addr := top_addr s |}.

(*! HOL "cakeml/pancake/semantics/pan_itreeSemScript.sml" "bst_def" *)
Definition bst t : bstate a :=
  {| locals := panSem.locals t; globals := panSem.globals t; structs := panSem.structs t;
     code := panSem.code t; eshapes := panSem.eshapes t; memory := panSem.memory t;
     memaddrs := panSem.memaddrs t; sh_memaddrs := panSem.sh_memaddrs t; be := panSem.be t;
     base_addr := panSem.base_addr t; top_addr := panSem.top_addr t |}.

(*! HOL "cakeml/pancake/semantics/pan_itreeSemScript.sml" "ext_access" *)
Theorem ext_access : forall s k ffi,
  panSem.locals (ext s k ffi) = locals s /\
  panSem.globals (ext s k ffi) = globals s /\
  panSem.structs (ext s k ffi) = structs s /\
  panSem.code (ext s k ffi) = code s /\
  panSem.eshapes (ext s k ffi) = eshapes s /\
  panSem.memory (ext s k ffi) = memory s /\
  panSem.memaddrs (ext s k ffi) = memaddrs s /\
  panSem.sh_memaddrs (ext s k ffi) = sh_memaddrs s /\
  panSem.be (ext s k ffi) = be s /\
  panSem.ffi (ext s k ffi) = ffi /\
  panSem.base_addr (ext s k ffi) = base_addr s /\
  panSem.top_addr (ext s k ffi) = top_addr s /\
  panSem.clock (ext s k ffi) = k.
Proof. repeat split. Qed.

(*! HOL "cakeml/pancake/semantics/pan_itreeSemScript.sml" "bst_access" *)
Theorem bst_access : forall t,
  locals (bst t) = panSem.locals t /\
  globals (bst t) = panSem.globals t /\
  structs (bst t) = panSem.structs t /\
  code (bst t) = panSem.code t /\
  eshapes (bst t) = panSem.eshapes t /\
  memory (bst t) = panSem.memory t /\
  memaddrs (bst t) = panSem.memaddrs t /\
  sh_memaddrs (bst t) = panSem.sh_memaddrs t /\
  be (bst t) = panSem.be t /\
  base_addr (bst t) = panSem.base_addr t /\
  top_addr (bst t) = panSem.top_addr t.
Proof. repeat split. Qed.

Lemma OPT_MMAP_Forall_eq {X Y} (f g : X -> option Y) es :
  Forall (fun x => f x = g x) es -> OPT_MMAP f es = OPT_MMAP g es.
Proof. induction 1 as [|x es H _ IH]; [reflexivity|]. cbn [OPT_MMAP]. rewrite H, IH. reflexivity. Qed.

(*! HOL "cakeml/pancake/semantics/pan_itreeSemScript.sml" "eval_ext" *)
Theorem eval_ext : forall s k ffi e, panSem.eval (ext s k ffi) e = eval s e.
Proof.
  intros s k ffi e. induction e using panProps.exp_nested_ind; try reflexivity;
    cbn [panSem.eval eval]; try (rewrite IHe; reflexivity); try (rewrite IHe1, IHe2; reflexivity).
  all: match goal with H : Forall _ _ |- _ => apply OPT_MMAP_Forall_eq in H; rewrite H; reflexivity end.
Qed.

(*! HOL "cakeml/pancake/semantics/pan_itreeSemScript.sml" "opt_mmap_eval_ext" *)
Theorem opt_mmap_eval_ext : forall s k ffi es, OPT_MMAP (panSem.eval (ext s k ffi)) es = OPT_MMAP (eval s) es.
Proof. intros. apply OPT_MMAP_Forall_eq, Forall_forall. intros e _. apply eval_ext. Qed.

Lemma ext_bst t : ext (bst t) (panSem.clock t) (panSem.ffi t) = t.
Proof. destruct t; reflexivity. Qed.

(*! HOL "cakeml/pancake/semantics/pan_itreeSemScript.sml" "eval_bst" *)
Theorem eval_bst : forall t e, eval (bst t) e = panSem.eval t e.
Proof. intros. rewrite <- (eval_ext _ (panSem.clock t) (panSem.ffi t)), ext_bst. reflexivity. Qed.

(*! HOL "cakeml/pancake/semantics/pan_itreeSemScript.sml" "opt_mmap_eval_bst" *)
Theorem opt_mmap_eval_bst : forall t es, OPT_MMAP (eval (bst t)) es = OPT_MMAP (panSem.eval t) es.
Proof. intros. apply OPT_MMAP_Forall_eq, Forall_forall. intros e _. apply eval_bst. Qed.

(*! HOL "cakeml/pancake/semantics/pan_itreeSemScript.sml" "bst_normalise" *)
Theorem bst_normalise : forall t x g m k,
  set_locals x (bst t) = bst (panSem.set_locals x t) /\
  set_globals g (bst t) = bst (panSem.set_globals g t) /\
  set_memory m (bst t) = bst (panSem.set_memory m t) /\
  bst (panSem.set_clock k (panSem.set_locals x t)) = bst (panSem.set_locals x t) /\
  bst (panSem.set_clock k (panSem.set_globals g t)) = bst (panSem.set_globals g t) /\
  bst (panSem.set_clock k (panSem.set_memory m t)) = bst (panSem.set_memory m t) /\
  bst (panSem.set_clock k t) = bst t.
Proof. repeat split. Qed.

(*! HOL "cakeml/pancake/semantics/pan_itreeSemScript.sml" "eval_eq" *)
Theorem eval_eq : forall s t e,
  (s = bst t -> eval s e = panSem.eval t e) /\
  (forall k f, t = ext s k f -> eval s e = panSem.eval t e).
Proof. intros. split; [intros ->; apply eval_bst|intros k f ->; symmetry; apply eval_ext]. Qed.
End Conv.

(** HOL's [s with ffi := f] can change the type of the FFI state;
    [panSem.set_ffi] is the case where the type stays the same. *)
Definition with_ffi {a : N} {ffi_t ffi_t'} (f : ffi_state ffi_t') (s : panSem.state a ffi_t) : panSem.state a ffi_t' :=
  {| panSem.locals := panSem.locals s; panSem.globals := panSem.globals s; panSem.structs := panSem.structs s;
     panSem.code := panSem.code s; panSem.eshapes := panSem.eshapes s; panSem.memory := panSem.memory s;
     panSem.memaddrs := panSem.memaddrs s; panSem.sh_memaddrs := panSem.sh_memaddrs s;
     panSem.clock := panSem.clock s; panSem.be := panSem.be s; panSem.ffi := f;
     panSem.base_addr := panSem.base_addr s; panSem.top_addr := panSem.top_addr s |}.

Lemma with_ffi_set_ffi {a : N} {ffi_t} (f : ffi_state ffi_t) (s : panSem.state a ffi_t) :
  with_ffi f s = panSem.set_ffi f s.
Proof. reflexivity. Qed.

(** Separate variables for the FFI state have separate types, as in HOL. *)
Section ConvTypes.
Context {a : N} {ffi_t ffi_t' ffi_t'' : Type}.
Implicit Types (s : bstate a) (u : panSem.state a ffi_t) (t k : num).

(*! HOL "cakeml/pancake/semantics/pan_itreeSemScript.sml" "ext_normalise" *)
Theorem ext_normalise : forall s t (f : ffi_state ffi_t) k (ffi : ffi_state ffi_t') x m k' (ffi' : ffi_state ffi_t''),
  panSem.set_locals x (ext s t f) = ext (set_locals x s) t f /\
  panSem.set_memory m (ext s t f) = ext (set_memory m s) t f /\
  panSem.set_clock k' (ext s k ffi) = ext s k' ffi /\
  with_ffi ffi' (ext s k ffi) = ext s k ffi' /\
  panSem.dec_clock (ext s k f) = ext s (k - 1) f.
Proof. repeat split. Qed.

(*! HOL "cakeml/pancake/semantics/pan_itreeSemScript.sml" "ext_bst_id" *)
Theorem ext_bst_id : forall u x g m k (ffi : ffi_state ffi_t'),
  ext (bst u) (panSem.clock u) (panSem.ffi u) = u /\
  ext (set_locals x (bst u)) (panSem.clock u) (panSem.ffi u) = panSem.set_locals x u /\
  ext (set_globals g (bst u)) (panSem.clock u) (panSem.ffi u) = panSem.set_globals g u /\
  ext (set_memory m (bst u)) (panSem.clock u) (panSem.ffi u) = panSem.set_memory m u /\
  ext (empty_locals (bst u)) (panSem.clock u) (panSem.ffi u) = panSem.empty_locals u /\
  ext (bst u) k (panSem.ffi u) = panSem.set_clock k u /\
  ext (bst u) (panSem.clock u) ffi = with_ffi ffi u /\
  ext (bst u) k ffi = with_ffi ffi (panSem.set_clock k u).
Proof. intros. split; [apply ext_bst|]. repeat split. Qed.

(*! HOL "cakeml/pancake/semantics/pan_itreeSemScript.sml" "bst_ext_id" *)
Theorem bst_ext_id : forall s t (f : ffi_state ffi_t) k (ffi : ffi_state ffi_t') x g m,
  bst (ext s t f) = s /\
  bst (panSem.set_locals x (ext s t f)) = set_locals x s /\
  bst (panSem.set_globals g (ext s t f)) = set_globals g s /\
  bst (panSem.set_memory m (ext s t f)) = set_memory m s /\
  bst (panSem.empty_locals (ext s k ffi)) = empty_locals s /\
  bst (panSem.dec_clock (ext s k ffi)) = s.
Proof. intros [] *. repeat split. Qed.
End ConvTypes.

(** Instances that HOL's types allow. *)
Succeed Definition h_prog_seq_bool (s : bstate 64)
    : itree (nat + (option (result 32) * bstate 64)) ((bool * bstate 64) + nat) (bool + (option (result 32) * bstate 64)) :=
  h_prog_seq true false s.
Succeed Definition is_valid_value_32_64 (s : bstate 64) vk x (value : v 32) : bool := is_valid_value s vk x value.
(** The first [is_valid_value] conjunct of [kvar_defs2] has its own FFI type. *)
Succeed Definition kvar_defs2_bool_nat :
    (forall (s : state 64 bool) vk v0 (value : v 32),
       panSem.is_valid_value s vk v0 value =
       match panSem.lookup_kvar vk v0 s with
       | NONE => false
       | SOME w => bool_decide (shape_of value = shape_of w)
       end) /\
    (forall vk v0 value (s : state 64 nat),
       panSem.set_kvar vk v0 value s =
       match vk with Local => panSem.set_var v0 value s | Global => panSem.set_global v0 value s end) :=
  let K := @kvar_defs2 64 nat 16 32 bool in
  conj (proj1 (proj1 K)) (proj1 (proj1 (proj2 K))).

(** ** Equations of [mrec h_prog] *)

Ltac red_h_prog := cbn [h_prog].
Tactic Notation "red_h_prog" "in" hyp(H) := cbn [h_prog] in H.
Ltac cases := repeat (match goal with |- context [match ?x with _ => _ end] =>
                        lazymatch x with context [match _ with _ => _ end] => fail | _ => destruct x eqn:? end end;
                      try reflexivity).

Section Equations.
Context {a : N}.
(** The equations that HOL states at the type ['a ptree]. *)
#[local] Abbreviation h_prog := (@h_prog a (ffi_outcome + list word8)).
Implicit Types (p q : prog a) (s : bstate a).

Ltac mrec_simp := rewrite ?itree_bind_Ret, ?mrec_Ret, ?mrec_Tau, ?mrec_Vis_inl, ?mrec_Vis_inr.

#[local] Lemma LENGTH_app {X} (l1 l2 : list X) : LENGTH (l1 ++ l2) = LENGTH l1 + LENGTH l2.
Proof. induction l1 as [|x l1 IH]; [reflexivity|]. cbn [app LENGTH]. rewrite IH. lia. Qed.

Lemma bool_decide_sym {X} (x y : X) {d1 : Decision (x = y)} {d2 : Decision (y = x)} : bool_decide (x = y) = bool_decide (y = x).
Proof. unfold bool_decide. destruct (decide (x = y)), (decide (y = x)); congruence. Qed.

(*! HOL "cakeml/pancake/semantics/pan_itreeSemScript.sml" "mrec_While" *)
Theorem mrec_While : forall e p s,
  mrec h_prog (h_prog (While e p, s)) =
  match eval s e with
  | SOME (Val (Word w)) =>
      if bool_decide (w = n2w 0) then Ret (inr (NONE, s))
      else Tau (itree_bind (mrec h_prog (h_prog (p, s)))
             (fun x => match x with
                | inl l => Ret (inr (SOME Error, s))
                | inr (res, s') =>
                    match res with
                    | NONE => Tau (mrec h_prog (h_prog (While e p, s')))
                    | SOME Break => Ret (inr (NONE, s'))
                    | SOME Continue => Tau (mrec h_prog (h_prog (While e p, s')))
                    | _ => Ret (inr (res, s'))
                    end
                end))
  | _ => Ret (inr (SOME Error, s))
  end.
Proof.
  intros e p s. red_h_prog. unfold h_prog_while at 1. rewrite itree_iter_thm.
  destruct (eval s e) as [[[w]| |]|]; mrec_simp; try reflexivity.
  destruct (bool_decide (w = n2w 0)); cbn [negb]; mrec_simp; [reflexivity|].
  rewrite itree_bind_Vis, mrec_Vis_inl, mrec_bind. f_equal. f_equal. apply functional_extensionality. intros [l|[res s']].
  - rewrite itree_bind_Ret, mrec_Ret. reflexivity.
  - rewrite itree_bind_Ret. destruct res as [[]|]; mrec_simp; reflexivity.
Qed.

(*! HOL "cakeml/pancake/semantics/pan_itreeSemScript.sml" "mrec_Seq" *)
Theorem mrec_Seq : forall p q s,
  mrec h_prog (h_prog (Seq p q, s)) =
  Tau (itree_bind (mrec h_prog (h_prog (p, s)))
    (fun x => match x with
       | inl l => Ret (inr (SOME Error, s))
       | inr (NONE, s') =>
           Tau (itree_bind (mrec h_prog (h_prog (q, s')))
             (fun x => Ret (inr (match x with
                | inl v => (SOME Error, s)
                | inr (res, s') => (res, s')
                end))))
       | inr (SOME res, s') => Ret (inr (SOME res, s'))
       end)).
Proof.
  intros. red_h_prog. unfold h_prog_seq. rewrite mrec_Vis_inl, mrec_bind. f_equal. f_equal.
  apply functional_extensionality. intros [l|[[r|] s']]; mrec_simp; try reflexivity.
  rewrite mrec_bind. f_equal. f_equal. apply functional_extensionality. intros x. apply mrec_Ret.
Qed.

(*! HOL "cakeml/pancake/semantics/pan_itreeSemScript.sml" "mrec_Dec" *)
Theorem mrec_Dec : forall x sh e p s,
  mrec h_prog (h_prog (Dec x sh e p, s)) =
  match eval s e with
  | SOME v0 =>
      if bool_decide (shape_of v0 = sh)
      then Tau (itree_bind (mrec h_prog (h_prog (p, set_locals (locals s |+ (x, v0)) s)))
             (fun r => Ret (inr (match r with
                | inl l => (SOME Error, s)
                | inr (res, s') => (res, set_locals (res_var (locals s') (x, FLOOKUP (locals s) x)) s')
                end))))
      else Ret (inr (SOME Error, s))
  | _ => Ret (inr (SOME Error, s))
  end.
Proof.
  intros. red_h_prog. unfold h_prog_dec. destruct (eval s e) as [v0|]; [|apply mrec_Ret].
  rewrite (bool_decide_sym sh (shape_of v0) (d2 := classical_decision _)).
  destruct (bool_decide _); [|apply mrec_Ret]. rewrite mrec_Vis_inl, mrec_bind. f_equal. f_equal.
  apply functional_extensionality. intros r. apply mrec_Ret.
Qed.

(*! HOL "cakeml/pancake/semantics/pan_itreeSemScript.sml" "mrec_Assign" *)
Theorem mrec_Assign : forall vk x v0 s,
  mrec h_prog (h_prog (Assign vk x v0, s)) =
  match eval s v0 with
  | SOME v0 => Ret (inr (if is_valid_value s vk x v0 then (NONE, set_kvar vk x v0 s) else (SOME Error, s)))
  | _ => Ret (inr (SOME Error, s))
  end.
Proof. intros. red_h_prog. unfold h_prog_assign. rewrite mrec_Ret. destruct (eval s v0); reflexivity. Qed.

(*! HOL "cakeml/pancake/semantics/pan_itreeSemScript.sml" "mrec_Primitive" *)
Theorem mrec_Primitive : forall vname pop es s,
  mrec h_prog (h_prog (Primitive vname pop es, s)) =
  Ret (inr (match OPT_MMAP (eval s) es with
            | SOME vs =>
                match pan_primop pop vs with
                | SOME value =>
                    if is_valid_value s Local vname value then (NONE, set_var vname value s)
                    else (SOME Error, s)
                | NONE => (SOME Error, s)
                end
            | _ => (SOME Error, s)
            end)).
Proof. intros. apply mrec_Ret. Qed.

(*! HOL "cakeml/pancake/semantics/pan_itreeSemScript.sml" "mrec_If" *)
Theorem mrec_If : forall e p q s,
  mrec h_prog (h_prog (If e p q, s)) =
  match eval s e with
  | SOME (Val (Word v0)) =>
      Tau (itree_bind (mrec h_prog (h_prog (if negb (bool_decide (v0 = n2w 0)) then p else q, s)))
        (fun x => Ret (inr (match x with
           | inl l => (SOME Error, s)
           | inr (res, s') => (res, s')
           end))))
  | _ => Ret (inr (SOME Error, s))
  end.
Proof.
  intros. red_h_prog. unfold h_prog_cond. destruct (eval s e) as [[[w]| |]|]; try apply mrec_Ret.
  rewrite mrec_Vis_inl, mrec_bind. f_equal. f_equal. apply functional_extensionality. intros x. apply mrec_Ret.
Qed.

(*! HOL "cakeml/pancake/semantics/pan_itreeSemScript.sml" "mrec_Store" *)
Theorem mrec_Store : forall dst src s,
  mrec h_prog (h_prog (Store dst src, s)) =
  Ret (inr (match eval s dst, eval s src with
            | NONE, v3 => (SOME Error, s)
            | SOME (Val (Word ad)), NONE => (SOME Error, s)
            | SOME (Val (Word ad)), SOME v0 =>
                match mem_stores ad (flatten v0) (memaddrs s) (memory s) with
                | NONE => (SOME Error, s)
                | SOME m => (NONE, set_memory m s)
                end
            | _, _ => (SOME Error, s)
            end)).
Proof. intros. red_h_prog. unfold h_prog_store. rewrite mrec_Ret. cases. Qed.

(*! HOL "cakeml/pancake/semantics/pan_itreeSemScript.sml" "mrec_StoreByte" *)
Theorem mrec_StoreByte : forall dst src s,
  mrec h_prog (h_prog (StoreByte dst src, s)) =
  Ret (inr (match eval s dst, eval s src with
            | NONE, v3 => (SOME Error, s)
            | SOME (Val (Word ad)), NONE => (SOME Error, s)
            | SOME (Val (Word ad)), SOME (Val (Word v0)) =>
                match mem_store_byte (memory s) (memaddrs s) (be s) ad (w2w v0) with
                | NONE => (SOME Error, s)
                | SOME m => (NONE, set_memory m s)
                end
            | _, _ => (SOME Error, s)
            end)).
Proof. intros. red_h_prog. unfold h_prog_store_byte. rewrite mrec_Ret. cases. Qed.

(*! HOL "cakeml/pancake/semantics/pan_itreeSemScript.sml" "mrec_Store32" *)
Theorem mrec_Store32 : forall dst src s,
  mrec h_prog (h_prog (Store32 dst src, s)) =
  Ret (inr (match eval s dst, eval s src with
            | NONE, v3 => (SOME Error, s)
            | SOME (Val (Word ad)), NONE => (SOME Error, s)
            | SOME (Val (Word ad)), SOME (Val (Word v0)) =>
                match mem_store_32 (memory s) (memaddrs s) (be s) ad (w2w v0) with
                | NONE => (SOME Error, s)
                | SOME m => (NONE, set_memory m s)
                end
            | _, _ => (SOME Error, s)
            end)).
Proof. intros. red_h_prog. unfold h_prog_store_32. rewrite mrec_Ret. cases. Qed.

(*! HOL "cakeml/pancake/semantics/pan_itreeSemScript.sml" "mrec_ShMemLoad" *)
Theorem mrec_ShMemLoad : forall op vk v0 addr s,
  mrec h_prog (h_prog (ShMemLoad op vk v0 addr, s)) =
  match eval s addr, lookup_kvar vk v0 s with
  | SOME (Val (Word ad)), SOME (Val _) =>
      if nb_op op =? 0 then
        if classical_dec (ad IN sh_memaddrs s) then
          Vis (SharedMem MappedRead, ([n2w 0], word_to_bytes ad false))
            (fun res => Tau (mrec h_prog (Ret (inr
               (match res with
                | inl (inl outcome) =>
                    (SOME (FinalFFI (Final_event (SharedMem MappedRead) [n2w 0] (word_to_bytes ad false) outcome)),
                     empty_locals s)
                | inl (inr new_bytes) =>
                    if LENGTH new_bytes =? dimindex a DIV 8 then
                      (NONE, set_kvar vk v0 (ValWord (word_of_bytes false (n2w 0) new_bytes)) s)
                    else
                      (SOME (FinalFFI (Final_event (SharedMem MappedRead) [n2w 0] (word_to_bytes ad false) FFI_failed)),
                       empty_locals s)
                | inr _ => (SOME Error, s)
                end)))))
        else Ret (inr (SOME Error, s))
      else if classical_dec (byte_align ad IN sh_memaddrs s) then
        Vis (SharedMem MappedRead, ([n2w (nb_op op)], word_to_bytes ad false))
          (fun res => Tau (mrec h_prog (Ret (inr
             (match res with
              | inl (inl outcome) =>
                  (SOME (FinalFFI (Final_event (SharedMem MappedRead) [n2w (nb_op op)] (word_to_bytes ad false) outcome)),
                   empty_locals s)
              | inl (inr new_bytes) =>
                  if LENGTH new_bytes =? dimindex a DIV 8 then
                    (NONE, set_kvar vk v0 (ValWord (word_of_bytes false (n2w 0) new_bytes)) s)
                  else
                    (SOME (FinalFFI (Final_event (SharedMem MappedRead) [n2w (nb_op op)] (word_to_bytes ad false) FFI_failed)),
                     empty_locals s)
              | inr _ => (SOME Error, s)
              end)))))
      else Ret (inr (SOME Error, s))
  | _, _ => Ret (inr (SOME Error, s))
  end.
Proof.
  intros. red_h_prog. unfold h_prog_sh_mem_load.
  destruct (eval s addr) as [[[ad]| |]|]; try apply mrec_Ret.
  destruct (lookup_kvar vk v0 s) as [[w'| |]|]; try apply mrec_Ret. cbv zeta. rewrite LENGTH_word_to_bytes.
  destruct (N.eqb_spec (nb_op op) 0) as [->|_]; destruct (classical_dec _); try apply mrec_Ret; apply mrec_Vis_inr.
Qed.

(*! HOL "cakeml/pancake/semantics/pan_itreeSemScript.sml" "mrec_ShMemStore" *)
Theorem mrec_ShMemStore : forall op addr e s,
  mrec h_prog (h_prog (ShMemStore op addr e, s)) =
  match eval s addr, eval s e with
  | SOME (Val (Word ad)), SOME (Val (Word w)) =>
      if nb_op op =? 0 then
        if classical_dec (ad IN sh_memaddrs s) then
          Vis (SharedMem MappedWrite, ([n2w 0], word_to_bytes w false ++ word_to_bytes ad false))
            (fun res => Tau (mrec h_prog (Ret (inr
               (match res with
                | inl (inl outcome) =>
                    (SOME (FinalFFI (Final_event (SharedMem MappedWrite) [n2w 0]
                       (word_to_bytes w false ++ word_to_bytes ad false) outcome)), s)
                | inl (inr new_bytes) =>
                    if LENGTH new_bytes =? 2 * (dimindex a DIV 8) then (NONE, s)
                    else
                      (SOME (FinalFFI (Final_event (SharedMem MappedWrite) [n2w 0]
                         (word_to_bytes w false ++ word_to_bytes ad false) FFI_failed)), s)
                | inr _ => (SOME Error, s)
                end)))))
        else Ret (inr (SOME Error, s))
      else if classical_dec (byte_align ad IN sh_memaddrs s) then
        Vis (SharedMem MappedWrite, ([n2w (nb_op op)], TAKE (nb_op op) (word_to_bytes w false) ++ word_to_bytes ad false))
          (fun res => Tau (mrec h_prog (Ret (inr
             (match res with
              | inl (inl outcome) =>
                  (SOME (FinalFFI (Final_event (SharedMem MappedWrite) [n2w (nb_op op)]
                     (TAKE (nb_op op) (word_to_bytes w false) ++ word_to_bytes ad false) outcome)), s)
              | inl (inr new_bytes) =>
                  if LENGTH new_bytes =? LENGTH (TAKE (nb_op op) (word_to_bytes w false)) + dimindex a DIV 8
                  then (NONE, s)
                  else
                    (SOME (FinalFFI (Final_event (SharedMem MappedWrite) [n2w (nb_op op)]
                       (TAKE (nb_op op) (word_to_bytes w false) ++ word_to_bytes ad false) FFI_failed)), s)
              | inr v1 => (SOME Error, s)
              end)))))
      else Ret (inr (SOME Error, s))
  | _, _ => Ret (inr (SOME Error, s))
  end.
Proof.
  intros. red_h_prog. unfold h_prog_sh_mem_store.
  destruct (eval s addr) as [[[ad]| |]|]; try apply mrec_Ret.
  destruct (eval s e) as [[[w]| |]|]; try apply mrec_Ret. cbv zeta. rewrite !LENGTH_app, !LENGTH_word_to_bytes.
  replace (dimindex a DIV 8 + dimindex a DIV 8) with (2 * (dimindex a DIV 8)) by lia.
  destruct (N.eqb_spec (nb_op op) 0) as [->|_]; destruct (classical_dec _); try apply mrec_Ret; apply mrec_Vis_inr.
Qed.

(*! HOL "cakeml/pancake/semantics/pan_itreeSemScript.sml" "mrec_Call" *)
Theorem mrec_Call : forall typ fname aexps s,
  mrec h_prog (h_prog (Call typ fname aexps, s)) =
  match OPT_MMAP (eval s) aexps with
  | NONE => Ret (inr (SOME Error, s))
  | SOME args =>
      match lookup_code (code s) fname args with
      | NONE => Ret (inr (SOME Error, s))
      | SOME (q, (r, rsh)) =>
          Tau (itree_bind (mrec h_prog (h_prog (q, set_locals r s)))
                 (fun x => mrec h_prog (h_handle_call_ret typ rsh s x)))
      end
  end.
Proof.
  intros. red_h_prog. unfold h_prog_call. destruct (OPT_MMAP _ _); [|apply mrec_Ret].
  destruct (lookup_code _ _ _) as [[q [r rsh]]|]; [|apply mrec_Ret]. rewrite mrec_Vis_inl, mrec_bind. reflexivity.
Qed.

(*! HOL "cakeml/pancake/semantics/pan_itreeSemScript.sml" "mrec_DecCall" *)
Theorem mrec_DecCall : forall rt sh fname aexps prog0 s,
  mrec h_prog (h_prog (DecCall rt sh fname aexps prog0, s)) =
  match OPT_MMAP (eval s) aexps with
  | NONE => Ret (inr (SOME Error, s))
  | SOME args =>
      match lookup_code (code s) fname args with
      | NONE => Ret (inr (SOME Error, s))
      | SOME (q, (r, rsh)) =>
          Tau (itree_bind (mrec h_prog (h_prog (q, set_locals r s)))
                 (fun x => mrec h_prog (h_handle_deccall_ret rt sh prog0 rsh s x)))
      end
  end.
Proof.
  intros. red_h_prog. unfold h_prog_deccall. destruct (OPT_MMAP _ _); [|apply mrec_Ret].
  destruct (lookup_code _ _ _) as [[q [r rsh]]|]; [|apply mrec_Ret]. rewrite mrec_Vis_inl, mrec_bind. reflexivity.
Qed.
(*! HOL "cakeml/pancake/semantics/pan_itreeSemScript.sml" "mrec_h_handle_call_ret_lemma" *)
Theorem mrec_h_handle_call_ret_lemma : forall {Y} ct rsh s (res : Y + (option (result a) * bstate a)),
  (mrec h_prog (h_handle_call_ret ct rsh s res) : ptree a) =
  match res with
  | inr (NONE, s') => Ret (inr (SOME Error, s'))
  | inr (SOME Break, s') => Ret (inr (SOME Error, s'))
  | inr (SOME Continue, s') => Ret (inr (SOME Error, s'))
  | inr (SOME (Exception eid exn), s') =>
      match ct with
      | SOME (_, SOME (eid', (evar, p))) =>
          if bool_decide (eid' = eid) then
            match FLOOKUP (eshapes s) eid with
            | SOME sh =>
                if andb (bool_decide (shape_of exn = sh)) (is_valid_value s Local evar exn)
                then Tau (itree_bind
                       (mrec h_prog (h_prog (p, set_var evar exn (set_locals (locals s) s'))))
                       (fun x => mrec h_prog (Ret (inr (match x with
                          | inl _ => (SOME Error, s')
                          | inr (q, t) => (q, t)
                          end)))))
                else Ret (inr (SOME Error, s'))
            | NONE => Ret (inr (SOME Error, s'))
            end
          else Ret (inr (SOME (Exception eid exn), empty_locals s'))
      | _ => Ret (inr (SOME (Exception eid exn), empty_locals s'))
      end
  | inr (SOME (Return retv), s') =>
      if negb (bool_decide (shape_of retv = rsh)) then Ret (inr (SOME Error, s')) else
      match ct with
      | NONE => Ret (inr (SOME (Return retv), empty_locals s'))
      | SOME (NONE, _) => Ret (inr (NONE, set_locals (locals s) s'))
      | SOME (SOME (rk, rt), _) =>
          if is_valid_value s rk rt retv
          then Ret (inr (NONE, set_kvar rk rt retv (set_locals (locals s) s')))
          else Ret (inr (SOME Error, s'))
      end
  | inr (res, s') => Ret (inr (res, empty_locals s'))
  | inl _ => Ret (inr (SOME Error, s))
  end.
Proof.
  intros Y ct rsh s [l|[[[]|] s']]; cbn [h_handle_call_ret]; try apply mrec_Ret.
  - destruct (negb _); [apply mrec_Ret|]. destruct ct as [[[[rk rt]|] h]|]; try apply mrec_Ret.
    destruct (is_valid_value _ _ _ _); apply mrec_Ret.
  - destruct ct as [[r [[eid' [evar p]]|]]|]; try apply mrec_Ret.
    match goal with |- context [@bool_decide (?x = eid') ?d] => rewrite (@bool_decide_sym _ x eid' d _) end.
    destruct (bool_decide _); [|apply mrec_Ret]. destruct (FLOOKUP _ _) as [sh|]; [|apply mrec_Ret].
    destruct (andb _ _); [|apply mrec_Ret]. rewrite mrec_Vis_inl, mrec_bind. reflexivity.
Qed.

(*! HOL "cakeml/pancake/semantics/pan_itreeSemScript.sml" "mrec_h_handle_deccall_ret_lemma" *)
Theorem mrec_h_handle_deccall_ret_lemma : forall {Y} rt sh p rsh s (res : Y + (option (result a) * bstate a)),
  (mrec h_prog (h_handle_deccall_ret rt sh p rsh s res) : ptree a) =
  match res with
  | inr (NONE, s') => Ret (inr (SOME Error, s'))
  | inr (SOME Break, s') => Ret (inr (SOME Error, s'))
  | inr (SOME Continue, s') => Ret (inr (SOME Error, s'))
  | inr (SOME (Return retv), s') =>
      if andb (bool_decide (shape_of retv = sh)) (bool_decide (shape_of retv = rsh)) then
        Tau (itree_bind
          (mrec h_prog (h_prog (p, set_var rt retv (set_locals (locals s) s'))))
          (fun x => mrec h_prog (Ret (inr (match x with
             | inl v0 => (SOME Error, s')
             | inr (q, r') => (q, set_locals (res_var (locals r') (rt, FLOOKUP (locals s) rt)) r')
             end)))))
      else Ret (inr (SOME Error, s'))
  | inr (res, s') => Ret (inr (res, empty_locals s'))
  | inl _ => Ret (inr (SOME Error, s))
  end.
Proof.
  intros Y rt sh p rsh s [l|[[[]|] s']]; cbn [h_handle_deccall_ret]; try apply mrec_Ret.
  destruct (andb _ _); [|apply mrec_Ret]. rewrite mrec_Vis_inl, mrec_bind. reflexivity.
Qed.
End Equations.

(** The equations that HOL states without a type annotation: the left results
    of [h_prog] are arbitrary. *)
Section GeneralEquations.
Context {a : N}.
Implicit Types (p q : prog a) (s : bstate a).

(*! HOL "cakeml/pancake/semantics/pan_itreeSemScript.sml" "mrec_prog_triv" *)
Theorem mrec_prog_triv : forall {X1 X2 X3 X4 X5} s x y,
  (mrec h_prog (h_prog (Skip, s)) : itree (answer a) ev (X1 + (option (result a) * bstate a))) = Ret (inr (NONE, s)) /\
  (mrec h_prog (h_prog (panLang.Break, s)) : itree (answer a) ev (X2 + (option (result a) * bstate a))) = Ret (inr (SOME Break, s)) /\
  (mrec h_prog (h_prog (Tick, s)) : itree (answer a) ev (X3 + (option (result a) * bstate a))) = Ret (inr (NONE, s)) /\
  (mrec h_prog (h_prog (Annot x y, s)) : itree (answer a) ev (X4 + (option (result a) * bstate a))) = Ret (inr (NONE, s)) /\
  (mrec h_prog (h_prog (panLang.Continue, s)) : itree (answer a) ev (X5 + (option (result a) * bstate a))) = Ret (inr (SOME Continue, s)).
Proof. intros. repeat split; apply mrec_Ret. Qed.

(*! HOL "cakeml/pancake/semantics/pan_itreeSemScript.sml" "mrec_Return" *)
Theorem mrec_Return : forall {X} e s,
  (mrec h_prog (h_prog (panLang.Return e, s)) : itree (answer a) ev (X + (option (result a) * bstate a))) =
  Ret (inr (match eval s e with
            | NONE => (SOME Error, s)
            | SOME v0 =>
                if size_of_sh_with_ctxt (structs s) (shape_of v0) <=? 32
                then (SOME (Return v0), empty_locals s) else (SOME Error, s)
            end)).
Proof. intros. red_h_prog. unfold h_prog_return. rewrite mrec_Ret. cases. Qed.

(*! HOL "cakeml/pancake/semantics/pan_itreeSemScript.sml" "mrec_Raise" *)
Theorem mrec_Raise : forall {X} eid e s,
  (mrec h_prog (h_prog (Raise eid e, s)) : itree (answer a) ev (X + (option (result a) * bstate a))) =
  Ret (inr (match FLOOKUP (eshapes s) eid, eval s e with
            | SOME sh, SOME v0 =>
                if andb (bool_decide (shape_of v0 = sh)) (size_of_sh_with_ctxt (structs s) (shape_of v0) <=? 32)
                then (SOME (Exception eid v0), empty_locals s) else (SOME Error, s)
            | _, _ => (SOME Error, s)
            end)).
Proof. intros. apply mrec_Ret. Qed.

(*! HOL "cakeml/pancake/semantics/pan_itreeSemScript.sml" "mrec_ExtCall" *)
Theorem mrec_ExtCall : forall {X} ffiname cptr clen aptr alen s,
  (mrec h_prog (h_prog (panLang.ExtCall ffiname cptr clen aptr alen, s)) : itree (answer a) ev (X + (option (result a) * bstate a))) =
  match eval s cptr, eval s clen, eval s aptr, eval s alen with
  | SOME (Val (Word c3)), SOME (Val (Word c2)), SOME (Val (Word c')), SOME (Val (Word c)) =>
      match read_bytearray c3 (w2n c2) (mem_load_byte (memory s) (memaddrs s) (be s)) with
      | SOME x' =>
          match read_bytearray c' (w2n c) (mem_load_byte (memory s) (memaddrs s) (be s)) with
          | SOME x =>
              if negb (bool_decide (explode ffiname = [])) then
                Vis (ffi.ExtCall ffiname, (x', x))
                  (fun res => Tau (mrec h_prog (Ret (inr
                     (match res with
                      | inl (inl outcome) =>
                          (SOME (FinalFFI (Final_event (ffi.ExtCall ffiname) x' x outcome)), empty_locals s)
                      | inl (inr new_bytes) =>
                          if LENGTH new_bytes =? LENGTH x then
                            (NONE, set_memory (write_bytearray c' new_bytes (memory s) (memaddrs s) (be s)) s)
                          else
                            (SOME (FinalFFI (Final_event (ffi.ExtCall ffiname) x' x FFI_failed)), empty_locals s)
                      | inr _ => (SOME Error, s)
                      end)))))
              else Ret (inr (NONE, set_memory (write_bytearray c' x (memory s) (memaddrs s) (be s)) s))
          | _ => Ret (inr (SOME Error, s))
          end
      | _ => Ret (inr (SOME Error, s))
      end
  | _, _, _, _ => Ret (inr (SOME Error, s))
  end.
Proof.
  intros. red_h_prog. unfold h_prog_ext_call.
  destruct (eval s cptr) as [[[c3]| |]|]; try apply mrec_Ret.
  destruct (eval s clen) as [[[c2]| |]|]; try apply mrec_Ret.
  destruct (eval s aptr) as [[[c']| |]|]; try apply mrec_Ret.
  destruct (eval s alen) as [[[c]| |]|]; try apply mrec_Ret.
  destruct (read_bytearray c3 _ _); [|apply mrec_Ret]. destruct (read_bytearray c' _ _); [|apply mrec_Ret].
  destruct (negb _); [apply mrec_Vis_inr|apply mrec_Ret].
Qed.

(*! HOL "cakeml/pancake/semantics/pan_itreeSemScript.sml" "mrec_Ret_INR" *)
Theorem mrec_Ret_INR : forall {X} p s (x : X + (option (result a) * bstate a)),
  mrec h_prog (h_prog (p, s)) = Ret x -> exists y, x = inr y.
Proof.
  intros X p s x H.
  assert (HR : forall y, mrec (@h_prog a (ffi_outcome + list word8)) (Ret (inr y)) = Ret x -> exists y, x = inr y).
  { intros y K. rewrite mrec_Ret in K. apply (proj1 (Ret_11 _ _)) in K. eauto. }
  assert (HV : forall e k, mrec (@h_prog a (ffi_outcome + list word8)) (Vis e k) = Ret x -> exists y, x = inr y).
  { intros [d|e] k K; [rewrite mrec_Vis_inl in K; destruct (Ret_ne_Tau _ _ (eq_sym K))
                      |rewrite mrec_Vis_inr in K; destruct (Ret_ne_Vis _ _ _ (eq_sym K))]. }
  destruct p; red_h_prog in H; try exact (HR _ H); try exact (HV _ _ H).
  all: try (unfold h_prog_while in H; rewrite itree_iter_thm in H).
  all: repeat match type of H with
    | mrec _ (h_prog_dec _ _ _ _ _) = _ => unfold h_prog_dec in H
    | mrec _ (h_prog_cond _ _ _ _) = _ => unfold h_prog_cond in H
    | mrec _ (h_prog_call _ _ _ _) = _ => unfold h_prog_call in H
    | mrec _ (h_prog_deccall _ _ _ _ _ _) = _ => unfold h_prog_deccall in H
    | mrec _ (h_prog_ext_call _ _ _ _ _ _) = _ => unfold h_prog_ext_call in H
    | mrec _ (h_prog_sh_mem_load _ _ _ _ _) = _ => unfold h_prog_sh_mem_load in H; cbv zeta in H
    | mrec _ (h_prog_sh_mem_store _ _ _ _) = _ => unfold h_prog_sh_mem_store in H; cbv zeta in H
    | mrec _ (itree_bind (Ret _) _) = _ => rewrite itree_bind_Ret in H
    | mrec _ (itree_bind (Vis _ _) _) = _ => rewrite itree_bind_Vis in H
    | mrec _ (Ret (inr _)) = _ => exact (HR _ H)
    | mrec _ (Vis _ _) = _ => exact (HV _ _ H)
    | context [match ?y with _ => _ end] => lazymatch y with context [match _ with _ => _ end] => fail | _ => destruct y end
    end.
Qed.
End GeneralEquations.

(** *** HOL's bundles of equations

    The first three theorems keep their free type of answers; the others are
    at the type ['a ptree]. *)

Section EquationBundles.
Context {a : N}.
#[local] Abbreviation hprogX := (@h_prog a _).
#[local] Abbreviation h_prog := (@h_prog a (ffi_outcome + list word8)).
Implicit Types (p q : prog a) (s : bstate a).

(*! HOL "cakeml/pancake/semantics/pan_itreeSemScript.sml" "mrec_prog_simps" *)
Theorem mrec_prog_simps : forall {X1 X2 X3 X4 X5 : Type},
  (forall s x y,
     (mrec hprogX (hprogX (Skip, s)) : itree (answer a) ev (X1 + (option (result a) * bstate a))) = Ret (inr (NONE, s)) /\
     (mrec hprogX (hprogX (panLang.Break, s)) : itree (answer a) ev (X2 + (option (result a) * bstate a))) = Ret (inr (SOME Break, s)) /\
     (mrec hprogX (hprogX (Tick, s)) : itree (answer a) ev (X3 + (option (result a) * bstate a))) = Ret (inr (NONE, s)) /\
     (mrec hprogX (hprogX (Annot x y, s)) : itree (answer a) ev (X4 + (option (result a) * bstate a))) = Ret (inr (NONE, s)) /\
     (mrec hprogX (hprogX (panLang.Continue, s)) : itree (answer a) ev (X5 + (option (result a) * bstate a))) = Ret (inr (SOME Continue, s))) /\
  (forall e s,
     (mrec hprogX (hprogX (panLang.Return e, s)) : itree (answer a) ev (X1 + (option (result a) * bstate a))) =
     Ret (inr (match eval s e with
               | NONE => (SOME Error, s)
               | SOME v0 =>
                   if size_of_sh_with_ctxt (structs s) (shape_of v0) <=? 32
                   then (SOME (Return v0), empty_locals s) else (SOME Error, s)
               end))) /\
  (forall eid e s,
     (mrec hprogX (hprogX (Raise eid e, s)) : itree (answer a) ev (X1 + (option (result a) * bstate a))) =
     Ret (inr (match FLOOKUP (eshapes s) eid, eval s e with
               | SOME sh, SOME v0 =>
                   if andb (bool_decide (shape_of v0 = sh)) (size_of_sh_with_ctxt (structs s) (shape_of v0) <=? 32)
                   then (SOME (Exception eid v0), empty_locals s) else (SOME Error, s)
               | _, _ => (SOME Error, s)
               end))) /\
  (forall x sh e p s,
     mrec h_prog (h_prog (Dec x sh e p, s)) =
     match eval s e with
     | SOME v0 =>
         if bool_decide (shape_of v0 = sh)
         then Tau (itree_bind (mrec h_prog (h_prog (p, set_locals (locals s |+ (x, v0)) s)))
                (fun r => Ret (inr (match r with
                   | inl l => (SOME Error, s)
                   | inr (res, s') => (res, set_locals (res_var (locals s') (x, FLOOKUP (locals s) x)) s')
                   end))))
         else Ret (inr (SOME Error, s))
     | _ => Ret (inr (SOME Error, s))
     end) /\
  (forall vk x v0 s,
     mrec h_prog (h_prog (Assign vk x v0, s)) =
     match eval s v0 with
     | SOME v0 => Ret (inr (if is_valid_value s vk x v0 then (NONE, set_kvar vk x v0 s) else (SOME Error, s)))
     | _ => Ret (inr (SOME Error, s))
     end) /\
  (forall vname pop es s,
     mrec h_prog (h_prog (Primitive vname pop es, s)) =
     Ret (inr (match OPT_MMAP (eval s) es with
               | SOME vs =>
                   match pan_primop pop vs with
                   | SOME value =>
                       if is_valid_value s Local vname value then (NONE, set_var vname value s)
                       else (SOME Error, s)
                   | NONE => (SOME Error, s)
                   end
               | _ => (SOME Error, s)
               end))) /\
  (forall dst src s,
     mrec h_prog (h_prog (Store dst src, s)) =
     Ret (inr (match eval s dst, eval s src with
               | NONE, v3 => (SOME Error, s)
               | SOME (Val (Word ad)), NONE => (SOME Error, s)
               | SOME (Val (Word ad)), SOME v0 =>
                   match mem_stores ad (flatten v0) (memaddrs s) (memory s) with
                   | NONE => (SOME Error, s)
                   | SOME m => (NONE, set_memory m s)
                   end
               | _, _ => (SOME Error, s)
               end))) /\
  (forall dst src s,
     mrec h_prog (h_prog (Store32 dst src, s)) =
     Ret (inr (match eval s dst, eval s src with
               | NONE, v3 => (SOME Error, s)
               | SOME (Val (Word ad)), NONE => (SOME Error, s)
               | SOME (Val (Word ad)), SOME (Val (Word v0)) =>
                   match mem_store_32 (memory s) (memaddrs s) (be s) ad (w2w v0) with
                   | NONE => (SOME Error, s)
                   | SOME m => (NONE, set_memory m s)
                   end
               | _, _ => (SOME Error, s)
               end))) /\
  (forall dst src s,
     mrec h_prog (h_prog (StoreByte dst src, s)) =
     Ret (inr (match eval s dst, eval s src with
               | NONE, v3 => (SOME Error, s)
               | SOME (Val (Word ad)), NONE => (SOME Error, s)
               | SOME (Val (Word ad)), SOME (Val (Word v0)) =>
                   match mem_store_byte (memory s) (memaddrs s) (be s) ad (w2w v0) with
                   | NONE => (SOME Error, s)
                   | SOME m => (NONE, set_memory m s)
                   end
               | _, _ => (SOME Error, s)
               end))).
Proof.
  intros. exact (conj mrec_prog_triv (conj mrec_Return (conj mrec_Raise (conj mrec_Dec (conj mrec_Assign
    (conj mrec_Primitive (conj mrec_Store (conj mrec_Store32 mrec_StoreByte)))))))).
Qed.

(*! HOL "cakeml/pancake/semantics/pan_itreeSemScript.sml" "mrec_prog_nonrec" *)
Theorem mrec_prog_nonrec : forall {X1 X2 X3 X4 X5 : Type},
  ((forall s x y,
      (mrec hprogX (hprogX (Skip, s)) : itree (answer a) ev (X1 + (option (result a) * bstate a))) = Ret (inr (NONE, s)) /\
      (mrec hprogX (hprogX (panLang.Break, s)) : itree (answer a) ev (X2 + (option (result a) * bstate a))) = Ret (inr (SOME Break, s)) /\
      (mrec hprogX (hprogX (Tick, s)) : itree (answer a) ev (X3 + (option (result a) * bstate a))) = Ret (inr (NONE, s)) /\
      (mrec hprogX (hprogX (Annot x y, s)) : itree (answer a) ev (X4 + (option (result a) * bstate a))) = Ret (inr (NONE, s)) /\
      (mrec hprogX (hprogX (panLang.Continue, s)) : itree (answer a) ev (X5 + (option (result a) * bstate a))) = Ret (inr (SOME Continue, s))) /\
   (forall e s,
      (mrec hprogX (hprogX (panLang.Return e, s)) : itree (answer a) ev (X1 + (option (result a) * bstate a))) =
      Ret (inr (match eval s e with
                | NONE => (SOME Error, s)
                | SOME v0 =>
                    if size_of_sh_with_ctxt (structs s) (shape_of v0) <=? 32
                    then (SOME (Return v0), empty_locals s) else (SOME Error, s)
                end))) /\
   (forall eid e s,
      (mrec hprogX (hprogX (Raise eid e, s)) : itree (answer a) ev (X1 + (option (result a) * bstate a))) =
      Ret (inr (match FLOOKUP (eshapes s) eid, eval s e with
                | SOME sh, SOME v0 =>
                    if andb (bool_decide (shape_of v0 = sh)) (size_of_sh_with_ctxt (structs s) (shape_of v0) <=? 32)
                    then (SOME (Exception eid v0), empty_locals s) else (SOME Error, s)
                | _, _ => (SOME Error, s)
                end))) /\
   (forall x sh e p s,
      mrec h_prog (h_prog (Dec x sh e p, s)) =
      match eval s e with
      | SOME v0 =>
          if bool_decide (shape_of v0 = sh)
          then Tau (itree_bind (mrec h_prog (h_prog (p, set_locals (locals s |+ (x, v0)) s)))
                 (fun r => Ret (inr (match r with
                    | inl l => (SOME Error, s)
                    | inr (res, s') => (res, set_locals (res_var (locals s') (x, FLOOKUP (locals s) x)) s')
                    end))))
          else Ret (inr (SOME Error, s))
      | _ => Ret (inr (SOME Error, s))
      end) /\
   (forall vk x v0 s,
      mrec h_prog (h_prog (Assign vk x v0, s)) =
      match eval s v0 with
      | SOME v0 => Ret (inr (if is_valid_value s vk x v0 then (NONE, set_kvar vk x v0 s) else (SOME Error, s)))
      | _ => Ret (inr (SOME Error, s))
      end) /\
   (forall vname pop es s,
      mrec h_prog (h_prog (Primitive vname pop es, s)) =
      Ret (inr (match OPT_MMAP (eval s) es with
                | SOME vs =>
                    match pan_primop pop vs with
                    | SOME value =>
                        if is_valid_value s Local vname value then (NONE, set_var vname value s)
                        else (SOME Error, s)
                    | NONE => (SOME Error, s)
                    end
                | _ => (SOME Error, s)
                end))) /\
   (forall dst src s,
      mrec h_prog (h_prog (Store dst src, s)) =
      Ret (inr (match eval s dst, eval s src with
                | NONE, v3 => (SOME Error, s)
                | SOME (Val (Word ad)), NONE => (SOME Error, s)
                | SOME (Val (Word ad)), SOME v0 =>
                    match mem_stores ad (flatten v0) (memaddrs s) (memory s) with
                    | NONE => (SOME Error, s)
                    | SOME m => (NONE, set_memory m s)
                    end
                | _, _ => (SOME Error, s)
                end))) /\
   (forall dst src s,
      mrec h_prog (h_prog (Store32 dst src, s)) =
      Ret (inr (match eval s dst, eval s src with
                | NONE, v3 => (SOME Error, s)
                | SOME (Val (Word ad)), NONE => (SOME Error, s)
                | SOME (Val (Word ad)), SOME (Val (Word v0)) =>
                    match mem_store_32 (memory s) (memaddrs s) (be s) ad (w2w v0) with
                    | NONE => (SOME Error, s)
                    | SOME m => (NONE, set_memory m s)
                    end
                | _, _ => (SOME Error, s)
                end))) /\
   (forall dst src s,
      mrec h_prog (h_prog (StoreByte dst src, s)) =
      Ret (inr (match eval s dst, eval s src with
                | NONE, v3 => (SOME Error, s)
                | SOME (Val (Word ad)), NONE => (SOME Error, s)
                | SOME (Val (Word ad)), SOME (Val (Word v0)) =>
                    match mem_store_byte (memory s) (memaddrs s) (be s) ad (w2w v0) with
                    | NONE => (SOME Error, s)
                    | SOME m => (NONE, set_memory m s)
                    end
                | _, _ => (SOME Error, s)
                end)))) /\
  (forall op addr e s,
     mrec h_prog (h_prog (ShMemStore op addr e, s)) =
     match eval s addr, eval s e with
     | SOME (Val (Word ad)), SOME (Val (Word w)) =>
         if nb_op op =? 0 then
           if classical_dec (ad IN sh_memaddrs s) then
             Vis (SharedMem MappedWrite, ([n2w 0], word_to_bytes w false ++ word_to_bytes ad false))
               (fun res => Tau (mrec h_prog (Ret (inr
                  (match res with
                   | inl (inl outcome) =>
                       (SOME (FinalFFI (Final_event (SharedMem MappedWrite) [n2w 0]
                          (word_to_bytes w false ++ word_to_bytes ad false) outcome)), s)
                   | inl (inr new_bytes) =>
                       if LENGTH new_bytes =? 2 * (dimindex a DIV 8) then (NONE, s)
                       else
                         (SOME (FinalFFI (Final_event (SharedMem MappedWrite) [n2w 0]
                            (word_to_bytes w false ++ word_to_bytes ad false) FFI_failed)), s)
                   | inr _ => (SOME Error, s)
                   end)))))
           else Ret (inr (SOME Error, s))
         else if classical_dec (byte_align ad IN sh_memaddrs s) then
           Vis (SharedMem MappedWrite, ([n2w (nb_op op)], TAKE (nb_op op) (word_to_bytes w false) ++ word_to_bytes ad false))
             (fun res => Tau (mrec h_prog (Ret (inr
                (match res with
                 | inl (inl outcome) =>
                     (SOME (FinalFFI (Final_event (SharedMem MappedWrite) [n2w (nb_op op)]
                        (TAKE (nb_op op) (word_to_bytes w false) ++ word_to_bytes ad false) outcome)), s)
                 | inl (inr new_bytes) =>
                     if LENGTH new_bytes =? LENGTH (TAKE (nb_op op) (word_to_bytes w false)) + dimindex a DIV 8
                     then (NONE, s)
                     else
                       (SOME (FinalFFI (Final_event (SharedMem MappedWrite) [n2w (nb_op op)]
                          (TAKE (nb_op op) (word_to_bytes w false) ++ word_to_bytes ad false) FFI_failed)), s)
                 | inr v1 => (SOME Error, s)
                 end)))))
         else Ret (inr (SOME Error, s))
     | _, _ => Ret (inr (SOME Error, s))
     end) /\
  (forall op vk v0 addr s,
     mrec h_prog (h_prog (ShMemLoad op vk v0 addr, s)) =
     match eval s addr, lookup_kvar vk v0 s with
     | SOME (Val (Word ad)), SOME (Val _) =>
         if nb_op op =? 0 then
           if classical_dec (ad IN sh_memaddrs s) then
             Vis (SharedMem MappedRead, ([n2w 0], word_to_bytes ad false))
               (fun res => Tau (mrec h_prog (Ret (inr
                  (match res with
                   | inl (inl outcome) =>
                       (SOME (FinalFFI (Final_event (SharedMem MappedRead) [n2w 0] (word_to_bytes ad false) outcome)),
                        empty_locals s)
                   | inl (inr new_bytes) =>
                       if LENGTH new_bytes =? dimindex a DIV 8 then
                         (NONE, set_kvar vk v0 (ValWord (word_of_bytes false (n2w 0) new_bytes)) s)
                       else
                         (SOME (FinalFFI (Final_event (SharedMem MappedRead) [n2w 0] (word_to_bytes ad false) FFI_failed)),
                          empty_locals s)
                   | inr _ => (SOME Error, s)
                   end)))))
           else Ret (inr (SOME Error, s))
         else if classical_dec (byte_align ad IN sh_memaddrs s) then
           Vis (SharedMem MappedRead, ([n2w (nb_op op)], word_to_bytes ad false))
             (fun res => Tau (mrec h_prog (Ret (inr
                (match res with
                 | inl (inl outcome) =>
                     (SOME (FinalFFI (Final_event (SharedMem MappedRead) [n2w (nb_op op)] (word_to_bytes ad false) outcome)),
                      empty_locals s)
                 | inl (inr new_bytes) =>
                     if LENGTH new_bytes =? dimindex a DIV 8 then
                       (NONE, set_kvar vk v0 (ValWord (word_of_bytes false (n2w 0) new_bytes)) s)
                     else
                       (SOME (FinalFFI (Final_event (SharedMem MappedRead) [n2w (nb_op op)] (word_to_bytes ad false) FFI_failed)),
                        empty_locals s)
                 | inr _ => (SOME Error, s)
                 end)))))
         else Ret (inr (SOME Error, s))
     | _, _ => Ret (inr (SOME Error, s))
     end) /\
  (forall p q s,
     mrec h_prog (h_prog (Seq p q, s)) =
     Tau (itree_bind (mrec h_prog (h_prog (p, s)))
       (fun x => match x with
          | inl l => Ret (inr (SOME Error, s))
          | inr (NONE, s') =>
              Tau (itree_bind (mrec h_prog (h_prog (q, s')))
                (fun x => Ret (inr (match x with
                   | inl v => (SOME Error, s)
                   | inr (res, s') => (res, s')
                   end))))
          | inr (SOME res, s') => Ret (inr (SOME res, s'))
          end))) /\
  (forall typ fname aexps s,
     mrec h_prog (h_prog (Call typ fname aexps, s)) =
     match OPT_MMAP (eval s) aexps with
     | NONE => Ret (inr (SOME Error, s))
     | SOME args =>
         match lookup_code (code s) fname args with
         | NONE => Ret (inr (SOME Error, s))
         | SOME (q, (r, rsh)) =>
             Tau (itree_bind (mrec h_prog (h_prog (q, set_locals r s)))
                    (fun x => mrec h_prog (h_handle_call_ret typ rsh s x)))
         end
     end) /\
  (forall rt sh fname aexps prog0 s,
     mrec h_prog (h_prog (DecCall rt sh fname aexps prog0, s)) =
     match OPT_MMAP (eval s) aexps with
     | NONE => Ret (inr (SOME Error, s))
     | SOME args =>
         match lookup_code (code s) fname args with
         | NONE => Ret (inr (SOME Error, s))
         | SOME (q, (r, rsh)) =>
             Tau (itree_bind (mrec h_prog (h_prog (q, set_locals r s)))
                    (fun x => mrec h_prog (h_handle_deccall_ret rt sh prog0 rsh s x)))
         end
     end).
Proof.
  intros. exact (conj mrec_prog_simps (conj mrec_ShMemStore (conj mrec_ShMemLoad (conj mrec_Seq
    (conj mrec_Call mrec_DecCall))))).
Qed.

End EquationBundles.

(** ** Results and loops *)

(** A tree with the property [t = Tau (Tau t)] or [t = Tau t] is [spin]. *)
Lemma eq_Tau_spin {A E R} (t : itree A E R) : t = Tau t -> t = spin.
Proof.
  intros H. apply itree_bisimulation. exists (fun x y => x = t /\ y = spin). split; [auto|].
  split; [|split]; intros * [Hx ->]; rewrite H in Hx; itree_inv.
  exists spin. split; [apply spin_thm|auto].
Qed.
Lemma eq_Tau_Tau_spin {A E R} (t : itree A E R) : t = Tau (Tau t) -> t = spin.
Proof.
  intros H. apply itree_bisimulation. exists (fun x y => (x = t \/ x = Tau t) /\ y = spin). split; [auto|].
  split; [|split]; intros * [[Hx|Hx] ->]; try rewrite H in Hx; itree_inv;
    exists spin; (split; [apply spin_thm|auto]).
Qed.

Lemma itree_unfold_of_spin {A E R A' E' R'} (f : itree A E R -> itree_next A' E' R' (itree A E R)) :
  (forall u, f (Tau u) = Tau' u) -> itree_unfold f spin = spin.
Proof.
  intros H. apply eq_Tau_spin. rewrite (itree_unfold_thm f spin) at 1. rewrite spin_thm at 1. rewrite H. reflexivity.
Qed.

Section Results.
Context {a : N}.
#[local] Abbreviation h_prog := (@h_prog a (ffi_outcome + list word8)).
Implicit Types (p q : prog a) (s : bstate a).

(** A property of trees that holds of the results [inr _] and is closed
    under the constructors and [itree_bind] holds of [mrec h_prog] on every
    command, if it holds for loops. *)
Lemma mrec_h_prog_closed (G : ptree a -> Prop) :
  (forall y, G (Ret (inr y))) ->
  (forall t, G t -> G (Tau t)) ->
  (forall e (g : answer a -> ptree a), (forall x, G (g x)) -> G (Vis e g)) ->
  (forall (t : ptree a) (k : answer a -> ptree a), (forall r, G (k r)) -> G (itree_bind t k)) ->
  (forall e p s, G (mrec h_prog (h_prog (While e p, s)))) ->
  forall p s, G (mrec h_prog (h_prog (p, s))).
Proof.
  intros HR HT HV HB HW p s.
  assert (HRm : forall y, G (mrec h_prog (Ret (inr y)))) by (intros y; rewrite mrec_Ret; apply HR).
  destruct p;
    rewrite ?mrec_Dec, ?mrec_Assign, ?mrec_Primitive, ?mrec_Store, ?mrec_Store32, ?mrec_StoreByte,
      ?mrec_Seq, ?mrec_If, ?mrec_Call, ?mrec_DecCall, ?mrec_ExtCall, ?mrec_ShMemLoad, ?mrec_ShMemStore,
      ?mrec_Raise, ?mrec_Return;
    try apply HW; try apply HRm;
    repeat first
      [ apply HR | apply HRm | apply HT | apply HB; intros | apply HV; intros
      | rewrite mrec_h_handle_call_ret_lemma | rewrite mrec_h_handle_deccall_ret_lemma
      | match goal with |- G (match ?x with _ => _ end) => destruct x end ].
Qed.

(*! HOL "cakeml/pancake/semantics/pan_itreeSemScript.sml" "mrec_FUNPOW_Ret_INR" *)
Theorem mrec_FUNPOW_Ret_INR : forall p s n x,
  mrec h_prog (h_prog (p, s)) = FUNPOW Tau n (Ret x) -> exists y, x = inr y.
Proof.
  assert (HB : forall n (t : ptree a) (k : answer a -> ptree a),
    (forall r m x, m <= n -> k r = FUNPOW Tau m (Ret x) -> exists y : option (result a) * bstate a, x = inr y) ->
    forall m x, m <= n -> itree_bind t k = FUNPOW Tau m (Ret x) -> exists y : option (result a) * bstate a, x = inr y).
  { intros n t k H m x L K. apply bind_FUNPOW_Ret in K as (r & n' & m' & _ & K & ->).
    apply (H r m' x); [lia|exact K]. }
  assert (HT : forall (t : ptree a) m x, Tau t = FUNPOW Tau m (Ret x) -> exists m', m = SUC m' /\ t = FUNPOW Tau m' (Ret x)).
  { intros t m x K. destruct m as [|m _] using N.peano_ind.
    - rewrite FUNPOW_0 in K. destruct (Ret_ne_Tau _ _ (eq_sym K)).
    - change (N.succ m) with (SUC m) in *. rewrite FUNPOW_SUC in K. apply (proj1 (Tau_11 _ _)) in K. eauto. }
  assert (HR : forall m y (x : answer a), Ret (inr y) = FUNPOW Tau m (Ret x : ptree a) -> exists y, x = inr y).
  { intros m y x K. symmetry in K; apply FUNPOW_Ret_eq_Ret in K as [_ ->]. eauto. }
  intros p s n x. revert p s x.
  pattern n. apply (well_founded_ind N.lt_wf_0). clear n. intros n IH.
  assert (HW : forall e p s m x, m <= n ->
    mrec h_prog (h_prog (While e p, s)) = FUNPOW Tau m (Ret x) -> exists y : option (result a) * bstate a, x = inr y).
  { intros e p s m x L K. rewrite mrec_While in K. destruct (eval s e) as [[[w]| |]|]; try exact (HR _ _ _ K).
    destruct (bool_decide _); [exact (HR _ _ _ K)|]. apply HT in K as (m1 & -> & K). revert K.
    apply (HB m1); [|lia]. intros [l|[[[]|] s']] m0 x' L' K; try exact (HR _ _ _ K);
      apply HT in K as (m2 & -> & K); (apply (IH m2) in K; [exact K|lia]). }
  intros p s x K.
  refine (mrec_h_prog_closed (fun t => forall m x, m <= n -> t = FUNPOW Tau m (Ret x) -> exists y, x = inr y)
    _ _ _ _ _ p s n x (N.le_refl n) K); clear p s x K.
  - intros y m x _ K. exact (HR _ _ _ K).
  - intros t Ht m x L K. apply HT in K as (m' & -> & K). apply (Ht m' x); [lia|exact K].
  - intros e g _ m x _ K. symmetry in K. rewrite <- (FUNPOW_0 Tau (Vis e g)) in K. destruct (FUNPOW_Tau_neq2 _ _ _ _ _ K).
  - intros t k Hk m x. apply HB. intros r m' x' L K. exact (Hk r m' x' L K).
  - intros e p s m x. apply HW.
Qed.

Lemma one_neq_zero_word : (n2w 1 : word a) <> n2w 0.
Proof.
  intros H. apply (f_equal w2n) in H. rewrite !w2n_n2w, !N.mod_small in H; [discriminate H| |];
    pose proof (lemmas.ONE_LT_dimword (a := a)); lia.
Qed.

(*! HOL "cakeml/pancake/semantics/pan_itreeSemScript.sml" "mrec_Skip_loop_spin" *)
Theorem mrec_Skip_loop_spin : forall s, mrec h_prog (h_prog (While (Const (n2w 1)) Skip, s)) = spin.
Proof.
  intros s. apply eq_Tau_Tau_spin. rewrite mrec_While at 1. change (eval s (Const (n2w 1))) with (SOME (ValWord (n2w 1 : word a))). cbv beta iota delta [ValWord bool_decide].
  match goal with |- context [decide ?P] => destruct (decide P) as [K|_] end; [destruct (one_neq_zero_word K)|].
  change (h_prog (Skip, s)) with (Ret (inr (NONE, s)) : itree (answer a) ((prog a * bstate a) + ev) (answer a)). rewrite mrec_Ret, itree_bind_Ret. reflexivity.
Qed.

(*! HOL "cakeml/pancake/semantics/pan_itreeSemScript.sml" "Skip_loop_spin" *)
Theorem Skip_loop_spin : forall s, itree_evaluate (While (Const (n2w 1)) Skip, s) = spin.
Proof.
  intros s. unfold itree_evaluate. rewrite mrec_Skip_loop_spin. apply itree_unfold_of_spin.
  intros u. apply itree_CASE_Tau.
Qed.
End Results.

(** ** [ltree], [comp_ffi] and [div]: running a tree against an oracle *)

(** An oracle with its state. *)
(*! HOL "cakeml/pancake/semantics/pan_itreeSemScript.sml" "fst" *)
Definition oracle_fst (B : Type) : Type := (oracle B * B)%type.

Section Ltree.
Context {a : N} {B : Type}.
Implicit Types (fs : oracle_fst B) (t u : ptree a).

(** The events and answers of the resulting tree are arbitrary: it has only
    silent steps. *)
(*! HOL "cakeml/pancake/semantics/pan_itreeSemScript.sml" "ltree_def" *)
Definition ltree {A E} fs t : itree A E (answer a) :=
  itree_iter (fun '(t, st) => itree_CASE t
      (fun r => Ret (inr r))
      (fun u => Ret (inl (u, st)))
      (fun e g => let '(s, (c, ws)) := e in
         match (FST fs) s st c ws with
         | Oracle_return fs' ws' =>
             if LENGTH ws =? LENGTH ws' then Ret (inl (g (inl (inr ws')), fs'))
             else Ret (inl (g (inl (inl FFI_failed)), st))
         | Oracle_final outcome => Ret (inl (g (inl (inl outcome)), st))
         end))
    (t, SND fs).

Section Simps.
Context {A E : Type}.
#[local] Abbreviation ltree := (@ltree A E).

Lemma ltree_Ret fs r : ltree fs (Ret r) = Ret r.
Proof. unfold ltree. rewrite itree_iter_thm, itree_CASE_Ret, itree_bind_Ret. reflexivity. Qed.
Lemma ltree_Tau fs u : ltree fs (Tau u) = Tau (ltree fs u).
Proof. unfold ltree at 1. rewrite itree_iter_thm, itree_CASE_Tau, itree_bind_Ret. reflexivity. Qed.
Lemma ltree_Vis fs s c ws g : ltree fs (Vis (s, (c, ws)) g) =
  match (FST fs) s (SND fs) c ws with
  | Oracle_return fs' ws' =>
      if LENGTH ws =? LENGTH ws' then Tau (ltree (FST fs, fs') (g (inl (inr ws'))))
      else Tau (ltree fs (g (inl (inl FFI_failed))))
  | Oracle_final outcome => Tau (ltree fs (g (inl (inl outcome))))
  end.
Proof.
  unfold ltree at 1. rewrite itree_iter_thm, itree_CASE_Vis.
  destruct (FST fs s (SND fs) c ws) as [fs' ws'|o]; [|rewrite itree_bind_Ret; reflexivity].
  destruct (_ =? _); rewrite itree_bind_Ret; reflexivity.
Qed.
End Simps.

#[local] Instance ptree_inhabited : Inhabited (ptree a) := spin.

(*! HOL "cakeml/pancake/semantics/pan_itreeSemScript.sml" "comp_ffi_def" *)
Definition comp_ffi `{Inhabited B} fs t : ptree a * B :=
  WHILE
    (fun '(t, st) => itree_CASE t (fun _ => false) (fun _ => true) (fun _ _ => true))
    (fun '(t, st) => itree_CASE t
       (fun _ => (t, st))
       (fun t => (t, st))
       (fun e g => let '(s, (c, ws)) := e in
          match (FST fs) s st c ws with
          | Oracle_return fs' ws' =>
              if LENGTH ws =? LENGTH ws' then (g (inl (inr ws')), fs')
              else (g (inl (inl FFI_failed)), st)
          | Oracle_final outcome => (g (inl (inl outcome)), st)
          end))
    (t, SND fs).

Section Comp.
Context `{Inhabited B}.

Lemma comp_ffi_Ret fs r : comp_ffi fs (Ret r) = (Ret r, SND fs).
Proof. unfold comp_ffi. rewrite WHILE_thm, itree_CASE_Ret. reflexivity. Qed.
Lemma comp_ffi_Tau fs t : comp_ffi fs (Tau t) = comp_ffi fs t.
Proof. unfold comp_ffi at 1. rewrite WHILE_thm, !itree_CASE_Tau. reflexivity. Qed.
Lemma comp_ffi_Vis fs s c ws g : comp_ffi fs (Vis (s, (c, ws)) g) =
  match (FST fs) s (SND fs) c ws with
  | Oracle_return fs' ws' =>
      if LENGTH ws =? LENGTH ws' then comp_ffi (FST fs, fs') (g (inl (inr ws')))
      else comp_ffi fs (g (inl (inl FFI_failed)))
  | Oracle_final outcome => comp_ffi fs (g (inl (inl outcome)))
  end.
Proof.
  unfold comp_ffi at 1. rewrite WHILE_thm, !itree_CASE_Vis.
  destruct (FST fs s (SND fs) c ws) as [fs' ws'|o]; [destruct (_ =? _)|]; reflexivity.
Qed.
End Comp.

(*! HOL "cakeml/pancake/semantics/pan_itreeSemScript.sml" "div_def" *)
Definition div fs t : Prop := forall n r, (ltree fs t : ptree a) <> FUNPOW Tau n (Ret r).

(*! HOL "cakeml/pancake/semantics/pan_itreeSemScript.sml" "nondiv_eq_Ret" *)
Theorem nondiv_eq_Ret : forall fs X, ~ div fs X <-> exists n r, (ltree fs X : ptree a) = FUNPOW Tau n (Ret r).
Proof.
  intros fs X. unfold div. split.
  - intros H. apply NNPP. intros K. apply H. intros n r E. apply K. eauto.
  - intros (n & r & E) H. exact (H n r E).
Qed.

(*! HOL "cakeml/pancake/semantics/pan_itreeSemScript.sml" "div_Tau" *)
Theorem div_Tau : forall fs u, div fs (Tau u) <-> div fs u.
Proof.
  intros fs u. unfold div. rewrite ltree_Tau. split; intros H n r E.
  - apply (H (SUC n) r). rewrite FUNPOW_SUC, E. reflexivity.
  - destruct n as [|n _] using N.peano_ind.
    + rewrite FUNPOW_0 in E. exact (Ret_ne_Tau _ _ (eq_sym E)).
    + change (N.succ n) with (SUC n) in E. rewrite FUNPOW_SUC in E. apply (proj1 (Tau_11 _ _)) in E. exact (H n r E).
Qed.

(*! HOL "cakeml/pancake/semantics/pan_itreeSemScript.sml" "div_Ret" *)
Theorem div_Ret : forall fs r, div fs (Ret r) <-> False.
Proof. intros. split; [|tauto]. intros H. apply (H 0 r). apply ltree_Ret. Qed.

(** ** [trace_prefix] *)

(*! HOL "cakeml/pancake/semantics/pan_itreeSemScript.sml" "trace_prefix_def" *)
Definition trace_prefix fs (th : ptree a) : llist io_event :=
  LFLATTEN (LUNFOLD
    (fun '(fst, t) => itree_CASE t
       (fun r => NONE)
       (fun u => SOME ((fst, u), LNIL))
       (fun e k => let '(s, (conf, ws)) := e in
          match (FST fs) s fst conf ws with
          | Oracle_return fs' ws' =>
              if negb (LENGTH ws =? LENGTH ws') then SOME ((fst, k (inl (inl FFI_failed))), LNIL)
              else SOME ((fs', k (inl (inr ws'))), LCONS (IO_event s conf (ZIP (ws, ws'))) LNIL)
          | Oracle_final outcome => SOME ((fst, k (inl (inl outcome))), LNIL)
          end))
    (SND fs, th)).

Lemma LFLATTEN_nil {X} (ll : llist (llist X)) : LFLATTEN (LCONS LNIL ll) = LFLATTEN ll.
Proof. apply (proj1 (proj2 LFLATTEN_eqns)). Qed.
Lemma LFLATTEN_one {X} (x : X) ll : LFLATTEN (LCONS (LCONS x LNIL) ll) = LCONS x (LFLATTEN ll).
Proof. rewrite (proj2 (proj2 LFLATTEN_eqns)), LFLATTEN_nil. reflexivity. Qed.

Lemma trace_prefix_Ret fs r : trace_prefix fs (Ret r) = LNIL.
Proof. unfold trace_prefix. rewrite LUNFOLD_thm, itree_CASE_Ret. apply LFLATTEN_eqns. Qed.
Lemma trace_prefix_Tau fs u : trace_prefix fs (Tau u) = trace_prefix fs u.
Proof. unfold trace_prefix at 1. rewrite LUNFOLD_thm, itree_CASE_Tau. apply LFLATTEN_nil. Qed.
Lemma trace_prefix_Vis fs s c ws k : trace_prefix fs (Vis (s, (c, ws)) k) =
  match (FST fs) s (SND fs) c ws with
  | Oracle_return fs' ws' =>
      if negb (LENGTH ws =? LENGTH ws') then trace_prefix fs (k (inl (inl FFI_failed)))
      else LCONS (IO_event s c (ZIP (ws, ws'))) (trace_prefix (FST fs, fs') (k (inl (inr ws'))))
  | Oracle_final outcome => trace_prefix fs (k (inl (inl outcome)))
  end.
Proof.
  unfold trace_prefix at 1. rewrite LUNFOLD_thm, itree_CASE_Vis.
  destruct (FST fs s (SND fs) c ws) as [fs' ws'|o]; [destruct (negb _)|];
    [apply LFLATTEN_nil|apply LFLATTEN_one|apply LFLATTEN_nil].
Qed.
End Ltree.

(** Each equation has its own word size (and result type), as in HOL. *)
Section LtreeSimps.
Context {B : Type}.
Implicit Types fs : oracle_fst B.

(*! HOL "cakeml/pancake/semantics/pan_itreeSemScript.sml" "ltree_simps" *)
Theorem ltree_simps : forall {a1 a2 a3 : N} {A1 E1 A2 E2 A3 E3} fs (r : answer a1) (u : ptree a2)
    s c ws (g : answer a3 -> ptree a3),
  (ltree fs (Ret r) : itree A1 E1 _) = Ret r /\
  (ltree fs (Tau u) : itree A2 E2 _) = Tau (ltree fs u) /\
  (ltree fs (Vis (s, (c, ws)) g) : itree A3 E3 _) =
    match (FST fs) s (SND fs) c ws with
    | Oracle_return fs' ws' =>
        if LENGTH ws =? LENGTH ws' then Tau (ltree (FST fs, fs') (g (inl (inr ws'))))
        else Tau (ltree fs (g (inl (inl FFI_failed))))
    | Oracle_final outcome => Tau (ltree fs (g (inl (inl outcome))))
    end.
Proof. intros. split; [apply ltree_Ret|split; [apply ltree_Tau|apply ltree_Vis]]. Qed.

(*! HOL "cakeml/pancake/semantics/pan_itreeSemScript.sml" "comp_ffi_simps" *)
Theorem comp_ffi_simps `{Inhabited B} : forall {a1 a2 a3 : N} fs (r : answer a1) (t : ptree a2)
    s c ws (g : answer a3 -> ptree a3),
  comp_ffi fs (Ret r) = (Ret r, SND fs) /\
  comp_ffi fs (Tau t) = comp_ffi fs t /\
  comp_ffi fs (Vis (s, (c, ws)) g) =
    match (FST fs) s (SND fs) c ws with
    | Oracle_return fs' ws' =>
        if LENGTH ws =? LENGTH ws' then comp_ffi (FST fs, fs') (g (inl (inr ws')))
        else comp_ffi fs (g (inl (inl FFI_failed)))
    | Oracle_final outcome => comp_ffi fs (g (inl (inl outcome)))
    end.
Proof. intros. split; [apply comp_ffi_Ret|split; [apply comp_ffi_Tau|apply comp_ffi_Vis]]. Qed.

(*! HOL "cakeml/pancake/semantics/pan_itreeSemScript.sml" "trace_prefix_simps" *)
Theorem trace_prefix_simps : forall {a1 a2 a3 : N} fs (r : answer a1) (u : ptree a2)
    s c ws (k : answer a3 -> ptree a3),
  trace_prefix fs (Ret r) = LNIL /\
  trace_prefix fs (Tau u) = trace_prefix fs u /\
  trace_prefix fs (Vis (s, (c, ws)) k) =
    match (FST fs) s (SND fs) c ws with
    | Oracle_return fs' ws' =>
        if negb (LENGTH ws =? LENGTH ws') then trace_prefix fs (k (inl (inl FFI_failed)))
        else LCONS (IO_event s c (ZIP (ws, ws'))) (trace_prefix (FST fs, fs') (k (inl (inr ws'))))
    | Oracle_final outcome => trace_prefix fs (k (inl (inl outcome)))
    end.
Proof. intros. split; [apply trace_prefix_Ret|split; [apply trace_prefix_Tau|apply trace_prefix_Vis]]. Qed.
End LtreeSimps.

Section Trace0.
Context {B R : Type}.
Implicit Types (fs : oracle_fst B) (u : itree (ffi_outcome + list word8) ev R).

(*! HOL "cakeml/pancake/semantics/pan_itreeSemScript.sml" "trace_prefix0_def" *)
Definition trace_prefix0 fs (th : itree (ffi_outcome + list word8) ev R) : llist io_event :=
  LFLATTEN (LUNFOLD
    (fun '(fst, t) => itree_CASE t
       (fun r => NONE)
       (fun u => SOME ((fst, u), LNIL))
       (fun e k => let '(s, (conf, ws)) := e in
          match (FST fs) s fst conf ws with
          | Oracle_return fs' ws' =>
              if negb (LENGTH ws =? LENGTH ws') then SOME ((fst, k (inl FFI_failed)), LNIL)
              else SOME ((fs', k (inr ws')), LCONS (IO_event s conf (ZIP (ws, ws'))) LNIL)
          | Oracle_final outcome => SOME ((fst, k (inl outcome)), LNIL)
          end))
    (SND fs, th)).

Lemma trace_prefix0_Ret fs r : trace_prefix0 fs (Ret r) = LNIL.
Proof. unfold trace_prefix0. rewrite LUNFOLD_thm, itree_CASE_Ret. apply LFLATTEN_eqns. Qed.
Lemma trace_prefix0_Tau fs u : trace_prefix0 fs (Tau u) = trace_prefix0 fs u.
Proof. unfold trace_prefix0 at 1. rewrite LUNFOLD_thm, itree_CASE_Tau. apply LFLATTEN_nil. Qed.

Lemma trace_prefix0_Vis fs s c ws k : trace_prefix0 fs (Vis (s, (c, ws)) k) =
  match (FST fs) s (SND fs) c ws with
  | Oracle_return fs' ws' =>
      if negb (LENGTH ws =? LENGTH ws') then trace_prefix0 fs (k (inl FFI_failed))
      else LCONS (IO_event s c (ZIP (ws, ws'))) (trace_prefix0 (FST fs, fs') (k (inr ws')))
  | Oracle_final outcome => trace_prefix0 fs (k (inl outcome))
  end.
Proof.
  unfold trace_prefix0 at 1. rewrite LUNFOLD_thm, itree_CASE_Vis.
  destruct (FST fs s (SND fs) c ws) as [fs' ws'|o]; [destruct (negb _)|];
    [apply LFLATTEN_nil|apply LFLATTEN_one|apply LFLATTEN_nil].
Qed.
End Trace0.

(*! HOL "cakeml/pancake/semantics/pan_itreeSemScript.sml" "trace_prefix0_simps" *)
Theorem trace_prefix0_simps : forall {B R1 R2 R3} (fs : oracle_fst B) (r : R1) (u : itree _ _ R2)
    s c ws (k : _ -> itree _ _ R3),
  trace_prefix0 fs (Ret r) = LNIL /\
  trace_prefix0 fs (Tau u) = trace_prefix0 fs u /\
  trace_prefix0 fs (Vis (s, (c, ws)) k) =
    match (FST fs) s (SND fs) c ws with
    | Oracle_return fs' ws' =>
        if negb (LENGTH ws =? LENGTH ws') then trace_prefix0 fs (k (inl FFI_failed))
        else LCONS (IO_event s c (ZIP (ws, ws'))) (trace_prefix0 (FST fs, fs') (k (inr ws')))
    | Oracle_final outcome => trace_prefix0 fs (k (inl outcome))
    end.
Proof. intros. split; [apply trace_prefix0_Ret|split; [apply trace_prefix0_Tau|apply trace_prefix0_Vis]]. Qed.
