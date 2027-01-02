(** * Checking what the correctness theorem assumes of the source program

    Galette-only (HOL has no such check).

    [pan_to_target_compile_semantics] assumes five simple facts about the
    program: it has a [main] function, the parameters of each function are
    distinct, the function names are distinct, every [Panop] has two arguments
    ([pancake_good_code]), and it declares fewer than [dimword a] exceptions.
    Compilation can succeed without them.  In particular, [compile_prog] adds
    a [main] that returns 0 to a program without one.

    [failed_source_premises] checks these facts, and the executable prints a
    warning for each one that fails (cakeml/compiler/compiler/checked_main.v).
    cakeml/pancake/proofs/pan_to_targetProof/source_premises.v proves that the
    facts hold when the list is empty.

    Counterpart in Flapjack:
    [Flapjack/Pancake/PanToTarget/SourcePremises.lean]. *)

From Galette Require Import Base.
From Galette.HOL.src.num.theories Require Import arithmetic.
From Galette.HOL.src.list.src Require Import list rich_list.
From Galette.HOL.src.coretypes Require Import pair.
From Galette.HOL.src.n_bit Require Import words.
From Galette.HOL.src.finite_maps Require Import sptree.
From Galette.HOL.src.string Require Import string.
From Galette.cakeml.basis.pure Require Import mlstring mllist.
From Galette.cakeml.compiler.encoders.asm Require Import asm.
From Galette.cakeml.compiler.backend Require word_to_word word_to_stack stack_alloc stack_remove.
From Galette.cakeml.compiler.backend Require Import backend.
From Galette.cakeml.pancake Require Import panLang.
From Galette.cakeml.pancake Require pan_to_word pan_to_target.
Open Scope N_scope.
Open Scope hol_string_scope.

Section SourcePremises.
Context {a : N}.

(** The program as [compile_prog] compiles it: with its first [main] function
    in front, or with a new one that returns 0. *)
Definition main_first (prog : list (decl a)) : list (decl a) :=
  match SPLITP (fun x => match x with
                         | Function fi => bool_decide (name fi = strlit "main")
                         | _ => false
                         end) prog with
  | ([], ys) => ys
  | (xs, []) => Function
                  {| name := strlit "main";
                     inline := false;
                     export := false;
                     params := [];
                     body := Return (Const (n2w 0));
                     fun_decl_return := One |}
                :: xs
  | (xs, y :: ys) => y :: xs ++ ys
  end.

(** [main_first] is the first step of [compile_prog]. *)
Lemma compile_prog_main_first (asm_conf : asm_config a) (c : config) (prog : list (decl a)) :
  pan_to_target.compile_prog asm_conf c prog =
  let prog1 := main_first prog in
  let prog2 := pan_to_word.compile_prog (ISA asm_conf) prog1 in
  let '(col, prog3) := word_to_word.compile (word_to_word_conf c) asm_conf prog2 in
  let c := set_word_to_word_conf (set_col_oracle col (word_to_word_conf c)) c in
  let names : num_map mlstring :=
    fromAList (ZIP (sort N.ltb (MAP FST prog2),
                    strlit "generated_main" :: MAP FST (functions prog1))) in
  let names := union (fromAList (word_to_stack.stub_names tt ++
    stack_alloc.stub_names tt ++ stack_remove.stub_names tt)) names in
  from_word asm_conf (set_exported (pan_to_target.exports prog) c) names prog3.
Proof. reflexivity. Qed.

(** The facts that the correctness theorem assumes of the source program. *)
Inductive source_premise :=
  | HasMain
  | DistinctParams
  | DistinctFunctions
  | BinaryPanops
  | ExceptionCount.

(** What is wrong when the fact does not hold. *)
Definition premise_failure (p : source_premise) : mlstring :=
  match p with
  | HasMain => strlit "it has no main function (the compiler adds one that returns 0)"
  | DistinctParams => strlit "a function has two parameters with the same name"
  | DistinctFunctions => strlit "two functions have the same name"
  | BinaryPanops => strlit "a multiplication does not have exactly two operands"
  | ExceptionCount => strlit "it declares too many exceptions"
  end.

Definition two_args {A} (es : list A) : bool := match es with [_; _] => true | _ => false end.

(** Every [Panop] in the expression has two arguments. *)
Fixpoint binary_exp (e : exp a) : bool :=
  match e with
  | Panop _ es => two_args es && EVERY binary_exp es
  | panLang.RStruct es | Op _ es => EVERY binary_exp es
  | panLang.NStruct _ nm_es => EVERY (fun p => binary_exp (SND p)) nm_es
  | RField _ e | NField _ e | Load _ e | Load32 e | LoadByte e => binary_exp e
  | Cmp _ e1 e2 | Shift _ e1 e2 => binary_exp e1 && binary_exp e2
  | Const _ | Var _ _ | BaseAddr | TopAddr | BytesInWord => true
  end.

(** Every [Panop] in the program has two arguments. *)
Fixpoint binary_prog (p : prog a) : bool :=
  match p with
  | Raise _ e | panLang.Return e | Assign _ _ e | ShMemLoad _ _ _ e => binary_exp e
  | Dec _ _ e p | While e p => binary_exp e && binary_prog p
  | Seq p q => binary_prog p && binary_prog q
  | If e p q => binary_exp e && (binary_prog p && binary_prog q)
  | Call (Some (_, Some (_, (_, ep)))) _ es => EVERY binary_exp es && binary_prog ep
  | Call _ _ es | Primitive _ _ es => EVERY binary_exp es
  | DecCall _ _ _ es p => EVERY binary_exp es && binary_prog p
  | Store e1 e2 | Store32 e1 e2 | StoreByte e1 e2 | ShMemStore _ e1 e2 =>
      binary_exp e1 && binary_exp e2
  | ExtCall _ e1 e2 e3 e4 => EVERY binary_exp [e1; e2; e3; e4]
  | _ => true
  end.

(** A computable form of [pan_to_wordProof.good_panops]. *)
Definition binary_decl (d : decl a) : bool :=
  match d with
  | Function fi => binary_prog (body fi)
  | Decl _ _ e => binary_exp e
  | _ => true
  end.

(** Whether the fact holds of the program, as it is before [main_first].
    Parameter names are compared without their shapes, which is stricter than
    the theorem needs. *)
Definition source_premise_holds (prog : list (decl a)) (p : source_premise) : bool :=
  match p with
  | HasMain => EXISTS (fun f => bool_decide (FST f = strlit "main")) (functions prog)
  | DistinctParams => EVERY (fun f => ALL_DISTINCT (MAP FST (FST (SND f)))) (functions prog)
  | DistinctFunctions => ALL_DISTINCT (MAP FST (functions prog))
  | BinaryPanops => EVERY binary_decl prog
  | ExceptionCount => size_of_eids prog <? dimword a
  end.

(** The facts that do not hold of the program. *)
Definition failed_source_premises (prog : list (decl a)) : list source_premise :=
  FILTER (fun p => negb (source_premise_holds prog p))
    [HasMain; DistinctParams; DistinctFunctions; BinaryPanops; ExceptionCount].

End SourcePremises.

(** ** Examples *)

Local Definition ex_fun (nm : mlstring) ps (b : prog 64) : decl 64 :=
  Function {| name := nm; inline := false; export := false; params := ps;
              body := b; fun_decl_return := One |}.
Local Definition ex_mul (es : list (exp 64)) : prog 64 :=
  If (Const (n2w 1)) Skip (panLang.Return (Op Add [Panop Mul es; Const (n2w 1)])).
Local Definition two : exp 64 := Const (n2w 2).

Example ex_covered : failed_source_premises
  [ex_fun (strlit "f") [(strlit "x", One); (strlit "y", One)] Skip;
   ex_fun (strlit "main") [] (ex_mul [two; two])] = [].
Proof. vm_compute. reflexivity. Qed.

Example ex_no_main : failed_source_premises [ex_fun (strlit "f") [] Skip] = [HasMain].
Proof. vm_compute. reflexivity. Qed.

Example ex_same_params : failed_source_premises
  [ex_fun (strlit "main") [] Skip;
   ex_fun (strlit "f") [(strlit "x", One); (strlit "x", One)] Skip] = [DistinctParams].
Proof. vm_compute. reflexivity. Qed.

Example ex_same_functions : failed_source_premises
  [ex_fun (strlit "f") [] Skip; ex_fun (strlit "main") [] Skip; ex_fun (strlit "f") [] Skip]
  = [DistinctFunctions].
Proof. vm_compute. reflexivity. Qed.

Example ex_unary_mul : failed_source_premises [ex_fun (strlit "main") [] (ex_mul [two])]
  = [BinaryPanops].
Proof. vm_compute. reflexivity. Qed.

Example ex_ternary_mul : failed_source_premises
  [ex_fun (strlit "main") [] (ex_mul [two; two; two])] = [BinaryPanops].
Proof. vm_compute. reflexivity. Qed.
