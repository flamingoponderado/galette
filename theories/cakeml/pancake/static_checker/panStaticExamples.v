(** * Pancake [panStaticExamples]: static checker examples

    Port of [cakeml/pancake/static_checker/panStaticExamplesScript.sml].
    As in [panConcreteExamples.v], HOL's examples are ML values checked by
    [EVAL], and here they are [Example]s proved by computation; the names
    and program texts are HOL's.  Nothing here carries a tag.

    - HOL leaves the word size a type variable; here it is 64.
    - The HOL script defines [parse_stmt_after_inner_ret],
      [static_stmt_after_inner_ret], [warns_stmt_after_inner_ret] and
      [warns_local_word_field_based] twice; the second of each has a prime
      here.  [warns_], which checks [parse_export_4_arg], keeps its name.
    - [static_check_pancake] takes the result of [parse_pancake], as in HOL;
      on a failed parse it is an error (HOL's ML function raises an
      exception). *)

From Galette Require Import Base.
From Galette.HOL.src.list.src Require Import list.
From Galette.HOL.src.coretypes Require Import pair.
From Galette.HOL.src.string Require Import string.
From Galette.cakeml.basis.pure Require Import mlstring.
From Galette.HOL.src.n_bit Require Import words.
From Galette.cakeml.compiler.encoders.asm Require Import asm.
From Galette.HOL.src.monad.more_monads Require errorMonad errorLogMonad.
From Galette.HOL.examples.formal_languages.context_free Require Import location.
From Galette.cakeml.pancake Require Import panLang panStatic.
From Galette.cakeml.pancake.parser Require Import panLexer panPtreeConversion.
From Galette.cakeml.pancake.parser Require Import panConcreteExamples.
Open Scope N_scope.
Open Scope hol_string_scope.

(** ** Reading and checking the examples *)

Definition static_check_pancake (parsed : list (decl 64) + list (mlstring * locs)) : static_result unit :=
  match parsed with
  | inl ast => static_check ast
  | inr _ => errorLogMonad.error (GenErr (strlit "parse failure"))
  end.

Definition check_static_success (r : static_result unit) : bool :=
  match FST r with errorMonad.return_ _ => true | errorMonad.error _ => false end.
Definition check_static_failure (r : static_result unit) : bool := negb (check_static_success r).
Definition check_static_no_warnings (r : static_result unit) : bool :=
  match SND r with [] => true | _ :: _ => false end.
Definition check_static_has_warnings (r : static_result unit) : bool := negb (check_static_no_warnings r).

(** The programs given as ASTs in the HOL script have this form (their
    record literals leave [inline] unspecified: [ARB]). *)
Definition one_function (e : exp 64) : list (decl 64) :=
  [Function {| name := strlit "f"; inline := ARB; export := false; params := [];
               body := Seq (Annot (strlit "location") (strlit "(0:0 0:0)")) (Return e);
               fun_decl_return := One |}].

(** ** Examples *)

(* General checks *)

(* Error: Main function parameters *)

Definition ex_arg_main : string := "
  fun 1 main (1 a) {
    return 1;
  }
".
Example parse_arg_main : check_success (parse_pancake ex_arg_main) = true.
Proof. eval_check. Qed.
Example static_arg_main :
  check_static_failure (static_check_pancake (parse_pancake ex_arg_main)) = true.
Proof. eval_check. Qed.
Example warns_arg_main :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_arg_main)) = true.
Proof. eval_check. Qed.

(* Error: Exported main function *)

Definition ex_export_main : string := "
  export fun 1 main () {
    return 1;
  }
".
Example parse_export_main : check_success (parse_pancake ex_export_main) = true.
Proof. eval_check. Qed.
Example static_export_main :
  check_static_failure (static_check_pancake (parse_pancake ex_export_main)) = true.
Proof. eval_check. Qed.
Example warns_export_main :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_export_main)) = true.
Proof. eval_check. Qed.

(* Error: Exported function with >4 arguments *)

Definition ex_export_4_arg : string := "
  export fun 1 f (1 a, 1 b, 1 c, 1 d, 1 e) {
    return 1;
  }
".
Example parse_export_4_arg : check_success (parse_pancake ex_export_4_arg) = true.
Proof. eval_check. Qed.
Example static_export_4_arg :
  check_static_failure (static_check_pancake (parse_pancake ex_export_4_arg)) = true.
Proof. eval_check. Qed.
Example warns_ :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_export_4_arg)) = true.
Proof. eval_check. Qed.

(* Error: Missing function exit (return, tail call, etc) *)

Definition ex_empty_fun : string := "
  fun 1 f () {}
".
Example parse_empty_fun : check_success (parse_pancake ex_empty_fun) = true.
Proof. eval_check. Qed.
Example static_empty_fun :
  check_static_failure (static_check_pancake (parse_pancake ex_empty_fun)) = true.
Proof. eval_check. Qed.
Example warns_empty_fun :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_empty_fun)) = true.
Proof. eval_check. Qed.

Definition ex_no_ret_fun : string := "
  fun 1 f () {
    var 1 x = 0;
    x = 1;
  }
".
Example parse_no_ret_fun : check_success (parse_pancake ex_no_ret_fun) = true.
Proof. eval_check. Qed.
Example static_no_ret_fun :
  check_static_failure (static_check_pancake (parse_pancake ex_no_ret_fun)) = true.
Proof. eval_check. Qed.
Example warns_no_ret_fun :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_no_ret_fun)) = true.
Proof. eval_check. Qed.

Definition ex_while_ret_fun : string := "
  fun 1 f () {
    while (1) {
      return 1;
    }
  }
".
Example parse_while_ret_fun : check_success (parse_pancake ex_while_ret_fun) = true.
Proof. eval_check. Qed.
Example static_while_ret_fun :
  check_static_failure (static_check_pancake (parse_pancake ex_while_ret_fun)) = true.
Proof. eval_check. Qed.
Example warns_while_ret_fun :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_while_ret_fun)) = true.
Proof. eval_check. Qed.

Definition ex_half_if_ret_fun : string := "
  fun 1 f () {
    var 1 x = 0;
    if true {
      return 1;
    } else {
      x = 1;
    }
  }
".
Example parse_half_if_ret_fun : check_success (parse_pancake ex_half_if_ret_fun) = true.
Proof. eval_check. Qed.
Example static_half_if_ret_fun :
  check_static_failure (static_check_pancake (parse_pancake ex_half_if_ret_fun)) = true.
Proof. eval_check. Qed.
Example warns_half_if_ret_fun :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_half_if_ret_fun)) = true.
Proof. eval_check. Qed.

Definition ex_full_if_ret_fun : string := "
  fun 1 f () {
    if true {
      return 1;
    } else {
      return 1;
    }
  }
".
Example parse_full_if_ret_fun : check_success (parse_pancake ex_full_if_ret_fun) = true.
Proof. eval_check. Qed.
Example static_full_if_ret_fun :
  check_static_success (static_check_pancake (parse_pancake ex_full_if_ret_fun)) = true.
Proof. eval_check. Qed.
Example warns_full_if_ret_fun :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_full_if_ret_fun)) = true.
Proof. eval_check. Qed.

(* Error: Loop exit outside loop (break, continue) *)

Definition ex_rogue_break : string := "
  fun 1 f () {
    break;
    return 1;
  }
".
Example parse_rogue_break : check_success (parse_pancake ex_rogue_break) = true.
Proof. eval_check. Qed.
Example static_rogue_break :
  check_static_failure (static_check_pancake (parse_pancake ex_rogue_break)) = true.
Proof. eval_check. Qed.
Example warns_rogue_break :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_rogue_break)) = true.
Proof. eval_check. Qed.

Definition ex_rogue_continue : string := "
  fun 1 f () {
    continue;
    return 1;
  }
".
Example parse_rogue_continue : check_success (parse_pancake ex_rogue_continue) = true.
Proof. eval_check. Qed.
Example static_rogue_continue :
  check_static_failure (static_check_pancake (parse_pancake ex_rogue_continue)) = true.
Proof. eval_check. Qed.
Example warns_rogue_continue :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_rogue_continue)) = true.
Proof. eval_check. Qed.

(* Error: Incorrect number of function arguments *)

Definition ex_func_correct_num_args : string := "
  fun 1 f () {
    g(1, 2, 3);
    return 1;
  }
  fun 1 g (1 a, 1 b, 1 c) {
    return 1;
  }
".
Example parse_func_correct_num_args : check_success (parse_pancake ex_func_correct_num_args) = true.
Proof. eval_check. Qed.
Example static_func_correct_num_args :
  check_static_success (static_check_pancake (parse_pancake ex_func_correct_num_args)) = true.
Proof. eval_check. Qed.
Example warns_func_correct_num_args :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_func_correct_num_args)) = true.
Proof. eval_check. Qed.

Definition ex_func_no_args : string := "
  fun 1 f () {
    g();
    return 1;
  }
  fun 1 g (1 a, 1 b, 1 c) {
    return 1;
  }
".
Example parse_func_no_args : check_success (parse_pancake ex_func_no_args) = true.
Proof. eval_check. Qed.
Example static_func_no_args :
  check_static_failure (static_check_pancake (parse_pancake ex_func_no_args)) = true.
Proof. eval_check. Qed.
Example warns_func_no_args :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_func_no_args)) = true.
Proof. eval_check. Qed.

Definition ex_func_missing_args : string := "
  fun 1 f () {
    g(1);
    return 1;
  }
  fun 1 g (1 a, 1 b, 1 c) {
    return 1;
  }
".
Example parse_func_missing_args : check_success (parse_pancake ex_func_missing_args) = true.
Proof. eval_check. Qed.
Example static_func_missing_args :
  check_static_failure (static_check_pancake (parse_pancake ex_func_missing_args)) = true.
Proof. eval_check. Qed.
Example warns_func_missing_args :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_func_missing_args)) = true.
Proof. eval_check. Qed.

Definition ex_func_extra_args : string := "
  fun 1 f () {
    g(1, 2, 3, 4);
    return 1;
  }
  fun 1 g (1 a, 1 b, 1 c) {
    return 1;
  }
".
Example parse_func_extra_args : check_success (parse_pancake ex_func_extra_args) = true.
Proof. eval_check. Qed.
Example static_func_extra_args :
  check_static_failure (static_check_pancake (parse_pancake ex_func_extra_args)) = true.
Proof. eval_check. Qed.
Example warns_func_extra_args :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_func_extra_args)) = true.
Proof. eval_check. Qed.

(* Error: Incorrect number of Op arguments (impossible from parser) *)

Definition parse_missing_arg_binop : list (decl 64) := one_function (panLang.Op Xor [Const (n2w 1)]).
Example static_missing_arg_binop :
  check_static_failure (static_check parse_missing_arg_binop) = true.
Proof. eval_check. Qed.
Example warns_missing_arg_binop :
  check_static_no_warnings (static_check parse_missing_arg_binop) = true.
Proof. eval_check. Qed.

Definition parse_missing_arg_panop : list (decl 64) := one_function (panLang.Panop Mul [Const (n2w 1)]).
Example static_missing_arg_panop :
  check_static_failure (static_check parse_missing_arg_panop) = true.
Proof. eval_check. Qed.
Example warns_missing_arg_panop :
  check_static_no_warnings (static_check parse_missing_arg_panop) = true.
Proof. eval_check. Qed.

Definition parse_missing_arg_sub : list (decl 64) := one_function (panLang.Op Sub [Const (n2w 1)]).
Example static_missing_arg_sub : check_static_failure (static_check parse_missing_arg_sub) = true.
Proof. eval_check. Qed.
Example warns_missing_arg_sub :
  check_static_no_warnings (static_check parse_missing_arg_sub) = true.
Proof. eval_check. Qed.

Definition parse_extra_arg_panop : list (decl 64) := one_function (panLang.Panop Mul [Const (n2w 1); Const (n2w 1); Const (n2w 1)]).
Example static_extra_arg_panop : check_static_failure (static_check parse_extra_arg_panop) = true.
Proof. eval_check. Qed.
Example warns_extra_arg_panop :
  check_static_no_warnings (static_check parse_extra_arg_panop) = true.
Proof. eval_check. Qed.

Definition parse_extra_arg_sub : list (decl 64) := one_function (panLang.Op Sub [Const (n2w 1); Const (n2w 1); Const (n2w 1)]).
Example static_extra_arg_sub : check_static_failure (static_check parse_extra_arg_sub) = true.
Proof. eval_check. Qed.
Example warns_extra_arg_sub : check_static_no_warnings (static_check parse_extra_arg_sub) = true.
Proof. eval_check. Qed.

(* Warning: Unreachable statements (after function exit, after loop exit) *)

Definition ex_stmt_after_ret : string := "
  fun 1 f () {
    return 1;
    skip;
  }
".
Example parse_stmt_after_ret : check_success (parse_pancake ex_stmt_after_ret) = true.
Proof. eval_check. Qed.
Example static_stmt_after_ret :
  check_static_success (static_check_pancake (parse_pancake ex_stmt_after_ret)) = true.
Proof. eval_check. Qed.
Example warns_stmt_after_ret :
  check_static_has_warnings (static_check_pancake (parse_pancake ex_stmt_after_ret)) = true.
Proof. eval_check. Qed.

Definition ex_stmt_after_retcall : string := "
  fun 1 f () {
    return f();
    skip;
  }
".
Example parse_stmt_after_retcall : check_success (parse_pancake ex_stmt_after_retcall) = true.
Proof. eval_check. Qed.
Example static_stmt_after_retcall :
  check_static_success (static_check_pancake (parse_pancake ex_stmt_after_retcall)) = true.
Proof. eval_check. Qed.
Example warns_stmt_after_retcall :
  check_static_has_warnings (static_check_pancake (parse_pancake ex_stmt_after_retcall)) = true.
Proof. eval_check. Qed.

Definition ex_stmt_after_raise : string := "
  exception Err : 1;

  fun 1 f () {
    throw Err 1;
    skip;
  }
".
Example parse_stmt_after_raise : check_success (parse_pancake ex_stmt_after_raise) = true.
Proof. eval_check. Qed.
Example static_stmt_after_raise :
  check_static_success (static_check_pancake (parse_pancake ex_stmt_after_raise)) = true.
Proof. eval_check. Qed.
Example warns_stmt_after_raise :
  check_static_has_warnings (static_check_pancake (parse_pancake ex_stmt_after_raise)) = true.
Proof. eval_check. Qed.

Definition ex_annot_after_ret : string := "
  fun 1 f () {
    return 1;
    /@ annot @/
  }
".
Example parse_annot_after_ret : check_success (parse_pancake ex_annot_after_ret) = true.
Proof. eval_check. Qed.
Example static_annot_after_ret :
  check_static_success (static_check_pancake (parse_pancake ex_annot_after_ret)) = true.
Proof. eval_check. Qed.
Example warns_annot_after_ret :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_annot_after_ret)) = true.
Proof. eval_check. Qed.

Definition ex_stmt_after_annot_after_ret : string := "
  fun 1 f () {
    return 1;
    /@ annot @/
    skip;
  }
".
Example parse_stmt_after_annot_after_ret :
  check_success (parse_pancake ex_stmt_after_annot_after_ret) = true.
Proof. eval_check. Qed.
Example static_stmt_after_annot_after_ret :
  check_static_success (static_check_pancake (parse_pancake ex_stmt_after_annot_after_ret)) = true.
Proof. eval_check. Qed.
Example warns_stmt_after_annot_after_ret :
  check_static_has_warnings (static_check_pancake (parse_pancake ex_stmt_after_annot_after_ret)) = true.
Proof. eval_check. Qed.

Definition ex_stmt_after_inner_ret : string := "
  fun 1 f () {
    {
      var 1 x = 12;
      return x;
    };
    skip;
  }
".
Example parse_stmt_after_inner_ret : check_success (parse_pancake ex_stmt_after_inner_ret) = true.
Proof. eval_check. Qed.
Example static_stmt_after_inner_ret :
  check_static_success (static_check_pancake (parse_pancake ex_stmt_after_inner_ret)) = true.
Proof. eval_check. Qed.
Example warns_stmt_after_inner_ret :
  check_static_has_warnings (static_check_pancake (parse_pancake ex_stmt_after_inner_ret)) = true.
Proof. eval_check. Qed.

Definition ex_stmt_after_always_ret : string := "
  fun 1 f () {
    if true {
      return 1;
    } else {
      return 1;
    }
    skip;
  }
".
Example parse_stmt_after_always_ret : check_success (parse_pancake ex_stmt_after_always_ret) = true.
Proof. eval_check. Qed.
Example static_stmt_after_always_ret :
  check_static_success (static_check_pancake (parse_pancake ex_stmt_after_always_ret)) = true.
Proof. eval_check. Qed.
Example warns_stmt_after_always_ret :
  check_static_has_warnings (static_check_pancake (parse_pancake ex_stmt_after_always_ret)) = true.
Proof. eval_check. Qed.

Definition ex_stmt_after_maybe_ret : string := "
  fun 1 f () {
    if true {
      return 1;
    } else {
      skip;
    }
    return 1;
  }
".
Example parse_stmt_after_maybe_ret : check_success (parse_pancake ex_stmt_after_maybe_ret) = true.
Proof. eval_check. Qed.
Example static_stmt_after_maybe_ret :
  check_static_success (static_check_pancake (parse_pancake ex_stmt_after_maybe_ret)) = true.
Proof. eval_check. Qed.
Example warns_stmt_after_maybe_ret :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_stmt_after_maybe_ret)) = true.
Proof. eval_check. Qed.

Definition ex_maybe_stmt_after_always_ret : string := "
  fun 1 f () {
    if true {
      return 1;
      skip;
    } else {
      return 1;
    }
  }
".
Example parse_stmt_after_inner_ret' : check_success (parse_pancake ex_stmt_after_inner_ret) = true.
Proof. eval_check. Qed.
Example static_stmt_after_inner_ret' :
  check_static_success (static_check_pancake (parse_pancake ex_stmt_after_inner_ret)) = true.
Proof. eval_check. Qed.
Example warns_stmt_after_inner_ret' :
  check_static_has_warnings (static_check_pancake (parse_pancake ex_stmt_after_inner_ret)) = true.
Proof. eval_check. Qed.

Definition ex_stmt_after_loop_ret : string := "
  fun 1 f () {
    while (1) {
      return 1;
    }
    return 1;
  }
".
Example parse_stmt_after_loop_ret : check_success (parse_pancake ex_stmt_after_loop_ret) = true.
Proof. eval_check. Qed.
Example static_stmt_after_loop_ret :
  check_static_success (static_check_pancake (parse_pancake ex_stmt_after_loop_ret)) = true.
Proof. eval_check. Qed.
Example warns_stmt_after_loop_ret :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_stmt_after_loop_ret)) = true.
Proof. eval_check. Qed.

Definition ex_stmt_after_brk : string := "
  fun 1 f () {
    while (1) {
      break;
      skip;
    }
    return 1;
  }
".
Example parse_stmt_after_brk : check_success (parse_pancake ex_stmt_after_brk) = true.
Proof. eval_check. Qed.
Example static_stmt_after_brk :
  check_static_success (static_check_pancake (parse_pancake ex_stmt_after_brk)) = true.
Proof. eval_check. Qed.
Example warns_stmt_after_brk :
  check_static_has_warnings (static_check_pancake (parse_pancake ex_stmt_after_brk)) = true.
Proof. eval_check. Qed.

Definition ex_stmt_after_cont : string := "
  fun 1 f () {
    while (1) {
      continue;
      skip;
    }
    return 1;
  }
".
Example parse_stmt_after_cont : check_success (parse_pancake ex_stmt_after_cont) = true.
Proof. eval_check. Qed.
Example static_stmt_after_cont :
  check_static_success (static_check_pancake (parse_pancake ex_stmt_after_cont)) = true.
Proof. eval_check. Qed.
Example warns_stmt_after_cont :
  check_static_has_warnings (static_check_pancake (parse_pancake ex_stmt_after_cont)) = true.
Proof. eval_check. Qed.

Definition ex_stmt_after_inner_brk : string := "
  fun 1 f () {
    while (1) {
      {
        var 1 x = 0;
        break;
      };
      skip;
    }
    return 1;
  }
".
Example parse_stmt_after_inner_brk : check_success (parse_pancake ex_stmt_after_inner_brk) = true.
Proof. eval_check. Qed.
Example static_stmt_after_inner_brk :
  check_static_success (static_check_pancake (parse_pancake ex_stmt_after_inner_brk)) = true.
Proof. eval_check. Qed.
Example warns_stmt_after_inner_brk :
  check_static_has_warnings (static_check_pancake (parse_pancake ex_stmt_after_inner_brk)) = true.
Proof. eval_check. Qed.

Definition ex_stmt_after_always_brk : string := "
  fun 1 f () {
    while (1) {
      if true {
        break;
      } else {
        break;
      }
      skip;
    }
    return 1;
  }
".
Example parse_stmt_after_always_brk : check_success (parse_pancake ex_stmt_after_always_brk) = true.
Proof. eval_check. Qed.
Example static_stmt_after_always_brk :
  check_static_success (static_check_pancake (parse_pancake ex_stmt_after_always_brk)) = true.
Proof. eval_check. Qed.
Example warns_stmt_after_always_brk :
  check_static_has_warnings (static_check_pancake (parse_pancake ex_stmt_after_always_brk)) = true.
Proof. eval_check. Qed.

Definition ex_stmt_after_maybe_brk : string := "
  fun 1 f () {
    while (1) {
      if true {
        break;
      } else {
        skip;
      }
      break;
    }
    return 1;
  }
".
Example parse_stmt_after_maybe_brk : check_success (parse_pancake ex_stmt_after_maybe_brk) = true.
Proof. eval_check. Qed.
Example static_stmt_after_maybe_brk :
  check_static_success (static_check_pancake (parse_pancake ex_stmt_after_maybe_brk)) = true.
Proof. eval_check. Qed.
Example warns_stmt_after_maybe_brk :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_stmt_after_maybe_brk)) = true.
Proof. eval_check. Qed.

Definition ex_maybe_stmt_after_always_brk : string := "
  fun 1 f () {
    while (1) {
      if true {
        break;
        skip;
      } else {
        break;
      }
    }
    return 1;
  }
".
Example parse_maybe_stmt_after_always_brk :
  check_success (parse_pancake ex_maybe_stmt_after_always_brk) = true.
Proof. eval_check. Qed.
Example static_maybe_stmt_after_always_brk :
  check_static_success (static_check_pancake (parse_pancake ex_maybe_stmt_after_always_brk)) = true.
Proof. eval_check. Qed.
Example warns_maybe_stmt_after_always_brk :
  check_static_has_warnings (static_check_pancake (parse_pancake ex_maybe_stmt_after_always_brk)) = true.
Proof. eval_check. Qed.

(* Warning: Non-base-calculated address in local memory operation *)

Definition ex_local_word_notbased : string := "
  fun 1 f () {
    var 1 x = lds 1 0;
    st 0, x;

    return 1;
  }
".
Example parse_local_word_notbased : check_success (parse_pancake ex_local_word_notbased) = true.
Proof. eval_check. Qed.
Example static_local_word_notbased :
  check_static_success (static_check_pancake (parse_pancake ex_local_word_notbased)) = true.
Proof. eval_check. Qed.
Example warns_local_word_notbased :
  check_static_has_warnings (static_check_pancake (parse_pancake ex_local_word_notbased)) = true.
Proof. eval_check. Qed.

Definition ex_local_byte_notbased : string := "
  fun 1 f () {
    var 1 x = ld8 0;
    st8 0, x;

    return 1;
  }
".
Example parse_local_byte_notbased : check_success (parse_pancake ex_local_byte_notbased) = true.
Proof. eval_check. Qed.
Example static_local_byte_notbased :
  check_static_success (static_check_pancake (parse_pancake ex_local_byte_notbased)) = true.
Proof. eval_check. Qed.
Example warns_local_byte_notbased :
  check_static_has_warnings (static_check_pancake (parse_pancake ex_local_byte_notbased)) = true.
Proof. eval_check. Qed.

Definition ex_local_word_based : string := "
  fun 1 f () {
    var 1 x = lds 1 @base;
    st @base, x;

    return 1;
  }
".
Example parse_local_word_based : check_success (parse_pancake ex_local_word_based) = true.
Proof. eval_check. Qed.
Example static_local_word_based :
  check_static_success (static_check_pancake (parse_pancake ex_local_word_based)) = true.
Proof. eval_check. Qed.
Example warns_local_word_based :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_local_word_based)) = true.
Proof. eval_check. Qed.

Definition ex_local_byte_based : string := "
  fun 1 f () {
    var 1 x = ld8 @base;
    st8 @base, x;

    return 1;
  }
".
Example parse_local_byte_based : check_success (parse_pancake ex_local_byte_based) = true.
Proof. eval_check. Qed.
Example static_local_byte_based :
  check_static_success (static_check_pancake (parse_pancake ex_local_byte_based)) = true.
Proof. eval_check. Qed.
Example warns_local_byte_based :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_local_byte_based)) = true.
Proof. eval_check. Qed.

(* notbased field *)

Definition ex_local_word_field_notbased : string := "
  fun 1 f () {
    var 2 x = <0, 0>;
    var 1 y = lds 1 x.0;
    st x.0, y;

    return 1;
  }
".
Example parse_local_word_field_notbased :
  check_success (parse_pancake ex_local_word_field_notbased) = true.
Proof. eval_check. Qed.
Example static_local_word_field_notbased :
  check_static_success (static_check_pancake (parse_pancake ex_local_word_field_notbased)) = true.
Proof. eval_check. Qed.
Example warns_local_word_field_notbased :
  check_static_has_warnings (static_check_pancake (parse_pancake ex_local_word_field_notbased)) = true.
Proof. eval_check. Qed.

(* based field *)

Definition ex_local_word_field_based : string := "
  fun 1 f () {
    var 2 x = <@base, 0>;
    var 1 y = lds 1 x.0;
    st x.0, y;

    return 1;
  }
".
Example parse_local_word_field_based :
  check_success (parse_pancake ex_local_word_field_based) = true.
Proof. eval_check. Qed.
Example static_local_word_field_based :
  check_static_success (static_check_pancake (parse_pancake ex_local_word_field_based)) = true.
Proof. eval_check. Qed.
Example warns_local_word_field_based :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_local_word_field_based)) = true.
Proof. eval_check. Qed.

Definition ex_local_word_arg : string := "
  fun 1 f (1 a) {
    var 1 x = lds 1 a;
    st a, x;

    return 1;
  }
".
Example parse_local_word_arg : check_success (parse_pancake ex_local_word_arg) = true.
Proof. eval_check. Qed.
Example static_local_word_arg :
  check_static_success (static_check_pancake (parse_pancake ex_local_word_arg)) = true.
Proof. eval_check. Qed.
Example warns_local_word_arg :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_local_word_arg)) = true.
Proof. eval_check. Qed.

Definition ex_local_word_local : string := "
  fun 1 f () {
    var 1 a = (lds 1 @base);

    var 1 x = lds 1 a;
    st a, x;

    return 1;
  }
".
Example parse_local_word_local : check_success (parse_pancake ex_local_word_local) = true.
Proof. eval_check. Qed.
Example static_local_word_local :
  check_static_success (static_check_pancake (parse_pancake ex_local_word_local)) = true.
Proof. eval_check. Qed.
Example warns_local_word_local :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_local_word_local)) = true.
Proof. eval_check. Qed.

Definition ex_local_word_shared : string := "
  fun 1 f () {
    var 1 a = 0;
    !ldw a, 0;

    var 1 x = lds 1 a;
    st a, x;

    return 1;
  }
".
Example parse_local_word_shared : check_success (parse_pancake ex_local_word_shared) = true.
Proof. eval_check. Qed.
Example static_local_word_shared :
  check_static_success (static_check_pancake (parse_pancake ex_local_word_shared)) = true.
Proof. eval_check. Qed.
Example warns_local_word_shared :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_local_word_shared)) = true.
Proof. eval_check. Qed.

Definition ex_local_word_always_based : string := "
  fun 1 f () {
    var 1 a = 0;
    if (1) {
      a = @base;
    } else {
      a = @base;
    }

    var 1 x = lds 1 a;
    st a, x;

    return 1;
  }
".
Example parse_local_word_always_based :
  check_success (parse_pancake ex_local_word_always_based) = true.
Proof. eval_check. Qed.
Example static_local_word_always_based :
  check_static_success (static_check_pancake (parse_pancake ex_local_word_always_based)) = true.
Proof. eval_check. Qed.
Example warns_local_word_always_based :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_local_word_always_based)) = true.
Proof. eval_check. Qed.

Definition ex_local_word_else_based : string := "
  fun 1 f () {
    var 1 a = 0;
    if (1) {
      a = 0;
    } else {
      a = @base;
    }

    var 1 x = lds 1 a;
    st a, x;

    return 1;
  }
".
Example parse_local_word_else_based : check_success (parse_pancake ex_local_word_else_based) = true.
Proof. eval_check. Qed.
Example static_local_word_else_based :
  check_static_success (static_check_pancake (parse_pancake ex_local_word_else_based)) = true.
Proof. eval_check. Qed.
Example warns_local_word_else_based :
  check_static_has_warnings (static_check_pancake (parse_pancake ex_local_word_else_based)) = true.
Proof. eval_check. Qed.

Definition ex_local_word_based_while_based : string := "
  fun 1 f () {
    var 1 a = @base;
    while (1) {
      a = @base;
    }

    var 1 x = lds 1 a;
    st a, x;

    return 1;
  }
".
Example parse_local_word_based_while_based :
  check_success (parse_pancake ex_local_word_based_while_based) = true.
Proof. eval_check. Qed.
Example static_local_word_based_while_based :
  check_static_success (static_check_pancake (parse_pancake ex_local_word_based_while_based)) = true.
Proof. eval_check. Qed.
Example warns_local_word_based_while_based :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_local_word_based_while_based)) = true.
Proof. eval_check. Qed.

Definition ex_local_word_notbased_while_based : string := "
  fun 1 f () {
    var 1 a = 0;
    while (1) {
      a = @base;
    }

    var 1 x = lds 1 a;
    st a, x;

    return 1;
  }
".
Example parse_local_word_notbased_while_based :
  check_success (parse_pancake ex_local_word_notbased_while_based) = true.
Proof. eval_check. Qed.
Example static_local_word_notbased_while_based :
  check_static_success (static_check_pancake (parse_pancake ex_local_word_notbased_while_based)) = true.
Proof. eval_check. Qed.
Example warns_local_word_notbased_while_based :
  check_static_has_warnings (static_check_pancake (parse_pancake ex_local_word_notbased_while_based)) = true.
Proof. eval_check. Qed.

Definition ex_local_word_always_notbased : string := "
  fun 1 f () {
    var 1 a = 0;
    if (1) {
      a = 0;
    } else {
      a = 0;
    }

    var 1 x = lds 1 a;
    st a, x;

    return 1;
  }
".
Example parse_local_word_always_notbased :
  check_success (parse_pancake ex_local_word_always_notbased) = true.
Proof. eval_check. Qed.
Example static_local_word_always_notbased :
  check_static_success (static_check_pancake (parse_pancake ex_local_word_always_notbased)) = true.
Proof. eval_check. Qed.
Example warns_local_word_always_notbased :
  check_static_has_warnings (static_check_pancake (parse_pancake ex_local_word_always_notbased)) = true.
Proof. eval_check. Qed.

Definition ex_local_word_else_notbased : string := "
  fun 1 f () {
    var 1 a = 0;
    if (1) {
      a = @base;
    } else {
      a = 0;
    }

    var 1 x = lds 1 a;
    st a, x;

    return 1;
  }
".
Example parse_local_word_else_notbased :
  check_success (parse_pancake ex_local_word_else_notbased) = true.
Proof. eval_check. Qed.
Example static_local_word_else_notbased :
  check_static_success (static_check_pancake (parse_pancake ex_local_word_else_notbased)) = true.
Proof. eval_check. Qed.
Example warns_local_word_else_notbased :
  check_static_has_warnings (static_check_pancake (parse_pancake ex_local_word_else_notbased)) = true.
Proof. eval_check. Qed.

Definition ex_local_word_notbased_while_notbased : string := "
  fun 1 f () {
    var 1 a = 0;
    while (1) {
      a = 0;
    }

    var 1 x = lds 1 a;
    st a, x;

    return 1;
  }
".
Example parse_local_word_notbased_while_notbased :
  check_success (parse_pancake ex_local_word_notbased_while_notbased) = true.
Proof. eval_check. Qed.
Example static_local_word_notbased_while_notbased :
  check_static_success (static_check_pancake (parse_pancake ex_local_word_notbased_while_notbased)) = true.
Proof. eval_check. Qed.
Example warns_local_word_notbased_while_notbased :
  check_static_has_warnings (static_check_pancake (parse_pancake ex_local_word_notbased_while_notbased)) = true.
Proof. eval_check. Qed.

Definition ex_local_word_based_while_notbased : string := "
  fun 1 f () {
    var 1 a = @base;
    while (1) {
      a = 0;
    }

    var 1 x = lds 1 a;
    st a, x;

    return 1;
  }
".
Example parse_local_word_based_while_notbased :
  check_success (parse_pancake ex_local_word_based_while_notbased) = true.
Proof. eval_check. Qed.
Example static_local_word_based_while_notbased :
  check_static_success (static_check_pancake (parse_pancake ex_local_word_based_while_notbased)) = true.
Proof. eval_check. Qed.
Example warns_local_word_based_while_notbased :
  check_static_has_warnings (static_check_pancake (parse_pancake ex_local_word_based_while_notbased)) = true.
Proof. eval_check. Qed.

(* Warning: Base-calculated address in shared memory operation *)

Definition ex_shared_word_notbased : string := "
  fun 1 f () {
    var 1 x = 0;
    !ldw x, 0;
    !stw 0, x;

    return 1;
  }
".
Example parse_shared_word_notbased : check_success (parse_pancake ex_shared_word_notbased) = true.
Proof. eval_check. Qed.
Example static_shared_word_notbased :
  check_static_success (static_check_pancake (parse_pancake ex_shared_word_notbased)) = true.
Proof. eval_check. Qed.
Example warns_shared_word_notbased :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_shared_word_notbased)) = true.
Proof. eval_check. Qed.

Definition ex_shared_word_based : string := "
  fun 1 f () {
    var 1 x = 0;
    !ldw x, @base;
    !stw @base, x;

    return 1;
  }
".
Example parse_shared_word_based : check_success (parse_pancake ex_shared_word_based) = true.
Proof. eval_check. Qed.
Example static_shared_word_based :
  check_static_success (static_check_pancake (parse_pancake ex_shared_word_based)) = true.
Proof. eval_check. Qed.
Example warns_shared_word_based :
  check_static_has_warnings (static_check_pancake (parse_pancake ex_shared_word_based)) = true.
Proof. eval_check. Qed.

(* notbased field *)

Definition ex_shared_word_field_notbased : string := "
  fun 1 f () {
    var 2 x = <0, 0>;
    var 1 y = 0;
    !ldw y, x.0;
    !stw x.0, y;

    return 1;
  }
".
Example parse_shared_word_field_notbased :
  check_success (parse_pancake ex_shared_word_field_notbased) = true.
Proof. eval_check. Qed.
Example static_shared_word_field_notbased :
  check_static_success (static_check_pancake (parse_pancake ex_shared_word_field_notbased)) = true.
Proof. eval_check. Qed.
Example warns_shared_word_field_notbased :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_shared_word_field_notbased)) = true.
Proof. eval_check. Qed.

(* based field *)

Definition ex_shared_word_field_based : string := "
  fun 1 f () {
    var 2 x = <@base, 0>;
    var 1 y = 0;
    !ldw y, x.0;
    !stw x.0, y;

    return 1;
  }
".
Example parse_shared_word_field_based :
  check_success (parse_pancake ex_shared_word_field_based) = true.
Proof. eval_check. Qed.
Example static_shared_word_field_based :
  check_static_success (static_check_pancake (parse_pancake ex_shared_word_field_based)) = true.
Proof. eval_check. Qed.
Example warns_local_word_field_based' :
  check_static_has_warnings (static_check_pancake (parse_pancake ex_shared_word_field_based)) = true.
Proof. eval_check. Qed.

Definition ex_shared_word_arg : string := "
  fun 1 f (1 a) {
    var 1 x = 0;
    !ldw x, a;
    !stw a, x;

    return 1;
  }
".
Example parse_shared_word_arg : check_success (parse_pancake ex_shared_word_arg) = true.
Proof. eval_check. Qed.
Example static_shared_word_arg :
  check_static_success (static_check_pancake (parse_pancake ex_shared_word_arg)) = true.
Proof. eval_check. Qed.
Example warns_shared_word_arg :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_shared_word_arg)) = true.
Proof. eval_check. Qed.

Definition ex_shared_word_local : string := "
  fun 1 f () {
    var 1 a = (lds 1 @base);

    var 1 x = 0;
    !ldw x, a;
    !stw a, x;

    return 1;
  }
".
Example parse_shared_word_local : check_success (parse_pancake ex_shared_word_local) = true.
Proof. eval_check. Qed.
Example static_shared_word_local :
  check_static_success (static_check_pancake (parse_pancake ex_shared_word_local)) = true.
Proof. eval_check. Qed.
Example warns_shared_word_local :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_shared_word_local)) = true.
Proof. eval_check. Qed.

Definition ex_shared_word_shared : string := "
  fun 1 f () {
    var 1 a = 0;
    !ldw a, 0;

    var 1 x = 0;
    !ldw x, a;
    !stw a, x;

    return 1;
  }
".
Example parse_shared_word_shared : check_success (parse_pancake ex_shared_word_shared) = true.
Proof. eval_check. Qed.
Example static_shared_word_shared :
  check_static_success (static_check_pancake (parse_pancake ex_shared_word_shared)) = true.
Proof. eval_check. Qed.
Example warns_shared_word_shared :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_shared_word_shared)) = true.
Proof. eval_check. Qed.

Definition ex_shared_word_always_based : string := "
  fun 1 f () {
    var 1 a = 0;
    if (1) {
      a = @base;
    } else {
      a = @base;
    }

    var 1 x = 0;
    !ldw x, a;
    !stw a, x;

    return 1;
  }
".
Example parse_shared_word_always_based :
  check_success (parse_pancake ex_shared_word_always_based) = true.
Proof. eval_check. Qed.
Example static_shared_word_always_based :
  check_static_success (static_check_pancake (parse_pancake ex_shared_word_always_based)) = true.
Proof. eval_check. Qed.
Example warns_shared_word_always_based :
  check_static_has_warnings (static_check_pancake (parse_pancake ex_shared_word_always_based)) = true.
Proof. eval_check. Qed.

Definition ex_shared_word_else_based : string := "
  fun 1 f () {
    var 1 a = 0;
    if (1) {
      a = 0;
    } else {
      a = @base;
    }

    var 1 x = 0;
    !ldw x, a;
    !stw a, x;

    return 1;
  }
".
Example parse_shared_word_else_based :
  check_success (parse_pancake ex_shared_word_else_based) = true.
Proof. eval_check. Qed.
Example static_shared_word_else_based :
  check_static_success (static_check_pancake (parse_pancake ex_shared_word_else_based)) = true.
Proof. eval_check. Qed.
Example warns_shared_word_else_based :
  check_static_has_warnings (static_check_pancake (parse_pancake ex_shared_word_else_based)) = true.
Proof. eval_check. Qed.

Definition ex_shared_word_based_while_based : string := "
  fun 1 f () {
    var 1 a = @base;
    while (1) {
      a = @base;
    }

    var 1 x = 0;
    !ldw x, a;
    !stw a, x;

    return 1;
  }
".
Example parse_shared_word_based_while_based :
  check_success (parse_pancake ex_shared_word_based_while_based) = true.
Proof. eval_check. Qed.
Example static_shared_word_based_while_based :
  check_static_success (static_check_pancake (parse_pancake ex_shared_word_based_while_based)) = true.
Proof. eval_check. Qed.
Example warns_shared_word_based_while_based :
  check_static_has_warnings (static_check_pancake (parse_pancake ex_shared_word_based_while_based)) = true.
Proof. eval_check. Qed.

Definition ex_shared_word_notbased_while_based : string := "
  fun 1 f () {
    var 1 a = 0;
    while (1) {
      a = @base;
    }

    var 1 x = 0;
    !ldw x, a;
    !stw a, x;

    return 1;
  }
".
Example parse_shared_word_notbased_while_based :
  check_success (parse_pancake ex_shared_word_notbased_while_based) = true.
Proof. eval_check. Qed.
Example static_shared_word_notbased_while_based :
  check_static_success (static_check_pancake (parse_pancake ex_shared_word_notbased_while_based)) = true.
Proof. eval_check. Qed.
Example warns_shared_word_notbased_while_based :
  check_static_has_warnings (static_check_pancake (parse_pancake ex_shared_word_notbased_while_based)) = true.
Proof. eval_check. Qed.

Definition ex_shared_word_always_notbased : string := "
  fun 1 f () {
    var 1 a = 0;
    if (1) {
      a = 0;
    } else {
      a = 0;
    }

    var 1 x = 0;
    !ldw x, a;
    !stw a, x;

    return 1;
  }
".
Example parse_shared_word_always_notbased :
  check_success (parse_pancake ex_shared_word_always_notbased) = true.
Proof. eval_check. Qed.
Example static_shared_word_always_notbased :
  check_static_success (static_check_pancake (parse_pancake ex_shared_word_always_notbased)) = true.
Proof. eval_check. Qed.
Example warns_shared_word_always_notbased :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_shared_word_always_notbased)) = true.
Proof. eval_check. Qed.

Definition ex_shared_word_else_notbased : string := "
  fun 1 f () {
    var 1 a = 0;
    if (1) {
      a = @base;
    } else {
      a = 0;
    }

    var 1 x = 0;
    !ldw x, a;
    !stw a, x;

    return 1;
  }
".
Example parse_shared_word_else_notbased :
  check_success (parse_pancake ex_shared_word_else_notbased) = true.
Proof. eval_check. Qed.
Example static_shared_word_else_notbased :
  check_static_success (static_check_pancake (parse_pancake ex_shared_word_else_notbased)) = true.
Proof. eval_check. Qed.
Example warns_shared_word_else_notbased :
  check_static_has_warnings (static_check_pancake (parse_pancake ex_shared_word_else_notbased)) = true.
Proof. eval_check. Qed.

Definition ex_shared_word_notbased_while_notbased : string := "
  fun 1 f () {
    var 1 a = 0;
    while (1) {
      a = 0;
    }

    var 1 x = 0;
    !ldw x, a;
    !stw a, x;

    return 1;
  }
".
Example parse_shared_word_notbased_while_notbased :
  check_success (parse_pancake ex_shared_word_notbased_while_notbased) = true.
Proof. eval_check. Qed.
Example static_shared_word_notbased_while_notbased :
  check_static_success (static_check_pancake (parse_pancake ex_shared_word_notbased_while_notbased)) = true.
Proof. eval_check. Qed.
Example warns_shared_word_notbased_while_notbased :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_shared_word_notbased_while_notbased)) = true.
Proof. eval_check. Qed.

Definition ex_shared_word_based_while_notbased : string := "
  fun 1 f () {
    var 1 a = @base;
    while (1) {
      a = 0;
    }

    var 1 x = 0;
    !ldw x, a;
    !stw a, x;

    return 1;
  }
".
Example parse_shared_word_based_while_notbased :
  check_success (parse_pancake ex_shared_word_based_while_notbased) = true.
Proof. eval_check. Qed.
Example static_shared_word_based_while_notbased :
  check_static_success (static_check_pancake (parse_pancake ex_shared_word_based_while_notbased)) = true.
Proof. eval_check. Qed.
Example warns_shared_word_based_while_notbased :
  check_static_has_warnings (static_check_pancake (parse_pancake ex_shared_word_based_while_notbased)) = true.
Proof. eval_check. Qed.

(* Scope checks *)

(* Error: Undefined/out-of-scope functions *)

Definition ex_undefined_fun_standalone : string := "
  fun 1 f () {
    foo();
    return 1;
  }
".
Example parse_undefined_fun_standalone :
  check_success (parse_pancake ex_undefined_fun_standalone) = true.
Proof. eval_check. Qed.
Example static_undefined_fun_standalone :
  check_static_failure (static_check_pancake (parse_pancake ex_undefined_fun_standalone)) = true.
Proof. eval_check. Qed.
Example warns_undefined_fun_standalone :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_undefined_fun_standalone)) = true.
Proof. eval_check. Qed.

Definition ex_undefined_fun_dec : string := "
  fun 1 f () {
    var 1 x = foo();
    return 1;
  }
".
Example parse_undefined_fun_dec : check_success (parse_pancake ex_undefined_fun_dec) = true.
Proof. eval_check. Qed.
Example static_undefined_fun_dec :
  check_static_failure (static_check_pancake (parse_pancake ex_undefined_fun_dec)) = true.
Proof. eval_check. Qed.
Example warns_undefined_fun_dec :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_undefined_fun_dec)) = true.
Proof. eval_check. Qed.

Definition ex_undefined_fun_assign : string := "
  fun 1 f () {
    var 1 x = 1;
    x = foo();
    return 1;
  }
".
Example parse_undefined_fun_assign : check_success (parse_pancake ex_undefined_fun_assign) = true.
Proof. eval_check. Qed.
Example static_undefined_fun_assign :
  check_static_failure (static_check_pancake (parse_pancake ex_undefined_fun_assign)) = true.
Proof. eval_check. Qed.
Example warns_undefined_fun_assign :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_undefined_fun_assign)) = true.
Proof. eval_check. Qed.

Definition ex_undefined_fun_tail : string := "
  fun 1 f () {
    return foo();
  }
".
Example parse_undefined_fun_tail : check_success (parse_pancake ex_undefined_fun_tail) = true.
Proof. eval_check. Qed.
Example static_undefined_fun_tail :
  check_static_failure (static_check_pancake (parse_pancake ex_undefined_fun_tail)) = true.
Proof. eval_check. Qed.
Example warns_undefined_fun_tail :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_undefined_fun_tail)) = true.
Proof. eval_check. Qed.

(* Error: Undefined/out-of-scope struct names *)

Definition ex_undefined_struct_field : string := "
  struct first_struct {
    second_struct s
  }

  struct second_struct {
    1 x
  }
".
Example parse_undefined_struct_field :
  check_success (parse_pancake ex_undefined_struct_field) = true.
Proof. eval_check. Qed.
Example static_undefined_struct_field :
  check_static_failure (static_check_pancake (parse_pancake ex_undefined_struct_field)) = true.
Proof. eval_check. Qed.
Example warns_undefined_struct_field :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_undefined_struct_field)) = true.
Proof. eval_check. Qed.

Definition ex_defined_struct_field : string := "
  struct first_struct {
    1 x
  }

  struct second_struct {
    first_struct s
  }
".
Example parse_defined_struct_field : check_success (parse_pancake ex_defined_struct_field) = true.
Proof. eval_check. Qed.
Example static_defined_struct_field :
  check_static_success (static_check_pancake (parse_pancake ex_defined_struct_field)) = true.
Proof. eval_check. Qed.
Example warns_defined_struct_field :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_defined_struct_field)) = true.
Proof. eval_check. Qed.

Definition ex_undefined_struct_param : string := "
  fun 1 f (my_struct a) {
    return 1;
  }
".
Example parse_undefined_struct_param :
  check_success (parse_pancake ex_undefined_struct_param) = true.
Proof. eval_check. Qed.
Example static_undefined_struct_param :
  check_static_failure (static_check_pancake (parse_pancake ex_undefined_struct_param)) = true.
Proof. eval_check. Qed.
Example warns_undefined_struct_param :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_undefined_struct_param)) = true.
Proof. eval_check. Qed.

Definition ex_undefined_struct_return : string := "
  fun my_struct f (1 a) {
    return 1;
  }
".
Example parse_undefined_struct_return :
  check_success (parse_pancake ex_undefined_struct_return) = true.
Proof. eval_check. Qed.
Example static_undefined_struct_return :
  check_static_failure (static_check_pancake (parse_pancake ex_undefined_struct_return)) = true.
Proof. eval_check. Qed.
Example warns_undefined_struct_return :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_undefined_struct_return)) = true.
Proof. eval_check. Qed.

Definition ex_undefined_struct_local : string := "
  fun 1 f (1 a) {
    var my_struct x = 1;
    return 1;
  }
".
Example parse_undefined_struct_local :
  check_success (parse_pancake ex_undefined_struct_local) = true.
Proof. eval_check. Qed.
Example static_undefined_struct_local :
  check_static_failure (static_check_pancake (parse_pancake ex_undefined_struct_local)) = true.
Proof. eval_check. Qed.
Example warns_undefined_struct_local :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_undefined_struct_local)) = true.
Proof. eval_check. Qed.

Definition ex_undefined_struct_global : string := "
  var my_struct x = 1;
".
Example parse_undefined_struct_global :
  check_success (parse_pancake ex_undefined_struct_global) = true.
Proof. eval_check. Qed.
Example static_undefined_struct_global :
  check_static_failure (static_check_pancake (parse_pancake ex_undefined_struct_global)) = true.
Proof. eval_check. Qed.
Example warns_undefined_struct_global :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_undefined_struct_global)) = true.
Proof. eval_check. Qed.

Definition ex_undefined_struct_load : string := "
  fun 1 f (1 a) {
    return lds my_struct @base;
  }
".
Example parse_undefined_struct_load : check_success (parse_pancake ex_undefined_struct_load) = true.
Proof. eval_check. Qed.
Example static_undefined_struct_load :
  check_static_failure (static_check_pancake (parse_pancake ex_undefined_struct_load)) = true.
Proof. eval_check. Qed.
Example warns_undefined_struct_load :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_undefined_struct_load)) = true.
Proof. eval_check. Qed.

Definition ex_undefined_struct_constant : string := "
  fun 1 f (1 a) {
    return my_struct <value = 1>;
  }
".
Example parse_undefined_struct_constant :
  check_success (parse_pancake ex_undefined_struct_constant) = true.
Proof. eval_check. Qed.
Example static_undefined_struct_constant :
  check_static_failure (static_check_pancake (parse_pancake ex_undefined_struct_constant)) = true.
Proof. eval_check. Qed.
Example warns_undefined_struct_constant :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_undefined_struct_constant)) = true.
Proof. eval_check. Qed.

Definition ex_func_global_order : string := "
  var my_struct x = my_struct <value = 1>;

  fun my_struct f (my_struct a) {
    var my_struct y = x;
    y = lds my_struct @base;
    return a;
  }

  struct my_struct {
    1 value
  }
".
Example parse_func_global_order : check_success (parse_pancake ex_func_global_order) = true.
Proof. eval_check. Qed.
Example static_func_global_order :
  check_static_success (static_check_pancake (parse_pancake ex_func_global_order)) = true.
Proof. eval_check. Qed.
Example warns_func_global_order :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_func_global_order)) = true.
Proof. eval_check. Qed.

(* Error: Undefined/out-of-scope variables *)

Definition ex_undefined_var : string := "
  fun 1 f () {
    return x;
  }
".
Example parse_undefined_var : check_success (parse_pancake ex_undefined_var) = true.
Proof. eval_check. Qed.
Example static_undefined_var :
  check_static_failure (static_check_pancake (parse_pancake ex_undefined_var)) = true.
Proof. eval_check. Qed.
Example warns_undefined_var :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_undefined_var)) = true.
Proof. eval_check. Qed.

Definition ex_self_referential_global : string := "
  var 1 x = x;
".
Example parse_self_referential_global :
  check_success (parse_pancake ex_self_referential_global) = true.
Proof. eval_check. Qed.
Example static_self_referential_global :
  check_static_failure (static_check_pancake (parse_pancake ex_self_referential_global)) = true.
Proof. eval_check. Qed.
Example warns_self_referential_global :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_self_referential_global)) = true.
Proof. eval_check. Qed.

Definition ex_well_scoped_globals : string := "
  var 1 x = 1;
  var 1 y = x;
  var 1 z = x + y;
".
Example parse_well_scoped_globals : check_success (parse_pancake ex_well_scoped_globals) = true.
Proof. eval_check. Qed.
Example static_well_scoped_globals :
  check_static_success (static_check_pancake (parse_pancake ex_well_scoped_globals)) = true.
Proof. eval_check. Qed.
Example warns_well_scoped_globals :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_well_scoped_globals)) = true.
Proof. eval_check. Qed.

Definition ex_global_function_order : string := "
  fun 1 f() { return x; }
  var 1 x = 1;
".
Example parse_global_function_order : check_success (parse_pancake ex_global_function_order) = true.
Proof. eval_check. Qed.
Example static_global_function_order :
  check_static_success (static_check_pancake (parse_pancake ex_global_function_order)) = true.
Proof. eval_check. Qed.
Example warns_global_function_order :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_global_function_order)) = true.
Proof. eval_check. Qed.

(* Error: Redefined functions *)

Definition ex_redefined_fun : string := "
  fun 1 f () {
    return 1;
  }
  fun 1 f () {
    return 1;
  }
".
Example parse_redefined_fun : check_success (parse_pancake ex_redefined_fun) = true.
Proof. eval_check. Qed.
Example static_redefined_fun :
  check_static_failure (static_check_pancake (parse_pancake ex_redefined_fun)) = true.
Proof. eval_check. Qed.
Example warns_redefined_fun :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_redefined_fun)) = true.
Proof. eval_check. Qed.

(* Error: Redefined function parameter names *)

Definition ex_repeat_params : string := "
  fun 1 f (1 a, 1 b, 1 c, 1 a) {
    return 1;
  }
".
Example parse_repeat_params : check_success (parse_pancake ex_repeat_params) = true.
Proof. eval_check. Qed.
Example static_repeat_params :
  check_static_failure (static_check_pancake (parse_pancake ex_repeat_params)) = true.
Proof. eval_check. Qed.
Example warns_repeat_params :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_repeat_params)) = true.
Proof. eval_check. Qed.

(* Error: Redefined struct names *)

Definition ex_redefined_struct : string := "
  struct my_struct {
    1 value
  }

  struct my_struct {
    1 other_value
  }
".
Example parse_redefined_struct : check_success (parse_pancake ex_redefined_struct) = true.
Proof. eval_check. Qed.
Example static_redefined_struct :
  check_static_failure (static_check_pancake (parse_pancake ex_redefined_struct)) = true.
Proof. eval_check. Qed.
Example warns_redefined_struct :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_redefined_struct)) = true.
Proof. eval_check. Qed.

(* Error: Redefined struct field names *)

Definition ex_repeat_field : string := "
  struct my_struct {
    1 value,
    1 other_value,
    1 value
  }
".
Example parse_repeat_field : check_success (parse_pancake ex_repeat_field) = true.
Proof. eval_check. Qed.
Example static_repeat_field :
  check_static_failure (static_check_pancake (parse_pancake ex_repeat_field)) = true.
Proof. eval_check. Qed.
Example warns_repeat_field :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_repeat_field)) = true.
Proof. eval_check. Qed.

(* Warning: Redefined variables *)

Definition ex_redefined_var_dec_dec : string := "
  fun 1 f () {
    var 1 x = 0;
    var 1 x = 0;
    return 1;
  }
".
Example parse_redefined_var_dec_dec : check_success (parse_pancake ex_redefined_var_dec_dec) = true.
Proof. eval_check. Qed.
Example static_redefined_var_dec_dec :
  check_static_success (static_check_pancake (parse_pancake ex_redefined_var_dec_dec)) = true.
Proof. eval_check. Qed.
Example warns_redefined_var_dec_dec :
  check_static_has_warnings (static_check_pancake (parse_pancake ex_redefined_var_dec_dec)) = true.
Proof. eval_check. Qed.

Definition ex_redefined_var_dec_deccall : string := "
  fun 1 f () {
    var 1 x = 0;
    var 1 x = f();
    return 1;
  }
".
Example parse_redefined_var_dec_deccall :
  check_success (parse_pancake ex_redefined_var_dec_deccall) = true.
Proof. eval_check. Qed.
Example static_redefined_var_dec_deccall :
  check_static_success (static_check_pancake (parse_pancake ex_redefined_var_dec_deccall)) = true.
Proof. eval_check. Qed.
Example warns_redefined_var_dec_deccall :
  check_static_has_warnings (static_check_pancake (parse_pancake ex_redefined_var_dec_deccall)) = true.
Proof. eval_check. Qed.

Definition ex_redefined_var_deccall_dec : string := "
  fun 1 f () {
    var 1 x = f();
    var 1 x = 0;
    return 1;
  }
".
Example parse_redefined_var_deccall_dec :
  check_success (parse_pancake ex_redefined_var_deccall_dec) = true.
Proof. eval_check. Qed.
Example static_redefined_var_deccall_dec :
  check_static_success (static_check_pancake (parse_pancake ex_redefined_var_deccall_dec)) = true.
Proof. eval_check. Qed.
Example warns_redefined_var_deccall_dec :
  check_static_has_warnings (static_check_pancake (parse_pancake ex_redefined_var_deccall_dec)) = true.
Proof. eval_check. Qed.

Definition ex_redefined_var_deccall_deccall : string := "
  fun 1 f () {
    var 1 x = f();
    var 1 x = f();
    return 1;
  }
".
Example parse_redefined_var_deccall_deccall :
  check_success (parse_pancake ex_redefined_var_deccall_deccall) = true.
Proof. eval_check. Qed.
Example static_redefined_var_deccall_deccall :
  check_static_success (static_check_pancake (parse_pancake ex_redefined_var_deccall_deccall)) = true.
Proof. eval_check. Qed.
Example warns_redefined_var_deccall_deccall :
  check_static_has_warnings (static_check_pancake (parse_pancake ex_redefined_var_deccall_deccall)) = true.
Proof. eval_check. Qed.

Definition ex_redefined_global_var : string := "
  var 1 x = 1;
  var 1 x = 1;
".
Example parse_redefined_global_var : check_success (parse_pancake ex_redefined_global_var) = true.
Proof. eval_check. Qed.
Example static_redefined_global_var :
  check_static_success (static_check_pancake (parse_pancake ex_redefined_global_var)) = true.
Proof. eval_check. Qed.
Example warns_redefined_global_var :
  check_static_has_warnings (static_check_pancake (parse_pancake ex_redefined_global_var)) = true.
Proof. eval_check. Qed.

Definition ex_redefined_global_var_locally : string := "
  var 1 x = 1;
  fun 1 f() {
    var 1 x = 1;
    return x;
  }
".
Example parse_redefined_global_var_locally :
  check_success (parse_pancake ex_redefined_global_var_locally) = true.
Proof. eval_check. Qed.
Example static_redefined_global_var_locally :
  check_static_success (static_check_pancake (parse_pancake ex_redefined_global_var_locally)) = true.
Proof. eval_check. Qed.
Example warns_redefined_global_var_locally :
  check_static_has_warnings (static_check_pancake (parse_pancake ex_redefined_global_var_locally)) = true.
Proof. eval_check. Qed.

Definition ex_redefined_global_var_deccall : string := "
  var 1 x = 1;
  fun 1 f() {
    var 1 x = f();
    return x;
  }
".
Example parse_redefined_global_var_deccall :
  check_success (parse_pancake ex_redefined_global_var_deccall) = true.
Proof. eval_check. Qed.
Example static_redefined_global_var_deccall :
  check_static_success (static_check_pancake (parse_pancake ex_redefined_global_var_deccall)) = true.
Proof. eval_check. Qed.
Example warns_redefined_global_var_deccall :
  check_static_has_warnings (static_check_pancake (parse_pancake ex_redefined_global_var_deccall)) = true.
Proof. eval_check. Qed.

(* Shape checks *)

(* Error: Mismatched variable declarations *)

Definition ex_local_decl_word_match : string := "
  fun 1 f () {
    var 1 x = 1;
    return 1;
  }
".
Example parse_local_decl_word_match : check_success (parse_pancake ex_local_decl_word_match) = true.
Proof. eval_check. Qed.
Example static_local_decl_word_match :
  check_static_success (static_check_pancake (parse_pancake ex_local_decl_word_match)) = true.
Proof. eval_check. Qed.
Example warns_local_decl_word_match :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_local_decl_word_match)) = true.
Proof. eval_check. Qed.

Definition ex_local_decl_word_mismatch_1 : string := "
  fun 1 f () {
    var 1 x = <1>;
    return 1;
  }
".
Example parse_local_decl_word_mismatch_1 :
  check_success (parse_pancake ex_local_decl_word_mismatch_1) = true.
Proof. eval_check. Qed.
Example static_local_decl_word_mismatch_1 :
  check_static_failure (static_check_pancake (parse_pancake ex_local_decl_word_mismatch_1)) = true.
Proof. eval_check. Qed.
Example warns_local_decl_word_mismatch_1 :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_local_decl_word_mismatch_1)) = true.
Proof. eval_check. Qed.

Definition ex_local_decl_word_mismatch_2 : string := "
  struct my_struct {
    1 value
  }

  fun 1 f () {
    var 1 x = my_struct <value = 1>;
    return 1;
  }
".
Example parse_local_decl_word_mismatch_2 :
  check_success (parse_pancake ex_local_decl_word_mismatch_2) = true.
Proof. eval_check. Qed.
Example static_local_decl_word_mismatch_2 :
  check_static_failure (static_check_pancake (parse_pancake ex_local_decl_word_mismatch_2)) = true.
Proof. eval_check. Qed.
Example warns_local_decl_word_mismatch_2 :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_local_decl_word_mismatch_2)) = true.
Proof. eval_check. Qed.

Definition ex_local_decl_rstruct_match : string := "
  fun 1 f () {
    var {1} x = <1>;
    return 1;
  }
".
Example parse_local_decl_rstruct_match :
  check_success (parse_pancake ex_local_decl_rstruct_match) = true.
Proof. eval_check. Qed.
Example static_local_decl_rstruct_match :
  check_static_success (static_check_pancake (parse_pancake ex_local_decl_rstruct_match)) = true.
Proof. eval_check. Qed.
Example warns_local_decl_rstruct_match :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_local_decl_rstruct_match)) = true.
Proof. eval_check. Qed.

Definition ex_local_decl_rstruct_mismatch_1 : string := "
  fun 1 f () {
    var {1} x = 1;
    return 1;
  }
".
Example parse_local_decl_rstruct_mismatch_1 :
  check_success (parse_pancake ex_local_decl_rstruct_mismatch_1) = true.
Proof. eval_check. Qed.
Example static_local_decl_rstruct_mismatch_1 :
  check_static_failure (static_check_pancake (parse_pancake ex_local_decl_rstruct_mismatch_1)) = true.
Proof. eval_check. Qed.
Example warns_local_decl_rstruct_mismatch_1 :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_local_decl_rstruct_mismatch_1)) = true.
Proof. eval_check. Qed.

Definition ex_local_decl_rstruct_mismatch_2 : string := "
  fun 1 f () {
    var {1} x = <1, 1>;
    return 1;
  }
".
Example parse_local_decl_rstruct_mismatch_2 :
  check_success (parse_pancake ex_local_decl_rstruct_mismatch_2) = true.
Proof. eval_check. Qed.
Example static_local_decl_rstruct_mismatch_2 :
  check_static_failure (static_check_pancake (parse_pancake ex_local_decl_rstruct_mismatch_2)) = true.
Proof. eval_check. Qed.
Example warns_local_decl_rstruct_mismatch_2 :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_local_decl_rstruct_mismatch_2)) = true.
Proof. eval_check. Qed.

Definition ex_local_decl_rstruct_mismatch_3 : string := "
  struct my_struct {
    1 value
  }

  fun 1 f () {
    var {1} x = my_struct <value = 1>;
    return 1;
  }
".
Example parse_local_decl_rstruct_mismatch_3 :
  check_success (parse_pancake ex_local_decl_rstruct_mismatch_3) = true.
Proof. eval_check. Qed.
Example static_local_decl_rstruct_mismatch_3 :
  check_static_failure (static_check_pancake (parse_pancake ex_local_decl_rstruct_mismatch_3)) = true.
Proof. eval_check. Qed.
Example warns_local_decl_rstruct_mismatch_3 :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_local_decl_rstruct_mismatch_3)) = true.
Proof. eval_check. Qed.

Definition ex_local_decl_nstruct_match : string := "
  struct my_struct {
    1 value
  }

  fun 1 f () {
    var my_struct x = my_struct <value = 1>;
    return 1;
  }
".
Example parse_local_decl_nstruct_match :
  check_success (parse_pancake ex_local_decl_nstruct_match) = true.
Proof. eval_check. Qed.
Example static_local_decl_nstruct_match :
  check_static_success (static_check_pancake (parse_pancake ex_local_decl_nstruct_match)) = true.
Proof. eval_check. Qed.
Example warns_local_decl_nstruct_match :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_local_decl_nstruct_match)) = true.
Proof. eval_check. Qed.

Definition ex_local_decl_nstruct_mismatch_1 : string := "
  struct my_struct {
    1 value
  }

  fun 1 f () {
    var my_struct x = 1;
    return 1;
  }
".
Example parse_local_decl_nstruct_mismatch_1 :
  check_success (parse_pancake ex_local_decl_nstruct_mismatch_1) = true.
Proof. eval_check. Qed.
Example static_local_decl_nstruct_mismatch_1 :
  check_static_failure (static_check_pancake (parse_pancake ex_local_decl_nstruct_mismatch_1)) = true.
Proof. eval_check. Qed.
Example warns_local_decl_nstruct_mismatch_1 :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_local_decl_nstruct_mismatch_1)) = true.
Proof. eval_check. Qed.

Definition ex_local_decl_nstruct_mismatch_2 : string := "
  struct my_struct {
    1 value
  }

  fun 1 f () {
    var my_struct x = <1>;
    return 1;
  }
".
Example parse_local_decl_nstruct_mismatch_2 :
  check_success (parse_pancake ex_local_decl_nstruct_mismatch_2) = true.
Proof. eval_check. Qed.
Example static_local_decl_nstruct_mismatch_2 :
  check_static_failure (static_check_pancake (parse_pancake ex_local_decl_nstruct_mismatch_2)) = true.
Proof. eval_check. Qed.
Example warns_local_decl_nstruct_mismatch_2 :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_local_decl_nstruct_mismatch_2)) = true.
Proof. eval_check. Qed.

Definition ex_local_decl_nstruct_mismatch_3 : string := "
  struct my_struct {
    1 value
  }

  struct My_Struct {
    1 value
  }

  fun 1 f () {
    var my_struct x = My_Struct <value = 1>;
    return 1;
  }
".
Example parse_local_decl_nstruct_mismatch_3 :
  check_success (parse_pancake ex_local_decl_nstruct_mismatch_3) = true.
Proof. eval_check. Qed.
Example static_local_decl_nstruct_mismatch_3 :
  check_static_failure (static_check_pancake (parse_pancake ex_local_decl_nstruct_mismatch_3)) = true.
Proof. eval_check. Qed.
Example warns_local_decl_nstruct_mismatch_3 :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_local_decl_nstruct_mismatch_3)) = true.
Proof. eval_check. Qed.

Definition ex_global_decl_word_match : string := "
  var 1 x = 1;
".
Example parse_global_decl_word_match :
  check_success (parse_pancake ex_global_decl_word_match) = true.
Proof. eval_check. Qed.
Example static_global_decl_word_match :
  check_static_success (static_check_pancake (parse_pancake ex_global_decl_word_match)) = true.
Proof. eval_check. Qed.
Example warns_global_decl_word_match :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_global_decl_word_match)) = true.
Proof. eval_check. Qed.

Definition ex_global_decl_word_mismatch_1 : string := "
  var 1 x = <1>;
".
Example parse_global_decl_word_mismatch_1 :
  check_success (parse_pancake ex_global_decl_word_mismatch_1) = true.
Proof. eval_check. Qed.
Example static_global_decl_word_mismatch_1 :
  check_static_failure (static_check_pancake (parse_pancake ex_global_decl_word_mismatch_1)) = true.
Proof. eval_check. Qed.
Example warns_global_decl_word_mismatch_1 :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_global_decl_word_mismatch_1)) = true.
Proof. eval_check. Qed.

Definition ex_global_decl_word_mismatch_2 : string := "
  struct my_struct {
    1 value
  }

  var 1 x = my_struct <value = 1>;
".
Example parse_global_decl_word_mismatch_2 :
  check_success (parse_pancake ex_global_decl_word_mismatch_2) = true.
Proof. eval_check. Qed.
Example static_global_decl_word_mismatch_2 :
  check_static_failure (static_check_pancake (parse_pancake ex_global_decl_word_mismatch_2)) = true.
Proof. eval_check. Qed.
Example warns_global_decl_word_mismatch_2 :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_global_decl_word_mismatch_2)) = true.
Proof. eval_check. Qed.

Definition ex_global_decl_rstruct_match : string := "
  var {1} x = <1>;
".
Example parse_global_decl_rstruct_match :
  check_success (parse_pancake ex_global_decl_rstruct_match) = true.
Proof. eval_check. Qed.
Example static_global_decl_rstruct_match :
  check_static_success (static_check_pancake (parse_pancake ex_global_decl_rstruct_match)) = true.
Proof. eval_check. Qed.
Example warns_global_decl_rstruct_match :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_global_decl_rstruct_match)) = true.
Proof. eval_check. Qed.

Definition ex_global_decl_rstruct_mismatch_1 : string := "
  var {1} x = 1;
".
Example parse_global_decl_rstruct_mismatch_1 :
  check_success (parse_pancake ex_global_decl_rstruct_mismatch_1) = true.
Proof. eval_check. Qed.
Example static_global_decl_rstruct_mismatch_1 :
  check_static_failure (static_check_pancake (parse_pancake ex_global_decl_rstruct_mismatch_1)) = true.
Proof. eval_check. Qed.
Example warns_global_decl_rstruct_mismatch_1 :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_global_decl_rstruct_mismatch_1)) = true.
Proof. eval_check. Qed.

Definition ex_global_decl_rstruct_mismatch_2 : string := "
  var {1} x = <1, 1>;
".
Example parse_global_decl_rstruct_mismatch_2 :
  check_success (parse_pancake ex_global_decl_rstruct_mismatch_2) = true.
Proof. eval_check. Qed.
Example static_global_decl_rstruct_mismatch_2 :
  check_static_failure (static_check_pancake (parse_pancake ex_global_decl_rstruct_mismatch_2)) = true.
Proof. eval_check. Qed.
Example warns_global_decl_rstruct_mismatch_2 :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_global_decl_rstruct_mismatch_2)) = true.
Proof. eval_check. Qed.

Definition ex_global_decl_rstruct_mismatch_3 : string := "
  struct my_struct {
    1 value
  }

  var {1} x = my_struct <value = 1>;
".
Example parse_global_decl_rstruct_mismatch_3 :
  check_success (parse_pancake ex_global_decl_rstruct_mismatch_3) = true.
Proof. eval_check. Qed.
Example static_global_decl_rstruct_mismatch_3 :
  check_static_failure (static_check_pancake (parse_pancake ex_global_decl_rstruct_mismatch_3)) = true.
Proof. eval_check. Qed.
Example warns_global_decl_rstruct_mismatch_3 :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_global_decl_rstruct_mismatch_3)) = true.
Proof. eval_check. Qed.

Definition ex_global_decl_nstruct_match : string := "
  struct my_struct {
    1 value
  }

  var my_struct x = my_struct <value = 1>;
".
Example parse_global_decl_nstruct_match :
  check_success (parse_pancake ex_global_decl_nstruct_match) = true.
Proof. eval_check. Qed.
Example static_global_decl_nstruct_match :
  check_static_success (static_check_pancake (parse_pancake ex_global_decl_nstruct_match)) = true.
Proof. eval_check. Qed.
Example warns_global_decl_nstruct_match :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_global_decl_nstruct_match)) = true.
Proof. eval_check. Qed.

Definition ex_global_decl_nstruct_mismatch_1 : string := "
  struct my_struct {
    1 value
  }

  var my_struct x = 1;
".
Example parse_global_decl_nstruct_mismatch_1 :
  check_success (parse_pancake ex_global_decl_nstruct_mismatch_1) = true.
Proof. eval_check. Qed.
Example static_global_decl_nstruct_mismatch_1 :
  check_static_failure (static_check_pancake (parse_pancake ex_global_decl_nstruct_mismatch_1)) = true.
Proof. eval_check. Qed.
Example warns_global_decl_nstruct_mismatch_1 :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_global_decl_nstruct_mismatch_1)) = true.
Proof. eval_check. Qed.

Definition ex_global_decl_nstruct_mismatch_2 : string := "
  struct my_struct {
    1 value
  }

  var my_struct x = <1>;
".
Example parse_global_decl_nstruct_mismatch_2 :
  check_success (parse_pancake ex_global_decl_nstruct_mismatch_2) = true.
Proof. eval_check. Qed.
Example static_global_decl_nstruct_mismatch_2 :
  check_static_failure (static_check_pancake (parse_pancake ex_global_decl_nstruct_mismatch_2)) = true.
Proof. eval_check. Qed.
Example warns_global_decl_nstruct_mismatch_2 :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_global_decl_nstruct_mismatch_2)) = true.
Proof. eval_check. Qed.

Definition ex_global_decl_nstruct_mismatch_3 : string := "
  struct my_struct {
    1 value
  }

  struct My_Struct {
    1 value
  }

  var my_struct x = My_Struct <value = 1>;
".
Example parse_global_decl_nstruct_mismatch_3 :
  check_success (parse_pancake ex_global_decl_nstruct_mismatch_3) = true.
Proof. eval_check. Qed.
Example static_global_decl_nstruct_mismatch_3 :
  check_static_failure (static_check_pancake (parse_pancake ex_global_decl_nstruct_mismatch_3)) = true.
Proof. eval_check. Qed.
Example warns_global_decl_nstruct_mismatch_3 :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_global_decl_nstruct_mismatch_3)) = true.
Proof. eval_check. Qed.

(* Error: Mismatched variable assignments *)

Definition ex_local_asgn_word_match : string := "
  fun 1 f () {
    var 1 x = 0;
    x = 1;
    return 1;
  }
".
Example parse_local_asgn_word_match : check_success (parse_pancake ex_local_asgn_word_match) = true.
Proof. eval_check. Qed.
Example static_local_asgn_word_match :
  check_static_success (static_check_pancake (parse_pancake ex_local_asgn_word_match)) = true.
Proof. eval_check. Qed.
Example warns_local_asgn_word_match :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_local_asgn_word_match)) = true.
Proof. eval_check. Qed.

Definition ex_local_asgn_word_mismatch_1 : string := "
  fun 1 f () {
    var 1 x = 0;
    x = <1>;
    return 1;
  }
".
Example parse_local_asgn_word_mismatch_1 :
  check_success (parse_pancake ex_local_asgn_word_mismatch_1) = true.
Proof. eval_check. Qed.
Example static_local_asgn_word_mismatch_1 :
  check_static_failure (static_check_pancake (parse_pancake ex_local_asgn_word_mismatch_1)) = true.
Proof. eval_check. Qed.
Example warns_local_asgn_word_mismatch_1 :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_local_asgn_word_mismatch_1)) = true.
Proof. eval_check. Qed.

Definition ex_local_asgn_word_mismatch_2 : string := "
  struct my_struct {
    1 value
  }

  fun 1 f () {
    var 1 x = 0;
    x = my_struct <value = 1>;
    return 1;
  }
".
Example parse_local_asgn_word_mismatch_2 :
  check_success (parse_pancake ex_local_asgn_word_mismatch_2) = true.
Proof. eval_check. Qed.
Example static_local_asgn_word_mismatch_2 :
  check_static_failure (static_check_pancake (parse_pancake ex_local_asgn_word_mismatch_2)) = true.
Proof. eval_check. Qed.
Example warns_local_asgn_word_mismatch_2 :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_local_asgn_word_mismatch_2)) = true.
Proof. eval_check. Qed.

Definition ex_local_asgn_rstruct_match : string := "
  fun 1 f () {
    var {1} x = <0>;
    x = <1>;
    return 1;
  }
".
Example parse_local_asgn_rstruct_match :
  check_success (parse_pancake ex_local_asgn_rstruct_match) = true.
Proof. eval_check. Qed.
Example static_local_asgn_rstruct_match :
  check_static_success (static_check_pancake (parse_pancake ex_local_asgn_rstruct_match)) = true.
Proof. eval_check. Qed.
Example warns_local_asgn_rstruct_match :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_local_asgn_rstruct_match)) = true.
Proof. eval_check. Qed.

Definition ex_local_asgn_rstruct_mismatch_1 : string := "
  fun 1 f () {
    var {1} x = <0>;
    x = 1;
    return 1;
  }
".
Example parse_local_asgn_rstruct_mismatch_1 :
  check_success (parse_pancake ex_local_asgn_rstruct_mismatch_1) = true.
Proof. eval_check. Qed.
Example static_local_asgn_rstruct_mismatch_1 :
  check_static_failure (static_check_pancake (parse_pancake ex_local_asgn_rstruct_mismatch_1)) = true.
Proof. eval_check. Qed.
Example warns_local_asgn_rstruct_mismatch_1 :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_local_asgn_rstruct_mismatch_1)) = true.
Proof. eval_check. Qed.

Definition ex_local_asgn_rstruct_mismatch_2 : string := "
  fun 1 f () {
    var {1} x = <0>;
    x = <1, 1>;
    return 1;
  }
".
Example parse_local_asgn_rstruct_mismatch_2 :
  check_success (parse_pancake ex_local_asgn_rstruct_mismatch_2) = true.
Proof. eval_check. Qed.
Example static_local_asgn_rstruct_mismatch_2 :
  check_static_failure (static_check_pancake (parse_pancake ex_local_asgn_rstruct_mismatch_2)) = true.
Proof. eval_check. Qed.
Example warns_local_asgn_rstruct_mismatch_2 :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_local_asgn_rstruct_mismatch_2)) = true.
Proof. eval_check. Qed.

Definition ex_local_asgn_rstruct_mismatch_3 : string := "
  struct my_struct {
    1 value
  }

  fun 1 f () {
    var {1} x = <0>;
    x = my_struct <value = 1>;
    return 1;
  }
".
Example parse_local_asgn_rstruct_mismatch_3 :
  check_success (parse_pancake ex_local_asgn_rstruct_mismatch_3) = true.
Proof. eval_check. Qed.
Example static_local_asgn_rstruct_mismatch_3 :
  check_static_failure (static_check_pancake (parse_pancake ex_local_asgn_rstruct_mismatch_3)) = true.
Proof. eval_check. Qed.
Example warns_local_asgn_rstruct_mismatch_3 :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_local_asgn_rstruct_mismatch_3)) = true.
Proof. eval_check. Qed.

Definition ex_local_asgn_nstruct_match : string := "
  struct my_struct {
    1 value
  }

  fun 1 f () {
    var my_struct x = my_struct < value = 0 >;
    x = my_struct <value = 1>;
    return 1;
  }
".
Example parse_local_asgn_nstruct_match :
  check_success (parse_pancake ex_local_asgn_nstruct_match) = true.
Proof. eval_check. Qed.
Example static_local_asgn_nstruct_match :
  check_static_success (static_check_pancake (parse_pancake ex_local_asgn_nstruct_match)) = true.
Proof. eval_check. Qed.
Example warns_local_asgn_nstruct_match :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_local_asgn_nstruct_match)) = true.
Proof. eval_check. Qed.

Definition ex_local_asgn_nstruct_mismatch_1 : string := "
  struct my_struct {
    1 value
  }

  fun 1 f () {
    var my_struct x = my_struct < value = 0 >;
    x = 1;
    return 1;
  }
".
Example parse_local_asgn_nstruct_mismatch_1 :
  check_success (parse_pancake ex_local_asgn_nstruct_mismatch_1) = true.
Proof. eval_check. Qed.
Example static_local_asgn_nstruct_mismatch_1 :
  check_static_failure (static_check_pancake (parse_pancake ex_local_asgn_nstruct_mismatch_1)) = true.
Proof. eval_check. Qed.
Example warns_local_asgn_nstruct_mismatch_1 :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_local_asgn_nstruct_mismatch_1)) = true.
Proof. eval_check. Qed.

Definition ex_local_asgn_nstruct_mismatch_2 : string := "
  struct my_struct {
    1 value
  }

  fun 1 f () {
    var my_struct x = my_struct < value = 0 >;
    x = <1>;
    return 1;
  }
".
Example parse_local_asgn_nstruct_mismatch_2 :
  check_success (parse_pancake ex_local_asgn_nstruct_mismatch_2) = true.
Proof. eval_check. Qed.
Example static_local_asgn_nstruct_mismatch_2 :
  check_static_failure (static_check_pancake (parse_pancake ex_local_asgn_nstruct_mismatch_2)) = true.
Proof. eval_check. Qed.
Example warns_local_asgn_nstruct_mismatch_2 :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_local_asgn_nstruct_mismatch_2)) = true.
Proof. eval_check. Qed.

Definition ex_local_asgn_nstruct_mismatch_3 : string := "
  struct my_struct {
    1 value
  }

  struct My_Struct {
    1 value
  }

  fun 1 f () {
    var my_struct x = my_struct < value = 0 >;
    x = My_Struct <value = 1>;
    return 1;
  }
".
Example parse_local_asgn_nstruct_mismatch_3 :
  check_success (parse_pancake ex_local_asgn_nstruct_mismatch_3) = true.
Proof. eval_check. Qed.
Example static_local_asgn_nstruct_mismatch_3 :
  check_static_failure (static_check_pancake (parse_pancake ex_local_asgn_nstruct_mismatch_3)) = true.
Proof. eval_check. Qed.
Example warns_local_asgn_nstruct_mismatch_3 :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_local_asgn_nstruct_mismatch_3)) = true.
Proof. eval_check. Qed.

(* Error: Mismatched function arguments *)

Definition ex_func_arg_word_match : string := "
  fun 1 f () {
    g(1, 1);
    return 1;
  }
  fun 1 g (1 a, 1 b) {
    return 1;
  }
".
Example parse_func_arg_word_match : check_success (parse_pancake ex_func_arg_word_match) = true.
Proof. eval_check. Qed.
Example static_func_arg_word_match :
  check_static_success (static_check_pancake (parse_pancake ex_func_arg_word_match)) = true.
Proof. eval_check. Qed.
Example warns_func_arg_word_match :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_func_arg_word_match)) = true.
Proof. eval_check. Qed.

Definition ex_func_arg_word_mismatch_1 : string := "
  fun 1 f () {
    g(1, <1>);
    return 1;
  }
  fun 1 g (1 a, 1 b) {
    return 1;
  }
".
Example parse_func_arg_word_mismatch_1 :
  check_success (parse_pancake ex_func_arg_word_mismatch_1) = true.
Proof. eval_check. Qed.
Example static_func_arg_word_mismatch_1 :
  check_static_failure (static_check_pancake (parse_pancake ex_func_arg_word_mismatch_1)) = true.
Proof. eval_check. Qed.
Example warns_func_arg_word_mismatch_1 :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_func_arg_word_mismatch_1)) = true.
Proof. eval_check. Qed.

Definition ex_func_arg_word_mismatch_2 : string := "
  struct my_struct {
    1 value
  }

  fun 1 f () {
    g(1, my_struct <value = 1>);
    return 1;
  }
  fun 1 g (1 a, 1 b) {
    return 1;
  }
".
Example parse_func_arg_word_mismatch_2 :
  check_success (parse_pancake ex_func_arg_word_mismatch_2) = true.
Proof. eval_check. Qed.
Example static_func_arg_word_mismatch_2 :
  check_static_failure (static_check_pancake (parse_pancake ex_func_arg_word_mismatch_2)) = true.
Proof. eval_check. Qed.
Example warns_func_arg_word_mismatch_2 :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_func_arg_word_mismatch_2)) = true.
Proof. eval_check. Qed.

Definition ex_func_arg_rstruct_match : string := "
  fun 1 f () {
    g(1, <1>);
    return 1;
  }
  fun 1 g (1 a, {1} b) {
    return 1;
  }
".
Example parse_func_arg_rstruct_match :
  check_success (parse_pancake ex_func_arg_rstruct_match) = true.
Proof. eval_check. Qed.
Example static_func_arg_rstruct_match :
  check_static_success (static_check_pancake (parse_pancake ex_func_arg_rstruct_match)) = true.
Proof. eval_check. Qed.
Example warns_func_arg_rstruct_match :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_func_arg_rstruct_match)) = true.
Proof. eval_check. Qed.

Definition ex_func_arg_rstruct_mismatch_1 : string := "
  fun 1 f () {
    g(1, 1);
    return 1;
  }
  fun 1 g (1 a, {1} b) {
    return 1;
  }
".
Example parse_func_arg_rstruct_mismatch_1 :
  check_success (parse_pancake ex_func_arg_rstruct_mismatch_1) = true.
Proof. eval_check. Qed.
Example static_func_arg_rstruct_mismatch_1 :
  check_static_failure (static_check_pancake (parse_pancake ex_func_arg_rstruct_mismatch_1)) = true.
Proof. eval_check. Qed.
Example warns_func_arg_rstruct_mismatch_1 :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_func_arg_rstruct_mismatch_1)) = true.
Proof. eval_check. Qed.

Definition ex_func_arg_rstruct_mismatch_2 : string := "
  fun 1 f () {
    g(1, <1, 1>);
    return 1;
  }
  fun 1 g (1 a, {1} b) {
    return 1;
  }
".
Example parse_func_arg_rstruct_mismatch_2 :
  check_success (parse_pancake ex_func_arg_rstruct_mismatch_2) = true.
Proof. eval_check. Qed.
Example static_func_arg_rstruct_mismatch_2 :
  check_static_failure (static_check_pancake (parse_pancake ex_func_arg_rstruct_mismatch_2)) = true.
Proof. eval_check. Qed.
Example warns_func_arg_rstruct_mismatch_2 :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_func_arg_rstruct_mismatch_2)) = true.
Proof. eval_check. Qed.

Definition ex_func_arg_rstruct_mismatch_3 : string := "
  struct my_struct {
    1 value
  }

  fun 1 f () {
    g(1, my_struct <value = 1>);
    return 1;
  }
  fun 1 g (1 a, {1} b) {
    return 1;
  }
".
Example parse_func_arg_rstruct_mismatch_3 :
  check_success (parse_pancake ex_func_arg_rstruct_mismatch_3) = true.
Proof. eval_check. Qed.
Example static_func_arg_rstruct_mismatch_3 :
  check_static_failure (static_check_pancake (parse_pancake ex_func_arg_rstruct_mismatch_3)) = true.
Proof. eval_check. Qed.
Example warns_func_arg_rstruct_mismatch_3 :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_func_arg_rstruct_mismatch_3)) = true.
Proof. eval_check. Qed.

Definition ex_func_arg_nstruct_match : string := "
  struct my_struct {
    1 value
  }

  fun 1 f () {
    g(1, my_struct <value = 1>);
    return 1;
  }
  fun 1 g (1 a, my_struct b) {
    return 1;
  }
".
Example parse_func_arg_nstruct_match :
  check_success (parse_pancake ex_func_arg_nstruct_match) = true.
Proof. eval_check. Qed.
Example static_func_arg_nstruct_match :
  check_static_success (static_check_pancake (parse_pancake ex_func_arg_nstruct_match)) = true.
Proof. eval_check. Qed.
Example warns_func_arg_nstruct_match :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_func_arg_nstruct_match)) = true.
Proof. eval_check. Qed.

Definition ex_func_arg_nstruct_mismatch_1 : string := "
  struct my_struct {
    1 value
  }

  fun 1 f () {
    g(1, 1);
    return 1;
  }
  fun 1 g (1 a, my_struct b) {
    return 1;
  }
".
Example parse_func_arg_nstruct_mismatch_1 :
  check_success (parse_pancake ex_func_arg_nstruct_mismatch_1) = true.
Proof. eval_check. Qed.
Example static_func_arg_nstruct_mismatch_1 :
  check_static_failure (static_check_pancake (parse_pancake ex_func_arg_nstruct_mismatch_1)) = true.
Proof. eval_check. Qed.
Example warns_func_arg_nstruct_mismatch_1 :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_func_arg_nstruct_mismatch_1)) = true.
Proof. eval_check. Qed.

Definition ex_func_arg_nstruct_mismatch_2 : string := "
  struct my_struct {
    1 value
  }

  fun 1 f () {
    g(1, <1>);
    return 1;
  }
  fun 1 g (1 a, my_struct b) {
    return 1;
  }
".
Example parse_func_arg_nstruct_mismatch_2 :
  check_success (parse_pancake ex_func_arg_nstruct_mismatch_2) = true.
Proof. eval_check. Qed.
Example static_func_arg_nstruct_mismatch_2 :
  check_static_failure (static_check_pancake (parse_pancake ex_func_arg_nstruct_mismatch_2)) = true.
Proof. eval_check. Qed.
Example warns_func_arg_nstruct_mismatch_2 :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_func_arg_nstruct_mismatch_2)) = true.
Proof. eval_check. Qed.

Definition ex_func_arg_nstruct_mismatch_3 : string := "
  struct my_struct {
    1 value
  }

  struct My_Struct {
    1 value
  }

  fun 1 f () {
    g(1, My_Struct <value = 1>);
    return 1;
  }
  fun 1 g (1 a, my_struct b) {
    return 1;
  }
".
Example parse_func_arg_nstruct_mismatch_3 :
  check_success (parse_pancake ex_func_arg_nstruct_mismatch_3) = true.
Proof. eval_check. Qed.
Example static_func_arg_nstruct_mismatch_3 :
  check_static_failure (static_check_pancake (parse_pancake ex_func_arg_nstruct_mismatch_3)) = true.
Proof. eval_check. Qed.
Example warns_func_arg_nstruct_mismatch_3 :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_func_arg_nstruct_mismatch_3)) = true.
Proof. eval_check. Qed.

(* Error: Mismatched function returns *)

Definition ex_func_ret_word_match : string := "
  fun 1 f () {
    return 1;
  }
".
Example parse_func_ret_word_match : check_success (parse_pancake ex_func_ret_word_match) = true.
Proof. eval_check. Qed.
Example static_func_ret_word_match :
  check_static_success (static_check_pancake (parse_pancake ex_func_ret_word_match)) = true.
Proof. eval_check. Qed.
Example warns_func_ret_word_match :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_func_ret_word_match)) = true.
Proof. eval_check. Qed.

Definition ex_func_ret_word_mismatch_1 : string := "
  fun 1 f () {
    return <1>;
  }
".
Example parse_func_ret_word_mismatch_1 :
  check_success (parse_pancake ex_func_ret_word_mismatch_1) = true.
Proof. eval_check. Qed.
Example static_func_ret_word_mismatch_1 :
  check_static_failure (static_check_pancake (parse_pancake ex_func_ret_word_mismatch_1)) = true.
Proof. eval_check. Qed.
Example warns_func_ret_word_mismatch_1 :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_func_ret_word_mismatch_1)) = true.
Proof. eval_check. Qed.

Definition ex_func_ret_word_mismatch_2 : string := "
  struct my_struct {
    1 value
  }

  fun 1 f () {
    return my_struct <value = 1>;
  }
".
Example parse_func_ret_word_mismatch_2 :
  check_success (parse_pancake ex_func_ret_word_mismatch_2) = true.
Proof. eval_check. Qed.
Example static_func_ret_word_mismatch_2 :
  check_static_failure (static_check_pancake (parse_pancake ex_func_ret_word_mismatch_2)) = true.
Proof. eval_check. Qed.
Example warns_func_ret_word_mismatch_2 :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_func_ret_word_mismatch_2)) = true.
Proof. eval_check. Qed.

Definition ex_func_ret_rstruct_match : string := "
  fun {1} f () {
    return <1>;
  }
".
Example parse_func_ret_rstruct_match :
  check_success (parse_pancake ex_func_ret_rstruct_match) = true.
Proof. eval_check. Qed.
Example static_func_ret_rstruct_match :
  check_static_success (static_check_pancake (parse_pancake ex_func_ret_rstruct_match)) = true.
Proof. eval_check. Qed.
Example warns_func_ret_rstruct_match :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_func_ret_rstruct_match)) = true.
Proof. eval_check. Qed.

Definition ex_func_ret_rstruct_mismatch_1 : string := "
  fun {1} f () {
    return 1;
  }
".
Example parse_func_ret_rstruct_mismatch_1 :
  check_success (parse_pancake ex_func_ret_rstruct_mismatch_1) = true.
Proof. eval_check. Qed.
Example static_func_ret_rstruct_mismatch_1 :
  check_static_failure (static_check_pancake (parse_pancake ex_func_ret_rstruct_mismatch_1)) = true.
Proof. eval_check. Qed.
Example warns_func_ret_rstruct_mismatch_1 :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_func_ret_rstruct_mismatch_1)) = true.
Proof. eval_check. Qed.

Definition ex_func_ret_rstruct_mismatch_2 : string := "
  fun {1} f () {
    return <1, 1>;
  }
".
Example parse_func_ret_rstruct_mismatch_2 :
  check_success (parse_pancake ex_func_ret_rstruct_mismatch_2) = true.
Proof. eval_check. Qed.
Example static_func_ret_rstruct_mismatch_2 :
  check_static_failure (static_check_pancake (parse_pancake ex_func_ret_rstruct_mismatch_2)) = true.
Proof. eval_check. Qed.
Example warns_func_ret_rstruct_mismatch_2 :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_func_ret_rstruct_mismatch_2)) = true.
Proof. eval_check. Qed.

Definition ex_func_ret_rstruct_mismatch_3 : string := "
  struct my_struct {
    1 value
  }

  fun {1} f () {
    return my_struct <value = 1>;
  }
".
Example parse_func_ret_rstruct_mismatch_3 :
  check_success (parse_pancake ex_func_ret_rstruct_mismatch_3) = true.
Proof. eval_check. Qed.
Example static_func_ret_rstruct_mismatch_3 :
  check_static_failure (static_check_pancake (parse_pancake ex_func_ret_rstruct_mismatch_3)) = true.
Proof. eval_check. Qed.
Example warns_func_ret_rstruct_mismatch_3 :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_func_ret_rstruct_mismatch_3)) = true.
Proof. eval_check. Qed.

Definition ex_func_ret_nstruct_match : string := "
  struct my_struct {
    1 value
  }

  fun my_struct f () {
    return my_struct <value = 1>;
  }
".
Example parse_func_ret_nstruct_match :
  check_success (parse_pancake ex_func_ret_nstruct_match) = true.
Proof. eval_check. Qed.
Example static_func_ret_nstruct_match :
  check_static_success (static_check_pancake (parse_pancake ex_func_ret_nstruct_match)) = true.
Proof. eval_check. Qed.
Example warns_func_ret_nstruct_match :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_func_ret_nstruct_match)) = true.
Proof. eval_check. Qed.

Definition ex_func_ret_nstruct_mismatch_1 : string := "
  struct my_struct {
    1 value
  }

  fun my_struct f () {
    return 1;
  }
".
Example parse_func_ret_nstruct_mismatch_1 :
  check_success (parse_pancake ex_func_ret_nstruct_mismatch_1) = true.
Proof. eval_check. Qed.
Example static_func_ret_nstruct_mismatch_1 :
  check_static_failure (static_check_pancake (parse_pancake ex_func_ret_nstruct_mismatch_1)) = true.
Proof. eval_check. Qed.
Example warns_func_ret_nstruct_mismatch_1 :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_func_ret_nstruct_mismatch_1)) = true.
Proof. eval_check. Qed.

Definition ex_func_ret_nstruct_mismatch_2 : string := "
  struct my_struct {
    1 value
  }

  fun my_struct f () {
    return <1>;
  }
".
Example parse_func_ret_nstruct_mismatch_2 :
  check_success (parse_pancake ex_func_ret_nstruct_mismatch_2) = true.
Proof. eval_check. Qed.
Example static_func_ret_nstruct_mismatch_2 :
  check_static_failure (static_check_pancake (parse_pancake ex_func_ret_nstruct_mismatch_2)) = true.
Proof. eval_check. Qed.
Example warns_func_ret_nstruct_mismatch_2 :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_func_ret_nstruct_mismatch_2)) = true.
Proof. eval_check. Qed.

Definition ex_func_ret_nstruct_mismatch_3 : string := "
  struct my_struct {
    1 value
  }

  struct My_Struct {
    1 value
  }

  fun my_struct f () {
    return My_Struct <value = 1>;
  }
".
Example parse_func_ret_nstruct_mismatch_3 :
  check_success (parse_pancake ex_func_ret_nstruct_mismatch_3) = true.
Proof. eval_check. Qed.
Example static_func_ret_nstruct_mismatch_3 :
  check_static_failure (static_check_pancake (parse_pancake ex_func_ret_nstruct_mismatch_3)) = true.
Proof. eval_check. Qed.
Example warns_func_ret_nstruct_mismatch_3 :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_func_ret_nstruct_mismatch_3)) = true.
Proof. eval_check. Qed.

(* Error: Mismatched struct fields *)

Definition ex_field_val_word_match : string := "
  struct my_struct {
    1 x,
    1 y
  }

  var my_struct s = my_struct <x = 1, y = 1>;
".
Example parse_field_val_word_match : check_success (parse_pancake ex_field_val_word_match) = true.
Proof. eval_check. Qed.
Example static_field_val_word_match :
  check_static_success (static_check_pancake (parse_pancake ex_field_val_word_match)) = true.
Proof. eval_check. Qed.
Example warns_field_val_word_match :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_field_val_word_match)) = true.
Proof. eval_check. Qed.

Definition ex_field_val_word_mismatch_1 : string := "
  struct my_struct {
    1 x,
    1 y
  }

  var my_struct s = my_struct <x = 1, y = <1> >;
".

(* Note: This example uses whitespace to get around the nested struct/shift operator parsing issue *)
Example parse_field_val_word_mismatch_1 :
  check_success (parse_pancake ex_field_val_word_mismatch_1) = true.
Proof. eval_check. Qed.
Example static_field_val_word_mismatch_1 :
  check_static_failure (static_check_pancake (parse_pancake ex_field_val_word_mismatch_1)) = true.
Proof. eval_check. Qed.
Example warns_field_val_word_mismatch_1 :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_field_val_word_mismatch_1)) = true.
Proof. eval_check. Qed.

Definition ex_field_val_word_mismatch_2 : string := "
  struct my_struct {
    1 x,
    1 y
  }

  struct other_struct {
    1 value
  }

  var my_struct s = my_struct <x = 1, y = other_struct <value = 1> >;
".

(* Note: This example uses whitespace to get around the nested struct/shift operator parsing issue *)
Example parse_field_val_word_mismatch_2 :
  check_success (parse_pancake ex_field_val_word_mismatch_2) = true.
Proof. eval_check. Qed.
Example static_field_val_word_mismatch_2 :
  check_static_failure (static_check_pancake (parse_pancake ex_field_val_word_mismatch_2)) = true.
Proof. eval_check. Qed.
Example warns_field_val_word_mismatch_2 :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_field_val_word_mismatch_2)) = true.
Proof. eval_check. Qed.

Definition ex_field_val_rstruct_match : string := "
  struct my_struct {
    1 x,
    {1} y
  }

  var my_struct s = my_struct <x = 1, y = <1> >;
".

(* Note: This example uses whitespace to get around the nested struct/shift operator parsing issue *)
Example parse_field_val_rstruct_match :
  check_success (parse_pancake ex_field_val_rstruct_match) = true.
Proof. eval_check. Qed.
Example static_field_val_rstruct_match :
  check_static_success (static_check_pancake (parse_pancake ex_field_val_rstruct_match)) = true.
Proof. eval_check. Qed.
Example warns_field_val_rstruct_match :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_field_val_rstruct_match)) = true.
Proof. eval_check. Qed.

Definition ex_field_val_rstruct_mismatch_1 : string := "
  struct my_struct {
    1 x,
    {1} y
  }

  var my_struct s = my_struct <x = 1, y = 1>;
".
Example parse_field_val_rstruct_mismatch_1 :
  check_success (parse_pancake ex_field_val_rstruct_mismatch_1) = true.
Proof. eval_check. Qed.
Example static_field_val_rstruct_mismatch_1 :
  check_static_failure (static_check_pancake (parse_pancake ex_field_val_rstruct_mismatch_1)) = true.
Proof. eval_check. Qed.
Example warns_field_val_rstruct_mismatch_1 :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_field_val_rstruct_mismatch_1)) = true.
Proof. eval_check. Qed.

Definition ex_field_val_rstruct_mismatch_2 : string := "
  struct my_struct {
    1 x,
    {1} y
  }

  var my_struct s = my_struct <x = 1, y = <1, 1> >;
".

(* Note: This example uses whitespace to get around the nested struct/shift operator parsing issue *)
Example parse_field_val_rstruct_mismatch_2 :
  check_success (parse_pancake ex_field_val_rstruct_mismatch_2) = true.
Proof. eval_check. Qed.
Example static_field_val_rstruct_mismatch_2 :
  check_static_failure (static_check_pancake (parse_pancake ex_field_val_rstruct_mismatch_2)) = true.
Proof. eval_check. Qed.
Example warns_field_val_rstruct_mismatch_2 :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_field_val_rstruct_mismatch_2)) = true.
Proof. eval_check. Qed.

Definition ex_field_val_rstruct_mismatch_3 : string := "
  struct my_struct {
    1 x,
    {1} y
  }

  struct other_struct {
    1 value
  }

  var my_struct s = my_struct <x = 1, y = other_struct <value = 1> >;
".

(* Note: This example uses whitespace to get around the nested struct/shift operator parsing issue *)
Example parse_field_val_rstruct_mismatch_3 :
  check_success (parse_pancake ex_field_val_rstruct_mismatch_3) = true.
Proof. eval_check. Qed.
Example static_field_val_rstruct_mismatch_3 :
  check_static_failure (static_check_pancake (parse_pancake ex_field_val_rstruct_mismatch_3)) = true.
Proof. eval_check. Qed.
Example warns_field_val_rstruct_mismatch_3 :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_field_val_rstruct_mismatch_3)) = true.
Proof. eval_check. Qed.

Definition ex_field_val_nstruct_match : string := "
  struct your_struct {
    1 value
  }

  struct my_struct {
    1 x,
    your_struct y
  }

  var my_struct s = my_struct <x = 1, y = your_struct <value = 1> >;
".

(* Note: This example uses whitespace to get around the nested struct/shift operator parsing issue *)
Example parse_field_val_nstruct_match :
  check_success (parse_pancake ex_field_val_nstruct_match) = true.
Proof. eval_check. Qed.
Example static_field_val_nstruct_match :
  check_static_success (static_check_pancake (parse_pancake ex_field_val_nstruct_match)) = true.
Proof. eval_check. Qed.
Example warns_field_val_nstruct_match :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_field_val_nstruct_match)) = true.
Proof. eval_check. Qed.

Definition ex_field_val_nstruct_mismatch_1 : string := "
  struct your_struct {
    1 value
  }

  struct my_struct {
    1 x,
    your_struct y
  }

  var my_struct s = my_struct <x = 1, y = 1>;
".
Example parse_field_val_nstruct_mismatch_1 :
  check_success (parse_pancake ex_field_val_nstruct_mismatch_1) = true.
Proof. eval_check. Qed.
Example static_field_val_nstruct_mismatch_1 :
  check_static_failure (static_check_pancake (parse_pancake ex_field_val_nstruct_mismatch_1)) = true.
Proof. eval_check. Qed.
Example warns_field_val_nstruct_mismatch_1 :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_field_val_nstruct_mismatch_1)) = true.
Proof. eval_check. Qed.

Definition ex_field_val_nstruct_mismatch_2 : string := "
  struct your_struct {
    1 value
  }

  struct my_struct {
    1 x,
    your_struct y
  }

  var my_struct s = my_struct <x = 1, y = <1> >;
".

(* Note: This example uses whitespace to get around the nested struct/shift operator parsing issue *)
Example parse_field_val_nstruct_mismatch_2 :
  check_success (parse_pancake ex_field_val_nstruct_mismatch_2) = true.
Proof. eval_check. Qed.
Example static_field_val_nstruct_mismatch_2 :
  check_static_failure (static_check_pancake (parse_pancake ex_field_val_nstruct_mismatch_2)) = true.
Proof. eval_check. Qed.
Example warns_field_val_nstruct_mismatch_2 :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_field_val_nstruct_mismatch_2)) = true.
Proof. eval_check. Qed.

Definition ex_field_val_nstruct_mismatch_3 : string := "
  struct your_struct {
    1 value
  }

  struct my_struct {
    1 x,
    your_struct y
  }

  struct other_struct {
    1 value
  }

  var my_struct s = my_struct <x = 1, y = other_struct <value = 1> >;
".

(* Note: This example uses whitespace to get around the nested struct/shift operator parsing issue *)
Example parse_field_val_nstruct_mismatch_3 :
  check_success (parse_pancake ex_field_val_nstruct_mismatch_3) = true.
Proof. eval_check. Qed.
Example static_field_val_nstruct_mismatch_3 :
  check_static_failure (static_check_pancake (parse_pancake ex_field_val_nstruct_mismatch_3)) = true.
Proof. eval_check. Qed.
Example warns_field_val_nstruct_mismatch_3 :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_field_val_nstruct_mismatch_3)) = true.
Proof. eval_check. Qed.

(* Error: Incorrect number of struct field values *)

Definition ex_struct_field_missing : string := "
  struct my_struct {
    1 x,
    1 y
  }

  var my_struct s = my_struct <x = 1>;
".
Example parse_struct_field_missing : check_success (parse_pancake ex_struct_field_missing) = true.
Proof. eval_check. Qed.
Example static_struct_field_missing :
  check_static_failure (static_check_pancake (parse_pancake ex_struct_field_missing)) = true.
Proof. eval_check. Qed.
Example warns_struct_field_missing :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_struct_field_missing)) = true.
Proof. eval_check. Qed.

Definition ex_struct_field_extra : string := "
  struct my_struct {
    1 x,
    1 y
  }

  var my_struct s = my_struct <x = 1, y = 1, z = 1>;
".
Example parse_struct_field_extra : check_success (parse_pancake ex_struct_field_extra) = true.
Proof. eval_check. Qed.
Example static_struct_field_extra :
  check_static_failure (static_check_pancake (parse_pancake ex_struct_field_extra)) = true.
Proof. eval_check. Qed.
Example warns_struct_field_extra :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_struct_field_extra)) = true.
Proof. eval_check. Qed.

Definition ex_struct_field_duplicate : string := "
  struct my_struct {
    1 x,
    1 y
  }

  var my_struct s = my_struct <x = 1, y = 1, x = 1>;
".
Example parse_struct_field_duplicate :
  check_success (parse_pancake ex_struct_field_duplicate) = true.
Proof. eval_check. Qed.
Example static_struct_field_duplicate :
  check_static_failure (static_check_pancake (parse_pancake ex_struct_field_duplicate)) = true.
Proof. eval_check. Qed.
Example warns_struct_field_duplicate :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_struct_field_duplicate)) = true.
Proof. eval_check. Qed.

Definition ex_struct_field_reordered : string := "
  struct my_struct {
    1 x,
    1 y
  }

  var my_struct s = my_struct <y = 1, x = 1>;
".
Example parse_struct_field_reordered :
  check_success (parse_pancake ex_struct_field_reordered) = true.
Proof. eval_check. Qed.
Example static_struct_field_reordered :
  check_static_success (static_check_pancake (parse_pancake ex_struct_field_reordered)) = true.
Proof. eval_check. Qed.
Example warns_struct_field_reordered :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_struct_field_reordered)) = true.
Proof. eval_check. Qed.

(* Error: Mismatched source/destination for memory operations *)

Definition ex_local_lds_word_match : string := "
  fun 1 f () {
    var 1 x = lds 1 @base;
    return 1;
  }
".
Example parse_local_lds_word_match : check_success (parse_pancake ex_local_lds_word_match) = true.
Proof. eval_check. Qed.
Example static_local_lds_word_match :
  check_static_success (static_check_pancake (parse_pancake ex_local_lds_word_match)) = true.
Proof. eval_check. Qed.
Example warns_local_lds_word_match :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_local_lds_word_match)) = true.
Proof. eval_check. Qed.

Definition ex_local_lds_word_mismatch_1 : string := "
  fun 1 f () {
    var {1} x = lds 1 @base;
    return 1;
  }
".
Example parse_local_lds_word_mismatch_1 :
  check_success (parse_pancake ex_local_lds_word_mismatch_1) = true.
Proof. eval_check. Qed.
Example static_local_lds_word_mismatch_1 :
  check_static_failure (static_check_pancake (parse_pancake ex_local_lds_word_mismatch_1)) = true.
Proof. eval_check. Qed.
Example warns_local_lds_word_mismatch_1 :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_local_lds_word_mismatch_1)) = true.
Proof. eval_check. Qed.

Definition ex_local_lds_word_mismatch_2 : string := "
  struct my_struct {
    1 value
  }

  fun 1 f () {
    var my_struct x = lds 1 @base;
    return 1;
  }
".
Example parse_local_lds_word_mismatch_2 :
  check_success (parse_pancake ex_local_lds_word_mismatch_2) = true.
Proof. eval_check. Qed.
Example static_local_lds_word_mismatch_2 :
  check_static_failure (static_check_pancake (parse_pancake ex_local_lds_word_mismatch_2)) = true.
Proof. eval_check. Qed.
Example warns_local_lds_word_mismatch_2 :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_local_lds_word_mismatch_2)) = true.
Proof. eval_check. Qed.

Definition ex_local_lds_rstruct_match : string := "
  fun 1 f () {
    var {1} x = lds {1} @base;
    return 1;
  }
".
Example parse_local_lds_rstruct_match :
  check_success (parse_pancake ex_local_lds_rstruct_match) = true.
Proof. eval_check. Qed.
Example static_local_lds_rstruct_match :
  check_static_success (static_check_pancake (parse_pancake ex_local_lds_rstruct_match)) = true.
Proof. eval_check. Qed.
Example warns_local_lds_rstruct_match :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_local_lds_rstruct_match)) = true.
Proof. eval_check. Qed.

Definition ex_local_lds_rstruct_mismatch_1 : string := "
  fun 1 f () {
    var 1 x = lds {1} @base;
    return 1;
  }
".
Example parse_local_lds_rstruct_mismatch_1 :
  check_success (parse_pancake ex_local_lds_rstruct_mismatch_1) = true.
Proof. eval_check. Qed.
Example static_local_lds_rstruct_mismatch_1 :
  check_static_failure (static_check_pancake (parse_pancake ex_local_lds_rstruct_mismatch_1)) = true.
Proof. eval_check. Qed.
Example warns_local_lds_rstruct_mismatch_1 :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_local_lds_rstruct_mismatch_1)) = true.
Proof. eval_check. Qed.

Definition ex_local_lds_rstruct_mismatch_2 : string := "
  fun 1 f () {
    var 2 x = lds {1} @base;
    return 1;
  }
".
Example parse_local_lds_rstruct_mismatch_2 :
  check_success (parse_pancake ex_local_lds_rstruct_mismatch_2) = true.
Proof. eval_check. Qed.
Example static_local_lds_rstruct_mismatch_2 :
  check_static_failure (static_check_pancake (parse_pancake ex_local_lds_rstruct_mismatch_2)) = true.
Proof. eval_check. Qed.
Example warns_local_lds_rstruct_mismatch_2 :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_local_lds_rstruct_mismatch_2)) = true.
Proof. eval_check. Qed.

Definition ex_local_lds_rstruct_mismatch_3 : string := "
  struct my_struct {
    1 value
  }

  fun 1 f () {
    var my_struct x = lds {1} @base;
    return 1;
  }
".
Example parse_local_lds_rstruct_mismatch_3 :
  check_success (parse_pancake ex_local_lds_rstruct_mismatch_3) = true.
Proof. eval_check. Qed.
Example static_local_lds_rstruct_mismatch_3 :
  check_static_failure (static_check_pancake (parse_pancake ex_local_lds_rstruct_mismatch_3)) = true.
Proof. eval_check. Qed.
Example warns_local_lds_rstruct_mismatch_3 :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_local_lds_rstruct_mismatch_3)) = true.
Proof. eval_check. Qed.

Definition ex_local_lds_nstruct_match : string := "
  struct my_struct {
    1 value
  }

  fun 1 f () {
    var my_struct x = lds my_struct @base;
    return 1;
  }
".
Example parse_local_lds_nstruct_match :
  check_success (parse_pancake ex_local_lds_nstruct_match) = true.
Proof. eval_check. Qed.
Example static_local_lds_nstruct_match :
  check_static_success (static_check_pancake (parse_pancake ex_local_lds_nstruct_match)) = true.
Proof. eval_check. Qed.
Example warns_local_lds_nstruct_match :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_local_lds_nstruct_match)) = true.
Proof. eval_check. Qed.

Definition ex_local_lds_nstruct_mismatch_1 : string := "
  struct my_struct {
    1 value
  }

  fun 1 f () {
    var 1 x = lds my_struct @base;
    return 1;
  }
".
Example parse_local_lds_nstruct_mismatch_1 :
  check_success (parse_pancake ex_local_lds_nstruct_mismatch_1) = true.
Proof. eval_check. Qed.
Example static_local_lds_nstruct_mismatch_1 :
  check_static_failure (static_check_pancake (parse_pancake ex_local_lds_nstruct_mismatch_1)) = true.
Proof. eval_check. Qed.
Example warns_local_lds_nstruct_mismatch_1 :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_local_lds_nstruct_mismatch_1)) = true.
Proof. eval_check. Qed.

Definition ex_local_lds_nstruct_mismatch_2 : string := "
  struct my_struct {
    1 value
  }

  fun 1 f () {
    var {1} x = lds my_struct @base;
    return 1;
  }
".
Example parse_local_lds_nstruct_mismatch_2 :
  check_success (parse_pancake ex_local_lds_nstruct_mismatch_2) = true.
Proof. eval_check. Qed.
Example static_local_lds_nstruct_mismatch_2 :
  check_static_failure (static_check_pancake (parse_pancake ex_local_lds_nstruct_mismatch_2)) = true.
Proof. eval_check. Qed.
Example warns_local_lds_nstruct_mismatch_2 :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_local_lds_nstruct_mismatch_2)) = true.
Proof. eval_check. Qed.

Definition ex_local_lds_nstruct_mismatch_3 : string := "
  struct my_struct {
    1 value
  }

  struct My_Struct {
    1 value
  }

  fun 1 f () {
    var My_Struct x = lds my_struct @base;
    return 1;
  }
".
Example parse_local_lds_nstruct_mismatch_3 :
  check_success (parse_pancake ex_local_lds_nstruct_mismatch_3) = true.
Proof. eval_check. Qed.
Example static_local_lds_nstruct_mismatch_3 :
  check_static_failure (static_check_pancake (parse_pancake ex_local_lds_nstruct_mismatch_3)) = true.
Proof. eval_check. Qed.
Example warns_local_lds_nstruct_mismatch_3 :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_local_lds_nstruct_mismatch_3)) = true.
Proof. eval_check. Qed.

Definition ex_local_ld8_word_dest : string := "
  fun 1 f () {
    var 1 x = ld8 @base;
    return 1;
  }
".
Example parse_local_ld8_word_dest : check_success (parse_pancake ex_local_ld8_word_dest) = true.
Proof. eval_check. Qed.
Example static_local_ld8_word_dest :
  check_static_success (static_check_pancake (parse_pancake ex_local_ld8_word_dest)) = true.
Proof. eval_check. Qed.
Example warns_local_ld8_word_dest :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_local_ld8_word_dest)) = true.
Proof. eval_check. Qed.

Definition ex_local_ld8_rstruct_dest : string := "
  fun 1 f () {
    var {1} x = ld8 @base;
    return 1;
  }
".
Example parse_local_ld8_rstruct_dest :
  check_success (parse_pancake ex_local_ld8_rstruct_dest) = true.
Proof. eval_check. Qed.
Example static_local_ld8_rstruct_dest :
  check_static_failure (static_check_pancake (parse_pancake ex_local_ld8_rstruct_dest)) = true.
Proof. eval_check. Qed.
Example warns_local_ld8_rstruct_dest :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_local_ld8_rstruct_dest)) = true.
Proof. eval_check. Qed.

Definition ex_local_ld8_nstruct_dest : string := "
  struct my_struct {
    1 value
  }

  fun 1 f () {
    var my_struct x = ld8 @base;
    return 1;
  }
".
Example parse_local_ld8_nstruct_dest :
  check_success (parse_pancake ex_local_ld8_nstruct_dest) = true.
Proof. eval_check. Qed.
Example static_local_ld8_nstruct_dest :
  check_static_failure (static_check_pancake (parse_pancake ex_local_ld8_nstruct_dest)) = true.
Proof. eval_check. Qed.
Example warns_local_ld8_nstruct_dest :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_local_ld8_nstruct_dest)) = true.
Proof. eval_check. Qed.

Definition ex_shared_ldw_word_dest : string := "
  fun 1 f () {
    var 1 x = 1;
    !ldw x, 0;
    return 1;
  }
".
Example parse_shared_ldw_word_dest : check_success (parse_pancake ex_shared_ldw_word_dest) = true.
Proof. eval_check. Qed.
Example static_shared_ldw_word_dest :
  check_static_success (static_check_pancake (parse_pancake ex_shared_ldw_word_dest)) = true.
Proof. eval_check. Qed.
Example warns_shared_ldw_word_dest :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_shared_ldw_word_dest)) = true.
Proof. eval_check. Qed.

Definition ex_shared_ldw_rstruct_dest : string := "
  fun 1 f () {
    var {1} x = <1>;
    !ldw x, 0;
    return 1;
  }
".
Example parse_shared_ldw_rstruct_dest :
  check_success (parse_pancake ex_shared_ldw_rstruct_dest) = true.
Proof. eval_check. Qed.
Example static_shared_ldw_rstruct_dest :
  check_static_failure (static_check_pancake (parse_pancake ex_shared_ldw_rstruct_dest)) = true.
Proof. eval_check. Qed.
Example warns_shared_ldw_rstruct_dest :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_shared_ldw_rstruct_dest)) = true.
Proof. eval_check. Qed.

Definition ex_shared_ldw_nstruct_dest : string := "
  struct my_struct {
    1 value
  }

  fun 1 f () {
    var my_struct x = my_struct <value = 1>;
    !ldw x, 0;
    return 1;
  }
".
Example parse_shared_ldw_nstruct_dest :
  check_success (parse_pancake ex_shared_ldw_nstruct_dest) = true.
Proof. eval_check. Qed.
Example static_shared_ldw_nstruct_dest :
  check_static_failure (static_check_pancake (parse_pancake ex_shared_ldw_nstruct_dest)) = true.
Proof. eval_check. Qed.
Example warns_shared_ldw_nstruct_dest :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_shared_ldw_nstruct_dest)) = true.
Proof. eval_check. Qed.

Definition ex_shared_stw_word_src : string := "
  fun 1 f () {
    var 1 x = 1;
    !stw 0, x;
    return 1;
  }
".
Example parse_shared_stw_word_src : check_success (parse_pancake ex_shared_stw_word_src) = true.
Proof. eval_check. Qed.
Example static_shared_stw_word_src :
  check_static_success (static_check_pancake (parse_pancake ex_shared_stw_word_src)) = true.
Proof. eval_check. Qed.
Example warns_shared_stw_word_src :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_shared_stw_word_src)) = true.
Proof. eval_check. Qed.

Definition ex_shared_stw_rstruct_src : string := "
  fun 1 f () {
    var {1} x = <1>;
    !stw 0, x;
    return 1;
  }
".
Example parse_shared_stw_rstruct_src :
  check_success (parse_pancake ex_shared_stw_rstruct_src) = true.
Proof. eval_check. Qed.
Example static_shared_stw_rstruct_src :
  check_static_failure (static_check_pancake (parse_pancake ex_shared_stw_rstruct_src)) = true.
Proof. eval_check. Qed.
Example warns_shared_stw_rstruct_src :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_shared_stw_rstruct_src)) = true.
Proof. eval_check. Qed.

Definition ex_shared_stw_nstruct_src : string := "
  struct my_struct {
    1 value
  }

  fun 1 f () {
    var my_struct x = my_struct <value = 1>;
    !stw 0, x;
    return 1;
  }
".
Example parse_shared_stw_nstruct_src :
  check_success (parse_pancake ex_shared_stw_nstruct_src) = true.
Proof. eval_check. Qed.
Example static_shared_stw_nstruct_src :
  check_static_failure (static_check_pancake (parse_pancake ex_shared_stw_nstruct_src)) = true.
Proof. eval_check. Qed.
Example warns_shared_stw_nstruct_src :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_shared_stw_nstruct_src)) = true.
Proof. eval_check. Qed.

(* Error: Non-word main function return declarations *)

Definition ex_main_rstruct_ret : string := "
  fun {1} main () {
    return <1>;
  }
".
Example parse_main_rstruct_ret : check_success (parse_pancake ex_main_rstruct_ret) = true.
Proof. eval_check. Qed.
Example static_main_rstruct_ret :
  check_static_failure (static_check_pancake (parse_pancake ex_main_rstruct_ret)) = true.
Proof. eval_check. Qed.
Example warns_main_rstruct_ret :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_main_rstruct_ret)) = true.
Proof. eval_check. Qed.

Definition ex_main_nstruct_ret : string := "
  struct my_struct {
    1 value
  }

  fun my_struct main () {
    return my_struct <value = 1>;
  }
".
Example parse_main_nstruct_ret : check_success (parse_pancake ex_main_nstruct_ret) = true.
Proof. eval_check. Qed.
Example static_main_nstruct_ret :
  check_static_failure (static_check_pancake (parse_pancake ex_main_nstruct_ret)) = true.
Proof. eval_check. Qed.
Example warns_main_nstruct_ret :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_main_nstruct_ret)) = true.
Proof. eval_check. Qed.

(* Error: Non-word FFI arguments *)

Definition ex_ffi_rstruct_lit_arg : string := "
  fun 1 f () {
    @g(1, 2, 3, <4>);
    return 1;
  }
".
Example parse_ffi_rstruct_lit_arg : check_success (parse_pancake ex_ffi_rstruct_lit_arg) = true.
Proof. eval_check. Qed.
Example static_ffi_rstruct_lit_arg :
  check_static_failure (static_check_pancake (parse_pancake ex_ffi_rstruct_lit_arg)) = true.
Proof. eval_check. Qed.
Example warns_ffi_rstruct_lit_arg :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_ffi_rstruct_lit_arg)) = true.
Proof. eval_check. Qed.

Definition ex_ffi_rstruct_var_arg : string := "
  fun 1 f () {
    var {1} x = <0>;
    @g(1, x, 3, 4);
    return 1;
  }
".
Example parse_ffi_rstruct_var_arg : check_success (parse_pancake ex_ffi_rstruct_var_arg) = true.
Proof. eval_check. Qed.
Example static_ffi_rstruct_var_arg :
  check_static_failure (static_check_pancake (parse_pancake ex_ffi_rstruct_var_arg)) = true.
Proof. eval_check. Qed.
Example warns_ffi_rstruct_var_arg :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_ffi_rstruct_var_arg)) = true.
Proof. eval_check. Qed.

Definition ex_ffi_nstruct_lit_arg : string := "
  struct my_struct {
    1 value
  }

  fun 1 f () {
    @g(1, 2, 3, my_struct <value = 4>);
    return 1;
  }
".
Example parse_ffi_nstruct_lit_arg : check_success (parse_pancake ex_ffi_nstruct_lit_arg) = true.
Proof. eval_check. Qed.
Example static_ffi_nstruct_lit_arg :
  check_static_failure (static_check_pancake (parse_pancake ex_ffi_nstruct_lit_arg)) = true.
Proof. eval_check. Qed.
Example warns_ffi_nstruct_lit_arg :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_ffi_nstruct_lit_arg)) = true.
Proof. eval_check. Qed.

Definition ex_ffi_nstruct_var_arg : string := "
  struct my_struct {
    1 value
  }

  fun 1 f () {
    var my_struct x = my_struct <value = 0>;
    @g(1, x, 3, 4);
    return 1;
  }
".
Example parse_ffi_nstruct_var_arg : check_success (parse_pancake ex_ffi_nstruct_var_arg) = true.
Proof. eval_check. Qed.
Example static_ffi_nstruct_var_arg :
  check_static_failure (static_check_pancake (parse_pancake ex_ffi_rstruct_var_arg)) = true.
Proof. eval_check. Qed.
Example warns_ffi_nstruct_var_arg :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_ffi_nstruct_var_arg)) = true.
Proof. eval_check. Qed.

(* Error: Non-word exported argument declarations *)

Definition ex_export_rstruct_arg : string := "
  export fun 1 f ({1} a) {
    return 1;
  }
".
Example parse_export_rstruct_arg : check_success (parse_pancake ex_export_rstruct_arg) = true.
Proof. eval_check. Qed.
Example static_export_rstruct_arg :
  check_static_failure (static_check_pancake (parse_pancake ex_export_rstruct_arg)) = true.
Proof. eval_check. Qed.
Example warns_export_rstruct_arg :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_export_rstruct_arg)) = true.
Proof. eval_check. Qed.

Definition ex_export_nstruct_arg : string := "
  struct my_struct {
    1 value
  }

  export fun 1 f (my_struct a) {
    return 1;
  }
".
Example parse_export_nstruct_arg : check_success (parse_pancake ex_export_nstruct_arg) = true.
Proof. eval_check. Qed.
Example static_export_nstruct_arg :
  check_static_failure (static_check_pancake (parse_pancake ex_export_nstruct_arg)) = true.
Proof. eval_check. Qed.
Example warns_export_nstruct_arg :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_export_nstruct_arg)) = true.
Proof. eval_check. Qed.

(* Error: Non-word exported return declarations *)

Definition ex_export_rstruct_ret : string := "
  export fun {1} f () {
    return <1>;
  }
".
Example parse_export_rstruct_ret : check_success (parse_pancake ex_export_rstruct_ret) = true.
Proof. eval_check. Qed.
Example static_export_rstruct_ret :
  check_static_failure (static_check_pancake (parse_pancake ex_export_rstruct_ret)) = true.
Proof. eval_check. Qed.
Example warns_export_rstruct_ret :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_export_rstruct_ret)) = true.
Proof. eval_check. Qed.

Definition ex_export_nstruct_ret : string := "
  struct my_struct {
    1 value
  }

  export fun my_struct f () {
    return my_struct <value = 1>;
  }
".
Example parse_export_nstruct_ret : check_success (parse_pancake ex_export_nstruct_ret) = true.
Proof. eval_check. Qed.
Example static_export_nstruct_ret :
  check_static_failure (static_check_pancake (parse_pancake ex_export_nstruct_ret)) = true.
Proof. eval_check. Qed.
Example warns_export_nstruct_ret :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_export_nstruct_ret)) = true.
Proof. eval_check. Qed.

(* Error: Non-word addresses for memory operations *)

Definition ex_local_load_rstruct_addr : string := "
  fun 1 f () {
    var 1 x = lds 1 <1>;
    return 1;
  }
".
Example parse_local_load_rstruct_addr :
  check_success (parse_pancake ex_local_load_rstruct_addr) = true.
Proof. eval_check. Qed.
Example static_local_load_rstruct_addr :
  check_static_failure (static_check_pancake (parse_pancake ex_local_load_rstruct_addr)) = true.
Proof. eval_check. Qed.
Example warns_local_load_rstruct_addr :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_local_load_rstruct_addr)) = true.
Proof. eval_check. Qed.

Definition ex_local_load_nstruct_addr : string := "
  struct my_struct {
    1 value
  }

  fun 1 f () {
    var 1 x = lds 1 my_struct <value = 1>;
    return 1;
  }
".
Example parse_local_load_nstruct_addr :
  check_success (parse_pancake ex_local_load_nstruct_addr) = true.
Proof. eval_check. Qed.
Example static_local_load_nstruct_addr :
  check_static_failure (static_check_pancake (parse_pancake ex_local_load_nstruct_addr)) = true.
Proof. eval_check. Qed.
Example warns_local_load_nstruct_addr :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_local_load_nstruct_addr)) = true.
Proof. eval_check. Qed.

Definition ex_local_store_rstruct_addr : string := "
  fun 1 f () {
    var 1 x = 1;
    st <1>, x;
    return 1;
  }
".
Example parse_local_store_rstruct_addr :
  check_success (parse_pancake ex_local_store_rstruct_addr) = true.
Proof. eval_check. Qed.
Example static_local_store_rstruct_addr :
  check_static_failure (static_check_pancake (parse_pancake ex_local_store_rstruct_addr)) = true.
Proof. eval_check. Qed.
Example warns_local_store_rstruct_addr :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_local_store_rstruct_addr)) = true.
Proof. eval_check. Qed.

Definition ex_local_store_nstruct_addr : string := "
  struct my_struct {
    1 value
  }

  fun 1 f () {
    var 1 x = 1;
    st my_struct <value = 1>, x;
    return 1;
  }
".
Example parse_local_store_nstruct_addr :
  check_success (parse_pancake ex_local_store_nstruct_addr) = true.
Proof. eval_check. Qed.
Example static_local_store_nstruct_addr :
  check_static_failure (static_check_pancake (parse_pancake ex_local_store_nstruct_addr)) = true.
Proof. eval_check. Qed.
Example warns_local_store_nstruct_addr :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_local_store_nstruct_addr)) = true.
Proof. eval_check. Qed.

Definition ex_shared_load_rstruct_addr : string := "
  fun 1 f () {
    var 1 x = 1;
    !ldw x, <1>;
    return 1;
  }
".
Example parse_shared_load_rstruct_addr :
  check_success (parse_pancake ex_shared_load_rstruct_addr) = true.
Proof. eval_check. Qed.
Example static_shared_load_rstruct_addr :
  check_static_failure (static_check_pancake (parse_pancake ex_shared_load_rstruct_addr)) = true.
Proof. eval_check. Qed.
Example warns_shared_load_rstruct_addr :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_shared_load_rstruct_addr)) = true.
Proof. eval_check. Qed.

Definition ex_shared_load_nstruct_addr : string := "
  struct my_struct {
    1 value
  }

  fun 1 f () {
    var 1 x = 1;
    !ldw x, my_struct <value = 1>;
    return 1;
  }
".
Example parse_shared_load_nstruct_addr :
  check_success (parse_pancake ex_shared_load_nstruct_addr) = true.
Proof. eval_check. Qed.
Example static_shared_load_nstruct_addr :
  check_static_failure (static_check_pancake (parse_pancake ex_shared_load_nstruct_addr)) = true.
Proof. eval_check. Qed.
Example warns_shared_load_nstruct_addr :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_shared_load_nstruct_addr)) = true.
Proof. eval_check. Qed.

Definition ex_shared_store_rstruct_addr : string := "
  fun 1 f () {
    var 1 x = 1;
    !stw <1>, x;
    return 1;
  }
".
Example parse_shared_store_rstruct_addr :
  check_success (parse_pancake ex_shared_store_rstruct_addr) = true.
Proof. eval_check. Qed.
Example static_shared_store_rstruct_addr :
  check_static_failure (static_check_pancake (parse_pancake ex_shared_store_rstruct_addr)) = true.
Proof. eval_check. Qed.
Example warns_shared_store_rstruct_addr :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_shared_store_rstruct_addr)) = true.
Proof. eval_check. Qed.

Definition ex_shared_store_nstruct_addr : string := "
  struct my_struct {
    1 value
  }

  fun 1 f () {
    var 1 x = 1;
    !stw my_struct <value = 1>, x;
    return 1;
  }
".
Example parse_shared_store_nstruct_addr :
  check_success (parse_pancake ex_shared_store_nstruct_addr) = true.
Proof. eval_check. Qed.
Example static_shared_store_nstruct_addr :
  check_static_failure (static_check_pancake (parse_pancake ex_shared_store_nstruct_addr)) = true.
Proof. eval_check. Qed.
Example warns_shared_store_nstruct_addr :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_shared_store_nstruct_addr)) = true.
Proof. eval_check. Qed.

(* Error: Non-word/mismatched operator operands *)

Definition ex_add_one_rstruct_operand : string := "
  fun 1 f () {
    return 1 + <2>;
  }
".
Example parse_add_one_rstruct_operand :
  check_success (parse_pancake ex_add_one_rstruct_operand) = true.
Proof. eval_check. Qed.
Example static_add_one_rstruct_operand :
  check_static_failure (static_check_pancake (parse_pancake ex_add_one_rstruct_operand)) = true.
Proof. eval_check. Qed.
Example warns_add_one_rstruct_operand :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_add_one_rstruct_operand)) = true.
Proof. eval_check. Qed.

Definition ex_add_all_rstruct_operands : string := "
  fun 1 f () {
    return <1> + <2, 3>;
  }
".
Example parse_add_all_rstruct_operands :
  check_success (parse_pancake ex_add_all_rstruct_operands) = true.
Proof. eval_check. Qed.
Example static_add_all_rstruct_operands :
  check_static_failure (static_check_pancake (parse_pancake ex_add_all_rstruct_operands)) = true.
Proof. eval_check. Qed.
Example warns_add_all_rstruct_operands :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_add_all_rstruct_operands)) = true.
Proof. eval_check. Qed.

Definition ex_add_one_nstruct_operand : string := "
  struct my_struct {
    1 value
  }

  fun 1 f () {
    return 1 + my_struct <value = 2>;
  }
".
Example parse_add_one_nstruct_operand :
  check_success (parse_pancake ex_add_one_nstruct_operand) = true.
Proof. eval_check. Qed.
Example static_add_one_nstruct_operand :
  check_static_failure (static_check_pancake (parse_pancake ex_add_one_nstruct_operand)) = true.
Proof. eval_check. Qed.
Example warns_add_one_nstruct_operand :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_add_one_nstruct_operand)) = true.
Proof. eval_check. Qed.

Definition ex_add_all_nstruct_operands : string := "
  struct my_struct {
    1 value
  }

  struct My_Struct {
    1 value
  }

  fun 1 f () {
    return my_struct <value = 1> + My_Struct <value = 3>;
  }
".
Example parse_add_all_nstruct_operands :
  check_success (parse_pancake ex_add_all_nstruct_operands) = true.
Proof. eval_check. Qed.
Example static_add_all_nstruct_operands :
  check_static_failure (static_check_pancake (parse_pancake ex_add_all_nstruct_operands)) = true.
Proof. eval_check. Qed.
Example warns_add_all_nstruct_operands :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_add_all_nstruct_operands)) = true.
Proof. eval_check. Qed.

Definition ex_add_both_struct_operands : string := "
  struct my_struct {
    1 value
  }

  fun 1 f () {
    return my_struct <value = 1> + <2, 3>;
  }
".
Example parse_add_both_struct_operands :
  check_success (parse_pancake ex_add_both_struct_operands) = true.
Proof. eval_check. Qed.
Example static_add_both_struct_operands :
  check_static_failure (static_check_pancake (parse_pancake ex_add_both_struct_operands)) = true.
Proof. eval_check. Qed.
Example warns_add_both_struct_operands :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_add_both_struct_operands)) = true.
Proof. eval_check. Qed.

Definition ex_mult_one_rstruct_operand : string := "
  fun 1 f () {
    return 1 * <2>;
  }
".
Example parse_mult_one_rstruct_operand :
  check_success (parse_pancake ex_mult_one_rstruct_operand) = true.
Proof. eval_check. Qed.
Example static_mult_one_rstruct_operand :
  check_static_failure (static_check_pancake (parse_pancake ex_mult_one_rstruct_operand)) = true.
Proof. eval_check. Qed.
Example warns_mult_one_rstruct_operand :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_mult_one_rstruct_operand)) = true.
Proof. eval_check. Qed.

Definition ex_mult_all_rstruct_operands : string := "
  fun 1 f () {
    return <1> * <2, 3>;
  }
".
Example parse_mult_all_rstruct_operands :
  check_success (parse_pancake ex_mult_all_rstruct_operands) = true.
Proof. eval_check. Qed.
Example static_mult_all_rstruct_operands :
  check_static_failure (static_check_pancake (parse_pancake ex_mult_all_rstruct_operands)) = true.
Proof. eval_check. Qed.
Example warns_mult_all_rstruct_operands :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_mult_all_rstruct_operands)) = true.
Proof. eval_check. Qed.

Definition ex_mult_one_nstruct_operand : string := "
  struct my_struct {
    1 value
  }

  fun 1 f () {
    return 1 * my_struct <value = 2>;
  }
".
Example parse_mult_one_nstruct_operand :
  check_success (parse_pancake ex_mult_one_nstruct_operand) = true.
Proof. eval_check. Qed.
Example static_mult_one_nstruct_operand :
  check_static_failure (static_check_pancake (parse_pancake ex_mult_one_nstruct_operand)) = true.
Proof. eval_check. Qed.
Example warns_mult_one_nstruct_operand :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_mult_one_nstruct_operand)) = true.
Proof. eval_check. Qed.

Definition ex_mult_all_nstruct_operands : string := "
  struct my_struct {
    1 value
  }

  struct My_Struct {
    1 value
  }

  fun 1 f () {
    return my_struct <value = 1> * My_Struct <value = 3>;
  }
".
Example parse_mult_all_nstruct_operands :
  check_success (parse_pancake ex_mult_all_nstruct_operands) = true.
Proof. eval_check. Qed.
Example static_mult_all_nstruct_operands :
  check_static_failure (static_check_pancake (parse_pancake ex_mult_all_nstruct_operands)) = true.
Proof. eval_check. Qed.
Example warns_mult_all_nstruct_operands :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_mult_all_nstruct_operands)) = true.
Proof. eval_check. Qed.

Definition ex_mult_both_struct_operands : string := "
  struct my_struct {
    1 value
  }

  fun 1 f () {
    return my_struct <value = 1> * <2, 3>;
  }
".
Example parse_mult_both_struct_operands :
  check_success (parse_pancake ex_mult_both_struct_operands) = true.
Proof. eval_check. Qed.
Example static_mult_both_struct_operands :
  check_static_failure (static_check_pancake (parse_pancake ex_mult_both_struct_operands)) = true.
Proof. eval_check. Qed.
Example warns_mult_both_struct_operands :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_mult_both_struct_operands)) = true.
Proof. eval_check. Qed.

Definition ex_shift_rstruct_operand : string := "
  fun 1 f () {
    return <1> << 2;
  }
".
Example parse_shift_rstruct_operand : check_success (parse_pancake ex_shift_rstruct_operand) = true.
Proof. eval_check. Qed.
Example static_shift_rstruct_operand :
  check_static_failure (static_check_pancake (parse_pancake ex_shift_rstruct_operand)) = true.
Proof. eval_check. Qed.
Example warns_shift_rstruct_operand :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_shift_rstruct_operand)) = true.
Proof. eval_check. Qed.

Definition ex_shift_nstruct_operand : string := "
  struct my_struct {
    1 value
  }

  fun 1 f () {
    return my_struct <value = 1> << 2;
  }
".
Example parse_shift_nstruct_operand : check_success (parse_pancake ex_shift_nstruct_operand) = true.
Proof. eval_check. Qed.
Example static_shift_nstruct_operand :
  check_static_failure (static_check_pancake (parse_pancake ex_shift_nstruct_operand)) = true.
Proof. eval_check. Qed.
Example warns_shift_nstruct_operand :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_shift_nstruct_operand)) = true.
Proof. eval_check. Qed.

Definition ex_cmp_word_rstruct_operands : string := "
  fun 1 f () {
    return 0 == <1>;
  }
".
Example parse_cmp_word_rstruct_operands :
  check_success (parse_pancake ex_cmp_word_rstruct_operands) = true.
Proof. eval_check. Qed.
Example static_cmp_word_rstruct_operands :
  check_static_failure (static_check_pancake (parse_pancake ex_cmp_word_rstruct_operands)) = true.
Proof. eval_check. Qed.
Example warns_cmp_word_rstruct_operands :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_cmp_word_rstruct_operands)) = true.
Proof. eval_check. Qed.

Definition ex_cmp_word_nstruct_operands : string := "
  struct my_struct {
    1 value
  }

  fun 1 f () {
    return 0 == my_struct <value = 1>;
  }
".
Example parse_cmp_word_nstruct_operands :
  check_success (parse_pancake ex_cmp_word_nstruct_operands) = true.
Proof. eval_check. Qed.
Example static_cmp_word_nstruct_operands :
  check_static_failure (static_check_pancake (parse_pancake ex_cmp_word_nstruct_operands)) = true.
Proof. eval_check. Qed.
Example warns_cmp_word_nstruct_operands :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_cmp_word_nstruct_operands)) = true.
Proof. eval_check. Qed.

Definition ex_cmp_rstruct_nstruct_operands : string := "
  struct my_struct {
    1 value
  }

  fun 1 f () {
    return <1> == my_struct <value = 1>;
  }
".
Example parse_cmp_rstruct_nstruct_operands :
  check_success (parse_pancake ex_cmp_rstruct_nstruct_operands) = true.
Proof. eval_check. Qed.
Example static_cmp_rstruct_nstruct_operands :
  check_static_failure (static_check_pancake (parse_pancake ex_cmp_rstruct_nstruct_operands)) = true.
Proof. eval_check. Qed.
Example warns_cmp_rstruct_nstruct_operands :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_cmp_rstruct_nstruct_operands)) = true.
Proof. eval_check. Qed.

Definition ex_cmp_diff_rstructs_operands : string := "
  fun 1 f () {
    return <1> == <2, 3>;
  }
".
Example parse_cmp_diff_rstructs_operands :
  check_success (parse_pancake ex_cmp_diff_rstructs_operands) = true.
Proof. eval_check. Qed.
Example static_cmp_diff_rstructs_operands :
  check_static_failure (static_check_pancake (parse_pancake ex_cmp_diff_rstructs_operands)) = true.
Proof. eval_check. Qed.
Example warns_cmp_diff_rstructs_operands :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_cmp_diff_rstructs_operands)) = true.
Proof. eval_check. Qed.

Definition ex_cmp_diff_nstructs_operands : string := "
  struct my_struct {
    1 value
  }

  struct My_Struct {
    1 value
  }

  fun 1 f () {
    return my_struct <value = 1> == My_Struct <value = 1>;
  }
".
Example parse_cmp_diff_nstructs_operands :
  check_success (parse_pancake ex_cmp_diff_nstructs_operands) = true.
Proof. eval_check. Qed.
Example static_cmp_diff_nstructs_operands :
  check_static_failure (static_check_pancake (parse_pancake ex_cmp_diff_nstructs_operands)) = true.
Proof. eval_check. Qed.
Example warns_cmp_diff_nstructs_operands :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_cmp_diff_nstructs_operands)) = true.
Proof. eval_check. Qed.

(* Error: Non-word condition expressions *)

Definition ex_if_cond_rstruct : string := "
  fun 1 f () {
    if <1> {
      skip;
    }
    return 1;
  }
".
Example parse_if_cond_rstruct : check_success (parse_pancake ex_if_cond_rstruct) = true.
Proof. eval_check. Qed.
Example static_if_cond_rstruct :
  check_static_failure (static_check_pancake (parse_pancake ex_if_cond_rstruct)) = true.
Proof. eval_check. Qed.
Example warns_if_cond_rstruct :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_if_cond_rstruct)) = true.
Proof. eval_check. Qed.

Definition ex_if_cond_nstruct : string := "
  struct my_struct {
    1 value
  }

  fun 1 f () {
    if my_struct <value = 1> {
      skip;
    }
    return 1;
  }
".
Example parse_if_cond_nstruct : check_success (parse_pancake ex_if_cond_nstruct) = true.
Proof. eval_check. Qed.
Example static_if_cond_nstruct :
  check_static_failure (static_check_pancake (parse_pancake ex_if_cond_nstruct)) = true.
Proof. eval_check. Qed.
Example warns_if_cond_nstruct :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_if_cond_nstruct)) = true.
Proof. eval_check. Qed.

Definition ex_while_cond_rstruct : string := "
  fun 1 f () {
    while <1> {
      skip;
    }
    return 1;
  }
".
Example parse_while_cond_rstruct : check_success (parse_pancake ex_while_cond_rstruct) = true.
Proof. eval_check. Qed.
Example static_while_cond_rstruct :
  check_static_failure (static_check_pancake (parse_pancake ex_while_cond_rstruct)) = true.
Proof. eval_check. Qed.
Example warns_while_cond_rstruct :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_while_cond_rstruct)) = true.
Proof. eval_check. Qed.

Definition ex_while_cond_nstruct : string := "
  struct my_struct {
    1 value
  }

  fun 1 f () {
    while my_struct <value = 1> {
      skip;
    }
    return 1;
  }
".
Example parse_while_cond_nstruct : check_success (parse_pancake ex_while_cond_nstruct) = true.
Proof. eval_check. Qed.
Example static_while_cond_nstruct :
  check_static_failure (static_check_pancake (parse_pancake ex_while_cond_nstruct)) = true.
Proof. eval_check. Qed.
Example warns_while_cond_nstruct :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_while_cond_nstruct)) = true.
Proof. eval_check. Qed.

(* Error: Invalid field index *)

Definition ex_valid_rstruct_lit_index : string := "
  fun 1 f () {
    var 1 x = <0>.0;
    return 1;
  }
".
Example parse_valid_rstruct_lit_index :
  check_success (parse_pancake ex_valid_rstruct_lit_index) = true.
Proof. eval_check. Qed.
Example static_valid_rstruct_lit_index :
  check_static_success (static_check_pancake (parse_pancake ex_valid_rstruct_lit_index)) = true.
Proof. eval_check. Qed.
Example warns_valid_rstruct_lit_index :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_valid_rstruct_lit_index)) = true.
Proof. eval_check. Qed.

Definition ex_valid_rstruct_var_index : string := "
  fun 1 f () {
    var {1} x = <0>;
    var 1 y = x.0;
    return 1;
  }
".
Example parse_valid_rstruct_var_index :
  check_success (parse_pancake ex_valid_rstruct_var_index) = true.
Proof. eval_check. Qed.
Example static_valid_rstruct_var_index :
  check_static_success (static_check_pancake (parse_pancake ex_valid_rstruct_var_index)) = true.
Proof. eval_check. Qed.
Example warns_valid_rstruct_var_index :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_valid_rstruct_var_index)) = true.
Proof. eval_check. Qed.

Definition ex_invalid_rstruct_lit_index : string := "
  fun 1 f () {
    var 1 x = <0>.5;
    return 1;
  }
".
Example parse_invalid_rstruct_lit_index :
  check_success (parse_pancake ex_invalid_rstruct_lit_index) = true.
Proof. eval_check. Qed.
Example static_invalid_rstruct_lit_index :
  check_static_failure (static_check_pancake (parse_pancake ex_invalid_rstruct_lit_index)) = true.
Proof. eval_check. Qed.
Example warns_invalid_rstruct_lit_index :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_invalid_rstruct_lit_index)) = true.
Proof. eval_check. Qed.

Definition ex_invalid_rstruct_var_index : string := "
  fun 1 f () {
    var {1} x = <0>;
    var 1 y = x.5;
    return 1;
  }
".
Example parse_invalid_rstruct_var_index :
  check_success (parse_pancake ex_invalid_rstruct_var_index) = true.
Proof. eval_check. Qed.
Example static_invalid_rstruct_var_index :
  check_static_failure (static_check_pancake (parse_pancake ex_invalid_rstruct_var_index)) = true.
Proof. eval_check. Qed.
Example warns_invalid_rstruct_var_index :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_invalid_rstruct_var_index)) = true.
Proof. eval_check. Qed.

Definition ex_invalid_word_lit_index : string := "
  fun 1 f () {
    var 1 x = 0.5;
    return 1;
  }
".
Example parse_invalid_word_lit_index :
  check_success (parse_pancake ex_invalid_word_lit_index) = true.
Proof. eval_check. Qed.
Example static_invalid_word_lit_index :
  check_static_failure (static_check_pancake (parse_pancake ex_invalid_word_lit_index)) = true.
Proof. eval_check. Qed.
Example warns_invalid_word_lit_index :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_invalid_word_lit_index)) = true.
Proof. eval_check. Qed.

Definition ex_invalid_word_var_index : string := "
  fun 1 f () {
    var 1 x = 0;
    var 1 y = x.5;
    return 1;
  }
".
Example parse_invalid_word_var_index :
  check_success (parse_pancake ex_invalid_word_var_index) = true.
Proof. eval_check. Qed.
Example static_invalid_word_var_index :
  check_static_failure (static_check_pancake (parse_pancake ex_invalid_word_var_index)) = true.
Proof. eval_check. Qed.
Example warns_invalid_word_var_index :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_invalid_word_var_index)) = true.
Proof. eval_check. Qed.

Definition ex_invalid_nstruct_lit_index : string := "
  struct my_struct {
    1 value0,
    1 value1,
    1 value2,
    1 value3,
    1 value4,
    1 value5
  }

  fun 1 f () {
    var my_struct x = my_struct <
      value0 = 1,
      value1 = 1,
      value2 = 1,
      value3 = 1,
      value4 = 1,
      value5 = 1
    >.5;
    return 1;
  }
".
Example parse_invalid_nstruct_lit_index :
  check_success (parse_pancake ex_invalid_nstruct_lit_index) = true.
Proof. eval_check. Qed.
Example static_invalid_nstruct_lit_index :
  check_static_failure (static_check_pancake (parse_pancake ex_invalid_nstruct_lit_index)) = true.
Proof. eval_check. Qed.
Example warns_invalid_nstruct_lit_index :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_invalid_nstruct_lit_index)) = true.
Proof. eval_check. Qed.

Definition ex_invalid_nstruct_var_index : string := "
  struct my_struct {
    1 value0,
    1 value1,
    1 value2,
    1 value3,
    1 value4,
    1 value5
  }

  fun 1 f () {
    var my_struct x = my_struct <
      value0 = 1,
      value1 = 1,
      value2 = 1,
      value3 = 1,
      value4 = 1,
      value5 = 1
    >;
    var 1 y = x.5;
    return 1;
  }
".
Example parse_invalid_nstruct_var_index :
  check_success (parse_pancake ex_invalid_nstruct_var_index) = true.
Proof. eval_check. Qed.
Example static_invalid_nstruct_var_index :
  check_static_failure (static_check_pancake (parse_pancake ex_invalid_nstruct_var_index)) = true.
Proof. eval_check. Qed.
Example warns_invalid_nstruct_var_index :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_invalid_nstruct_var_index)) = true.
Proof. eval_check. Qed.

(* Error: Invalid field name *)

Definition ex_valid_nstruct_lit_field : string := "
  struct my_struct {
    1 value
  }

  fun 1 f () {
    var 1 x = my_struct <value = 0>.value;
    return 1;
  }
".
Example parse_valid_nstruct_lit_field :
  check_success (parse_pancake ex_valid_nstruct_lit_field) = true.
Proof. eval_check. Qed.
Example static_valid_nstruct_lit_field :
  check_static_success (static_check_pancake (parse_pancake ex_valid_nstruct_lit_field)) = true.
Proof. eval_check. Qed.
Example warns_valid_nstruct_lit_field :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_valid_nstruct_lit_field)) = true.
Proof. eval_check. Qed.

Definition ex_valid_nstruct_var_field : string := "
  struct my_struct {
    1 value
  }

  fun 1 f () {
    var my_struct x = my_struct <value = 0>;
    var 1 y = x.value;
    return 1;
  }
".
Example parse_valid_nstruct_var_field :
  check_success (parse_pancake ex_valid_nstruct_var_field) = true.
Proof. eval_check. Qed.
Example static_valid_nstruct_var_field :
  check_static_success (static_check_pancake (parse_pancake ex_valid_nstruct_var_field)) = true.
Proof. eval_check. Qed.
Example warns_valid_nstruct_var_field :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_valid_nstruct_var_field)) = true.
Proof. eval_check. Qed.

Definition ex_invalid_rstruct_lit_field : string := "
  struct my_struct {
    1 value
  }

  fun 1 f () {
    var 1 x = <0>.value;
    return 1;
  }
".
Example parse_invalid_rstruct_lit_field :
  check_success (parse_pancake ex_invalid_rstruct_lit_field) = true.
Proof. eval_check. Qed.
Example static_invalid_rstruct_lit_field :
  check_static_failure (static_check_pancake (parse_pancake ex_invalid_rstruct_lit_field)) = true.
Proof. eval_check. Qed.
Example warns_invalid_rstruct_lit_field :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_invalid_rstruct_lit_field)) = true.
Proof. eval_check. Qed.

Definition ex_invalid_rstruct_var_field : string := "
  struct my_struct {
    1 value
  }

  fun 1 f () {
    var {1} x = <0>;
    var 1 y = x.value;
    return 1;
  }
".
Example parse_invalid_rstruct_var_field :
  check_success (parse_pancake ex_invalid_rstruct_var_field) = true.
Proof. eval_check. Qed.
Example static_invalid_rstruct_var_field :
  check_static_failure (static_check_pancake (parse_pancake ex_invalid_rstruct_var_field)) = true.
Proof. eval_check. Qed.
Example warns_invalid_rstruct_var_field :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_invalid_rstruct_var_field)) = true.
Proof. eval_check. Qed.

Definition ex_invalid_word_lit_field : string := "
  struct my_struct {
    1 value
  }

  fun 1 f () {
    var 1 x = 0.value;
    return 1;
  }
".
Example parse_invalid_word_lit_field :
  check_success (parse_pancake ex_invalid_word_lit_field) = true.
Proof. eval_check. Qed.
Example static_invalid_word_lit_field :
  check_static_failure (static_check_pancake (parse_pancake ex_invalid_word_lit_field)) = true.
Proof. eval_check. Qed.
Example warns_invalid_word_lit_field :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_invalid_word_lit_field)) = true.
Proof. eval_check. Qed.

Definition ex_invalid_word_var_field : string := "
  struct my_struct {
    1 value
  }

  fun 1 f () {
    var 1 x = 0;
    var 1 y = x.value;
    return 1;
  }
".
Example parse_invalid_word_var_field :
  check_success (parse_pancake ex_invalid_word_var_field) = true.
Proof. eval_check. Qed.
Example static_invalid_word_var_field :
  check_static_failure (static_check_pancake (parse_pancake ex_invalid_word_var_field)) = true.
Proof. eval_check. Qed.
Example warns_invalid_word_var_field :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_invalid_word_var_field)) = true.
Proof. eval_check. Qed.

Definition ex_invalid_nstruct_lit_field : string := "
  struct my_struct {
    1 value
  }

  struct your_struct {
    1 Value
  }

  fun 1 f () {
    var my_struct x = my_struct <value = 1>.Value;
    return 1;
  }
".
Example parse_invalid_nstruct_lit_field :
  check_success (parse_pancake ex_invalid_nstruct_lit_field) = true.
Proof. eval_check. Qed.
Example static_invalid_nstruct_lit_field :
  check_static_failure (static_check_pancake (parse_pancake ex_invalid_nstruct_lit_field)) = true.
Proof. eval_check. Qed.
Example warns_invalid_nstruct_lit_field :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_invalid_nstruct_lit_field)) = true.
Proof. eval_check. Qed.

Definition ex_invalid_nstruct_var_field : string := "
  struct my_struct {
    1 value
  }

  struct your_struct {
    1 Value
  }

  fun 1 f () {
    var my_struct x = my_struct <value = 1>;
    var 1 y = x.Value;
    return 1;
  }
".
Example parse_invalid_nstruct_var_field :
  check_success (parse_pancake ex_invalid_nstruct_var_field) = true.
Proof. eval_check. Qed.
Example static_invalid_nstruct_var_field :
  check_static_failure (static_check_pancake (parse_pancake ex_invalid_nstruct_var_field)) = true.
Proof. eval_check. Qed.
Example warns_invalid_nstruct_var_field :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_invalid_nstruct_var_field)) = true.
Proof. eval_check. Qed.

(* Error: Returned shape size >32 words
return size (all in one, split across multiple) *)

Definition ex_big_rstruct_var : string := "
  fun 1 f () {
    var 33 x = <0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0>;
    return 1;
  }
".
Example parse_big_rstruct_var : check_success (parse_pancake ex_big_rstruct_var) = true.
Proof. eval_check. Qed.
Example static_big_rstruct_var :
  check_static_success (static_check_pancake (parse_pancake ex_big_rstruct_var)) = true.
Proof. eval_check. Qed.
Example warns_big_rstruct_var :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_big_rstruct_var)) = true.
Proof. eval_check. Qed.

Definition ex_big_nstruct_var : string := "
  struct my_struct {
    33 value
  }

  fun 1 f () {
    var my_struct x = my_struct <value = <0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0> >;
    return 1;
  }
".

(* Note: This example uses whitespace to get around the nested struct/shift operator parsing issue *)
Example parse_big_nstruct_var : check_success (parse_pancake ex_big_nstruct_var) = true.
Proof. eval_check. Qed.
Example static_big_nstruct_var :
  check_static_success (static_check_pancake (parse_pancake ex_big_nstruct_var)) = true.
Proof. eval_check. Qed.
Example warns_big_nstruct_var :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_big_nstruct_var)) = true.
Proof. eval_check. Qed.

Definition ex_big_nstruct_split_var : string := "
  struct my_struct {
    11 x,
    22 y
  }

  fun 1 f () {
    var my_struct x = my_struct <x = <0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0>, y = <0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0> >;
    return 1;
  }
".

(* Note: This example uses whitespace to get around the nested struct/shift operator parsing issue *)
Example parse_big_nstruct_split_var : check_success (parse_pancake ex_big_nstruct_split_var) = true.
Proof. eval_check. Qed.
Example static_big_nstruct_split_var :
  check_static_success (static_check_pancake (parse_pancake ex_big_nstruct_split_var)) = true.
Proof. eval_check. Qed.
Example warns_big_nstruct_split_var :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_big_nstruct_split_var)) = true.
Proof. eval_check. Qed.

Definition ex_big_rstruct_func_ret : string := "
  fun 33 f () {
    return <0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0>;
  }
".
Example parse_big_rstruct_func_ret : check_success (parse_pancake ex_big_rstruct_func_ret) = true.
Proof. eval_check. Qed.
Example static_big_rstruct_func_ret :
  check_static_failure (static_check_pancake (parse_pancake ex_big_rstruct_func_ret)) = true.
Proof. eval_check. Qed.
Example warns_big_rstruct_func_ret :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_big_rstruct_func_ret)) = true.
Proof. eval_check. Qed.

Definition ex_big_nstruct_func_ret : string := "
  struct my_struct {
    33 value
  }

  fun my_struct f () {
    return my_struct <value = <0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0> >;
  }
".

(* Note: This example uses whitespace to get around the nested struct/shift operator parsing issue *)
Example parse_big_nstruct_func_ret : check_success (parse_pancake ex_big_nstruct_func_ret) = true.
Proof. eval_check. Qed.
Example static_big_nstruct_func_ret :
  check_static_failure (static_check_pancake (parse_pancake ex_big_nstruct_func_ret)) = true.
Proof. eval_check. Qed.
Example warns_big_nstruct_func_ret :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_big_nstruct_func_ret)) = true.
Proof. eval_check. Qed.

Definition ex_big_nstruct_split_func_ret : string := "
  struct my_struct {
    11 x,
    22 y
  }

  fun my_struct f () {
    return my_struct <x = <0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0>, y = <0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0> >;
  }
".

(* Note: This example uses whitespace to get around the nested struct/shift operator parsing issue *)
Example parse_big_nstruct_split_func_ret :
  check_success (parse_pancake ex_big_nstruct_split_func_ret) = true.
Proof. eval_check. Qed.
Example static_big_nstruct_split_func_ret :
  check_static_failure (static_check_pancake (parse_pancake ex_big_nstruct_split_func_ret)) = true.
Proof. eval_check. Qed.
Example warns_big_nstruct_split_func_ret :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_big_nstruct_split_func_ret)) = true.
Proof. eval_check. Qed.

(* Misc: Default shape behaviour *)

Definition ex_default_all_good : string := "
  struct my_struct {
    value
  }
  var n = 1;
  fun foo(a) {
    var x = 0;
    var my_struct y = my_struct <value = 2>;
    return n + a + x;
  }
".
Example parse_default_all_good : check_success (parse_pancake ex_default_all_good) = true.
Proof. eval_check. Qed.
Example static_default_all_good :
  check_static_success (static_check_pancake (parse_pancake ex_default_all_good)) = true.
Proof. eval_check. Qed.
Example warns_default_all_good :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_default_all_good)) = true.
Proof. eval_check. Qed.

Definition ex_default_bad_rstruct_local_decl : string := "
  struct my_struct {
    value
  }
  var n = 1;
  fun foo(a) {
    var x = <0>;
    var my_struct y = my_struct <value = 2>;
    return n + a + x;
  }
".
Example parse_default_bad_rstruct_local_decl :
  check_success (parse_pancake ex_default_bad_rstruct_local_decl) = true.
Proof. eval_check. Qed.
Example static_default_bad_rstruct_local_decl :
  check_static_failure (static_check_pancake (parse_pancake ex_default_bad_rstruct_local_decl)) = true.
Proof. eval_check. Qed.
Example warns_default_bad_rstruct_local_decl :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_default_bad_rstruct_local_decl)) = true.
Proof. eval_check. Qed.

Definition ex_default_bad_rstruct_global_decl : string := "
  struct my_struct {
    value
  }
  var n = <1>;
  fun foo(a) {
    var x = 0;
    var my_struct y = my_struct <value = 2>;
    return n + a + x;
  }
".
Example parse_default_bad_rstruct_global_decl :
  check_success (parse_pancake ex_default_bad_rstruct_global_decl) = true.
Proof. eval_check. Qed.
Example static_default_bad_rstruct_global_decl :
  check_static_failure (static_check_pancake (parse_pancake ex_default_bad_rstruct_global_decl)) = true.
Proof. eval_check. Qed.
Example warns_default_bad_rstruct_global_decl :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_default_bad_rstruct_global_decl)) = true.
Proof. eval_check. Qed.

Definition ex_default_bad_rstruct_local_deccall : string := "
  struct my_struct {
    value
  }
  var n = 1;
  fun foo(a) {
    var x = bar();
    var my_struct y = my_struct <value = 2>;
    return n + a + x;
  }
  fun {1} bar() {
    return <0>;
  }
".
Example parse_default_bad_rstruct_local_deccall :
  check_success (parse_pancake ex_default_bad_rstruct_local_deccall) = true.
Proof. eval_check. Qed.
Example static_default_bad_rstruct_local_deccall :
  check_static_failure (static_check_pancake (parse_pancake ex_default_bad_rstruct_local_deccall)) = true.
Proof. eval_check. Qed.
Example warns_default_bad_rstruct_local_deccall :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_default_bad_rstruct_local_deccall)) = true.
Proof. eval_check. Qed.

Definition ex_default_bad_rstruct_local_assign : string := "
  struct my_struct {
    value
  }
  var n = 1;
  fun foo(a) {
    var x = 0;
    x = <1>;
    var my_struct y = my_struct <value = 2>;
    return n + a + x;
  }
".
Example parse_default_bad_rstruct_local_assign :
  check_success (parse_pancake ex_default_bad_rstruct_local_assign) = true.
Proof. eval_check. Qed.
Example static_default_bad_rstruct_local_assign :
  check_static_failure (static_check_pancake (parse_pancake ex_default_bad_rstruct_local_assign)) = true.
Proof. eval_check. Qed.
Example warns_default_bad_rstruct_local_assign :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_default_bad_rstruct_local_assign)) = true.
Proof. eval_check. Qed.

Definition ex_default_bad_rstruct_global_assign : string := "
  struct my_struct {
    value
  }
  var n = 1;
  fun foo(a) {
    var x = 0;
    n = <1>;
    var my_struct y = my_struct <value = 2>;
    return n + a + x;
  }
".
Example parse_default_bad_rstruct_global_assign :
  check_success (parse_pancake ex_default_bad_rstruct_global_assign) = true.
Proof. eval_check. Qed.
Example static_default_bad_rstruct_global_assign :
  check_static_failure (static_check_pancake (parse_pancake ex_default_bad_rstruct_global_assign)) = true.
Proof. eval_check. Qed.
Example warns_default_bad_rstruct_global_assign :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_default_bad_rstruct_global_assign)) = true.
Proof. eval_check. Qed.

Definition ex_default_bad_rstruct_local_assigncall : string := "
  struct my_struct {
    value
  }
  var n = 1;
  fun foo(a) {
    var x = 0;
    x = bar();
    var my_struct y = my_struct <value = 2>;
    return n + a + x;
  }
  fun {1} bar() {
    return <0>;
  }
".
Example parse_default_bad_rstruct_local_assigncall :
  check_success (parse_pancake ex_default_bad_rstruct_local_assigncall) = true.
Proof. eval_check. Qed.
Example static_default_bad_rstruct_local_assigncall :
  check_static_failure (static_check_pancake (parse_pancake ex_default_bad_rstruct_local_assigncall)) = true.
Proof. eval_check. Qed.
Example warns_default_bad_rstruct_local_assigncall :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_default_bad_rstruct_local_assigncall)) = true.
Proof. eval_check. Qed.

Definition ex_default_bad_rstruct_arg : string := "
  struct my_struct {
    value
  }
  var n = 1;
  fun foo(a) {
    var x = foo(<0>);
    var my_struct y = my_struct <value = 2>;
    return n + a + x;
  }
".
Example parse_default_bad_rstruct_arg :
  check_success (parse_pancake ex_default_bad_rstruct_arg) = true.
Proof. eval_check. Qed.
Example static_default_bad_rstruct_arg :
  check_static_failure (static_check_pancake (parse_pancake ex_default_bad_rstruct_arg)) = true.
Proof. eval_check. Qed.
Example warns_default_bad_rstruct_arg :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_default_bad_rstruct_arg)) = true.
Proof. eval_check. Qed.

Definition ex_default_bad_rstruct_return : string := "
  struct my_struct {
    value
  }
  var n = 1;
  fun foo(a) {
    var x = 0;
    var my_struct y = my_struct <value = 2>;
    return <n + a + x>;
  }
".
Example parse_default_bad_rstruct_return :
  check_success (parse_pancake ex_default_bad_rstruct_return) = true.
Proof. eval_check. Qed.
Example static_default_bad_rstruct_return :
  check_static_failure (static_check_pancake (parse_pancake ex_default_bad_rstruct_return)) = true.
Proof. eval_check. Qed.
Example warns_default_bad_rstruct_return :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_default_bad_rstruct_return)) = true.
Proof. eval_check. Qed.

Definition ex_default_bad_rstruct_field : string := "
  struct my_struct {
    value
  }
  var n = 1;
  fun foo(a) {
    var x = 0;
    var my_struct y = my_struct <value = <2> >;
    return n + a + x;
  }
".
Example parse_default_bad_rstruct_field :
  check_success (parse_pancake ex_default_bad_rstruct_field) = true.
Proof. eval_check. Qed.
Example static_default_bad_rstruct_field :
  check_static_failure (static_check_pancake (parse_pancake ex_default_bad_rstruct_field)) = true.
Proof. eval_check. Qed.
Example warns_default_bad_rstruct_field :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_default_bad_rstruct_field)) = true.
Proof. eval_check. Qed.

Definition ex_default_bad_nstruct_local_decl : string := "
  struct my_struct {
    value
  }
  var n = 1;
  fun foo(a) {
    var x = my_struct <value = 0>;
    var my_struct y = my_struct <value = 2>;
    return n + a + x;
  }
".
Example parse_default_bad_nstruct_local_decl :
  check_success (parse_pancake ex_default_bad_nstruct_local_decl) = true.
Proof. eval_check. Qed.
Example static_default_bad_nstruct_local_decl :
  check_static_failure (static_check_pancake (parse_pancake ex_default_bad_nstruct_local_decl)) = true.
Proof. eval_check. Qed.
Example warns_default_bad_nstruct_local_decl :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_default_bad_nstruct_local_decl)) = true.
Proof. eval_check. Qed.

Definition ex_default_bad_nstruct_global_decl : string := "
  struct my_struct {
    value
  }
  var n = my_struct <value = 1>;
  fun foo(a) {
    var x = 0;
    var my_struct y = my_struct <value = 2>;
    return n + a + x;
  }
".
Example parse_default_bad_nstruct_global_decl :
  check_success (parse_pancake ex_default_bad_nstruct_global_decl) = true.
Proof. eval_check. Qed.
Example static_default_bad_nstruct_global_decl :
  check_static_failure (static_check_pancake (parse_pancake ex_default_bad_nstruct_global_decl)) = true.
Proof. eval_check. Qed.
Example warns_default_bad_nstruct_global_decl :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_default_bad_nstruct_global_decl)) = true.
Proof. eval_check. Qed.

Definition ex_default_bad_nstruct_local_deccall : string := "
  struct my_struct {
    value
  }
  var n = 1;
  fun foo(a) {
    var x = bar();
    var my_struct y = my_struct <value = 2>;
    return n + a + x;
  }
  fun my_struct bar() {
    return my_struct <value = 0>;
  }
".
Example parse_default_bad_nstruct_local_deccall :
  check_success (parse_pancake ex_default_bad_nstruct_local_deccall) = true.
Proof. eval_check. Qed.
Example static_default_bad_nstruct_local_deccall :
  check_static_failure (static_check_pancake (parse_pancake ex_default_bad_nstruct_local_deccall)) = true.
Proof. eval_check. Qed.
Example warns_default_bad_nstruct_local_deccall :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_default_bad_nstruct_local_deccall)) = true.
Proof. eval_check. Qed.

Definition ex_default_bad_nstruct_local_assign : string := "
  struct my_struct {
    value
  }
  var n = 1;
  fun foo(a) {
    var x = 0;
    x = my_struct <value = 1>;
    var my_struct y = my_struct <value = 2>;
    return n + a + x;
  }
".
Example parse_default_bad_nstruct_local_assign :
  check_success (parse_pancake ex_default_bad_nstruct_local_assign) = true.
Proof. eval_check. Qed.
Example static_default_bad_nstruct_local_assign :
  check_static_failure (static_check_pancake (parse_pancake ex_default_bad_nstruct_local_assign)) = true.
Proof. eval_check. Qed.
Example warns_default_bad_nstruct_local_assign :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_default_bad_nstruct_local_assign)) = true.
Proof. eval_check. Qed.

Definition ex_default_bad_nstruct_global_assign : string := "
  struct my_struct {
    value
  }
  var n = 1;
  fun foo(a) {
    var x = 0;
    n = my_struct <value = 1>;
    var my_struct y = my_struct <value = 2>;
    return n + a + x;
  }
".
Example parse_default_bad_nstruct_global_assign :
  check_success (parse_pancake ex_default_bad_nstruct_global_assign) = true.
Proof. eval_check. Qed.
Example static_default_bad_nstruct_global_assign :
  check_static_failure (static_check_pancake (parse_pancake ex_default_bad_nstruct_global_assign)) = true.
Proof. eval_check. Qed.
Example warns_default_bad_nstruct_global_assign :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_default_bad_nstruct_global_assign)) = true.
Proof. eval_check. Qed.

Definition ex_default_bad_nstruct_local_assigncall : string := "
  struct my_struct {
    value
  }
  var n = 1;
  fun foo(a) {
    var x = 0;
    x = bar();
    var my_struct y = my_struct <value = 2>;
    return n + a + x;
  }
  fun my_struct bar() {
    return my_struct <value = 0>;
  }
".
Example parse_default_bad_nstruct_local_assigncall :
  check_success (parse_pancake ex_default_bad_nstruct_local_assigncall) = true.
Proof. eval_check. Qed.
Example static_default_bad_nstruct_local_assigncall :
  check_static_failure (static_check_pancake (parse_pancake ex_default_bad_nstruct_local_assigncall)) = true.
Proof. eval_check. Qed.
Example warns_default_bad_nstruct_local_assigncall :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_default_bad_nstruct_local_assigncall)) = true.
Proof. eval_check. Qed.

Definition ex_default_bad_nstruct_arg : string := "
  struct my_struct {
    value
  }
  var n = 1;
  fun foo(a) {
    var x = foo(my_struct <value = 0>);
    var my_struct y = my_struct <value = 2>;
    return n + a + x;
  }
".
Example parse_default_bad_nstruct_arg :
  check_success (parse_pancake ex_default_bad_nstruct_arg) = true.
Proof. eval_check. Qed.
Example static_default_bad_nstruct_arg :
  check_static_failure (static_check_pancake (parse_pancake ex_default_bad_nstruct_arg)) = true.
Proof. eval_check. Qed.
Example warns_default_bad_nstruct_arg :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_default_bad_nstruct_arg)) = true.
Proof. eval_check. Qed.

Definition ex_default_bad_nstruct_return : string := "
  struct my_struct {
    value
  }
  var n = 1;
  fun foo(a) {
    var x = 0;
    var my_struct y = my_struct <value = 2>;
    return my_struct <value = n + a + x>;
  }
".
Example parse_default_bad_nstruct_return :
  check_success (parse_pancake ex_default_bad_nstruct_return) = true.
Proof. eval_check. Qed.
Example static_default_bad_nstruct_return :
  check_static_failure (static_check_pancake (parse_pancake ex_default_bad_nstruct_return)) = true.
Proof. eval_check. Qed.
Example warns_default_bad_nstruct_return :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_default_bad_nstruct_return)) = true.
Proof. eval_check. Qed.

Definition ex_default_bad_nstruct_field : string := "
  struct my_struct {
    value
  }
  var n = 1;
  fun foo(a) {
    var x = 0;
    var my_struct y = my_struct <value = my_struct <value = 2> >;
    return n + a + x;
  }
".
Example parse_default_bad_nstruct_field :
  check_success (parse_pancake ex_default_bad_nstruct_field) = true.
Proof. eval_check. Qed.
Example static_default_bad_nstruct_field :
  check_static_failure (static_check_pancake (parse_pancake ex_default_bad_nstruct_field)) = true.
Proof. eval_check. Qed.
Example warns_default_bad_nstruct_field :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_default_bad_nstruct_field)) = true.
Proof. eval_check. Qed.

(* Primitive checks *)

(* __add_with_carry__ checks *)

(* Success: Declaration and assignment forms with correct shape and arity *)

Definition ex_addcarry_ok : string := "
  fun {1,1} f () {
    var 1 a = 1;
    var 1 b = 2;
    var 1 c = 0;
    var {1,1} r = __add_with_carry__(a, b, c);
    r = __add_with_carry__(a, b, c);
    return r;
  }
".
Example parse_addcarry_ok : check_success (parse_pancake ex_addcarry_ok) = true.
Proof. eval_check. Qed.
Example static_addcarry_ok :
  check_static_success (static_check_pancake (parse_pancake ex_addcarry_ok)) = true.
Proof. eval_check. Qed.
Example warns_addcarry_ok :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_addcarry_ok)) = true.
Proof. eval_check. Qed.

(* Error: Mismatched destination shape *)

Definition ex_addcarry_bad_shape_dec : string := "
  fun 1 f () {
    var 1 a = 1;
    var 1 b = 2;
    var 1 c = 0;
    var 1 r = __add_with_carry__(a, b, c);
    return r;
  }
".
Example parse_addcarry_bad_shape_dec :
  check_success (parse_pancake ex_addcarry_bad_shape_dec) = true.
Proof. eval_check. Qed.
Example static_addcarry_bad_shape_dec :
  check_static_failure (static_check_pancake (parse_pancake ex_addcarry_bad_shape_dec)) = true.
Proof. eval_check. Qed.
Example warns_addcarry_bad_shape_dec :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_addcarry_bad_shape_dec)) = true.
Proof. eval_check. Qed.

Definition ex_addcarry_bad_shape_assign : string := "
  fun 1 f () {
    var 1 a = 1;
    var 1 b = 2;
    var 1 c = 0;
    var 1 r = 0;
    r = __add_with_carry__(a, b, c);
    return r;
  }
".
Example parse_addcarry_bad_shape_assign :
  check_success (parse_pancake ex_addcarry_bad_shape_assign) = true.
Proof. eval_check. Qed.
Example static_addcarry_bad_shape_assign :
  check_static_failure (static_check_pancake (parse_pancake ex_addcarry_bad_shape_assign)) = true.
Proof. eval_check. Qed.
Example warns_addcarry_bad_shape_assign :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_addcarry_bad_shape_assign)) = true.
Proof. eval_check. Qed.

Definition ex_addcarry_bad_nstruct_dec : string := "
  struct my_struct {
    1 first,
    1 second
  }

  fun my_struct f () {
    var 1 a = 1;
    var 1 b = 2;
    var 1 c = 0;
    var my_struct r = __add_with_carry__(a, b, c);
    return r;
  }
".
Example parse_addcarry_bad_nstruct_dec :
  check_success (parse_pancake ex_addcarry_bad_nstruct_dec) = true.
Proof. eval_check. Qed.
Example static_addcarry_bad_nstruct_dec :
  check_static_failure (static_check_pancake (parse_pancake ex_addcarry_bad_nstruct_dec)) = true.
Proof. eval_check. Qed.
Example warns_addcarry_bad_nstruct_dec :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_addcarry_bad_nstruct_dec)) = true.
Proof. eval_check. Qed.

Definition ex_addcarry_bad_nstruct_assign : string := "
  struct my_struct {
    1 first,
    1 second
  }

  fun my_struct f () {
    var 1 a = 1;
    var 1 b = 2;
    var 1 c = 0;
    var my_struct r = my_struct <first = 0, second = 0>;
    r = __add_with_carry__(a, b, c);
    return r;
  }
".
Example parse_addcarry_bad_nstruct_assign :
  check_success (parse_pancake ex_addcarry_bad_nstruct_assign) = true.
Proof. eval_check. Qed.
Example static_addcarry_bad_nstruct_assign :
  check_static_failure (static_check_pancake (parse_pancake ex_addcarry_bad_nstruct_assign)) = true.
Proof. eval_check. Qed.
Example warns_addcarry_bad_nstruct_assign :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_addcarry_bad_nstruct_assign)) = true.
Proof. eval_check. Qed.

(* Error: Incorrect number of arguments *)

Definition ex_addcarry_arity_low : string := "
  fun {1,1} f () {
    var 1 a = 1;
    var 1 b = 2;
    var {1,1} r = __add_with_carry__(a, b);
    return r;
  }
".
Example parse_addcarry_arity_low : check_success (parse_pancake ex_addcarry_arity_low) = true.
Proof. eval_check. Qed.
Example static_addcarry_arity_low :
  check_static_failure (static_check_pancake (parse_pancake ex_addcarry_arity_low)) = true.
Proof. eval_check. Qed.
Example warns_addcarry_arity_low :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_addcarry_arity_low)) = true.
Proof. eval_check. Qed.

Definition ex_addcarry_arity_high : string := "
  fun {1,1} f () {
    var 1 a = 1;
    var 1 b = 2;
    var 1 c = 0;
    var 1 d = 0;
    var {1,1} r = __add_with_carry__(a, b, c, d);
    return r;
  }
".
Example parse_addcarry_arity_high : check_success (parse_pancake ex_addcarry_arity_high) = true.
Proof. eval_check. Qed.
Example static_addcarry_arity_high :
  check_static_failure (static_check_pancake (parse_pancake ex_addcarry_arity_high)) = true.
Proof. eval_check. Qed.
Example warns_addcarry_arity_high :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_addcarry_arity_high)) = true.
Proof. eval_check. Qed.

(* Error: Unsupported position *)

Definition ex_addcarry_standalone : string := "
  fun 1 f () {
    var 1 a = 1;
    var 1 b = 2;
    var 1 c = 0;
    __add_with_carry__(a, b, c);
    return 0;
  }
".
Example parse_addcarry_standalone : check_failure (parse_pancake ex_addcarry_standalone) = true.
Proof. eval_check. Qed.

Definition ex_addcarry_tail : string := "
  fun {1,1} f () {
    var 1 a = 1;
    var 1 b = 2;
    var 1 c = 0;
    return __add_with_carry__(a, b, c);
  }
".
Example parse_addcarry_tail : check_failure (parse_pancake ex_addcarry_tail) = true.
Proof. eval_check. Qed.

(* Error: Assignment to global value *)

Definition ex_addcarry_global_dest : string := "
  var {1,1} n = <0, 0>;
  fun 1 f () {
    var 1 a = 1;
    var 1 b = 2;
    var 1 c = 0;
    n = __add_with_carry__(a, b, c);
    return 0;
  }
".
Example parse_addcarry_global_dest : check_success (parse_pancake ex_addcarry_global_dest) = true.
Proof. eval_check. Qed.
Example static_addcarry_global_dest :
  check_static_failure (static_check_pancake (parse_pancake ex_addcarry_global_dest)) = true.
Proof. eval_check. Qed.
Example warns_addcarry_global_dest :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_addcarry_global_dest)) = true.
Proof. eval_check. Qed.

(* Error: Mismatched operands *)

Definition ex_addcarry_first_rstruct_operand : string := "
  fun {1,1} f () {
    var 1 b = 2;
    var 1 c = 0;
    var {1,1} r = __add_with_carry__(<1>, b, c);
    return r;
  }
".
Example parse_addcarry_first_rstruct_operand :
  check_success (parse_pancake ex_addcarry_first_rstruct_operand) = true.
Proof. eval_check. Qed.
Example static_addcarry_first_rstruct_operand :
  check_static_failure (static_check_pancake (parse_pancake ex_addcarry_first_rstruct_operand)) = true.
Proof. eval_check. Qed.
Example warns_addcarry_first_rstruct_operand :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_addcarry_first_rstruct_operand)) = true.
Proof. eval_check. Qed.

Definition ex_addcarry_middle_rstruct_operand : string := "
  fun {1,1} f () {
    var 1 a = 1;
    var 1 c = 0;
    var {1,1} r = __add_with_carry__(a, <2>, c);
    return r;
  }
".
Example parse_addcarry_middle_rstruct_operand :
  check_success (parse_pancake ex_addcarry_middle_rstruct_operand) = true.
Proof. eval_check. Qed.
Example static_addcarry_middle_rstruct_operand :
  check_static_failure (static_check_pancake (parse_pancake ex_addcarry_middle_rstruct_operand)) = true.
Proof. eval_check. Qed.
Example warns_addcarry_middle_rstruct_operand :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_addcarry_middle_rstruct_operand)) = true.
Proof. eval_check. Qed.

Definition ex_addcarry_nstruct_operand : string := "
  struct my_struct {
    1 value
  }

  fun {1,1} f () {
    var 1 b = 2;
    var 1 c = 0;
    var {1,1} r = __add_with_carry__(my_struct <value = 1>, b, c);
    return r;
  }
".
Example parse_addcarry_nstruct_operand :
  check_success (parse_pancake ex_addcarry_nstruct_operand) = true.
Proof. eval_check. Qed.
Example static_addcarry_nstruct_operand :
  check_static_failure (static_check_pancake (parse_pancake ex_addcarry_nstruct_operand)) = true.
Proof. eval_check. Qed.
Example warns_addcarry_nstruct_operand :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_addcarry_nstruct_operand)) = true.
Proof. eval_check. Qed.

Definition ex_not_field : string := "
  fun 1 f(2 x) {
    return !x.0;
  }
".
Example parse_not_field : check_success (parse_pancake ex_not_field) = true.
Proof. eval_check. Qed.
Example static_not_field :
  check_static_success (static_check_pancake (parse_pancake ex_not_field)) = true.
Proof. eval_check. Qed.
Example warns_not_field :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_not_field)) = true.
Proof. eval_check. Qed.

(* Error: shape mismatch in exception *)

Definition ex_exception_shape_mismatch : string := "
  exception Err : {1,1};

  fun 1 f () {
    throw Err 1;
  }
".
Example parse_exception_shape_mismatch :
  check_success (parse_pancake ex_exception_shape_mismatch) = true.
Proof. eval_check. Qed.
Example static_exception_shape_mismatch :
  check_static_failure (static_check_pancake (parse_pancake ex_exception_shape_mismatch)) = true.
Proof. eval_check. Qed.
Example warns_exception_shape_mismatch :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_exception_shape_mismatch)) = true.
Proof. eval_check. Qed.

Definition ex_exception_shape_mismatch2 : string := "
  exception Err : {1,1};

  fun 1 f () {
    var 1 x = 0;
    try f()
    catch Err => x {
      x = x + 1;
    }
    return 0;
  }
".
Example parse_exception_shape_mismatch2 :
  check_success (parse_pancake ex_exception_shape_mismatch2) = true.
Proof. eval_check. Qed.
Example static_exception_shape_mismatch2 :
  check_static_failure (static_check_pancake (parse_pancake ex_exception_shape_mismatch2)) = true.
Proof. eval_check. Qed.
Example warns_exception_shape_mismatch2 :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_exception_shape_mismatch2)) = true.
Proof. eval_check. Qed.

Definition ex_undeclared_exception : string := "
  fun 1 f () {
    throw Err 1;
  }
".
Example parse_undeclared_exception : check_success (parse_pancake ex_undeclared_exception) = true.
Proof. eval_check. Qed.
Example static_undeclared_exception :
  check_static_failure (static_check_pancake (parse_pancake ex_undeclared_exception)) = true.
Proof. eval_check. Qed.
Example warns_undeclared_exception :
  check_static_no_warnings (static_check_pancake (parse_pancake ex_undeclared_exception)) = true.
Proof. eval_check. Qed.
