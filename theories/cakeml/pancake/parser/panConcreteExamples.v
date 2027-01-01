(** * Pancake [panConcreteExamples]: concrete syntax examples

    Port of [cakeml/pancake/parser/panConcreteExamplesScript.sml].  The HOL
    script contains no HOL declarations: its examples are ML values, checked
    by [EVAL] while the theory is built.  Here an example program is a
    string and each check is an [Example] proved by computation; the names
    and program texts are HOL's.  Nothing here carries a tag.

    - HOL leaves the word size a type variable; here it is 64.
    - HOL's second [treeEx8] (the AST; the first is the parse tree) is
      [treeEx8'].
    - HOL evaluates [struct_arguments] without checking the result; here it
      is checked to parse.
    - [annots] and [has_annot] are the single check [has_annot]. *)

From Galette Require Import Base.
From Galette.HOL.src.list.src Require Import list.
From Galette.HOL.src.coretypes Require Import pair.
From Galette.HOL.src.string Require Import string.
From Galette.cakeml.basis.pure Require Import mlstring.
From Galette.HOL.examples.formal_languages.context_free Require Import location.
From Galette.cakeml.pancake Require Import panLang.
From Galette.cakeml.pancake.parser Require Import panLexer panPEG panPtreeConversion.
Open Scope N_scope.
Open Scope hol_string_scope.

(** ** Reading and checking the examples *)

(** HOL's ML function [quote_to_strings]: the non-blank lines, trimmed. *)
Definition is_space (c : ascii) : bool := orb (ORD c =? 32) (andb (9 <=? ORD c) (ORD c <=? 13)).

Fixpoint trim_left (s : string) : string :=
  match s with [] => [] | c :: s' => if is_space c then trim_left s' else s end.

Definition remove_whitespace (s : string) : string := REVERSE (trim_left (REVERSE (trim_left s))).

Fixpoint split_lines (acc s : string) : list string :=
  match s with
  | [] => [REVERSE acc]
  | c :: s => if ORD c =? 10 then REVERSE acc :: split_lines [] s else split_lines (c :: acc) s
  end.

Definition quote_to_strings (q : string) : list string :=
  FILTER (fun l => match l with [] => false | _ => true end) (MAP remove_whitespace (split_lines [] q)).

(** The lines joined with newlines ([String.concatWith] in HOL's script). *)
Fixpoint code (ls : list string) : string :=
  match ls with [] => [] | [l] => l | l :: ls => l ++ CHR 10 :: code ls end.

Definition lex_pancake (q : string) : list (token * locs) := pancake_lex (code (quote_to_strings q)).

Definition parse_tree_pancake (q : string) : ptree + list (mlstring * locs) := parse (lex_pancake q).

Definition parse_pancake (q : string) : list (decl 64) + list (mlstring * locs) :=
  parse_topdecs_to_ast (code (quote_to_strings q)).

Definition check_success {A B} (r : A + B) : bool := match r with inl _ => true | inr _ => false end.
Definition check_failure {A B} (r : A + B) : bool := negb (check_success r).

Ltac eval_check := vm_compute; reflexivity.

(** ** Examples *)

(* Examples can be written using quoted strings and passed to the ML
    function parse_pancake. *)

(* Pancake programs consist of a sequence of function declarations. *)

(* The body of each function consists of a sequence of blocks. *)

(* Blocks: Declarations, Conditionals (If-Then-Else), Loops (While) *)

(* Conditionals: An if-block without an alternative. The bodies of the
    conditional are Pancake programs (in this case a single assignment
    statement). NB: Statements end with a semi-colon, blocks do not. *)

(* Disclaimer: the next several examples (1-8) exist to showcase the syntax for certain
    language constructs and may not form well-behaved Pancake programs in practice:
    ex. missing variable declarations, lack of return statements, etc. *)

Definition ex1 : string := "
  fun cond() {
    if 2 >= 1 { x = 2; }
  }".
Example treeEx1 : check_success (parse_pancake ex1) = true.
Proof. eval_check. Qed.

(* We also have a selection of boolean operators and we can call
    functions. A struct value encloses expressions within chevrons
    (‘<>’). *)

Definition ex2 : string := "
  fun main() {
    if !b & (a ^ c) & d {
      return foo(1, <2, 3>);
        } else {
      return goo(4, 5, 6);
    }
  }".
Example treeEx2 : check_success (parse_pancake ex2) = true.
Proof. eval_check. Qed.

(* Logical operators (as opposed to bitwise operators) are && and || *)

Definition ex2_and_a_half : string := "
  fun main() {
    return(a && b && c || a || b ^ d);
  }".
Example treeEx2_and_a_half : check_success (parse_pancake ex2_and_a_half) = true.
Proof. eval_check. Qed.

(* We also have a selection of boolean operators and
    a ‘return’ statement. NOTE: all Pancake functions should end with a return statement. *)

Definition ex3 : string := "
  fun boolfun() {
    if b & (a ^ c) & d { return true; }
    else { return false; }
  }".
Example treeEx3 : check_success (parse_pancake ex3) = true.
Proof. eval_check. Qed.

(* Bool operators have higher precedence than comparators, so z is always 1 *)

Definition ex3_and_a_half : string := "
  fun cmps () {
    var x = 2;
    var y = 3;
    var z = (x & y != 0);
    z = ((x & y) != 0);
    z = (y & x != 0);
    z = ((y & x) != 0);
}".
Example treeEx3_and_a_half : check_success (parse_pancake ex3_and_a_half) = true.
Proof. eval_check. Qed.

(* Loops: standard looping construct. *)

Definition ex4 : string := "
  fun loopy() {
    while b | c {
      if x >= 5 {
        break;
      } else {
        st8 y, 8; // store byte
        @foo(x,y,k,z); // ffi function call with pointer args
        x = x + 1;
        y = x + 1;
      }
    }
  }".
Example treeEx4 : check_success (parse_pancake ex4) = true.
Proof. eval_check. Qed.

Definition ex4' : string := "
  fun loopy() {
    while b | c {
      if x >= 5 {
        break;
      } else {
        st32 y, 8; // store byte
        @foo(x,y,k,z); // ffi function call with pointer args
        x = x + 1;
        y = x + 1;
      }
    }
  }".
Example treeEx4' : check_success (parse_pancake ex4') = true.
Proof. eval_check. Qed.

(* Declarations: intended semantics is the variable scope extends as
    far left as possible. *)

Definition ex5 : string := "
  fun foo () {
    var b = 5;
    b = b + 1;
    if b >= 5 {
      throw Err 5;
    }
  }".
Example treeEx5 : check_success (parse_pancake ex5) = true.
Proof. eval_check. Qed.

(* Scope can be indicated with curly brackets *)

Definition ex6 : string := "
  fun foo () {
    {var b = 5;
     b = b + 1;};
     if b >= 5 {
       throw Err 5;
     }
  }".
Example treeEx6 : check_success (parse_pancake ex6) = true.
Proof. eval_check. Qed.

(* Load data of a fixed shape. The below example loads a triple where
   the first two components are single words, and the third is a tuple
   of words. *)

Definition ex7 : string := "
  fun loader() {
    x = lds {1,1,2} y;
  }".
Example treeEx7 : check_success (parse_pancake ex7) = true.
Proof. eval_check. Qed.

(* These can be nested arbitrarily deep *)

Definition ex7_and_a_half : string := "
  fun loader() {
    x = lds {3,1,{1,{2,1}}} y;
  }".
Example treeEx7_and_a_half : check_success (parse_pancake ex7_and_a_half) = true.
Proof. eval_check. Qed.

(* Note that {1} and 1 are distinct shapes *)

Definition ex7_and_three_quarters : string := "
  fun loader() {
    x = lds {1,{1}} y;
  }".
Example treeEx7_and_three_quarters : check_success (parse_pancake ex7_and_three_quarters) = true.
Proof. eval_check. Qed.

(* Comparison operators. Only two of these exist in the concrete syntax,
   so the parser may rotate them. This shouldn't matter since expressions
   are pure. *)

Definition ex8 : string := "
  fun cmps () {
    x = a < b;
    x = b > a;
    x = b >= a;
    x = a <= b;
    x = a != b;
    x = a <+ b;
    x = b >+ a;
    x = b >=+ a;
    x = a <=+ b;
  }".
Example treeEx8 : check_success (parse_tree_pancake ex8) = true.
Proof. eval_check. Qed.
Example treeEx8' : check_success (parse_pancake ex8) = true.
Proof. eval_check. Qed.

(* Multiplication *)

Definition ex8_and_a_half : string := "
  fun mul() {
    x = a * b;
    x = a * b * c;
    x =  (a + b) * c;
    x = a + b * c;
    x = a * b + c;
   }".
Example treeEx8_and_a_half : check_success (parse_pancake ex8_and_a_half) = true.
Proof. eval_check. Qed.

(* Small test modelled after the minimal working example. *)

Definition ex9 : string := "
 fun testfun() {
   var a = @base;
   var b = 8;
   var c = @base + 16;
   var d = 1;
   @out_morefun(a,b,c,d);
   st @base, ic;
   return @top;
 }".
Example treeEx9 : check_success (parse_pancake ex9) = true.
Proof. eval_check. Qed.

(* Shifts *)

Definition ex10 : string := "
 fun testfun() {
   var a = 1 << 2;
   a = a >>> 1 + 1;
   a = a << a #>> 2 >> 3;
   return 1;
 }".
Example treeEx10 : check_success (parse_pancake ex10) = true.
Proof. eval_check. Qed.

(* Function call syntax. *)

(* Function call with arguments. *)

Definition argument_call : string := "
  fun main() {
    var x = 0;
    var r = 0;
    r = g(x);
    return r;
  }

  fun g(1 v, 1 u) {
    return v + u + 1;
  }".
Example arg_call_tree : check_success (parse_tree_pancake argument_call) = true.
Proof. eval_check. Qed.
Example arg_call_parse : check_success (parse_pancake argument_call) = true.
Proof. eval_check. Qed.

(* Various kinds of function calls.

    A function call immediately underneath a return is parsed as a tail call.
    Tail calls overwrite the caller's stack frame with the callee's and
    thereby prevent stack explosions. *)

Definition ret_call : string := "
  fun main() {
    var r = 0;
    r = g(); // This is an assigning call (but could be optimised to a tail call)
    return r;
  }

  fun f() {
    var 1 r = g(); // Function calls can be used to initialise variables,
                   // but the expected shape of the return value must be declared
    return r;
  }

  fun g() {
    g(); // This is a stand-alone call
    return g(); // This is a tail call
  }".
Example ret_call_parse_tree : check_success (parse_tree_pancake ret_call) = true.
Proof. eval_check. Qed.
Example ret_call_parse : check_success (parse_pancake ret_call) = true.
Proof. eval_check. Qed.

(* Shapes and Structs. *)

Definition struct_access : string := "
  fun g() {
    var v = < 0, 1, 2 >;
    var w = < 9, 9 >.2;

    return v.1;
  }".
Example struct_access_parse_tree : check_success (parse_tree_pancake struct_access) = true.
Proof. eval_check. Qed.
Example struct_access_parse : check_success (parse_pancake struct_access) = true.
Proof. eval_check. Qed.

(* Writing ‘n’ for a shape is convenient syntax which is equivalent to ‘{1,1,...,1}’
   where ‘1’ occurs ‘n’ times. In abstract syntax: ‘Cons [One; One; ... ; One]’ *)

Definition struct_arguments : string := "
  fun g() {
    var v = < 0, 1, < 2, 3, 4 > >;
    var r = 0;
    r = f(v);
    r = l(v);

    var w = < 9, 9 >;
    r = h(w);

    var u = < < 1, 2>,
              1,
              < < 3, 4 > >
            >;
    r = k(u);

    return 0;
  }

  fun f({1,1,3} x) {
    return x.2.1;
  }

  fun l({1,1,{1,1,1}} x) {
    return x.2.1;
  }

  fun k({2,1,{2}} x) {
    return x.2.0.0;
  }

  fun h(2 x) {
    return x.0;
  }".
Example struct_argument_parse_tree : check_success (parse_tree_pancake struct_arguments) = true.
Proof. eval_check. Qed.
Example struct_argument_parse : check_success (parse_pancake struct_arguments) = true.
Proof. eval_check. Qed.

Definition locmem_ex : string := "
  fun test_locmem() {
    var v = 12;
    st 1000, 1 + 1; // store 1 + 1 (ie 2) at local memory address 1000
    st8 1000 + 4, v; // store byte from variable v (12) to local memory address 1004
    st32 1000 + 4, v; // store word32 from variable v (12) to local memory address 1004
    v = lds 1 1000 + 8; // load word from local address 1008 and assign to variable v
    v = ld8 1000 + 4 * 3; // load byte from local address 1012 and assign to variable v
    v = ld32 1000 + 4 * 3; // load word32 from local address 1012 and assign to variable v
  }".
Example locmem_ex_parse : check_success (parse_pancake locmem_ex) = true.
Proof. eval_check. Qed.

Definition shmem_ex : string := "
  fun test_shmem() {
    var v = 12;
    !st8 1000, v; // store byte from variable v (12) to shared memory address 1000
    !st16 1000, v; // store 32 bits from variable v (12) to shared memory address 1000
    !st32 1000, v; // store 32 bits from variable v (12) to shared memory address 1000
    !stw 1004, 1+1; // store 1+1 (aka 2) to shared memory address 1004
    !ld8 v, 1000 + 12; // load byte stored in shared memory address 1012 to v
    !ld16 v, 1000 + 12; // load 32 bits from shared memory address 1012 to v
    !ld32 v, 1000 + 12; // load 32 bits from shared memory address 1012 to v
    !ldw v, 1000 + 12 * 2; // load word stored in shared memory address 1024 to v
  }".
Example shmem_ex_parse : check_success (parse_pancake shmem_ex) = true.
Proof. eval_check. Qed.

Definition comment_ex : string := "/* this /* non-recursive block comment
   */
  // and these single-line comments
  fun main() { //should not interfer with parsing
    return /* nor shoud this */ 1;
  }
 ".
Example comment_ex_parse : check_success (parse_pancake comment_ex) = true.
Proof. eval_check. Qed.

Definition error_line_ex1 : string := "/* this
  nasty /* non recursive /*
  block comment
  */
  // and these
  // single-line comments
  fun fun main() { //should not interfer with error line reporting
    return /* nor should this */ 1;
  }
 ".
Example error_line_ex1_parse : check_failure (parse_pancake error_line_ex1) = true.
Proof. eval_check. Qed.

Definition error_line_ex2 : string := "/* this
  nasty /* non recursive /*
  block comment
  */
  // and these
  // single-line comments
  fun main() { //should not interfer with error line reporting
    return val /* nor should this */ 1;
  }
 ".
Example error_line_ex2_parse : check_failure (parse_pancake error_line_ex2) = true.
Proof. eval_check. Qed.

Definition error_line_ex3 : string := "
  fun foo() {
    skip;
    while (1) {
      skip;
      skip;
      skeep;
      skip;
    }
  }
".
Example error_line_ex3_parse : check_failure (parse_pancake error_line_ex3) = true.
Proof. eval_check. Qed.

(* Exporting a function, that is, making a function callable for external entry into Pancake,
   uses the `export` keyword. Functions without this keyword are not callable in this way *)

Definition entry_fun : string := "
  export fun f() {
    // this function can be called externally
    return 1;
  }

  fun g() {
    // this function cannot
    return 2;
  }
 ".
Example entry_fun_parse : check_success (parse_pancake entry_fun) = true.
Proof. eval_check. Qed.

(* Empty function body *)

Definition empty_body : string := "
  fun f() {}

  fun g(1 x) {}
  ".
Example empty_body_parse : check_success (parse_pancake empty_body) = true.
Proof. eval_check. Qed.

(* Various kinds of empty blocks *)

Definition empty_blocks : string := "
  fun f() { while(1) {} }

  fun g() { if(1) {} else {} }

  fun h() { if(1) {} else { x = 5; } }

  fun i() { if(1) {} }

  fun j() { if(1) { x = 5; } else { } }
  ".
Example empty_blocks_parse : check_success (parse_pancake empty_blocks) = true.
Proof. eval_check. Qed.

(* Various kinds of global variables *)

Definition globals1 : string := "
  var 1 x = 1+1;
  ".
Example globals1_parse : check_success (parse_pancake globals1) = true.
Proof. eval_check. Qed.

Definition globals2 : string := "
  var 1 x = 1+1;

  fun f() { x = x + 1; return x; }

  var 1 y = x+1;
  ".
Example globals2_parse : check_success (parse_pancake globals2) = true.
Proof. eval_check. Qed.

Definition globals3 : string := "
  var 1 x = 0;

  fun f(1 y) { x = y + 1; var x = 5; return x; }
  ".
Example globals3_parse : check_success (parse_pancake globals3) = true.
Proof. eval_check. Qed.

Definition globals4 : string := "
  var 1 x = 0;

  fun f(1 y) { x = f(x); var x = 5; x = f(x); return x; }
  ".
Example globals4_parse : check_success (parse_pancake globals4) = true.
Proof. eval_check. Qed.

(* Dec blocks with no subsequent prog *)

Definition empty_dec_prog : string := "
  fun f() { var x = 0; }

  fun g() { var 1 x = f(); }
  ".
Example empty_dec_prog_parse : check_success (parse_pancake empty_dec_prog) = true.
Proof. eval_check. Qed.

(* Using the annotation comment syntax. *)

Definition annot_fun : string := "
  /* this is a function with an annot-comment in it */
  /@ and also an annot-comment before it @/
  fun f () {
    var x = 1;
    var y = 2;
    /@ good place to check y - x == 1 @/
    var z = x + y;
    return z;
  }
  ".
Example annot_fun_parse : check_success (parse_pancake annot_fun) = true.
Proof. eval_check. Qed.
Example annot_fun_tree : check_success (parse_tree_pancake annot_fun) = true.
Proof. eval_check. Qed.
Example has_annot :
  existsb (fun p => match FST p with AnnotCommentT _ => true | _ => false end)
    (lex_pancake annot_fun) = true.
Proof. eval_check. Qed.

(* Default shape annotation *)

Definition opt_shape_dec : string := "
  var 1 x = 0;
  var y = 0;

  fun 1 f(1 a) {
    x = a + 1;
    var 1 z = f(a);
    var 1 x = 5;
    return x;
  }

  fun g(b) {
    y = b + 1;
    var z = g(a);
    var y = 5;
    return y;
  }
  ".
Example opt_shape_dec_parse : check_success (parse_pancake opt_shape_dec) = true.
Proof. eval_check. Qed.

(* __add_with_carry__ becomes AddCarry at the wordLang level.
    It takes three word operands (left, right, carry-in) and produces a struct
    of two words: (sum, carry-out). Non-zero values for carry-in are interpreted
    as 1. Permitted positions are declaration RHS and assignment RHS;
    standalone, handler-attached, and tail-return calls are not supported. *)

Definition add_with_carry_ex : string := "
  fun {1,1} f() {
    var a = 1;
    var b = 2;
    var c = 0;
    var {1,1} r = __add_with_carry__(a, b, c);
    r = __add_with_carry__(a, b, c);
    return r;
  }".
Example add_with_carry_parse : check_success (parse_pancake add_with_carry_ex) = true.
Proof. eval_check. Qed.

(* Named struct *)

Definition named_structs : string := "
  struct my_struct {
    2 tuple,
    1 value
  }

  struct my_other_struct {
    my_struct s
  }

  fun my_struct f(my_struct a) {
    return my_struct <tuple = a.tuple, value = a.value>;
  }

  fun my_struct g() {
    var my_struct x = my_struct <tuple = <0,1>, value = 2>;
    return f(x);
  }
  ".
Example named_structs_parse : check_success (parse_pancake named_structs) = true.
Proof. eval_check. Qed.

(* Exception declarations and syntax *)

Definition exception_declaration : string := "
  exception ExampleException : 1;

  fun f() { throw ExampleException 1; }

  fun g() {
    var 1 x = 0;
    var 1 y = 0;
    try
      y = f()
    catch ExampleException => x {
      y = x + 1;
    }
    return y;
  }
  ".
Example exception_declaration_parse : check_success (parse_pancake exception_declaration) = true.
Proof. eval_check. Qed.
