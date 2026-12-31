(** * HOL4 [machine_ieee]: STAND-INS, not a port

    [HOL/src/floating-point/machine_ieeeScript.sml] defines the IEEE-754
    operations on bit-vector encodings ([fp32_add], [fp64_lessThan], ...)
    through [binary_ieee]'s real-valued semantics, which Galette has not
    ported.  This file provides Galette-only stand-ins with HOL's names and
    types so that the definitions that mention them ([asmSem]'s [fp_upd],
    the floating-point instructions of the L3 RISC-V model) can be written
    as in HOL:

    - the special values ([fp32_posInf], [fp64_negZero], ...) are the
      standard IEEE-754 bit patterns, i.e. the values HOL's definitions
      compute;
    - the operations that HOL defines without the real-valued semantics are
      defined as in HOL: [fp64_to_float] and [float_to_fp64] (the encoding),
      [fp64_abs] and [fp64_negate] (on the sign bit), the comparisons
      ([fp64_lessThan a b] is [fp64_compare a b = LT], ...) and the versions
      without flags of the arithmetic operations ([fp64_add mode a b] is
      [SND (fp64_add_with_flags mode a b)], ...); the same for [fp32];
    - the conversions without flags ([fp64_to_fp32 m a] is
      [SND (fp64_to_fp32_with_flags m a)], ...), likewise;
    - every other operation ([fp64_compare], [fp64_add_with_flags],
      [fp64_to_int], ...) is an unspecified function: a constant of its own,
      with the value [ARB] and a [Qed]-opaque body.  Nothing can be proved
      about its result, and evaluation stops there.

    The opacity matters.  With a transparent body such as [fun _ _ => ARB],
    [fp64_add] and [fp64_div] would be convertible, and so would
    [fp64_add m a b] and [fp64_add m b a]: a proof that a machine
    instruction implements an ASM instruction would accept the wrong
    operation or the wrong operands.  The checks at the end of this file
    keep the operations apart.

    None of these declarations is tagged.  Replacing this file by a real
    port of [machine_ieee] (keeping the names and types) makes the
    declarations that use it fully faithful. *)

From Galette Require Import Base.
From Galette.HOL.src.n_bit Require Import words.
From Galette.HOL.src.floating_point Require Import binary_ieee.
Open Scope N_scope.

(** ** Special values (IEEE-754 encodings) *)

Definition fp32_posInf : word32 := n2w 0x7F800000.
Definition fp32_negInf : word32 := n2w 0xFF800000.
Definition fp32_posZero : word32 := n2w 0.
Definition fp32_negZero : word32 := n2w 0x80000000.
Definition fp64_posInf : word64 := n2w 0x7FF0000000000000.
Definition fp64_negInf : word64 := n2w 0xFFF0000000000000.
Definition fp64_posZero : word64 := n2w 0.
Definition fp64_negZero : word64 := n2w 0x8000000000000000.

(** ** Operations (unspecified stand-ins) *)

(** ** Flag-returning operations (unspecified, opaque stand-ins)

    The L3 x86-64 model uses [machine_ieee]'s [*_with_flags] operations,
    whose HOL definitions go through [binary_ieee]'s real-valued semantics. *)

Definition fp32_add_with_flags : rounding -> word32 -> word32 -> (flags * word32).
Proof. exact ARB. Qed.
Definition fp32_sub_with_flags : rounding -> word32 -> word32 -> (flags * word32).
Proof. exact ARB. Qed.
Definition fp32_mul_with_flags : rounding -> word32 -> word32 -> (flags * word32).
Proof. exact ARB. Qed.
Definition fp32_div_with_flags : rounding -> word32 -> word32 -> (flags * word32).
Proof. exact ARB. Qed.
Definition fp32_sqrt_with_flags : rounding -> word32 -> (flags * word32).
Proof. exact ARB. Qed.
Definition fp32_mul_add_with_flags :
  rounding -> word32 -> word32 -> word32 -> (flags * word32).
Proof. exact ARB. Qed.
Definition fp32_mul_sub_with_flags :
  rounding -> word32 -> word32 -> word32 -> (flags * word32).
Proof. exact ARB. Qed.

Definition fp64_add_with_flags : rounding -> word64 -> word64 -> (flags * word64).
Proof. exact ARB. Qed.
Definition fp64_sub_with_flags : rounding -> word64 -> word64 -> (flags * word64).
Proof. exact ARB. Qed.
Definition fp64_mul_with_flags : rounding -> word64 -> word64 -> (flags * word64).
Proof. exact ARB. Qed.
Definition fp64_div_with_flags : rounding -> word64 -> word64 -> (flags * word64).
Proof. exact ARB. Qed.
Definition fp64_sqrt_with_flags : rounding -> word64 -> (flags * word64).
Proof. exact ARB. Qed.
Definition fp64_mul_add_with_flags :
  rounding -> word64 -> word64 -> word64 -> (flags * word64).
Proof. exact ARB. Qed.
Definition fp64_mul_sub_with_flags :
  rounding -> word64 -> word64 -> word64 -> (flags * word64).
Proof. exact ARB. Qed.

Definition fp32_to_fp64_with_flags : word32 -> (flags * word64).
Proof. exact ARB. Qed.
Definition fp64_to_fp32_with_flags : rounding -> word64 -> (flags * word32).
Proof. exact ARB. Qed.

(** Conversions. *)
Definition fp32_to_fp64 (a : word32) : word64 := snd (fp32_to_fp64_with_flags a).
Definition fp64_to_fp32 (mode : rounding) (a : word64) : word32 :=
  snd (fp64_to_fp32_with_flags mode a).

(** ** Operations on encodings *)

Definition fp32_to_float (w : word32) : float 23 8 :=
  {| float_Sign := word_extract 31 31 w; float_Exponent := word_extract 30 23 w;
     float_Significand := word_extract 22 0 w |}.
Definition float_to_fp32 (x : float 23 8) : word32 :=
  word_concat (float_Sign x) (word_concat (float_Exponent x) (float_Significand x) : word 31).

Definition fp64_to_float (w : word64) : float 52 11 :=
  {| float_Sign := word_extract 63 63 w; float_Exponent := word_extract 62 52 w;
     float_Significand := word_extract 51 0 w |}.
Definition float_to_fp64 (x : float 52 11) : word64 :=
  word_concat (float_Sign x) (word_concat (float_Exponent x) (float_Significand x) : word 63).

Definition fp32_abs (w : word32) : word32 := float_to_fp32 (float_abs (fp32_to_float w)).
Definition fp32_negate (w : word32) : word32 := float_to_fp32 (float_negate (fp32_to_float w)).
Definition fp32_isNan : word32 -> bool. Proof. exact ARB. Qed.
Definition fp32_isSignallingNan : word32 -> bool. Proof. exact ARB. Qed.
Definition fp32_isNormal : word32 -> bool. Proof. exact ARB. Qed.
Definition fp32_isSubnormal : word32 -> bool. Proof. exact ARB. Qed.
Definition fp32_isZero : word32 -> bool. Proof. exact ARB. Qed.
Definition fp32_isInfinite : word32 -> bool. Proof. exact ARB. Qed.
Definition fp32_isFinite : word32 -> bool. Proof. exact ARB. Qed.
Definition fp32_isIntegral : word32 -> bool. Proof. exact ARB. Qed.
Definition fp32_compare : word32 -> word32 -> float_compare. Proof. exact ARB. Qed.
Definition fp32_equal (a b : word32) : bool := bool_decide (fp32_compare a b = EQ).
Definition fp32_lessThan (a b : word32) : bool := bool_decide (fp32_compare a b = LT).
Definition fp32_lessEqual (a b : word32) : bool := match fp32_compare a b with LT => true | EQ => true | _ => false end.
Definition fp32_greaterThan (a b : word32) : bool := bool_decide (fp32_compare a b = GT).
Definition fp32_greaterEqual (a b : word32) : bool := match fp32_compare a b with GT => true | EQ => true | _ => false end.
Definition fp32_sqrt (mode : rounding) (a : word32) : word32 := snd (fp32_sqrt_with_flags mode a).
Definition fp32_roundToIntegral : rounding -> word32 -> word32. Proof. exact ARB. Qed.
Definition fp32_add (mode : rounding) (a b : word32) : word32 :=
  snd (fp32_add_with_flags mode a b).
Definition fp32_sub (mode : rounding) (a b : word32) : word32 :=
  snd (fp32_sub_with_flags mode a b).
Definition fp32_mul (mode : rounding) (a b : word32) : word32 :=
  snd (fp32_mul_with_flags mode a b).
Definition fp32_div (mode : rounding) (a b : word32) : word32 :=
  snd (fp32_div_with_flags mode a b).
Definition fp32_mul_add (mode : rounding) (a b c : word32) : word32 :=
  snd (fp32_mul_add_with_flags mode a b c).
Definition fp32_mul_sub (mode : rounding) (a b c : word32) : word32 :=
  snd (fp32_mul_sub_with_flags mode a b c).
Definition fp32_to_int : rounding -> word32 -> option Z. Proof. exact ARB. Qed.
Definition int_to_fp32 : rounding -> Z -> word32. Proof. exact ARB. Qed.

Definition fp64_abs (w : word64) : word64 := float_to_fp64 (float_abs (fp64_to_float w)).
Definition fp64_negate (w : word64) : word64 := float_to_fp64 (float_negate (fp64_to_float w)).
Definition fp64_isNan : word64 -> bool. Proof. exact ARB. Qed.
Definition fp64_isSignallingNan : word64 -> bool. Proof. exact ARB. Qed.
Definition fp64_isNormal : word64 -> bool. Proof. exact ARB. Qed.
Definition fp64_isSubnormal : word64 -> bool. Proof. exact ARB. Qed.
Definition fp64_isZero : word64 -> bool. Proof. exact ARB. Qed.
Definition fp64_isInfinite : word64 -> bool. Proof. exact ARB. Qed.
Definition fp64_isFinite : word64 -> bool. Proof. exact ARB. Qed.
Definition fp64_isIntegral : word64 -> bool. Proof. exact ARB. Qed.
Definition fp64_compare : word64 -> word64 -> float_compare. Proof. exact ARB. Qed.
Definition fp64_equal (a b : word64) : bool := bool_decide (fp64_compare a b = EQ).
Definition fp64_lessThan (a b : word64) : bool := bool_decide (fp64_compare a b = LT).
Definition fp64_lessEqual (a b : word64) : bool := match fp64_compare a b with LT => true | EQ => true | _ => false end.
Definition fp64_greaterThan (a b : word64) : bool := bool_decide (fp64_compare a b = GT).
Definition fp64_greaterEqual (a b : word64) : bool := match fp64_compare a b with GT => true | EQ => true | _ => false end.
Definition fp64_sqrt (mode : rounding) (a : word64) : word64 := snd (fp64_sqrt_with_flags mode a).
Definition fp64_roundToIntegral : rounding -> word64 -> word64. Proof. exact ARB. Qed.
Definition fp64_add (mode : rounding) (a b : word64) : word64 :=
  snd (fp64_add_with_flags mode a b).
Definition fp64_sub (mode : rounding) (a b : word64) : word64 :=
  snd (fp64_sub_with_flags mode a b).
Definition fp64_mul (mode : rounding) (a b : word64) : word64 :=
  snd (fp64_mul_with_flags mode a b).
Definition fp64_div (mode : rounding) (a b : word64) : word64 :=
  snd (fp64_div_with_flags mode a b).
Definition fp64_mul_add (mode : rounding) (a b c : word64) : word64 :=
  snd (fp64_mul_add_with_flags mode a b c).
Definition fp64_mul_sub (mode : rounding) (a b c : word64) : word64 :=
  snd (fp64_mul_sub_with_flags mode a b c).
Definition fp64_to_int : rounding -> word64 -> option Z. Proof. exact ARB. Qed.
Definition int_to_fp64 : rounding -> Z -> word64. Proof. exact ARB. Qed.

(** ** The operations are kept apart

    [apart (f, g, ...)] fails if two of the functions are convertible;
    [ordered f] fails if [f] does not depend on the order of its last two
    arguments. *)

Local Ltac apart_from f gs :=
  lazymatch gs with
  | (?r, ?g) => assert_fails (unify f g); apart_from f r
  | ?g => assert_fails (unify f g)
  end.
Local Ltac apart fs :=
  lazymatch fs with
  | (?r, ?f) => apart_from f r; apart r
  | _ => idtac
  end.
Local Ltac ordered f :=
  assert_fails (unify (fun a b => f a b) (fun a b => f b a)).

Goal forall m : rounding, True.
Proof.
  intros m.
  apart (fp32_add_with_flags, fp32_sub_with_flags, fp32_mul_with_flags, fp32_div_with_flags).
  apart (fp32_add, fp32_sub, fp32_mul, fp32_div).
  apart (fp32_mul_add, fp32_mul_sub).
  apart (fp32_sqrt, fp32_roundToIntegral).
  apart (fp32_isNan, fp32_isSignallingNan, fp32_isNormal, fp32_isSubnormal,
         fp32_isZero, fp32_isInfinite, fp32_isFinite, fp32_isIntegral).
  apart (fp32_equal, fp32_lessThan, fp32_lessEqual,
         fp32_greaterThan, fp32_greaterEqual).
  ordered (fp32_add m). ordered (fp32_sub m).
  ordered (fp32_mul m). ordered (fp32_div m).
  ordered fp32_compare.
  apart (fp64_add_with_flags, fp64_sub_with_flags, fp64_mul_with_flags, fp64_div_with_flags).
  apart (fp64_add, fp64_sub, fp64_mul, fp64_div).
  apart (fp64_mul_add, fp64_mul_sub).
  apart (fp64_sqrt, fp64_roundToIntegral).
  apart (fp64_isNan, fp64_isSignallingNan, fp64_isNormal, fp64_isSubnormal,
         fp64_isZero, fp64_isInfinite, fp64_isFinite, fp64_isIntegral).
  apart (fp64_equal, fp64_lessThan, fp64_lessEqual,
         fp64_greaterThan, fp64_greaterEqual).
  ordered (fp64_add m). ordered (fp64_sub m).
  ordered (fp64_mul m). ordered (fp64_div m).
  ordered fp64_compare.
  exact I.
Qed.
