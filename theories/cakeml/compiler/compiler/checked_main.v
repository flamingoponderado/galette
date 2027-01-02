(** * The executable's entry point with a check of the source program

    Galette-only (no HOL original).  [checked_main] is
    [compiler.compiler_main] followed by [failed_source_premises]: after a
    successful compilation it adds one warning to the stderr text for each
    fact that the correctness theorem assumes of the source program and that
    does not hold.  The stdout text is that of [compiler_main]
    ([checked_main_stdout]), so it stays the same as [cake]'s.  As for the
    other warnings, [--no_warn] turns these off. *)

From Galette Require Import Base.
From Galette.HOL.src.list.src Require Import list.
From Galette.HOL.src.coretypes Require Import pair.
From Galette.HOL.src.string Require Import string.
From Galette.cakeml.misc Require Import misc.
From Galette.cakeml.basis.pure Require Import mlstring.
From Galette.cakeml.compiler Require Import compiler.
From Galette.cakeml.pancake Require panLang panStatic.
From Galette.cakeml.pancake.parser Require panPtreeConversion.
From Galette.cakeml.pancake.pan_to_target Require Import source_premises.
Open Scope N_scope.
Open Scope hol_string_scope.

Definition premise_warning (p : source_premise) : mlstring :=
  error_to_str (StaticError (panStatic.WarningErr (concat
    [strlit "the compiler correctness theorem does not cover this program: ";
     premise_failure p; strlit [NL]]))).

(** The warnings for a source text; none if it does not parse. *)
Definition source_warnings (inp : string) : mlstring :=
  match panPtreeConversion.parse_topdecs_to_ast inp with
  | inl prog => concat (MAP premise_warning (failed_source_premises (prog : list (panLang.decl 64))))
  | inr _ => strlit ""
  end.

(** Whether [compiler_main] compiles its input, rather than printing some
    information or rejecting the arguments. *)
Definition compiles (cl : list mlstring) : bool :=
  negb (has_help_flag cl) && negb (has_version_flag cl) &&
  match parse_pancake_feature cl with Some _ => false | None => has_pancake_flag cl end.

Definition checked_main (cl : list mlstring) (inp : string) : app_list mlstring * mlstring :=
  let '(out, err) := compiler_main cl inp in
  (out,
   if compiles cl && negb (is_error_msg err) && negb (MEM (strlit "--no_warn") cl)
   then concat [err; source_warnings inp] else err).

Theorem checked_main_stdout : forall cl inp,
  FST (checked_main cl inp) = FST (compiler_main cl inp).
Proof. intros cl inp. unfold checked_main. destruct (compiler_main cl inp). reflexivity. Qed.
