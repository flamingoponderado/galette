(** * HOL4 [words]: words as strings of digits

    Part of the [wordsScript] counterpart ([w2s], [word_to_hex_string]),
    split off so that [words.v] does not depend on strings. *)

From Galette Require Import Base.
From Galette.HOL.src.n_bit Require Import words.
From Galette.HOL.src.string Require Import string ASCIInumbers.
Open Scope N_scope.

(*! HOL "HOL/src/n-bit/wordsScript.sml" "w2s_def" *)
Definition w2s {a : N} (b : N) (f : N -> ascii) (w : word a) : string := n2s b f (w2n w).

(*! HOL "HOL/src/n-bit/wordsScript.sml" "word_to_hex_string_def" *)
Definition word_to_hex_string {a : N} : word a -> string := w2s 16 HEX.
