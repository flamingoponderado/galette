(** * HOL4 [x64_step]: the x86-64 step function used by CakeML

    Port of [HOL/examples/l3-machine-code/x64/step/x64_stepScript.sml]
    (partial): the definitions, i.e. the next-state function [NextStateX64]
    used by CakeML's x64 target, the memory read and write helpers
    [read_mem16], ..., [write_mem128], [rounding_mode], [RegNot4] and
    [RegNot4or5].

    Not ported: the theorems for the step evaluator [x64_stepLib], most of
    which are generated in ML, and whose use in HOL is through ML
    automation. *)

From Galette Require Import Base.
From Galette.HOL.src.num.theories Require Import arithmetic.
From Galette.HOL.src.n_bit Require Import words.
From Galette.HOL.src.combin Require Import combin.
From Galette.HOL.src.floating_point Require Import binary_ieee.
From Galette.HOL.examples.l3_machine_code.x64.model Require Import x64.
Open Scope N_scope.
Local Open Scope word_scope.

(*! HOL "HOL/examples/l3-machine-code/x64/step/x64_stepScript.sml" "NextStateX64_def" *)
Definition NextStateX64 (s0 : x64_state) : option x64_state :=
  let s1 := x64_next s0 in
  if bool_decide (x64_state_exception s1 = NoException) then Some s1 else None.

(*! HOL "HOL/examples/l3-machine-code/x64/step/x64_stepScript.sml" "read_mem16_def" *)
Definition read_mem16 (m : word64 -> word8) (a : word64) : word 16 :=
  (m (a + n2w 1) @@ m a : word 16).

(*! HOL "HOL/examples/l3-machine-code/x64/step/x64_stepScript.sml" "read_mem32_def" *)
Definition read_mem32 (m : word64 -> word8) (a : word64) : word 32 :=
  (m (a + n2w 3) @@ (m (a + n2w 2) @@ (m (a + n2w 1) @@ m a : word 16) : word 24) : word 32).

(*! HOL "HOL/examples/l3-machine-code/x64/step/x64_stepScript.sml" "read_mem64_def" *)
Definition read_mem64 (m : word64 -> word8) (a : word64) : word 64 :=
  (m (a + n2w 7) @@ (m (a + n2w 6) @@ (m (a + n2w 5) @@ (m (a + n2w 4) @@ (m (a + n2w 3) @@ (m (a + n2w 2) @@ (m (a + n2w 1) @@ m a : word 16) : word 24) : word 32) : word 40) : word 48) : word 56) : word 64).

(*! HOL "HOL/examples/l3-machine-code/x64/step/x64_stepScript.sml" "read_mem128_def" *)
Definition read_mem128 (m : word64 -> word8) (a : word64) : word 128 :=
  (m (a + n2w 15) @@ (m (a + n2w 14) @@ (m (a + n2w 13) @@ (m (a + n2w 12) @@ (m (a + n2w 11) @@ (m (a + n2w 10) @@ (m (a + n2w 9) @@ (m (a + n2w 8) @@ (m (a + n2w 7) @@ (m (a + n2w 6) @@ (m (a + n2w 5) @@ (m (a + n2w 4) @@ (m (a + n2w 3) @@ (m (a + n2w 2) @@ (m (a + n2w 1) @@ m a : word 16) : word 24) : word 32) : word 40) : word 48) : word 56) : word 64) : word 72) : word 80) : word 88) : word 96) : word 104) : word 112) : word 120) : word 128).

(*! HOL "HOL/examples/l3-machine-code/x64/step/x64_stepScript.sml" "write_mem16_def" *)
Definition write_mem16 (m : word64 -> word8) (a : word64) (v : word 16) : word64 -> word8 :=
  (UPDATE (a + n2w 1) ((15 >< 8) v : word8)
    (UPDATE a ((7 >< 0) v : word8) m)).

(*! HOL "HOL/examples/l3-machine-code/x64/step/x64_stepScript.sml" "write_mem32_def" *)
Definition write_mem32 (m : word64 -> word8) (a : word64) (v : word 32) : word64 -> word8 :=
  (UPDATE (a + n2w 3) ((31 >< 24) v : word8)
    (UPDATE (a + n2w 2) ((23 >< 16) v : word8)
    (UPDATE (a + n2w 1) ((15 >< 8) v : word8)
    (UPDATE a ((7 >< 0) v : word8) m)))).

(*! HOL "HOL/examples/l3-machine-code/x64/step/x64_stepScript.sml" "write_mem64_def" *)
Definition write_mem64 (m : word64 -> word8) (a : word64) (v : word 64) : word64 -> word8 :=
  (UPDATE (a + n2w 7) ((63 >< 56) v : word8)
    (UPDATE (a + n2w 6) ((55 >< 48) v : word8)
    (UPDATE (a + n2w 5) ((47 >< 40) v : word8)
    (UPDATE (a + n2w 4) ((39 >< 32) v : word8)
    (UPDATE (a + n2w 3) ((31 >< 24) v : word8)
    (UPDATE (a + n2w 2) ((23 >< 16) v : word8)
    (UPDATE (a + n2w 1) ((15 >< 8) v : word8)
    (UPDATE a ((7 >< 0) v : word8) m)))))))).

(*! HOL "HOL/examples/l3-machine-code/x64/step/x64_stepScript.sml" "write_mem128_def" *)
Definition write_mem128 (m : word64 -> word8) (a : word64) (v : word 128) : word64 -> word8 :=
  (UPDATE (a + n2w 15) ((127 >< 120) v : word8)
    (UPDATE (a + n2w 14) ((119 >< 112) v : word8)
    (UPDATE (a + n2w 13) ((111 >< 104) v : word8)
    (UPDATE (a + n2w 12) ((103 >< 96) v : word8)
    (UPDATE (a + n2w 11) ((95 >< 88) v : word8)
    (UPDATE (a + n2w 10) ((87 >< 80) v : word8)
    (UPDATE (a + n2w 9) ((79 >< 72) v : word8)
    (UPDATE (a + n2w 8) ((71 >< 64) v : word8)
    (UPDATE (a + n2w 7) ((63 >< 56) v : word8)
    (UPDATE (a + n2w 6) ((55 >< 48) v : word8)
    (UPDATE (a + n2w 5) ((47 >< 40) v : word8)
    (UPDATE (a + n2w 4) ((39 >< 32) v : word8)
    (UPDATE (a + n2w 3) ((31 >< 24) v : word8)
    (UPDATE (a + n2w 2) ((23 >< 16) v : word8)
    (UPDATE (a + n2w 1) ((15 >< 8) v : word8)
    (UPDATE a ((7 >< 0) v : word8) m)))))))))))))))).

(*! HOL "HOL/examples/l3-machine-code/x64/step/x64_stepScript.sml" "rounding_mode_def" *)
Definition rounding_mode (rc : word2) : rounding :=
  if bool_decide (rc = n2w 0) then roundTiesToEven
  else if bool_decide (rc = n2w 1) then roundTowardNegative
  else if bool_decide (rc = n2w 2) then roundTowardPositive
  else roundTowardZero.

(*! HOL "HOL/examples/l3-machine-code/x64/step/x64_stepScript.sml" "RegNot4_def" *)
Definition RegNot4 (r : word4) : word4 :=
  if bool_decide ((2 >< 0) r = (n2w 4 : word3)) then n2w 0 else r.

(*! HOL "HOL/examples/l3-machine-code/x64/step/x64_stepScript.sml" "RegNot4or5_def" *)
Definition RegNot4or5 (r : word4) : word4 :=
  if (bool_decide ((2 >< 0) r = (n2w 4 : word3)) ||
      bool_decide ((2 >< 0) r = (n2w 5 : word3)))%bool then
    n2w 0
  else
    r.
