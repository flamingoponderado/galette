(** * HOL [listTheory]: [MAP3]

    Part of the port of [HOL/src/list/src/listScript.sml] (its [MAP3]
    section). *)

From Galette Require Import Base.

(*! HOL "HOL/src/list/src/listScript.sml" "MAP3_def" *)
Fixpoint MAP3 {A B C D} (f : A -> B -> C -> D) (l1 : list A) (l2 : list B) (l3 : list C)
    : list D :=
  match l1, l2, l3 with
  | h1 :: t1, h2 :: t2, h3 :: t3 => f h1 h2 h3 :: MAP3 f t1 t2 t3
  | _, _, _ => []
  end.
