#!/usr/bin/env bash
# Check that the main theorems depend only on the axioms Base.v imports
# (docs/SOUNDNESS.md): in particular that no `Admitted` proof is used.
# Requires a built _build/default/theories.
set -euo pipefail
cd "$(dirname "$0")/../.."

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

cat > "$tmp/axioms.v" <<'V'
From Galette.cakeml.pancake.proofs Require pan_to_targetProof.
From Galette.cakeml.pancake.proofs.pan_to_targetProof Require riscv_example arm8_example x64_example.
From Galette.cakeml.pancake.proofs.pan_to_targetProof Require riscv_instance arm8_instance x64_instance source_premises command_output.
From Galette.cakeml.pancake.proofs Require pan_itreeEquivProof.
From Galette.cakeml.compiler.backend.semantics Require target_itreeEquiv.
From Galette.cakeml.compiler.encoders.riscv.proofs Require riscv_targetProof.
From Galette.cakeml.compiler.encoders.arm8.proofs Require arm8_targetProof.
From Galette.cakeml.compiler.encoders.x64.proofs Require x64_targetProof.
(* One query for all of them: separate ones repeat most of the work. *)
Definition main_theorems :=
  (@pan_to_targetProof.pan_to_target_compile_semantics,
   @pan_to_targetProof.pan_to_target_compile_semantics_words,
   @source_premises.pan_to_target_compile_semantics_checked,
   @command_output.riscv_command_output_correct,
   @command_output.arm8_command_output_correct,
   @command_output.x64_command_output_correct,
   @riscv_instance.pan_to_target_compile_semantics_words_riscv,
   @arm8_instance.pan_to_target_compile_semantics_words_arm8,
   @x64_instance.pan_to_target_compile_semantics_words_x64,
   @riscv_example.riscv_example_runs,
   @arm8_example.arm8_example_runs,
   @x64_example.x64_example_runs,
   @riscv_targetProof.riscv_encoder_correct,
   @arm8_targetProof.arm8_encoder_correct,
   @x64_targetProof.x64_encoder_correct,
   @pan_itreeEquivProof.evaluate_to_itree,
   @target_itreeEquiv.itree_machine_semantics).
Print Assumptions main_theorems.
V
sort > "$tmp/allowed" <<'A'
classic
constructive_indefinite_description
functional_extensionality_dep
proof_irrelevance
propositional_extensionality
A

rocq c -R _build/default/theories Galette "$tmp/axioms.v" > "$tmp/out"
if [ "$(grep -c '^Axioms:\|^Closed under' "$tmp/out")" -ne 1 ]; then
  cat "$tmp/out"
  echo "error: expected the assumptions of the theorems"
  exit 1
fi
# An assumption is printed at the start of a line, its type after a colon.
{ grep -oE '^[A-Za-z_][A-Za-z0-9_.'"'"']*' "$tmp/out" || true; } |
  grep -vxE 'Axioms|Closed' | sed 's/.*\.//' | sort -u > "$tmp/used"
echo "Axioms used:"; sed 's/^/  /' "$tmp/used"
extra=$(comm -23 "$tmp/used" "$tmp/allowed")
if [ -n "$extra" ]; then
  cat "$tmp/out"
  echo "error: not among the axioms of Base.v:" $extra
  exit 1
fi
