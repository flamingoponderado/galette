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
From Galette.cakeml.pancake.proofs.pan_to_targetProof Require riscv_instance arm8_instance x64_instance source_premises.
From Galette.cakeml.pancake.proofs Require pan_itreeEquivProof.
From Galette.cakeml.compiler.backend.semantics Require target_itreeEquiv.
From Galette.cakeml.compiler.encoders.riscv.proofs Require riscv_targetProof.
From Galette.cakeml.compiler.encoders.arm8.proofs Require arm8_targetProof.
From Galette.cakeml.compiler.encoders.x64.proofs Require x64_targetProof.
Print Assumptions pan_to_targetProof.pan_to_target_compile_semantics.
Print Assumptions pan_to_targetProof.pan_to_target_compile_semantics_words.
Print Assumptions source_premises.pan_to_target_compile_semantics_checked.
Print Assumptions riscv_instance.pan_to_target_compile_semantics_words_riscv.
Print Assumptions arm8_instance.pan_to_target_compile_semantics_words_arm8.
Print Assumptions x64_instance.pan_to_target_compile_semantics_words_x64.
Print Assumptions riscv_example.riscv_example_runs.
Print Assumptions arm8_example.arm8_example_runs.
Print Assumptions x64_example.x64_example_runs.
Print Assumptions riscv_targetProof.riscv_encoder_correct.
Print Assumptions arm8_targetProof.arm8_encoder_correct.
Print Assumptions x64_targetProof.x64_encoder_correct.
Print Assumptions pan_itreeEquivProof.evaluate_to_itree.
Print Assumptions target_itreeEquiv.itree_machine_semantics.
V
sort > "$tmp/allowed" <<'A'
classic
constructive_indefinite_description
functional_extensionality_dep
proof_irrelevance
propositional_extensionality
A

rocq c -R _build/default/theories Galette "$tmp/axioms.v" > "$tmp/out"
if [ "$(grep -c '^Axioms:\|^Closed under' "$tmp/out")" -ne 14 ]; then
  cat "$tmp/out"
  echo "error: expected the assumptions of 14 theorems"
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
