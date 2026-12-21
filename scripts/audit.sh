#!/usr/bin/env bash
# Build, scan sources for escape hatches, then check every declaration's axioms.
set -euo pipefail
cd "$(dirname "$0")/.."
lake build
echo "== source scan =="
python3 -I scripts/scan_sources.py Potentiality.lean Potentiality/*.lean Distinction.lean Distinction/*.lean NumberTheory.lean NumberTheory/*.lean Geometry.lean Geometry/*.lean && echo "source scan passed"
echo "== axiom audit =="
lake env lean scripts/Audit.lean
echo "== Nat-free check (nothing before Nat is characterized in NumberTheory/15 uses Nat) =="
lake env lean scripts/NatFree.lean
echo "== commitment tags (scripts/commitments.tsv; legend in CLAIMS.md) =="
lake env lean scripts/Commitments.lean > scripts/commitments.tsv
echo "written: $(grep -c "" scripts/commitments.tsv) lines"
