#!/usr/bin/env bash
set -eu

# Replay the proof library and all imports into a fresh kernel environment.
lake env leanchecker --fresh LeanMiniscript.Proofs
lake env lean scripts/proof_axioms.lean
