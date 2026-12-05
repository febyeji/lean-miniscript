# AI Usage Guide

## Acceptable Uses

Use AI to write, review, refactor, and search Lean code and proofs. Check
AI summaries of external specifications against primary sources.

## Verification Rules

- Before publishing or submitting a proof claim, review the final diff.
  Read the theorem statement and check that its conclusion and assumptions
  support the claimed Miniscript property.
- A complete proof builds and uses no `sorry`, `admit`, placeholder axiom,
  or hidden assumption. For build and disclosure requirements, see
  [Lean Work](AGENTS.md#lean-work).

## Commit Hygiene

- Keep AI-assisted changes small enough to review.
- Keep generated proof terms close to the theorem statements they prove.
