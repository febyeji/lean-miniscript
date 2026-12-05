# Repository Instructions

## Lean Work

- Run `lake build --wfail` after changing Lean code.
- Keep proof claims aligned with what the Lean files actually prove.
- If a change leaves `sorry`, `admit`, or a new axiom in place, mention the
  exact scope and reason in the commit body or PR body.
- Prefer recording unfinished theorem work in comments with a `TODO(...)`
  prefix when a declaration does not need to exist yet.

## Commits

- Use `<type>(<scope>): <imperative verb> <what changed>`. CI checks the
  [allowed types](scripts/ci/checks.py).
- Add a concise body when useful. Explain rationale and tradeoffs to the user.

## Boundaries

- Changes land through pull requests against `main`.
- `lean-toolchain`, `lake-manifest.json`, the `lean_hash160` revision in
  `lakefile.lean`, and the Bitcoin Core revision pinned in
  `.github/workflows/ci.yml` change only when the task asks for it. Label
  those PRs `pin-update`.
- Regenerate fixtures only through the `scripts/generate_*` generators, and
  name the generator and pinned source in the commit body.
- Follow the [verification rules](AI_USAGE.md#verification-rules) for AI-written proofs.
