# [INFRA] Repair Lean verification workflow and axiom audit

## Mathematical objective

Restore remote Lean verification for LeanWiki: every PR and every push to `main` must compile all `LeanWikiLib` modules and transitively audit axioms, accepting only `propext`, `Classical.choice`, and `Quot.sound`.

## Assumptions

- Toolchain: Lean `v4.37.0-rc1` (see `LeanWikiLib/lean-toolchain`).
- Mathlib pinned via Tau Ceti / lake-manifest (Mathlib rev `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` at time of repair).
- Existing workflow design on `origin/ci/lean-verification` is the intended infrastructure (not a parallel redesign).

## Scientific motivation

Without green remote CI, formalized results cannot complete the Mandatory Research Delivery Protocol (local verification alone is insufficient for full delivery).

## Dependencies

- Prior failing Actions run: https://github.com/ljofreflor/lean-wiki/actions/runs/48128801093
- Branch with repair: `infra/lean-ci-repair` @ `8c757930562357eadc88327d559361d4ef72e317`

## Acceptance criteria

- [ ] `.github/workflows/lean-verification.yml` runs on `pull_request` and `push` to `main`
- [ ] `scripts/verify-lean.sh` builds all modules and runs the axiom auditor
- [ ] `ci/AuditAxioms.lean` elaborates (`Nat`-annotated counters; no `MessageData` inference failure)
- [ ] No `sorry` / `admit` in verified modules
- [ ] Remote CI green on the repair PR
- [ ] `AGENTS.md` contains Mandatory Research Delivery Protocol

## Verification evidence

- Local commit on `infra/lean-ci-repair`: `8c75793`
- Root cause: unannotated `let mut count := 0` inferred as `MessageData` after heavy imports (`OfNat MessageData 0`, `HAdd MessageData ℕ MessageData`) while `lake build` itself succeeded
- Push/issue creation blocked for EMU account `leonardo-jofre_csld1` (pull-only on this repo)

## Remaining limitations

Full end-to-end remote green status awaits push with write-capable credentials for `ljofreflor/lean-wiki`. Library growth may require further timeout tuning beyond 120 minutes.
