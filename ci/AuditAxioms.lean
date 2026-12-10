import Lean

/- Appended to the generated imports of every LeanWikiLib module.
   Audit by declaration origin, independently of its namespace. -/
open Lean Elab Command

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  -- Explicit `Nat` annotations prevent `0` from being elaborated as `MessageData`
  -- after heavy library imports (failure mode of CI run 48128801093).
  let mut count : Nat := 0
  let mut failures : Nat := 0
  for (decl, _) in env.constants do
    if let some idx := env.getModuleIdxFor? decl then
      if let some mod := env.allImportedModuleNames[idx.toNat]? then
        if (`LeanWikiLib).isPrefixOf mod then
          count := count + 1
          let axs ← Lean.collectAxioms decl
          for ax in axs do
            unless allowed.contains ax do
              failures := failures + 1
              logError m!"{mod}: {decl} depends on forbidden axiom {ax}"
  if count == 0 then
    throwError "Axiom audit did not find LeanWikiLib declarations."
  if failures > 0 then
    throwError m!"Axiom audit failed: {failures} forbidden dependencies."
  logInfo m!"Axiom audit passed: {count} LeanWikiLib declarations."
