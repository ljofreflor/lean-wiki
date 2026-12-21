import Lean

/- This file is appended to generated imports for every local Lean module.
   Identify declarations by their originating module, not their namespace. -/
open Lean Elab Command

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  -- Explicit `Nat` annotations prevent `0` from being elaborated as `MessageData`
  -- after heavy library imports (failure mode of CI run 48128533022).
  let mut projectCount : Nat := 0
  let mut wikiCount : Nat := 0
  let mut failures : Nat := 0
  for (decl, _) in env.constants do
    if let some idx := env.getModuleIdxFor? decl then
      if let some mod := env.allImportedModuleNames[idx.toNat]? then
        let inProject := (`GlmOracle).isPrefixOf mod
        let inWiki := (`LeanWikiLib).isPrefixOf mod
        if inProject || inWiki then
          if inProject then
            projectCount := projectCount + 1
          if inWiki then
            wikiCount := wikiCount + 1
          let axs ← Lean.collectAxioms decl
          for ax in axs do
            unless allowed.contains ax do
              failures := failures + 1
              logError m!"{mod}: {decl} depends on forbidden axiom {ax}"
  if projectCount == 0 || wikiCount == 0 then
    throwError "Axiom audit did not find declarations in both required libraries."
  if failures > 0 then
    throwError m!"Axiom audit failed: {failures} forbidden dependencies."
  logInfo m!"Axiom audit passed: {projectCount} GlmOracle and {wikiCount} LeanWikiLib declarations."
