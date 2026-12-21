/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.OracleLasso.PilotBudgetWindow

/-!
Axiom audit for the pilot-start GEM budget against the endogenous window.
-/

#print axioms OracleLasso.PilotBudgetWindow.half_sq_le_pilotGap
#print axioms OracleLasso.PilotBudgetWindow.pilotGap_of_lt
#print axioms OracleLasso.PilotBudgetWindow.abs_softThreshold_of_lt
#print axioms OracleLasso.PilotBudgetWindow.improvementBudget_pilot_eq_sum
#print axioms OracleLasso.PilotBudgetWindow.improvementBudget_pilot_ge
#print axioms OracleLasso.PilotBudgetWindow.dcost_softThreshold_le_pilotGap
#print axioms OracleLasso.PilotBudgetWindow.inactiveCost_le_improvementBudget_pilot
#print axioms OracleLasso.PilotBudgetWindow.monotoneDeletionCertificate_pilot
#print axioms OracleLasso.PilotBudgetWindow.pilot_overdeletion
