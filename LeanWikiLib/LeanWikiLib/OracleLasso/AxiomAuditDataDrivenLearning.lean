/-
Copyright (c) 2026 glm-oracle contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glm-oracle
-/
import LeanWikiLib.OracleLasso.DataDrivenLearning
import LeanWikiLib.OracleLasso.EmWeightBridge

/-!
Axiom audit for data-driven ECME learning and Lipschitz weight-error transfer.
-/

#print axioms OracleLasso.DataDrivenLearning.concreteLearningRule_emECME
#print axioms OracleLasso.DataDrivenLearning.learningConsistencyObligation_holds
#print axioms OracleLasso.DataDrivenLearning.emECME_meets_estimated_scales
#print axioms OracleLasso.DataDrivenLearning.scalesFromPilots_stricter_than_trueUniversal
#print axioms OracleLasso.DataDrivenLearning.learnedWeight_meets_trueUniversal
#print axioms OracleLasso.EmWeightBridge.uniformWeightError_le_of_uniformPilotError
#print axioms OracleLasso.EmWeightBridge.uniformWeightError_lt_of_uniformPilotError_div
