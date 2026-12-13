import LeanWikiLib.Statistics.ScaleFamilyOracle

/-! Axiom audit: scale-family EM — integration-by-parts weight bound, H-step bracket,
whole-trajectory oracle property (lean-wiki #31). -/

#print axioms LeanWikiLib.Shrinkage.ScaleFamilyEM.tilt_identity
#print axioms LeanWikiLib.Shrinkage.ScaleFamilyEM.tendsto_boundary_zero
#print axioms LeanWikiLib.Shrinkage.ScaleFamilyEM.BaseLaw.identity
#print axioms LeanWikiLib.Shrinkage.ScaleFamilyEM.BaseLaw.mul_scaleWeight_le
#print axioms LeanWikiLib.Shrinkage.ScaleFamilyEM.BaseLaw.psiMom_div
#print axioms LeanWikiLib.Shrinkage.ScaleFamilyEM.BaseLaw.nullRatio_pos
#print axioms LeanWikiLib.Shrinkage.ScaleFamilyEM.scaleWeight_eq_posteriorMean
#print axioms LeanWikiLib.Shrinkage.ScaleFamilyEM.scaleWeight_gamma
#print axioms LeanWikiLib.Shrinkage.ScaleFamilyEM.nullRatio_gamma
#print axioms LeanWikiLib.Shrinkage.ScaleFamilyEM.baseLaw_gamma
#print axioms LeanWikiLib.Shrinkage.ScaleFamilyEM.mTerm_self
#print axioms LeanWikiLib.Shrinkage.ScaleFamilyEM.mTerm_anti
#print axioms LeanWikiLib.Shrinkage.ScaleFamilyEM.mStep_lower
#print axioms LeanWikiLib.Shrinkage.ScaleFamilyEM.mStep_upper
#print axioms LeanWikiLib.Shrinkage.ScaleFamilyEM.mStep_unique
#print axioms LeanWikiLib.Shrinkage.ScaleFamilyEM.fixedPoint_identity
#print axioms LeanWikiLib.Shrinkage.ScaleFamilyEM.fixedPoint_bracket
#print axioms LeanWikiLib.Shrinkage.ScaleFamilyEM.isMStep_gamma_hStep
#print axioms LeanWikiLib.Shrinkage.ScaleFamilyEM.isMStep_gamma_iff
#print axioms LeanWikiLib.Shrinkage.ScaleFamilyEMInvariant.trajectory_oracle
#print axioms LeanWikiLib.Shrinkage.ScaleFamilyEMInvariant.trajectory_bias
#print axioms LeanWikiLib.Shrinkage.ScaleFamilyEMInvariant.scaleEM_trajectory_oracle
#print axioms LeanWikiLib.Shrinkage.ScaleFamilyEMInvariant.exists_gammaTrajectory
#print axioms LeanWikiLib.Shrinkage.ScaleFamilyEMInvariant.fixedPoint_zero_le
#print axioms LeanWikiLib.Shrinkage.ScaleFamilyEMInvariant.fixedPoint_falsePositive
#print axioms LeanWikiLib.Statistics.ScaleFamilyOracle.oracleEvent_superset
#print axioms LeanWikiLib.Statistics.ScaleFamilyOracle.tendsto_prob_oracleEvent
#print axioms LeanWikiLib.Statistics.ScaleFamilyOracle.tendsto_sqrt_n_bias
