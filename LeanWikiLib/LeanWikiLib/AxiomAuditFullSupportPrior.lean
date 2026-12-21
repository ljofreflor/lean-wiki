import LeanWikiLib.OracleLasso.FullSupportPrior

/-! # Transitive audit of full-support oracle priors -/

#print axioms LeanWikiLib.Probability.FullSupportMoments.ray
#print axioms LeanWikiLib.Probability.FullSupportMoments.regular
#print axioms LeanWikiLib.Probability.FullSupportMoments.full
#print axioms LeanWikiLib.Probability.FullSupportMoments.background
#print axioms LeanWikiLib.Probability.FullSupportMoments.regular.finite
#print axioms LeanWikiLib.Probability.FullSupportMoments.regular.positive
#print axioms LeanWikiLib.Probability.FullSupportMoments.regular.restrict
#print axioms LeanWikiLib.Probability.FullSupportMoments.regular.scale
#print axioms LeanWikiLib.Probability.FullSupportMoments.regular.add
#print axioms LeanWikiLib.Probability.FullSupportMoments.background_regular
#print axioms LeanWikiLib.Probability.FullSupportMoments.background_dominates
#print axioms LeanWikiLib.Probability.FullSupportMoments.ray_open
#print axioms LeanWikiLib.Probability.FullSupportMoments.full.interval
#print axioms LeanWikiLib.Probability.FullSupportMoments.unitMass
#print axioms LeanWikiLib.Probability.FullSupportMoments.normalize
#print axioms LeanWikiLib.Probability.FullSupportMoments.spread
#print axioms LeanWikiLib.Probability.FullSupportMoments.add_scaled
#print axioms LeanWikiLib.Probability.FullSupportMoments.fill
#print axioms LeanWikiLib.Probability.FullSupportMoments.full_of_two

#print axioms LeanWikiLib.OracleLasso.FullSupportPrior.tilt
#print axioms LeanWikiLib.OracleLasso.FullSupportPrior.moment
#print axioms LeanWikiLib.OracleLasso.FullSupportPrior.weight
#print axioms LeanWikiLib.OracleLasso.FullSupportPrior.tilt_integrable
#print axioms LeanWikiLib.OracleLasso.FullSupportPrior.moment_pos
#print axioms LeanWikiLib.OracleLasso.FullSupportPrior.weight_pos
#print axioms LeanWikiLib.OracleLasso.FullSupportPrior.test
#print axioms LeanWikiLib.OracleLasso.FullSupportPrior.test_integrable
#print axioms LeanWikiLib.OracleLasso.FullSupportPrior.test_integral
#print axioms LeanWikiLib.OracleLasso.FullSupportPrior.test_anti
#print axioms LeanWikiLib.OracleLasso.FullSupportPrior.test_mono
#print axioms LeanWikiLib.OracleLasso.FullSupportPrior.test_pair
#print axioms LeanWikiLib.OracleLasso.FullSupportPrior.admissible
#print axioms LeanWikiLib.OracleLasso.FullSupportPrior.exists_full
#print axioms LeanWikiLib.OracleLasso.FullSupportPrior.budget
#print axioms LeanWikiLib.OracleLasso.FullSupportPrior.oracle_sequence
#print axioms LeanWikiLib.OracleLasso.FullSupportPrior.estimate
#print axioms LeanWikiLib.OracleLasso.FullSupportPrior.measurable_estimate
#print axioms LeanWikiLib.OracleLasso.FullSupportPrior.support_bias
#print axioms LeanWikiLib.OracleLasso.FullSupportPrior.success
#print axioms LeanWikiLib.OracleLasso.FullSupportPrior.measurable_success
#print axioms LeanWikiLib.OracleLasso.FullSupportPrior.success_of_noise
#print axioms LeanWikiLib.OracleLasso.FullSupportPrior.gaussian_oracle
#print axioms LeanWikiLib.OracleLasso.FullSupportPrior.radius
#print axioms LeanWikiLib.OracleLasso.FullSupportPrior.explicit_selection
