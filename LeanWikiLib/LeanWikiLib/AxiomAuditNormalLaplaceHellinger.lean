import LeanWikiLib.Probability.NormalLaplaceHellinger

/-! # Transitive axiom audit for Hellinger affinity and KL separation -/

open LeanWikiLib.Probability.HellingerAffinity

#print axioms PositiveDensity
#print axioms affinity
#print axioms densityKL
#print axioms PositiveDensity.integrable
#print axioms integrable_affinity
#print axioms affinity_pos
#print axioms affinity_le_one
#print axioms bounded_test_cs
#print axioms integrable_densityKL_of_lower
#print axioms neg_two_log_affinity_le_kl
#print axioms bounded_test_affinity
#print axioms bounded_test_bounds

open LeanWikiLib.Probability.LaplaceGaussianConvolution

#print axioms gaussian_null_density
#print axioms twoRate_gaussian_floor
#print axioms twoRate_positive_density
#print axioms integrable_twoRate_null_kl
#print axioms twoRate_hellinger_kl
