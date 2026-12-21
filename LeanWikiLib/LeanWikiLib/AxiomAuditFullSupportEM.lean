import LeanWikiLib.OracleLasso.FullSupportEMOracle

/-! # Transitive audit for the fixed-prior EM trajectory and oracle limit -/

#print axioms LeanWikiLib.OracleLasso.FullSupportEM.weight_anti
#print axioms LeanWikiLib.OracleLasso.FullSupportEM.continuous_weight_abs
#print axioms LeanWikiLib.OracleLasso.FullSupportEM.update
#print axioms LeanWikiLib.OracleLasso.FullSupportEM.path
#print axioms LeanWikiLib.OracleLasso.FullSupportEM.first_step
#print axioms LeanWikiLib.OracleLasso.FullSupportEM.update_form
#print axioms LeanWikiLib.OracleLasso.FullSupportEM.abs_update
#print axioms LeanWikiLib.OracleLasso.FullSupportEM.magnitudes
#print axioms LeanWikiLib.OracleLasso.FullSupportEM.continuous_update
#print axioms LeanWikiLib.OracleLasso.FullSupportEM.continuous_path
#print axioms LeanWikiLib.OracleLasso.FullSupportEM.continuous_scalar
#print axioms LeanWikiLib.OracleLasso.FullSupportEM.limit
#print axioms LeanWikiLib.OracleLasso.FullSupportEM.path_tendsto
#print axioms LeanWikiLib.OracleLasso.FullSupportEM.limit_fixed
#print axioms LeanWikiLib.OracleLasso.FullSupportEM.measurable_limit
#print axioms LeanWikiLib.OracleLasso.FullSupportEM.fit
#print axioms LeanWikiLib.OracleLasso.FullSupportEM.measurable_fit
#print axioms LeanWikiLib.OracleLasso.FullSupportEM.null_fit
#print axioms LeanWikiLib.OracleLasso.FullSupportEM.active_path
#print axioms LeanWikiLib.OracleLasso.FullSupportEM.active_fit
#print axioms LeanWikiLib.OracleLasso.FullSupportEM.simultaneous

#print axioms LeanWikiLib.OracleLasso.FullSupportEMOracle.report
#print axioms LeanWikiLib.OracleLasso.FullSupportEMOracle.measurable_report
#print axioms LeanWikiLib.OracleLasso.FullSupportEMOracle.recovery
#print axioms LeanWikiLib.OracleLasso.FullSupportEMOracle.measurable_recovery
#print axioms LeanWikiLib.OracleLasso.FullSupportEMOracle.stable
#print axioms LeanWikiLib.OracleLasso.FullSupportEMOracle.measurable_stable
#print axioms LeanWikiLib.OracleLasso.FullSupportEMOracle.stable_priors
#print axioms LeanWikiLib.OracleLasso.FullSupportEMOracle.activeError
#print axioms LeanWikiLib.OracleLasso.FullSupportEMOracle.active_bound
#print axioms LeanWikiLib.OracleLasso.FullSupportEMOracle.oracle
#print axioms LeanWikiLib.OracleLasso.FullSupportEMOracle.oracle_of_stable
#print axioms LeanWikiLib.OracleLasso.FullSupportEMOracle.exists_trajectory_oracle
#print axioms LeanWikiLib.OracleLasso.FullSupportEMOracle.exists_limit_oracle
