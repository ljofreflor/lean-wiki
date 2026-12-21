import LeanWikiLib.OracleLasso.VariationalPrior

/-! # Transitive audit of constrained variational selection -/

#print axioms LeanWikiLib.Optimization.SimplexSelection.energy
#print axioms LeanWikiLib.Optimization.SimplexSelection.oracle
#print axioms LeanWikiLib.Optimization.SimplexSelection.oracle_exists
#print axioms LeanWikiLib.Optimization.SimplexSelection.step
#print axioms LeanWikiLib.Optimization.SimplexSelection.update
#print axioms LeanWikiLib.Optimization.SimplexSelection.step_mem
#print axioms LeanWikiLib.Optimization.SimplexSelection.update_mem
#print axioms LeanWikiLib.Optimization.SimplexSelection.energy_le_one
#print axioms LeanWikiLib.Optimization.SimplexSelection.coordinate_gap
#print axioms LeanWikiLib.Optimization.SimplexSelection.unique_min
#print axioms LeanWikiLib.Optimization.SimplexSelection.descent
#print axioms LeanWikiLib.Optimization.SimplexSelection.gap_rate
#print axioms LeanWikiLib.Optimization.SimplexSelection.tendsto_min
#print axioms LeanWikiLib.Optimization.SimplexSelection.run_exists

#print axioms LeanWikiLib.OracleLasso.VariationalPrior.score
#print axioms LeanWikiLib.OracleLasso.VariationalPrior.score_eq
#print axioms LeanWikiLib.OracleLasso.VariationalPrior.score_anti
#print axioms LeanWikiLib.OracleLasso.VariationalPrior.first_pos
#print axioms LeanWikiLib.OracleLasso.VariationalPrior.feasible
#print axioms LeanWikiLib.OracleLasso.VariationalPrior.compact_feasible
#print axioms LeanWikiLib.OracleLasso.VariationalPrior.convex_feasible
#print axioms LeanWikiLib.OracleLasso.VariationalPrior.unique_prior
#print axioms LeanWikiLib.OracleLasso.VariationalPrior.weight_regions
#print axioms LeanWikiLib.OracleLasso.VariationalPrior.from_any_start
#print axioms LeanWikiLib.OracleLasso.VariationalPrior.exists_grid
#print axioms LeanWikiLib.OracleLasso.VariationalPrior.support_bias
#print axioms LeanWikiLib.OracleLasso.VariationalPrior.active_limit
#print axioms LeanWikiLib.OracleLasso.VariationalPrior.exact_support
#print axioms LeanWikiLib.OracleLasso.VariationalPrior.estimate
#print axioms LeanWikiLib.OracleLasso.VariationalPrior.measurable_estimate
#print axioms LeanWikiLib.OracleLasso.VariationalPrior.measurable_success
#print axioms LeanWikiLib.OracleLasso.VariationalPrior.gaussian_selection
