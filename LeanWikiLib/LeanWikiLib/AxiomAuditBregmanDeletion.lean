/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.Optimization.BregmanDeletion
import LeanWikiLib.Optimization.MonotoneThresholding
import LeanWikiLib.Optimization.GreedyCardinality
import LeanWikiLib.Optimization.ApproximateArgmin

/-!
Axiom audit for monotone thresholding / Bregman / greedy / approximate M-step cores.
-/

#print axioms LeanWikiLib.Optimization.BregmanDeletion.weightedAbs_deletion_eq_bregman
#print axioms LeanWikiLib.Optimization.BregmanDeletion.orthogonal_deletion_cost
#print axioms LeanWikiLib.Optimization.BregmanDeletion.bregman_orthogonalQuadratic
#print axioms LeanWikiLib.Optimization.MonotoneThresholding.gem_nondecreasing_of_accepted
#print axioms LeanWikiLib.Optimization.MonotoneThresholding.eta_sum_G_le_telescope
#print axioms LeanWikiLib.Optimization.MonotoneThresholding.summableImprovement_of_telescope
#print axioms LeanWikiLib.Optimization.GreedyCardinality.MaxCardinalityGreedyGoal_holds
#print axioms LeanWikiLib.Optimization.ApproximateArgmin.isWeightedAbsMin_of_tendsto_approx
