/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.Optimization.DualRescaling
import LeanWikiLib.Statistics.BoundedScaleSelection

/-! Axiom audit: dual surrogates under rescaling and bounded-class selection invariance. -/

open LeanWikiLib.Optimization.DualRescaling
open LeanWikiLib.Statistics.BoundedScaleSelection

#print axioms isMajorant_rescale_iff
#print axioms concaveConjugate_rescale
#print axioms concaveConjugate_congr
#print axioms concaveConjugate_dilation_of_invariant
#print axioms le_intercept_of_invariant
#print axioms isMajorant_iff_of_invariant
#print axioms tangent_weight_eq_zero_of_invariant
#print axioms scaleInvariant_l0
#print axioms excluded_rescale_anti
#print axioms excluded_of_ramp
#print axioms not_excluded_of_lt
#print axioms classSelected_of_window
#print axioms tendsto_prob_classSelected
#print axioms ramp_of_concave
#print axioms logPen_zero
#print axioms logPen_mono
#print axioms logPen_concave
#print axioms logPen_window
#print axioms tendsto_prob_classSelected_logPen
