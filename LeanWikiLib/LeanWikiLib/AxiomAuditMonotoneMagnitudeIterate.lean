/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.Optimization.MonotoneMagnitudeIterate

/-!
Axiom audit for monotone soft-threshold magnitude iteration.
-/

#print axioms LeanWikiLib.Optimization.MonotoneMagnitudeIterate.magnitudeStep_mono
#print axioms LeanWikiLib.Optimization.MonotoneMagnitudeIterate.magnitudeIter_from_z_antitone
#print axioms LeanWikiLib.Optimization.MonotoneMagnitudeIterate.tendsto_magnitudeIter_from_z
#print axioms LeanWikiLib.Optimization.MonotoneMagnitudeIterate.isFixedPt_greatestMagnitudeLimit
#print axioms LeanWikiLib.Optimization.MonotoneMagnitudeIterate.fixedPoint_le_greatestMagnitudeLimit
#print axioms LeanWikiLib.Optimization.MonotoneMagnitudeIterate.magnitudeIter_from_zero_monotone
#print axioms LeanWikiLib.Optimization.MonotoneMagnitudeIterate.tendsto_magnitudeIter_from_zero
#print axioms LeanWikiLib.Optimization.MonotoneMagnitudeIterate.isFixedPt_leastMagnitudeLimit
#print axioms LeanWikiLib.Optimization.MonotoneMagnitudeIterate.leastMagnitudeLimit_le_fixedPoint
#print axioms LeanWikiLib.Optimization.MonotoneMagnitudeIterate.leastMagnitudeLimit_le_greatest
