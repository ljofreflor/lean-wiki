# Oracle theory of weighted and hierarchical LASSO (`LeanWikiLib.OracleLasso`)

**Status:** migrated library; build and axiom audit pending in CI on this branch (see the PR).

## Provenance

These modules were written for the `glm-oracle` research project and compiled there against pinned LeanWiki revisions. Under the repository architecture in `AGENTS.md` (LeanWiki is the only repository with Lean code), they were moved here unchanged except for two mechanical renames:

- module paths `GlmOracle.X` became `LeanWikiLib.OracleLasso.X`;
- the top-level namespace `GlmOracle` became `OracleLasso` (so a declaration `GlmOracle.A.b` is now `OracleLasso.A.b`).

Source revision: glm-oracle `main` at `d794f57` (91 files: 64 library modules and 27 `AxiomAudit*` modules; 984 declarations by a static count). glm-oracle CI had compiled these modules and audited their axioms (only `propext`, `Classical.choice`, `Quot.sound`) on that revision (run 48931872584).

## Mathematical content

Oracle properties of coefficient-specific LASSO penalties with prior-induced weights: weighted-LASSO stability and fixed points, EM weights for Laplace-rate mixtures, beta-min and separation conditions, monotone-threshold and generalized EM, oracle transfer of limiting laws, prior feasibility, sensitivity and asymptotics, data-driven and empirical-Bayes scales, impossibility results (bounded weights, one-step), and NPMLE of Laplace and Laplace–Gaussian mixtures (finite mixtures, sample consistency, population uniqueness, measurable selectors, Gibbs, shift, location, misspecification, split, foreign and inactive pilots).

Modules: `BetaMin`, `BoundedWeightImpossibility`, `ConcreteLearning`, `DataDrivenLearning`, `DataDrivenScales`, `Dimensionality`, `EmContractivity`, `EmCouple`, `EmCoupleLearned`, `EmFixedPoint`, `EmInvariant`, `EmIterateSupport`, `EmLocalStability`, `EmOracleWeight`, `EmSupportIdentification`, `EmWeightBetaMinGaussian`, `EmWeightBridge`, `EmWeightCertificateObstruction`, `EmWeightDataDependentGaussian`, `EmWeightGemCouple`, `EmWeightLearnedGemCouple`, `EmWeightMisspecGaussian`, `EmWeightNearGapGaussian`, `EmWeightNullGaussian`, `EmWeightScaleLearnedGaussian`, `EmWeightTiltedOddsGaussian`, `EmWeightTwoPointGaussian`, `EmpiricalBayesLearning`, `EndogenousBetaMin`, `EndogenousSeparationGaussian`, `GemBudgetSeparation`, `GemBudgetSeparationGaussian`, `IntrinsicThresholdMStep`, `InverseDesign`, `JointActiveL2`, `LearnOracleAdaptive`, `LearnOracleAdaptiveLimit`, `LearnOracleSupport`, `MixtureRates`, `MonotoneThresholdEM`, `NpmleFiniteMixture`, `NpmleGaussConv`, `NpmleGaussConvForeign`, `NpmleGaussConvGibbs`, `NpmleGaussConvInactive`, `NpmleGaussConvLocation`, `NpmleGaussConvMisspec`, `NpmleGaussConvShift`, `NpmleGaussConvSplit`, `NpmleMeasurableSelector`, `NpmlePopulationUnique`, `NpmleSampleConsistency`, `OneStepImpossibility`, `OracleLearning`, `OracleMomentProblem`, `OracleTransfer`, `OracleTransferMeasure`, `OracleTransferOp`, `OracleTransferProb`, `Originality`, `PriorAsymptotics`, `PriorFeasibility`, `PriorSensitivity`, `SourceOracle`.

## Deduplication

A static scan found no declaration name shared with the rest of LeanWiki. Modules that restate LeanWiki results for the project (for example the `NpmleGaussConv*` modules over `Probability/LaplaceGaussMixture*`) are kept until a semantic audit confirms they add nothing; they are candidates for consolidation.
