# Source coverage

The goal is a readable counterpart for **every Lean file** in the [14 source archives](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html), including helpers and build entry points. Scope is tracked per original path. A translation can cover several modules, and a long module can split into several lessons.

| Scope | Files | Lines |
| --- | ---: | ---: |
| All archived Lean source | 100,481 | 14,588,931 |
| Reachable from the 56 proof entry points | 100,327 | 14,577,554 |
| Outside those import trees | 154 | 11,377 |

There are **39,600 distinct file contents** by SHA-256. The [compressed inventory](data/source-files.tsv.gz) lists each project, module, archive, newline count, file digest and direct project imports. To locate a file and all its identical copies, run `python3 scripts/inventory.py --copies project-11 P.M06157` from the repository root. Use Python 3.11 or later. Recreate the index from local archives with `python3 scripts/inventory.py --rebuild ARCHIVE_DIR`. The script verifies the hashes before reading each archive.

## Two ways to read a proof

The [proof library](Edition/) retains the Lean proof text with reversible renamings, import edits, indentation adjustments and opening explanations. It shares a file across projects only when its imports agree all the way down. The [per-proof table](Edition/STATUS.md) tracks all 56 entry points. The [coverage bar](README.md) counts original paths that can be recovered from these drafts, including the unchanged statements.

The separate teaching drafts below reorganize selected proofs around the mathematics. Their counts can overlap with the library. Never add the two totals.

## Drafts covering entire source passages

There are **205 whole-file drafts**. The [56 entry files](EntryPoints/) show how published targets connect to their imported results. The following **149** project 11 files have reading drafts for every declaration. This conservative count excludes partial translations, generalized arguments and duplicates in other projects. **No file has been marked checked.** For that status we require a build, a comparison against the original declarations and a review of the explanation.

| Original module | Reading edition |
| --- | --- |
| P.M02305 | [Assembling the local estimate](Integration/LocalEstimate.lean) |
| P.M02479 | [Encoded points and factor polynomials](EffectiveRoth/PointWeights.lean) |
| P.M03202 | [Support under power substitution](RationalAbc/Weights/Substitution.lean) |
| P.M03901 | [Prime selection](RationalAbc/WeightedPoint/Selection.lean) and [terminal contradiction](RationalAbc/WeightedPoint.lean) |
| P.M06157 | [Height estimates](RationalAbc/Height.lean) |
| P.M06486 | [Homogenization, coefficient recovery and degree bounds](MordellPlaneCurves/Arith/PolynomialHeights.lean) |
| P.M07083 | [Positive-input bounds from two-stage prime selection and a witness](EffectiveRoth/PrimeContradiction.lean) |
| P.M07410 | [Discretizing the weights and keeping the factor margin](RationalAbc/Fixed/Choices.lean) |
| P.M09440 | [Transporting weights through evaluation](RationalAbc/Weights/Frame.lean) |
| P.M09888 | [Building the weighted model from the norm denominator bound](MordellPlaneCurves/ModelAssembly.lean) |
| P.M09895 | [Scales and slots](RationalAbc/PreliminaryBounds.lean) · [Stage tests](RationalAbc/PreliminarySelection.lean) · [Full grid](RationalAbc/Product/GridTransfers.lean) · [Expanded point](RationalAbc/Fixed/Data.lean) · [Embedding](RationalAbc/TerminalReduction.lean) |
| P.M10111 | [Grid blocks and weights of an operator polynomial](Integration/GridBlocks.lean) |
| P.M10113 | [First-stage membership](RationalAbc/Membership/FirstStage.lean) |
| P.M10991 | [Carry polynomials for the second Witt coordinate](MordellPlaneCurves/Arith/WeightedHomogeneous.lean) |
| P.M10993 | [Function-field genus and the cubic-exponent bound](MordellPlaneCurves/Basic.lean) |
| P.M11173 | [Reduction to positive coprime inputs](EffectiveRoth/PositiveReduction.lean) |
| P.M12122 | [Harmonic estimate](RationalAbc/Harmonic.lean) |
| P.M12917 | [Factor membership by Taylor expansion](RationalAbc/Membership/FactorMembership.lean) |
| P.M13026 | [Algebraic dependence in a polynomial extension](RationalAbc/Elimination/PolynomialDependence.lean) |
| P.M13230 | [Embedding and total weight](RationalAbc/ProductWeights.lean) · [Product construction](RationalAbc/ProductExtension.lean) |
| P.M13441 | [Transfer to congruent integer points](RationalAbc/LocalEstimate/Transfer.lean) |
| P.M13835 | [A Gaussian slab bound](RationalAbc/LocalEstimate/Slab.lean) |
| P.M13979 | [Homogenized error and the Liouville bound](EffectiveRoth/Approximation.lean) |
| P.M14468 | [Height estimates for the grid coordinates](RationalAbc/Fixed/Data.lean) |
| P.M14500 | [Coordinate variables](RationalAbc/Weights/Frame.lean) and [Witt expansion and truncation](RationalAbc/Auxiliary/Calculus.lean) |
| P.M16142 | [Length bounds for translated thresholds](Integration/LiftThresholdBounds.lean) |
| P.M17311 | [Derivatives of powers of an ideal](RationalAbc/Elimination/IdealPowerDerivative.lean) |
| P.M19226 | [Saturation and independence of polynomial iterates](RationalAbc/Elimination/SaturatedIterateDeterminant.lean) |
| P.M19983 | [Computability of arithmetic operations on natural numbers](EffectiveRoth/Computability.lean) |
| P.M20129 | [Monotonicity of the recursive grid bound](RationalAbc/PreliminaryBounds.lean) |
| P.M20280 | [Reducing a finite-dimensional subspace](RationalAbc/Elimination/SubspaceReduction.lean) |
| P.M20366 | [Differentiation and the product differential equation](MordellPlaneCurves/Arith/PolynomialHeights.lean) |
| P.M20664 | [Slack, grid order and counting bounds](RationalAbc/PreliminaryBounds.lean) |
| P.M21505 | [The regular representation on strict weight sublevels](RationalAbc/Elimination/StrictRegularRepresentation.lean) and [convolution](RationalAbc/Elimination/WittRepresentationConvolution.lean) |
| P.M21827 | [Power substitutions on monomials](RationalAbc/Certificates/Lift.lean) |
| P.M26744 | [Bidegrees of Witt monomials](RationalAbc/Certificates/Bidegree.lean) |
| P.M26972 | [Lift a homogeneous form at level zero](RationalAbc/Elimination/HomogeneousLiftLevelZero.lean) |
| P.M28370 | [Loss in one coordinate of a shifted box](Integration/CoordinateKernel.lean) |
| P.M28573 | [Transferring powers of lifted factors](RationalAbc/Transfers/Factor.lean) |
| P.M29167 | [Dehomogenization of squarefree binary forms](EffectiveRoth/Dehomogenize.lean) |
| P.M29515 | [The derivative ideal and its weight components](RationalAbc/Certificates/Ideal.lean) |
| P.M29764 | [Partial derivatives of weighted homogeneous polynomials](MordellPlaneCurves/Arith/WeightedHomogeneous.lean) |
| P.M29792 | [Auxiliary polynomial](RationalAbc/Auxiliary.lean) and [certificate family](RationalAbc/Certificates.lean) |
| P.M30137 | [Homogeneous Sylvester determinants and nonzero resultants](EffectiveRoth/Resultant.lean) |
| P.M30284 | [From common vanishing to a translated span](RationalAbc/LocalEstimate/TranslatedSpan.lean) |
| P.M30838 | [Extract an irreducible factor](RationalAbc/Elimination/IrreducibleFactor.lean) |
| P.M31342 | [Unique remainders for weighted monic generators](RationalAbc/Elimination/BoxRemainder.lean) |
| P.M32309 | [Product density and truncation of Gaussian pairs](RationalAbc/LocalEstimate/Density.lean) |
| P.M33124 | [Admissible parameters for the binary witness](EffectiveRoth/WitnessParameters.lean) |
| P.M33131 | [Budget estimates](RationalAbc/Product/Budget.lean) · [Loss rate](RationalAbc/Terminal/Upper.lean) · [Slot depth](RationalAbc/Transfers/Centered.lean) |
| P.M34782 | [Ordered product of the projection factors](Integration/ProjectionFactors.lean) |
| P.M34862 | [Second-stage membership](RationalAbc/Membership/SecondStage.lean) |
| P.M35500 | [Nonnegative height](RationalAbc/PrimeSelection.lean) · [Evaluation bound](RationalAbc/Fixed/Data.lean) |
| P.M35664 | [Harmonic balance for the certificate family](RationalAbc/Weights/CertificateScale.lean) |
| P.M36259 | [Commute a slot slice with translation](RationalAbc/Elimination/SlotSlice.lean) |
| P.M36453 | [Witt coordinate polynomials](Integration/WittCoordinates.lean) |
| P.M36572 | [Translate on the complementary coordinates](RationalAbc/Elimination/ComplementTranslation.lean) |
| P.M36846 | [Bounded-degree coefficients in homogeneous ideal membership](MordellPlaneCurves/Arith/WeightedHomogeneous.lean) |
| P.M37136 | [Bounding the weight of a box remainder](RationalAbc/Elimination/WeightedRemainder.lean) |
| P.M38082 | [Choosing a nonvanishing shear direction](EffectiveRoth/ShearChoice.lean) |
| P.M38660 | [Inner and shifted Gaussian boxes](RationalAbc/LocalEstimate/Boxes.lean) |
| P.M39999 | [Eliminate one variable from a polynomial pair](RationalAbc/Elimination/EliminateVariable.lean) |
| P.M40343 | [Admissibility of the expanded data](RationalAbc/Fixed/Data.lean) |
| P.M41035 | [Weights under substitution](RationalAbc/Membership/SubstitutionWeights.lean) |
| P.M41697 | [Definitions of both stages](Integration/Predicates.lean) |
| P.M42112 | [Single-coordinate Witt evaluation and prime shifts](RationalAbc/Elimination/SingleCoordinateWitt.lean) |
| P.M42316 | [Two decompositions of a binary form](RationalAbc/Membership/BinaryForms.lean) |
| P.M42359 | [Powers of weight spaces and the null filtration](RationalAbc/Product/Powers.lean) |
| P.M42692 | [Vanishing in three frames](RationalAbc/Auxiliary/Vanishing.lean) |
| P.M42982 | [Factorization into distinct linear forms over Witt vectors](EffectiveRoth/WittFactorization.lean) |
| P.M43231 | [Finding a stage that witnesses nonvanishing](RationalAbc/TerminalReduction.lean) |
| P.M43350 | [Length surviving the product of shifts](Integration/BoxKernel.lean) |
| P.M44334 | [Preserve downward-closed support](RationalAbc/Elimination/ClosedSupportDerivative.lean) |
| P.M45235 | [Computability of the binary logarithm and Roth cutoffs](EffectiveRoth/Computability.lean) |
| P.M45432 | [Length bounds for a lift](RationalAbc/LocalEstimate/LiftLength.lean) and [original input](Integration/LowWeightProjection.lean) |
| P.M48219 | [Division up to a strict weight cutoff](RationalAbc/LocalEstimate/Division.lean) |
| P.M48633 | [Weights under a Witt matrix](RationalAbc/Weights/Frame.lean) |
| P.M50915 | [Separation and truncation at the local scale](RationalAbc/LocalEstimate/Scale.lean) |
| P.M51868 | [Sylvester rank and degree of the gcd](MordellPlaneCurves/Arith/PolynomialHeights.lean) |
| P.M53202 | [Transferring a polynomial to a coordinate copy](RationalAbc/Transfers/Copy.lean) |
| P.M53227 | [Weighted point from a small radical](RationalAbc/WeightedPoint/PointWeights.lean) |
| P.M53904 | [Frame conditions](RationalAbc/Weights/Coordinates.lean), [vanishing](RationalAbc/Auxiliary/Basic.lean), [family parameters](RationalAbc/Certificates/Family.lean) and [assembly](RationalAbc/Certificates.lean) |
| P.M55470 | [Tracing cell projections to the grid](Integration/CellTrace.lean) |
| P.M55483 | [Certificates at dyadic depths](RationalAbc/Certificates/Family.lean) |
| P.M55705 | [Reducing powers of a polynomial ideal](RationalAbc/Elimination/IdealPowerReduction.lean) |
| P.M56484 | [Vanishing and prime selection](Integration/Vanishing.lean) |
| P.M56978 | [Representatives of the expanded point](RationalAbc/Fixed/Data.lean) |
| P.M57201 | [Clearing differential poles from local expansions](MordellPlaneCurves/PoleClearing.lean) |
| P.M58460 | [Extend the grid criterion to every dimension](RationalAbc/Elimination/MultislotCriterion.lean) |
| P.M58480 | [Size bound](RationalAbc/Size.lean) |
| P.M58491 | [Expanded numerators and denominator exponents](RationalAbc/Fixed/Data.lean) |
| P.M58663 | [Range and cardinality of the prescribed sizes](RationalAbc/RuleSizes.lean) |
| P.M58921 | [Certificate construction](RationalAbc/Certificates/Construction.lean) |
| P.M59357 | [Admissibility](RationalAbc/Parameters.lean) |
| P.M59446 | [Carry terms in Witt addition](RationalAbc/Elimination/ClosedSupportDerivative.lean) |
| P.M59922 | [Size and loss bounds for a fixed system](RationalAbc/Fixed/Data.lean) |
| P.M60500 | [Geometric sums in independent coordinates](RationalAbc/Weights/Geometric.lean) |
| P.M62172 | [Multiplicative coefficients and the adjacent prime shift](RationalAbc/Elimination/WittRepresentationPrimeShift.lean) · [Character coefficients](RationalAbc/Elimination/WittCharacterCoefficients.lean) · [Powers](RationalAbc/Elimination/DerivativePowerSlotSpan.lean) |
| P.M62557 | [Vanishing on a one-slot grid](RationalAbc/Elimination/OneSlotGrid.lean) |
| P.M63695 | [Factorization by prime exponents](RationalAbc/Factorization.lean) |
| P.M64897 | [Isolating a coordinate and tracking exact weights](RationalAbc/Elimination/UnivariateCoordinate.lean) |
| P.M65210 | [Grid extension](RationalAbc/PreliminarySelection.lean) · [Transfers](RationalAbc/Product/GridTransfers.lean) · [Choices](RationalAbc/Fixed/Choices.lean) · [Stage conditions](RationalAbc/Fixed/WellFormed.lean) · [Admissibility](RationalAbc/Fixed/Data.lean) · [Product](RationalAbc/TerminalReduction.lean) · [Cutoff](RationalAbc/ProductCutoff.lean) · [Reduction](RationalAbc/ProductExtension.lean) |
| P.M65367 | [The slot weights are at most one](RationalAbc/Fixed/WellFormed.lean) |
| P.M65465 | [Transfer of weights](RationalAbc/Membership/WeightTransfer.lean) |
| P.M65920 | [Expanding powers of sums of submodules](RationalAbc/Product/Powers.lean) |
| P.M66244 | [A nonzero polynomial with prescribed support](RationalAbc/Weights/Support.lean) |
| P.M66337 | [Counting lattice points in a weighted simplex](RationalAbc/Elimination/WeightedSimplexCount.lean) |
| P.M67705 | [Thresholds](RationalAbc/PreliminarySelection.lean) · [Threshold bounds](RationalAbc/Fixed/WellFormed.lean) · [Grid tests](RationalAbc/Terminal/Grid.lean) · [Rule lengths](RationalAbc/Terminal/Upper.lean) |
| P.M68349 | [Divisibility after differentiation](RationalAbc/Auxiliary/Derivative.lean) |
| P.M68730 | [Lower bound from the surviving box](Integration/RelativeLowerBound.lean) |
| P.M69746 | [Coordinate changes and the coefficient norm](EffectiveRoth/CoordChange.lean) |
| P.M70114 | [Exponential tail for the degree](RationalAbc/Weights/Tail.lean) |
| P.M71072 | [Parameters](RationalAbc/PreliminaryBounds.lean) · [Choices and stage system](RationalAbc/PreliminarySelection.lean) · [Rule test](RationalAbc/Fixed/WellFormed.lean) |
| P.M71398 | [Logarithmic weight bounds at both stages](EffectiveRoth/PointWeights.lean) |
| P.M72643 | [Weighted filtration and a monic relation](RationalAbc/Elimination/WeightedFiltration.lean) |
| P.M73078 | [Splitting and transfer](RationalAbc/Transfers/Relation.lean) · [Shared join lemma](RationalAbc/Transfers/Copy.lean) |
| P.M74499 | [Growth](RationalAbc/Growth.lean) and [explicit cutoff](RationalAbc/Cutoff.lean) |
| P.M74503 | [Strict weighted dimension inequality](RationalAbc/Weights/Dimension.lean) |
| P.M74519 | [Two bounded-degree decompositions of a binary monomial](EffectiveRoth/BinaryForms.lean) |
| P.M76110 | [Upper bound from the translated span](Integration/RelativeUpperBound.lean) |
| P.M76242 | [Sum over excess constraints](RationalAbc/Weights/Excess.lean) |
| P.M76710 | [Degree, linearity and length of coefficient projections](Integration/CoefficientProjections.lean) |
| P.M77181 | [Logarithmic gap](RationalAbc/LogGap.lean) |
| P.M77618 | [Witt coordinate substitution](RationalAbc/Membership/CoordinateSubstitution.lean) |
| P.M79108 | [Weighted binary form bounds from one-stage prime selection and a witness](EffectiveRoth/ValueBounds.lean) |
| P.M81871 | [Integer coefficients of Witt derivatives](RationalAbc/Elimination/WittRepresentationConvolution.lean) and [products of spans](RationalAbc/Elimination/DerivativePowerSlotSpan.lean) |
| P.M82031 | [Degree, weights and index sets](RationalAbc/Weights/Basic.lean) and [harmonic balance](RationalAbc/Harmonic.lean) |
| P.M83101 | [Grid bounds for lifted weights](Integration/LiftWeightBounds.lean) |
| P.M83716 | [Propagating lift errors through lattice words](Integration/LiftWordBounds.lean) |
| P.M84377 | [Divisibility from a gap in the support](RationalAbc/Auxiliary/Divisibility.lean) |
| P.M84465 | [Explicit height for the local estimate](RationalAbc/LocalEstimate/Height.lean) |
| P.M85002 | [Grid extension and elimination](Integration/Elimination.lean) |
| P.M85093 | [Good reduction outside the primes dividing a bounded resultant product](EffectiveRoth/GoodReduction.lean) |
| P.M85644 | [Variable support of divisors](RationalAbc/Elimination/Support.lean) |
| P.M86852 | [Extremal weights in products](RationalAbc/Elimination/ProductWeights.lean) |
| P.M86911 | [Cutoff reduction](RationalAbc/Reduction.lean) |
| P.M90617 | [Descend from an ideal power](RationalAbc/Elimination/IdealPowerDescent.lean) |
| P.M93701 | [Reduce the one-slot zero criterion to level zero](RationalAbc/Elimination/OneSlotCriterion.lean) |
| P.M94190 | [House bounds and divisibility of algebraic norms](MordellPlaneCurves/Arith/NumberFieldHeights.lean) |
| P.M94397 | [Polynomial degree and coefficients](RationalAbc/WeightedPoint/PolynomialBounds.lean) |
| P.M94612 | [Lower bound on the norm of a nonzero form](EffectiveRoth/Basic.lean) |
| P.M95651 | [Witt-adic completeness and lifting simple roots](EffectiveRoth/WittHensel.lean) |
| P.M96308 | [Branch locus and the change of model](MordellPlaneCurves/BranchLocus.lean) |
| P.M96790 | [Mean degree and harmonic sum](RationalAbc/Weights/Mean.lean) |
| P.M98036 | [Decomposing homogeneous binary forms](MordellPlaneCurves/Arith/WeightedHomogeneous.lean) |
| P.M98521 | [Lifts](Integration/Lifts.lean) |
| Q.M31110 | [Witt coefficient bounds via Laurent polynomials](RationalAbc/Weights/DegreeBound.lean) |
| Q.M49862 | [Weighted counts and the kernel of a matrix](RationalAbc/Weights/Kernel.lean) |
| Q.M54411 | [Level bounds and products of Witt digits](RationalAbc/Weights/LevelBound.lean) |

The [low-weight projection proof](RationalAbc/LocalEstimate/Projection.md) covers P.M79791 through the final statement. The standalone coefficient lemmas use a more general operator algebra, so this passage is outside the whole-file count.

The [grid shift and unit argument](RationalAbc/LocalEstimate/GridShifts.md) covers P.M76083. It uses a smaller set of operator laws than the original grid record and stays outside the whole-file count.

## Reuse across projects

The last column counts paths whose contents are byte-identical to a file in the 2,511-module rational abc import tree. It measures possible reuse. Imports and notation must still be checked in each project.

| Project | Lean files | Matches in rational abc |
| --- | ---: | ---: |
| [project-01](https://math.mit.edu/~drew/alpoge-anon-claude/project-01/index.html) | 13,129 | 2,148 |
| [project-02](https://math.mit.edu/~drew/alpoge-anon-claude/project-02/index.html) | 11,459 | 2,148 |
| [project-03](https://math.mit.edu/~drew/alpoge-anon-claude/project-03/index.html) | 8,043 | 2,148 |
| [project-04](https://math.mit.edu/~drew/alpoge-anon-claude/project-04/index.html) | 7,806 | 2,148 |
| [project-05](https://math.mit.edu/~drew/alpoge-anon-claude/project-05/index.html) | 7,093 | 2,148 |
| [project-06](https://math.mit.edu/~drew/alpoge-anon-claude/project-06/index.html) | 6,154 | 2,148 |
| [project-07](https://math.mit.edu/~drew/alpoge-anon-claude/project-07/index.html) | 4,787 | 2,148 |
| [project-08](https://math.mit.edu/~drew/alpoge-anon-claude/project-08/index.html) | 4,667 | 2,148 |
| [project-09](https://math.mit.edu/~drew/alpoge-anon-claude/project-09/index.html) | 4,236 | 2,059 |
| [project-10](https://math.mit.edu/~drew/alpoge-anon-claude/project-10/index.html) | 4,077 | 2,148 |
| [project-11](https://math.mit.edu/~drew/alpoge-anon-claude/project-11/index.html) | 3,435 | 2,511 |
| [project-12](https://math.mit.edu/~drew/alpoge-anon-claude/project-12/index.html) | 3,283 | 2,059 |
| [project-13](https://math.mit.edu/~drew/alpoge-anon-claude/project-13/index.html) | 3,176 | 2,063 |
| [project-zeros](https://math.mit.edu/~drew/alpoge-anon-claude/project-zeros/index.html) | 6,525 | 71 |
| [project-zilber-pink](https://math.mit.edu/~drew/alpoge-anon-claude/project-zilber-pink/index.html) | 12,611 | 160 |

## Published statements

A statement can have multiple [proof entry points](data/targets.tsv). The table links full import trees and any standalone teaching proofs. The [coverage table](Edition/STATUS.md) also shows partial import trees. All links to library drafts here mark source coverage only. A checked result requires the complete readable proof to compile against the published statement with its dependencies and axioms reviewed.

| Public statement | Entry drafts by project and part | Library drafts and teaching proofs |
| --- | --- | --- |
| [AbcInequalityFields](Guides/AbcInequalityFields.md) | [13](EntryPoints/project-13/AbcInequalityFields.lean) | [3,173 modules](Edition/Statements/AbcInequalityFieldsProved.lean) |
| [AbcInequalityRationals](RATIONAL_ABC.md) | [11](EntryPoints/project-11/AbcInequalityRationals.lean) | [2,511 modules](Edition/Statements/AbcInequalityRationalsProved.lean) · [Conditional teaching draft](RationalAbc.lean) |
| [AbcInequalityRelative](Guides/AbcInequalityRelative.md) | [02 · B](EntryPoints/project-02/AbcInequalityRelativeB.lean), [13 · A](EntryPoints/project-13/AbcInequalityRelativeA.lean) | [Part A, 3,163 modules](Edition/Statements/AbcInequalityRelativeProvedA.lean) · [Part B, 3,475 modules](Edition/Statements/AbcInequalityRelativeProvedB.lean) |
| [ArtinHolomorphy](Guides/ArtinHolomorphy.md) | [zeros](EntryPoints/project-zeros/ArtinHolomorphy.lean) | [6,392 modules](Edition/Statements/ArtinHolomorphyProved.lean) |
| [BogomolovMiyaokaYau](Guides/BogomolovMiyaokaYau.md) | [02](EntryPoints/project-02/BogomolovMiyaokaYau.lean) | [8,257 modules](Edition/Statements/BogomolovMiyaokaYauProved.lean) |
| [BombieriLangConjecture](Guides/BombieriLangConjecture.md) | [01 · B](EntryPoints/project-01/BombieriLangConjectureB.lean), [05 · A](EntryPoints/project-05/BombieriLangConjectureA.lean) | [Part A, 3,503 modules](Edition/Statements/BombieriLangConjectureProvedA.lean) · [Part B, 3,418 modules](Edition/Statements/BombieriLangConjectureProvedB.lean) |
| [BombieriLangHeights](Guides/BombieriLangHeights.md) | [04 · A](EntryPoints/project-04/BombieriLangHeightsA.lean), [05 · C](EntryPoints/project-05/BombieriLangHeightsC.lean), [09 · D](EntryPoints/project-09/BombieriLangHeightsD.lean) | [Part A, 6,203 modules](Edition/Statements/BombieriLangHeightsProvedA.lean) · [Part C, 3,503 modules](Edition/Statements/BombieriLangHeightsProvedC.lean) · [Part D, 4,235 modules](Edition/Statements/BombieriLangHeightsProvedD.lean) |
| [BombieriLangHypersurface](Guides/BombieriLangHypersurface.md) | [04](EntryPoints/project-04/BombieriLangHypersurface.lean) | [5,859 modules](Edition/Statements/BombieriLangHypersurfaceProved.lean) |
| [ClassGroupsAndFields](Guides/ClassGroupsAndFields.md) | [11](EntryPoints/project-11/ClassGroupsAndFields.lean) | [3,011 modules](Edition/Statements/ClassGroupsAndFieldsProved.lean) |
| [DedekindConjecture](Guides/DedekindConjecture.md) | [zeros · C](EntryPoints/project-zeros/DedekindConjectureC.lean), [zeros · E](EntryPoints/project-zeros/DedekindConjectureE.lean) | [Part C, 6,402 modules](Edition/Statements/DedekindConjectureProvedC.lean) · [Part E, 6,402 modules](Edition/Statements/DedekindConjectureProvedE.lean) |
| [EffectiveFaltings](Guides/EffectiveFaltings.md) | [02](EntryPoints/project-02/EffectiveFaltings.lean) | [3,873 modules](Edition/Statements/EffectiveFaltingsProved.lean) |
| [EffectiveFaltingsCosets](Guides/EffectiveFaltingsCosets.md) | [05](EntryPoints/project-05/EffectiveFaltingsCosets.lean) | [3,876 modules](Edition/Statements/EffectiveFaltingsCosetsProved.lean) |
| [EffectiveMordell](Guides/EffectiveMordell.md) | [03](EntryPoints/project-03/EffectiveMordell.lean) | [3,648 modules](Edition/Statements/EffectiveMordellProved.lean) |
| [EffectiveMordellSharp](Guides/EffectiveMordellSharp.md) | [03 · A](EntryPoints/project-03/EffectiveMordellSharpA.lean), [06 · B](EntryPoints/project-06/EffectiveMordellSharpB.lean) | [Part A, 2,963 modules](Edition/Statements/EffectiveMordellSharpProvedA.lean) · [Part B, 4,263 modules](Edition/Statements/EffectiveMordellSharpProvedB.lean) |
| [EffectiveRidout](Guides/EffectiveRidout.md) | [03](EntryPoints/project-03/EffectiveRidout.lean) | [3,003 modules](Edition/Statements/EffectiveRidoutProved.lean) |
| [EffectiveRoth](Guides/EffectiveRoth.md) | [11](EntryPoints/project-11/EffectiveRoth.lean) | [2,564 modules](Edition/Statements/EffectiveRothProved.lean) · [Conditional reduction](EffectiveRoth.lean#L168-L177) · [Comparison coverage](EffectiveRoth/README.md) |
| [EffectiveShafarevich](Guides/EffectiveShafarevich.md) | [02](EntryPoints/project-02/EffectiveShafarevich.lean) | [3,268 modules](Edition/Statements/EffectiveShafarevichProved.lean) |
| [EffectiveSubspace](Guides/EffectiveSubspace.md) | [11](EntryPoints/project-11/EffectiveSubspace.lean) | [2,716 modules](Edition/Statements/EffectiveSubspaceProved.lean) |
| [ErdosSzemeredi](Guides/ErdosSzemeredi.md) | [03](EntryPoints/project-03/ErdosSzemeredi.lean) | [3,736 modules](Edition/Statements/ErdosSzemerediProved.lean) |
| [ExtendedRiemannHypothesis](Guides/ERH.md) | [zeros · B](EntryPoints/project-zeros/ExtendedRiemannHypothesisB.lean) | [Part B, 3,707 modules](Edition/Statements/ExtendedRiemannHypothesisProvedB.lean) |
| [FourTermEquation](Guides/FourTermEquation.md) | [12 · A](EntryPoints/project-12/FourTermEquationA.lean) | [Part A, 3,282 modules](Edition/Statements/FourTermEquationProvedA.lean) |
| [FueterPolyaConjecture](Guides/FueterPolyaConjecture.md) | [05 · B](EntryPoints/project-05/FueterPolyaConjectureB.lean), [07 · A](EntryPoints/project-07/FueterPolyaConjectureA.lean) | [Part A, 3,800 modules](Edition/Statements/FueterPolyaConjectureProvedA.lean) · [Part B, 4,149 modules](Edition/Statements/FueterPolyaConjectureProvedB.lean) |
| [FueterPolyaExplicit](Guides/FueterPolyaExplicit.md) | [03](EntryPoints/project-03/FueterPolyaExplicit.lean) | [3,008 modules](Edition/Statements/FueterPolyaExplicitProved.lean) |
| [HeightConjecture](Guides/HeightConjecture.md) | [03](EntryPoints/project-03/HeightConjecture.lean) | [6,211 modules](Edition/Statements/HeightConjectureProved.lean) |
| [LangSilvermanConjecture](Guides/LangSilvermanConjecture.md) | [01](EntryPoints/project-01/LangSilvermanConjecture.lean) | [9,943 modules](Edition/Statements/LangSilvermanConjectureProved.lean) |
| [MordellPlaneCurves](Guides/MordellPlaneCurves.md) | [11](EntryPoints/project-11/MordellPlaneCurves.lean) | [2,696 modules](Edition/Statements/MordellPlaneCurvesProved.lean) · [Conditional proof and assumptions](MordellPlaneCurves/README.md) |
| [PolynomialValues](Guides/PolynomialValues.md) | [07 · A](EntryPoints/project-07/PolynomialValuesA.lean), [07 · B](EntryPoints/project-07/PolynomialValuesB.lean) | [Part A, 3,800 modules](Edition/Statements/PolynomialValuesProvedA.lean) · [Part B, 3,818 modules](Edition/Statements/PolynomialValuesProvedB.lean) |
| [SerreUniformityQuestion](Guides/SerreUniformityQuestion.md) | [04 · WB](EntryPoints/project-04/SerreUniformityQuestionWB.lean), [06 · WA](EntryPoints/project-06/SerreUniformityQuestionWA.lean), [07 · WD](EntryPoints/project-07/SerreUniformityQuestionWD.lean), [08 · WC](EntryPoints/project-08/SerreUniformityQuestionWC.lean) | [Part WA, 4,255 modules](Edition/Statements/SerreUniformityQuestionProvedWA.lean) · [Part WB, 3,993 modules](Edition/Statements/SerreUniformityQuestionProvedWB.lean) · [Part WC, 3,446 modules](Edition/Statements/SerreUniformityQuestionProvedWC.lean) · [Part WD, 3,480 modules](Edition/Statements/SerreUniformityQuestionProvedWD.lean) |
| [ShafarevichVarieties](Guides/ShafarevichVarieties.md) | [01 · A](EntryPoints/project-01/ShafarevichVarietiesA.lean), [01 · B](EntryPoints/project-01/ShafarevichVarietiesB.lean) | [Part A, 5,781 modules](Edition/Statements/ShafarevichVarietiesProvedA.lean) · [Part B, 7,391 modules](Edition/Statements/ShafarevichVarietiesProvedB.lean) |
| [SharpMordellConjecture](Guides/SharpMordellConjecture.md) | [02](EntryPoints/project-02/SharpMordellConjecture.lean) | [7,575 modules](Edition/Statements/SharpMordellConjectureProved.lean) |
| [SkolemPositivity](Guides/SkolemPositivity.md) | [03](EntryPoints/project-03/SkolemPositivity.lean) | [2,869 modules](Edition/Statements/SkolemPositivityProved.lean) |
| [SkolemProblem](Guides/SkolemProblem.md) | [03](EntryPoints/project-03/SkolemProblem.lean) | [3,109 modules](Edition/Statements/SkolemProblemProved.lean) |
| [SzpiroConjecture](Guides/SzpiroConjecture.md) | [05 · A](EntryPoints/project-05/SzpiroConjectureA.lean), [10 · B](EntryPoints/project-10/SzpiroConjectureB.lean) | [Part A, 4,558 modules](Edition/Statements/SzpiroConjectureProvedA.lean) · [Part B, 4,074 modules](Edition/Statements/SzpiroConjectureProvedB.lean) |
| [SzpiroConjectureSharp](Guides/SzpiroConjectureSharp.md) | [01 · F](EntryPoints/project-01/SzpiroConjectureSharpF.lean), [10 · Q](EntryPoints/project-10/SzpiroConjectureSharpQ.lean) | [Part F, 4,466 modules](Edition/Statements/SzpiroConjectureSharpProvedF.lean) · [Part Q, 4,074 modules](Edition/Statements/SzpiroConjectureSharpProvedQ.lean) |
| [TorsionConjecture](Guides/TorsionConjecture.md) | [01](EntryPoints/project-01/TorsionConjecture.lean) | [6,566 modules](Edition/Statements/TorsionConjectureProved.lean) |
| [UniformBombieriLang](Guides/UniformBombieriLang.md) | [04](EntryPoints/project-04/UniformBombieriLang.lean) | [6,043 modules](Edition/Statements/UniformBombieriLangProved.lean) |
| [UniformMordellCount](Guides/UniformMordellCount.md) | [08](EntryPoints/project-08/UniformMordellCount.lean) | [3,740 modules](Edition/Statements/UniformMordellCountProved.lean) |
| [UniformMordellCountSharp](Guides/UniformMordellCountSharp.md) | [03 · C](EntryPoints/project-03/UniformMordellCountSharpC.lean), [08 · M](EntryPoints/project-08/UniformMordellCountSharpM.lean) | [Part C, 4,249 modules](Edition/Statements/UniformMordellCountSharpProvedC.lean) · [Part M, 3,739 modules](Edition/Statements/UniformMordellCountSharpProvedM.lean) |
| [VojtaConjecture](Guides/VojtaConjecture.md) | [06](EntryPoints/project-06/VojtaConjecture.lean) | [5,087 modules](Edition/Statements/VojtaConjectureProved.lean) |
| [ZilberPinkConjecture](Guides/ZilberPinkConjecture.md) | [zilber-pink · C](EntryPoints/project-zilber-pink/ZilberPinkConjectureC.lean) | [Part C, 12,518 modules](Edition/Statements/ZilberPinkConjectureProvedC.lean) |
| [ZilberPinkHeights](Guides/ZilberPinkHeights.md) | [zilber-pink · C](EntryPoints/project-zilber-pink/ZilberPinkHeightsC.lean) | [Part C, 12,525 modules](Edition/Statements/ZilberPinkHeightsProvedC.lean) |
