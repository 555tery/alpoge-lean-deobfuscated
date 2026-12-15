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

There are **132 whole-file drafts**. The [56 entry files](EntryPoints/) show how published targets connect to their imported results. The following **76** project 11 files have reading drafts for every declaration. This conservative count excludes partial translations, generalized arguments and duplicates in other projects. **No file has been marked checked.** For that status we require a build, a comparison against the original declarations and a review of the explanation.

| Original module | Reading edition |
| --- | --- |
| P.M02305 | [Assembling the local estimate](Integration/LocalEstimate.lean) |
| P.M03202 | [Support under power substitution](RationalAbc/Weights/Substitution.lean) |
| P.M03901 | [Prime selection](RationalAbc/WeightedPoint/Selection.lean) and [terminal contradiction](RationalAbc/WeightedPoint.lean) |
| P.M06157 | [Height estimates](RationalAbc/Height.lean) |
| P.M09440 | [Transporting weights through evaluation](RationalAbc/Weights/Frame.lean) |
| P.M10113 | [First-stage membership](RationalAbc/Membership/FirstStage.lean) |
| P.M11173 | [Reduction to positive coprime inputs](EffectiveRoth/PositiveReduction.lean) |
| P.M12122 | [Harmonic estimate](RationalAbc/Harmonic.lean) |
| P.M12917 | [Factor membership by Taylor expansion](RationalAbc/Membership/FactorMembership.lean) |
| P.M13026 | [Algebraic dependence in a polynomial extension](RationalAbc/Elimination/PolynomialDependence.lean) |
| P.M13441 | [Transfer to congruent integer points](RationalAbc/LocalEstimate/Transfer.lean) |
| P.M13835 | [A Gaussian slab bound](RationalAbc/LocalEstimate/Slab.lean) |
| P.M13979 | [Homogenized error and the Liouville bound](EffectiveRoth/Approximation.lean) |
| P.M14500 | [Coordinate variables](RationalAbc/Weights/Frame.lean) and [Witt expansion and truncation](RationalAbc/Auxiliary/Calculus.lean) |
| P.M17311 | [Derivatives of powers of an ideal](RationalAbc/Elimination/IdealPowerDerivative.lean) |
| P.M20280 | [Reducing a finite-dimensional subspace](RationalAbc/Elimination/SubspaceReduction.lean) |
| P.M21827 | [Power substitutions on monomials](RationalAbc/Certificates/Lift.lean) |
| P.M26744 | [Bidegrees of Witt monomials](RationalAbc/Certificates/Bidegree.lean) |
| P.M29515 | [The derivative ideal and its weight components](RationalAbc/Certificates/Ideal.lean) |
| P.M29792 | [Auxiliary polynomial](RationalAbc/Auxiliary.lean) and [certificate family](RationalAbc/Certificates.lean) |
| P.M30284 | [From common vanishing to a translated span](RationalAbc/LocalEstimate/TranslatedSpan.lean) |
| P.M30838 | [Extract an irreducible factor](RationalAbc/Elimination/IrreducibleFactor.lean) |
| P.M31342 | [Unique remainders for weighted monic generators](RationalAbc/Elimination/BoxRemainder.lean) |
| P.M32309 | [Product density and truncation of Gaussian pairs](RationalAbc/LocalEstimate/Density.lean) |
| P.M34862 | [Second-stage membership](RationalAbc/Membership/SecondStage.lean) |
| P.M35664 | [Harmonic balance for the certificate family](RationalAbc/Weights/CertificateScale.lean) |
| P.M36453 | [Witt coordinate polynomials](Integration/WittCoordinates.lean) |
| P.M37136 | [Bounding the weight of a box remainder](RationalAbc/Elimination/WeightedRemainder.lean) |
| P.M38082 | [Choosing a nonvanishing shear direction](EffectiveRoth/ShearChoice.lean) |
| P.M38660 | [Inner and shifted Gaussian boxes](RationalAbc/LocalEstimate/Boxes.lean) |
| P.M39999 | [Eliminate one variable from a polynomial pair](RationalAbc/Elimination/EliminateVariable.lean) |
| P.M41035 | [Weights under substitution](RationalAbc/Membership/SubstitutionWeights.lean) |
| P.M41697 | [Definitions of both stages](Integration/Predicates.lean) |
| P.M42316 | [Two decompositions of a binary form](RationalAbc/Membership/BinaryForms.lean) |
| P.M42692 | [Vanishing in three frames](RationalAbc/Auxiliary/Vanishing.lean) |
| P.M45432 | [Length bounds for a lift](RationalAbc/LocalEstimate/LiftLength.lean) and [original input](Integration/LowWeightProjection.lean) |
| P.M48219 | [Division up to a strict weight cutoff](RationalAbc/LocalEstimate/Division.lean) |
| P.M48633 | [Weights under a Witt matrix](RationalAbc/Weights/Frame.lean) |
| P.M50915 | [Separation and truncation at the local scale](RationalAbc/LocalEstimate/Scale.lean) |
| P.M53227 | [Weighted point from a small radical](RationalAbc/WeightedPoint/PointWeights.lean) |
| P.M53904 | [Frame conditions](RationalAbc/Weights/Coordinates.lean), [vanishing](RationalAbc/Auxiliary/Basic.lean), [family parameters](RationalAbc/Certificates/Family.lean) and [assembly](RationalAbc/Certificates.lean) |
| P.M55483 | [Certificates at dyadic depths](RationalAbc/Certificates/Family.lean) |
| P.M55705 | [Reducing powers of a polynomial ideal](RationalAbc/Elimination/IdealPowerReduction.lean) |
| P.M56484 | [Vanishing and prime selection](Integration/Vanishing.lean) |
| P.M58480 | [Size bound](RationalAbc/Size.lean) |
| P.M58921 | [Certificate construction](RationalAbc/Certificates/Construction.lean) |
| P.M59357 | [Admissibility](RationalAbc/Parameters.lean) |
| P.M60500 | [Geometric sums in independent coordinates](RationalAbc/Weights/Geometric.lean) |
| P.M62557 | [Vanishing on a one-slot grid](RationalAbc/Elimination/OneSlotGrid.lean) |
| P.M63695 | [Factorization by prime exponents](RationalAbc/Factorization.lean) |
| P.M65465 | [Transfer of weights](RationalAbc/Membership/WeightTransfer.lean) |
| P.M66244 | [A nonzero polynomial with prescribed support](RationalAbc/Weights/Support.lean) |
| P.M68349 | [Divisibility after differentiation](RationalAbc/Auxiliary/Derivative.lean) |
| P.M69746 | [Coordinate changes and the coefficient norm](EffectiveRoth/CoordChange.lean) |
| P.M70114 | [Exponential tail for the degree](RationalAbc/Weights/Tail.lean) |
| P.M72643 | [Weighted filtration and a monic relation](RationalAbc/Elimination/WeightedFiltration.lean) |
| P.M74499 | [Growth](RationalAbc/Growth.lean) and [explicit cutoff](RationalAbc/Cutoff.lean) |
| P.M74503 | [Strict weighted dimension inequality](RationalAbc/Weights/Dimension.lean) |
| P.M76242 | [Sum over excess constraints](RationalAbc/Weights/Excess.lean) |
| P.M77181 | [Logarithmic gap](RationalAbc/LogGap.lean) |
| P.M77618 | [Witt coordinate substitution](RationalAbc/Membership/CoordinateSubstitution.lean) |
| P.M82031 | [Degree, weights and index sets](RationalAbc/Weights/Basic.lean) and [harmonic balance](RationalAbc/Harmonic.lean) |
| P.M84377 | [Divisibility from a gap in the support](RationalAbc/Auxiliary/Divisibility.lean) |
| P.M84465 | [Explicit height for the local estimate](RationalAbc/LocalEstimate/Height.lean) |
| P.M85002 | [Grid extension and elimination](Integration/Elimination.lean) |
| P.M85644 | [Variable support of divisors](RationalAbc/Elimination/Support.lean) |
| P.M86852 | [Extremal weights in products](RationalAbc/Elimination/ProductWeights.lean) |
| P.M86911 | [Cutoff reduction](RationalAbc/Reduction.lean) |
| P.M90617 | [Descend from an ideal power](RationalAbc/Elimination/IdealPowerDescent.lean) |
| P.M94397 | [Polynomial degree and coefficients](RationalAbc/WeightedPoint/PolynomialBounds.lean) |
| P.M94612 | [Lower bound on the norm of a nonzero form](EffectiveRoth/Basic.lean) |
| P.M96790 | [Mean degree and harmonic sum](RationalAbc/Weights/Mean.lean) |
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
| [AbcInequalityFields](Guides/AbcInequalityFields.md) | [13](EntryPoints/project-13/AbcInequalityFields.lean) | Open |
| [AbcInequalityRationals](RATIONAL_ABC.md) | [11](EntryPoints/project-11/AbcInequalityRationals.lean) | [2,511 modules](Edition/Statements/AbcInequalityRationalsProved.lean) · [Conditional teaching draft](RationalAbc.lean) |
| [AbcInequalityRelative](Guides/AbcInequalityRelative.md) | [02 · B](EntryPoints/project-02/AbcInequalityRelativeB.lean), [13 · A](EntryPoints/project-13/AbcInequalityRelativeA.lean) | [Part B, 3,475 modules](Edition/Statements/AbcInequalityRelativeProvedB.lean) |
| [ArtinHolomorphy](Guides/ArtinHolomorphy.md) | [zeros](EntryPoints/project-zeros/ArtinHolomorphy.lean) | Open |
| [BogomolovMiyaokaYau](Guides/BogomolovMiyaokaYau.md) | [02](EntryPoints/project-02/BogomolovMiyaokaYau.lean) | Open |
| [BombieriLangConjecture](Guides/BombieriLangConjecture.md) | [01 · B](EntryPoints/project-01/BombieriLangConjectureB.lean), [05 · A](EntryPoints/project-05/BombieriLangConjectureA.lean) | [Part A, 3,503 modules](Edition/Statements/BombieriLangConjectureProvedA.lean) |
| [BombieriLangHeights](Guides/BombieriLangHeights.md) | [04 · A](EntryPoints/project-04/BombieriLangHeightsA.lean), [05 · C](EntryPoints/project-05/BombieriLangHeightsC.lean), [09 · D](EntryPoints/project-09/BombieriLangHeightsD.lean) | [Part C, 3,503 modules](Edition/Statements/BombieriLangHeightsProvedC.lean) |
| [BombieriLangHypersurface](Guides/BombieriLangHypersurface.md) | [04](EntryPoints/project-04/BombieriLangHypersurface.lean) | Open |
| [ClassGroupsAndFields](Guides/ClassGroupsAndFields.md) | [11](EntryPoints/project-11/ClassGroupsAndFields.lean) | [3,011 modules](Edition/Statements/ClassGroupsAndFieldsProved.lean) |
| [DedekindConjecture](Guides/DedekindConjecture.md) | [zeros · C](EntryPoints/project-zeros/DedekindConjectureC.lean), [zeros · E](EntryPoints/project-zeros/DedekindConjectureE.lean) | Open |
| [EffectiveFaltings](Guides/EffectiveFaltings.md) | [02](EntryPoints/project-02/EffectiveFaltings.lean) | [3,873 modules](Edition/Statements/EffectiveFaltingsProved.lean) |
| [EffectiveFaltingsCosets](Guides/EffectiveFaltingsCosets.md) | [05](EntryPoints/project-05/EffectiveFaltingsCosets.lean) | [3,876 modules](Edition/Statements/EffectiveFaltingsCosetsProved.lean) |
| [EffectiveMordell](Guides/EffectiveMordell.md) | [03](EntryPoints/project-03/EffectiveMordell.lean) | [3,648 modules](Edition/Statements/EffectiveMordellProved.lean) |
| [EffectiveMordellSharp](Guides/EffectiveMordellSharp.md) | [03 · A](EntryPoints/project-03/EffectiveMordellSharpA.lean), [06 · B](EntryPoints/project-06/EffectiveMordellSharpB.lean) | [Part A, 2,963 modules](Edition/Statements/EffectiveMordellSharpProvedA.lean) · [Part B, 4,263 modules](Edition/Statements/EffectiveMordellSharpProvedB.lean) |
| [EffectiveRidout](Guides/EffectiveRidout.md) | [03](EntryPoints/project-03/EffectiveRidout.lean) | [3,003 modules](Edition/Statements/EffectiveRidoutProved.lean) |
| [EffectiveRoth](Guides/EffectiveRoth.md) | [11](EntryPoints/project-11/EffectiveRoth.lean) | [2,564 modules](Edition/Statements/EffectiveRothProved.lean) · [Conditional reduction](EffectiveRoth.lean) |
| [EffectiveShafarevich](Guides/EffectiveShafarevich.md) | [02](EntryPoints/project-02/EffectiveShafarevich.lean) | [3,268 modules](Edition/Statements/EffectiveShafarevichProved.lean) |
| [EffectiveSubspace](Guides/EffectiveSubspace.md) | [11](EntryPoints/project-11/EffectiveSubspace.lean) | [2,716 modules](Edition/Statements/EffectiveSubspaceProved.lean) |
| [ErdosSzemeredi](Guides/ErdosSzemeredi.md) | [03](EntryPoints/project-03/ErdosSzemeredi.lean) | [3,736 modules](Edition/Statements/ErdosSzemerediProved.lean) |
| [ExtendedRiemannHypothesis](Guides/ERH.md) | [zeros · B](EntryPoints/project-zeros/ExtendedRiemannHypothesisB.lean) | Open |
| [FourTermEquation](Guides/FourTermEquation.md) | [12 · A](EntryPoints/project-12/FourTermEquationA.lean) | [Part A, 3,282 modules](Edition/Statements/FourTermEquationProvedA.lean) |
| [FueterPolyaConjecture](Guides/FueterPolyaConjecture.md) | [05 · B](EntryPoints/project-05/FueterPolyaConjectureB.lean), [07 · A](EntryPoints/project-07/FueterPolyaConjectureA.lean) | [Part A, 3,800 modules](Edition/Statements/FueterPolyaConjectureProvedA.lean) |
| [FueterPolyaExplicit](Guides/FueterPolyaExplicit.md) | [03](EntryPoints/project-03/FueterPolyaExplicit.lean) | [3,008 modules](Edition/Statements/FueterPolyaExplicitProved.lean) |
| [HeightConjecture](Guides/HeightConjecture.md) | [03](EntryPoints/project-03/HeightConjecture.lean) | Open |
| [LangSilvermanConjecture](Guides/LangSilvermanConjecture.md) | [01](EntryPoints/project-01/LangSilvermanConjecture.lean) | Open |
| [MordellPlaneCurves](Guides/MordellPlaneCurves.md) | [11](EntryPoints/project-11/MordellPlaneCurves.lean) | [2,696 modules](Edition/Statements/MordellPlaneCurvesProved.lean) |
| [PolynomialValues](Guides/PolynomialValues.md) | [07 · A](EntryPoints/project-07/PolynomialValuesA.lean), [07 · B](EntryPoints/project-07/PolynomialValuesB.lean) | [Part A, 3,800 modules](Edition/Statements/PolynomialValuesProvedA.lean) · [Part B, 3,818 modules](Edition/Statements/PolynomialValuesProvedB.lean) |
| [SerreUniformityQuestion](Guides/SerreUniformityQuestion.md) | [04 · WB](EntryPoints/project-04/SerreUniformityQuestionWB.lean), [06 · WA](EntryPoints/project-06/SerreUniformityQuestionWA.lean), [07 · WD](EntryPoints/project-07/SerreUniformityQuestionWD.lean), [08 · WC](EntryPoints/project-08/SerreUniformityQuestionWC.lean) | [Part WB, 3,993 modules](Edition/Statements/SerreUniformityQuestionProvedWB.lean) · [Part WC, 3,446 modules](Edition/Statements/SerreUniformityQuestionProvedWC.lean) · [Part WD, 3,480 modules](Edition/Statements/SerreUniformityQuestionProvedWD.lean) |
| [ShafarevichVarieties](Guides/ShafarevichVarieties.md) | [01 · A](EntryPoints/project-01/ShafarevichVarietiesA.lean), [01 · B](EntryPoints/project-01/ShafarevichVarietiesB.lean) | Open |
| [SharpMordellConjecture](Guides/SharpMordellConjecture.md) | [02](EntryPoints/project-02/SharpMordellConjecture.lean) | Open |
| [SkolemPositivity](Guides/SkolemPositivity.md) | [03](EntryPoints/project-03/SkolemPositivity.lean) | [2,869 modules](Edition/Statements/SkolemPositivityProved.lean) |
| [SkolemProblem](Guides/SkolemProblem.md) | [03](EntryPoints/project-03/SkolemProblem.lean) | [3,109 modules](Edition/Statements/SkolemProblemProved.lean) |
| [SzpiroConjecture](Guides/SzpiroConjecture.md) | [05 · A](EntryPoints/project-05/SzpiroConjectureA.lean), [10 · B](EntryPoints/project-10/SzpiroConjectureB.lean) | [Part A, 4,558 modules](Edition/Statements/SzpiroConjectureProvedA.lean) · [Part B, 4,074 modules](Edition/Statements/SzpiroConjectureProvedB.lean) |
| [SzpiroConjectureSharp](Guides/SzpiroConjectureSharp.md) | [01 · F](EntryPoints/project-01/SzpiroConjectureSharpF.lean), [10 · Q](EntryPoints/project-10/SzpiroConjectureSharpQ.lean) | [Part Q, 4,074 modules](Edition/Statements/SzpiroConjectureSharpProvedQ.lean) |
| [TorsionConjecture](Guides/TorsionConjecture.md) | [01](EntryPoints/project-01/TorsionConjecture.lean) | Open |
| [UniformBombieriLang](Guides/UniformBombieriLang.md) | [04](EntryPoints/project-04/UniformBombieriLang.lean) | Open |
| [UniformMordellCount](Guides/UniformMordellCount.md) | [08](EntryPoints/project-08/UniformMordellCount.lean) | [3,740 modules](Edition/Statements/UniformMordellCountProved.lean) |
| [UniformMordellCountSharp](Guides/UniformMordellCountSharp.md) | [03 · C](EntryPoints/project-03/UniformMordellCountSharpC.lean), [08 · M](EntryPoints/project-08/UniformMordellCountSharpM.lean) | [Part C, 4,249 modules](Edition/Statements/UniformMordellCountSharpProvedC.lean) · [Part M, 3,739 modules](Edition/Statements/UniformMordellCountSharpProvedM.lean) |
| [VojtaConjecture](Guides/VojtaConjecture.md) | [06](EntryPoints/project-06/VojtaConjecture.lean) | [5,087 modules](Edition/Statements/VojtaConjectureProved.lean) |
| [ZilberPinkConjecture](Guides/ZilberPinkConjecture.md) | [zilber-pink · C](EntryPoints/project-zilber-pink/ZilberPinkConjectureC.lean) | Open |
| [ZilberPinkHeights](Guides/ZilberPinkHeights.md) | [zilber-pink · C](EntryPoints/project-zilber-pink/ZilberPinkHeightsC.lean) | Open |
