# Coverage by proof and project · WIP

The library covers every import for **21 of 41 statements** and **33 of 56 entry points**.
The [verification script](../scripts/edition.py) checks recovery of the original files. Lean checking and mathematical review remain separate.

## Proofs

Each row counts one entry point, including the wrapper and its full import tree. Rows overlap.
A statement split across several projects needs every part. Follow a statement link for the mathematical walkthrough.

| Statement and part | Project | Paths covered | Library draft |
| --- | --- | ---: | --- |
| [AbcInequalityFields](../Guides/AbcInequalityFields.md) | project-13 | 3,162 / 3,173 | In progress |
| [AbcInequalityRationals](../RATIONAL_ABC.md) | project-11 | 2,511 / 2,511 | [Read Lean](Statements/AbcInequalityRationalsProved.lean) |
| [AbcInequalityRelative · A](../Guides/AbcInequalityRelative.md) | project-13 | 3,152 / 3,163 | In progress |
| [AbcInequalityRelative · B](../Guides/AbcInequalityRelative.md) | project-02 | 3,475 / 3,475 | [Read Lean](Statements/AbcInequalityRelativeProvedB.lean) |
| [ArtinHolomorphy](../Guides/ArtinHolomorphy.md) | project-zeros | 161 / 6,392 | In progress |
| [BogomolovMiyaokaYau](../Guides/BogomolovMiyaokaYau.md) | project-02 | 5,467 / 8,257 | In progress |
| [BombieriLangConjecture · A](../Guides/BombieriLangConjecture.md) | project-05 | 3,503 / 3,503 | [Read Lean](Statements/BombieriLangConjectureProvedA.lean) |
| [BombieriLangConjecture · B](../Guides/BombieriLangConjecture.md) | project-01 | 3,121 / 3,418 | In progress |
| [BombieriLangHeights · A](../Guides/BombieriLangHeights.md) | project-04 | 4,864 / 6,203 | In progress |
| [BombieriLangHeights · C](../Guides/BombieriLangHeights.md) | project-05 | 3,503 / 3,503 | [Read Lean](Statements/BombieriLangHeightsProvedC.lean) |
| [BombieriLangHeights · D](../Guides/BombieriLangHeights.md) | project-09 | 3,945 / 4,235 | In progress |
| [BombieriLangHypersurface](../Guides/BombieriLangHypersurface.md) | project-04 | 4,606 / 5,859 | In progress |
| [ClassGroupsAndFields](../Guides/ClassGroupsAndFields.md) | project-11 | 3,011 / 3,011 | [Read Lean](Statements/ClassGroupsAndFieldsProved.lean) |
| [DedekindConjecture · C](../Guides/DedekindConjecture.md) | project-zeros | 161 / 6,402 | In progress |
| [DedekindConjecture · E](../Guides/DedekindConjecture.md) | project-zeros | 161 / 6,402 | In progress |
| [EffectiveFaltingsCosets](../Guides/EffectiveFaltingsCosets.md) | project-05 | 3,876 / 3,876 | [Read Lean](Statements/EffectiveFaltingsCosetsProved.lean) |
| [EffectiveFaltings](../Guides/EffectiveFaltings.md) | project-02 | 3,873 / 3,873 | [Read Lean](Statements/EffectiveFaltingsProved.lean) |
| [EffectiveMordell](../Guides/EffectiveMordell.md) | project-03 | 3,648 / 3,648 | [Read Lean](Statements/EffectiveMordellProved.lean) |
| [EffectiveMordellSharp · A](../Guides/EffectiveMordellSharp.md) | project-03 | 2,963 / 2,963 | [Read Lean](Statements/EffectiveMordellSharpProvedA.lean) |
| [EffectiveMordellSharp · B](../Guides/EffectiveMordellSharp.md) | project-06 | 4,263 / 4,263 | [Read Lean](Statements/EffectiveMordellSharpProvedB.lean) |
| [EffectiveRidout](../Guides/EffectiveRidout.md) | project-03 | 3,003 / 3,003 | [Read Lean](Statements/EffectiveRidoutProved.lean) |
| [EffectiveRoth](../Guides/EffectiveRoth.md) | project-11 | 2,564 / 2,564 | [Read Lean](Statements/EffectiveRothProved.lean) |
| [EffectiveShafarevich](../Guides/EffectiveShafarevich.md) | project-02 | 3,268 / 3,268 | [Read Lean](Statements/EffectiveShafarevichProved.lean) |
| [EffectiveSubspace](../Guides/EffectiveSubspace.md) | project-11 | 2,716 / 2,716 | [Read Lean](Statements/EffectiveSubspaceProved.lean) |
| [ErdosSzemeredi](../Guides/ErdosSzemeredi.md) | project-03 | 3,736 / 3,736 | [Read Lean](Statements/ErdosSzemerediProved.lean) |
| [ExtendedRiemannHypothesis · B](../Guides/ERH.md) | project-zeros | 153 / 3,707 | In progress |
| [FourTermEquation · A](../Guides/FourTermEquation.md) | project-12 | 3,282 / 3,282 | [Read Lean](Statements/FourTermEquationProvedA.lean) |
| [FueterPolyaConjecture · A](../Guides/FueterPolyaConjecture.md) | project-07 | 3,800 / 3,800 | [Read Lean](Statements/FueterPolyaConjectureProvedA.lean) |
| [FueterPolyaConjecture · B](../Guides/FueterPolyaConjecture.md) | project-05 | 3,872 / 4,149 | In progress |
| [FueterPolyaExplicit](../Guides/FueterPolyaExplicit.md) | project-03 | 3,008 / 3,008 | [Read Lean](Statements/FueterPolyaExplicitProved.lean) |
| [HeightConjecture](../Guides/HeightConjecture.md) | project-03 | 4,668 / 6,211 | In progress |
| [LangSilvermanConjecture](../Guides/LangSilvermanConjecture.md) | project-01 | 6,365 / 9,943 | In progress |
| [MordellPlaneCurves](../Guides/MordellPlaneCurves.md) | project-11 | 2,696 / 2,696 | [Read Lean](Statements/MordellPlaneCurvesProved.lean) |
| [PolynomialValues · A](../Guides/PolynomialValues.md) | project-07 | 3,800 / 3,800 | [Read Lean](Statements/PolynomialValuesProvedA.lean) |
| [PolynomialValues · B](../Guides/PolynomialValues.md) | project-07 | 3,818 / 3,818 | [Read Lean](Statements/PolynomialValuesProvedB.lean) |
| [SerreUniformityQuestion · WA](../Guides/SerreUniformityQuestion.md) | project-06 | 4,240 / 4,255 | In progress |
| [SerreUniformityQuestion · WB](../Guides/SerreUniformityQuestion.md) | project-04 | 3,993 / 3,993 | [Read Lean](Statements/SerreUniformityQuestionProvedWB.lean) |
| [SerreUniformityQuestion · WC](../Guides/SerreUniformityQuestion.md) | project-08 | 3,446 / 3,446 | [Read Lean](Statements/SerreUniformityQuestionProvedWC.lean) |
| [SerreUniformityQuestion · WD](../Guides/SerreUniformityQuestion.md) | project-07 | 3,480 / 3,480 | [Read Lean](Statements/SerreUniformityQuestionProvedWD.lean) |
| [ShafarevichVarieties · A](../Guides/ShafarevichVarieties.md) | project-01 | 5,405 / 5,781 | In progress |
| [ShafarevichVarieties · B](../Guides/ShafarevichVarieties.md) | project-01 | 5,723 / 7,391 | In progress |
| [SharpMordellConjecture](../Guides/SharpMordellConjecture.md) | project-02 | 6,064 / 7,575 | In progress |
| [SkolemPositivity](../Guides/SkolemPositivity.md) | project-03 | 2,869 / 2,869 | [Read Lean](Statements/SkolemPositivityProved.lean) |
| [SkolemProblem](../Guides/SkolemProblem.md) | project-03 | 3,109 / 3,109 | [Read Lean](Statements/SkolemProblemProved.lean) |
| [SzpiroConjecture · A](../Guides/SzpiroConjecture.md) | project-05 | 4,558 / 4,558 | [Read Lean](Statements/SzpiroConjectureProvedA.lean) |
| [SzpiroConjecture · B](../Guides/SzpiroConjecture.md) | project-10 | 4,074 / 4,074 | [Read Lean](Statements/SzpiroConjectureProvedB.lean) |
| [SzpiroConjectureSharp · F](../Guides/SzpiroConjectureSharp.md) | project-01 | 4,447 / 4,466 | In progress |
| [SzpiroConjectureSharp · Q](../Guides/SzpiroConjectureSharp.md) | project-10 | 4,074 / 4,074 | [Read Lean](Statements/SzpiroConjectureSharpProvedQ.lean) |
| [TorsionConjecture](../Guides/TorsionConjecture.md) | project-01 | 5,151 / 6,566 | In progress |
| [UniformBombieriLang](../Guides/UniformBombieriLang.md) | project-04 | 4,622 / 6,043 | In progress |
| [UniformMordellCount](../Guides/UniformMordellCount.md) | project-08 | 3,740 / 3,740 | [Read Lean](Statements/UniformMordellCountProved.lean) |
| [UniformMordellCountSharp · C](../Guides/UniformMordellCountSharp.md) | project-03 | 4,249 / 4,249 | [Read Lean](Statements/UniformMordellCountSharpProvedC.lean) |
| [UniformMordellCountSharp · M](../Guides/UniformMordellCountSharp.md) | project-08 | 3,739 / 3,739 | [Read Lean](Statements/UniformMordellCountSharpProvedM.lean) |
| [VojtaConjecture](../Guides/VojtaConjecture.md) | project-06 | 5,087 / 5,087 | [Read Lean](Statements/VojtaConjectureProved.lean) |
| [ZilberPinkConjecture · C](../Guides/ZilberPinkConjecture.md) | project-zilber-pink | 1,056 / 12,518 | In progress |
| [ZilberPinkHeights · C](../Guides/ZilberPinkHeights.md) | project-zilber-pink | 1,059 / 12,525 | In progress |

## All archived files

The entry points together reach 100,327 paths. The other 154 paths include project roots and helpers.
Here each project path counts once, including unchanged statement files.

| Project | Paths covered | Archived paths | Coverage |
| --- | ---: | ---: | ---: |
| project-01 | 7,968 | 13,129 | 60.69% |
| project-02 | 8,439 | 11,459 | 73.65% |
| project-03 | 6,499 | 8,043 | 80.80% |
| project-04 | 6,359 | 7,806 | 81.46% |
| project-05 | 6,815 | 7,093 | 96.08% |
| project-06 | 6,138 | 6,154 | 99.74% |
| project-07 | 4,787 | 4,787 | 100.00% |
| project-08 | 4,667 | 4,667 | 100.00% |
| project-09 | 3,945 | 4,236 | 93.13% |
| project-10 | 4,077 | 4,077 | 100.00% |
| project-11 | 3,435 | 3,435 | 100.00% |
| project-12 | 3,283 | 3,283 | 100.00% |
| project-13 | 3,163 | 3,176 | 99.59% |
| project-zeros | 163 | 6,525 | 2.50% |
| project-zilber-pink | 1,062 | 12,611 | 8.42% |
| **All** | **70,800** | **100,481** | **70.46%** |

[How the library works](README.md) · [Teaching drafts and contribution opportunities](../PROGRESS.md)
