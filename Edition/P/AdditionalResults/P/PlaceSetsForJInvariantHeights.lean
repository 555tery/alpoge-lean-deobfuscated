/- Reading edition
Defines valuation orders at finite places, normalized logarithmic norm sums over place
sets, and the sets of good places where a j-invariant has small zeros or bounded poles.
-/

module
public import P.AdditionalResults.A.AbcAndEffectiveNumberFieldVariants

@[expose] public section

namespace NumberFieldHeights

open NumberField IsDedekindDomain Real Module StatementData

variable {F : Type} [Field F] [NumberField F]

noncomputable def projectiveVanishingOrder (v : HeightOneSpectrum (𝓞 F)) (x : F) : ℤ :=
  -WithZero.log (v.valuation F x)

noncomputable def normalizedLogNormSum3 (S : Set (HeightOneSpectrum (𝓞 F))) : ℝ :=
  (∑ᶠ v ∈ S, log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def smallZeroPlaces (n : ℕ) (j : F) : Set (HeightOneSpectrum (𝓞 F)) :=
  {v | (n : 𝓞 F) ∉ v.asIdeal ∧ (projectiveVanishingOrder v j = 1 ∨ projectiveVanishingOrder v j = 2 ∨
      projectiveVanishingOrder v (j - 1728) = 1)}

def boundedPolePlaces (n M : ℕ) (j : F) : Set (HeightOneSpectrum (𝓞 F)) :=
  {v | (n : 𝓞 F) ∉ v.asIdeal ∧ 0 < -projectiveVanishingOrder v j ∧ -projectiveVanishingOrder v j < M}

def HeightRadicalBound (F : Type) [Field F] [NumberField F] (κ c : ℝ) : Prop :=
  ∀ x : F, x ≠ 0 → x ≠ 1 → ht x ≤ κ * logarithmicRadical2 x + c

end NumberFieldHeights
