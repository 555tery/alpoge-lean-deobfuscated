/- Reading edition
Defines exceptional zero and pole places for j, a radical estimate for j/1728, and a
conditional height bound when their normalized contributions are small.
-/

module
public import P.Consequences.G.GaloisImageAndModularApproximationBounds

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Function.Periodic
open scoped MatrixGroups ModularForm Manifold

noncomputable def normalizedLogNormSum3 {F : Type} [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) : ℝ :=
  (∑ᶠ v ∈ S, log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def exceptionalJZeroPlacesAwayFrom {F : Type} [Field F] [NumberField F] (n : ℕ) (j : F) :
    Set (HeightOneSpectrum (𝓞 F)) :=
  {v | (n : 𝓞 F) ∉ v.asIdeal ∧ (projectiveVanishingOrder v j = 1 ∨ projectiveVanishingOrder v j = 2 ∨
      projectiveVanishingOrder v (j - 1728) = 1)}

def smallPolePlacesAwayFrom {F : Type} [Field F] [NumberField F] (n M : ℕ) (j : F) :
    Set (HeightOneSpectrum (𝓞 F)) :=
  {v | (n : 𝓞 F) ∉ v.asIdeal ∧ 0 < -projectiveVanishingOrder v j ∧ -projectiveVanishingOrder v j < M}

def JRadicalBound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (j : F) (n M : ℕ), j ≠ 0 → j ≠ 1728 → 6 ∣ n → n ≠ 0 →
    0 < M → logarithmicRadical2 (j / 1728) ≤ log n + (5 / 6 + 1 / M) * ht j + normalizedLogNormSum3 (exceptionalJZeroPlacesAwayFrom n j) +
      normalizedLogNormSum3 (smallPolePlacesAwayFrom n M j) + 2 * log 1728

def JHeightBoundOfSmallExceptionalPlaces : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (κ c : ℝ), HeightRadicalBound2 F κ c → 0 ≤ κ →
    ∀ (j : F) (n M : ℕ) (ε : ℝ), j ≠ 0 → j ≠ 1728 → 6 ∣ n → n ≠ 0 → 0 < M →
    normalizedLogNormSum3 (exceptionalJZeroPlacesAwayFrom n j) + normalizedLogNormSum3 (smallPolePlacesAwayFrom n M j) ≤ ε * (ht j + 1) →
    κ * (5 / 6 + 1 / M + ε) < 1 →
    ht j ≤ (κ * (log n + ε + 2 * log 1728) + c + log 1728) / (1 - κ * (5 / 6 + 1 / M + ε))

end ArithmeticResults
