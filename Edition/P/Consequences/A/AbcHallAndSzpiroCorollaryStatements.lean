/- Reading edition
Formulates implications from abc bounds to Hall and Szpiro inequalities, including local
valuation estimates, number field variants and finiteness statements for elliptic
invariants.
-/

module
public import P.AdditionalResults.A.AbcAndEffectiveNumberFieldVariants
public import P.AdditionalResults.U.UniformNumberFieldAbcStatements

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module

def weightedRadical (x k : ℤ) : ℕ := ∏ p ∈ k.natAbs.primeFactors, if (p : ℤ) ∣ x then p ^ 2 else p

def ImportedIsGloballyMinimal (W : WeierstrassCurve ℤ) : Prop :=
  ∀ (C : WeierstrassCurve.VariableChange ℚ) (W' : WeierstrassCurve ℤ),
    W'.baseChange ℚ = C • W.baseChange ℚ → |W.Δ| ≤ |W'.Δ|

def curveWeightedRadical (W : WeierstrassCurve ℤ) : ℕ := weightedRadical W.c₄ W.Δ

def IsFourthSixthPrimitive (x y : ℤ) : Prop := ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ^ 4 ∣ x ∧ (p : ℤ) ^ 6 ∣ y)

def HallConjecture2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ x y : ℤ, x ^ 3 ≠ y ^ 2 →
    |(x : ℝ)| ≤ C * |((x ^ 3 - y ^ 2 : ℤ) : ℝ)| ^ (2 + δ)

def AbcImpliesHall : Prop := ExplicitEstimateStatements → HallConjecture2

def PrimitiveWeightedRadicalBound : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ x y : ℤ, x ^ 3 ≠ y ^ 2 → IsFourthSixthPrimitive x y →
    ((max (max (|x| ^ 3) (y ^ 2)) |x ^ 3 - y ^ 2| : ℤ) : ℝ) ≤
      C * (weightedRadical x (x ^ 3 - y ^ 2) : ℝ) ^ (6 + δ)

def AbcImpliesPrimitiveRadicalBound : Prop := ExplicitEstimateStatements → PrimitiveWeightedRadicalBound

def SzpiroDiscriminantBound : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → ImportedIsGloballyMinimal W →
    (|W.Δ| : ℝ) ≤ C * (curveWeightedRadical W : ℝ) ^ (6 + δ)

def AbcImpliesSzpiro : Prop := ExplicitEstimateStatements → SzpiroDiscriminantBound

def SzpiroInvariantBound : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → ImportedIsGloballyMinimal W →
    ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) |W.Δ| : ℤ) : ℝ) ≤ C * (curveWeightedRadical W : ℝ) ^ (6 + δ)

def AbcImpliesInvariantBound : Prop := ExplicitEstimateStatements → SzpiroInvariantBound

def BoundedRadicalInvariantFiniteness : Prop :=
  ∀ X : ℕ, {q : ℤ × ℤ | ∃ W : WeierstrassCurve ℤ, W.Δ ≠ 0 ∧ ImportedIsGloballyMinimal W ∧
    curveWeightedRadical W ≤ X ∧ q = (W.c₄, W.c₆)}.Finite

section NumberField

variable {F : Type} [Field F] [NumberField F]

def DivAt2 (v : HeightOneSpectrum (𝓞 F)) (x : F) (n : ℕ) : Prop :=
  v.valuation F x ≤ WithZero.exp (-(n : ℤ))

noncomputable def projectiveVanishingOrder (v : HeightOneSpectrum (𝓞 F)) (x : F) : ℤ := -WithZero.log (v.valuation F x)

def IntegralAt2 (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : Prop :=
  DivAt2 v W.a₁ 0 ∧ DivAt2 v W.a₂ 0 ∧ DivAt2 v W.a₃ 0 ∧ DivAt2 v W.a₄ 0 ∧ DivAt2 v W.a₆ 0

def IsModelAt2 (v : HeightOneSpectrum (𝓞 F)) (W W' : WeierstrassCurve F) : Prop :=
  (∃ C : WeierstrassCurve.VariableChange F, W' = C • W) ∧ IntegralAt2 v W'

noncomputable def minDiscOrd2 (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : ℕ :=
  sInf {n : ℕ | ∃ W', IsModelAt2 v W W' ∧ ¬ DivAt2 v W'.Δ (n + 1)}

open scoped Classical in
noncomputable def condExp2 (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : ℕ :=
  if minDiscOrd2 v W = 0 then 0
  else if ∃ W', IsModelAt2 v W W' ∧ ¬ DivAt2 v W'.Δ (minDiscOrd2 v W + 1) ∧ ¬ DivAt2 v W'.c₄ 1 then 1
  else 2

noncomputable def logMinDisc2 (W : WeierstrassCurve F) : ℝ :=
  (∑ᶠ v : HeightOneSpectrum (𝓞 F), (minDiscOrd2 v W : ℝ) * log (Ideal.absNorm v.asIdeal)) /
    finrank ℚ F

noncomputable def logTameCond2 (W : WeierstrassCurve F) : ℝ :=
  (∑ᶠ v : HeightOneSpectrum (𝓞 F), (condExp2 v W : ℝ) * log (Ideal.absNorm v.asIdeal)) /
    finrank ℚ F

def jInv2 (W : WeierstrassCurve F) : F := W.c₄ ^ 3 / W.Δ

end NumberField

def UniformFieldSzpiroBound : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ d : ℕ, ∃ A : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      logMinDisc2 W ≤ (6 + δ) * logTameCond2 W + A * (1 + log |(discr F : ℝ)|)

def UniformAbcImpliesFieldSzpiro : Prop := Uniform3 → UniformFieldSzpiroBound

def SharpFieldSzpiroBound : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      logMinDisc2 W ≤ (6 + δ) * (logTameCond2 W + log |(discr F : ℝ)| / d) + C

def SharpAbcImpliesFieldSzpiro : Prop := UniformNumberFieldAbc → SharpFieldSzpiroBound

def UniformFieldJHeightBound : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ d : ℕ, ∃ A : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      ht (jInv2 W) ≤ (6 + δ) * logTameCond2 W + A * (1 + log |(discr F : ℝ)|)

def UniformAbcImpliesJHeightBound : Prop := Uniform3 → UniformFieldJHeightBound

def SharpFieldJHeightBound : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      ht (jInv2 W) ≤ (6 + δ) * (logTameCond2 W + log |(discr F : ℝ)| / d) + C

def SharpAbcImpliesJHeightBound : Prop := UniformNumberFieldAbc → SharpFieldJHeightBound

def GoodReductionJFinite : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F))),
    {j : F | ∃ W : WeierstrassCurve F, W.Δ ≠ 0 ∧ j = jInv2 W ∧ ∀ v ∉ S, minDiscOrd2 v W = 0}.Finite

def JHeightImpliesGoodReductionFiniteness : Prop := UniformFieldJHeightBound → GoodReductionJFinite

def GcdScaledAbcBound (ε K : ℝ) : Prop :=
  ∀ a b c : ℤ, a ≠ 0 → b ≠ 0 → c ≠ 0 → a + b = c →
    ((max (max |a| |b|) |c| : ℤ) : ℝ) ≤ K * (Int.gcd a b : ℝ) *
      (abcRadical ((a / (Int.gcd a b : ℤ)) * (b / (Int.gcd a b : ℤ)) * (c / (Int.gcd a b : ℤ))).natAbs : ℝ) ^ (1 + ε)

def AbcBoundImpliesGcdScaledBound : Prop := ∀ ε K : ℝ, AbcInequalityAt ε K → GcdScaledAbcBound ε K

def HallPowerBound (ε K : ℝ) : Prop :=
  ∀ x y : ℤ, x ^ 3 ≠ y ^ 2 →
    ((max (max (|x| ^ 3) (y ^ 2)) |x ^ 3 - y ^ 2| : ℤ) : ℝ) ^ ((1 - 5 * ε) / 6) ≤
      K * |((x ^ 3 - y ^ 2 : ℤ) : ℝ)| ^ (1 + ε)

def GcdScaledAbcImpliesHallPowerBound : Prop :=
  ∀ ε K : ℝ, 0 < ε → ε < 1 / 5 → 1 ≤ K → GcdScaledAbcBound ε K → HallPowerBound ε K

def HallPowerBoundsImplyHall : Prop :=
  (∀ ε : ℝ, 0 < ε → ε < 1 / 5 → ∃ K : ℝ, HallPowerBound ε K) → HallConjecture2

def PrimitiveRadicalPowerBound (ε K : ℝ) : Prop :=
  ∀ x y : ℤ, x ^ 3 ≠ y ^ 2 → IsFourthSixthPrimitive x y →
    ((max (max (|x| ^ 3) (y ^ 2)) |x ^ 3 - y ^ 2| : ℤ) : ℝ) ^ ((1 - 5 * ε) / 6) ≤
      K * (weightedRadical x (x ^ 3 - y ^ 2) : ℝ) ^ (1 + ε)

def GcdScaledAbcImpliesRadicalPowerBound : Prop :=
  ∀ ε K : ℝ, 0 < ε → ε < 1 / 5 → 1 ≤ K → GcdScaledAbcBound ε K → PrimitiveRadicalPowerBound ε K

def RadicalPowersImplyPrimitiveBound : Prop :=
  (∀ ε : ℝ, 0 < ε → ε < 1 / 5 → ∃ K : ℝ, PrimitiveRadicalPowerBound ε K) → PrimitiveWeightedRadicalBound

def MinimalModelCommonScaleBound : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → ImportedIsGloballyMinimal W → ∀ u : ℕ, 0 < u →
    (u : ℤ) ^ 4 ∣ W.c₄ → (u : ℤ) ^ 6 ∣ W.c₆ → u ≤ 6

def ExplicitInvariantPowerBound (ε K : ℝ) : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → ImportedIsGloballyMinimal W →
    ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) (1728 * |W.Δ|) : ℤ) : ℝ) ≤
      6 ^ 12 * (K * (36 * (curveWeightedRadical W : ℝ)) ^ (1 + ε)) ^ (6 / (1 - 5 * ε))

def RadicalPowerImpliesInvariantPower : Prop :=
  ∀ ε K : ℝ, 0 < ε → ε < 1 / 5 → 1 ≤ K → MinimalModelCommonScaleBound → PrimitiveRadicalPowerBound ε K → ExplicitInvariantPowerBound ε K

def InvariantPowersImplySzpiroInvariants : Prop :=
  (∀ ε : ℝ, 0 < ε → ε < 1 / 5 → ∃ K : ℝ, ExplicitInvariantPowerBound ε K) → SzpiroInvariantBound

def InvariantBoundImpliesDiscriminantBound : Prop := SzpiroInvariantBound → SzpiroDiscriminantBound

def InvariantBoundImpliesFiniteness : Prop := SzpiroInvariantBound → BoundedRadicalInvariantFiniteness

section ProjectedMinors

variable {F : Type} [Field F] [NumberField F]

noncomputable def localScaleOrder (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : ℤ :=
  (projectiveVanishingOrder v W.Δ - minDiscOrd2 v W) / 12

noncomputable def adjustedC4Order (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : ℤ :=
  projectiveVanishingOrder v W.c₄ - 4 * localScaleOrder v W

noncomputable def adjustedC6Order (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : ℤ :=
  projectiveVanishingOrder v W.c₆ - 6 * localScaleOrder v W

noncomputable def localCommonOrder (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : ℤ :=
  min (3 * adjustedC4Order v W) (min (2 * adjustedC6Order v W) (minDiscOrd2 v W + projectiveVanishingOrder v (1728 : F)))

end ProjectedMinors

def LocalMinimalScaleBound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (W W' : WeierstrassCurve F),
    W.Δ ≠ 0 → IsModelAt2 v W W' → ¬ DivAt2 v W'.Δ (minDiscOrd2 v W + 1) → ∀ t : ℕ,
      DivAt2 v W'.c₄ (4 * t) → DivAt2 v W'.c₆ (6 * t) → DivAt2 v (6 : F) t

open scoped Classical in
def LocalRadicalOrderBound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F),
    W.Δ ≠ 0 → W.c₄ ≠ 0 → W.c₆ ≠ 0 →
      localCommonOrder v W + (if v.valuation F (jInv2 W / 1728) ≠ 1 ∨
          v.valuation F (jInv2 W / 1728 - 1) ≠ 1 then 1 else 0) ≤
        adjustedC4Order v W + adjustedC6Order v W + condExp2 v W + 4 * projectiveVanishingOrder v (6 : F)

def LocalScaleImpliesRadicalOrderBound : Prop := LocalMinimalScaleBound → LocalRadicalOrderBound

def GlobalInvariantHeightComparisons : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F), W.Δ ≠ 0 → W.c₄ ≠ 0 → W.c₆ ≠ 0 →
    logMinDisc2 W ≤ ht (jInv2 W / 1728) + (∑ᶠ v : HeightOneSpectrum (𝓞 F),
        (localCommonOrder v W : ℝ) * log (Ideal.absNorm v.asIdeal)) / finrank ℚ F ∧
    3 * ((∑ᶠ v : HeightOneSpectrum (𝓞 F), (adjustedC4Order v W : ℝ) * log (Ideal.absNorm v.asIdeal)) /
        finrank ℚ F) ≤ ht (jInv2 W / 1728) + (∑ᶠ v : HeightOneSpectrum (𝓞 F),
        (localCommonOrder v W : ℝ) * log (Ideal.absNorm v.asIdeal)) / finrank ℚ F ∧
    2 * ((∑ᶠ v : HeightOneSpectrum (𝓞 F), (adjustedC6Order v W : ℝ) * log (Ideal.absNorm v.asIdeal)) /
        finrank ℚ F) ≤ ht (jInv2 W / 1728) + (∑ᶠ v : HeightOneSpectrum (𝓞 F),
        (localCommonOrder v W : ℝ) * log (Ideal.absNorm v.asIdeal)) / finrank ℚ F + log 2

def ExceptionalJDiscriminantBound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F), W.Δ ≠ 0 → (W.c₄ = 0 ∨ W.c₆ = 0) →
    logMinDisc2 W ≤ 5 * logTameCond2 W + 12 * log 6

def UniformJointHeightEstimate (d : ℕ) (ε A : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
    (1 - 5 * ε) / 6 * max (logMinDisc2 W) (ht (jInv2 W) - log 1728) ≤
      (1 + ε) * (logTameCond2 W + 8) + A * (1 + log |(discr F : ℝ)|)

def UniformAbcImpliesJointEstimate : Prop :=
  ∀ (d : ℕ) (ε A : ℝ), 0 < ε → ε < 1 / 5 → FieldInequalityAt d ε A → LocalRadicalOrderBound → GlobalInvariantHeightComparisons → ExceptionalJDiscriminantBound →
    UniformJointHeightEstimate d ε A

def SharpJointHeightEstimate (d : ℕ) (ε C : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
    (1 - 5 * ε) / 6 * max (logMinDisc2 W) (ht (jInv2 W) - log 1728) ≤
      (1 + ε) * (logTameCond2 W + 8 + log |(discr F : ℝ)| / d) + C

def SharpAbcImpliesJointEstimate : Prop :=
  ∀ (d : ℕ) (ε C : ℝ), 0 < ε → ε < 1 / 5 → SharpInequalityAt2 d ε C → LocalRadicalOrderBound → GlobalInvariantHeightComparisons →
    ExceptionalJDiscriminantBound → SharpJointHeightEstimate d ε C

def UniformJointEstimatesImplyBounds : Prop :=
  (∀ ε : ℝ, 0 < ε → ε < 1 / 5 → ∀ d : ℕ, ∃ A : ℝ, UniformJointHeightEstimate d ε A) → UniformFieldSzpiroBound ∧ UniformFieldJHeightBound

def SharpJointEstimatesImplyBounds : Prop :=
  (∀ ε : ℝ, 0 < ε → ε < 1 / 5 → ∀ d : ℕ, ∃ C : ℝ, SharpJointHeightEstimate d ε C) →
    SharpFieldSzpiroBound ∧ SharpFieldJHeightBound

end ArithmeticResults
