/- Reading edition
Combines squarefree form height bounds with valuation, counting and sieve estimates to
derive polynomial height bounds, power-free asymptotics and density results for squarefree
values at primes.
-/

module
public import P.Arithmetic.R.RationalBinaryFormReductionStatements
public import P.Arithmetic.S.SeparatedTranslateProductConditions
public import P.Arithmetic.S.SquarefreePrimeDensityDefinitions
public import P.Arithmetic.N.NumberFieldPolynomialRadicalStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.PolynomialValues2
open Polynomial NumberField

theorem log_radical_height_of_form_bound (hH : RationalFormHomogeneous) (hS : RationalFormSquarefree) (hC : RationalFormCoeffHeightBound) (hE : RationalFormEvalIdentity)
    (hT : ValuationLossLeLogRadical) (hR : CoprimeFractionHeight) (hQ : RationalFieldBasicFacts) {n : ℕ} {δ A : ℝ} (hn : 1 ≤ n)
    (hF : ArithmeticCore.Gadget.squarefreeFormHeightBound 1 (n + 1) δ A) : LogRadicalHeightBound2 n δ A := by
  intro g hg hsep B hB a b hab hNonzero hProd
  have hb : b ≠ 0 := left_ne_zero_of_mul hNonzero
  have key := hF ℚ (Module.finrank_self ℚ) (yHomogenization g) (hg ▸ hH g) (hS g (hg ▸ hn) hsep) B (hC g B hB)
    (a : 𝓞 ℚ) (b : 𝓞 ℚ) (hQ.2 b hb) (by rw [hE]; exact hQ.2 _ hNonzero)
    (by rw [hQ.1, hR a b hab hb]; exact hProd)
  rw [hR a b hab hb] at key
  have hc := hT (n + 1) (yHomogenization g) a b _ hab hNonzero (hE g a b)
  push_cast at key
  linarith

theorem bad_count_of_log_radical_height (hS : SeparatedTranslateProductSeparable) (h3 : NoThreeLargeSquareValues) (hW : SeparatedTripleDensityBound) {f : ℤ[X]}
    (hsep : (f.map (Int.castRingHom ℚ)).Separable) (hr : 1 ≤ f.natDegree) {A : ℝ}
    (hL : LogRadicalHeightBound2 (3 * f.natDegree) (1 / 4) A) :
    ∃ C : ℝ, ∀ X : ℕ, (squarefreeValueCount2 f X : ℝ) ≤ C * (X : ℝ) ^ (1 - windowExponent f.natDegree A) := by
  obtain ⟨l₀, hl⟩ := hS f hsep
  obtain ⟨M, hM⟩ := h3 f A l₀ hsep hr hL hl
  have hη : 0 < windowExponent f.natDegree A := by unfold windowExponent; positivity
  have hEtaSmall2 : windowExponent f.natDegree A ≤ 1 / 2 := (hEtaBound18 hr).trans (by norm_num)
  obtain ⟨C, hC⟩ := hW (hasLargePrimeSquareDivisor f) _ l₀ M hη hEtaSmall2 hM
  exact ⟨C, fun X => hC X⟩
where
  hEtaBound18 {r : ℕ} {A : ℝ} (hr : 1 ≤ r) : windowExponent r A ≤ 1 / 8 := by
    have h1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
    have hAuxBound : (8 : ℝ) ≤ 8 * r * (|A| + 1) := by nlinarith [abs_nonneg A]
    unfold windowExponent
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith

theorem bad_count_of_form_bound (hH : RationalFormHomogeneous) (hS : RationalFormSquarefree) (hC : RationalFormCoeffHeightBound) (hE : RationalFormEvalIdentity)
    (hT : ValuationLossLeLogRadical) (hR : CoprimeFractionHeight) (hQ : RationalFieldBasicFacts) (hSBasic : SeparatedTranslateProductSeparable) (h3 : NoThreeLargeSquareValues) (hW : SeparatedTripleDensityBound)
    {f : ℤ[X]} (hsep : (f.map (Int.castRingHom ℚ)).Separable) (hr : 1 ≤ f.natDegree) {A : ℝ}
    (hF : ArithmeticCore.Gadget.squarefreeFormHeightBound 1 (3 * f.natDegree + 1) (1 / 4) A) :
    ∃ C : ℝ, ∀ X : ℕ, (squarefreeValueCount2 f X : ℝ) ≤ C * (X : ℝ) ^ (1 - windowExponent f.natDegree A) :=
  bad_count_of_log_radical_height hSBasic h3 hW hsep hr (log_radical_height_of_form_bound hH hS hC hE hT hR hQ (by omega) hF)

theorem power_free_asymptotic_of_form_bound (hH : RationalFormHomogeneous) (hS : RationalFormSquarefree) (hC : RationalFormCoeffHeightBound) (hE : RationalFormEvalIdentity)
    (hT : ValuationLossLeLogRadical) (hR : CoprimeFractionHeight) (hQ : RationalFieldBasicFacts) (hSBasic : SeparatedTranslateProductSeparable) (h3 : NoThreeLargeSquareValues) (hW : SeparatedTripleDensityBound)
    (hM : PowerFreeAsymptoticOfBadCount) {f : ℤ[X]} (hsep : (f.map (Int.castRingHom ℚ)).Separable) (hr : 1 ≤ f.natDegree) {k : ℕ}
    (hk : 2 ≤ k) {A : ℝ} (hF : ArithmeticCore.Gadget.squarefreeFormHeightBound 1 (3 * f.natDegree + 1) (1 / 4) A) :
    ∃ C : ℝ, ∀ X : ℕ, |(powerFreeValueCount f k X : ℝ) - powerFreeDensitySeries f k * X| ≤ C * (X : ℝ) ^ (1 - windowExponent f.natDegree A / 2) :=
  hM f k _ hsep hr hk (by unfold windowExponent; positivity) (bad_count_of_log_radical_height.hEtaBound18 hr)
    (bad_count_of_form_bound hH hS hC hE hT hR hQ hSBasic h3 hW hsep hr hF)

theorem infinite_squarefree_primes_of_form (hH : RationalFormHomogeneous) (hS : RationalFormSquarefree) (hC : RationalFormCoeffHeightBound)
    (hE : RationalFormEvalIdentity) (hT : ValuationLossLeLogRadical) (hR : CoprimeFractionHeight) (hQ : RationalFieldBasicFacts) (hSBasic : SeparatedTranslateProductSeparable) (h3 : NoThreeLargeSquareValues)
    (hW : SeparatedTripleDensityBound) (hP : InfiniteSquarefreePrimesOfBadCount) {f : ℤ[X]} (hsep : (f.map (Int.castRingHom ℚ)).Separable)
    (hr : 1 ≤ f.natDegree) (hl : locallyAdmissible f) {A : ℝ}
    (hF : ArithmeticCore.Gadget.squarefreeFormHeightBound 1 (3 * f.natDegree + 1) (1 / 4) A) :
    {p : ℕ | p.Prime ∧ Squarefree (f.eval (p : ℤ))}.Infinite :=
  hP f _ hsep hr hl (by unfold windowExponent; positivity) (bad_count_of_log_radical_height.hEtaBound18 hr)
    (bad_count_of_form_bound hH hS hC hE hT hR hQ hSBasic h3 hW hsep hr hF)

theorem number_field_height_of_form_bound (hH : NumberFieldFormHomogeneous) (hS : NumberFieldFormSquarefree) (hC : NumberFieldFormCoeffHeightBound)
    (hE : NumberFieldFormEvalIdentity) (hT : ValuationLossLePolynomialLogRadical) (hB : NumberFieldBasicFacts) {d n : ℕ} {δ A : ℝ} (hn : 2 ≤ n) (hδ : δ ≤ 1)
    (hA : 0 ≤ A) (hF : ArithmeticCore.Gadget.squarefreeFormHeightBound d (n + 1) δ A) : NumberFieldPolynomialHeightBound d n δ A := by
  intro F _ _ hd g hg hsep B hBAux x hx
  obtain ⟨hz, hD, hrep⟩ := hB F
  obtain ⟨a, b, hb, rfl⟩ := hrep x
  have hB0 : 0 ≤ B := le_trans (Real.log_nonneg (le_max_left _ _)) (hBAux 0)
  have hn' : (0 : ℝ) ≤ (n : ℝ) - 1 - δ := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  by_cases hProd : A * (ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F + B) ≤ StatementData.ht ((a : F) / b)
  · have hVal2 : ArithmeticCore.Gadget.evalBinaryForm (augmentedHomogenization2 g) a b ≠ 0 := by
      intro h0
      have h1 := hE F g a b hb
      rw [h0] at h1
      have hb' : (b : F) ≠ 0 := by exact_mod_cast hb
      have h2 : (b : F) ^ (g.natDegree + 1) * aeval ((a : F) / b) g ≠ 0 := mul_ne_zero (pow_ne_zero _ hb') hx
      exact h2 (by rw [← h1]; rfl)
    have key := hF F hd (augmentedHomogenization2 g) (hg ▸ hH F g) (hS F g (by omega) hsep) B (hC F g B hBAux) a b hb hVal2 hProd
    have ht := hT F g a b hb hx
    rw [hg] at ht
    push_cast at key
    have : 0 ≤ ((n : ℝ) - 1 - δ) * A * (ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F + B) := by positivity
    linarith
  · have h2 : ((n : ℝ) - 1 - δ) * StatementData.ht ((a : F) / b) ≤ ((n : ℝ) - 1 - δ) * (A * (ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F + B)) :=
      mul_le_mul_of_nonneg_left (le_of_lt (not_le.mp hProd)) hn'
    have := hz g ((a : F) / b)
    linarith

theorem squarefree_prime_density_of_form (hH : RationalFormHomogeneous) (hS : RationalFormSquarefree) (hC : RationalFormCoeffHeightBound)
    (hE : RationalFormEvalIdentity) (hT : ValuationLossLeLogRadical) (hR : CoprimeFractionHeight) (hQ : RationalFieldBasicFacts) (hSBasic : SeparatedTranslateProductSeparable) (h3 : NoThreeLargeSquareValues)
    (hW : SeparatedTripleDensityBound) (hD : SquarefreePrimeDensityLimit) (hA : PositiveGoodResidueDensity) (hInput20 : PrimeNumberTheoremInProgressions) {f : ℤ[X]}
    (hsep : (f.map (Int.castRingHom ℚ)).Separable) (hr : 1 ≤ f.natDegree) {A : ℝ}
    (hF : ArithmeticCore.Gadget.squarefreeFormHeightBound 1 (3 * f.natDegree + 1) (1 / 4) A) :
    ∃ c : ℝ, (locallyAdmissible f → 0 < c) ∧ Filter.Tendsto (sieveDensity f) Filter.atTop (nhds c) ∧
      Filter.Tendsto (fun X : ℕ => (squarefreePrimeValueCount f X : ℝ) * Real.log X / X) Filter.atTop (nhds c) := by
  obtain ⟨c, h1, h2⟩ := hD hInput20 f _ hsep hr (by unfold windowExponent; positivity) (bad_count_of_log_radical_height.hEtaBound18 hr)
    (bad_count_of_form_bound hH hS hC hE hT hR hQ hSBasic h3 hW hsep hr hF)
  refine ⟨c, fun hl => ?_, h1, h2⟩
  obtain ⟨c₀, hc₀, hle⟩ := hA f hsep hr hl
  have hpos : ∀ z, 0 < ((sieveModulus z).totient : ℝ) := fun z => by
    have : 0 < sieveModulus z := pow_pos (primorial_pos z) 2
    exact_mod_cast Nat.totient_pos.mpr this
  have hControl4 : ∀ z, c₀ ≤ sieveDensity f z := fun z => by
    unfold sieveDensity
    rw [le_div_iff₀ (hpos z)]
    exact hle z
  exact lt_of_lt_of_le hc₀ (ge_of_tendsto' h1 hControl4)

end ArithmeticCore.PolynomialValues2
