/- Reading edition
Combines a family of rational binary form height bounds with translate separation and
sieve hypotheses to derive squarefree value asymptotics and infinitude at locally
admissible prime arguments.
-/

module
public import P.Arithmetic.P.PolynomialValueCorollariesFromFormBounds
public import P.Arithmetic.P.PolynomialValueReductionStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.PolynomialValues2
open Polynomial

def RationalFormHeightBoundFamily : Prop := ∀ q t : ℕ, 3 ≤ q → ∃ A : ℝ, 0 ≤ A ∧ ArithmeticCore.Gadget.squarefreeFormHeightBound 1 q (1 / ((t : ℝ) + 1)) A

theorem log_radical_family_of_form_bounds (hH : RationalFormHomogeneous) (hS : RationalFormSquarefree) (hC : RationalFormCoeffHeightBound)
    (hE : RationalFormEvalIdentity) (hT : ValuationLossLeLogRadical) (hR : CoprimeFractionHeight) (hQ : RationalFieldBasicFacts) (h : RationalFormHeightBoundFamily) : ReciprocalErrorLogRadicalBounds := by
  intro n t hn
  obtain ⟨A, hA, hF⟩ := h (n + 1) t (by omega)
  exact ⟨A, hA, log_radical_height_of_form_bound hH hS hC hE hT hR hQ (by omega) hF⟩

theorem exists_quarter_form_height_bound (h : RationalFormHeightBoundFamily) (r : ℕ) (hr : 1 ≤ r) :
    ∃ A : ℝ, 0 ≤ A ∧ ArithmeticCore.Gadget.squarefreeFormHeightBound 1 (3 * r + 1) (1 / 4) A := by
  obtain ⟨A, hA, hF⟩ := h (3 * r + 1) 3 (by omega)
  refine ⟨A, hA, ?_⟩
  convert hF using 2
  norm_num

open scoped Classical in
theorem squarefree_asymptotic_of_form_bounds (hH : RationalFormHomogeneous) (hS : RationalFormSquarefree) (hC : RationalFormCoeffHeightBound)
    (hE : RationalFormEvalIdentity) (hT : ValuationLossLeLogRadical) (hR : CoprimeFractionHeight) (hQ : RationalFieldBasicFacts) (hSBasic : SeparatedTranslateProductSeparable)
    (h3 : NoThreeLargeSquareValues) (hW : SeparatedTripleDensityBound) (hM : PowerFreeAsymptoticOfBadCount) (hENondeg : PowerFreeDensitySeriesIdentity) (hSBound2 : SquarefreeIffTwoPowerFree)
    (hK : ConstantPowerFreeCountIdentity) (h : RationalFormHeightBoundFamily) :
    ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∃ η > (0 : ℝ), ∃ C : ℝ, ∀ X : ℕ, 1 ≤ X →
      |(((Finset.Icc 1 X).filter fun m : ℕ => Squarefree (f.eval (m : ℤ))).card : ℝ) -
          ArithmeticResults.SquarefreeValues.powerFreeDensity3 f 2 * X| ≤ C * (X : ℝ) ^ (1 - η) := by
  intro f hsep
  have hCount : ∀ X : ℕ, ((Finset.Icc 1 X).filter fun m : ℕ => Squarefree (f.eval (m : ℤ))).card = powerFreeValueCount f 2 X := by
    intro X
    unfold powerFreeValueCount
    congr 1
    ext m
    simp only [Finset.mem_filter]
    exact and_congr_right fun _ => hSBound2 _
  rw [← hENondeg f hsep 2 le_rfl]
  rcases Nat.eq_zero_or_pos f.natDegree with h0 | hr
  · refine ⟨1, one_pos, 0, fun X _ => ?_⟩
    rw [hCount, hK f hsep h0 2 le_rfl X, sub_self, abs_zero, zero_mul]
  · obtain ⟨A, -, hF⟩ := exists_quarter_form_height_bound h f.natDegree hr
    obtain ⟨C, hC'⟩ := power_free_asymptotic_of_form_bound hH hS hC hE hT hR hQ hSBasic h3 hW hM hsep hr le_rfl hF
    exact ⟨windowExponent f.natDegree A / 2, by unfold windowExponent; positivity, C, fun X _ => by rw [hCount]; exact hC' X⟩

theorem infinite_prime_values_of_form_bounds (hH : RationalFormHomogeneous) (hS : RationalFormSquarefree) (hC : RationalFormCoeffHeightBound)
    (hE : RationalFormEvalIdentity) (hT : ValuationLossLeLogRadical) (hR : CoprimeFractionHeight) (hQ : RationalFieldBasicFacts) (hSBasic : SeparatedTranslateProductSeparable)
    (h3 : NoThreeLargeSquareValues) (hW : SeparatedTripleDensityBound) (hP : InfiniteSquarefreePrimesOfBadCount) (hK : ConstantInfiniteSquarefreePrimes) (hL : LocalAdmissibilityOfCoprimeWitnesses)
    (h : RationalFormHeightBoundFamily) :
    ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable →
      (∀ l : ℕ, l.Prime → ∃ a : ℤ, IsCoprime a l ∧ ¬ ((l : ℤ) ^ 2 ∣ f.eval a)) →
        {p : ℕ | p.Prime ∧ Squarefree (f.eval (p : ℤ))}.Infinite := by
  intro f hsep hloc
  rcases Nat.eq_zero_or_pos f.natDegree with h0 | hr
  · exact hK f hsep h0 hloc
  · obtain ⟨A, -, hF⟩ := exists_quarter_form_height_bound h f.natDegree hr
    exact infinite_squarefree_primes_of_form hH hS hC hE hT hR hQ hSBasic h3 hW hP hsep hr (hL f hloc) hF

end ArithmeticCore.PolynomialValues2
