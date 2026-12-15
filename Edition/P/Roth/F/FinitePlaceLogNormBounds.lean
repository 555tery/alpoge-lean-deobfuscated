/- Reading edition
Establishes positivity and additivity for logarithms of finite-place ideal norm products,
bounds weighted logarithmic sums over finite places, and reduces a finite-place estimate
to an initial height bound.
-/

module
public import P.Roth.N.NormalHeightAndExponentRescaling

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open NumberField

variable {F : Type} [Field F] [NumberField F]

theorem absNorm_maximalIdeal_ne_zero (v : FinitePlace F) :
    (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ≠ 0 := by
  exact_mod_cast Ideal.absNorm_eq_zero_iff.not.mpr v.maximalIdeal.ne_bot

theorem log_placesNormProduct_eq_sum (T : Finset (FinitePlace F)) :
    Real.log (placesNormProduct T) = ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) := by
  unfold placesNormProduct
  exact Real.log_prod fun v _ => absNorm_maximalIdeal_ne_zero v

theorem log_placesNormProduct_nonneg2 (T : Finset (FinitePlace F)) : 0 ≤ Real.log (placesNormProduct T) := by
  rw [log_placesNormProduct_eq_sum]
  exact Finset.sum_nonneg fun v _ => Real.log_natCast_nonneg _

theorem sum_log_sub_log_placesNorm_le_excess {N : ℕ} (T : Finset (FinitePlace F))
    (a : FinitePlace F → Fin N → ℕ) :
    ∑ v ∈ T, ∑ i : Fin N, (a v i : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) -
        Real.log (placesNormProduct T) ≤ finiteExponentExcessSum T a := by
  rw [log_placesNormProduct_eq_sum, ← Finset.sum_sub_distrib]
  unfold finiteExponentExcessSum
  refine Finset.sum_le_sum fun v _ => ?_
  have hl := Real.log_natCast_nonneg (Ideal.absNorm v.maximalIdeal.asIdeal)
  have hs : (∑ i, (a v i : ℝ)) ≤ (((∑ i, a v i) - 1 : ℕ) : ℝ) + 1 := by
    have h : ∑ i, a v i ≤ (∑ i, a v i) - 1 + 1 := by omega
    exact_mod_cast h
  rw [← Finset.sum_mul]
  have := mul_le_mul_of_nonneg_right hs hl
  linarith

theorem integral_normal_height_transfer : IntegralNormalHeightTransfer := by
  intro height hOneLeH N q d t u hN F _ _ hd B hB T fI fF y hy c a J hc hw hV hvol hBound ξ hξ hOrth
  simp only [normalHeightTransferConstant] at hBound
  push_cast at hBound
  have hD : 0 ≤ Real.log |(discr F : ℝ)| := by
    rw [Real.log_abs]
    exact Real.log_intCast_nonneg _
  have hT := log_placesNormProduct_nonneg2 T
  have hB1 : 0 ≤ Real.log (matrixFamilyHouse B) := Real.log_nonneg (le_max_left _ _)
  have hCombinedBoundNonneg : 0 ≤ matrixLogBound T B := by unfold matrixLogBound; linarith
  have hFactorLeCombinedBound : matrixDiscriminantHeight B ≤ matrixLogBound T B := by unfold matrixDiscriminantHeight matrixLogBound; linarith
  have hLogPlacesLeCombinedBound : Real.log (placesNormProduct T) ≤ matrixLogBound T B := by unfold matrixLogBound; linarith
  have hOneLeD : (1 : ℝ) ≤ d := by
    rw [← hd]
    exact_mod_cast Module.finrank_pos
  have hA : (0 : ℝ) ≤ (height N q d (2 * t + 1) u : ℝ) := Nat.cast_nonneg _
  have hk : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have h1 := mul_nonneg hA hCombinedBoundNonneg
  have h2 := mul_le_mul_of_nonneg_left hLogPlacesLeCombinedBound (by positivity : (0 : ℝ) ≤ 2 * ((t : ℝ) + 1))
  have h3 := mul_le_mul_of_nonneg_left hFactorLeCombinedBound hA
  have hJNonneg : 0 ≤ J := by nlinarith
  have hJLeDMulJ : J ≤ (d : ℝ) * J := le_mul_of_one_le_left hJNonneg hOneLeD
  have hLogPlacesBound : Real.log (placesNormProduct T) ≤ (d : ℝ) * J / (2 * ((t : ℝ) + 1)) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  refine hOneLeH N q d (2 * t + 1) u hN F hd B hB T fI fF y hy c a J hc hw hV ?_ ?_ ξ hξ hOrth
  · have hden : ((2 * t + 1 : ℕ) : ℝ) + 1 = 2 * ((t : ℝ) + 1) := by push_cast; ring
    rw [hden]
    have hX : (d : ℝ) * J / ((t : ℝ) + 1) = 2 * ((d : ℝ) * J / (2 * ((t : ℝ) + 1))) := by
      rw [show (2 : ℝ) * ((t : ℝ) + 1) = ((t : ℝ) + 1) * 2 by ring, ← div_div]
      ring
    rw [hX] at hvol
    have hex := sum_log_sub_log_placesNorm_le_excess T a
    linarith
  · have h4 := mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * ((t : ℝ) + 1)) hCombinedBoundNonneg
    linarith

end ArithmeticCore.Roth2.Subspace2
