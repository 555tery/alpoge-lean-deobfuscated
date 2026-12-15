/- Reading edition
Combines elimination minor estimates and root bounds in a height argument, transferring
absolute value bounds from signed minors to polynomial coefficients.
-/

import P.Arithmetic.N.NormalizedHeightBoundSteps

noncomputable section
namespace ArithmeticCore.WeightedCopyFamily.IsolatedPointHeightBound
open NumberField Height MvPolynomial Module

namespace HeightBoundFromEliminationEstimates

theorem abs_coeff_le_of_minor_bound {F : Type} [Field F] (v : AbsoluteValue F ℝ) {r n : ℕ} (f : Fin r → MvPolynomial (Fin r) F)
    (j : Fin r) (p : Polynomial F)
    (hp : ∀ k, p.coeff k = 0 ∨
      ∃ (m : ℕ) (importedIteratedJumpAckermannBound : Fin m → Fin r → Fin (rowDegreeBound r n + 1))
        (sigmaMatrices : Fin m → (Fin r → Fin (degreeBound13 r n + 1)) × Fin (degreeBound13 r n + 1)), m ≤ minorSizeBound r n ∧
        (p.coeff k = ((eliminationMatrix3 f j (degreeBound13 r n) (rowDegreeBound r n)).submatrix importedIteratedJumpAckermannBound sigmaMatrices).det ∨
          p.coeff k = -((eliminationMatrix3 f j (degreeBound13 r n) (rowDegreeBound r n)).submatrix importedIteratedJumpAckermannBound sigmaMatrices).det))
    (x : ℝ) (hx : 0 ≤ x)
    (hDet3 : ∀ (m : ℕ) (importedIteratedJumpAckermannBound : Fin m → Fin r → Fin (rowDegreeBound r n + 1))
      (sigmaMatrices : Fin m → (Fin r → Fin (degreeBound13 r n + 1)) × Fin (degreeBound13 r n + 1)), m ≤ minorSizeBound r n →
      v ((eliminationMatrix3 f j (degreeBound13 r n) (rowDegreeBound r n)).submatrix importedIteratedJumpAckermannBound sigmaMatrices).det ≤ x) (k : ℕ) :
    v (p.coeff k) ≤ x := by
  rcases hp k with h | ⟨m, importedIteratedJumpAckermannBound, sigmaMatrices, hm, h | h⟩
  · rw [h, map_zero]
    exact hx
  · rw [h]
    exact hDet3 m importedIteratedJumpAckermannBound sigmaMatrices hm
  · rw [h, AbsoluteValue.map_neg]
    exact hDet3 m importedIteratedJumpAckermannBound sigmaMatrices hm

theorem one_le_minor_constant {r n : ℕ} (hn : 1 ≤ n) : 1 ≤ minorConstant r n := by
  have hAction4 : 0 < minorSizeBound r n := by unfold minorSizeBound; positivity
  have heq : 0 < coeffBound4 n := by unfold coeffBound4; positivity
  unfold minorConstant
  exact Nat.one_le_iff_ne_zero.mpr (by positivity)

theorem log_height_one_pair (F : Type) [Field F] [NumberField F] : logHeight ![(1 : F), 1] = 0 := by
  have h : ![(1 : F), 1] = 1 := by
    ext i
    fin_cases i <;> rfl
  rw [h, logHeight_one]

end HeightBoundFromEliminationEstimates

open HeightBoundFromEliminationEstimates in
theorem height_bound_of_elimination_estimates : HeightBoundFromEliminationEstimates := by
  intro hCompat6 hScoreBound hCoeff hExists6 hLocalCriterion2 hRoot hLocal8 hAux10 hEBound4 hLog exists_row_support_data κ τ F _ _ _ _ _ _ c z n S s hcard hzs hc hD
  set r := Fintype.card {t // t ≠ s} with hr
  let e : Fin r ≃ {t // t ≠ s} := (Fintype.equivFin _).symm
  have hSizeAux16 : r + 1 = Fintype.card τ := by
    rw [hr, Fintype.card_subtype_compl (fun t => t = s), Fintype.card_subtype_eq]
    have : 0 < Fintype.card τ := Fintype.card_pos_iff.mpr ⟨s⟩
    omega
  have hTauBound : Fintype.card τ ≤ n := by
    rw [Fintype.card_sum] at hcard
    omega
  have hrn : r + 1 ≤ n := by omega
  have hn : 1 ≤ n := by omega
  set f := dehomogenizedPoly c s e S.R
  set a : Fin r → F := fun i => z (e i).1
  obtain ⟨hZeroTerm, hJac⟩ := hCompat6 κ τ F c z n S s r e hzs hD
  have hdeg := hScoreBound κ τ F c z n S s r e hD
  set d : ℝ := (finrank ℚ F : ℝ)
  set A : ℝ := (minorConstant r n : ℝ) with hA
  set E : ℕ := minorExponent r n
  have hA1 : 1 ≤ A := by
    rw [hA]
    exact_mod_cast one_le_minor_constant hn
  have hCoeffHeight7 := hAux10 F κ c hc
  have hCoord : ∀ i : Fin r, logHeight ![a i, 1] ≤ d * Real.log A + E * logHeight c + d * Real.log 2 := by
    intro i
    obtain ⟨p, hp0, hpa, hpc⟩ := hExists6 F r n f a i hn hdeg hZeroTerm hJac
    have hRoot5 := hRoot F p (a i) hp0 hpa
    have hloc := hLocal8 F (Fin (p.natDegree + 1)) κ (fun k => p.coeff k) c A E hA1
      (fun v _ k => by
        have hB : 1 ≤ max 1 (⨆ k, v (c k)) := le_max_left _ _
        refine abs_coeff_le_of_minor_bound v f i p hpc _ (by positivity) (fun m importedIteratedJumpAckermannBound sigmaMatrices hm => ?_) k
        exact (hLocalCriterion2 F v r n f i _ hn hB hdeg
          (fun i γ => (hCoeff κ τ F c z n S s r e v hcard hD i γ).1) m importedIteratedJumpAckermannBound sigmaMatrices hm).1)
      (fun v hWitness k => by
        have hB : 1 ≤ max 1 (⨆ k, v (c k)) := le_max_left _ _
        have hna : IsNonarchimedean v := AdmissibleAbsValues.isNonarchimedean v hWitness
        refine abs_coeff_le_of_minor_bound v f i p hpc _ (by positivity) (fun m importedIteratedJumpAckermannBound sigmaMatrices hm => ?_) k
        exact (hLocalCriterion2 F v r n f i _ hn hB hdeg
          (fun i γ => (hCoeff κ τ F c z n S s r e v hcard hD i γ).1) m importedIteratedJumpAckermannBound sigmaMatrices hm).2 hna
          (fun i γ => (hCoeff κ τ F c z n S s r e v hcard hD i γ).2 hna))
    rw [hCoeffHeight7] at hloc
    linarith
  have hsum : logHeight z ≤ ∑ i : Fin r, logHeight ![a i, 1] := by
    refine (hEBound4 F τ z s hzs).trans (le_of_eq ?_)
    rw [Fintype.sum_eq_add_sum_subtype_ne _ s, hzs, log_height_one_pair, zero_add]
    exact (Equiv.sum_comp e (fun t : {t // t ≠ s} => logHeight ![z t.1, 1])).symm
  have hsum' : logHeight z ≤ r * (d * Real.log A + E * logHeight c + d * Real.log 2) := by
    refine hsum.trans ?_
    refine (Finset.sum_le_sum fun i _ => hCoord i).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hLogA := hLog r n hn hrn
  obtain ⟨hOneLe2, hCTwoLe⟩ := exists_row_support_data n r hn hrn
  set L : ℕ := minorSizeBound r n * (r * (rowDegreeBound r n + 1)) + r * degreeBound13 r n * minorSizeBound r n * (2 * n * (n + 1))
  have hScaleBound41 : (r : ℝ) * E ≤ isolatedPointHeightFactor n := by exact_mod_cast hOneLe2
  have hChain10 : (r : ℝ) * (L + 1) ≤ isolatedPointHeightFactor n := by exact_mod_cast hCTwoLe
  have hLogTwo : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (x := 2) (by norm_num)
    linarith
  have hdNonneg : 0 ≤ d := by positivity
  have hhNonneg2 : 0 ≤ logHeight c := logHeight_nonneg c
  have hr0 : (0 : ℝ) ≤ r := by positivity
  have h1 : d * Real.log A ≤ d * L := mul_le_mul_of_nonneg_left (by rw [hA]; exact hLogA) hdNonneg
  have h2 : d * Real.log 2 ≤ d * 1 := mul_le_mul_of_nonneg_left hLogTwo hdNonneg
  have h3 : (r : ℝ) * (d * Real.log A) ≤ r * (d * L) := mul_le_mul_of_nonneg_left h1 hr0
  have h4 : (r : ℝ) * (d * Real.log 2) ≤ r * (d * 1) := mul_le_mul_of_nonneg_left h2 hr0
  have h5 : (r : ℝ) * (L + 1) * d ≤ isolatedPointHeightFactor n * d := mul_le_mul_of_nonneg_right hChain10 hdNonneg
  have h6 : (r : ℝ) * E * logHeight c ≤ isolatedPointHeightFactor n * logHeight c := mul_le_mul_of_nonneg_right hScaleBound41 hhNonneg2
  nlinarith

end ArithmeticCore.WeightedCopyFamily.IsolatedPointHeightBound
