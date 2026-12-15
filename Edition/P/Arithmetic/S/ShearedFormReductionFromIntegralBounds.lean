/- Reading edition
Combines small integral representatives and auxiliary arithmetic hypotheses in a binary
form reduction using homogeneous scaling and preservation of the coordinate ideal under
shearing.
-/

import P.Arithmetic.S.ShearedRelationDataSpecifications

noncomputable section
namespace ArithmeticCore.Gadget
open MvPolynomial NumberField Module ArithmeticCore.HeightElimination ArithmeticCore.F

namespace BoundedShearFromCoordinateBounds

variable {F : Type} [Field F] [NumberField F]

theorem homogeneousEval_smul {R : Type} [CommRing R] {G : MvPolynomial (Fin 2) R} {n : ℕ}
    (hG : G.IsHomogeneous n) (c x y : R) : evalBinaryForm G (c * x) (c * y) = c ^ n * evalBinaryForm G x y := by
  unfold evalBinaryForm
  have hPairMulEq : (![c * x, c * y] : Fin 2 → R) = fun i => c * ![x, y] i := by
    funext i
    fin_cases i <;> rfl
  rw [hPairMulEq, eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hdeg : (∑ i ∈ m.support, m i) = n := by
    have := hG (mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum, Finsupp.degree] using this
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  ring

theorem lD_nonneg : 0 ≤ onePlusLogAbsDiscriminant F := by
  unfold onePlusLogAbsDiscriminant
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h
  linarith

theorem ht_nonneg (x : F) : 0 ≤ StatementData.ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem log_house_le_of_infinite_place_le_exp {x : 𝓞 F} {L : ℝ} (hL : 0 ≤ L) (h : ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp L) :
    logHouse x ≤ L := by
  have h1 : house (x : F) ≤ Real.exp L := by
    refine (pi_norm_le_iff_of_nonneg (Real.exp_pos L).le).2 fun φ => ?_
    simpa using h (InfinitePlace.mk φ)
  have h2 : max 1 (house (x : F)) ≤ Real.exp L := max_le (Real.one_le_exp hL) h1
  unfold logHouse
  calc Real.log (max 1 (house (x : F))) ≤ Real.log (Real.exp L) := Real.log_le_log (by positivity) h2
    _ = L := Real.log_exp L

theorem span_pair_eq_add_smul {R : Type} [CommRing R] (x y j : R) : Ideal.span {x + j * y, y} = Ideal.span {x, y} := by
  apply le_antisymm
  · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨Ideal.add_mem _ (Ideal.subset_span (by simp)) (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))),
      Ideal.subset_span (by simp)⟩
  · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    refine ⟨?_, Ideal.subset_span (by simp)⟩
    have h := Ideal.sub_mem (Ideal.span {x + j * y, y})
      (Ideal.subset_span (show x + j * y ∈ ({x + j * y, y} : Set R) by simp))
      (Ideal.mul_mem_left _ j (Ideal.subset_span (show y ∈ ({x + j * y, y} : Set R) by simp)))
    simpa using h

end BoundedShearFromCoordinateBounds

open BoundedShearFromCoordinateBounds in
theorem sheared_form_reduction_of_bounds : BoundedShearFromCoordinateBounds := by
  intro hComparison2 hSetAux hTransfer36 hAlg hCoeff _ F _ _ q G B a b hG hhom hB hGEstimate3 hb hVal2
  obtain ⟨a₁, μ, hμ, hab, hmax, hnorm⟩ := hComparison2 F a b hb
  have hMuCastNeZero : (μ : F) ≠ 0 := by exact_mod_cast hμ
  have hbF : (b : F) ≠ 0 := by exact_mod_cast hb
  have hPoint4 : (a₁ : F) / μ = (a : F) / b := by
    rw [div_eq_div_iff hMuCastNeZero hbF]
    have h : ((a₁ * b : 𝓞 F) : F) = ((μ * a : 𝓞 F) : F) := by rw [hab]
    push_cast at h
    linear_combination h
  have hLow4 := hSetAux F a₁ μ hμ (by rw [hPoint4]; exact hmax)
  rw [hPoint4] at hLow4
  obtain ⟨j, hj, hj0, hValAux3⟩ := hTransfer36 F q G hG hhom a₁ μ _ hLow4
  have hGOne : evalBinaryForm G a₁ μ ≠ 0 := by
    intro h0
    have e : μ ^ q * evalBinaryForm G a b = b ^ q * evalBinaryForm G a₁ μ := by
      rw [← homogeneousEval_smul hhom μ a b, ← homogeneousEval_smul hhom b a₁ μ,
        mul_comm b a₁, hab, mul_comm b μ]
    rw [h0, mul_zero] at e
    exact mul_ne_zero (pow_ne_zero _ hμ) hVal2 e
  have hL : 0 ≤ StatementData.ht ((a : F) / b) + onePlusLogAbsDiscriminant F := add_nonneg (ht_nonneg _) lD_nonneg
  have hM : ∀ w : InfinitePlace F, max (w (a₁ : F)) (w (μ : F)) ≤ Real.exp (StatementData.ht ((a : F) / b) + onePlusLogAbsDiscriminant F) := by
    intro w
    have hpos : 0 < max (w (a₁ : F)) (w (μ : F)) :=
      lt_max_of_lt_right (InfinitePlace.pos_iff.2 hMuCastNeZero)
    exact (Real.log_le_iff_le_exp hpos).1 (hmax w)
  have hjSuccLe : (j : ℝ) ≤ finrank ℚ F + q := by exact_mod_cast hj
  refine ⟨a₁ + j * μ, μ, j, by rw [add_sub_cancel_right]; exact hab, hμ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [(hAlg (𝓞 F) (j : 𝓞 F) G).2.1 a₁ μ]
    exact hGOne
  · rw [(hAlg (𝓞 F) (j : 𝓞 F) G).2.2.1]
    exact hj0
  · intro i
    have h1 := hCoeff F q G B j hhom hB hGEstimate3 i
    have h2 : Real.log (2 * ((j : ℝ) + 1)) ≤ Real.log (2 * (finrank ℚ F + q + 1)) :=
      Real.log_le_log (by positivity) (by linarith)
    have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) q)
    linarith
  · intro w
    push_cast
    exact hValAux3 w
  · have hn : (0 : ℝ) < finrank ℚ F + q + 1 := by positivity
    refine log_house_le_of_infinite_place_le_exp (by have := Real.log_nonneg     (by linarith : (1 : ℝ) ≤ finrank ℚ F + q + 1); linarith)
      fun w => ?_
    rw [Real.exp_add, Real.exp_log hn]
    have h1 : w ((a₁ + j * μ : 𝓞 F) : F) ≤ w (a₁ : F) + j * w (μ : F) := by
      push_cast
      calc w ((a₁ : F) + j * μ) ≤ w (a₁ : F) + w ((j : F) * μ) := w.1.add_le _ _
        _ = w (a₁ : F) + j * w (μ : F) := by rw [map_mul, InfinitePlace.map_natCast]
    have ha := (le_max_left _ _).trans (hM w)
    have hm := (le_max_right _ _).trans (hM w)
    have hj' : (j : ℝ) * w (μ : F) ≤ j * Real.exp (StatementData.ht ((a : F) / b) + onePlusLogAbsDiscriminant F) :=
      mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg j)
    have he := Real.exp_pos (StatementData.ht ((a : F) / b) + onePlusLogAbsDiscriminant F)
    nlinarith
  · exact log_house_le_of_infinite_place_le_exp hL fun w => (le_max_right _ _).trans (hM w)
  · rw [span_pair_eq_add_smul]
    exact hnorm

end ArithmeticCore.Gadget
