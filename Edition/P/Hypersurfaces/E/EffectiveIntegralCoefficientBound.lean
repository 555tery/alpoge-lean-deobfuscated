/- Reading edition
Combines valuation estimates and lattice basis bounds to bound transformed integral
coefficients by c|D|ᵏ under the stated ideal membership conditions on the form and its
partial derivatives.
-/

import P.Hypersurfaces.A.ArithmeticHeightAndDescentStatements
import P.Hypersurfaces.J.JacobianCertificatesAndLatticeReduction
set_option autoImplicit false
noncomputable section
open MvPolynomial Module NumberField
namespace SmoothHypersurfaces2
open JacobianAndLatticeBounds

theorem second_effective_of_lattice_bounds : SubstitutionLaws → ValuationIntegralityCriteria → IntegralScalingGradientBound → ValuationChangeOfVariablesBounds → ComplexChangeOfVariablesBounds → LatticeBasisCoordinateBound → IntegralCoefficientBound → IntegerFormCoefficientBound := by
  intro hbStep interleave2 tm binaryEncode hAtom gatherAt ms n d hd
  obtain ⟨c, hc⟩ := ms n d 1 hd
  obtain ⟨c₂, h₂⟩ := tm n d 1 (by omega)
  obtain ⟨c₃, h₃⟩ := hAtom n d
  obtain ⟨c₄, h₄⟩ := gatherAt n
  refine ⟨c₃ * (c₂ * (c + 1) ^ c₂) * ((⌈c₄⌉₊ + 1) * d * (c₂ * (c + 1) ^ c₂)) ^ d, c * c₂ + (1 + c * c₂) * d, fun F D hF D_one_pos hD => ?_⟩
  have hQ := hF.map (Int.castRingHom ℚ)
  obtain ⟨-, s2, hSumEstimate3, hFrame6, hFrame7, hFrame8, -⟩ := hbStep n ℚ (map (Int.castRingHom ℚ) F)
  obtain ⟨g, hg⟩ := hc ℚ (finrank_self ℚ) D.natAbs _ (Int.natAbs_pos.2 D_one_pos) hQ fun O h => ⟨map (Int.castRingHom O) F, by rw [map_map, RingHom.ext_int (RingHom.comp _ _)],
    eq_zero_of_jacobian_certificate hD ((O.valuation_eq_one_iff _).2 (by
      show O.valuation (D : ℚ) = 1
      rw [Nat.cast_natAbs, Int.cast_abs] at h
      rcases abs_choice (D : ℚ) with e | e
      · rwa [e] at h
      · rwa [e, Valuation.map_neg] at h))⟩
  have hNPos4 : (1 : ℝ) ≤ |(D : ℝ)| := by exact_mod_cast Int.one_le_abs D_one_pos
  have p1 := one_le_pow₀ (n := c) hNPos4
  have c0 : (0 : ℝ) ≤ c := c.cast_nonneg
  have H1 : 1 ≤ (c + 1) * |(D : ℝ)| ^ c := one_le_mul_of_one_le_of_one_le (by linarith) p1
  simp only [discr_rat, Int.cast_one, abs_one, mul_one, Nat.cast_natAbs, Int.cast_abs] at hg
  obtain ⟨b, E, prodB, hCastNonneg2, hE, t1, t2, hEstimate13⟩ := h₂ ℚ _ _ (finrank_self ℚ).le H1 (hSumEstimate3 g.val d hQ) (hFrame7 g (eq_zero_of_jacobian_certificate hD (Int.cast_ne_zero.2 D_one_pos).isUnit)) fun α =>
    ⟨⟨1, one_pos, Nat.cast_one.trans_le H1, by rw [Nat.cast_one, one_mul]; exact (hg α).1⟩, fun ι => ((hg α).2 ι).trans (by linarith)⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : GL (Fin n) ℚ, γ.val = (b : ℚ) • g.val := ⟨Units.mk0 (b : ℚ) (Nat.cast_ne_zero.2 prodB.ne') • g, rfl⟩
  rw [← hFrame6 _ _ d hQ, ← hγ] at t1 t2 hEstimate13
  have io (y : ℚ) : (∀ O : ValuationSubring ℚ, y ∈ O) ↔ IsIntegral ℤ y := by simpa using interleave2.1 ℚ 1 y one_pos
  have t0 : (d * D * E : ℤ) ≠ 0 := mul_ne_zero (mul_ne_zero (by omega) D_one_pos) (by omega)
  have lift2 (O : ValuationSubring ℚ) := (binaryEncode n d ℚ O _ hQ).2.2 γ ((d * D * E : ℤ) : ℚ) hd (intCast_mem O _) (fun α => ⟨by rw [coeff_map]; exact intCast_mem O _, (io _).2 (t1 α) O⟩)
    (by push_cast; exact (binaryEncode n d ℚ O _ hQ).2.1 _ _ (natCast_mem O E) (low hF hD O)) (by
      rw [mul_comm]
      push_cast
      exact (binaryEncode n d ℚ O _ (hSumEstimate3 γ.val d hQ)).2.1 _ _ (mul_mem (natCast_mem O d) (intCast_mem O D)) (t2 O))
  obtain ⟨Q, hFirstProduct, hSecondProduct⟩ := exists_lattice_map_of_integral_denominators t0 fun i j => ⟨(io _).1 fun O => (lift2 O i j).1, (io _).1 fun O => (lift2 O i j).2⟩
  obtain ⟨β, hβ⟩ := h₄ _ _ Q (finrank_fin_fun ℤ) hFirstProduct
  obtain ⟨u, hu⟩ := hSecondProduct c₄ β hβ
  refine ⟨u, fun α => ?_⟩
  have T1 : (1 : ℝ) ≤ |((d * D * E : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs t0
  have widthFactor : (1 : ℝ) ≤ (⌈c₄⌉₊ + 1 : ℕ) := Nat.one_le_cast.2 (Nat.le_add_left 1 _)
  have k := (h₃ _ _ ((hSumEstimate3 γ.val d hQ).map (algebraMap ℚ ℂ)) ((Nat.one_le_cast.2 hCastNonneg2).trans hE)).2 (((γ⁻¹).val * u.val.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ)) _ (hEstimate13 _).1
    (one_le_mul_of_one_le_of_one_le widthFactor T1) (fun i j => (hu i j).trans (mul_le_mul_of_nonneg_right ((Nat.le_ceil c₄).trans (Nat.cast_le.2 (Nat.le_succ _))) (abs_nonneg _))) α
  rw [← ((hbStep n ℚ _).2.2.2.2.2.1 ℂ _).1, s2, Units.mul_inv_cancel_left, ← ((hbStep n ℤ F).2.2.2.2.2.1 ℚ _).1, coeff_map, coeff_map, eq_intCast, map_intCast, Complex.norm_intCast] at k
  have := k.trans (scaled_product_pow_upper_bound (scaleConst3 := ⌈c₄⌉₊ + 1) (abs_nonneg _) (by positivity) hE (by rw [Int.cast_mul, Int.cast_mul, abs_mul, abs_mul, Int.cast_natCast, Int.cast_natCast, Nat.abs_cast, Nat.abs_cast]))
  exact_mod_cast this
end SmoothHypersurfaces2
