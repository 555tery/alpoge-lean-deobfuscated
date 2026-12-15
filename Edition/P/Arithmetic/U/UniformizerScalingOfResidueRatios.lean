/- Reading edition
Uses scaling identities for residue ratios and directional logarithmic derivatives to
derive a finite place estimate from the local tangent bound.
-/

import P.Arithmetic.P.PlaceCostMinorFramework
import P.Arithmetic.C.CoprimeNaturalAbsoluteValue

noncomputable section
namespace ArithmeticCore.UniformExplicitBoundsForm
open Polynomial NumberField Module ArithmeticCore.One

private theorem residue_ratio_smul {k F : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] {d : ℕ}
    (x₀ : F) (π : k) (u : Fin d → k) : residueRatio x₀ (π • u) = algebraMap k F π * residueRatio x₀ u := by
  have hsum : (∑ i, C ((π • u) i) * X ^ (i : ℕ)) = π • ∑ i, C (u i) * X ^ (i : ℕ) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, C_mul, smul_eq_C_mul, mul_assoc]
  simp only [residueRatio]
  rw [hsum, map_smul, map_smul, Algebra.smul_def]
  ring

private theorem directional_log_deriv_smul {k : Type} [Field k] [NumberField k] {d : ℕ} (t u : Fin d → k) (π : k) (f : MvPolynomial (Fin d) ℚ) :
    directionalLogDeriv t (π • u) f = π * directionalLogDeriv t u f := by
  simp only [directionalLogDeriv, Pi.smul_apply, smul_eq_mul]
  rw [mul_div_assoc', Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun l _ => by ring

private theorem log_deriv_eq_zero_of_aeval_zero {k : Type} [Field k] [NumberField k] {d : ℕ} (t u : Fin d → k) (f : MvPolynomial (Fin d) ℚ)
    (h : MvPolynomial.aeval t f = 0) : directionalLogDeriv t u f = 0 := by
  simp only [directionalLogDeriv, h, div_zero]

private theorem finite_place_nonarchimedean2 {K : Type} [Field K] [NumberField K] (v : FinitePlace K) :
    IsNonarchimedean v.1 :=
  fun x y => v.add_le x y

private theorem finite_place_int_cast_le_one5 {K : Type} [Field K] [NumberField K] (v : FinitePlace K) (n : ℤ) :
    v (n : K) ≤ 1 :=
  IsNonarchimedean.apply_intCast_le_one (f := v.1) (by simp) (by simp) (fun a => by simp)
    (finite_place_nonarchimedean2 v)

theorem local_residue_estimate_reduction : LocalResidueEstimateReduction := by
  intro hSB hExt k F _ _ _ _ _ d x₀ P w π u c e hd hx0 hx1 hExistsM hπ hU hc hint
  obtain ⟨m, hm, hmSpec⟩ := hExistsM
  have hN1 : (1 : ℝ) < Ideal.absNorm w.maximalIdeal.asIdeal := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  set N : ℝ := ((Ideal.absNorm w.maximalIdeal.asIdeal : ℕ) : ℝ)
  have hNPos : 0 < N := zero_lt_one.trans hN1
  have hPNonneg : ∀ z : F, 0 ≤ P z := fun z => P.1.nonneg z
  have hWNonneg : ∀ z : k, 0 ≤ w z := fun z => w.1.nonneg z
  have hPMulRatio : P (residueRatio x₀ u) * P (algebraMap k F π) = P (residueRatio x₀ (π • u)) := by
    rw [residue_ratio_smul, map_mul, mul_comm]
  by_cases hPiZero2 : π = 0
  · have h0 : P (algebraMap k F π) = 0 := by simp [hPiZero2]
    simp only [h0, mul_zero]
    have hb : 0 ≤ min (P x₀) (P (1 - x₀)) := le_min (hPNonneg _) (hPNonneg _)
    exact ⟨mul_nonneg (pow_nonneg (by positivity) _) hb, fun _ _ _ _ => ⟨hb, fun _ => zero_lt_one⟩⟩
  have hWPi : w π = N⁻¹ := by
    rw [(hExt k w).1 π hPiZero2, hπ, zpow_neg_one]
  obtain ⟨γ, hγ⟩ := hU π
  have hbound : ∀ f ∈ reflectedAuxiliaryList (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
      P.1 (algebraMap k F (directionalLogDeriv (lmulCharpolyCoeffs k d x₀) (π • u) f)) ≤ 1 := by
    intro f hf
    change P _ ≤ 1
    rw [directional_log_deriv_smul, hmSpec]
    refine pow_le_one₀ (hWNonneg _) ?_
    by_cases ha : MvPolynomial.aeval (lmulCharpolyCoeffs k d x₀) f = 0
    · simp [log_deriv_eq_zero_of_aeval_zero _ _ _ ha]
    have h := hint f hf ha
    set L := directionalLogDeriv (lmulCharpolyCoeffs k d x₀) u f
    set o : ℤ := order w ((d.factorial : k) ^ e * MvPolynomial.aeval (lmulCharpolyCoeffs k d x₀) f)
    have hL : w L ≤ N := by
      calc w L = w ((L - c * o) + c * o) := by rw [sub_add_cancel]
        _ ≤ max (w (L - c * o)) (w (c * o)) := w.add_le _ _
        _ ≤ N := by
          refine max_le (h.trans hN1.le) ?_
          rw [map_mul]
          calc w c * w (o : k) ≤ N * 1 :=
                mul_le_mul hc (finite_place_int_cast_le_one5          w o) (hWNonneg _) hNPos.le
            _ = N := mul_one N
    rw [map_mul, hWPi]
    calc N⁻¹ * w L ≤ N⁻¹ * N := mul_le_mul_of_nonneg_left hL (inv_nonneg.2 hNPos.le)
      _ = 1 := inv_mul_cancel₀ hNPos.ne'
  obtain ⟨h1, h2⟩ := hSB k F P.1 d x₀ (π • u) γ hd hx0 hx1 hγ (Or.inl (finite_place_nonarchimedean2 P)) hbound
  refine ⟨by rw [hPMulRatio]; exact h1, fun q hq hqCond hqFact => ?_⟩
  obtain ⟨h2a, h2b⟩ := h2 q hq hqCond hqFact
  refine ⟨by rw [hPMulRatio]; exact h2a, fun hx => ?_⟩
  rw [hPMulRatio]
  have hPFactorialOne : P (d.factorial : F) = 1 :=
    ArithmeticCore.UniformExplicitBoundsForm.natCast_eq_one_of_coprime F P.1 q d.factorial hq (finite_place_nonarchimedean2 P) hqFact
      (by rw [hq.dvd_factorial, not_le]; exact hqCond)
  have hWFactorialOne : w (d.factorial : k) = 1 := by
    have h := hmSpec (d.factorial : k)
    rw [map_natCast, hPFactorialOne] at h
    exact (pow_eq_one_iff_of_nonneg (hWNonneg _) hm.ne').1 h.symm
  refine h2b (N ^ m) (π * c) (one_lt_pow₀ hN1 hm.ne') ?_ ?_ hx
  · change P _ ≤ 1
    rw [hmSpec, map_mul, hWPi]
    refine pow_le_one₀ (mul_nonneg (inv_nonneg.2 hNPos.le) (hWNonneg _)) ?_
    calc N⁻¹ * w c ≤ N⁻¹ * N := mul_le_mul_of_nonneg_left hc (inv_nonneg.2 hNPos.le)
      _ = 1 := inv_mul_cancel₀ hNPos.ne'
  intro f hf ha
  have hOrderEq : order w ((d.factorial : k) ^ e * MvPolynomial.aeval (lmulCharpolyCoeffs k d x₀) f) =
      order w (MvPolynomial.aeval (lmulCharpolyCoeffs k d x₀) f) := by
    have hProdNeZero : (d.factorial : k) ^ e * MvPolynomial.aeval (lmulCharpolyCoeffs k d x₀) f ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 d.factorial_ne_zero)) ha
    have hNormFactor := (hExt k w).1 _ hProdNeZero
    rw [map_mul, map_pow, hWFactorialOne, one_pow, one_mul, (hExt k w).1 _ ha] at hNormFactor
    have := zpow_right_injective₀ hNPos hN1.ne' hNormFactor
    omega
  refine ⟨order w (MvPolynomial.aeval (lmulCharpolyCoeffs k d x₀) f), ?_, ?_⟩
  · change P _ = _
    rw [hmSpec, (hExt k w).1 _ ha, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
  · change P _ < 1
    have h := hint f hf ha
    rw [directional_log_deriv_smul, hmSpec, show π * directionalLogDeriv (lmulCharpolyCoeffs k d x₀) u f -
        π * c * (order w (MvPolynomial.aeval (lmulCharpolyCoeffs k d x₀) f) : k) = π * (directionalLogDeriv (lmulCharpolyCoeffs k d x₀) u f -
        c * (order w ((d.factorial : k) ^ e * MvPolynomial.aeval (lmulCharpolyCoeffs k d x₀) f) : k)) by rw [hOrderEq]; ring,
      map_mul, hWPi]
    refine pow_lt_one₀ (mul_nonneg (inv_nonneg.2 hNPos.le) (hWNonneg _)) ?_ hm.ne'
    calc N⁻¹ * w _ ≤ N⁻¹ * 1 := mul_le_mul_of_nonneg_left h (inv_nonneg.2 hNPos.le)
      _ = N⁻¹ := mul_one _
      _ < 1 := inv_lt_one_of_one_lt₀ hN1

end ArithmeticCore.UniformExplicitBoundsForm
