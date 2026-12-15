/- Reading edition
Computes real and imaginary parts of scaled lattice points τp+q, recovers p from imaginary
parts, shows continuous integer-valued functions are constant, and proves a rigidity
result for theta lattice translations.
-/

module
public import P.AbelianHeights.P.ProjectiveThetaRigidityCriteria

public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex

variable {g : ℕ}

private lemma latticePoint_nsmul3 (N : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (p q : Fin g → ℤ) :
    periodVector2 τ (fun j => (N : ℤ) * p j) (fun j => (N : ℤ) * q j) =
      (N : ℂ) • periodVector2 τ p q := by
  ext j
  simp only [periodVector2, Pi.add_apply, Pi.smul_apply, mulVec, dotProduct, smul_eq_mul,
    Int.cast_mul, Int.cast_natCast, mul_add, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by ring

private lemma theta_vector_add_level_period (hQ : ThetaTranslationFormula) {N : ℕ} (hN : N ≠ 0)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) (z : Fin g → ℂ) (p q : Fin g → ℤ) :
    ∃ e : ℂ, e ≠ 0 ∧
      thetaVector N τ (z + (N : ℂ) • periodVector2 τ p q) = e • thetaVector N τ z := by
  set P : Fin g → ℂ := fun j => (((N : ℤ) * p j : ℤ) : ℂ) with hP
  refine ⟨exp (-(Real.pi * I * (P ⬝ᵥ τ *ᵥ P)) - 2 * Real.pi * I * (P ⬝ᵥ z)), exp_ne_zero _, ?_⟩
  funext c
  have hNNe : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  simp only [thetaVector, Pi.smul_apply, smul_eq_mul]
  rw [← latticePoint_nsmul3, hQ g N τ z _ _ c hτ]
  congr 1
  have h1 : P ⬝ᵥ (fun j => z j + ((c.2 j : ℕ) : ℂ) / N) =
      P ⬝ᵥ z + ((∑ j, p j * ((c.2 j : ℕ) : ℤ) : ℤ) : ℂ) := by
    simp only [hP, dotProduct, mul_add, Finset.sum_add_distrib]
    push_cast
    congr 1
    exact Finset.sum_congr rfl fun j _ => by field_simp
  have h2 : (fun j => ((c.1 j : ℕ) : ℂ) / N) ⬝ᵥ (fun j => (((N : ℤ) * q j : ℤ) : ℂ)) =
      ((∑ j, ((c.1 j : ℕ) : ℤ) * q j : ℤ) : ℂ) := by
    simp only [dotProduct]
    push_cast
    exact Finset.sum_congr rfl fun j _ => by field_simp
  rw [h1, h2]
  rw [show -(Real.pi * I * (P ⬝ᵥ τ *ᵥ P)) - 2 * Real.pi * I *
        (P ⬝ᵥ z + ((∑ j, p j * ((c.2 j : ℕ) : ℤ) : ℤ) : ℂ)) +
        2 * Real.pi * I * ((∑ j, ((c.1 j : ℕ) : ℤ) * q j : ℤ) : ℂ) =
      (-(Real.pi * I * (P ⬝ᵥ τ *ᵥ P)) - 2 * Real.pi * I * (P ⬝ᵥ z)) +
        (((∑ j, ((c.1 j : ℕ) : ℤ) * q j) - ∑ j, p j * ((c.2 j : ℕ) : ℤ) : ℤ) : ℂ) *
          (2 * Real.pi * I) by push_cast; ring]
  rw [exp_add, exp_int_mul_two_pi_mul_I, mul_one]

private lemma int_valued_continuous_const {f : (Fin g → ℂ) → ℝ} (hf : Continuous f) (n : (Fin g → ℂ) → ℤ)
    (hn : ∀ z, f z = n z) (a b : Fin g → ℂ) : n a = n b := by
  have key : ∀ a b, n a ≤ n b → n a = n b := by
    intro a b hab
    by_contra hNonzero
    have hlt : n a < n b := lt_of_le_of_ne hab hNonzero
    have hlt' : (n a : ℝ) + 1 ≤ n b := by exact_mod_cast hlt
    obtain ⟨w, hw⟩ := intermediate_value_univ a b hf
      (show (n a : ℝ) + 1 / 2 ∈ Set.Icc (f a) (f b) by
        rw [hn, hn]; constructor <;> linarith)
    rw [hn] at hw
    have h1 : n a < n w := by exact_mod_cast (show (n a : ℝ) < n w by linarith)
    have h2 : n w < n a + 1 := by exact_mod_cast (show (n w : ℝ) < n a + 1 by linarith)
    omega
  rcases le_total (n a) (n b) with h | h
  · exact key a b h
  · exact (key b a h).symm

private lemma im_scaled_latticePoint (N : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (p q : Fin g → ℤ)
    (j : Fin g) : (((N : ℂ) • periodVector2 τ p q) j).im = N * ∑ k, (τ j k).im * p k := by
  simp [periodVector2, mulVec, dotProduct, Complex.im_sum]

private lemma re_scaled_latticePoint (N : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (p q : Fin g → ℤ)
    (j : Fin g) :
    (((N : ℂ) • periodVector2 τ p q) j).re = N * (∑ k, (τ j k).re * p k + q j) := by
  simp [periodVector2, mulVec, dotProduct, Complex.re_sum]

private lemma recover_p_from_im (N : ℕ) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : IsUnit (τ.map Complex.im).det) (p q : Fin g → ℤ) :
    ((τ.map Complex.im)⁻¹ *ᵥ fun k => (((N : ℂ) • periodVector2 τ p q) k).im) =
      fun j => (N : ℝ) * p j := by
  have h : (fun k => (((N : ℂ) • periodVector2 τ p q) k).im) =
      τ.map Complex.im *ᵥ fun j => (N : ℝ) * p j := by
    funext k
    rw [im_scaled_latticePoint]
    simp only [mulVec, dotProduct, map_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [h, mulVec_mulVec, nonsing_inv_mul _ hτ, one_mulVec]

theorem theta_translation_rigidity : ThetaTranslationImpliesLiftPeriods := by
  intro hQ hInj g N τ τ' F hN hτ hτ' hF hNLarge p q
  have hNNe2 : N ≠ 0 := by omega
  have hNRealNe : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNNe2
  set shift : Fin g → ℂ := (N : ℂ) • periodVector2 τ p q with hshift
  set d : (Fin g → ℂ) → Fin g → ℂ := fun z => F (z + shift) - F z with hd
  have hdc : Continuous d := (hF.comp (continuous_id.add continuous_const)).sub hF
  have hDecomp : ∀ z, ∃ pairPath : (Fin g → ℤ) × (Fin g → ℤ),
      d z = (N : ℂ) • periodVector2 τ' pairPath.1 pairPath.2 := by
    intro z
    obtain ⟨κ₁, hκ₁, h₁⟩ := hNLarge z
    obtain ⟨κ₂, hκ₂, h₂⟩ := hNLarge (z + shift)
    obtain ⟨e, he, h₃⟩ := theta_vector_add_level_period hQ hNNe2 hτ.1 z p q
    have hP : ProjectivelyEqualThetaVectors N τ' τ' (F z) (F (z + shift)) := by
      refine ⟨κ₂ * e / κ₁, div_ne_zero (mul_ne_zero hκ₂ he) hκ₁, ?_⟩
      rw [h₂, h₁, h₃, smul_smul, smul_smul]
      congr 1
      field_simp
    obtain ⟨p', q', h⟩ := hInj g N τ' (F z) (F (z + shift)) hN hτ' hP
    exact ⟨(p', q'), by simp only [hd, h]; abel⟩
  choose pairPath hpq using hDecomp
  have hunit : IsUnit (τ'.map Complex.im).det :=
    isUnit_iff_ne_zero.mpr (hτ'.2.det_pos).ne'
  have hp : ∀ z, (pairPath z).1 = (pairPath 0).1 := by
    intro z
    funext j
    refine int_valued_continuous_const (f := fun w => ((τ'.map Complex.im)⁻¹ *ᵥ fun k => (d w k).im) j / N)
      ?_ (fun w => (pairPath w).1 j) ?_ z 0
    · simp only [mulVec, dotProduct]
      exact (continuous_finsetSum _ fun k _ => continuous_const.mul
        (Complex.continuous_im.comp ((continuous_apply k).comp hdc))).div_const _
    · intro w
      rw [hpq w, recover_p_from_im N hunit]
      field_simp
  have hq : ∀ z, (pairPath z).2 = (pairPath 0).2 := by
    intro z
    funext j
    refine int_valued_continuous_const
      (f := fun w => (d w j).re / N - ∑ k, (τ' j k).re * ((pairPath 0).1 k : ℝ))
      ?_ (fun w => (pairPath w).2 j) ?_ z 0
    · exact ((Complex.continuous_re.comp ((continuous_apply j).comp hdc)).div_const _).sub
        continuous_const
    · intro w
      rw [hpq w, re_scaled_latticePoint, hp w]
      field_simp
      ring
  refine ⟨d 0, fun z => ?_⟩
  have hz : d z = d 0 := by
    rw [hpq z, hpq 0, hp z, hq z]
  rw [← hz]
  simp only [hd]
  abel

end ArithmeticCore.AbelianHeights2
