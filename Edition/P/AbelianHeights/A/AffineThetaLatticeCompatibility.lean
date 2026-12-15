/- Reading edition
Combines theta translation, projective separation, and differentiability hypotheses to
study affine maps relating projectively equal theta vectors at positive levels.
-/

module
public import P.AbelianHeights.T.ThetaTransformationHypotheses

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex

variable {g : ℕ}

private def scaledIntVec (N : ℕ) (p : Fin g → ℤ) : Fin g → ℂ :=
  fun j => (((N : ℤ) * p j : ℤ) : ℂ)

private def translationExponent (N : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (p : Fin g → ℤ)
    (z : Fin g → ℂ) : ℂ :=
  -(Real.pi * I * (scaledIntVec N p ⬝ᵥ τ *ᵥ scaledIntVec N p)) -
    2 * Real.pi * I * (scaledIntVec N p ⬝ᵥ z)

private lemma nat_smul_weierstrass_point (τ : Matrix (Fin g) (Fin g) ℂ) (K : ℕ)
    (p q : Fin g → ℤ) :
    (K : ℂ) • periodVector2 τ p q =
      periodVector2 τ (fun j => (K : ℤ) * p j) (fun j => (K : ℤ) * q j) := by
  funext i
  simp only [periodVector2, Pi.smul_apply, Pi.add_apply, mulVec, dotProduct, smul_eq_mul,
    Int.cast_mul, Int.cast_natCast, mul_add, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

private lemma thetaVector_lattice_translation (hQ : ThetaTranslationFormula) {N : ℕ} (hN : N ≠ 0)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) (z : Fin g → ℂ) (p q : Fin g → ℤ) :
    thetaVector N τ (z + (N : ℂ) • periodVector2 τ p q) =
      exp (translationExponent N τ p z) • thetaVector N τ z := by
  funext c
  simp only [thetaVector, Pi.smul_apply, smul_eq_mul]
  rw [nat_smul_weierstrass_point, hQ g N τ z _ _ c hτ]
  congr 1
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨∑ j, ((c.1 j : ℕ) : ℤ) * q j - ∑ j, p j * ((c.2 j : ℕ) : ℤ), ?_⟩
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have h1 : ((fun j => (((N : ℤ) * p j : ℤ) : ℂ)) ⬝ᵥ fun j => z j + ((c.2 j : ℕ) : ℂ) / N) =
      (scaledIntVec N p ⬝ᵥ z) + ∑ j, (p j : ℂ) * ((c.2 j : ℕ) : ℂ) := by
    simp only [scaledIntVec, dotProduct, mul_add, Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    field_simp
  have h2 : ((fun j => ((c.1 j : ℕ) : ℂ) / N) ⬝ᵥ fun j => (((N : ℤ) * q j : ℤ) : ℂ)) =
      ∑ j, ((c.1 j : ℕ) : ℂ) * (q j : ℂ) := by
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    field_simp
  rw [h1, h2, translationExponent]
  unfold scaledIntVec
  push_cast
  ring

private lemma differentiable_affine_map (R : Matrix (Fin g) (Fin g) ℂ) (b : Fin g → ℂ) :
    Differentiable ℂ fun z : Fin g → ℂ => R *ᵥ z + b :=
  (LinearMap.toContinuousLinearMap (Matrix.mulVecLin R)).differentiable.add_const b

theorem affine_theta_lattice_compatibility : thetaAffineRuleOfInputs := by
  intro hD hV hI hQ hE g N τ τ' R b hN hτ hτ' hR
  have hNNe : N ≠ 0 := by omega
  choose κ hQuad3 hκ using hR
  have hθ : ∀ z, thetaVector N τ z ≠ 0 := fun z => hV g N τ z hN hτ
  have hcomp : ∀ z c, thetaSeries N τ z c ≠ 0 →
      κ z = thetaSeries N τ' (R *ᵥ z + b) c / thetaSeries N τ z c := by
    intro z c hc
    have h := congrFun (hκ z) c
    simp only [thetaVector, Pi.smul_apply, smul_eq_mul] at h
    rw [h, mul_div_cancel_right₀ _ hc]
  have hdiff : Differentiable ℂ κ := by
    intro z0
    obtain ⟨c, hc⟩ : ∃ c, thetaSeries N τ z0 c ≠ 0 := by
      by_contra h
      push Not at h
      exact hθ z0 (funext h)
    have hEventuallyNe : ∀ᶠ z in nhds z0, thetaSeries N τ z c ≠ 0 :=
      (hD g N τ c hτ z0).continuousAt.eventually_ne hc
    have hnum : DifferentiableAt ℂ (fun z => thetaSeries N τ' (R *ᵥ z + b) c) z0 :=
      ((hD g N τ' c hτ').comp (differentiable_affine_map R b)) z0
    have hden : DifferentiableAt ℂ (fun z => thetaSeries N τ z c) z0 := hD g N τ c hτ z0
    refine (hnum.mul (hden.inv hc)).congr_of_eventuallyEq ?_
    filter_upwards [hEventuallyNe] with z hz
    rw [hcomp z c hz, div_eq_mul_inv]
    rfl
  have hper : ∀ p q : Fin g → ℤ, ∃ (a : Fin g → ℂ) (c : ℂ), ∀ z,
      κ (z + (N : ℂ) • periodVector2 τ p q) = exp (a ⬝ᵥ z + c) * κ z := by
    intro p q
    have hshift : ∀ z,
        thetaVector N τ' (R *ᵥ z + b + R *ᵥ ((N : ℂ) • periodVector2 τ p q)) =
        (κ (z + (N : ℂ) • periodVector2 τ p q) * exp (translationExponent N τ p z) / κ z) •
          thetaVector N τ' (R *ᵥ z + b) := by
      intro z
      have h1 : R *ᵥ z + b + R *ᵥ ((N : ℂ) • periodVector2 τ p q) =
          R *ᵥ (z + (N : ℂ) • periodVector2 τ p q) + b := by
        rw [mulVec_add]
        abel
      rw [h1, hκ, thetaVector_lattice_translation hQ hNNe hτ.1 z p q, hκ z, smul_smul, smul_smul]
      congr 1
      field_simp [hQuad3 z]
    obtain ⟨p', q', hpq⟩ := hI g N τ' (R *ᵥ 0 + b)
      (R *ᵥ 0 + b + R *ᵥ ((N : ℂ) • periodVector2 τ p q)) hN hτ'
      ⟨_, div_ne_zero (mul_ne_zero (hQuad3 _) (exp_ne_zero _)) (hQuad3 0), hshift 0⟩
    have hRMul : R *ᵥ ((N : ℂ) • periodVector2 τ p q) = (N : ℂ) • periodVector2 τ' p' q' :=
      add_left_cancel hpq
    refine ⟨(-(2 * Real.pi * I)) • (scaledIntVec N p' ᵥ* R) +
        (2 * Real.pi * I) • scaledIntVec N p,
      -(Real.pi * I * (scaledIntVec N p' ⬝ᵥ τ' *ᵥ scaledIntVec N p')) -
        2 * Real.pi * I * (scaledIntVec N p' ⬝ᵥ b) +
        Real.pi * I * (scaledIntVec N p ⬝ᵥ τ *ᵥ scaledIntVec N p), fun z => ?_⟩
    have hz := hshift z
    rw [hRMul, thetaVector_lattice_translation hQ hNNe hτ'.1] at hz
    have hInj := smul_left_injective ℂ (hV g N τ' (R *ᵥ z + b) hN hτ') hz
    have hQuasiPeriod : κ (z + (N : ℂ) • periodVector2 τ p q) =
        exp (translationExponent N τ' p' (R *ᵥ z + b) - translationExponent N τ p z) * κ z := by
      rw [exp_sub, hInj]
      field_simp [hQuad3 z, exp_ne_zero]
    rw [hQuasiPeriod]
    congr 2
    simp only [translationExponent, dotProduct_add, dotProduct_mulVec, add_dotProduct, smul_dotProduct,
      smul_eq_mul]
    ring
  obtain ⟨A, l, c, hFormEq⟩ := hE g N τ κ (by omega) hτ hdiff hQuad3 hper
  exact ⟨A, l, c, fun z => by rw [hκ z, hFormEq z]⟩

end ArithmeticCore.AbelianHeights2
