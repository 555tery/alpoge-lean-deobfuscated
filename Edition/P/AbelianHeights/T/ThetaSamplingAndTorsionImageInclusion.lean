/- Reading edition
Combines sampling density, vanishing and degree estimates to derive image inclusion, using
invariance of torsion points under simultaneous scaling of numerators and denominator.
-/

module
public import P.AbelianHeights.P.ProjectiveThetaRigidityCriteria

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix MvPolynomial

private lemma eval_smul_of_is_homogeneous14 {σ : Type*} {G : MvPolynomial σ ℂ} {k : ℕ}
    (hG : G.IsHomogeneous k) (κ : ℂ) (v : σ → ℂ) :
    eval (κ • v) G = κ ^ k * eval v G := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hSupportSum : ∑ i ∈ d.support, d i = k := by
    have := hG (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, hSupportSum]
  ring

private lemma weierstrass_point_nat_scale {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (c : ℕ)
    (p q : Fin g → ℤ) :
    periodVector2 τ (fun j => (c : ℤ) * p j) (fun j => (c : ℤ) * q j) =
      (c : ℂ) • periodVector2 τ p q := by
  unfold periodVector2
  have hp : (fun j => (((c : ℤ) * p j : ℤ) : ℂ)) = (c : ℂ) • fun j => (p j : ℂ) := by
    funext j; simp
  have hq : (fun j => (((c : ℤ) * q j : ℤ) : ℂ)) = (c : ℂ) • fun j => (q j : ℂ) := by
    funext j; simp
  rw [hp, hq, Matrix.mulVec_smul, smul_add]

private lemma torsion_point_eq_mul_level {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) {m c : ℕ}
    (hc : 0 < c) (p q : Fin g → ℤ) :
    scaledPeriodVector τ m p q =
      scaledPeriodVector τ (m * c) (fun j => (c : ℤ) * p j) (fun j => (c : ℤ) * q j) := by
  unfold scaledPeriodVector
  rw [weierstrass_point_nat_scale, smul_smul]
  congr 1
  have : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  push_cast
  field_simp

theorem theta_sampling_implies_image_inclusion : ThetaSamplingImpliesImageInclusion := by
  intro hD hV hC g N hN
  obtain ⟨k, hk, hkProp⟩ := hC g N hN
  obtain ⟨m, hm, hmProp⟩ := hD g N k hN hk
  refine ⟨m, hm, fun M hM hmM τ τ' hτ hτ' hTauEq z => ?_⟩
  obtain ⟨c, rfl⟩ := hmM
  have hc : 0 < c := Nat.pos_of_mul_pos_left hM
  have hy := hV g N τ z hN hτ
  obtain ⟨z', κ, hz'⟩ := hkProp τ' hτ' (thetaVector N τ z) hy fun G hG hGMem => by
    refine hmProp τ G hτ hG (fun p q => ?_) z
    rw [torsion_point_eq_mul_level τ hc p q]
    obtain ⟨μ, hμ, heq⟩ := hTauEq (fun j => (c : ℤ) * p j) (fun j => (c : ℤ) * q j)
    have h0 := hGMem (scaledPeriodVector τ' (m * c) (fun j => (c : ℤ) * p j) fun j => (c : ℤ) * q j)
    rw [heq, eval_smul_of_is_homogeneous14 hG] at h0
    exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hμ)
  have hκ : κ ≠ 0 := by
    rintro rfl
    exact hy (by simpa using hz')
  exact ⟨z', κ⁻¹, inv_ne_zero hκ, by rw [hz', smul_smul, inv_mul_cancel₀ hκ, one_smul]⟩

end ArithmeticCore.AbelianHeights2
