/- Reading edition
Proves an entire map on ℂ^g that is additively quasi-periodic for a scaled period lattice
of a Siegel matrix is affine, by bounding its periodic difference via compact fundamental
boxes.
-/

module
public import P.AbelianHeights.P.ProjectiveThetaRigidityCriteria

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Topology.Instances.RealVectorSpace
import Mathlib.LinearAlgebra.Matrix.ToLin

public section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex

private lemma exists_real_period_coords {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : sourceSiegel τ)
    (z : Fin g → ℂ) :
    ∃ x y : Fin g → ℝ, z = τ *ᵥ (fun j => (x j : ℂ)) + fun j => (y j : ℂ) := by
  set A : Matrix (Fin g) (Fin g) ℝ := τ.map Complex.im
  have hDetUnit : IsUnit A.det := isUnit_iff_ne_zero.mpr hτ.2.det_pos.ne'
  set x : Fin g → ℝ := A⁻¹ *ᵥ fun j => (z j).im with hx
  have hImMulVec : ∀ v : Fin g → ℝ, ∀ j, ((τ *ᵥ fun k => (v k : ℂ)) j).im = (A *ᵥ v) j := by
    intro v j
    simp [A, Matrix.mulVec, dotProduct, Complex.im_sum, Complex.mul_im]
  have hAx : A *ᵥ x = fun j => (z j).im := by
    rw [hx, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hDetUnit, Matrix.one_mulVec]
  refine ⟨x, fun j => (z j - (τ *ᵥ fun k => (x k : ℂ)) j).re, ?_⟩
  funext j
  apply Complex.ext
  · simp
  · simp only [Pi.add_apply, Complex.add_im, Complex.ofReal_im, add_zero]
    rw [hImMulVec, hAx]

private lemma exists_reduced_coords_mod_lattice {g K : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (hK : 0 < K)
    (hτ : sourceSiegel τ) (z : Fin g → ℂ) :
    ∃ x ∈ Set.Icc (0 : Fin g → ℝ) (fun _ => (K : ℝ)), ∃ y ∈ Set.Icc (0 : Fin g → ℝ)
      (fun _ => (K : ℝ)), ∃ p q : Fin g → ℤ,
        z = (τ *ᵥ (fun j => (x j : ℂ)) + fun j => (y j : ℂ)) + (K : ℂ) • periodVector2 τ p q := by
  obtain ⟨x, y, rfl⟩ := exists_real_period_coords τ hτ z
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hModBounds : ∀ t : ℝ, 0 ≤ t - K * ⌊t / K⌋ ∧ t - K * ⌊t / K⌋ ≤ K := by
    intro t
    have h1 := Int.floor_le (t / K)
    have h2 := Int.lt_floor_add_one (t / K)
    rw [le_div_iff₀ hK'] at h1
    rw [div_lt_iff₀ hK'] at h2
    constructor <;> nlinarith
  refine ⟨fun j => x j - K * ⌊x j / K⌋, ⟨fun j => (hModBounds (x j)).1, fun j => (hModBounds (x j)).2⟩,
    fun j => y j - K * ⌊y j / K⌋, ⟨fun j => (hModBounds (y j)).1, fun j => (hModBounds (y j)).2⟩,
    fun j => ⌊x j / K⌋, fun j => ⌊y j / K⌋, ?_⟩
  have hxs : (fun j => (x j : ℂ)) = (fun j => ((x j - K * ⌊x j / K⌋ : ℝ) : ℂ)) +
      (K : ℂ) • fun j => ((⌊x j / K⌋ : ℤ) : ℂ) := by
    funext j; push_cast; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hDecomp : (fun j => (y j : ℂ)) = (fun j => ((y j - K * ⌊y j / K⌋ : ℝ) : ℂ)) +
      (K : ℂ) • fun j => ((⌊y j / K⌋ : ℤ) : ℂ) := by
    funext j; push_cast; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  conv_lhs => rw [hxs, hDecomp]
  rw [periodVector2, Matrix.mulVec_add, Matrix.mulVec_smul, smul_add]
  abel

private lemma is_bounded_range_of_lattice_periodic {g K : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (hK : 0 < K)
    (hτ : sourceSiegel τ) (H : (Fin g → ℂ) → Fin g → ℂ) (hH : Continuous H)
    (hper : ∀ z p q, H (z + (K : ℂ) • periodVector2 τ p q) = H z) :
    Bornology.IsBounded (Set.range H) := by
  set B := Set.Icc (0 : Fin g → ℝ) (fun _ => (K : ℝ))
  set G : (Fin g → ℝ) × (Fin g → ℝ) → Fin g → ℂ :=
    fun v => τ *ᵥ (fun j => (v.1 j : ℂ)) + fun j => (v.2 j : ℂ)
  have hG : Continuous G := by
    refine Continuous.add (Continuous.matrix_mulVec continuous_const ?_) ?_ <;>
      exact continuous_pi fun j => Complex.continuous_ofReal.comp
        ((continuous_apply j).comp (by fun_prop))
  have hS : IsCompact (G '' (B ×ˢ B)) := (isCompact_Icc.prod isCompact_Icc).image hG
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn hH.continuousOn
  rw [isBounded_iff_forall_norm_le]
  refine ⟨C, ?_⟩
  rintro _ ⟨z, rfl⟩
  obtain ⟨x, hx, y, hy, p, q, rfl⟩ := exists_reduced_coords_mod_lattice τ hK hτ z
  rw [hper]
  exact hC _ ⟨(x, y), ⟨hx, hy⟩, rfl⟩

theorem quasi_periodic_entire_map_affine : AffineOfConstantPeriodDifferences := by
  intro g K τ F hK hτ hF hper
  choose μ hμ using hper
  have hAddRel : ∀ z w, F (z + w) = F z + (F w - F 0) := by
    intro z w
    set H : (Fin g → ℂ) → Fin g → ℂ := fun u => F (u + w) - F u with hHDef
    have hHDiff : Differentiable ℂ H := (hF.comp (differentiable_id.add_const w)).sub hF
    have hHPeriodic : ∀ u p q, H (u + (K : ℂ) • periodVector2 τ p q) = H u := by
      intro u p q
      simp only [hHDef]
      rw [show u + (K : ℂ) • periodVector2 τ p q + w = u + w + (K : ℂ) • periodVector2 τ p q by
        abel, hμ, hμ]
      abel
    have hb := is_bounded_range_of_lattice_periodic τ hK hτ H hHDiff.continuous hHPeriodic
    have h0 := hHDiff.apply_eq_apply_of_bounded hb z 0
    simp only [hHDef, zero_add] at h0
    rw [← h0]
    abel
  set A : (Fin g → ℂ) → Fin g → ℂ := fun z => F z - F 0 with hADef
  have hAAdd : ∀ z w, A (z + w) = A z + A w := by
    intro z w
    simp only [hADef, hAddRel z w]
    abel
  have hADiff : Differentiable ℂ A := hF.sub_const (F 0)
  set L := (AddMonoidHom.mk' A hAAdd).toRealLinearMap hADiff.continuous with hLDef
  have hLEq : ⇑L = A := by
    funext z
    rfl
  have h1 : HasFDerivAt A L 0 := by
    have := L.hasFDerivAt (x := 0)
    rwa [hLEq] at this
  have h2 : HasFDerivAt A ((fderiv ℂ A 0).restrictScalars ℝ) 0 :=
    (hADiff 0).hasFDerivAt.restrictScalars ℝ
  have hL := h1.unique h2
  have hALinear : ∀ z, A z = fderiv ℂ A 0 z := by
    intro z
    have := congrArg (fun T : (Fin g → ℂ) →L[ℝ] Fin g → ℂ => T z) hL
    simpa [hLEq] using this
  refine ⟨LinearMap.toMatrix' ((fderiv ℂ A 0 : (Fin g → ℂ) →L[ℂ] Fin g → ℂ) :
    (Fin g → ℂ) →ₗ[ℂ] Fin g → ℂ), F 0, fun z => ?_⟩
  rw [LinearMap.toMatrix'_mulVec, ContinuousLinearMap.coe_coe, ← hALinear]
  simp only [hADef]
  abel

end ArithmeticCore.AbelianHeights2
