/- Reading edition
Shows that integrating a function in basis coordinates against an integer character equals
the mixed Fourier transform at β, scaled by the inverse fundamental domain volume and a
phase at x0.
-/

import Mathlib
import P.Analytic.M.MixedSpaceFourierTransform
import P.Analytic.T.TracePairingEmbeddingFormulas

namespace Deduction2.HeckeAnalysis.FourierTransform2

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Complex MeasureTheory

open scoped Classical nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

theorem integral_basis_coords_eq_fourier {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : Module.Basis ι ℝ (mixedSpace K)) (g : mixedSpace K → ℂ) (hg : Integrable g)
    (x₀ β : mixedSpace K) (k : ι → ℤ) (hβ : ∀ i, mixedPairing K (e i) β = k i) :
    ∫ t : ι → ℝ, g (x₀ + ∑ i, t i • e i) *
        exp (-((2 * Real.pi * ∑ i, (k i : ℝ) * t i : ℝ) : ℂ) * I) =
      ((volume (ZSpan.fundamentalDomain e)).toReal : ℂ)⁻¹ *
        exp (((2 * Real.pi * mixedPairing K x₀ β : ℝ) : ℂ) * I) * mixedFourierTransform K g β := by
  let φ : (ι → ℝ) ≃L[ℝ] mixedSpace K := e.equivFun.symm.toContinuousLinearEquiv
  have hPhiSum : ∀ t, φ t = ∑ i, t i • e i := fun t => e.equivFun_symm_apply t
  have hvol : (volume : Measure (ι → ℝ)) = (Pi.basisFun ℝ ι).addHaar := by
    rw [Module.Basis.addHaar_def, Module.Basis.parallelepiped_basisFun,
      addHaarMeasure_eq_volume_pi]
  have hBasisMap : (Pi.basisFun ℝ ι).map φ.toLinearEquiv = e := by
    refine Module.Basis.eq_of_apply_eq fun i => ?_
    rw [Module.Basis.map_apply, Pi.basisFun_apply]
    change φ (Pi.single i 1) = e i
    rw [hPhiSum]
    simp [Pi.single_apply]
  have hMapVolumeEqHaar : Measure.map φ volume = e.addHaar := by
    rw [hvol, Module.Basis.map_addHaar, hBasisMap]
  set c := volume (ZSpan.fundamentalDomain e) with hc
  have hc0 : c ≠ 0 := ZSpan.measure_fundamentalDomain_ne_zero e
  have hCNeTop : c ≠ ⊤ := (ZSpan.fundamentalDomain_isBounded e).measure_lt_top.ne
  have huniq : (volume : Measure (mixedSpace K)) = c • e.addHaar := by
    rw [hc, measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped e volume),
      Module.Basis.addHaar_def, ← Module.Basis.coe_parallelepiped]
    exact Measure.addHaarMeasure_unique volume e.parallelepiped
  have h3 : Measure.map φ volume = c⁻¹ • (volume : Measure (mixedSpace K)) := by
    rw [hMapVolumeEqHaar, huniq, smul_smul, ENNReal.inv_mul_cancel hc0 hCNeTop, one_smul]
  let G : mixedSpace K → ℂ := fun w =>
    g w * exp (-((2 * Real.pi * (mixedPairing K w β - mixedPairing K x₀ β) : ℝ) : ℂ) * I)
  have hTranslateDiffEqSum : ∀ t : ι → ℝ,
      mixedPairing K (x₀ + ∑ i, t i • e i) β - mixedPairing K x₀ β = ∑ i, (k i : ℝ) * t i := by
    intro t
    rw [tracePairing_affine_left, add_sub_cancel_left]
    exact Finset.sum_congr rfl fun i _ => by rw [hβ i, mul_comm]
  have h1 : ∫ t : ι → ℝ, g (x₀ + ∑ i, t i • e i) *
        exp (-((2 * Real.pi * ∑ i, (k i : ℝ) * t i : ℝ) : ℂ) * I) =
      ∫ t : ι → ℝ, G (x₀ + φ t) := by
    congr 1
    funext t
    simp only [G, hPhiSum]
    rw [hTranslateDiffEqSum t]
  have h2 : ∫ t : ι → ℝ, G (x₀ + φ t) = ∫ z, G (x₀ + z) ∂(Measure.map φ volume) :=
    (integral_map_equiv φ.toHomeomorph.toMeasurableEquiv (fun z => G (x₀ + z))).symm
  have hG : ∫ w, G w = exp (((2 * Real.pi * mixedPairing K x₀ β : ℝ) : ℂ) * I) * mixedFourierTransform K g β := by
    rw [mixedFourierTransform, ← integral_const_mul]
    congr 1
    funext w
    simp only [G]
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [h1, h2, h3, integral_smul_measure, integral_add_left_eq_self (fun z => G z) x₀, hG,
    ENNReal.toReal_inv, Complex.real_smul, Complex.ofReal_inv, ← mul_assoc]

end Deduction2.HeckeAnalysis.FourierTransform2
