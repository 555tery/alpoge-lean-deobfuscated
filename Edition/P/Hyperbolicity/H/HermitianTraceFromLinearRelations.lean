/- Reading edition
Factors one vector family through another using their linear relations and derives a
Hermitian trace identity from a quadratic identity on an annihilator.
-/

import P.Hyperbolicity.W.WeightedOuterProductsAndPrincipalMinors
import P.Hyperbolicity.P.ProjectedFrameTraceAndGramIdentities

noncomputable section

open Matrix

namespace ArithmeticCore.Hyperbolic2.Log2.ComplexBranchEstimates.CertificateOfIdempotenceAndForms.HermitianTraceIdentity

open ArithmeticCore.Hyperbolic2
open ArithmeticCore.Hyperbolic2.ComplexBranchEstimates.CertificateOfIdempotenceAndForms.WeightedOuterProductsAndPrincipalMinors
open ArithmeticCore.Hyperbolic2.ComplexBranchEstimates.CertificateOfIdempotenceAndForms.ProjectedFrameIdentities

private theorem exists_linear_map_of_ker_le {N P R : ℕ} {s : Fin R → ComplexVec N} {w : Fin R → ComplexVec P}
    (hRelations7 : ∀ d : ComplexVec R, ∑ i, d i • w i = 0 → ∑ i, d i • s i = 0) :
    ∃ G : ComplexVec P →ₗ[ℂ] ComplexVec N, ∀ d : ComplexVec R, G (∑ i, d i • w i) = ∑ i, d i • s i := by
  set W := Fintype.linearCombination ℂ w with hW
  set F := Fintype.linearCombination ℂ s with hF
  have hle : LinearMap.ker W ≤ LinearMap.ker F := fun d hd => by
    simp only [LinearMap.mem_ker, hW, hF, Fintype.linearCombination_apply] at hd ⊢
    exact hRelations7 d hd
  obtain ⟨G, hG⟩ := LinearMap.exists_extend ((LinearMap.ker W).liftQ F hle ∘ₗ W.quotKerEquivRange.symm.toLinearMap)
  refine ⟨G, fun d => ?_⟩
  have h1 := LinearMap.congr_fun hG ⟨W d, LinearMap.mem_range_self W d⟩
  simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype, LinearEquiv.coe_coe,
    LinearMap.quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply, Submodule.liftQ_apply] at h1
  simpa only [hW, hF, Fintype.linearCombination_apply] using h1

private theorem quadratic_form_conjTranspose_mul {N P : ℕ} (H : Matrix (Fin N) (Fin N) ℂ)
    (G : Matrix (Fin N) (Fin P) ℂ) (v : ComplexVec P) : realQuadraticForm (Gᴴ * H * G) v = realQuadraticForm H (G *ᵥ v) := by
  unfold realQuadraticForm
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]

private theorem map_weighted_outer_sum {N P R : ℕ} (G : Matrix (Fin N) (Fin P) ℂ) (w : Fin R → ComplexVec P)
    (h : Matrix (Fin R) (Fin R) ℂ) : G * weightedOuterSum w h * Gᴴ = weightedOuterSum (fun i => G *ᵥ w i) h := by
  unfold weightedOuterSum
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec]

theorem sum_quadratic_forms_eq_trace_re {N P R n : ℕ} {H : Matrix (Fin N) (Fin N) ℂ}
    {h : Matrix (Fin R) (Fin R) ℂ} {u : ComplexVec P} {s : Fin R → ComplexVec N} {w : Fin R → ComplexVec P}
    {c : Fin n → ComplexVec R} (hu : normSq2 u = 1) (hH : H.IsHermitian) (hh : h.IsHermitian)
    (hRelations7 : ∀ d : ComplexVec R, ∑ i, d i • w i = 0 → ∑ i, d i • s i = 0)
    (hu0 : ∃ d : ComplexVec R, ∑ i, d i • w i = u ∧ H *ᵥ ∑ i, d i • s i = 0)
    (hb : ∀ ξ : ComplexVec P, ξ ⬝ᵥ u = 0 → normSq2 (fun j => ξ ⬝ᵥ ∑ i, c j i • w i) = realQuadraticForm h fun i => ξ ⬝ᵥ w i) :
    ∑ j, realQuadraticForm H (∑ i, c j i • s i) = (H * weightedOuterSum s h).trace.re := by
  classical
  obtain ⟨G, hG⟩ := exists_linear_map_of_ker_le hRelations7
  set gMatrix := LinearMap.toMatrix' G with hGAux2
  have hMulVec : ∀ v, gMatrix *ᵥ v = G v := fun v => LinearMap.toMatrix'_mulVec G v
  have hMulVecBasis : ∀ i, gMatrix *ᵥ w i = s i := fun i => by
    have := hG (Pi.single i 1)
    simp only [Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true] at this
    rw [hMulVec, this]
  obtain ⟨d, hdu, hdSpec⟩ := hu0
  have hHermitian : (gMatrixᴴ * H * gMatrix).IsHermitian := isHermitian_conjTranspose_mul_mul gMatrix hH
  have hGramMulZero : (gMatrixᴴ * H * gMatrix) *ᵥ u = 0 := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hMulVec, ← hdu, hG, hdSpec, Matrix.mulVec_zero]
  have key := sum_quadratic_forms_eq_trace_re2 hu hHermitian hGramMulZero hh hb
  have hL : ∀ j, realQuadraticForm (gMatrixᴴ * H * gMatrix) (∑ i, c j i • w i) = realQuadraticForm H (∑ i, c j i • s i) := fun j => by
    rw [quadratic_form_conjTranspose_mul, hMulVec, hG]
  simp only [hL] at key
  rw [key, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc,
    map_weighted_outer_sum]
  simp only [hMulVecBasis]

end ArithmeticCore.Hyperbolic2.Log2.ComplexBranchEstimates.CertificateOfIdempotenceAndForms.HermitianTraceIdentity
