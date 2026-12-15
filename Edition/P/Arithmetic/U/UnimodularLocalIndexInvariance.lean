/- Reading edition
Proves that multiplication on either side by a locally unimodular matrix preserves the
local index by establishing integrality of its inverse.
-/

import P.Arithmetic.L.LocalMatrixIndexReductions

noncomputable section
namespace ArithmeticCore.FixedDegree2
open NumberField Matrix
open scoped Classical

namespace LocalIndexUnimodularInvariance
variable {F : Type} [Field F] [NumberField F] {n : ℕ}

def integerRing (w : FinitePlace F) : Subring F where
  carrier := {x | w x ≤ 1}
  mul_mem' {a b} ha hb := by
    change w (a * b) ≤ 1
    rw [map_mul]
    exact (mul_le_mul ha hb (by positivity) zero_le_one).trans_eq (one_mul 1)
  one_mem' := by simp
  add_mem' ha hb := (FinitePlace.add_le w _ _).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' ha := by simpa using ha

def localIntegralMatrix (w : FinitePlace F) (M : Matrix (Fin n) (Fin n) F) (hM : ∀ i k, w (M i k) ≤ 1) :
    Matrix (Fin n) (Fin n) (integerRing w) :=
  Matrix.of fun i k => ⟨M i k, hM i k⟩

lemma map_local_integral_matrix (w : FinitePlace F) (M : Matrix (Fin n) (Fin n) F)
    (hM : ∀ i k, w (M i k) ≤ 1) : (integerRing w).subtype.mapMatrix (localIntegralMatrix w M hM) = M := by
  ext i k; rfl

lemma adjugate_entry_le_one (w : FinitePlace F) (M : Matrix (Fin n) (Fin n) F)
    (hM : ∀ i k, w (M i k) ≤ 1) (i k : Fin n) : w (M.adjugate i k) ≤ 1 := by
  rw [← map_local_integral_matrix w M hM, ← RingHom.map_adjugate]
  exact ((localIntegralMatrix w M hM).adjugate i k).2

lemma chartMatrix_det_ne_zero {w : FinitePlace F} {U : Matrix (Fin n) (Fin n) F}
    (hU : IsLocallyUnimodular w U) : U.det ≠ 0 := by
  intro h
  have := hU.2
  rw [h, map_zero] at this
  exact zero_ne_one this

lemma unimodular_inv_entry_le_one {w : FinitePlace F} {U : Matrix (Fin n) (Fin n) F}
    (hU : IsLocallyUnimodular w U) (i k : Fin n) : w (U⁻¹ i k) ≤ 1 := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, map_mul, map_inv₀,
    hU.2, inv_one, one_mul]
  exact adjugate_entry_le_one w U hU.1 i k

lemma mulVec_mem_local_integral_vectors {w : FinitePlace F} {M : Matrix (Fin n) (Fin n) F}
    (hM : ∀ i k, w (M i k) ≤ 1) {y : Fin n → F} (hy : y ∈ localIntegralVectors n w) :
    M *ᵥ y ∈ localIntegralVectors n w := by
  intro i
  simp only [Matrix.mulVec, dotProduct]
  exact (integerRing w).sum_mem fun j _ => (integerRing w).mul_mem (hM i j) (hy j)

lemma unimodular_mulVec_mem_iff {w : FinitePlace F} {U : Matrix (Fin n) (Fin n) F}
    (hU : IsLocallyUnimodular w U) {y : Fin n → F} : U *ᵥ y ∈ localIntegralVectors n w ↔ y ∈ localIntegralVectors n w := by
  refine ⟨fun h => ?_, mulVec_mem_local_integral_vectors hU.1⟩
  have := mulVec_mem_local_integral_vectors (unimodular_inv_entry_le_one hU) h
  rwa [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (chartMatrix_det_ne_zero hU)),
    one_mulVec] at this

end LocalIndexUnimodularInvariance

open LocalIndexUnimodularInvariance in
theorem local_index_unimodular_invariance : LocalIndexUnimodularInvariance := by
  intro F _ _ n w U B hU
  have hunit : IsUnit U.det := isUnit_iff_ne_zero.mpr (chartMatrix_det_ne_zero hU)
  constructor
  · have hpre : localIntegralPreimage w (U * B) = localIntegralPreimage w B := by
      ext a
      simp only [localIntegralPreimage, AddSubgroup.mem_comap, LinearMap.toAddMonoidHom_coe,
        Matrix.mulVecLin_apply, ← mulVec_mulVec]
      exact unimodular_mulVec_mem_iff hU
    show (localIntegralVectors n w).relIndex (localIntegralPreimage w (U * B)) =
        (localIntegralVectors n w).relIndex (localIntegralPreimage w B)
    rw [hpre]
  · let f : (Fin n → F) →+ (Fin n → F) := (Matrix.mulVecLin U).toAddMonoidHom
    have hf : Function.Surjective f := fun y =>
      ⟨U⁻¹ *ᵥ y, by simp [f, mulVec_mulVec, mul_nonsing_inv _ hunit]⟩
    have hpre : localIntegralPreimage w (B * U) = (localIntegralPreimage w B).comap f := by
      ext a
      simp [localIntegralPreimage, f, mulVec_mulVec]
    have hint : localIntegralVectors n w = (localIntegralVectors n w).comap f := by
      ext a
      simp only [AddSubgroup.mem_comap, f, LinearMap.toAddMonoidHom_coe, Matrix.mulVecLin_apply]
      exact (unimodular_mulVec_mem_iff hU).symm
    show (localIntegralVectors n w).relIndex (localIntegralPreimage w (B * U)) =
        (localIntegralVectors n w).relIndex (localIntegralPreimage w B)
    rw [hpre]
    conv_lhs => rw [hint]
    rw [AddSubgroup.relIndex_comap, AddSubgroup.map_comap_eq_self_of_surjective hf]

end ArithmeticCore.FixedDegree2
