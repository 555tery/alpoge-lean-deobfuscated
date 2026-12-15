/- Reading edition
Defines integer change of basis matrices between a ℤ‑basis of pairs of integers in F and
split coordinates, proves they are mutually inverse, intertwine multiplication matrices,
preserve injectivity and have bounded entries.
-/

import P.NumberFields.A.ArithmeticModelExistenceInterfaces
import P.NumberFields.M.MatrixExpansionAndIntegralCoordinates

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields
open AuxiliaryTheory NumberField Module HeightElimination

namespace PairedScalarRestriction

abbrev DoubleIntegralBasisIndex (F : Type) [Field F] [NumberField F] : Type := Fin (finrank ℚ F) ⊕ Fin (finrank ℚ F)

variable {F : Type} [Field F] [NumberField F] (ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F))
  (e : Basis (DoubleIntegralBasisIndex F) ℤ (𝓞 F × 𝓞 F))

open Classical in
def splitToPairMatrix (ι : Type) : Matrix (ι × DoubleIntegralBasisIndex F) ((ι × Fin (finrank ℚ F)) ⊕ (ι × Fin (finrank ℚ F))) ℤ :=
  Matrix.of fun k x =>
    Sum.elim (fun j => if k.1 = j.1 then e.repr (ω j.2, 0) k.2 else 0)
      (fun j => if k.1 = j.1 then e.repr (0, ω j.2) k.2 else 0) x

open Classical in
def pairToSplitMatrix (ι : Type) : Matrix ((ι × Fin (finrank ℚ F)) ⊕ (ι × Fin (finrank ℚ F))) (ι × DoubleIntegralBasisIndex F) ℤ :=
  Matrix.of fun x k =>
    Sum.elim (fun j => if j.1 = k.1 then ω.repr (e k.2).1 j.2 else 0)
      (fun j => if j.1 = k.1 then ω.repr (e k.2).2 j.2 else 0) x

def pairExpansion2 {ι κ : Type} (t : Matrix κ ι (𝓞 F)) : Matrix (κ × DoubleIntegralBasisIndex F) (ι × DoubleIntegralBasisIndex F) ℤ :=
  Matrix.of fun k i => e.repr (t k.1 i.1 • e i.2) k.2

variable {ι κ : Type} [Fintype ι] [Fintype κ]

private theorem sum_repr_fst_eq (v : 𝓞 F × 𝓞 F) (q : Fin (finrank ℚ F)) :
    ∑ p, ω.repr (e p).1 q * e.repr v p = ω.repr v.1 q := by
  conv_rhs => rw [← e.sum_repr v]
  rw [Prod.fst_sum, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Prod.smul_fst, map_zsmul, Finsupp.smul_apply, smul_eq_mul, mul_comm]

private theorem sum_repr_snd_eq (v : 𝓞 F × 𝓞 F) (q : Fin (finrank ℚ F)) :
    ∑ p, ω.repr (e p).2 q * e.repr v p = ω.repr v.2 q := by
  conv_rhs => rw [← e.sum_repr v]
  rw [Prod.snd_sum, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Prod.smul_snd, map_zsmul, Finsupp.smul_apply, smul_eq_mul, mul_comm]

private theorem sum_repr_inl_eq (x : 𝓞 F) (p : DoubleIntegralBasisIndex F) :
    ∑ r, e.repr (ω r, 0) p * ω.repr x r = e.repr (x, 0) p := by
  have hx : ((x, 0) : 𝓞 F × 𝓞 F) = ∑ r, ω.repr x r • ((ω r, 0) : 𝓞 F × 𝓞 F) := by
    ext <;> simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_zero, Finset.sum_const_zero,
      ω.sum_repr]
  rw [hx, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_zsmul, Finsupp.smul_apply, smul_eq_mul, mul_comm]

private theorem sum_repr_inr_eq (x : 𝓞 F) (p : DoubleIntegralBasisIndex F) :
    ∑ r, e.repr (0, ω r) p * ω.repr x r = e.repr (0, x) p := by
  have hx : ((0, x) : 𝓞 F × 𝓞 F) = ∑ r, ω.repr x r • ((0, ω r) : 𝓞 F × 𝓞 F) := by
    ext <;> simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_zero, Finset.sum_const_zero,
      ω.sum_repr]
  rw [hx, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_zsmul, Finsupp.smul_apply, smul_eq_mul, mul_comm]

private theorem sum_split_repr_eq (v : 𝓞 F × 𝓞 F) (p : DoubleIntegralBasisIndex F) :
    ∑ r, e.repr (ω r, 0) p * ω.repr v.1 r + ∑ r, e.repr (0, ω r) p * ω.repr v.2 r = e.repr v p := by
  rw [sum_repr_inl_eq, sum_repr_inr_eq, ← Finsupp.add_apply, ← map_add, Prod.mk_add_mk, add_zero, zero_add]

private theorem sum_smul_repr_eq (c : 𝓞 F) (v : 𝓞 F × 𝓞 F) (p : DoubleIntegralBasisIndex F) :
    ∑ p', e.repr (c • e p') p * e.repr v p' = e.repr (c • v) p := by
  conv_rhs => rw [← e.sum_repr v]
  rw [Finset.smul_sum, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun p' _ => ?_
  rw [smul_comm c (e.repr v p') (e p'), map_zsmul, Finsupp.smul_apply, smul_eq_mul, mul_comm]

theorem pairToSplit_mul_splitToPair [DecidableEq ι] : pairToSplitMatrix ω e ι * splitToPairMatrix ω e ι = 1 := by
  ext (⟨i, q⟩ | ⟨i, q⟩) (⟨j, r⟩ | ⟨j, r⟩) <;>
    simp [Matrix.mul_apply, splitToPairMatrix, pairToSplitMatrix, Fintype.sum_prod_type, Matrix.one_apply, ite_mul, mul_ite,
      sum_repr_fst_eq, sum_repr_snd_eq, Finsupp.single_apply, ite_and, @eq_comm _ q r, -Fintype.sum_sum_type]

theorem splitToPair_mul_pairToSplit [DecidableEq ι] : splitToPairMatrix ω e ι * pairToSplitMatrix ω e ι = 1 := by
  ext ⟨i, p⟩ ⟨j, p'⟩
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  simp [splitToPairMatrix, pairToSplitMatrix, Fintype.sum_prod_type, Matrix.one_apply, ite_mul, mul_ite, ite_add_ite,
    sum_split_repr_eq, Finsupp.single_apply, ite_and, @eq_comm _ p' p, -Fintype.sum_sum_type]

theorem splitToPair_mul_block_expansion (t : Matrix κ ι (𝓞 F)) :
    splitToPairMatrix ω e κ * Matrix.fromBlocks (restrictScalarsMatrix ω t) 0 0 (restrictScalarsMatrix ω t) =
        pairExpansion2 e t * splitToPairMatrix ω e ι := by
  classical
  ext ⟨k, p⟩ (⟨i, q⟩ | ⟨i, q⟩) <;> rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_sum_type] <;>
    simp [splitToPairMatrix, pairExpansion2, restrictScalarsMatrix, Fintype.sum_prod_type, Algebra.leftMulMatrix_eq_repr_mul,
      ite_mul, mul_ite, sum_repr_inl_eq, sum_repr_inr_eq, sum_smul_repr_eq, -Fintype.sum_sum_type]

omit [Fintype ι] [Fintype κ] in
theorem expansion_int_cast (t : Matrix κ ι ℤ) : restrictScalarsMatrix ω (intMatrixCast (𝓞 F) t) =
    matrixTensorIdentity (Fin (finrank ℚ F)) t := by
  ext k i
  simp only [restrictScalarsMatrix, intMatrixCast, matrixTensorIdentity, Matrix.of_apply, Matrix.map_apply,
      Algebra.leftMulMatrix_eq_repr_mul]
  rw [← zsmul_eq_mul, map_zsmul, Basis.repr_self]
  rw [Finsupp.smul_apply, Finsupp.single_apply]
  split_ifs <;> simp_all

omit [Fintype ι] [Fintype κ] in
theorem pair_expansion_int_cast (t : Matrix κ ι ℤ) : pairExpansion2 e (intMatrixCast (𝓞 F) t) =
    matrixTensorIdentity (DoubleIntegralBasisIndex F) t := by
  ext k i
  simp only [pairExpansion2, intMatrixCast, matrixTensorIdentity, Matrix.of_apply, Matrix.map_apply]
  rw [Int.cast_smul_eq_zsmul, map_zsmul, Basis.repr_self]
  rw [Finsupp.smul_apply, Finsupp.single_apply]
  split_ifs <;> simp_all

theorem pair_expansion_mulVec_injective {g : Matrix κ ι (𝓞 F)} (hg : Function.Injective g.mulVec) :
    Function.Injective (pairExpansion2 e g).mulVec := by
  classical
  let ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F) := finBasisOfFinrankEq ℤ (𝓞 F) (RingOfIntegers.rank F)
  have hfac : pairExpansion2 e g = splitToPairMatrix ω e κ * Matrix.fromBlocks (restrictScalarsMatrix ω g) 0 0
      (restrictScalarsMatrix ω g) *
      pairToSplitMatrix ω e ι := by
    rw [splitToPair_mul_block_expansion, Matrix.mul_assoc, splitToPair_mul_pairToSplit, Matrix.mul_one]
  have hR : Function.Injective (restrictScalarsMatrix ω g).mulVec := IntegralMatrixExpansion.expandIntegralMatrix_injective ω hg
  have hB : Function.Injective (Matrix.fromBlocks (restrictScalarsMatrix ω g) 0 0 (restrictScalarsMatrix ω g)).mulVec := by
    intro v w h
    rw [Matrix.fromBlocks_mulVec, Matrix.fromBlocks_mulVec] at h
    have h₁ := hR (by simpa using congrArg (· ∘ Sum.inl) h)
    have h₂ := hR (by simpa using congrArg (· ∘ Sum.inr) h)
    funext x
    rcases x with x | x
    · exact congrFun h₁ x
    · exact congrFun h₂ x
  have hC : Function.Injective (splitToPairMatrix ω e κ).mulVec := fun v w h => by
    simpa [Matrix.mulVec_mulVec, pairToSplit_mul_splitToPair] using congrArg (pairToSplitMatrix ω e κ).mulVec h
  have hC' : Function.Injective (pairToSplitMatrix ω e ι).mulVec := fun v w h => by
    simpa [Matrix.mulVec_mulVec, splitToPair_mul_pairToSplit] using congrArg (splitToPairMatrix ω e ι).mulVec h
  intro v w h
  rw [hfac, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at h
  exact hC' (hB (hC h))

omit [Fintype ι] [Fintype κ] in
theorem abs_pair_expansion_entry_le (he : isHouseBoundedBasis e) (t : Matrix κ ι (𝓞 F)) (k :
    κ × DoubleIntegralBasisIndex F) (i : ι × DoubleIntegralBasisIndex F) :
    |(pairExpansion2 e t k i : ℝ)| ≤ Real.exp (8 * (1 + Real.log (finrank ℚ F)) ^ 2) * house (t k.1 i.1 : F) :=
  he _ _ _

end PairedScalarRestriction

end ArithmeticCore.NumberFields
