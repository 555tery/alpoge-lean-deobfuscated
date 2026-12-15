/- Reading edition
Identifies power matrices with Kronecker products, proves compatibility with
multiplication and identity, and describes flattening of powers and block sums.
-/

import P.NumberFields.A.ArithmeticModelsByRestrictionOfScalarsPart2
import P.Auxiliary.F.FinitePowersOfMeasuredSystems

open scoped ENNReal
namespace ArithmeticCore.NumberFields
open AuxiliaryTheory SubmoduleModel

section MatrixRing
variable {R : Type} [CommRing R] {n : Type} [Fintype n] [DecidableEq n] {ι κ μ : Type}

omit [Fintype n] in
theorem matrixTensorIdentity_eq_powerMatrix (t : Matrix κ ι R) : matrixTensorIdentity n t = powerMatrix n t := by
  ext k i
  by_cases h : k.2 = i.2
  · simp [matrixTensorIdentity, powerMatrix, h]
  · simp [matrixTensorIdentity, powerMatrix, h, Ne.symm h]

omit [Fintype n] in
theorem powerMatrix_eq_kronecker_one (t : Matrix κ ι R) :
    powerMatrix n t = Matrix.kroneckerMap (· * ·) t (1 : Matrix n n R) := by
  ext ⟨k, a⟩ ⟨i, b⟩
  by_cases h : a = b
  · subst h; simp [powerMatrix, Matrix.kroneckerMap_apply]
  · simp [powerMatrix, Matrix.kroneckerMap_apply, h, Ne.symm h]

theorem powerMatrix_mul [Fintype κ] (s : Matrix μ κ R) (t : Matrix κ ι R) :
    powerMatrix n (s * t) = powerMatrix n s * powerMatrix n t := by
  rw [powerMatrix_eq_kronecker_one, powerMatrix_eq_kronecker_one, powerMatrix_eq_kronecker_one, ← Matrix.mul_kronecker_mul, Matrix.mul_one]

omit [Fintype n] in
theorem powerMatrix_one [DecidableEq ι] : powerMatrix n (1 : Matrix ι ι R) = 1 := by
  rw [powerMatrix_eq_kronecker_one, Matrix.one_kronecker_one]

theorem powerMatrix_mul_eq_one [Fintype κ] [DecidableEq ι] {s : Matrix ι κ R} {t : Matrix κ ι R} (h : s * t = 1) :
    powerMatrix n s * powerMatrix n t = 1 := by
  rw [← powerMatrix_mul, h, powerMatrix_one]
end MatrixRing

section Flat
variable {R : Type} [CommRing R] {M : SubmoduleModel R} {n : Type} [Fintype n] {ι κ : Type} [Fintype ι] [Fintype κ]

def powerBase (n : Type) [Fintype n] (U : M.Sub Unit) : (M.power2 n).Sub Unit := flat.symm (U.pow (Unit × n))

theorem flat_powerBase_pow (U : M.Sub Unit) : flat ((powerBase n U).pow ι) = U.pow (ι × n) := by
  refine Sub.ext fun x => mem_flat.trans <| (Sub.mem_step_iff_fixed (M := M.power2 n) (x := fun i k => x (i, k))).trans ?_
  refine (forall_congr' fun i => (mem_flat_symm (B := U.pow (Unit × n))).trans Sub.mem_step_iff_fixed).trans ?_
  exact Iff.trans ⟨fun h (p : ι × n) => h p.1 ((), p.2), fun h i (p : Unit × n) => h (i, p.2)⟩ Sub.mem_step_iff_fixed.symm

theorem flat_blockSum (A : (M.power2 n).Sub ι) (B : (M.power2 n).Sub κ) :
    flat (A.blockSum B) = ((flat A).blockSum (flat B)).comap2 (selectionMatrix R (Equiv.sumProdDistrib ι κ n).symm) := by
  refine Sub.ext fun x => mem_flat.trans <| (Sub.mem_prod2 (M := M.power2 n) (x := fun i k => x (i, k))).trans ?_
  exact Iff.symm (Sub.mem_comap_reindex.trans Sub.mem_prod2)

omit [Fintype ι] in
theorem selection_symm_mul_selection [DecidableEq ι] (e : κ ≃ ι) : selectionMatrix R e.symm * selectionMatrix R e = 1 := by
  rw [selection_mul_selection, e.self_comp_symm, selection_id]
end Flat

end ArithmeticCore.NumberFields
