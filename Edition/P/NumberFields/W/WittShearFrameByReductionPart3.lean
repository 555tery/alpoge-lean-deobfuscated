/- Reading edition
Computes zeroth Witt coefficients of basis rows and proves that the resulting linear shear
has trivial kernel to establish the frame property.
-/

import P.NumberFields.G.GaussianWittApproximationCriteriaPart3

noncomputable section
namespace ArithmeticCore.NumberFields.CMFieldProperties2.GaussianWittApproximation
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels ArithmeticCore.NumberFields

namespace ShearedIdentityFrame

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ}

theorem single_one_coeff_zero [DecidableEq ι] (a l : G.IsPlaneNorm dep) :
    ((Pi.single a (1 : ResidueClosureWittVectors p) : G.IsPlaneNorm dep → ResidueClosureWittVectors p) l).coeff 0 =
        (Pi.single a (1 : PrimeCoordinates.PrimeFieldClosure p) : G.IsPlaneNorm dep → _) l := by
  rw [Pi.single_apply, Pi.single_apply]
  split_ifs <;> simp [WittVector.one_coeff_zero, WittVector.zero_coeff]

def shearMatrix (c : ι → PrimeCoordinates.PrimeFieldClosure p) : (G.IsPlaneNorm dep →
    PrimeCoordinates.PrimeFieldClosure p) →ₗ[PrimeCoordinates.PrimeFieldClosure p] (G.IsPlaneNorm dep →
    PrimeCoordinates.PrimeFieldClosure p) where
  toFun x α := x α + if α.2 then c α.1.slot * x (α.1, false) else 0
  map_add' x x' := by
    funext α
    rcases α with ⟨β, _ | _⟩ <;> simp; ring
  map_smul' a x := by
    funext α
    rcases α with ⟨β, _ | _⟩ <;> simp; ring

theorem shear_matrix_ker_eq_bot (c : ι → PrimeCoordinates.PrimeFieldClosure p) : LinearMap.ker (shearMatrix (dep := dep) c) = ⊥ := by
  refine LinearMap.ker_eq_bot'.mpr fun x h => ?_
  have hf : ∀ β, x (β, false) = 0 := fun β => by simpa [shearMatrix] using congrFun h (β, false)
  funext ⟨β, b⟩
  cases b
  · exact hf β
  · simpa [shearMatrix, hf] using congrFun h (β, true)

end ShearedIdentityFrame

open ShearedIdentityFrame in
theorem sheared_identity_is_frame : ShearedIdentityFrame := by
  intro p _ ι _ _ dep y
  have key : (fun α l => (Matrix.of (G.survives dep y fun α : G.IsPlaneNorm dep => Pi.single α (1 :
      ResidueClosureWittVectors p)) α l).coeff 0) =
      shearMatrix (dep := dep) (fun i => (y i).coeff 0) ∘ Pi.basisFun (PrimeCoordinates.PrimeFieldClosure p) (G.IsPlaneNorm dep) := by
    funext α l
    rcases α with ⟨β, _ | _⟩ <;>
      simp only [Matrix.of_apply, G.survives, Pi.add_apply, Pi.smul_apply, smul_eq_mul, WittVector.add_coeff_zero,
        WittVector.mul_coeff_zero, single_one_coeff_zero] <;>
      rcases l with ⟨γ, _ | _⟩ <;> simp [shearMatrix, Pi.single_apply] <;> split_ifs <;> simp_all
  have h := (Pi.basisFun (PrimeCoordinates.PrimeFieldClosure p) (G.IsPlaneNorm dep)).linearIndependent.map'
    (shearMatrix (dep := dep) fun i => (y i).coeff 0) (shear_matrix_ker_eq_bot _)
  rw [← key] at h
  exact h

end ArithmeticCore.NumberFields.CMFieldProperties2.GaussianWittApproximation
