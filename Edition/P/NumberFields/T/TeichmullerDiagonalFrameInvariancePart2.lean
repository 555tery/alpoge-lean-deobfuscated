/- Reading edition
Builds diagonal Teichmüller matrices one column at a time and uses geometric approximation
by torus actions to recover the original prime-power combination.
-/

import P.NumberFields.F.FrameTransportConsequencesPart2

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.Frames2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.NumberFields
open AuxiliaryTheory.CoordinateModels (ControlledApprox unitAction2 GradingRep)

namespace TeichmullerDiagonalOfTransport

variable {p : ℕ} [Fact p.Prime]

def partialTeichmullerDiagonal {σ : Type} [DecidableEq σ] (s : Finset σ) (t : σ → (PrimeCoordinates.PrimeFieldClosure p)ˣ) : Matrix σ σ (ResidueClosureWittVectors p) :=
  Matrix.diagonal fun α => if α ∈ s then WittVector.teichmuller p (t α : PrimeCoordinates.PrimeFieldClosure p) else 1

theorem partial_diagonal_empty {σ : Type} [DecidableEq σ] (t : σ → (PrimeCoordinates.PrimeFieldClosure p)ˣ) :
    partialTeichmullerDiagonal ∅ t = 1 := by
  simp [partialTeichmullerDiagonal]

theorem partial_diagonal_univ {σ : Type} [Fintype σ] [DecidableEq σ] (t : σ → (PrimeCoordinates.PrimeFieldClosure p)ˣ) :
    partialTeichmullerDiagonal Finset.univ t = Matrix.diagonal fun α => WittVector.teichmuller p (t α : PrimeCoordinates.PrimeFieldClosure p) := by
  simp [partialTeichmullerDiagonal]

theorem partial_diagonal_insert [NeZero p] {σ : Type} [DecidableEq σ] {s : Finset σ} {β : σ} (hβ : β ∉ s)
    (t : σ → (PrimeCoordinates.PrimeFieldClosure p)ˣ) : partialTeichmullerDiagonal (insert β s) t = scaleWittColumn β (t β) (partialTeichmullerDiagonal s t) := by
  ext α k
  by_cases hk : k = β
  · subst hk
    by_cases hα : α = k
    · subst hα
      simp [partialTeichmullerDiagonal, scaleWittColumn, hβ]
    · simp [partialTeichmullerDiagonal, scaleWittColumn, Matrix.diagonal_apply_ne _ hα]
  · simp [partialTeichmullerDiagonal, scaleWittColumn, hk, Matrix.diagonal_apply]
    split_ifs <;> simp_all

theorem isFrame_partial_diagonal [NeZero p] {σ : Type} [Fintype σ] [DecidableEq σ] (s : Finset σ) (t : σ → (PrimeCoordinates.PrimeFieldClosure p)ˣ) :
    IsFrame2 (partialTeichmullerDiagonal s t) := by
  let u : σ → (PrimeCoordinates.PrimeFieldClosure p)ˣ := fun α => if α ∈ s then t α else 1
  have e : (fun α l => (partialTeichmullerDiagonal s t α l).coeff 0) = u • fun α => Pi.basisFun (PrimeCoordinates.PrimeFieldClosure p) σ α := by
    funext α l
    by_cases hα : α = l
    · subst hα
      by_cases hs : α ∈ s <;> simp [partialTeichmullerDiagonal, u, hs, Units.smul_def]
    · have hl : l ≠ α := Ne.symm hα
      simp [partialTeichmullerDiagonal, u, Matrix.diagonal_apply_ne _ hα, hl]
  unfold IsFrame2
  rw [e]
  exact (Pi.basisFun (PrimeCoordinates.PrimeFieldClosure p) σ).linearIndependent.units_smul u

theorem limit_eq_of_controlled_approx (lim : FiltrationApproximationLaws) {M : FiniteRankModel.{0} (PrimeCoordinates.PrimeFieldClosure p)} (N : GradingRep M) {y z : M.F} (hy : N.CancelsOnSteps y)
    (s : ℕ → (PrimeCoordinates.PrimeFieldClosure p)ˣ) (h : HasGeometricApproximation p (fun D => unitAction2 (N.tor p D (s D)) • y) z) : z = y := by
  have fix : (fun D => unitAction2 (N.tor p D (s D)) • y) = fun _ => y :=
    funext fun D => AuxiliaryTheory.CoordinateModels.smul_eq_self_of_stab fun a => GradingRep.stab_diagonal (hy a) _
  rw [fix] at h
  have const : HasGeometricApproximation p (fun _ => y) y := ⟨0, .of_forall fun _ => ControlledApprox.refl2 y (by simp)⟩
  exact (lim p M fun _ => y).2.1 z y h const

end TeichmullerDiagonalOfTransport

open TeichmullerDiagonalOfTransport in
theorem teichmuller_diagonal_of_transport : TeichmullerDiagonalOfTransport := by
  intro lim p _ _ W n ζ ξ κ _ _ _ hR _ σ _ _ E a t hE
  have key : ∀ s : Finset σ, ξ E (partialTeichmullerDiagonal s t) a = ζ E a := by
    intro s
    induction s using Finset.induction_on with
    | empty => rw [partial_diagonal_empty]; exact hR.base E a hE
    | insert β s hβ ih =>
      obtain ⟨N, hNSpec, hTorsion⟩ := hR.lim_mem E β hE
      have h := hTorsion (partialTeichmullerDiagonal s t) a (t β) (isFrame_partial_diagonal s t)
      beta_reduce at h hNSpec
      rw [ih, ← partial_diagonal_insert hβ] at h
      exact limit_eq_of_controlled_approx lim N (hNSpec a) _ h
  simpa [partial_diagonal_univ] using key Finset.univ

end ArithmeticCore.NumberFields.AuxiliaryEstimates.Frames2
