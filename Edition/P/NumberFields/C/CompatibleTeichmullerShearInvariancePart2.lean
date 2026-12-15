/- Reading edition
Combines integral prime-power shears with diagonal Teichmüller scaling to establish
invariance of frame combinations under a shifted weight inequality.
-/

import P.NumberFields.T.TeichmullerShearsAndPrincipalUnitsPart2
import P.NumberFields.F.FrameShearsByLeftMultiplicationPart2
import P.NumberFields.F.FrameInvarianceFromIdentityCasePart2
import P.NumberFields.T.TeichmullerDiagonalFrameInvariancePart2
import P.NumberFields.T.TeichmullerColumnLabelSymmetryPart2

open Filter
open scoped NNReal BigOperators

noncomputable section

namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.Frames2

open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.NumberFields
open AuxiliaryTheory.CoordinateModels (ControlledApprox unitAction2 GradingRep)

namespace TeichmullerShearInvariance

variable {p : ℕ} [Fact p.Prime]

open AdmissibleRowAdditionInvariance

theorem shear_zero_eq_one {σ : Type} [DecidableEq σ] (α γ : σ) : rowShearMatrix α γ (0 : ResidueClosureWittVectors p) = 1 := by
  ext k l
  by_cases hk : k = α
  · subst hk
    simp [rowShearMatrix, Matrix.one_apply, Pi.single_apply, eq_comm]
  · simp [rowShearMatrix, Matrix.updateRow_ne hk]

theorem shear_mul_teichmuller_diagonal {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ} (h : α ≠ γ) (i : ℕ)
    (t : (PrimeCoordinates.PrimeFieldClosure p)ˣ) :
    rowShearMatrix α γ ((p : ResidueClosureWittVectors p) ^ i) * Matrix.diagonal (Function.update 1 γ (WittVector.teichmuller p (t : PrimeCoordinates.PrimeFieldClosure p))) =
      Matrix.diagonal (Function.update 1 γ (WittVector.teichmuller p (t : PrimeCoordinates.PrimeFieldClosure p))) *
        rowShearMatrix α γ ((p : ResidueClosureWittVectors p) ^ i * WittVector.teichmuller p (t : PrimeCoordinates.PrimeFieldClosure p)) := by
  ext k l
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hk : k = α
  · subst hk
    by_cases hl : l = γ
    · subst hl
      simp [rowShearMatrix, h, mul_comm]
    · simp [rowShearMatrix, Pi.single_apply, hl, h]
  · simp [rowShearMatrix, Matrix.updateRow_ne hk, Matrix.one_apply, Function.update_apply]
    split_ifs <;> simp_all

theorem map_int_prime_pow_shear {σ : Type} [DecidableEq σ] (α γ : σ) (i : ℕ) :
    (rowShearMatrix α γ ((p : ℤ) ^ i)).map (Int.cast : ℤ → ResidueClosureWittVectors p) = rowShearMatrix α γ ((p : ResidueClosureWittVectors p) ^ i) := by
  ext k l
  by_cases hk : k = α
  · subst hk
    simp [rowShearMatrix, Pi.single_apply]
  · simp [rowShearMatrix, Matrix.updateRow_ne hk, Matrix.one_apply]

omit [Fact p.Prime] in
theorem prime_pow_shear_apply_eq_update {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ} (h : α ≠ γ) (i : ℕ) {n : ℕ}
    (E : σ → SampleDomain → ZMod (p ^ n)) :
    (fun k ω => ∑ β, ((rowShearMatrix α γ ((p : ℤ) ^ i) k β : ℤ) : ZMod (p ^ n)) * E β ω) =
      Function.update E α fun ω => E α ω + (p : ZMod (p ^ n)) ^ i * 1 * E γ ω := by
  funext k ω
  by_cases hk : k = α
  · subst hk
    simp [rowShearMatrix, Pi.single_apply, add_mul, Finset.sum_add_distrib]
  · simp [rowShearMatrix, Matrix.one_apply, hk]

theorem nondegenerate_update_add_mul {σ : Type} [Fintype σ] [DecidableEq σ] {q : ℕ} [NeZero q] {E : σ → SampleDomain → ZMod q}
    (hE : Uniform2 fun ω k => E k ω) {α γ : σ} (h : α ≠ γ) (c : ZMod q) :
    Uniform2 fun ω k => Function.update E α (fun ω => E α ω + c * E γ ω) k ω := by
  let f : (σ → ZMod q) ≃ (σ → ZMod q) :=
    { toFun := fun g => Function.update g α (g α + c * g γ)
      invFun := fun g => Function.update g α (g α - c * g γ)
      left_inv := fun g => by
        funext k
        by_cases hk : k = α
        · subst hk
          simp [Ne.symm h]
        · simp [Function.update_apply, hk]
      right_inv := fun g => by
        funext k
        by_cases hk : k = α
        · subst hk
          simp [Ne.symm h]
        · simp [Function.update_apply, hk] }
  have e : (fun ω k => Function.update E α (fun ω => E α ω + c * E γ ω) k ω) = f ∘ fun ω k => E k ω := by
    funext ω k
    by_cases hk : k = α
    · subst hk
      simp [f]
    · simp [f, hk]
  rw [e]
  exact hE.comp (PrimeCoordinates.uniform_fibers_equiv f)

end TeichmullerShearInvariance

open TeichmullerShearInvariance AdmissibleRowAdditionInvariance in
theorem teichmuller_shear_invariance : TeichmullerShearInvariance := by
  intro lim hSqrtBound hTU p _ _ W n ζ ξ κ hn hp hex hR hT σ _ _ E a α γ i t hPowNeZero hE hComp
  show ξ E (rowShearMatrix α γ ((p : ResidueClosureWittVectors p) ^ i * WittVector.teichmuller p t)) a = ζ E a
  have frame : ∀ c : ResidueClosureWittVectors p, IsFrame2 (rowShearMatrix α γ c) := fun c =>
    LeftInvarianceOfTransport.is_frame_of_is_unit_det _ (by rw [det_rowShearMatrix hPowNeZero]; exact isUnit_one)
  have hU := nondegenerate_update_add_mul hE hPowNeZero ((p : ZMod (p ^ n)) ^ i * 1)
  have sum := prime_pow_shear_apply_eq_update (p := p) hPowNeZero i E
  have int : ξ E (rowShearMatrix α γ ((p : ResidueClosureWittVectors p) ^ i)) a = ζ E a := by
    have hU' := (congrArg (fun Z : σ → SampleDomain → ZMod (p ^ n) => Uniform2 fun ω k => Z k ω) sum).mpr hU
    have pull := hR.pull E (rowShearMatrix α γ ((p : ℤ) ^ i)) 1 a hE hU' (LeftInvarianceOfTransport.is_frame_of_is_unit_det 1 (by simp))
    have e : 1 * (rowShearMatrix α γ ((p : ℤ) ^ i)).map (Int.cast : ℤ → ResidueClosureWittVectors p) = rowShearMatrix α γ ((p : ResidueClosureWittVectors p) ^ i) := by
      rw [Matrix.one_mul, map_int_prime_pow_shear]
    exact (congrArg (fun M => ξ E M a) e).symm.trans <| pull.symm.trans <|
      (congrArg (fun Z => ξ Z 1 a) sum).trans <| (hR.base _ a hU).trans (hR.shearMatrix E a α γ i 1 hPowNeZero hE hComp)
  by_cases ht : t = 0
  · subst ht
    have e : rowShearMatrix α γ ((p : ResidueClosureWittVectors p) ^ i * WittVector.teichmuller p 0) = 1 := by
      rw [WittVector.teichmuller_zero, mul_zero, shear_zero_eq_one]
    exact (congrArg (fun M => ξ E M a) e).trans (hR.base E a hE)
  set u : (PrimeCoordinates.PrimeFieldClosure p)ˣ := Units.mk0 t ht
  have hTeichEq : WittVector.teichmuller p t = WittVector.teichmuller p (u : PrimeCoordinates.PrimeFieldClosure p) := rfl
  have diag : ∀ E' : σ → SampleDomain → ZMod (p ^ n), Uniform2 (fun ω k => E' k ω) →
      ξ E' (Matrix.diagonal (Function.update 1 γ (WittVector.teichmuller p (u : PrimeCoordinates.PrimeFieldClosure p)))) a = ζ E' a := by
    intro E' hEPrime
    have h := hTU lim p W n ζ ξ κ hn hp hex hR hT E' a (Function.update (1 : σ → (PrimeCoordinates.PrimeFieldClosure p)ˣ) γ u) hEPrime
    have e : (Matrix.diagonal fun k => WittVector.teichmuller p
        ((Function.update (1 : σ → (PrimeCoordinates.PrimeFieldClosure p)ˣ) γ u k : (PrimeCoordinates.PrimeFieldClosure p)ˣ) : PrimeCoordinates.PrimeFieldClosure p)) =
        Matrix.diagonal (Function.update 1 γ (WittVector.teichmuller p (u : PrimeCoordinates.PrimeFieldClosure p))) := by
      congr 1
      funext k
      by_cases hk : k = γ
      · subst hk
        simp
      · simp [hk]
    exact (congrArg (fun M => ξ E' M a) e).symm.trans h
  have move := hSqrtBound lim p W n ζ ξ κ hn hp hex hR hT _ a (TeichmullerDiagonalSymmetry.isUnit_det_teichmuller_diagonal γ u) diag E _ hE
    (frame ((p : ResidueClosureWittVectors p) ^ i * WittVector.teichmuller p (u : PrimeCoordinates.PrimeFieldClosure p)))
  have e : Matrix.diagonal (Function.update 1 γ (WittVector.teichmuller p (u : PrimeCoordinates.PrimeFieldClosure p))) *
      rowShearMatrix α γ ((p : ResidueClosureWittVectors p) ^ i * WittVector.teichmuller p (u : PrimeCoordinates.PrimeFieldClosure p)) =
      scaleWittColumn γ u (rowShearMatrix α γ ((p : ResidueClosureWittVectors p) ^ i)) := by
    rw [← shear_mul_teichmuller_diagonal hPowNeZero i u, TeichmullerDiagonalSymmetry.mul_diagonal_eq_scaleWittColumn]
  obtain ⟨N, keep, tor⟩ := hR.lim_mem E γ hE
  have h := tor (rowShearMatrix α γ ((p : ResidueClosureWittVectors p) ^ i)) a u (frame _)
  beta_reduce at h keep
  rw [int] at h
  rw [hTeichEq]
  exact move.symm.trans <| (congrArg (fun M => ξ E M a) e).trans <| TeichmullerDiagonalOfTransport.limit_eq_of_controlled_approx lim N (keep a) _ h

end ArithmeticCore.NumberFields.AuxiliaryEstimates.Frames2
