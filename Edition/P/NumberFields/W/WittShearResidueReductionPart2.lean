/- Reading edition
Computes the constant coefficient of a Witt shear, proves frame preservation and uses
distinct residues to obtain unit differences for the interpolation argument.
-/

import P.NumberFields.T.TwoRowInterpolationBoundAssemblyPart2

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.SaturatedFiltration
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.NumberFields

namespace TwoRowBoundAssembly

variable {p : ℕ} [Fact p.Prime] {A : Type}

theorem shear_coeff_zero (t : ResidueClosureWittVectors p) (w : Matrix Bool A (ResidueClosureWittVectors p)) (α : Bool) (l : A) :
    (twoRowShear t w α l).coeff 0 =
      (w α l).coeff 0 + if α = false then t.coeff 0 * (w true l).coeff 0 else 0 := by
  cases α <;> simp [twoRowShear, inverseBasisMatrix, WittVector.add_coeff_zero, WittVector.mul_coeff_zero]

theorem isFrame_shear (t : ResidueClosureWittVectors p) {w : Matrix Bool A (ResidueClosureWittVectors p)} (hw : IsFrame2 w) :
    IsFrame2 (twoRowShear t w) := by
  unfold IsFrame2 at *
  rw [Fintype.linearIndependent_iff] at *
  intro g hg
  have key := hw (fun α => if α then g true + g false * t.coeff 0 else g false) (by
    rw [Fintype.sum_bool] at hg ⊢
    funext l
    have e := congrFun hg l
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, shear_coeff_zero] at e ⊢
    simp only [Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte, add_zero] at e ⊢
    linear_combination e)
  have h0 : g false = 0 := by simpa using key false
  have h1 : g true = 0 := by simpa [h0] using key true
  intro i
  cases i <;> assumption

theorem isUnit_int_sub_of_residue_ne {a b : ℤ} (h : (a : ZMod p) ≠ (b : ZMod p)) :
    IsUnit ((a : ResidueClosureWittVectors p) - (b : ResidueClosureWittVectors p)) := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  rw [← WittVector.constantCoeff_apply, map_sub, map_intCast, map_intCast]
  intro e
  apply h
  have e' : algebraMap (ZMod p) (PrimeCoordinates.PrimeFieldClosure p) (a : ZMod p) = algebraMap (ZMod p) (PrimeCoordinates.PrimeFieldClosure p) (b : ZMod p) := by
    simpa [sub_eq_zero] using e
  exact (algebraMap (ZMod p) (PrimeCoordinates.PrimeFieldClosure p)).injective e'

end TwoRowBoundAssembly

open TwoRowBoundAssembly

theorem interpolation_bound_of_two_shears : TwoRowBoundAssembly := by
  intro hPairing hInitial hIdem hDensity hIndep p _ _ W n ζ ξ κ _ _ _ _ hFBound hCMul A _ _ Z w j k N c s fibreInterpInt hw hinj hunit
    hc0 hc1 hcle
  show dist (perfectFieldFiltration p (fun v => residueProjectivePoint (N v : ZMod p)) (fun v => c v • ξ Z (twoRowShear (N v : ResidueClosureWittVectors p) w) (adjacentLevelWeights j))
      (wittResiduePoint s)) ((∑ v, c v) • ξ Z (twoRowShear s w) (adjacentLevelWeights j)) ≤ √(2 * κ)
  have hframe : ∀ t : ResidueClosureWittVectors p, IsFrame2 (twoRowShear t w) := fun t => isFrame_shear t hw
  have hEvalEq : ∀ v, norm2 (ξ Z (twoRowShear (N v : ResidueClosureWittVectors p) w) (adjacentLevelWeights j)) =
      norm2 (ξ Z (twoRowShear s w) (adjacentLevelWeights j)) := by
    intro v
    have h1 := (hInitial p W n ζ ξ κ hFBound Z (twoRowShear (N v : ResidueClosureWittVectors p) w) j fibreInterpInt (hframe _)).1
    have h2 := (hInitial p W n ζ ξ κ hFBound Z (twoRowShear s w) j fibreInterpInt (hframe s)).1
    exact (pow_left_inj₀ (MetricCone.normOf_nonneg _) (MetricCone.normOf_nonneg _) two_ne_zero).1 (h1.trans h2.symm)
  obtain ⟨-, g2, hInitialSpec⟩ := hInitial p W n ζ ξ κ hFBound Z (twoRowShear s w) j fibreInterpInt (hframe s)
  have hN0NeN1 : (N 0 : ZMod p) ≠ (N 1 : ZMod p) := fun e => by
    have := congrArg Fin.val (hinj e)
    simp at this
  have hPairingInst := hPairing p W n ζ ξ κ hFBound Z w j (N 0) (N 1) s fibreInterpInt hw (isUnit_int_sub_of_residue_ne hN0NeN1)
  have hIndepInst := hIndep p W k N (fun v => c v • ξ Z (twoRowShear (N v : ResidueClosureWittVectors p) w) (adjacentLevelWeights j)) s hinj
  simp only [hc0, hc1, one_smul, hPairingInst, MetricCone.normOf_smul, hEvalEq] at hIndepInst
  rw [← Finset.sum_mul] at hIndepInst
  have hDensityInst := hDensity p W n ζ ξ κ hFBound hCMul Z w j (k + 2) N c s fibreInterpInt hw hinj hunit hcle
  have hsum : ∑ v, c v = (∑ v : Fin k, c v.succ.succ) + 2 := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.succ_zero_eq_one, hc0, hc1]
    ring
  have hSumEq : ∑ v, (c v : ℝ) = ((∑ v : Fin k, c v.succ.succ : ℝ≥0) : ℝ) + 2 := by
    rw [← NNReal.coe_sum, hsum]
    push_cast
    ring
  rw [hSumEq] at hDensityInst
  rw [hsum]
  exact hIdem p W _ _ _ _ κ hDensityInst (by exact_mod_cast hIndepInst) g2 hInitialSpec

end ArithmeticCore.NumberFields.AuxiliaryEstimates.SaturatedFiltration
