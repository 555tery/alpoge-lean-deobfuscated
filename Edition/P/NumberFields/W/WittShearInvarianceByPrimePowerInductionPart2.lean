/- Reading edition
Uses unit row invariance, Teichmüller column scaling and induction on the remaining prime
power precision to establish the base shear identity under shifted weight inequalities.
-/

import P.NumberFields.F.FrameTransportConsequencesPart2
import P.NumberFields.T.TeichmullerExpansionModuloPrimePowersPart2
import P.Auxiliary.S.ShearUpdatesAndCombinationInvariance

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.Frames2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.NumberFields
open AuxiliaryTheory.CoordinateModels (MatchedGenerated ControlledApprox mapFilt)

namespace ShearBaseOfUnitInvariance

variable {p : ℕ} {σ : Type} [DecidableEq σ]

section OptionEquivalence
variable [Fact p.Prime]

def wittShear2 (α γ : σ) (y : ResidueClosureWittVectors p) : Matrix σ σ (ResidueClosureWittVectors p) := 1 + Matrix.single α γ y

theorem wittShear_mul_wittShear [Fintype σ] {α γ : σ} (hNonzero : α ≠ γ) (x y : ResidueClosureWittVectors p) : wittShear2 α γ x * wittShear2 α γ y = wittShear2 α γ (x + y) := by
  simp only [wittShear2, add_mul, mul_add, one_mul, mul_one, Matrix.single_mul_single_of_ne _ _ _ _ hNonzero.symm, add_zero,
    Matrix.single_add]
  abel

theorem isUnit_wittShear [Fintype σ] {α γ : σ} (hNonzero : α ≠ γ) (y : ResidueClosureWittVectors p) : IsUnit (wittShear2 α γ y) :=
  IsUnit.of_mul_eq_one (wittShear2 α γ (-y)) (by rw [wittShear_mul_wittShear hNonzero, add_neg_cancel, wittShear2, Matrix.single_zero, add_zero])

theorem isFrame_of_isUnit [Fintype σ] {w : Matrix σ σ (ResidueClosureWittVectors p)} (h : IsUnit w) : IsFrame2 w := by
  have h' := h.map (WittVector.constantCoeff (p := p) (R := PrimeCoordinates.PrimeFieldClosure p)).mapMatrix
  have := Matrix.linearIndependent_rows_of_isUnit h'
  unfold IsFrame2
  convert this using 1
  funext a l
  simp [Matrix.row, WittVector.constantCoeff_apply]

theorem updateRow_one_eq_wittShear {α γ : σ} (hNonzero : α ≠ γ) (y : ResidueClosureWittVectors p) :
    (1 : Matrix σ σ (ResidueClosureWittVectors p)).updateRow α (Pi.single α (1 : ResidueClosureWittVectors p) + y • (Pi.single γ (1 : ResidueClosureWittVectors p) : σ → ResidueClosureWittVectors p)) =
      wittShear2 α γ y := by
  refine Matrix.ext fun r c => ?_
  by_cases hr : r = α
  · subst hr
    by_cases hc : c = r
    · subst hc; simp [wittShear2, Matrix.updateRow_apply, hNonzero.symm]
    · by_cases hc' : c = γ
      · subst hc'; simp [wittShear2, Matrix.updateRow_apply, hc, Matrix.one_apply_ne hNonzero]
      · simp [wittShear2, Matrix.updateRow_apply, hc, hc', Ne.symm hc, Ne.symm hc']
  · simp [wittShear2, Matrix.updateRow_apply, hr, Ne.symm hr]


def integerShear (α γ : σ) (c : ℤ) : Matrix σ σ ℤ := 1 + Matrix.single α γ c

theorem map_integerShear (α γ : σ) (c : ℤ) :
    (integerShear α γ c).map (Int.cast : ℤ → ResidueClosureWittVectors p) = wittShear2 α γ (c : ResidueClosureWittVectors p) := by
  refine Matrix.ext fun r c => ?_
  simp only [integerShear, wittShear2, Matrix.map_apply, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
  split_ifs <;> simp

omit [Fact p.Prime] in
theorem integerShear_pow_action [Fintype σ] {n : ℕ} (E : σ → SampleDomain → ZMod (p ^ n)) {α γ : σ} (hNonzero : α ≠ γ) (c : ℕ) :
    (fun β ω => ∑ δ, ((integerShear α γ ((p : ℤ) ^ c)) β δ : ZMod (p ^ n)) * E δ ω) =
      Function.update E α (fun ω => E α ω + (p : ZMod (p ^ n)) ^ c * 1 * E γ ω) := by
  funext β ω
  by_cases hβ : β = α
  · subst hβ
    simp [integerShear, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, add_mul, Finset.sum_add_distrib]
  · simp [integerShear, hβ, Ne.symm hβ, Matrix.add_apply, Matrix.one_apply]

theorem tailWeight_antitone {n : ℕ} (b : Fin n → ℝ≥0) {l l' : ℕ} (h : l ≤ l') : level2 b l' ≤ level2 b l := by
  unfold level2
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs with h1 h2 <;> first | exact le_rfl | positivity | omega

def scaleRow (γ : σ) (s : ResidueClosureWittVectors p) (w : Matrix σ σ (ResidueClosureWittVectors p)) : Matrix σ σ (ResidueClosureWittVectors p) :=
  Matrix.of fun r c => (if r = γ then s else 1) * w r c

theorem isUnit_radialRowFactor [Fintype σ] (γ : σ) {s : ResidueClosureWittVectors p} (hs : IsUnit s) {w : Matrix σ σ (ResidueClosureWittVectors p)} (hw : IsUnit w) :
    IsUnit (scaleRow γ s w) := by
  have e : scaleRow γ s w = Matrix.diagonal (fun r => if r = γ then s else 1) * w := by
    refine Matrix.ext fun r c => ?_
    simp [scaleRow, Matrix.diagonal_mul]
  rw [e]
  refine IsUnit.mul ((Matrix.isUnit_diagonal).2 (Pi.isUnit_iff.2 fun r => ?_)) hw
  split_ifs
  · exact hs
  · exact isUnit_one

theorem scale_column_inverse_row_wittShear {α γ : σ} (hNonzero : α ≠ γ) (t : (PrimeCoordinates.PrimeFieldClosure p)ˣ) (z : ResidueClosureWittVectors p) :
    scaleWittColumn γ t (scaleRow γ (WittVector.teichmuller p ((t⁻¹ : (PrimeCoordinates.PrimeFieldClosure p)ˣ) : PrimeCoordinates.PrimeFieldClosure p)) (wittShear2 α γ z)) =
      wittShear2 α γ (z * WittVector.teichmuller p (t : PrimeCoordinates.PrimeFieldClosure p)) := by
  have ht : WittVector.teichmuller p (t : PrimeCoordinates.PrimeFieldClosure p) * WittVector.teichmuller p ((t⁻¹ : (PrimeCoordinates.PrimeFieldClosure p)ˣ) : PrimeCoordinates.PrimeFieldClosure p) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  simp only [Units.val_inv_eq_inv_val] at ht
  refine Matrix.ext fun r c => ?_
  by_cases hc : c = γ
  · subst hc
    by_cases hr : r = c
    · subst hr
      simp only [scaleWittColumn, scaleRow, wittShear2, Matrix.of_apply, Matrix.add_apply, Matrix.single_apply, ite_true, hNonzero,
        false_and, ite_false, add_zero, Matrix.one_apply_eq, mul_one, Units.val_inv_eq_inv_val]
      exact ht
    · by_cases hREq6 : r = α
      · subst hREq6; simp [scaleWittColumn, scaleRow, wittShear2, Matrix.single_apply, hr, mul_comm]
      · simp [scaleWittColumn, scaleRow, wittShear2, Matrix.single_apply, hr, Ne.symm hREq6, Matrix.one_apply_ne hr]
  · by_cases hr : r = γ
    · subst hr; simp [scaleWittColumn, scaleRow, wittShear2, Matrix.single_apply, hc, Ne.symm hc, Matrix.one_apply_ne (Ne.symm hc)]
    · simp [scaleWittColumn, scaleRow, wittShear2, Matrix.single_apply, hc, Ne.symm hc, hr]

theorem scale_column_one_eq_row_scale (γ : σ) (t : (PrimeCoordinates.PrimeFieldClosure p)ˣ) :
    scaleWittColumn γ t (1 : Matrix σ σ (ResidueClosureWittVectors p)) = scaleRow γ (WittVector.teichmuller p (t : PrimeCoordinates.PrimeFieldClosure p)) 1 := by
  refine Matrix.ext fun r c => ?_
  by_cases hc : c = γ
  · subst hc
    by_cases hr : r = c
    · subst hr; simp [scaleWittColumn, scaleRow]
    · simp [scaleWittColumn, scaleRow, hr, Matrix.one_apply_ne hr]
  · by_cases hr : r = c
    · subst hr; simp [scaleWittColumn, scaleRow, hc]
    · simp [scaleWittColumn, scaleRow, hc, Matrix.one_apply_ne hr]

end OptionEquivalence

section Rule
variable [Fact p.Prime] [Fintype σ]
variable [NeZero p] {W : PrimeCoordinates.ResidueClosureModel p} {n : ℕ} {ζ : PrimePowerCombination W n} {ξ : WittFrameCombination W n}

theorem combination_scale_unit_row (hU : FrameUnitRowInvariance ξ) (E : σ → SampleDomain → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0) (γ : σ) {s : ResidueClosureWittVectors p}
    (hs : IsUnit s) {w : Matrix σ σ (ResidueClosureWittVectors p)} (hE : Uniform2 fun ω β => E β ω) (hw : IsUnit w) :
    ξ E (scaleRow γ s w) a = ξ E w a :=
  hU E w a (fun r => if r = γ then s else 1) hE (isFrame_of_isUnit hw) fun r => by
    split_ifs
    · exact hs
    · exact isUnit_one

theorem shear_base_of_precision_bound (lim : FiltrationApproximationLaws) (hξ : WittFrameBaseLaws ζ ξ) (hU : FrameUnitRowInvariance ξ) (a : σ × Fin n → ℝ≥0) {α γ : σ}
    (hNonzero : α ≠ γ) (i : ℕ) (hShift19 : ∀ m, level2 (fun j => a (α, j)) (m + i) ≤ level2 (fun j => a (γ, j)) m) (k : ℕ) :
    ∀ j, n ≤ j + k → ∀ (E : σ → SampleDomain → ZMod (p ^ n)) (χ : ResidueClosureWittVectors p), (Uniform2 fun ω β => E β ω) →
      ξ E (wittShear2 α γ ((p : ResidueClosureWittVectors p) ^ (i + j) * χ)) a = ζ E a := by
  induction k with
  | zero =>
    intro j hj E χ hE
    rw [hξ.congr E _ 1 a hE (isFrame_of_isUnit (isUnit_wittShear hNonzero _)) ?_, hξ.base E a hE]
    intro r c
    have e : wittShear2 α γ ((p : ResidueClosureWittVectors p) ^ (i + j) * χ) r c - (1 : Matrix σ σ (ResidueClosureWittVectors p)) r c =
        Matrix.single α γ ((p : ResidueClosureWittVectors p) ^ (i + j) * χ) r c := by
      simp [wittShear2]
    rw [e, Matrix.single_apply]
    split_ifs
    · exact Dvd.dvd.mul_right (pow_dvd_pow _ (by omega)) _
    · exact dvd_zero _
  | succ k ih =>
    intro j hj E χ hE
    obtain ⟨t, χ', hχ'⟩ := exists_teichmuller_expansion_mod_pow p 1 χ
    simp only [pow_one, Finset.range_one, Finset.sum_singleton, pow_zero, one_mul] at hχ'
    have hχ : χ = WittVector.teichmuller p (t 0) + p * χ' := by rw [← hχ']; ring1
    by_cases h0 : t 0 = 0
    · have e : (p : ResidueClosureWittVectors p) ^ (i + j) * χ = (p : ResidueClosureWittVectors p) ^ (i + (j + 1)) * χ' := by
        rw [hχ, h0, WittVector.teichmuller_zero]; ring1
      rw [e]
      exact ih (j + 1) (by omega) E χ' hE
    set u : (PrimeCoordinates.PrimeFieldClosure p)ˣ := Units.mk0 (t 0) h0
    set s : ResidueClosureWittVectors p := WittVector.teichmuller p ((u⁻¹ : (PrimeCoordinates.PrimeFieldClosure p)ˣ) : PrimeCoordinates.PrimeFieldClosure p)
    have hTeichmullerMulEqOne : WittVector.teichmuller p (u : PrimeCoordinates.PrimeFieldClosure p) * s = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    have hs : IsUnit s := IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact hTeichmullerMulEqOne)
    set z : ResidueClosureWittVectors p := (p : ResidueClosureWittVectors p) ^ (i + j) + (p : ResidueClosureWittVectors p) ^ (i + (j + 1)) * (χ' * s)
    have hz : z * WittVector.teichmuller p (u : PrimeCoordinates.PrimeFieldClosure p) = (p : ResidueClosureWittVectors p) ^ (i + j) * χ := by
      rw [hχ]
      have hts' := hTeichmullerMulEqOne
      simp only [u, Units.val_mk0] at hts'
      simp only [z, u, Units.val_mk0]
      linear_combination ((p : ResidueClosureWittVectors p) ^ (i + (j + 1)) * χ') * hts'
    have hF := integerShear_pow_action (p := p) E hNonzero (i + j)
    have hTransformedNondegenerate : Uniform2 fun ω β => ∑ δ, ((integerShear α γ ((p : ℤ) ^ (i + j))) β δ : ZMod (p ^ n)) * E δ ω := by
      have hF' : ∀ β ω, ∑ δ, ((integerShear α γ ((p : ℤ) ^ (i + j))) β δ : ZMod (p ^ n)) * E δ ω =
          Function.update E α (fun ω => E α ω + (p : ZMod (p ^ n)) ^ (i + j) * 1 * E γ ω) β ω := fun β ω =>
        congrFun (congrFun hF β) ω
      simp only [hF']
      convert ElementaryShear.nondegenerate_update_unimodular hE hNonzero isUnit_one ((p : ZMod (p ^ n)) ^ (i + j) * 1) using 3
      simp [Function.update_apply]
    have hShiftedAlphaLeGamma : ∀ m, level2 (fun l => a (α, l)) (m + (i + j)) ≤ level2 (fun l => a (γ, l)) m := fun m =>
      (tailWeight_antitone _ (by omega)).trans (hShift19 m)
    have hmid : ξ E (wittShear2 α γ z) a = ζ E a := by
      have e : wittShear2 α γ z = wittShear2 α γ ((p : ResidueClosureWittVectors p) ^ (i + (j + 1)) * (χ' * s)) *
          (integerShear α γ ((p : ℤ) ^ (i + j))).map (Int.cast : ℤ → ResidueClosureWittVectors p) := by
        have hz' : (p : ResidueClosureWittVectors p) ^ (i + (j + 1)) * (χ' * s) + (((p : ℤ) ^ (i + j) : ℤ) : ResidueClosureWittVectors p) = z := by
          simp only [z]; push_cast; ring
        rw [map_integerShear, wittShear_mul_wittShear hNonzero, hz']
      rw [e, ← hξ.pull E _ _ a hE hTransformedNondegenerate (isFrame_of_isUnit (isUnit_wittShear hNonzero _)),
        ih (j + 1) (by omega) _ (χ' * s) hTransformedNondegenerate, hF, hξ.shearMatrix E a α γ (i + j) 1 hNonzero hE hShiftedAlphaLeGamma]
    obtain ⟨N, -, hN⟩ := hξ.lim_mem E γ hE
    have hA := hN (scaleRow γ s (wittShear2 α γ z)) a u (isFrame_of_isUnit (isUnit_radialRowFactor γ hs (isUnit_wittShear hNonzero z)))
    beta_reduce at hA
    rw [scale_column_inverse_row_wittShear hNonzero, hz, combination_scale_unit_row hU E a γ hs hE (isUnit_wittShear hNonzero z), hmid] at hA
    have hB := hN (1 : Matrix σ σ (ResidueClosureWittVectors p)) a u (isFrame_of_isUnit isUnit_one)
    beta_reduce at hB
    rw [scale_column_one_eq_row_scale, combination_scale_unit_row hU E a γ (IsUnit.of_mul_eq_one _ hTeichmullerMulEqOne) hE isUnit_one,
      hξ.base E a hE] at hB
    exact (lim p W.M _).2.1 _ _ hA hB

end Rule

end ShearBaseOfUnitInvariance

open ShearBaseOfUnitInvariance in
theorem shear_base_of_unit_invariance : ShearBaseOfUnitInvariance := by
  intro lim p _ _ W n ζ ξ κ _ _ _ hξ _ hU σ _ _ E a α γ i χ hNonzero hE hShift19
  rw [updateRow_one_eq_wittShear hNonzero]
  simpa using shear_base_of_precision_bound lim hξ hU a hNonzero i hShift19 n 0 (by omega) E χ hE


end ArithmeticCore.NumberFields.AuxiliaryEstimates.Frames2
