/- Reading edition
Reduces auxiliary Witt rows to integral rows using Teichmüller scaling and
valuation-preserving isometries to bound distances by the square root of a coordinate
difference entropy.
-/

import P.NumberFields.W.WittFrameTransportAndLabelSymmetry
import P.NumberFields.W.WittFrameCompletionAndFiltrationLimits
import P.Auxiliary.S.ShearUpdatesAndCombinationInvariance
import P.NumberFields.W.WittShearsUnitsAndFrameContinuity
import P.NumberFields.F.FrameTransportAndCombinationAssembly

section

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

theorem wittShear_mul_wittShear [Fintype σ] {α γ : σ} (hNonzero : α ≠ γ) (x y : ResidueClosureWittVectors p) :
    wittShear2 α γ x * wittShear2 α γ y =
    wittShear2 α γ (x + y) := by
  simp only [wittShear2, add_mul, mul_add, one_mul, mul_one,
      Matrix.single_mul_single_of_ne _ _ _ _ hNonzero.symm, add_zero,
    Matrix.single_add]
  abel

theorem isUnit_wittShear [Fintype σ] {α γ : σ} (hNonzero : α ≠ γ) (y : ResidueClosureWittVectors p) : IsUnit (wittShear2 α γ y) :=
  IsUnit.of_mul_eq_one (wittShear2 α γ (-y)) (by
      rw [wittShear_mul_wittShear hNonzero, add_neg_cancel, wittShear2, Matrix.single_zero, add_zero])

theorem isFrame_of_isUnit [Fintype σ] {w : Matrix σ σ (ResidueClosureWittVectors p)} (h : IsUnit w) : IsFrame2 w := by
  have h' := h.map (WittVector.constantCoeff (p := p) (R := PrimeCoordinates.PrimeFieldClosure p)).mapMatrix
  have := Matrix.linearIndependent_rows_of_isUnit h'
  unfold IsFrame2
  convert this using 1
  funext a l
  simp [Matrix.row, WittVector.constantCoeff_apply]

theorem updateRow_one_eq_wittShear {α γ : σ} (hNonzero : α ≠ γ) (y : ResidueClosureWittVectors p) :
    (1 : Matrix σ σ (ResidueClosureWittVectors p)).updateRow α
        (Pi.single α (1 : ResidueClosureWittVectors p) + y • (Pi.single γ (1 : ResidueClosureWittVectors p) : σ →
            ResidueClosureWittVectors p)) =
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
  simp only [integerShear, wittShear2, Matrix.map_apply, Matrix.add_apply, Matrix.one_apply,
      Matrix.single_apply]
  split_ifs <;> simp

omit [Fact p.Prime] in
theorem integerShear_pow_action [Fintype σ] {n : ℕ} (E : σ → SampleDomain → ZMod (p ^ n)) {α γ : σ} (hNonzero : α ≠ γ)
    (c : ℕ) :
    (fun β ω => ∑ δ, ((integerShear α γ ((p : ℤ) ^ c)) β δ : ZMod (p ^ n)) * E δ ω) =
      Function.update E α (fun ω => E α ω + (p : ZMod (p ^ n)) ^ c * 1 * E γ ω) := by
  funext β ω
  by_cases hβ : β = α
  · subst hβ
    simp [integerShear, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, add_mul,
        Finset.sum_add_distrib]
  · simp [integerShear, hβ, Ne.symm hβ, Matrix.add_apply, Matrix.one_apply]

theorem tailWeight_antitone {n : ℕ} (b : Fin n → ℝ≥0) {l l' : ℕ} (h : l ≤ l') : level2 b l' ≤ level2 b l := by
  unfold level2
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs with h1 h2 <;> first | exact le_rfl | positivity | omega

def scaleRow (γ : σ) (s : ResidueClosureWittVectors p) (w : Matrix σ σ (ResidueClosureWittVectors p)) :
    Matrix σ σ (ResidueClosureWittVectors p) :=
  Matrix.of fun r c => (if r = γ then s else 1) * w r c

theorem isUnit_radialRowFactor [Fintype σ] (γ : σ) {s : ResidueClosureWittVectors p} (hs : IsUnit s) {w :
    Matrix σ σ (ResidueClosureWittVectors p)}
    (hw : IsUnit w) :
    IsUnit (scaleRow γ s w) := by
  have e : scaleRow γ s w = Matrix.diagonal (fun r => if r = γ then s else 1) * w := by
    refine Matrix.ext fun r c => ?_
    simp [scaleRow, Matrix.diagonal_mul]
  rw [e]
  refine IsUnit.mul ((Matrix.isUnit_diagonal).2 (Pi.isUnit_iff.2 fun r => ?_)) hw
  split_ifs
  · exact hs
  · exact isUnit_one

theorem scale_column_inverse_row_wittShear {α γ : σ} (hNonzero : α ≠ γ) (t : (PrimeCoordinates.PrimeFieldClosure p)ˣ)
    (z : ResidueClosureWittVectors p) :
    scaleWittColumn γ t (scaleRow γ (WittVector.teichmuller p
        ((t⁻¹ : (PrimeCoordinates.PrimeFieldClosure p)ˣ) : PrimeCoordinates.PrimeFieldClosure p)) (wittShear2 α γ z)) =
      wittShear2 α γ (z * WittVector.teichmuller p (t : PrimeCoordinates.PrimeFieldClosure p)) := by
  have ht : WittVector.teichmuller p (t : PrimeCoordinates.PrimeFieldClosure p) * WittVector.teichmuller p
      ((t⁻¹ : (PrimeCoordinates.PrimeFieldClosure p)ˣ) : PrimeCoordinates.PrimeFieldClosure p) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  simp only [Units.val_inv_eq_inv_val] at ht
  refine Matrix.ext fun r c => ?_
  by_cases hc : c = γ
  · subst hc
    by_cases hr : r = c
    · subst hr
      simp only [scaleWittColumn, scaleRow, wittShear2, Matrix.of_apply, Matrix.add_apply,
          Matrix.single_apply, ite_true, hNonzero,
        false_and, ite_false, add_zero, Matrix.one_apply_eq, mul_one, Units.val_inv_eq_inv_val]
      exact ht
    · by_cases hREq6 : r = α
      · subst hREq6; simp [scaleWittColumn, scaleRow, wittShear2, Matrix.single_apply, hr, mul_comm]
      · simp [scaleWittColumn, scaleRow, wittShear2, Matrix.single_apply, hr, Ne.symm hREq6,
            Matrix.one_apply_ne hr]
  · by_cases hr : r = γ
    · subst hr; simp [scaleWittColumn, scaleRow, wittShear2, Matrix.single_apply, hc, Ne.symm hc,
          Matrix.one_apply_ne (Ne.symm hc)]
    · simp [scaleWittColumn, scaleRow, wittShear2, Matrix.single_apply, hc, Ne.symm hc, hr]

theorem scale_column_one_eq_row_scale (γ : σ) (t : (PrimeCoordinates.PrimeFieldClosure p)ˣ) :
    scaleWittColumn γ t (1 : Matrix σ σ (ResidueClosureWittVectors p)) =
        scaleRow γ (WittVector.teichmuller p (t : PrimeCoordinates.PrimeFieldClosure p)) 1 := by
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

theorem combination_scale_unit_row (hU : FrameUnitRowInvariance ξ) (E : σ → SampleDomain → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0) (γ : σ)
    {s : ResidueClosureWittVectors p}
    (hs : IsUnit s) {w : Matrix σ σ (ResidueClosureWittVectors p)} (hE : Uniform2 fun ω β => E β ω) (hw : IsUnit w) :
    ξ E (scaleRow γ s w) a = ξ E w a :=
  hU E w a (fun r => if r = γ then s else 1) hE (isFrame_of_isUnit hw) fun r => by
    split_ifs
    · exact hs
    · exact isUnit_one

theorem shear_base_of_precision_bound (lim : FiltrationApproximationLaws) (hξ : WittFrameBaseLaws ζ ξ) (hU :
    FrameUnitRowInvariance ξ) (a : σ × Fin n → ℝ≥0)
    {α γ : σ}
    (hNonzero : α ≠ γ) (i : ℕ) (hComp2 : ∀ m, level2 (fun j => a (α, j)) (m + i) ≤ level2 (fun j => a (γ, j)) m)
    (k : ℕ) :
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
    set s : ResidueClosureWittVectors p := WittVector.teichmuller p ((u⁻¹ : (PrimeCoordinates.PrimeFieldClosure p)ˣ) :
        PrimeCoordinates.PrimeFieldClosure p)
    have hTeichmullerMulEqOne : WittVector.teichmuller p (u : PrimeCoordinates.PrimeFieldClosure p) * s = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    have hs : IsUnit s := IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact hTeichmullerMulEqOne)
    set z : ResidueClosureWittVectors p := (p : ResidueClosureWittVectors p) ^ (i + j) + (p :
        ResidueClosureWittVectors p) ^ (i + (j + 1)) * (χ' * s)
    have hz : z * WittVector.teichmuller p (u : PrimeCoordinates.PrimeFieldClosure p) =
        (p : ResidueClosureWittVectors p) ^ (i + j) * χ := by
      rw [hχ]
      have hts' := hTeichmullerMulEqOne
      simp only [u, Units.val_mk0] at hts'
      simp only [z, u, Units.val_mk0]
      linear_combination ((p : ResidueClosureWittVectors p) ^ (i + (j + 1)) * χ') * hts'
    have hF := integerShear_pow_action (p := p) E hNonzero (i + j)
    have hEPrime : Uniform2 fun ω β => ∑ δ, ((integerShear α γ ((p : ℤ) ^ (i + j))) β δ : ZMod (p ^ n)) * E
        δ ω := by
      have hF' : ∀ β ω, ∑ δ, ((integerShear α γ ((p : ℤ) ^ (i + j))) β δ : ZMod (p ^ n)) * E δ ω =
          Function.update E α (fun ω => E α ω + (p : ZMod (p ^ n)) ^ (i + j) * 1 * E γ ω) β ω :=
              fun β ω =>
        congrFun (congrFun hF β) ω
      simp only [hF']
      convert ElementaryShear.nondegenerate_update_unimodular hE hNonzero isUnit_one ((p : ZMod (p ^ n)) ^ (i + j) * 1) using 3
      simp [Function.update_apply]
    have hShiftedAlphaLeGamma : ∀ m, level2 (fun l => a (α, l)) (m + (i + j)) ≤ level2 (fun l => a (γ, l)) m := fun m =>
      (tailWeight_antitone _ (by omega)).trans (hComp2 m)
    have hmid : ξ E (wittShear2 α γ z) a = ζ E a := by
      have e : wittShear2 α γ z = wittShear2 α γ ((p : ResidueClosureWittVectors p) ^ (i + (j + 1)) * (χ' * s)) *
          (integerShear α γ ((p : ℤ) ^ (i + j))).map (Int.cast : ℤ → ResidueClosureWittVectors p) := by
        have hz' : (p : ResidueClosureWittVectors p) ^ (i + (j + 1)) * (χ' * s) +
            (((p : ℤ) ^ (i + j) : ℤ) : ResidueClosureWittVectors p) = z := by
          simp only [z]; push_cast; ring
        rw [map_integerShear, wittShear_mul_wittShear hNonzero, hz']
      rw [e, ← hξ.pull E _ _ a hE hEPrime (isFrame_of_isUnit (isUnit_wittShear hNonzero _)),
        ih (j + 1) (by omega) _ (χ' * s) hEPrime, hF, hξ.shearMatrix E a α γ (i + j) 1 hNonzero hE hShiftedAlphaLeGamma]
    obtain ⟨N, -, hN⟩ := hξ.torusElement E γ hE
    have hA := hN (scaleRow γ s (wittShear2 α γ z)) a u
        (isFrame_of_isUnit (isUnit_radialRowFactor γ hs (isUnit_wittShear hNonzero z)))
    beta_reduce at hA
    rw [scale_column_inverse_row_wittShear hNonzero, hz, combination_scale_unit_row hU E a γ hs hE (isUnit_wittShear hNonzero z),
        hmid] at hA
    have hB := hN (1 : Matrix σ σ (ResidueClosureWittVectors p)) a u (isFrame_of_isUnit isUnit_one)
    beta_reduce at hB
    rw [scale_column_one_eq_row_scale, combination_scale_unit_row hU E a γ (IsUnit.of_mul_eq_one _ hTeichmullerMulEqOne) hE isUnit_one,
      hξ.base E a hE] at hB
    exact (lim p W.M _).2.1 _ _ hA hB

end Rule

end ShearBaseOfUnitInvariance

open ShearBaseOfUnitInvariance in
theorem shear_base_of_unit_invariance : ShearBaseOfUnitInvariance := by
  intro lim p _ _ W n ζ ξ κ _ _ _ hξ _ hU σ _ _ E a α γ i χ hNonzero hE hComp2
  rw [updateRow_one_eq_wittShear hNonzero]
  simpa using shear_base_of_precision_bound lim hξ hU a hNonzero i hComp2 n 0 (by omega) E χ hE

end ArithmeticCore.NumberFields.AuxiliaryEstimates.Frames2

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.Frames2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.NumberFields
open AuxiliaryTheory.CoordinateModels (MatchedGenerated ControlledApprox mapFilt)

namespace AuxiliaryWittRowDistanceBound

variable {p : ℕ} [Fact p.Prime]

theorem dist_valPreservingAut_smul {L : Type*} [CompleteValuedLattice L] (e :
    AuxiliaryTheory.CoordinateModels.ValPreservingAut L) (x y : Filtration2 L) :
    dist (e • x) (e • y) = dist x y :=
  Filtration2.dist_map_eq_of_inner_eq _ _ _ (AuxiliaryTheory.CoordinateModels.ValPreservingAut.inner_smul_smul e x y)

def integerPairRow {A B : Type} [DecidableEq A] [DecidableEq B] (b : B) (l : A) (d : ℤ) :
    Matrix Unit (A ⊕ B) ℤ :=
  Matrix.of fun _ x => (Pi.single (Sum.inr b) 1 : A ⊕ B → ℤ) x + d *
      (Pi.single (Sum.inl l) 1 : A ⊕ B → ℤ) x

theorem integralBlockRow_eval {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] {q : ℕ}
    (b : B) (l : A) (d : ℤ)
    (Y : A ⊕ B → ZMod q) (u : Unit) :
    ∑ x, ((integerPairRow b l d u x : ℤ) : ZMod q) * Y x = Y (Sum.inr b) + d * Y (Sum.inl l) := by
  simp [integerPairRow, add_mul, Finset.sum_add_distrib, Pi.single_apply]

theorem nondegenerate_integral_block_sum {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] {q : ℕ}
    [NeZero q]
    {Y : A ⊕ B → SampleDomain → ZMod q} (hY : Uniform2 fun ω α => Y α ω) (b : B) (l : A) (d : ℤ) :
    Uniform2 fun ω => Y (Sum.inr b) ω + d * Y (Sum.inl l) ω := by
  let f : (A ⊕ B → ZMod q) →+ ZMod q :=
    { toFun := fun g => g (Sum.inr b) + d * g (Sum.inl l), map_zero' := by simp,
      map_add' := fun _ _ => by simp only [Pi.add_apply]; ring }
  have hf : Function.Surjective f := fun x => ⟨Pi.single (Sum.inr b) x, by simp [f]⟩
  exact hY.comp (PrimeCoordinates.uniform_fibers_surjective_add_hom f hf)

theorem nondegenerate_unit_family {q : ℕ} [NeZero q] {E : SampleDomain → ZMod q} (hE : Uniform2 E) : Uniform2 fun ω (_ : Unit) =>
    E ω := by
  let f : ZMod q →+ (Unit → ZMod q) :=
    { toFun := fun x _ => x, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := fun g => ⟨g (), funext fun _ => rfl⟩
  exact hE.comp (PrimeCoordinates.uniform_fibers_surjective_add_hom f hf)

theorem is_frame_single_row_of_coeff_zero_ne_zero {C : Type} (w : Matrix Unit C (ResidueClosureWittVectors p))
    (x : C) (h : (w () x).coeff 0 ≠ 0) :
    IsFrame2 w := by
  refine linearIndependent_unique_iff.2 fun e => h ?_
  exact congrFun e x

theorem combination_integralBlockRow {W : PrimeCoordinates.ResidueClosureModel p} [NeZero p] {n : ℕ} {ζ : PrimePowerCombination W n}
    {ξ : WittFrameCombination W n} {κ : ℝ}
    (rule : WittFrameCombinationLaws ζ ξ κ) {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {Y : A ⊕ B → SampleDomain → ZMod (p ^ n)} (hY : Uniform2 fun ω α => Y α ω) (b : B) (l : A) (d : ℤ)
    (a : Unit × Fin n → ℝ≥0) :
    ξ Y ((integerPairRow b l d).map (Int.cast : ℤ → ResidueClosureWittVectors p)) a =
      ζ (fun _ : Unit => fun ω => Y (Sum.inr b) ω + d * Y (Sum.inl l) ω) a := by
  have hU := nondegenerate_unit_family (nondegenerate_integral_block_sum hY b l d)
  have e : (fun (u : Unit) ω => ∑ x, ((integerPairRow b l d u x : ℤ) : ZMod (p ^ n)) * Y x ω) =
      fun _ ω => Y (Sum.inr b) ω + d * Y (Sum.inl l) ω :=
    funext fun u => funext fun ω => integralBlockRow_eval b l d (fun x => Y x ω) u
  have pull := rule.pull Y (integerPairRow b l d) (1 : Matrix Unit Unit (ResidueClosureWittVectors p)) a hY
    (by simpa only [integralBlockRow_eval] using hU)
    (is_frame_single_row_of_coeff_zero_ne_zero _ () (by simp))
  rw [e, Matrix.one_mul, rule.base _ a hU] at pull
  exact pull.symm

theorem entropy_affine_diff_le {q : ℕ} {U X X' : SampleDomain → ZMod q} (hX : PrimeCoordinates.Loc X) (hX' : PrimeCoordinates.Loc X')
    (d : ℤ) :
    PrimeCoordinates.H (fun ω => (U ω + d * X ω) - (U ω + d * X' ω)) ≤ PrimeCoordinates.H fun ω =>
        X ω - X' ω := by
  have e : (fun ω => (U ω + d * X ω) - (U ω + d * X' ω)) = fun ω => (d : ZMod q) * (X ω - X' ω) :=
    funext fun ω => by ring
  rw [e]
  exact PrimeCoordinates.entropy_le_of_measurable ((hX.pair2 hX').of_determined fun ω ω' h => congrArg (fun x => x.1 - x.2) h)
    fun ω ω' h => congrArg (fun x => (d : ZMod q) * x) h

theorem dist_integralBlockRow_le {W : PrimeCoordinates.ResidueClosureModel p} [NeZero p] {n : ℕ} {ζ : PrimePowerCombination W n}
    {ξ : WittFrameCombination W n} {κ κ₁ : ℝ}
    {l : ℝ≥0} (rule : WittFrameCombinationLaws ζ ξ κ) (hz : PrimePowerCombinationLaws ζ κ κ₁ l) {A B : Type} [Fintype A]
        [DecidableEq A] [Fintype B]
    [DecidableEq B] {Z Z' : A → SampleDomain → ZMod (p ^ n)} {V : B → SampleDomain → ZMod (p ^ n)}
    (hY : Uniform2 fun ω α => Sum.elim Z V α ω) (hY' : Uniform2 fun ω α => Sum.elim Z' V α ω) (b : B)
    (k : A) (d : ℤ)
    (j : Fin n) :
    dist (ξ (Sum.elim Z V) ((integerPairRow b k d).map (Int.cast : ℤ → ResidueClosureWittVectors p)) (Pi.single ((), j) 1))
        (ξ (Sum.elim Z' V) ((integerPairRow b k d).map (Int.cast : ℤ → ResidueClosureWittVectors p)) (Pi.single ((), j) 1)) ≤
      4 * l * √(PrimeCoordinates.H fun ω => Z k ω - Z' k ω) := by
  rw [combination_integralBlockRow rule hY, combination_integralBlockRow rule hY']
  refine (hz.mod _ _ _ (nondegenerate_integral_block_sum hY b k d) (nondegenerate_integral_block_sum hY' b k d)).trans ?_
  have hLocal : PrimeCoordinates.Loc fun ω => Z k ω := hY.1.of_determined fun ω ω' e => congrFun e (Sum.inl k)
  have hZ' : PrimeCoordinates.Loc fun ω => Z' k ω := hY'.1.of_determined fun ω ω' e => congrFun e (Sum.inl k)
  have hH := entropy_affine_diff_le (U := V b) hLocal hZ' d
  have hs : ∑ i, (Pi.single ((), j) 1 : Unit × Fin n → ℝ≥0) ((), i) = 1 := by simp [Pi.single_apply]
  simp only [Sum.elim_inr, Sum.elim_inl, hs, NNReal.coe_one, mul_one]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hH) (by positivity)

theorem auxiliaryWittRow_zero {A B : Type} [DecidableEq A] [DecidableEq B] (b : B) (k : A) (c : ℕ) :
    teichmullerPairRow b k c (0 : PrimeCoordinates.PrimeFieldClosure p) = (integerPairRow b k 0).map (Int.cast : ℤ →
        ResidueClosureWittVectors p) := by
  ext u x
  rcases x with x | x <;> simp [teichmullerPairRow, integerPairRow, Pi.single_apply]

theorem scale_auxiliaryWittRow_eq_smul {A B : Type} [DecidableEq A] [DecidableEq B] (b : B) (k : A) (c : ℕ)
    (t : (PrimeCoordinates.PrimeFieldClosure p)ˣ) :
    scaleWittColumn (Sum.inr b) t (teichmullerPairRow b k c (t : PrimeCoordinates.PrimeFieldClosure p)) = Matrix.of fun u x =>
      WittVector.teichmuller p (t : PrimeCoordinates.PrimeFieldClosure p) * (integerPairRow b k ((p : ℤ) ^ c)).map
          (Int.cast : ℤ → ResidueClosureWittVectors p) u x := by
  ext u x
  rcases x with x | x <;> simp [teichmullerPairRow, integerPairRow, scaleWittColumn, Pi.single_apply] <;> split_ifs <;>
      simp [mul_comm]

end AuxiliaryWittRowDistanceBound

open AuxiliaryWittRowDistanceBound TeichmullerDiagonalSymmetry in
theorem auxiliary_witt_row_distance_bound : AuxiliaryWittRowDistanceBound := by
  intro hRule p _ _ W n ζ ξ κ _ _ _ _ rule κ₁ l hz A B _ _ _ _ Z Z' V hY hY' hMeasurable b k c t j
  by_cases ht : t = 0
  · subst ht
    rw [auxiliaryWittRow_zero]
    exact dist_integralBlockRow_le rule hz hY hY' b k 0 j
  set tUnit : (PrimeCoordinates.PrimeFieldClosure p)ˣ := Units.mk0 t ht
  set r := (integerPairRow b k ((p : ℤ) ^ c)).map (Int.cast : ℤ → ResidueClosureWittVectors p)
  set a : Unit × Fin n → ℝ≥0 := Pi.single ((), j) 1
  obtain ⟨N, hN, hN'⟩ := hMeasurable b
  have hIntR : IsFrame2 (teichmullerPairRow b k c t) := is_frame_single_row_of_coeff_zero_ne_zero _ (Sum.inr b)
      (by simp [teichmullerPairRow])
  have hIntRPrime : IsFrame2 r := is_frame_single_row_of_coeff_zero_ne_zero _ (Sum.inr b) (by simp [r, integerPairRow])
  have hu : ∀ _ : Unit, IsUnit (WittVector.teichmuller p t) :=
      fun _ => tUnit.isUnit.map (WittVector.teichmuller p)
  have scale : ∀ {Y : A ⊕ B → SampleDomain → ZMod (p ^ n)}, (Uniform2 fun ω α => Y α ω) →
      ξ Y (scaleWittColumn (Sum.inr b) tUnit (teichmullerPairRow b k c t)) a = ξ Y r a := fun hY => by
    rw [show t = (tUnit : PrimeCoordinates.PrimeFieldClosure p) from rfl, scale_auxiliaryWittRow_eq_smul]
    exact rule.unit _ _ _ _ hY hIntRPrime hu
  set T := fun D => AuxiliaryTheory.CoordinateModels.unitAction2 (N.tor p D (inverseFrobeniusUnit D tUnit))
  have hIndep : ∀ {Y : A ⊕ B → SampleDomain → ZMod (p ^ n)}, (Uniform2 fun ω α => Y α ω) →
      ColumnTorusCompatibility ζ ξ Y (Sum.inr b) N →
        ∃ e : ℝ, ∀ᶠ D in atTop, ControlledApprox (T D • ξ Y (teichmullerPairRow b k c t) a) (ξ Y r a) (e / (p : ℝ) ^ D) :=
    fun hY hN => by
      rw [← scale hY]
      exact hN.2 (teichmullerPairRow b k c t) a tUnit hIntR
  obtain ⟨c₁, h₁⟩ := hIndep hY hN
  obtain ⟨c₂, h₂⟩ := hIndep hY' hN'
  have hDistLe : ∀ (y y' : W.M.F) (e : ℝ), 0 ≤ e → ControlledApprox y y' e → dist y y' ≤ e :=
    fun y y' e he h => (hRule p W.M fun _ => y).2.2 y y' e W.mass he h
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨D, hDBound, hNondeg3, hDNonneg3, hDConditions⟩ := (h₁.and
      (h₂.and ((eventually_div_prime_pow_le (p := p) c₁ (half_pos hε)).and
    (eventually_div_prime_pow_le (p := p) c₂ (half_pos hε))))).exists
  have d₁ := hDistLe _ _ _ (half_pos hε).le (hDBound.mono hDNonneg3)
  have d₂ := hDistLe _ _ _ (half_pos hε).le (hNondeg3.mono hDConditions)
  have bound := dist_integralBlockRow_le rule hz hY hY' b k ((p : ℤ) ^ c) j
  rw [← dist_valPreservingAut_smul (T D)]
  rw [dist_comm] at d₂
  linarith [dist_triangle4 (T D • ξ (Sum.elim Z V) (teichmullerPairRow b k c t) a) (ξ (Sum.elim Z V) r a)
      (ξ (Sum.elim Z' V) r a)
    (T D • ξ (Sum.elim Z' V) (teichmullerPairRow b k c t) a)]

end ArithmeticCore.NumberFields.AuxiliaryEstimates.Frames2

end

end
