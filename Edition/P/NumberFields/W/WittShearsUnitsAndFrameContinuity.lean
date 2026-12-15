/- Reading edition
Establishes invariance under compatible shears and diagonal units, then reduces weighted
frame continuity to bounds for individual rows and coordinates.
-/

import P.NumberFields.F.FrameTransportAndCombinationAssembly
import P.NumberFields.W.WittFrameLawsFromTransport
import P.NumberFields.W.WittFrameTransportAndLabelSymmetry
import P.NumberFields.T.TwoCoordinateLevelCompatibility

section

open Filter
open scoped NNReal BigOperators

noncomputable section

namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.Frames2

open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.NumberFields
open AuxiliaryTheory.CoordinateModels (ControlledApprox unitAction2 GradingRep)

namespace TeichmullerShearInvariance

variable {p : ℕ} [Fact p.Prime]

open AdmissibleRowAdditionInvariance

theorem shear_zero_eq_one {σ : Type} [DecidableEq σ] (α γ : σ) :
    rowShearMatrix α γ (0 : ResidueClosureWittVectors p) = 1 := by
  ext k l
  by_cases hk : k = α
  · subst hk
    simp [rowShearMatrix, Matrix.one_apply, Pi.single_apply, eq_comm]
  · simp [rowShearMatrix, Matrix.updateRow_ne hk]

theorem shear_mul_teichmuller_diagonal {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ}
    (h : α ≠ γ) (i : ℕ)
    (t : (PrimeCoordinates.PrimeFieldClosure p)ˣ) :
    rowShearMatrix α γ ((p : ResidueClosureWittVectors p) ^ i) * Matrix.diagonal
        (Function.update 1 γ (WittVector.teichmuller p (t : PrimeCoordinates.PrimeFieldClosure p))) =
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
    (rowShearMatrix α γ ((p : ℤ) ^ i)).map (Int.cast : ℤ → ResidueClosureWittVectors p) =
        rowShearMatrix α γ ((p : ResidueClosureWittVectors p) ^ i) := by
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

theorem nondegenerate_update_add_mul {σ : Type} [Fintype σ] [DecidableEq σ] {q : ℕ} [NeZero q]
    {E : σ → SampleDomain → ZMod q}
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
  have e : (fun ω k => Function.update E α (fun ω => E α ω + c * E γ ω) k ω) = f ∘ fun ω k =>
      E k ω := by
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
  intro lim hSqrtBound hTU p _ _ W n ζ ξ κ hn hp hex hR hT σ _ _ E a α γ i t hNonzero hE hComp
  show ξ E (rowShearMatrix α γ ((p : ResidueClosureWittVectors p) ^ i * WittVector.teichmuller p t)) a = ζ E a
  have frame : ∀ c : ResidueClosureWittVectors p, IsFrame2 (rowShearMatrix α γ c) := fun c =>
    LeftInvarianceOfTransport.is_frame_of_is_unit_det2 _ (by rw [det_rowShearMatrix hNonzero]; exact isUnit_one)
  have hU := nondegenerate_update_add_mul hE hNonzero ((p : ZMod (p ^ n)) ^ i * 1)
  have sum := prime_pow_shear_apply_eq_update (p := p) hNonzero i E
  have int : ξ E (rowShearMatrix α γ ((p : ResidueClosureWittVectors p) ^ i)) a = ζ E a := by
    have hU' := (congrArg (fun Z : σ → SampleDomain → ZMod (p ^ n) => Uniform2 fun ω k => Z k ω) sum).mpr hU
    have pull := hR.pull E (rowShearMatrix α γ ((p : ℤ) ^ i)) 1 a hE hU'
        (LeftInvarianceOfTransport.is_frame_of_is_unit_det2 1 (by simp))
    have e : 1 * (rowShearMatrix α γ ((p : ℤ) ^ i)).map (Int.cast : ℤ → ResidueClosureWittVectors p) =
        rowShearMatrix α γ ((p : ResidueClosureWittVectors p) ^ i) := by
      rw [Matrix.one_mul, map_int_prime_pow_shear]
    exact (congrArg (fun M => ξ E M a) e).symm.trans <| pull.symm.trans <|
      (congrArg (fun Z => ξ Z 1 a) sum).trans <| (hR.base _ a hU).trans
          (hR.shearMatrix E a α γ i 1 hNonzero hE hComp)
  by_cases ht : t = 0
  · subst ht
    have e : rowShearMatrix α γ ((p : ResidueClosureWittVectors p) ^ i * WittVector.teichmuller p 0) = 1 := by
      rw [WittVector.teichmuller_zero, mul_zero, shear_zero_eq_one]
    exact (congrArg (fun M => ξ E M a) e).trans (hR.base E a hE)
  set u : (PrimeCoordinates.PrimeFieldClosure p)ˣ := Units.mk0 t ht
  have hTeichEq : WittVector.teichmuller p t = WittVector.teichmuller p (u : PrimeCoordinates.PrimeFieldClosure p) := rfl
  have diag : ∀ E' : σ → SampleDomain → ZMod (p ^ n), Uniform2 (fun ω k => E' k ω) →
      ξ E' (Matrix.diagonal (Function.update 1 γ (WittVector.teichmuller p (u : PrimeCoordinates.PrimeFieldClosure p))))
          a = ζ E' a := by
    intro E' hEPrime
    have h := hTU lim p W n ζ ξ κ hn hp hex hR hT E' a
        (Function.update (1 : σ → (PrimeCoordinates.PrimeFieldClosure p)ˣ) γ u) hEPrime
    have e : (Matrix.diagonal fun k => WittVector.teichmuller p
        ((Function.update (1 : σ → (PrimeCoordinates.PrimeFieldClosure p)ˣ) γ u k : (PrimeCoordinates.PrimeFieldClosure p)ˣ) :
            PrimeCoordinates.PrimeFieldClosure p)) =
        Matrix.diagonal (Function.update 1 γ (WittVector.teichmuller p (u : PrimeCoordinates.PrimeFieldClosure p))) := by
      congr 1
      funext k
      by_cases hk : k = γ
      · subst hk
        simp
      · simp [hk]
    exact (congrArg (fun M => ξ E' M a) e).symm.trans h
  have move := hSqrtBound lim p W n ζ ξ κ hn hp hex hR hT _ a
      (TeichmullerDiagonalSymmetry.isUnit_det_teichmuller_diagonal γ u) diag E _ hE
    (frame ((p : ResidueClosureWittVectors p) ^ i * WittVector.teichmuller p (u : PrimeCoordinates.PrimeFieldClosure p)))
  have e : Matrix.diagonal (Function.update 1 γ (WittVector.teichmuller p (u : PrimeCoordinates.PrimeFieldClosure p))) *
      rowShearMatrix α γ ((p : ResidueClosureWittVectors p) ^ i * WittVector.teichmuller p (u : PrimeCoordinates.PrimeFieldClosure p)) =
      scaleWittColumn γ u (rowShearMatrix α γ ((p : ResidueClosureWittVectors p) ^ i)) := by
    rw [← shear_mul_teichmuller_diagonal hNonzero i u, TeichmullerDiagonalSymmetry.mul_diagonal_eq_scaleWittColumn]
  obtain ⟨N, keep, tor⟩ := hR.torusElement E γ hE
  have h := tor (rowShearMatrix α γ ((p : ResidueClosureWittVectors p) ^ i)) a u (frame _)
  beta_reduce at h keep
  rw [int] at h
  rw [hTeichEq]
  exact move.symm.trans <| (congrArg (fun M => ξ E M a) e).trans <| TeichmullerDiagonalOfTransport.limit_eq_of_controlled_approx
      lim N (keep a) _ h

end ArithmeticCore.NumberFields.AuxiliaryEstimates.Frames2

end

end

section

open scoped NNReal
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.Frames2
open AuxiliaryTheory ArithmeticCore.NumberFields

namespace UnitRowInvarianceOfDiagonalLaws

variable {p : ℕ} [Fact p.Prime]

theorem prime_dvd_of_coeff_zero_eq_zero {x : ResidueClosureWittVectors p} (hx : x.coeff 0 = 0) : (p : ResidueClosureWittVectors p) ∣ x := by
  have hXKer : x ∈ RingHom.ker (WittVector.constantCoeff : ResidueClosureWittVectors p →+* PrimeCoordinates.PrimeFieldClosure p) := by
    rw [RingHom.mem_ker, WittVector.constantCoeff_apply, hx]
  rwa [WittVector.ker_constantCoeff, Ideal.mem_span_singleton] at hXKer

def residueUnit {u : ResidueClosureWittVectors p} (hu : IsUnit u) : (PrimeCoordinates.PrimeFieldClosure p)ˣ :=
  (hu.map (WittVector.constantCoeff : ResidueClosureWittVectors p →+* PrimeCoordinates.PrimeFieldClosure p)).unit

theorem coe_residueUnit {u : ResidueClosureWittVectors p} (hu : IsUnit u) : (residueUnit hu : PrimeCoordinates.PrimeFieldClosure p) =
    u.coeff 0 := by
  simp [residueUnit, WittVector.constantCoeff_apply]

def principalUnitPart {u : ResidueClosureWittVectors p} (hu : IsUnit u) : ResidueClosureWittVectors p :=
  WittVector.teichmuller p (((residueUnit hu)⁻¹ : (PrimeCoordinates.PrimeFieldClosure p)ˣ) : PrimeCoordinates.PrimeFieldClosure p) * u

theorem teichmuller_mul_principalUnitPart {u : ResidueClosureWittVectors p} (hu : IsUnit u) :
    WittVector.teichmuller p (residueUnit hu : PrimeCoordinates.PrimeFieldClosure p) * principalUnitPart hu = u := by
  rw [principalUnitPart, ← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul]

theorem principalUnitPart_coeff_zero {u : ResidueClosureWittVectors p} (hu : IsUnit u) : (principalUnitPart hu).coeff 0 = 1 := by
  rw [← WittVector.constantCoeff_apply, principalUnitPart, map_mul, WittVector.constantCoeff_apply,
    WittVector.teichmuller_coeff_zero, WittVector.constantCoeff_apply, ← coe_residueUnit hu,
        Units.inv_mul]

theorem p_dvd_principalUnitPart_sub_one {u : ResidueClosureWittVectors p} (hu : IsUnit u) : (p : ResidueClosureWittVectors p) ∣ principalUnitPart hu - 1 := by
  apply prime_dvd_of_coeff_zero_eq_zero
  rw [← WittVector.constantCoeff_apply, map_sub, map_one, WittVector.constantCoeff_apply,
      principalUnitPart_coeff_zero, sub_self]

theorem isUnit_principalUnitPart {u : ResidueClosureWittVectors p} (hu : IsUnit u) : IsUnit (principalUnitPart hu) :=
  ((residueUnit hu)⁻¹.isUnit.map (WittVector.teichmuller p)).mul hu

theorem isFrame_diagonal_mul_of_coeff_one {A σ : Type} [DecidableEq σ] [Fintype σ] {v : σ → ResidueClosureWittVectors p}
    (hWitness : ∀ α, (v α).coeff 0 = 1) {w : Matrix σ A (ResidueClosureWittVectors p)} (hw : IsFrame2 w) :
             IsFrame2 (Matrix.diagonal v * w) := by
  have hrows : (fun α l => ((Matrix.diagonal v * w) α l).coeff 0) = fun α l => (w α l).coeff 0 := by
    funext α l
    rw [Matrix.diagonal_mul, ← WittVector.constantCoeff_apply, map_mul,
        WittVector.constantCoeff_apply, hWitness, one_mul,
      WittVector.constantCoeff_apply]
  unfold IsFrame2
  rw [hrows]
  exact hw

end UnitRowInvarianceOfDiagonalLaws

open UnitRowInvarianceOfDiagonalLaws in
theorem diagonal_unit_invariance : UnitRowInvarianceOfDiagonalLaws := by
  intro hNLe hVectorCard hExtensionAux hAux p _ _ W n ζ ξ κ hn hp2 hex hTorsion hT A σ _ _ _ Z w a u hDataZ hw hu
  classical
  set t : σ → (PrimeCoordinates.PrimeFieldClosure p)ˣ := fun α => residueUnit (hu α)
  set v : σ → ResidueClosureWittVectors p := fun α => principalUnitPart (hu α)
  have hMapEq2 : (Matrix.of fun α l => u α * w α l) =
      Matrix.diagonal (fun α => WittVector.teichmuller p (t α : PrimeCoordinates.PrimeFieldClosure p)) *
          (Matrix.diagonal v * w) := by
    ext α l
    rw [Matrix.of_apply, Matrix.diagonal_mul, Matrix.diagonal_mul, ← mul_assoc,
        teichmuller_mul_principalUnitPart]
  have hTeichDetUnit : IsUnit (Matrix.diagonal fun α =>
      WittVector.teichmuller p (t α : PrimeCoordinates.PrimeFieldClosure p)).det := by
    rw [Matrix.det_diagonal]
    exact IsUnit.prod_univ_iff.mpr fun α => (t α).isUnit.map (WittVector.teichmuller p)
  have hVDetUnit : IsUnit (Matrix.diagonal v).det := by
    rw [Matrix.det_diagonal]
    exact IsUnit.prod_univ_iff.mpr fun α => isUnit_principalUnitPart (hu α)
  rw [hMapEq2, hVectorCard hNLe p W n ζ ξ κ hn hp2 hex hTorsion hT _ a hTeichDetUnit
      (fun E hE => hExtensionAux hNLe p W n ζ ξ κ hn hp2 hex hTorsion hT E a t hE) Z _ hDataZ
      (isFrame_diagonal_mul_of_coeff_one (fun α => principalUnitPart_coeff_zero (hu α)) hw),
    hVectorCard hNLe p W n ζ ξ κ hn hp2 hex hTorsion hT _ a hVDetUnit
      (fun E hE => hAux hNLe p W n ζ ξ κ hn hp2 hex hTorsion hT E a v hE fun α =>
          p_dvd_principalUnitPart_sub_one (hu α)) Z w hDataZ hw]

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

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : PrimeCoordinates.ResidueClosureModel p} {n : ℕ}

def rowMatrix {A : Type} (r : A → ResidueClosureWittVectors p) : Matrix Unit A (ResidueClosureWittVectors p) := Matrix.of fun _ => r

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

def FrameDistanceOfSingleRow : Prop := ForAllAdmissibleFrameData fun ζ ξ κ => WittFrameCombinationLaws ζ ξ κ → ∀ l, SingleRowDistanceBound ξ l →
    frameContinuityBound ξ l

def AuxiliaryWittRowDistanceBound : Prop := FiltrationApproximationLaws → ForAllAdmissibleFrameData fun {p} _ _ _ {n} ζ ξ κ => WittFrameCombinationLaws ζ ξ κ →
  ∀ κ₁ l, PrimePowerCombinationLaws ζ κ κ₁ l → ∀ {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (Z Z' : A → SampleDomain → ZMod (p ^ n)) (V : B → SampleDomain → ZMod (p ^ n)),
    Uniform2 (fun ω α => Sum.elim Z V α ω) → Uniform2 (fun ω α => Sum.elim Z' V α ω) →
    (∀ b, ∃ N, ColumnTorusCompatibility ζ ξ (Sum.elim Z V) (.inr b) N ∧
        ColumnTorusCompatibility ζ ξ (Sum.elim Z' V) (.inr b) N) →
    ∀ (b : B) (k : A) (c : ℕ) (t : PrimeCoordinates.PrimeFieldClosure p) (j : Fin n),
      dist (ξ (Sum.elim Z V) (teichmullerPairRow b k c t) (Pi.single ((), j) 1))
        (ξ (Sum.elim Z' V) (teichmullerPairRow b k c t) (Pi.single ((), j) 1)) ≤
            4 * l * √(PrimeCoordinates.H fun ω => Z k ω - Z' k ω)

end ArithmeticCore.NumberFields.AuxiliaryEstimates.Frames2

end

end

noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.Frames2
open AuxiliaryTheory.EffectiveMixedShimuraModelForm ArithmeticCore.NumberFields

def SingleRowBoundOfAveraging : Prop := FiltrationApproximationLaws → teichmullerExpansionModPow → ExpandedFrameAveraging → AuxiliaryWittRowDistanceBound →
  ForAllAdmissibleFrameData fun ζ ξ κ => WittFrameCombinationLaws ζ ξ κ → ∀ κ₁ l, PrimePowerCombinationLaws ζ κ κ₁ l → SingleRowDistanceBound ξ l

end ArithmeticCore.NumberFields.AuxiliaryEstimates.Frames2

end

noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.Frames2
open ArithmeticCore.NumberFields

theorem frame_continuity_of_row_estimates (digits : teichmullerExpansionModPow) (limStep : ExpandedFrameAveraging) (leaf : AuxiliaryWittRowDistanceBound)
    (rowMatrix : SingleRowBoundOfAveraging) (reduce : FrameDistanceOfSingleRow) : FrameContinuityOfCombinationLaws := by
  intro lim p _ _ W n ζ ξ κ hn hp ex rule fr κ₁ l hz
  exact reduce p W n ζ ξ κ hn hp ex rule fr l
    (rowMatrix lim digits limStep leaf p W n ζ ξ κ hn hp ex rule fr κ₁ l hz)

end ArithmeticCore.NumberFields.AuxiliaryEstimates.Frames2

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.Frames2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.NumberFields
open AuxiliaryTheory.CoordinateModels (MatchedGenerated ControlledApprox mapFilt)

namespace FrameDistanceOfSingleRow

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : PrimeCoordinates.ResidueClosureModel p} {n : ℕ} {ζ : PrimePowerCombination W n}
  {ξ : WittFrameCombination W n} {κ : ℝ}

theorem dist_single_weight_le (rule : WittFrameCombinationLaws ζ ξ κ) {l : ℝ≥0} (one : SingleRowDistanceBound ξ l) {A σ : Type}
    [Fintype A]
    [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z Z' : A → SampleDomain → ZMod (p ^ n))
        (w : Matrix σ A (ResidueClosureWittVectors p))
    (hDataZ : Uniform2 fun ω α => Z α ω) (hZ' : Uniform2 fun ω α => Z' α ω) (hw : IsFrame2 w) (x : σ × Fin n) :
    dist (ξ Z w (Pi.single x 1)) (ξ Z' w (Pi.single x 1)) ≤
      4 * (l * n) * ∑ α, √(PrimeCoordinates.H fun ω => Z α ω - Z' α ω) := by
  let i : Unit ↪ σ := ⟨fun _ => x.1, fun _ _ _ => rfl⟩
  have hSingleOff : ∀ q : σ × Fin n, q.1 ∉ Set.range i → (Pi.single x 1 : σ × Fin n → ℝ≥0) q = 0 := by
    intro q hq
    have hNonzero : q ≠ x := fun h => hq ⟨(), (congrArg Prod.fst h).symm⟩
    exact Pi.single_eq_of_ne hNonzero 1
  have restrict : (fun q : Unit × Fin n => (Pi.single x 1 : σ × Fin n → ℝ≥0) (i q.1, q.2)) =
      Pi.single ((), x.2) 1 := by
    funext q
    obtain ⟨⟨⟩, j⟩ := q
    show (Pi.single x 1 : σ × Fin n → ℝ≥0) (x.1, j) =
        (Pi.single ((), x.2) 1 : Unit × Fin n → ℝ≥0) ((), j)
    rw [Pi.single_apply, Pi.single_apply]
    exact if_congr (by simp [Prod.ext_iff]) rfl rfl
  have frame : IsFrame2 (w.submatrix i id) := hw.comp i i.injective
  rw [rule.sub Z w i _ hDataZ hw hSingleOff, rule.sub Z' w i _ hZ' hw hSingleOff, restrict]
  exact one Z Z' _ x.2 hDataZ hZ' frame

theorem combination_zero_eq_zero_smul (rule : WittFrameCombinationLaws ζ ξ κ) {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ]
    (Y : A → SampleDomain → ZMod (p ^ n)) (w : Matrix σ A (ResidueClosureWittVectors p)) (hY : Uniform2 fun ω α => Y α ω)
    (hw : IsFrame2 w) :
    ξ Y w 0 = (0 : ℝ≥0) • ξ Y w 0 := by
  have h := rule.smul Y w (0 : ℝ≥0) (0 : σ × Fin n → ℝ≥0) hY hw
  rwa [_root_.smul_zero] at h

theorem dist_le2 (rule : WittFrameCombinationLaws ζ ξ κ) {l : ℝ≥0} (one : SingleRowDistanceBound ξ l) {A σ : Type}
    [Fintype A]
    [DecidableEq A] [Fintype σ] (Z Z' : A → SampleDomain → ZMod (p ^ n)) (w : Matrix σ A (ResidueClosureWittVectors p))
        (a : σ × Fin n → ℝ≥0)
    (hDataZ : Uniform2 fun ω α => Z α ω) (hZ' : Uniform2 fun ω α => Z' α ω) (hw : IsFrame2 w) :
    dist (ξ Z w a) (ξ Z' w a) ≤ 4 * (l * n * ∑ x, (a x : ℝ)) * ∑ α,
        √(PrimeCoordinates.H fun ω => Z α ω - Z' α ω) := by
  classical
  set S := ∑ α, √(PrimeCoordinates.H fun ω => Z α ω - Z' α ω)
  have key : ∀ s : Finset (σ × Fin n), dist (ξ Z w fun q => if q ∈ s then a q else 0)
      (ξ Z' w fun q => if q ∈ s then a q else 0) ≤ 4 * (l * n * ∑ x ∈ s, (a x : ℝ)) * S := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have e : (fun q : σ × Fin n => if q ∈ (∅ : Finset (σ × Fin n)) then a q else 0) = 0 := by
        funext q
        simp
      rw [e, combination_zero_eq_zero_smul rule Z w hDataZ hw, combination_zero_eq_zero_smul rule Z' w hZ' hw, MetricCone.dist_smul_smul]
      simp
    | insert x s hx ih =>
      have e : (fun q => if q ∈ insert x s then a q else 0) =
          a x • (Pi.single x 1 : σ × Fin n → ℝ≥0) + fun q => if q ∈ s then a q else 0 := by
        funext q
        by_cases h : q = x
        · subst h
          simp [hx]
        · simp [h]
      rw [e, rule.add Z w _ _ hDataZ hw, rule.add Z' w _ _ hZ' hw, rule.smul Z w _ _ hDataZ hw,
          rule.smul Z' w _ _ hZ' hw,
        Finset.sum_insert hx]
      refine (MetricCone.dist_box_eq_of_compatible _ _ _ _).trans ?_
      rw [MetricCone.dist_smul_smul]
      have h2 : (a x : ℝ) * dist (ξ Z w (Pi.single x 1)) (ξ Z' w (Pi.single x 1)) ≤
          a x * (4 * (l * n) * S) :=
        mul_le_mul_of_nonneg_left (dist_single_weight_le rule one Z Z' w hDataZ hZ' hw x) (a x).2
      nlinarith [h2, ih]
  have e : (fun q => if q ∈ (Finset.univ : Finset (σ × Fin n)) then a q else 0) = a := by
    funext q
    simp
  simpa [e] using key Finset.univ

end FrameDistanceOfSingleRow

theorem frame_distance_of_single_row : FrameDistanceOfSingleRow := by
  intro p _ _ W n ζ ξ κ _ _ _ _ rule l one A σ _ _ _ Z Z' w a hDataZ hZ' hw
  exact FrameDistanceOfSingleRow.dist_le2 rule one Z Z' w a hDataZ hZ' hw

end ArithmeticCore.NumberFields.AuxiliaryEstimates.Frames2

end

end
