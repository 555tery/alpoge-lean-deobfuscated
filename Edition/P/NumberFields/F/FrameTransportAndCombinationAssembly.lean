/- Reading edition
Establishes label symmetry for Teichmüller column scalings, derives frame transport from
determinant-one symmetries, and assembles the transport reductions for frame combination
laws.
-/

import P.NumberFields.W.WittFrameTransportAndLabelSymmetry

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.Frames2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.NumberFields
open AuxiliaryTheory.CoordinateModels (MatchedGenerated ControlledApprox mapFilt)

namespace TeichmullerDiagonalSymmetry

variable {p : ℕ} [Fact p.Prime]

theorem isUnit_det_teichmuller_diagonal {B : Type} [Fintype B] [DecidableEq B] (l : B) (t : (PrimeCoordinates.PrimeFieldClosure p)ˣ) :
    IsUnit (Matrix.diagonal (Function.update 1 l
        (WittVector.teichmuller p (t : PrimeCoordinates.PrimeFieldClosure p)))).det := by
  rw [Matrix.det_diagonal]
  refine Finset.prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one fun k _ => ?_
  rcases eq_or_ne k l with rfl | hk
  · rw [Function.update_self]
    exact t.isUnit.map (WittVector.teichmuller p)
  · rw [Function.update_of_ne hk]
    exact isUnit_one

theorem mul_diagonal_eq_scaleWittColumn {A σ : Type} [Fintype A] [DecidableEq A] (l : A)
    (t : (PrimeCoordinates.PrimeFieldClosure p)ˣ)
    (w : Matrix σ A (ResidueClosureWittVectors p)) :
    w * Matrix.diagonal (Function.update 1 l (WittVector.teichmuller p (t : PrimeCoordinates.PrimeFieldClosure p))) =
        scaleWittColumn l t w := by
  ext α k
  rw [Matrix.mul_diagonal, scaleWittColumn, Matrix.of_apply]
  rcases eq_or_ne k l with rfl | hk
  · rw [Function.update_self, ite_eq_left rfl, mul_comm]
  · rw [Function.update_of_ne hk, ite_eq_right hk, Pi.one_apply, mul_one]

theorem exists_dim_preserving_unit_action {W : PrimeCoordinates.ResidueClosureModel p} (u :
    (AuxiliaryTheory.CoordinateModels.Compatibility W.M)ˣ) :
    ∃ (Φ : W.M.toSubmoduleModel.Hom W.M.toSubmoduleModel) (hΦ : FiniteRankModel.PreservesDim Φ), ∀ x, mapFilt hΦ x =
        AuxiliaryTheory.CoordinateModels.unitAction2 u • x := by
  obtain ⟨Φ, hΦ, app⟩ := FiniteRankModel.exists_hom_of_unit u
  exact ⟨Φ, hΦ, fun x => Filtration2.ext (funext
      fun s => by rw [AuxiliaryTheory.CoordinateModels.mapFilt_step, AuxiliaryTheory.CoordinateModels.unitAction_step2, app])⟩

theorem eventually_div_prime_pow_le (c : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ D : ℕ in atTop,
    c / (p : ℝ) ^ D ≤ ε :=
  (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt
    (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt))).eventually (ge_mem_nhds hε)

end TeichmullerDiagonalSymmetry

open TeichmullerDiagonalSymmetry in
theorem teichmuller_column_label_symmetry : TeichmullerDiagonalSymmetry := by
  intro p _ _ _ _ _ ξ _ _ _ _ rule _ _ _ l t
  refine ⟨isUnit_det_teichmuller_diagonal l t, fun Z I τ _ _ L a hDataZ hL => ⟨Z, hDataZ, fun ε hε => ?_⟩⟩
  obtain ⟨N, -, hRule⟩ := rule.torusElement Z l hDataZ
  choose c hc using fun i => hRule (L i) (a i) t (hL i)
  obtain ⟨D, hD⟩ := ((eventually_all.2 hc).and
      (eventually_all.2 fun i => eventually_div_prime_pow_le (p := p) (c i) hε)).exists
  obtain ⟨Φ, hΦ, hPhiTor⟩ := exists_dim_preserving_unit_action (N.tor p D (inverseFrobeniusUnit D t))
  obtain ⟨Ψ, hΨ, hPsiTor⟩ := exists_dim_preserving_unit_action (N.tor p D (inverseFrobeniusUnit D t))⁻¹
  refine ⟨Φ, Ψ, hΦ, hΨ, fun y => ?_, fun i => ?_⟩
  · rw [hPsiTor, hPhiTor, smul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul]
  · rw [hPhiTor, mul_diagonal_eq_scaleWittColumn]
    exact (hD.1 i).mono (hD.2 i)

end ArithmeticCore.NumberFields.AuxiliaryEstimates.Frames2

end

end

section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.Frames2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.NumberFields
open AuxiliaryTheory.CoordinateModels (MatchedGenerated ControlledApprox mapFilt)
open AuxiliaryTheory.PrimeCoordinates (Uniform2 uniform_fibers_surjective_add_hom)

namespace FrameTransportOfDetOneSymmetry

def paddedSelectionMatrix {σ A : Type} [DecidableEq A] (i : σ ↪ A) : Matrix σ (A ⊕ Unit) ℤ :=
  Matrix.of fun α x => if x = Sum.inl (i α) then 1 else 0

theorem padded_selection_apply {σ A R : Type} [Fintype A] [DecidableEq A] [Ring R] (i : σ ↪ A)
    (x : A ⊕ Unit → R)
    (α : σ) : ∑ β, ((paddedSelectionMatrix i α β : ℤ) : R) * x β = x (Sum.inl (i α)) := by
  simp [paddedSelectionMatrix]

theorem mul_padded_selection_at_image {τ σ A R : Type} [Fintype σ] [DecidableEq A] [Ring R] (i : σ ↪ A)
    (M : Matrix τ σ R) (γ : τ) (β : σ) :
    (M * (paddedSelectionMatrix i).map (Int.cast : ℤ → R)) γ (Sum.inl (i β)) = M γ β := by
  rw [Matrix.mul_apply, Finset.sum_eq_single β]
  · simp [paddedSelectionMatrix]
  · intro b _ hb
    have : i β ≠ i b := fun h => hb (i.injective h).symm
    simp [paddedSelectionMatrix, this]
  · simp

variable {p : ℕ} [Fact p.Prime]

theorem isFrame_mul_padded_selection {τ σ A : Type} [Fintype σ] [DecidableEq A] (i : σ ↪ A)
    {M : Matrix τ σ (ResidueClosureWittVectors p)} (hM : IsFrame2 M) :
        IsFrame2 (M * (paddedSelectionMatrix i).map (Int.cast : ℤ → ResidueClosureWittVectors p)) := by
  refine LinearIndependent.of_comp (LinearMap.funLeft (PrimeCoordinates.PrimeFieldClosure p)
      (PrimeCoordinates.PrimeFieldClosure p) fun β =>
      Sum.inl (i β)) ?_
  have h : (LinearMap.funLeft (PrimeCoordinates.PrimeFieldClosure p) (PrimeCoordinates.PrimeFieldClosure p) fun β => Sum.inl (i β)) ∘
      (fun γ l => ((M * (paddedSelectionMatrix i).map (Int.cast : ℤ → ResidueClosureWittVectors p)) γ l).coeff 0) = fun γ β =>
          (M γ β).coeff 0 := by
    funext γ β
    simp [LinearMap.funLeft_apply, mul_padded_selection_at_image]
  rw [h]
  exact hM

theorem isFrame_mul_of_isUnit_det {τ σ A : Type} [Fintype σ] {L : Matrix τ σ (ResidueClosureWittVectors p)} {w :
    Matrix σ A (ResidueClosureWittVectors p)}
    (hL : IsFrame2 L) (hw : IsFrame2 w) : IsFrame2 (L * w) := by
  let f : ResidueClosureWittVectors p →+* PrimeCoordinates.PrimeFieldClosure p := WittVector.constantCoeff
  have hw' : (w.map f).row = fun α l => (w α l).coeff 0 := by
    funext α l
    simp [Matrix.row, f, WittVector.constantCoeff_apply]
  have hinj : Function.Injective fun v => Matrix.vecMul v (w.map f) :=
    Matrix.vecMul_injective_iff.2 (by rw [hw']; exact hw)
  have := hL.map' (Matrix.vecMulLinear (w.map f)) (LinearMap.ker_eq_bot.2 hinj)
  have h : (Matrix.vecMulLinear (w.map f)) ∘ (fun γ α => (L γ α).coeff 0) = fun γ l =>
      ((L * w) γ l).coeff 0 := by
    funext γ l
    simp [Matrix.vecMulLinear, Matrix.vecMul, dotProduct, Matrix.mul_apply, f,
        ← WittVector.constantCoeff_apply,
      map_sum]
  rw [h] at this
  exact this

end FrameTransportOfDetOneSymmetry

open FrameTransportOfDetOneSymmetry in
theorem transport_of_det_one_label_symmetry : FrameTransportOfDetOneSymmetry := by
  intro hMatrixWitness p _ _ W n ζ ξ κ _ _ _ rule hMove A σ I τ _ _ _ _ _ _ Z w L a hDataZ hw hL
  classical
  obtain ⟨i, g, hEmbeddingSpec, hg⟩ := hMatrixWitness p A σ w hw
  obtain ⟨V, hComapTop, -, -⟩ := rule.remove_basic_tensor (B := Unit) Z Z hDataZ hDataZ
  let e : A ⊕ Unit ≃ Option A := (Equiv.optionEquivSumPUnit A).symm
  let g' : Matrix (A ⊕ Unit) (A ⊕ Unit) (ResidueClosureWittVectors p) := g.submatrix e e
  let P : Matrix σ (A ⊕ Unit) (ResidueClosureWittVectors p) := (paddedSelectionMatrix i).map (Int.cast : ℤ → ResidueClosureWittVectors p)
  let Q : Matrix A (A ⊕ Unit) (ResidueClosureWittVectors p) :=
      (paddedSelectionMatrix (Function.Embedding.refl A)).map (Int.cast : ℤ → ResidueClosureWittVectors p)
  have hdet' : g'.det = 1 := by simp [g', Matrix.det_submatrix_equiv_self, hEmbeddingSpec]
  have hMatrixProductEq : P * g' = w * Q := by
    refine Matrix.ext fun α y => ?_
    rcases y with l | u
    · rw [show Sum.inl l = Sum.inl ((Function.Embedding.refl A) l) from rfl, mul_padded_selection_at_image]
      simp [g', e, P, Matrix.mul_apply, paddedSelectionMatrix, (hg α).2 l]
    · simp [g', e, P, Q, Matrix.mul_apply, paddedSelectionMatrix, (hg α).1]
  obtain ⟨-, hMapEq⟩ := hMove g' hdet'
  obtain ⟨E, hE, hApproxDist⟩ := hMapEq (Sum.elim Z V) (fun j => L j * P) a hComapTop fun j =>
      isFrame_mul_padded_selection i (hL j)
  have hsub : Uniform2 fun ω α => E (Sum.inl (i α)) ω := by
    have hinj : Function.Injective fun α => (Sum.inl (i α) : A ⊕ Unit) :=
      Sum.inl_injective.comp i.injective
    exact hE.comp (uniform_fibers_surjective_add_hom (AddMonoidHom.pi fun α => Pi.evalAddMonoidHom _ (Sum.inl (i α)))
      fun c => ⟨Function.extend _ c 0, funext fun α => hinj.extend_apply c 0 α⟩)
  refine ⟨fun α => E (Sum.inl (i α)), hsub, fun ε hε => ?_⟩
  obtain ⟨Φ, Ψ, hΦ, hΨ, hinv, hN⟩ := hApproxDist ε hε
  refine ⟨Φ, Ψ, hΦ, hΨ, hinv, fun j => ?_⟩
  have hEPrime : (fun α ω => ∑ β, ((paddedSelectionMatrix i α β : ℤ) : ZMod (p ^ n)) * E β ω) = fun α =>
      E (Sum.inl (i α)) := by
    funext α ω
    exact padded_selection_apply i (fun β => E β ω) α
  have hEPrimeAux : (fun ω α => ∑ β, ((paddedSelectionMatrix i α β : ℤ) : ZMod (p ^ n)) * E β ω) = fun ω α =>
      E (Sum.inl (i α)) ω := by
    funext ω α
    exact padded_selection_apply i (fun β => E β ω) α
  have hZ' : (fun l ω => ∑ β, ((paddedSelectionMatrix (Function.Embedding.refl A) l β : ℤ) : ZMod (p ^ n)) *
      Sum.elim Z V β ω) = Z := by
    funext l ω
    exact padded_selection_apply (Function.Embedding.refl A) (fun β => Sum.elim Z V β ω) l
  have hSumRefl : (fun ω l => ∑ β, ((paddedSelectionMatrix (Function.Embedding.refl A) l β : ℤ) : ZMod (p ^ n)) *
      Sum.elim Z V β ω) = fun ω l => Z l ω := by
    funext ω l
    exact padded_selection_apply (Function.Embedding.refl A) (fun β => Sum.elim Z V β ω) l
  have h1 := rule.pull E (paddedSelectionMatrix i) (L j) (a j) hE (by rw [hEPrimeAux]; exact hsub) (hL j)
  have h2 := rule.pull (Sum.elim Z V) (paddedSelectionMatrix (Function.Embedding.refl A)) (L j * w) (a j) hComapTop
    (by rw [hSumRefl]; exact hDataZ) (isFrame_mul_of_isUnit_det (hL j) hw)
  rw [hEPrime] at h1
  rw [hZ'] at h2
  have h3 : L j * w * Q = L j * P * g' := by rw [Matrix.mul_assoc, ← hMatrixProductEq, ← Matrix.mul_assoc]
  have hj := hN j
  beta_reduce at hj h1 h2 ⊢
  rw [h1, h2, h3]
  exact hj

end ArithmeticCore.NumberFields.AuxiliaryEstimates.Frames2

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.Frames2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.NumberFields

def TeichmullerShearInvariance : Prop := FiltrationApproximationLaws → LeftInvarianceOfTransport → TeichmullerDiagonalOfTransport →
    ForAllAdmissibleFrameData fun {p} _ _ _ {n} ζ ξ _ =>
  frameTransport ξ → ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → SampleDomain → ZMod (p ^ n)) a
      (α γ : σ) (i : ℕ)
    (t : PrimeCoordinates.PrimeFieldClosure p), α ≠ γ → Uniform2 (fun ω α => E α ω) →
        (∀ m, level2 (fun j => a (α, j)) (m + i) ≤ level2 (fun j => a (γ, j)) m) →
    ξ E ((1 : Matrix σ σ (ResidueClosureWittVectors p)).updateRow α
      (Pi.single α (1 : ResidueClosureWittVectors p) + ((p : ResidueClosureWittVectors p) ^ i * WittVector.teichmuller p t) •
          (Pi.single γ (1 : ResidueClosureWittVectors p) : σ → ResidueClosureWittVectors p)))
      a = ζ E a

def PrincipalUnitDiagonalReduction : Prop := FiltrationApproximationLaws → FrameLinearityOfTransport →
    RowRestrictionOfTransport → FrameGramOfTransport → LeftInvarianceOfTransport → TeichmullerDiagonalOfTransport →
    TeichmullerShearInvariance →
  ForAllAdmissibleFrameData fun {p} _ _ _ {n} ζ ξ _ => frameTransport ξ →
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → SampleDomain → ZMod (p ^ n)) a (u : σ → ResidueClosureWittVectors p),
    Uniform2 (fun ω α => E α ω) → (∀ α, (p : ResidueClosureWittVectors p) ∣ u α - 1) → ξ E (Matrix.diagonal u) a = ζ E a

end ArithmeticCore.NumberFields.AuxiliaryEstimates.Frames2

end

end

noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.Frames2
open ArithmeticCore.NumberFields

theorem principal_unit_law_of_shear_laws (hGramInput : FrameLinearityOfTransport) (gram : FrameGramOfTransport)
    (sub : RowRestrictionOfTransport) (auxData2 : LeftInvarianceOfTransport)
    (teichmuller2 : TeichmullerDiagonalOfTransport) (unitData : TeichmullerShearInvariance) (one : PrincipalUnitDiagonalReduction) :
        PrincipalUnitDiagonalOfTransport :=
  fun lim => one lim hGramInput sub gram auxData2 teichmuller2 unitData

theorem combination_laws_of_transport_inputs (hGramInput : FrameLinearityOfTransport) (gram : FrameGramOfTransport)
    (sub : RowRestrictionOfTransport) (normal : GaussianLimitsOfFrameTransport)
    (auxData2 : LeftInvarianceOfTransport)
    (teichmuller2 : TeichmullerDiagonalOfTransport) (unitData : TeichmullerShearInvariance) (one : PrincipalUnitDiagonalReduction)
    (unit : UnitRowInvarianceOfDiagonalLaws)
    (auxData7 : ShearBaseOfUnitInvariance) (shearMatrix : AdmissibleRowAdditionInvariance) : FrameCombinationLawsOfTransport :=
  frame_laws_of_transport_inputs hGramInput gram sub normal auxData2 teichmuller2
    (principal_unit_law_of_shear_laws hGramInput gram sub auxData2 teichmuller2 unitData one) unit auxData7 shearMatrix

end ArithmeticCore.NumberFields.AuxiliaryEstimates.Frames2

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.Frames2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.NumberFields
open AuxiliaryTheory.CoordinateModels (MatchedGenerated ControlledApprox mapFilt)

private theorem eq_of_forall_controlled_approx_mul (lim : FiltrationApproximationLaws) {p : ℕ} [Fact p.Prime]
    {M : FiniteRankModel.{0} (PrimeCoordinates.PrimeFieldClosure p)}
    {x y : M.F}
    (C : ℝ) (h : ∀ ε > 0, ControlledApprox x y (C * ε)) : x = y := by
  have hp : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  refine (lim p M fun _ => x).2.1 x y ⟨0, .of_forall fun D => ControlledApprox.refl2 x (by simp)⟩
      ⟨C, .of_forall fun D => ?_⟩
  have e := h (1 / (p : ℝ) ^ D) (by positivity)
  rwa [mul_one_div] at e

private theorem controlled_approx_smul2 {p : ℕ} [Fact p.Prime] {M : FiniteRankModel.{0}
    (PrimeCoordinates.PrimeFieldClosure p)} {x y : M.F} {c : ℝ}
    (t : ℝ≥0) (h : ControlledApprox x y c) : ControlledApprox (t • x) (t • y) (t * c) := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [MetricCone.zero_smul2, MetricCone.zero_smul2]
    exact ControlledApprox.refl2 _ (by simp)
  have tpos : (0 : ℝ) < t := by positivity
  refine ⟨fun a => ?_, fun a => ?_⟩ <;> rw [Filtration2.smul_step_of_ne_zero ht, Filtration2.smul_step_of_ne_zero ht]
  · convert h.1 (a / t) using 2
    field_simp
  · convert h.2 (a / t) using 2
    field_simp

private theorem is_frame_one {p : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ] :
    IsFrame2 (1 : Matrix σ σ (ResidueClosureWittVectors p)) := by
  have e : (fun α l => ((1 : Matrix σ σ (ResidueClosureWittVectors p)) α l).coeff 0) = fun α =>
      Pi.basisFun (PrimeCoordinates.PrimeFieldClosure p) σ α := by
    ext α l
    simp [Matrix.one_apply, Pi.single_apply, eq_comm]
    split_ifs <;> simp
  unfold IsFrame2
  rw [e]
  exact (Pi.basisFun _ _).linearIndependent

theorem frame_weight_laws_of_transport : FrameLinearityOfTransport := by
  intro lim p _ _ W n ζ ξ κ _ _ ex rule tr
  obtain ⟨κ₁, l, z⟩ := ex.zeta
  classical
  refine ⟨fun {A σ} _ _ _ Z w a b hDataZ hw => ?_, fun {A σ} _ _ _ Z w t a hDataZ hw => ?_⟩
  · obtain ⟨E, hE, controlled_approx_of_same_point⟩ := tr (I := Fin 3) (τ := fun _ => σ) Z w (fun _ => 1) ![a, b, a + b] hDataZ hw
      fun _ => is_frame_one
    refine eq_of_forall_controlled_approx_mul lim 3 fun ε hε => ?_
    obtain ⟨Φ, Ψ, hΦ, hΨ, -, hN⟩ := controlled_approx_of_same_point ε hε
    have n0 := hN 0
    have n1 := hN 1
    have hFirstBound4 := hN 2
    simp only [Matrix.one_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons,
      Matrix.tail_cons, rule.base E _ hE, z.add E a b hE] at n0 n1 hFirstBound4
    rw [mapFilt, FiniteRankModel.isoTransfer_add] at hFirstBound4
    have := hFirstBound4.symm.trans (n0.box n1)
    exact this.mono (by linarith)
  · obtain ⟨E, hE, controlled_approx_of_same_point⟩ := tr (I := Fin 2) (τ := fun _ => σ) Z w (fun _ => 1) ![a, t • a] hDataZ hw
      fun _ => is_frame_one
    refine eq_of_forall_controlled_approx_mul lim (1 + t) fun ε hε => ?_
    obtain ⟨Φ, Ψ, hΦ, hΨ, -, hN⟩ := controlled_approx_of_same_point ε hε
    have n0 := hN 0
    have n1 := hN 1
    simp only [Matrix.one_mul, Matrix.cons_val_zero, Matrix.cons_val_one, rule.base E _ hE,
      z.smul E t a hE] at n0 n1
    rw [mapFilt, FiniteRankModel.isoTransfer_smul] at n1
    have := n1.symm.trans (controlled_approx_smul2 t n0)
    exact this.mono (by nlinarith)

end ArithmeticCore.NumberFields.AuxiliaryEstimates.Frames2

end

end
