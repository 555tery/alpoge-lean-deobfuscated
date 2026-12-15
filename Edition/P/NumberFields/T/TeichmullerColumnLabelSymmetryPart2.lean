/- Reading edition
Realizes scaling one column by a Teichmüller unit as diagonal multiplication and
establishes label symmetry using dimension-preserving unit actions and decaying
approximation errors.
-/

import P.NumberFields.W.WittLabelSymmetryAndFrameTransportPart2

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.Frames2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.NumberFields
open AuxiliaryTheory.CoordinateModels (MatchedGenerated ControlledApprox mapFilt)

namespace TeichmullerDiagonalSymmetry

variable {p : ℕ} [Fact p.Prime]

theorem isUnit_det_teichmuller_diagonal {B : Type} [Fintype B] [DecidableEq B] (l : B) (t : (PrimeCoordinates.PrimeFieldClosure p)ˣ) :
    IsUnit (Matrix.diagonal (Function.update 1 l (WittVector.teichmuller p (t : PrimeCoordinates.PrimeFieldClosure p)))).det := by
  rw [Matrix.det_diagonal]
  refine Finset.prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one fun k _ => ?_
  rcases eq_or_ne k l with rfl | hk
  · rw [Function.update_self]
    exact t.isUnit.map (WittVector.teichmuller p)
  · rw [Function.update_of_ne hk]
    exact isUnit_one

theorem mul_diagonal_eq_scaleWittColumn {A σ : Type} [Fintype A] [DecidableEq A] (l : A) (t : (PrimeCoordinates.PrimeFieldClosure p)ˣ)
    (w : Matrix σ A (ResidueClosureWittVectors p)) :
    w * Matrix.diagonal (Function.update 1 l (WittVector.teichmuller p (t : PrimeCoordinates.PrimeFieldClosure p))) = scaleWittColumn l t w := by
  ext α k
  rw [Matrix.mul_diagonal, scaleWittColumn, Matrix.of_apply]
  rcases eq_or_ne k l with rfl | hk
  · rw [Function.update_self, ite_eq_left rfl, mul_comm]
  · rw [Function.update_of_ne hk, ite_eq_right hk, Pi.one_apply, mul_one]

theorem exists_dim_preserving_unit_action {W : PrimeCoordinates.ResidueClosureModel p} (u : (AuxiliaryTheory.CoordinateModels.Compatibility W.M)ˣ) :
    ∃ (Φ : W.M.toSubmoduleModel.Hom W.M.toSubmoduleModel) (hΦ : FiniteRankModel.PreservesDim Φ), ∀ x, mapFilt hΦ x = AuxiliaryTheory.CoordinateModels.unitAction2 u • x := by
  obtain ⟨Φ, hΦ, app⟩ := FiniteRankModel.exists_hom_of_unit u
  exact ⟨Φ, hΦ, fun x => Filtration2.ext (funext fun s => by rw [AuxiliaryTheory.CoordinateModels.mapFilt_step, AuxiliaryTheory.CoordinateModels.unitAction_step2, app])⟩

theorem eventually_div_prime_pow_le (c : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ D : ℕ in atTop, c / (p : ℝ) ^ D ≤ ε :=
  (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt
    (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt))).eventually (ge_mem_nhds hε)

end TeichmullerDiagonalSymmetry

open TeichmullerDiagonalSymmetry in
theorem teichmuller_column_label_symmetry : TeichmullerDiagonalSymmetry := by
  intro p _ _ _ _ _ ξ _ _ _ _ rule _ _ _ l t
  refine ⟨isUnit_det_teichmuller_diagonal l t, fun Z I τ _ _ L a hMem hL => ⟨Z, hMem, fun ε hε => ?_⟩⟩
  obtain ⟨N, -, hRule⟩ := rule.lim_mem Z l hMem
  choose c hc using fun i => hRule (L i) (a i) t (hL i)
  obtain ⟨D, hD⟩ := ((eventually_all.2 hc).and (eventually_all.2 fun i => eventually_div_prime_pow_le (p := p) (c i) hε)).exists
  obtain ⟨Φ, hΦ, hPhiTor⟩ := exists_dim_preserving_unit_action (N.tor p D (inverseFrobeniusUnit D t))
  obtain ⟨Ψ, hΨ, hPsiTor⟩ := exists_dim_preserving_unit_action (N.tor p D (inverseFrobeniusUnit D t))⁻¹
  refine ⟨Φ, Ψ, hΦ, hΨ, fun y => ?_, fun i => ?_⟩
  · rw [hPsiTor, hPhiTor, smul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul]
  · rw [hPhiTor, mul_diagonal_eq_scaleWittColumn]
    exact (hD.1 i).mono (hD.2 i)

end ArithmeticCore.NumberFields.AuxiliaryEstimates.Frames2
