/- Reading edition
Proves that the identity has label symmetry and that products preserve it by composing
dimension-preserving maps and adding controlled approximation errors.
-/

import P.NumberFields.W.WittLabelSymmetryAndFrameTransportPart2

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.Frames2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.NumberFields
open AuxiliaryTheory.CoordinateModels (MatchedGenerated ControlledApprox mapFilt)

namespace LabelSymmetryMonoidLaws

variable {p : ℕ} [Fact p.Prime] {W : PrimeCoordinates.ResidueClosureModel p} {n : ℕ}

theorem isFrame_mul_of_isUnit_det {σ B : Type} [Fintype B] [DecidableEq B] {L : Matrix σ B (ResidueClosureWittVectors p)}
    {g : Matrix B B (ResidueClosureWittVectors p)}
    (hL : IsFrame2 L) (hg : IsUnit g.det) : IsFrame2 (L * g) := by
  set r : ResidueClosureWittVectors p →+* PrimeCoordinates.PrimeFieldClosure p := WittVector.constantCoeff with hr
  have hu : IsUnit (g.map r) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    simpa [RingHom.map_det] using hg.map r
  have hinj : LinearMap.ker (Matrix.vecMulLinear (g.map r)) = ⊥ :=
    LinearMap.ker_eq_bot.2 (Matrix.vecMul_injective_of_isUnit hu)
  have key := hL.map' _ hinj
  unfold IsFrame2
  convert key using 1
  ext α l
  simp only [Matrix.mul_apply, Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Function.comp_apply, Matrix.map_apply]
  simp only [hr, ← WittVector.constantCoeff_apply, map_sum, map_mul]

theorem mapFilt_id (x : W.M.F) : mapFilt (FiniteRankModel.PreservesDim.id2 W.M) x = x := Filtration2.ext (funext fun _ => rfl)

theorem map_filt_comp {φ ψ : W.M.toSubmoduleModel.Hom W.M.toSubmoduleModel} (hφ : FiniteRankModel.PreservesDim φ)
    (hψ : FiniteRankModel.PreservesDim ψ) (x : W.M.F) :
    mapFilt (hφ.comp hψ) x = mapFilt hψ (mapFilt hφ x) := Filtration2.ext (funext fun _ => rfl)

theorem controlled_refl2 (x : W.M.F) {c : ℝ} (hc : 0 ≤ c) : ControlledApprox x x c :=
  ⟨fun _ => x.anti (sub_le_self _ hc), fun _ => x.anti (sub_le_self _ hc)⟩

theorem controlled_trans {x y z : W.M.F} {c c' : ℝ} (h : ControlledApprox x y c) (h' : ControlledApprox y z c') :
    ControlledApprox x z (c + c') :=
  ⟨fun a => (h.1 a).trans ((h'.1 (a - c)).trans_eq (congrArg z.step (by ring))),
    fun a => (h'.2 a).trans ((h.2 (a - c')).trans_eq (congrArg x.step (by ring)))⟩

theorem has_label_symmetry_one (ξ : WittFrameCombination W n) {B : Type} [Fintype B] [DecidableEq B] :
    HasLabelSymmetry ξ (1 : Matrix B B (ResidueClosureWittVectors p)) := by
  refine ⟨by simp, fun Z I τ _ _ L a hDataZ _ => ⟨Z, hDataZ, fun ε hε => ?_⟩⟩
  refine ⟨SubmoduleModel.Hom.id2 _, SubmoduleModel.Hom.id2 _, FiniteRankModel.PreservesDim.id2 W.M,
      FiniteRankModel.PreservesDim.id2 W.M, fun y => by rw [mapFilt_id, mapFilt_id],
    fun i => ?_⟩
  rw [mapFilt_id, Matrix.mul_one]
  exact controlled_refl2 _ hε.le

theorem has_label_symmetry_mul (ξ : WittFrameCombination W n) {B : Type} [Fintype B] [DecidableEq B] {g h :
    Matrix B B (ResidueClosureWittVectors p)}
    (hg : HasLabelSymmetry ξ g) (hh : HasLabelSymmetry ξ h) : HasLabelSymmetry ξ (g * h) := by
  refine ⟨by rw [Matrix.det_mul]; exact hg.1.mul hh.1, fun Z I τ _ _ L a hDataZ hL => ?_⟩
  obtain ⟨midZ, hMidZ, hExistsPhi⟩ := hh.2 Z (fun i => L i * g) a hDataZ (fun i => isFrame_mul_of_isUnit_det (hL i) hg.1)
  obtain ⟨outZ, hOutZ, hExistsPsi⟩ := hg.2 midZ L a hMidZ hL
  refine ⟨outZ, hOutZ, fun ε hε => ?_⟩
  obtain ⟨phi, hPhiOneZero, hPhiHomog, hPhiBound, hPhiAux, hHeightBound⟩ := hExistsPhi (ε / 2) (half_pos hε)
  obtain ⟨psi, hPsiOneZero, hPsiHomog, hPsiRelation, hPsiAux, hPsiHeightBound⟩ := hExistsPsi (ε / 2) (half_pos hε)
  refine ⟨phi.comp psi, hPsiOneZero.comp hPhiOneZero, hPsiHomog.comp hPhiHomog, hPhiBound.comp hPsiRelation, fun y => ?_, fun i => ?_⟩
  · rw [map_filt_comp hPhiBound hPsiRelation, map_filt_comp hPsiHomog hPhiHomog, hPsiAux, hPhiAux]
  · have step := controlled_trans ((CoordinateModels.approx_mapFilt_iff hPhiHomog).2 (hPsiHeightBound i)) (hHeightBound i)
    rw [add_halves, ← map_filt_comp hPsiHomog hPhiHomog, Matrix.mul_assoc] at step
    exact step

end LabelSymmetryMonoidLaws

theorem label_symmetry_monoid_laws : LabelSymmetryMonoidLaws := by
  intro p _ _ W n ζ ξ κ _ _ _ _ B _ _
  exact ⟨LabelSymmetryMonoidLaws.has_label_symmetry_one ξ, fun _ _ hg hh => LabelSymmetryMonoidLaws.has_label_symmetry_mul ξ hg hh⟩

end ArithmeticCore.NumberFields.AuxiliaryEstimates.Frames2
