/- Reading edition
Computes the action of left projection and right inclusion matrices on vectors, describes
the kernel of the projection on a submodule, and bounds the projection's volume by card(ι
⊕ κ) · log 2.
-/

import P.NumberFields.M.MatrixVolumeAndLocalDefectAxiomsPart2

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.Lengths.ClosureAxioms
open AuxiliaryTheory ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates

namespace VolumeProjBound

theorem action_projLeft {R W : Type} [CommRing R] [AddCommGroup W] [Module R W] {ι κ : Type} [Fintype ι]
    [Fintype κ] (x : ι ⊕ κ → W) : act2 W (intMatrixCast R (projLeft ι κ)) x = fun i => x (.inl i) := by
  classical
  ext i
  simp [arithmeticAction_apply, intMatrixCast, projLeft]

theorem action_inclRight {R W : Type} [CommRing R] [AddCommGroup W] [Module R W] {ι κ : Type} [Fintype κ]
    (x : κ → W) : act2 W (intMatrixCast R (inclRight ι κ)) x = Sum.elim (0 : ι → W) x := by
  classical
  ext (i | k) <;> simp [arithmeticAction_apply, intMatrixCast, inclRight]

theorem inf_ker_projLeft_eq (A : LocalExpansionData) {ι κ : Type} [Fintype ι] [Fintype κ] (X : A.M.Sub (ι ⊕ κ)) :
    X ⊓ SubmoduleModel.Sub.comap2 (intMatrixCast A.F (projLeft ι κ)) (⊥ : A.M.Sub ι) =
      SubmoduleModel.Sub.blockSum (⊥ : A.M.Sub ι) (X.comap2 (intMatrixCast A.F (inclRight ι κ))) := by
  ext x
  simp only [SubmoduleModel.Sub.val_inf, Submodule.mem_inf, SubmoduleModel.Sub.mem_comap2, SubmoduleModel.Sub.mem_prod2, SubmoduleModel.Sub.val_bot2,
    Submodule.mem_bot, action_projLeft, action_inclRight]
  have elim : ∀ h : (fun i => x (.inl i)) = 0, Sum.elim (0 : ι → A.M.W) (fun k => x (.inr k)) = x := fun h => by
    ext (i | k)
    · exact (congrFun h i).symm
    · rfl
  constructor
  · rintro ⟨hx, h⟩
    exact ⟨h, by rwa [elim h]⟩
  · rintro ⟨h, hx⟩
    exact ⟨by rwa [elim h] at hx, h⟩

end VolumeProjBound

open VolumeProjBound in
theorem volume_proj_bound : ∀ (_ : DegBotTopZero), VolumeProjBound := by
  intro zero A ι κ _ _ X hX
  have cut := A.dg.cut X hX
  have hDegBot := A.dg.blockSum (⊥ : A.M.Sub ι) (X.comap2 (intMatrixCast A.F (inclRight ι κ))) (SubmoduleModel.Generated.bot ι) (SubmoduleModel.Generated.comap _ hX)
  rw [(zero A).1] at hDegBot
  rw [mapDegreeDefect2, inf_ker_projLeft_eq, hDegBot]
  linarith

end ArithmeticCore.NumberFields.BoxEstimates.Lengths.ClosureAxioms
