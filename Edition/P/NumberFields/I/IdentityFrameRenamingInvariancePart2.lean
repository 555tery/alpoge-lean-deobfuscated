/- Reading edition
Uses a renaming between nondegenerate families and preservation of lattice operations to
show that identity frame stage valuations agree.
-/

import P.NumberFields.S.StageFrameInvarianceCriteriaPart2

noncomputable section
namespace ArithmeticCore.NumberFields.CMFieldProperties2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm AuxiliaryTheory.CoordinateModels
    AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate AuxiliaryTheory.CoordinateModels.WittPolynomials
    ArithmeticCore.E.UniformDimensionBounds ArithmeticCore.NumberFields

private theorem eval_comp_of_map_sup_inf {L L' α : Type} [Lattice L] [Lattice L'] (T : L → L')
    (hsup : ∀ a b, T (a ⊔ b) = T a ⊔ T b) (hinf : ∀ a b, T (a ⊓ b) = T a ⊓ T b) (f : α → L) (x : LatticeExpression α) :
    (x.eval fun a => T (f a)) = T (x.eval f) := by
  induction x with
  | atom a => rfl
  | sup x y ih ih' => simp only [LatticeExpression.eval, ih, ih', hsup]
  | inf x y ih ih' => simp only [LatticeExpression.eval, ih, ih', hinf]

theorem identity_frame_invariance (h : WittShearFrameLaws) : IdentityFrameInvariance := by
  intro p _ _ W n ζ ξ κ l ι _ _ dep E E' σ x hc hE hEAux
  obtain ⟨g, hg⟩ := PrimeCoordinates.DigitPartitions.exists_renaming_of_fiberCount_eq hE hEAux
  have hRenameE2 : (fun α => rename2 g (E α)) = E' :=
    funext fun α => funext fun ω => congrFun (congrFun hg ω) α
  have atom : ∀ a : G.StageDatum dep (ι → ResidueClosureWittVectors p), stageSubmodule2 ξ E' (identityFrameRows dep) σ a =
      (W.act.hom g).app Unit (stageSubmodule2 ξ E (identityFrameRows dep) σ a) := by
    intro a
    have frame : IsFrame2 (Matrix.of (G.survives dep a.y (identityFrameRows dep))) := (h p dep a.y (identityFrameRows dep)).1
    simp only [stageSubmodule2]
    rw [← hRenameE2, ← hc.spanningFamily.hEquivariant E _ _ g hE frame]
    rfl
  have word : x.eval (stageSubmodule2 ξ E' (identityFrameRows dep) σ) =
      (W.act.hom g).app Unit (x.eval (stageSubmodule2 ξ E (identityFrameRows dep) σ)) := by
    rw [← eval_comp_of_map_sup_inf _ (map_sup _) (map_inf _)]
    exact congrArg (fun f => x.eval f) (funext atom)
  rw [word]
  exact (W.hActDim g Unit _).symm

end ArithmeticCore.NumberFields.CMFieldProperties2
