/- Reading edition
Transports model data through scheme isomorphisms and lifts it along a tower while
retaining generic point compatibility and chart ring inclusions.
-/

import P.Hyperbolicity.H.HyperbolicProofDependencyChain
import P.Hyperbolicity.R.RefinedModelChartsUnderBlowup

noncomputable section

open CategoryTheory AlgebraicGeometry ArithmeticCore.V.SchemeSetting2

namespace ArithmeticCore.Hyperbolic2.Log2

namespace TowerModelTransfer

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem model_data_of_iso {Y : ImportedModel k K} {X X' : Scheme.{0}}
    {f : X ⟶ Spec (CommRingCat.of k)} {η : Spec (CommRingCat.of K) ⟶ X} (g : X' ⟶ X) [IsIso g]
    (h : isModelChartCover Y f η) : isModelChartCover Y (g ≫ f) (η ≫ inv g) := by
  obtain ⟨ι, hι, hcov, hiff⟩ := h
  have : ∀ b, IsOpenImmersion (ι b) := fun b => (hι b).1
  have hgi : ∀ y, (inv g).base (g.base y) = y := fun y => by
    simpa using Scheme.hom_inv_apply (asIso g) y
  have hinj : Function.Injective (inv g).base := fun a a' e => by
    simpa [← Scheme.Hom.comp_apply] using congrArg g.base e
  refine ⟨fun b => ι b ≫ inv g, fun b => ⟨by dsimp only; infer_instance, ?_, ?_⟩,
    fun x => ?_, fun b c q => ?_⟩
  · simp [(hι b).2.1]
  · rw [← Category.assoc, (hι b).2.2]
  · obtain ⟨b, q, hq⟩ := hcov (g.base x)
    exact ⟨b, q, by simp only [Scheme.Hom.comp_base, TopCat.comp_app, hq, hgi]⟩
  · rw [← hiff b c q]
    simp only [Scheme.Hom.comp_base, TopCat.comp_app]
    exact ⟨fun ⟨q', e⟩ => ⟨q', hinj e⟩, fun ⟨q', e⟩ => ⟨q', by rw [e]; rfl⟩⟩

theorem isIso_stage_zero_map {X : Scheme.{0}} (t : SchemeGeometry.BlowupSequence2 X) :
    IsIso (t.structureMap2 0) := by
  have hd : t.dropUnit (Nat.zero_le 0) = 𝟙 _ := by
    rw [SchemeGeometry.BlowupSequence2.dropUnit, show (homOfLE (Nat.zero_le 0)).op = 𝟙 (Opposite.op 0) from
      Subsingleton.elim _ _, CategoryTheory.Functor.map_id]
  rw [SchemeGeometry.BlowupSequence2.structureMap2, hd]
  infer_instance

theorem exists_model_at_tower_stage (hCompanion5 : CommonDegreeIdealGenerators) {Y : ImportedModel k K} {X : Scheme.{0}}
    {f : X ⟶ Spec (CommRingCat.of k)} {η : Spec (CommRingCat.of K) ⟶ X}
    (t : SchemeGeometry.BlowupSequence2 X) (hY : isModelChartCover Y f η) (htop : Nonempty t.top) :
    ∀ i, i ≤ t.length → ∃ (Y' : ImportedModel k K) (η' : Spec (CommRingCat.of K) ⟶ t.modelOver i),
      isModelChartCover Y' (t.structureMap2 i ≫ f) η' ∧ η' ≫ t.structureMap2 i = η ∧
        ∀ b', ∃ b, Y.chart2 b ≤ Y'.chart2 b' := by
  intro i
  induction i with
  | zero =>
    intro _
    have := isIso_stage_zero_map t
    exact ⟨Y, η ≫ inv (t.structureMap2 0), model_data_of_iso _ hY, by simp,
      fun b' => ⟨b', le_rfl⟩⟩
  | succ i ih =>
    intro hi
    obtain ⟨thirdMatrix, hEtaNe, hYPos, hEventually3, hle⟩ := ih (Nat.le_of_succ_le hi)
    have hNonzero : Nonempty (t.modelOver (i + 1)) := ⟨(t.dropUnit hi).base htop.some⟩
    obtain ⟨Y', η', hY', hHalf, hle'⟩ := exists_refined_model_charts hCompanion5 thirdMatrix (t.structureMap2 i ≫ f) hEtaNe
      (t.stepMap2 i) (t.center i) hYPos (t.stepSpec i hi) hNonzero
    have hs : t.stepMap2 i ≫ t.structureMap2 i = t.structureMap2 (i + 1) :=
      t.transition_comp_structure_map (Nat.le_succ i)
    refine ⟨Y', η', ?_, ?_, fun b' => ?_⟩
    · rw [← hs, Category.assoc]
      exact hY'
    · rw [← hs, ← Category.assoc, hHalf, hEventually3]
    · obtain ⟨b, hb⟩ := hle' b'
      obtain ⟨b₀, hb₀⟩ := hle b
      exact ⟨b₀, hb₀.trans hb⟩

end TowerModelTransfer

theorem exists_model_at_tower_top : RightExtensionInput := by
  intro hCompanion5 k K _ _ _ Y X f η t hY htop
  exact TowerModelTransfer.exists_model_at_tower_stage hCompanion5 t hY htop t.length le_rfl

end ArithmeticCore.Hyperbolic2.Log2
