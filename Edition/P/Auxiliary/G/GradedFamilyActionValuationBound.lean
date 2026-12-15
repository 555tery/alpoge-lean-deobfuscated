/- Reading edition
Combines a growth hypothesis and a tensor-product bound to control the sum of valuations
of an auxiliary graded family and a nonzero transformed family.
-/

module

public import P.Auxiliary.D.DecoratedGraphEvaluations
import P.Auxiliary.I.InitialTensorLabelCostBound
import P.Auxiliary.C.ComponentInsertionValuationBound
import P.Auxiliary.F.FullTensorComparisonViaAgreement

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation
variable {B Z W V Z₀ W₀ : Type} {X X₀ : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W]
  [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype Z₀] [Fintype W₀] [∀ v, Fintype (X₀ v)]

theorem graded_action_add_val_le (F : Flat) [Nonempty V] {D : PlanarGrowthData B} {ε γ₀ G Φ : ℝ} (hD :
    D.Good ε γ₀) (T : StructuralData B Z W V X)
    (T₀ : StructuralData B Z₀ W₀ V X₀) (h0 : T₀ ≠ 0) (y : V → EuclideanPlane) (hG : Flat.halfSupportIntegral
        (D.extendedPositions y) ≤ G) (t : Decoration D Z W)
    (hact : t.weightedLabelSum T ≠ 0)
    (hΦ : HasLabelCostBound F.toTensorValuation (T.tensor2 T₀) y D.node D.pos Φ fun b => halfSupportIntegral2 (D.nodePoints b))
    (hs : ∀ i, G * Real.log (Fintype.card Z₀) ≤ t.componentEntropy i) :
    F.val (mkLabeled (T₀.exposeGrades D.node) (Sum.elim y D.pos)) + F.val (mkLabeled (t.weightedLabelSum T) (D.extendedPositions y)) ≤
      Φ + ∑ b, t.nodeEntropy b + (∑ b, halfSupportIntegral2 (D.nodePoints b)) * Real.log (Fintype.card W₀) +
        (1 + Fintype.card B) * ε * Real.log (Fintype.card Z₀) + Fintype.card D.C * (G * Real.log 2) := by
  classical
  have steps : ∀ (H : Finset D.C) (s : B → Finset Z₀), PlanarGrowthTensors.growthTensor t T T₀ s H ≠ 0 →
      F.val (mkLabeled (PlanarGrowthTensors.growthTensor t T T₀ s H) (D.extendedPositions y)) ≤
        Φ + (∑ b, halfSupportIntegral2 (D.nodePoints b)) * Real.log (Fintype.card W₀) + Fintype.card Z₀ * ∑ b, t.nodeEntropy b +
          ∑ i ∈ H, (halfSupportIntegral2 (D.pos '' {a | D.indexOf a = some i}) * Real.log (Fintype.card Z₀) + G * Real.log 2) := by
    intro H
    induction H using Finset.induction_on with
    | empty => exact fun s h => by simpa using PlanarGrowthTensors.val_initial_tensor_le t T T₀ s hD F y hΦ h
    | insert i H hi ih =>
      intro s h
      have : Nonempty Z₀ := ⟨(Function.ne_iff.1 h0).choose (D.nodeOf i)⟩
      have := PlanarGrowthTensors.val_insert_component_le t T T₀ s hD hi F y ih hG (hs i) h
      rw [sum_insert hi]
      linarith
  obtain ⟨hN, hAction⟩ := PlanarGrowthTensors.exposeGrades_add_action_le_full t T T₀ hD F y h0 hact
  have hStepSum := steps _ _ hN
  rw [sum_add_distrib, ← sum_mul, sum_const, card_univ, nsmul_eq_mul] at hStepSum
  linarith [mul_le_mul_of_nonneg_right hD.small (Real.log_natCast_nonneg (Fintype.card Z₀))]

end AuxiliaryTheory.PlanarValuation
