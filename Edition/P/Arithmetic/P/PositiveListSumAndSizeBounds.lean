/- Reading edition
Bounds list length by the sum of positive integer weights and derives a size estimate
using cardinality and positivity assumptions.
-/

import P.Arithmetic.I.InfiniteDepthScalingReductionDependencies
import P.Arithmetic.V.ValueContextPowerAndErrorArithmetic
import P.Arithmetic.A.AtomCountsForLiftedRuleExpressions

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.InfiniteDepthScaling
open AuxiliaryTheory
open AuxiliaryTheory.CoordinateModels (LatticeExpression)
open AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate (atomCount one_le_atomCount)

theorem length_le_sum_map {β : Type*} (f : β → ℕ) :
    ∀ l : List β, (∀ b ∈ l, 1 ≤ f b) → l.length ≤ (l.map f).sum
  | [], _ => by simp
  | b :: l, hf => by
    have h1 : 1 ≤ f b := hf b (by simp)
    have h2 := length_le_sum_map f l fun c hc => hf c (by simp [hc])
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

theorem sizeBound_holds : auxiliaryLawsStatement := by
  intro _ A d T K s m h hQ
  have hk := h.wf.card
  have hm : 0 < m := lt_of_lt_of_le hk.2.2 h.k
  have hmm : m * m ≤ K.Q := by
    rw [hQ]
    calc m * m ≤ m * m * m := Nat.le_mul_of_pos_right _ hm
      _ ≤ 100 * (m * m * m) := Nat.le_mul_of_pos_left _ (by norm_num)
      _ = 100 * m ^ 3 := by ring
  have hMLeQ : m ≤ K.Q := (Nat.le_mul_of_pos_right m hm).trans hmm
  have hKLeQ : T.k ≤ K.Q := h.k.trans hMLeQ
  refine ⟨⟨h.wf.dep, h.tau, ?_⟩, ?_, fun r hr => ?_⟩
  ·
    calc Fintype.card (ArithmeticCore.G.SignedDigitExpansion T.dep) ≤ Fintype.card T.ι * T.n :=
          LiftedConstraints.card_signed_digit_expansion_le T.dep T.n fun l => (h.wf.dep l).2
      _ ≤ m * m := Nat.mul_le_mul (hk.1.trans h.k) (hk.2.1.trans h.k)
      _ ≤ K.Q := hmm
  ·
    calc T.rules.length ≤ (T.rules.map fun r => atomCount (r.K T.o)).sum :=
          length_le_sum_map _ _ fun r _ => one_le_atomCount _
      _ ≤ T.k := h.wf.size
      _ ≤ K.Q := hKLeQ
  · have hRule := h.wf.rule r hr
    have hK := hRule.2.1
    unfold ArithmeticCore.Rule2.K at hK
    rw [LatticeExpression.everyAtom_supList] at hK
    have hc : (ArithmeticCore.Constraint.c r.ω r.γ : ArithmeticCore.Constraint T.ι T.V).withinBounds T.k := ((LatticeExpression.everyAtom_atom _ _).1 hK.1).1
    have hS : (ArithmeticCore.Constraint.t r.z r.T r.θ : ArithmeticCore.Constraint T.ι T.V).withinBounds T.k := by
      have h1 := hRule.1
      unfold ArithmeticCore.Rule2.S at h1
      exact (LatticeExpression.everyAtom_atom _ _).1 h1
    simp only [ArithmeticCore.Constraint.withinBounds] at hc hS
    refine ⟨hc.1, fun f hf => ?_⟩
    have hRuleAtF := hRule.2.2 f hf
    have ht : (ArithmeticCore.Constraint.t T.o {f.ϖ} (f.g + r.θ) : ArithmeticCore.Constraint T.ι T.V).withinBounds T.k :=
      (LiftedConstraints.rule_K_atomCount_and_piece_bounds2 T h.wf r hr).2 f hf |>.2
    simp only [ArithmeticCore.Constraint.withinBounds] at ht
    have hN : 0 < s.N := s.N_pos
    have hg : f.g ≤ (K.Q : ℝ) := by
      have : (T.k : ℝ) ≤ K.Q := by exact_mod_cast hKLeQ
      linarith [hS.2.1, ht.2.2]
    refine ⟨hRuleAtF.1, mul_nonneg hRuleAtF.2 hN.le, ?_⟩
    calc f.g * s.N ≤ f.g * 1 := mul_le_mul_of_nonneg_left h.N hRuleAtF.2
      _ ≤ K.Q := by rw [mul_one]; exact hg

end ArithmeticCore.E.InfiniteDepthScaling
