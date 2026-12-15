/- Reading edition
Defines appended tuples in a product space built from two families, computes their linear
combinations, proves orthonormality for the max norm, and shows linear independence when
the scaling factor is nonzero.
-/

import P.Arithmetic.P.PairArgumentStepStatements
import P.Arithmetic.N.NegLogAndOrthonormalSpanLemmas

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.Pair.PairNormConstruction

open Module
open scoped NNReal

variable {Ω V V' : Type} [Field Ω] [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V']
  {b : Valuation Ω ℝ≥0} {r : ℕ}

theorem sup_fin_append {m n : ℕ} (g : Fin (m + n) → ℝ≥0) :
    Finset.univ.sup g = (Finset.univ.sup fun i => g (Fin.castAdd n i)) ⊔
      Finset.univ.sup fun i => g (Fin.natAdd m i) := by
  apply le_antisymm
  · apply Finset.sup_le
    intro k _
    induction k using Fin.addCases with
    | left i => exact le_sup_of_le_left (Finset.le_sup (f := fun i => g (Fin.castAdd n i)) (Finset.mem_univ i))
    | right i => exact le_sup_of_le_right (Finset.le_sup (f := fun i => g (Fin.natAdd m i)) (Finset.mem_univ i))
  · exact sup_le (Finset.sup_le fun i _ => Finset.le_sup (Finset.mem_univ _))
      (Finset.sup_le fun i _ => Finset.le_sup (Finset.mem_univ _))

def graphAndScaledLeft (f : Fin r → V) (f' : Fin r → V') (w : Ω) : Fin (r + r) → V × V' :=
  Fin.append (fun i => (f i, f' i)) fun i => (w • f i, 0)

def splitPairTuple (f : Fin r → V) (f' : Fin r → V') : Fin (r + r) → V × V' :=
  Fin.append (fun i => ((0 : V), f' i)) fun i => (f i, 0)

theorem sum_smul_pairChartTuple (f : Fin r → V) (f' : Fin r → V') (w : Ω) (c : Fin (r + r) → Ω) :
    ∑ k, c k • graphAndScaledLeft f f' w k =
      (∑ i, (c (Fin.castAdd r i) + c (Fin.natAdd r i) * w) • f i, ∑ i, c (Fin.castAdd r i) • f' i) := by
  rw [Fin.sum_univ_add]
  simp only [graphAndScaledLeft, Fin.append_left, Fin.append_right]
  ext
  · simp [Prod.fst_sum, add_smul, mul_smul, Finset.sum_add_distrib]
  · simp [Prod.snd_sum]

theorem sum_smul_splitPairTuple (f : Fin r → V) (f' : Fin r → V') (c : Fin (r + r) → Ω) :
    ∑ k, c k • splitPairTuple f f' k = (∑ i, c (Fin.natAdd r i) • f i, ∑ i, c (Fin.castAdd r i) • f' i) := by
  rw [Fin.sum_univ_add]
  simp only [splitPairTuple, Fin.append_left, Fin.append_right]
  ext
  · simp [Prod.fst_sum]
  · simp [Prod.snd_sum]

theorem isOrthonormal_splitPairTuple {ν : V → ℝ≥0} {ν' : V' → ℝ≥0} {f : Fin r → V} {f' : Fin r → V'}
    (hf : IsOrthonormal2 b ν f) (hf' : IsOrthonormal2 b ν' f') :
    IsOrthonormal2 b (fun p : V × V' => ν p.1 ⊔ ν' p.2) (splitPairTuple f f') := by
  intro c
  simp only [sum_smul_splitPairTuple]
  rw [hf, hf', sup_fin_append (fun k => b (c k)), sup_comm]

theorem pair_eq_sum_pairChartTuple (f : Fin r → V) (f' : Fin r → V') {w : Ω} (hw0 : w ≠ 0) (a x : Fin r → Ω) :
    ((∑ i, a i • f i, ∑ i, x i • f' i) : V × V') =
      ∑ k, Fin.append x (fun i => (a i - x i) / w) k • graphAndScaledLeft f f' w k := by
  rw [sum_smul_pairChartTuple]
  simp only [Fin.append_left, Fin.append_right]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [div_mul_cancel₀ _ hw0, add_sub_cancel]

theorem linearIndependent_pairChartTuple {ν : V → ℝ≥0} {ν' : V' → ℝ≥0} {f : Fin r → V} {f' : Fin r → V'}
    {w : Ω} (hf : IsOrthonormal2 b ν f) (hf' : IsOrthonormal2 b ν' f') (hw0 : w ≠ 0) :
    LinearIndependent Ω (graphAndScaledLeft f f' w) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [sum_smul_pairChartTuple, Prod.mk_eq_zero] at hc
  have hx := Fintype.linearIndependent_iff.mp hf'.linear_independent2 _ hc.2
  have hy := Fintype.linearIndependent_iff.mp hf.linear_independent2 _ hc.1
  intro k
  induction k using Fin.addCases with
  | left i => exact hx i
  | right i =>
    have := hy i
    rw [hx i, zero_add] at this
    exact (mul_eq_zero.mp this).resolve_right hw0

end ArithmeticCore.ValuedFunctionFields.Pair.PairNormConstruction
