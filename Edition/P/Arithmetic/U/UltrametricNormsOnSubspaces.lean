/- Reading edition
Defines ultrametric norms on a subspace compatible with a valuation, derives them from
unit subobjects, and proves sum bounds, negation invariance and existence of best
approximations from smaller subspaces.
-/

import P.Arithmetic.N.NegLogAndOrthonormalSpanLemmas
import P.Arithmetic.N.NormMeanAndDegreeAxiomBundles

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.UltrametricNorms

open ArithmeticCore.ValuedFunctionFields
open scoped NNReal

variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {v : Valuation Ω ℝ≥0} {μ : V → ℝ≥0}
  {W : Submodule Ω V}

structure IsUltrametricNorm2 (v : Valuation Ω ℝ≥0) (μ : V → ℝ≥0) (W : Submodule Ω V) : Prop where
  add_le : ∀ x ∈ W, ∀ y ∈ W, μ (x + y) ≤ max (μ x) (μ y)
  smul : ∀ (c : Ω), ∀ x ∈ W, μ (c • x) = v c * μ x
  eq_zero : ∀ x ∈ W, μ x = 0 → x = 0

theorem IsUltrametricNorm2.of_unit_subobject (h : HasOrthogonalBasis v μ W) : IsUltrametricNorm2 v μ W := by
  obtain ⟨r, f, rfl, hf⟩ := h
  refine ⟨fun x hx y hy => hf.norm_add_le_max6 hx hy, fun c x hx => hf.smul c hx, fun x hx h0 => ?_⟩
  obtain ⟨a, rfl⟩ := IsOrthonormal2.mem_span_of x hx
  rw [hf] at h0
  have ha : ∀ i, a i = 0 := by
    intro i
    have hle := Finset.le_sup (f := fun j => v (a j)) (Finset.mem_univ i)
    rw [h0] at hle
    exact (Valuation.zero_iff v).mp (le_antisymm hle (by positivity))
  simp [ha]

theorem IsUltrametricNorm2.apply_zero2 (h : IsUltrametricNorm2 v μ W) : μ 0 = 0 := by
  simpa using h.smul 0 0 W.zero_mem

theorem IsUltrametricNorm2.apply_neg (h : IsUltrametricNorm2 v μ W) {x : V} (hx : x ∈ W) : μ (-x) = μ x := by
  simpa using h.smul (-1) x hx

theorem IsUltrametricNorm2.apply_sum_le_sup2 (h : IsUltrametricNorm2 v μ W) {ι : Type} (s : Finset ι) (z : ι → V) (hz : ∀ i, z i ∈ W) :
    μ (∑ i ∈ s, z i) ≤ s.sup fun i => μ (z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h.apply_zero2]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert]
    exact (h.add_le _ (hz a) _ (Submodule.sum_mem _ fun i _ => hz i)).trans (max_le_max le_rfl ih)

theorem IsUltrametricNorm2.add_eq_max_of_dist_min (h : IsUltrametricNorm2 v μ W) {U : Submodule Ω V} (hU : U ≤ W) {x : V} (hx : x ∈ W)
    (hd : ∀ u ∈ U, μ x ≤ μ (x + u)) {u : V} (hu : u ∈ U) : μ (x + u) = max (μ x) (μ u) := by
  refine le_antisymm (h.add_le x hx u (hU hu)) (max_le (hd u hu) ?_)
  have h1 := h.add_le (x + u) (W.add_mem hx (hU hu)) (-x) (W.neg_mem hx)
  have hs : x + u + -x = u := by abel
  rw [hs, h.apply_neg hx, max_eq_left (hd u hu)] at h1
  exact h1

theorem exists_best_approximation (hS : LocalNormProperties Ω V V v) (hW : HasOrthogonalBasis v μ W) {U : Submodule Ω V} (hU : U ≤ W) {y : V}
    (hy : y ∈ W) : ∃ u ∈ U, ∀ u' ∈ U, μ (y - u) ≤ μ (y - u') := by
  obtain ⟨r, s, e, e', hPowEq3, hWEq8, hNear⟩ := hS.sub μ W U hW hU
  rw [← hWEq8] at hy
  obtain ⟨a, rfl⟩ := IsOrthonormal2.mem_span_of y hy
  have key : ∀ d : Fin r → Ω, ∑ l, a l • Fin.append e e' l - ∑ i, d i • e i =
      ∑ l, (Fin.append (fun i => a (Fin.castAdd s i) - d i) fun i => a (Fin.natAdd r i)) l •
        Fin.append e e' l := by
    intro d
    simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, sub_smul, Finset.sum_sub_distrib]
    abel
  refine ⟨∑ i, a (Fin.castAdd s i) • e i, ?_, fun u' hu' => ?_⟩
  · rw [← hPowEq3]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  rw [← hPowEq3] at hu'
  obtain ⟨c, rfl⟩ := IsOrthonormal2.mem_span_of u' hu'
  have k1_2 := key fun i => a (Fin.castAdd s i)
  beta_reduce at k1_2
  rw [k1_2, key c, hNear, hNear]
  apply Finset.sup_le
  intro l _
  refine Fin.addCases (fun i => ?_) (fun i => ?_) l
  · simp
  · refine le_trans (le_of_eq ?_) (Finset.le_sup (Finset.mem_univ (Fin.natAdd r i)))
    simp

end ArithmeticCore.ValuedFunctionFields.UltrametricNorms
