/- Reading edition
Uses the total logarithmic place bound to control finite partial sums and differences of
global sums under pointwise error estimates.
-/

module
public import P.Arithmetic.A.ArithmeticReductionStatements
public import P.Arithmetic.L.LocalRingsAndPointEvaluation

@[expose] public section

noncomputable section
namespace ArithmeticCore.Complete2.AtlasMainInequalityReduction
open NumberField Module TopologicalSpace ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.SchemeSetting2
    ArithmeticCore.Complete2 Variety2

private lemma log_bound_support_and_sum (hL : ProductFormulaProperties) {F : Type} [Field F] [NumberField F] (N : ℕ+) :
    (∀ w : IndexSet F, 0 ≤ Real.log (w.bound N)) ∧ (Function.support fun w : IndexSet F => Real.log (w.bound N)).Finite ∧
      ∑ᶠ w : IndexSet F, Real.log (w.bound N) = 2 * finrank ℚ F * Real.log (N : ℕ) := by
  obtain ⟨-, h2, h3, h4, -⟩ := hL F
  refine ⟨fun w => Real.log_nonneg (h2 w N N).1, ?_, h4 N⟩
  have hN : ((N : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.mpr N.ne_zero
  refine (h3 _ hN).1.subset fun w hw => ?_
  simp only [Function.mem_support, Set.mem_ofPred_eq] at hw ⊢
  intro h1
  apply hw
  simp [IndexSet.bound, h1]

theorem sum_log_bound_le (hL : ProductFormulaProperties) {F : Type} [Field F] [NumberField F] (N : ℕ+) (T : Finset (IndexSet F)) :
    ∑ w ∈ T, Real.log (w.bound N) ≤ 2 * finrank ℚ F * Real.log (N : ℕ) := by
  classical
  obtain ⟨h0, hfin, hsum⟩ := log_bound_support_and_sum hL (F := F) N
  rw [← hsum, finsum_eq_sum_of_support_subset _ (s := T ∪ hfin.toFinset) (fun w hw => by
    rw [Finset.mem_coe, Finset.mem_union]; exact Or.inr (hfin.mem_toFinset.mpr hw))]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun w _ _ => h0 w

theorem finite_support_and_finsum_error (hL : ProductFormulaProperties) {F : Type} [Field F] [NumberField F]
    (N : ℕ+) (l f : IndexSet F → ℝ)
    (hf : f.support.Finite) (h : ∀ w, |l w - f w| ≤ Real.log (w.bound N)) :
    l.support.Finite ∧ |∑ᶠ w, l w - ∑ᶠ w, f w| ≤ 2 * finrank ℚ F * Real.log (N : ℕ) := by
  classical
  obtain ⟨-, hfin, hsum⟩ := log_bound_support_and_sum hL (F := F) N
  have hS := hf.union hfin
  have hl : l.support ⊆ f.support ∪ Function.support fun w : IndexSet F => Real.log (w.bound N) := by
    intro w hw
    by_contra hc
    simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hc
    have hw' := h w
    rw [hc.1, hc.2, sub_zero] at hw'
    exact hw (abs_nonpos_iff.mp hw')
  refine ⟨hS.subset hl, ?_⟩
  rw [← hsum, finsum_eq_sum_of_support_subset l (s := hS.toFinset) (by rw [Set.Finite.coe_toFinset]; exact hl),
    finsum_eq_sum_of_support_subset f (s := hS.toFinset) (by rw [Set.Finite.coe_toFinset]; exact Set.subset_union_left),
    finsum_eq_sum_of_support_subset _ (s := hS.toFinset) (by rw [Set.Finite.coe_toFinset]; exact Set.subset_union_right),
    ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w _ => h w)

end ArithmeticCore.Complete2.AtlasMainInequalityReduction
