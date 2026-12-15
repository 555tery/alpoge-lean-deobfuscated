/- Reading edition
Splits a finitely supported sum over infinite and finite places and bounds it by a
selected logarithmic sum plus a degree-dependent error.
-/

module
public import P.Arithmetic.P.PairToAtlasTransferStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.Complete2.PairInequalityTransfer
open StatementData NumberField Height Module ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Main7 ArithmeticCore.V.Main7.HeightTransfer2

private theorem finsum_sum_type {α β : Type} (f : α ⊕ β → ℝ) (hf : f.support.Finite) :
    ∑ᶠ x, f x = ∑ᶠ a, f (.inl a) + ∑ᶠ b, f (.inr b) := by
  rw [← finsum_mem_univ, ← Set.range_inl_union_range_inr,
    finsum_mem_union' Set.isCompl_range_inl_range_inr.disjoint (hf.inter_of_right _) (hf.inter_of_right _),
    finsum_mem_range Sum.inl_injective, finsum_mem_range Sum.inr_injective]

theorem finsum_le_place_log_sum_add_error (hPL : ProductFormulaProperties) {F B ι : Type} [Field F] [NumberField F] [Finite B] [Finite ι]
    (j : B → F) (u : B → ι → F) (hj : ∀ β, j β ≠ 0) (hu : ∀ β i, u β i ≠ 0) (c : IndexSet F → B) (N : ℕ+)
    (ℓ : IndexSet F → ℝ) (hℓ : ℓ.support.Finite)
    (h : ∀ w, ℓ w ≤ Real.log (w.norm (j (c w))) - nonUnitLogNorm w (u (c w)) + Real.log (w.bound N)) :
    ∑ᶠ w, ℓ w ≤ placeLogSum j u (fun v => c (.inl v)) (fun v => c (.inr v)) + 2 * finrank ℚ F * Real.log (N : ℕ) := by
  classical
  obtain ⟨-, -, hfin, hsum, -⟩ := hPL F
  let A : IndexSet F → ℝ := fun w => Real.log (w.norm (j (c w))) - nonUnitLogNorm w (u (c w))
  let logBound : IndexSet F → ℝ := fun w => Real.log (w.bound N)
  have hASuppFinite : A.support.Finite := by
    refine (Set.finite_iUnion fun β : B => (hfin _ (hj β)).1.union
      (Set.finite_iUnion fun i : ι => (hfin _ (hu β i)).1)).subset ?_
    intro w hw
    simp only [Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq]
    refine ⟨c w, ?_⟩
    by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2⟩ := hcon
    exact hw (by simp [A, nonUnitLogNorm, h1, h2])
  have hN : ((N : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.mpr N.ne_zero
  have hSuppFinite2 : logBound.support.Finite := by
    refine (hfin _ hN).1.subset fun w hw => ?_
    simp only [Set.mem_ofPred_eq]
    intro h1
    exact hw (by simp [logBound, IndexSet.bound, h1])
  have hframe : ∑ᶠ w, A w = placeLogSum j u (fun v => c (.inl v)) (fun v => c (.inr v)) := by
    rw [finsum_sum_type A hASuppFinite, finsum_eq_sum_of_fintype]
    unfold placeLogSum
    congr 1
    · refine Finset.sum_congr rfl fun v _ => ?_
      have hc (x : ι → F) : nonUnitLogNorm (.inl v : IndexSet F) x = 0 := by
        unfold nonUnitLogNorm
        split <;> rfl
      simp [A, hc, IndexSet.norm, Real.log_pow]
  calc ∑ᶠ w, ℓ w ≤ ∑ᶠ w, (A w + logBound w) :=
        finsum_le_finsum hℓ ((hASuppFinite.union hSuppFinite2).subset (Function.support_add A logBound)) fun w => h w
    _ = ∑ᶠ w, A w + ∑ᶠ w, logBound w := finsum_add_distrib hASuppFinite hSuppFinite2
    _ = _ := by rw [hframe, hsum N]

end ArithmeticCore.Complete2.PairInequalityTransfer
