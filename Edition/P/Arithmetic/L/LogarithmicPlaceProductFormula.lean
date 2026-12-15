/- Reading edition
Splits sums into infinite and finite places and proves that a nonzero field element has
norm one almost everywhere and logarithmic norm sum zero.
-/

module
public import P.Arithmetic.S.SmoothProperVarietiesAndHeights

@[expose] public section

noncomputable section
namespace ArithmeticCore.Complete2.ProductFormulaProperties
open NumberField Module ArithmeticCore.Complete2

variable {F : Type} [Field F] [NumberField F]
theorem finsum_places_eq_sum_add_finsum {M : Type} [AddCommMonoid M] (f : IndexSet F → M) (hf : (fun v : FinitePlace F =>
    f (.inr v)).support.Finite) :
    ∑ᶠ w, f w = ∑ v : InfinitePlace F, f (.inl v) + ∑ᶠ v : FinitePlace F, f (.inr v) := by
  classical
  have hsub : Function.support f ⊆ ((Finset.univ : Finset (InfinitePlace F)).disjSum hf.toFinset : Set (IndexSet F)) := by
    rintro (v | v) hWitness
    · simp
    · simpa using hWitness
  rw [finsum_eq_sum_of_support_subset f hsub, Finset.sum_disjSum, finsum_eq_sum_of_support_subset _
    (s := hf.toFinset) (by simp)]

theorem finite_places_norm_ne_one {x : F} (hx : x ≠ 0) : {w : IndexSet F | w.norm x ≠ 1}.Finite := by
  refine ((Set.finite_range (Sum.inl : InfinitePlace F → IndexSet F)).union
    ((FinitePlace.hasFiniteMulSupport hx).image Sum.inr)).subset ?_
  rintro (v | v) hWitness
  · exact Or.inl ⟨v, rfl⟩
  · exact Or.inr ⟨v, hWitness, rfl⟩

theorem finsum_log_norm_eq_zero {x : F} (hx : x ≠ 0) : ∑ᶠ w : IndexSet F, Real.log (w.norm x) = 0 := by
  have hpos : ∀ v : FinitePlace F, 0 < v x := fun v => FinitePlace.pos_iff.2 hx
  have hfin : (fun v : FinitePlace F => Real.log (IndexSet.norm (Sum.inr v) x)).support.Finite := by
    refine (FinitePlace.hasFiniteMulSupport hx).subset fun v hWitness => ?_
    simp only [Function.mem_support, Function.mem_mulSupport] at hWitness ⊢
    intro h
    exact hWitness (by simp [IndexSet.norm, h])
  rw [finsum_places_eq_sum_add_finsum _ hfin]
  simp only [IndexSet.norm]
  rw [← Real.log_finprod hpos, ← Real.log_prod fun v _ => (pow_pos (InfinitePlace.pos_iff.2 hx) _).ne',
    ← Real.log_mul (Finset.prod_pos fun v _ => pow_pos (InfinitePlace.pos_iff.2 hx) _).ne'
      (finprod_ne_zero fun v => (hpos v).ne'), prod_abs_eq_one hx, Real.log_one]
end ArithmeticCore.Complete2.ProductFormulaProperties
