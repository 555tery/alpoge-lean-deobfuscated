/- Reading edition
Proves that every filtration level contains integer scalars and that powers and finite
products have levels bounded by the corresponding sums of weights.
-/

module
public import P.Arithmetic.F.FilteredChartTreeStatements

public section

namespace ArithmeticCore.FrobeniusProjectiveFiltration.Difference

variable {k A : Type} [CommRing k] [CommRing A] [Algebra k A]

private theorem int_cast_mem_level (F : AlgebraFiltration k A) (n : ℕ) (z : ℤ) :
    (z : A) ∈ F.level n := by
  have hz : (z : A) = (z : k) • (1 : A) := by simp [Algebra.smul_def]
  rw [hz]
  exact F.mono (Nat.zero_le n) (Submodule.smul_mem _ _ F.one_mem)

private theorem pow_mem_level_mul (F : AlgebraFiltration k A) (m : ℕ) (a : A)
    (ha : a ∈ F.level m) : ∀ j : ℕ, a ^ j ∈ F.level (j * m)
  | 0 => by simpa using F.one_mem
  | j + 1 => by
    rw [pow_succ, Nat.succ_mul]
    exact F.mul_mem (pow_mem_level_mul F m a ha j) ha

private theorem prod_mem_level_sum (F : AlgebraFiltration k A) {α : Type} (s : Finset α)
    (f : α → A) (e : α → ℕ) (h : ∀ i ∈ s, f i ∈ F.level (e i)) :
    ∏ i ∈ s, f i ∈ F.level (∑ i ∈ s, e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using F.one_mem
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact F.mul_mem (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem weighted_filtration_closure_laws : weightedFiltrationClosure := fun _ _ _ _ _ F =>
  ⟨int_cast_mem_level F, fun m j a ha => pow_mem_level_mul F m a ha j,
    fun _ s f e h => prod_mem_level_sum F s f e h⟩

end ArithmeticCore.FrobeniusProjectiveFiltration.Difference
