/- Reading edition
Uses induction on total degree to bound filtration levels of a multivariate recurrence
from its coefficient bounds and initial values.
-/

module

public import P.Arithmetic.F.FilteredChartTreeStatements

@[expose] public section

namespace ArithmeticCore.FrobeniusProjectiveFiltration.Difference

private lemma sum_add_single2 {σ : Type} [Fintype σ] [DecidableEq σ] (β : σ → ℕ) (c : σ)
    (i : ℕ) : ∑ d, (β + Pi.single c i : σ → ℕ) d = ∑ d, β d + i := by
  simp [Finset.sum_add_distrib]

private lemma sub_single_add_single_of_le {σ : Type} [DecidableEq σ] (β : σ → ℕ) (c : σ) (m : ℕ)
    (h : m ≤ β c) : β - Pi.single c m + Pi.single c m = β := by
  ext d
  by_cases hd : d = c
  · subst hd
    simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
    omega
  · simp [Pi.single_eq_of_ne hd]

theorem filtration_bound_of_recurrence : filteredRecurrenceBound := by
  intro k B _ _ _ G σ _ _ n χ τ c₀ c₁ hχ hrec hbase
  suffices key : ∀ m (β : σ → ℕ), ∑ c, β c = m → τ β ∈ G.level (c₁ + c₀ * m) from
    fun β => key _ β rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro β hβ
  by_cases h : ∀ c, β c < n c
  · exact G.mono (Nat.le_add_right _ _) (hbase β h)
  simp only [not_forall, not_lt] at h
  obtain ⟨c, hc⟩ := h
  set β' := β - Pi.single c (n c)
  have hm : ∑ d, β' d + n c = m := by
    rw [← sum_add_single2, sub_single_add_single_of_le β c _ hc, hβ]
  rw [← sub_single_add_single_of_le β c _ hc, hrec]
  refine neg_mem (Submodule.sum_mem _ fun i hi => ?_)
  rw [Finset.mem_range] at hi
  have hlt : ∑ d, (β' + Pi.single c i : σ → ℕ) d < m := by
    rw [sum_add_single2]
    omega
  refine G.mono ?_ (G.mul_mem (hχ c i hi) (ih _ hlt _ rfl))
  rw [sum_add_single2]
  have : c₀ * (∑ d, β' d + i + 1) ≤ c₀ * m := Nat.mul_le_mul_left _ (by omega)
  nlinarith

end ArithmeticCore.FrobeniusProjectiveFiltration.Difference
