/- Reading edition
Computes sums and tails of single spikes and prefix weights, then bounds their difference
in the quadratic form with kernel min(j,j′) + 1.
-/

module

public import P.Auxiliary.L.LevelWeightsAndLocalPairingConditions

@[expose] public section

open scoped NNReal BigOperators

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm.ScaleChainCancellation

variable {n : ℕ} (o : Fin n)

theorem sum_spike_mul (t : ℝ≥0) (f : Fin n → ℝ) : ∑ j, (levelWeight o t j : ℝ) * f j = t * f o := by
  simp [levelWeight, apply_ite NNReal.toReal]

theorem tail_sum_spike (t : ℝ≥0) (l : ℕ) : level2 (levelWeight o t) l = if l ≤ (o : ℕ) then t else 0 := by
  rw [level2, Finset.sum_eq_single o (fun j _ hj => by simp [levelWeight, hj]) (by simp)]
  simp [levelWeight]

theorem prefix_weight_succ (i : ℕ) : prefixWeight o (i + 1) = prefixWeight o i + levelWeight o 1 := by
  funext j
  simp only [prefixWeight, levelWeight, Pi.add_apply]
  split_ifs <;> simp

theorem tail_sum_prefix_eq_zero_of_lt (i : ℕ) {l : ℕ} (h : (o : ℕ) < l) : level2 (prefixWeight o i) l = 0 := by
  refine Finset.sum_eq_zero fun j _ => ?_
  simp only [prefixWeight, Fin.ext_iff, Fin.lt_def]
  split_ifs <;> first | omega | rfl

theorem prefix_sub_spike_eq_indicator (i : ℕ) (j : Fin n) : (prefixWeight o i j : ℝ) - levelWeight o i j =
    if (j : ℕ) < o then 1 else 0 := by
  simp only [prefixWeight, levelWeight, Fin.ext_iff, Fin.lt_def]
  split_ifs <;> first | omega | simp

private theorem sum_fin_lt_eq_sum_range (f : ℕ → ℝ) :
    ∑ j : Fin n, (if (j : ℕ) < o then f j else 0) = ∑ j ∈ Finset.range o, f j := by
  rw [Fin.sum_univ_eq_sum_range fun j => if j < (o : ℕ) then f j else 0, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

theorem prefix_sub_spike_quadratic_le (i : ℕ) : ∑ j : Fin n, ∑ j' : Fin n,
    ((prefixWeight o i j : ℝ) - levelWeight o i j) * (prefixWeight o i j' - levelWeight o i j') * (min (j :
        ℕ) j' + 1) ≤ (o : ℕ) ^ 2 * n / 2 := by
  have inner : ∀ j : Fin n, ∑ j' : Fin n,
      ((prefixWeight o i j : ℝ) - levelWeight o i j) * (prefixWeight o i j' - levelWeight o i j') * (min (j : ℕ) j' + 1) =
      if (j : ℕ) < o then ∑ j' ∈ Finset.range o, ((min (j : ℕ) j' : ℕ) + 1 : ℝ) else 0 := fun j => by
    rw [← sum_fin_lt_eq_sum_range]
    simp only [prefix_sub_spike_eq_indicator]
    split_ifs <;> simp
  simp only [inner]
  rw [sum_fin_lt_eq_sum_range o fun j => ∑ j' ∈ Finset.range o, ((min j j' : ℕ) + 1 : ℝ), sum_min_add_one]
  have hn : ((o : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast o.2
  rcases (o : ℕ).eq_zero_or_pos with h | h
  · simp [h]
  · have h1 : (1 : ℝ) ≤ (o : ℕ) := by exact_mod_cast h
    have h₂ : ((o : ℕ) : ℝ) ^ 2 * ((o : ℕ) + 1) ≤ (o : ℕ) ^ 2 * n := by gcongr
    have h₃ : 0 ≤ ((o : ℕ) : ℝ) * ((o : ℕ) + 1) * ((o : ℕ) - 1) := by
      have := sub_nonneg.2 h1
      positivity
    linarith

end AuxiliaryTheory.EffectiveMixedShimuraModelForm.ScaleChainCancellation
