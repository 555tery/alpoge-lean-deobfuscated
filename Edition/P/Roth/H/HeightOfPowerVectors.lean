/- Reading edition
Computes local suprema for vectors of successive powers and proves that their form height
equals the exponent bound times the scalar height.
-/

module
public import P.Roth.P.PolynomialApproximationEstimates

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open NumberField

private theorem iSup_eq_of_attained_upper_bound {ι : Type} [Finite ι] {g : ι → ℝ} {M : ℝ} (hle : ∀ i, g i ≤ M)
    (i₀ : ι) (h : g i₀ = M) : ⨆ i, g i = M := by
  haveI : Nonempty ι := ⟨i₀⟩
  refine le_antisymm (ciSup_le hle) ?_
  rw [← h]
  exact Finite.le_ciSup_of_le i₀ le_rfl

variable {K : Type} [Field K]

private theorem iSup_cons_one_powers (f : K → ℝ) (k : ℕ) (α : K) (h1 : f 1 = 1)
    (hp : ∀ j : ℕ, f (α ^ j) = f α ^ j) (h0 : 0 ≤ f α) :
    ⨆ i : Fin (k + 1 + 1), f ((Fin.cons 1 (powerVector k α) : Fin (k + 1 + 1) → K) i) = max (f α) 1 ^ k := by
  have hM : 1 ≤ max (f α) 1 := le_max_right _ _
  have hle : ∀ i : Fin (k + 1 + 1), f ((Fin.cons 1 (powerVector k α) : Fin (k + 1 + 1) → K) i) ≤ max (f α) 1 ^ k := by
    intro i
    cases i using Fin.cases with
    | zero =>
      rw [Fin.cons_zero, h1]
      exact one_le_pow₀ hM
    | succ j =>
      rw [Fin.cons_succ]
      show f (α ^ (j : ℕ)) ≤ _
      rw [hp]
      calc f α ^ (j : ℕ) ≤ max (f α) 1 ^ (j : ℕ) := pow_le_pow_left₀ h0 (le_max_left _ _) _
        _ ≤ max (f α) 1 ^ k := pow_le_pow_right₀ hM (Nat.lt_succ_iff.mp j.isLt)
  rcases le_total (f α) 1 with hα | hα
  · refine iSup_eq_of_attained_upper_bound hle 0 ?_
    rw [Fin.cons_zero, h1, max_eq_right hα, one_pow]
  · refine iSup_eq_of_attained_upper_bound hle (Fin.last k).succ ?_
    rw [Fin.cons_succ]
    show f (α ^ ((Fin.last k : Fin (k + 1)) : ℕ)) = _
    rw [Fin.val_last, hp, max_eq_left hα]

private theorem iSup_cons_one_singleton (f : K → ℝ) (α : K) (h1 : f 1 = 1) :
    ⨆ i : Fin (1 + 1), f ((Fin.cons 1 ![α] : Fin (1 + 1) → K) i) = max (f α) 1 := by
  have hle : ∀ i : Fin (1 + 1), f ((Fin.cons 1 ![α] : Fin (1 + 1) → K) i) ≤ max (f α) 1 := by
    intro i
    cases i using Fin.cases with
    | zero =>
      rw [Fin.cons_zero, h1]
      exact le_max_right _ _
    | succ j =>
      rw [Fin.cons_succ, Subsingleton.elim j 0]
      exact le_max_left _ _
  rcases le_total (f α) 1 with hα | hα
  · refine iSup_eq_of_attained_upper_bound hle 0 ?_
    rw [Fin.cons_zero, h1, max_eq_right hα]
  · refine iSup_eq_of_attained_upper_bound hle (0 : Fin 1).succ ?_
    rw [Fin.cons_succ, max_eq_left hα]
    rfl

private theorem has_finite_mul_support_max_place_one [NumberField K] (α : K) :
    (fun v : FinitePlace K => max (v α) 1).HasFiniteMulSupport := by
  rcases eq_or_ne α 0 with h0 | h0
  · simp only [h0, map_zero, max_eq_right (zero_le_one : (0 : ℝ) ≤ 1)]
    exact Function.hasFiniteMulSupport_one
  · exact (FinitePlace.hasFiniteMulSupport h0).max Function.hasFiniteMulSupport_one

theorem relative_height_power_vector [NumberField K] (k : ℕ) (α : K) :
    relativeMultiplicativeHeight (Fin.cons 1 (powerVector k α) : Fin (k + 1 + 1) →
        K) = relativeMultiplicativeHeight (Fin.cons 1 ![α] : Fin (1 + 1) → K) ^ k := by
  have hI : ∀ w : InfinitePlace K,
      infiniteNorm2 w (Fin.cons 1 (powerVector k α) : Fin (k + 1 + 1) → K) = max (w α) 1 ^ k := fun w =>
    iSup_cons_one_powers w k α (map_one w) (map_pow w α) (apply_nonneg w α)
  have hI1 : ∀ w : InfinitePlace K, infiniteNorm2 w (Fin.cons 1 ![α] : Fin (1 + 1) → K) = max (w α) 1 := fun w =>
    iSup_cons_one_singleton w α (map_one w)
  have hF : ∀ v : FinitePlace K,
      finiteNorm2 v (Fin.cons 1 (powerVector k α) : Fin (k + 1 + 1) → K) = max (v α) 1 ^ k := fun v =>
    iSup_cons_one_powers v k α (map_one v) (map_pow v α) (apply_nonneg v α)
  have hOneLeF : ∀ v : FinitePlace K, finiteNorm2 v (Fin.cons 1 ![α] : Fin (1 + 1) → K) = max (v α) 1 := fun v =>
    iSup_cons_one_singleton v α (map_one v)
  unfold relativeMultiplicativeHeight
  simp only [hI, hI1, hF, hOneLeF]
  rw [mul_pow, finprod_pow (has_finite_mul_support_max_place_one α), ← Finset.prod_pow]
  congr 1
  refine Finset.prod_congr rfl fun w _ => ?_
  ring

theorem form_height_power_vector [NumberField K] (k : ℕ) (α : K) : formHeight2 (powerVector k α) = k * formHeight2 ![α] := by
  unfold formHeight2 absoluteLogProjectiveHeight
  rw [relative_height_power_vector, Real.log_pow]
  ring

theorem power_vector_height_bound : PowerVectorHeightBound := fun _ _ _ k α => (form_height_power_vector k α).le

end ArithmeticCore.Roth2.Subspace2
