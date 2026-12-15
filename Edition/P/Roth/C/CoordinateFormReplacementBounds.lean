/- Reading edition
Shows that replacing one coordinate form by a form with nonzero corresponding coefficient
preserves independence and gives explicit height and evaluation product bounds.
-/

module
public import P.Roth.L.LinearFormReductionStatements
public import P.Roth.B.BasicHeightLowerBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open NumberField

variable {F : Type} [Field F] [NumberField F]

theorem one_le_infiniteNorm_cons_one (w : InfinitePlace F) {m : ℕ} (l : Fin m → F) :
    1 ≤ infiniteNorm2 w (Fin.cons 1 l : Fin (m + 1) → F) := by
  unfold infiniteNorm2
  refine le_ciSup_of_le (Set.finite_range _).bddAbove 0 ?_
  simp

theorem one_le_finiteNorm_cons_one (v : FinitePlace F) {m : ℕ} (l : Fin m → F) :
    1 ≤ finiteNorm2 v (Fin.cons 1 l : Fin (m + 1) → F) := by
  unfold finiteNorm2
  refine le_ciSup_of_le (Set.finite_range _).bddAbove 0 ?_
  simp

theorem one_le_relativeLogHeight_cons_one {m : ℕ} (l : Fin m → F) : 1 ≤ relativeMultiplicativeHeight (Fin.cons 1 l :
    Fin (m + 1) → F) := by
  unfold relativeMultiplicativeHeight
  have h1 : 1 ≤ ∏ w : InfinitePlace F, infiniteNorm2 w (Fin.cons 1 l : Fin (m + 1) → F) ^ w.mult :=
    Finset.one_le_prod₀ fun w _ => one_le_pow₀ (one_le_infiniteNorm_cons_one w l)
  have h2 : 1 ≤ ∏ᶠ v : FinitePlace F, finiteNorm2 v (Fin.cons 1 l : Fin (m + 1) → F) :=
    finprod_induction (fun y : ℝ => 1 ≤ y) le_rfl
      (fun _ _ hx hy => one_le_mul_of_one_le_of_one_le hx hy) (fun v => one_le_finiteNorm_cons_one v l)
  exact one_le_mul_of_one_le_of_one_le h1 h2

theorem infinite_norm_cons_one_single (w : InfinitePlace F) {m : ℕ} (j : Fin m) :
    infiniteNorm2 w (Fin.cons 1 (Pi.single j 1) : Fin (m + 1) → F) = 1 := by
  refine le_antisymm ?_ (one_le_infiniteNorm_cons_one w _)
  unfold infiniteNorm2
  refine ciSup_le fun i => ?_
  refine Fin.cases ?_ (fun k => ?_) i
  · simp
  · by_cases h : k = j
    · subst h; simp
    · simp [Pi.single_apply, h]

theorem finite_norm_cons_one_single (v : FinitePlace F) {m : ℕ} (j : Fin m) :
    finiteNorm2 v (Fin.cons 1 (Pi.single j 1) : Fin (m + 1) → F) = 1 := by
  refine le_antisymm ?_ (one_le_finiteNorm_cons_one v _)
  unfold finiteNorm2
  refine ciSup_le fun i => ?_
  refine Fin.cases ?_ (fun k => ?_) i
  · simp
  · by_cases h : k = j
    · subst h; simp
    · simp [Pi.single_apply, h]

theorem formHeight_single_one {m : ℕ} (j : Fin m) : formHeight2 (Pi.single j 1 : Fin m → F) = 0 := by
  unfold formHeight2 absoluteLogProjectiveHeight relativeMultiplicativeHeight
  simp [infinite_norm_cons_one_single, finite_norm_cons_one_single]

theorem list_height_coordinate_extension {n : ℕ} (α : Fin n → F) : listHeight2 (augmentedCoordinateForms α) = formHeight2 α := by
  unfold listHeight2
  refine le_antisymm (ciSup_le fun r => ?_)
    (le_ciSup_of_le (Set.finite_range _).bddAbove 0 (by simp [augmentedCoordinateForms]))
  refine Fin.cases ?_ (fun j => ?_) r
  · simp [augmentedCoordinateForms]
  · simp only [augmentedCoordinateForms, Fin.cons_succ]
    rw [formHeight_single_one]
    exact form_height_nonneg α

theorem coordinate_extension_bound_eq {n : ℕ} (α : Fin n → F) : formsComplexity (augmentedCoordinateForms α) =
    formHeightWithDiscriminant α := by
  unfold formsComplexity formHeightWithDiscriminant
  rw [list_height_coordinate_extension]

theorem selected_form_at_pivot {n : ℕ} (α : Fin n → F) (i₀ : Fin n) :
    augmentedCoordinateForms α (pivotFormIndex i₀ i₀) = α := by
  simp [augmentedCoordinateForms, pivotFormIndex]

theorem selected_form_away_from_pivot {n : ℕ} (α : Fin n → F) {i₀ i : Fin n} (h : i ≠ i₀) :
    augmentedCoordinateForms α (pivotFormIndex i₀ i) = Pi.single i 1 := by
  simp [augmentedCoordinateForms, pivotFormIndex, h]

theorem selected_forms_linear_independent {n : ℕ} (α : Fin n → F) (i₀ : Fin n) (h : α i₀ ≠ 0) :
    LinearIndependent F (fun i => augmentedCoordinateForms α (pivotFormIndex i₀ i)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have key : ∀ k, ∑ i, c i * augmentedCoordinateForms α (pivotFormIndex i₀ i) k = 0 := by
    intro k
    have hk := congrFun hc k
    rw [Finset.sum_apply] at hk
    simpa only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using hk
  have hc0 : c i₀ = 0 := by
    have h1 := key i₀
    have hs : ∑ i, c i * augmentedCoordinateForms α (pivotFormIndex i₀ i) i₀ = c i₀ * α i₀ := by
      rw [Finset.sum_eq_single i₀, selected_form_at_pivot]
      · intro i _ hi
        rw [selected_form_away_from_pivot α hi, Pi.single_apply, if_neg (Ne.symm hi), mul_zero]
      · intro hn; exact absurd (Finset.mem_univ i₀) hn
    rw [hs] at h1
    exact (mul_eq_zero.mp h1).resolve_right h
  intro i
  by_cases hi : i = i₀
  · rw [hi]; exact hc0
  · have h1 := key i
    have hs : ∑ k, c k * augmentedCoordinateForms α (pivotFormIndex i₀ k) i = c i := by
      rw [Finset.sum_eq_single i, selected_form_away_from_pivot α hi, Pi.single_apply, if_pos rfl,
        mul_one]
      · intro k _ hk
        by_cases hkReal : k = i₀
        · rw [hkReal, hc0, zero_mul]
        · rw [selected_form_away_from_pivot α hkReal, Pi.single_apply, if_neg (Ne.symm hk), mul_zero]
      · intro hn; exact absurd (Finset.mem_univ i) hn
    rw [hs] at h1
    exact h1

theorem embedded_coordinate_eval (σ : F →+* ℂ) {n : ℕ} (i : Fin n) (x : Fin n → ℤ) :
    ∑ j, σ ((Pi.single i 1 : Fin n → F) j) * (x j : ℂ) = x i := by
  classical
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    rw [Pi.single_apply, if_neg hj, map_zero, zero_mul]
  · intro hn; exact absurd (Finset.mem_univ i) hn

theorem abs_le_intSupNorm {n : ℕ} (x : Fin n → ℤ) (i : Fin n) : |(x i : ℝ)| ≤ intSupNorm x := by
  unfold intSupNorm
  exact le_ciSup (Set.finite_range fun k => |(x k : ℝ)|).bddAbove i

theorem selected_forms_eval_prod_le {n : ℕ} (α : Fin n → F) (i₀ : Fin n) (σ : F →+* ℂ) (x : Fin n → ℤ) :
    ∏ i : Fin n, ‖∑ j : Fin n, σ (augmentedCoordinateForms α (pivotFormIndex i₀ i) j) * (x j : ℂ)‖ ≤
      ‖∑ j, σ (α j) * (x j : ℂ)‖ * intSupNorm x ^ (n - 1) := by
  classical
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
  simp only [selected_form_at_pivot]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  calc ∏ i ∈ Finset.univ.erase i₀, ‖∑ j : Fin n, σ (augmentedCoordinateForms α (pivotFormIndex i₀ i) j) * (x j : ℂ)‖
      ≤ ∏ _i ∈ Finset.univ.erase i₀, intSupNorm x := by
        refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i hi => ?_)
        rw [selected_form_away_from_pivot α (Finset.ne_of_mem_erase hi), embedded_coordinate_eval,
          Complex.norm_intCast]
        exact abs_le_intSupNorm x i
    _ = intSupNorm x ^ (n - 1) := by
        rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          Fintype.card_fin]

theorem coordinate_replacement_bounds : PivotFormSystemStatement := fun _ _ _ _ α i₀ h =>
  ⟨selected_forms_linear_independent α i₀ h, coordinate_extension_bound_eq α, fun σ x => selected_forms_eval_prod_le α i₀ σ x⟩

end ArithmeticCore.Roth2.Subspace2
