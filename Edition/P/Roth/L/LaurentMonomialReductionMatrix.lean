/- Reading edition
Constructs a polynomial matrix by recursively reducing Laurent monomials, bounds its entry
degrees and proves its evaluation identity and compatibility with coefficient maps.
-/

import P.Roth.R.RecurrenceZeroPeriodicityConstants

noncomputable section

namespace ArithmeticCore.Roth2.Positivity2

open ArithmeticCore.Roth2.Subspace2 Polynomial

private theorem monomial_eval_add {s : ℕ} {x : Fin s → ℂ} (hx : ∀ j, x j ≠ 0)
    (v w : Fin s → ℤ) : monomialEval x (v + w) = monomialEval x v * monomialEval x w := by
  simp only [monomialEval, Pi.add_apply, zpow_add₀ (hx _), Finset.prod_mul_distrib]

private theorem monomial_eval_single {s : ℕ} (x : Fin s → ℂ) (j : Fin s) (k : ℤ) :
    monomialEval x (Pi.single j k) = x j ^ k := by
  unfold monomialEval
  rw [Finset.prod_eq_single j]
  · simp
  · intro l _ hl
    simp [Pi.single_eq_of_ne hl]
  · simp

private def coordinateExcess (D : ℕ) (t : ℤ) : ℤ := max 0 (2 * |t| - D)

private def totalExcess {s : ℕ} (D : ℕ) (v : Fin s → ℤ) : ℤ := ∑ j, coordinateExcess D (v j)

private def outOfBoxCount {s : ℕ} (D : ℕ) (v : Fin s → ℤ) : ℤ :=
  ((Finset.univ.filter fun j => ¬(-(D : ℤ) ≤ v j ∧ v j < D)).card : ℤ)

private def reductionMeasure {s : ℕ} (D : ℕ) (v : Fin s → ℤ) : ℤ :=
  totalExcess D v * (s + 1) + outOfBoxCount D v

private theorem coordinate_excess_nonneg (D : ℕ) (t : ℤ) : 0 ≤ coordinateExcess D t := le_max_left _ _

private theorem total_excess_nonneg {s : ℕ} (D : ℕ) (v : Fin s → ℤ) : 0 ≤ totalExcess D v :=
  Finset.sum_nonneg fun j _ => coordinate_excess_nonneg D (v j)

private theorem outside_box_count_le {s : ℕ} (D : ℕ) (v : Fin s → ℤ) : outOfBoxCount D v ≤ s := by
  unfold outOfBoxCount
  have := Finset.card_filter_le (Finset.univ : Finset (Fin s))
    (fun j => ¬(-(D : ℤ) ≤ v j ∧ v j < D))
  simp only [Finset.card_univ, Fintype.card_fin] at this
  exact_mod_cast this

private theorem reduction_measure_nonneg {s : ℕ} (D : ℕ) (v : Fin s → ℤ) :
    0 ≤ reductionMeasure D v := by
  unfold reductionMeasure outOfBoxCount
  have := total_excess_nonneg D v
  positivity

private theorem total_excess_le_of_coordinate_bounds {s : ℕ} (D : ℕ) (v w : Fin s → ℤ) (j : Fin s) (a b : ℤ)
    (hle : ∀ l, coordinateExcess D (w l) ≤ coordinateExcess D (v l) + b - if l = j then a else 0) :
    totalExcess D w ≤ totalExcess D v + s * b - a := by
  unfold totalExcess
  calc ∑ l, coordinateExcess D (w l) ≤ ∑ l, (coordinateExcess D (v l) + b - if l = j then a else 0) :=
        Finset.sum_le_sum fun l _ => hle l
    _ = _ := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp

private theorem reduction_measure_lt_of_total_excess_lt {s : ℕ} (D : ℕ) (v w : Fin s → ℤ)
    (h : totalExcess D w + 1 ≤ totalExcess D v) : reductionMeasure D w < reductionMeasure D v := by
  unfold reductionMeasure
  have h1 := outside_box_count_le D w
  have h2 : 0 ≤ outOfBoxCount D v := by unfold outOfBoxCount; positivity
  have h3 : totalExcess D w * (s + 1) ≤ (totalExcess D v - 1) * (s + 1) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  nlinarith

private theorem coordinate_excess_sub_two_mul_le2 (D : ℕ) (t : ℤ) (ht : (D : ℤ) ≤ t) :
    coordinateExcess D (t + -(2 * D : ℤ)) ≤ coordinateExcess D t + 0 - 0 := by
  unfold coordinateExcess
  rcases abs_cases t with h | h <;> rcases abs_cases (t + -(2 * D : ℤ)) with h' | h' <;> omega

private theorem coordinate_excess_sub_two_mul_le (D : ℕ) (t : ℤ) (hD : 1 ≤ D) (ht : 2 * (D : ℤ) ≤ t) :
    coordinateExcess D (t + -(2 * D : ℤ)) ≤ coordinateExcess D t + 0 - 1 := by
  unfold coordinateExcess
  rcases abs_cases t with h | h <;> rcases abs_cases (t + -(2 * D : ℤ)) with h' | h' <;> omega

private theorem coordinate_excess_add_two_mul_le (D : ℕ) (t : ℤ) (ht : t < -(D : ℤ)) :
    coordinateExcess D (t + (2 * D : ℤ)) ≤ coordinateExcess D t + 0 - 0 := by
  unfold coordinateExcess
  rcases abs_cases t with h | h <;> rcases abs_cases (t + (2 * D : ℤ)) with h' | h' <;> omega

private theorem coordinate_excess_add_two_mul_le_sub_one (D : ℕ) (t : ℤ) (hD : 1 ≤ D) (ht : t < -(2 * D : ℤ)) :
    coordinateExcess D (t + (2 * D : ℤ)) ≤ coordinateExcess D t + 0 - 1 := by
  unfold coordinateExcess
  rcases abs_cases t with h | h <;> rcases abs_cases (t + (2 * D : ℤ)) with h' | h' <;> omega

private theorem coordinate_excess_sub_shift_le (D D₀ : ℕ) (t f : ℤ) (ht : (D : ℤ) ≤ t) (hf : |f| ≤ D₀) :
    coordinateExcess D (t + -(D : ℤ) + f) ≤ coordinateExcess D t + 2 * D₀ - D := by
  unfold coordinateExcess
  rcases abs_cases f with hf' | hf' <;> rcases abs_cases t with h | h <;>
    rcases abs_cases (t + -(D : ℤ) + f) with h' | h' <;> omega

private theorem coordinate_excess_add_shift_le (D D₀ : ℕ) (t f : ℤ) (ht : t < -(D : ℤ)) (hf : |f| ≤ D₀) :
    coordinateExcess D (t + (D : ℤ) + f) ≤ coordinateExcess D t + 2 * D₀ - D := by
  unfold coordinateExcess
  rcases abs_cases f with hf' | hf' <;> rcases abs_cases t with h | h <;>
    rcases abs_cases (t + (D : ℤ) + f) with h' | h' <;> omega

private theorem coordinate_excess_add_le (D D₀ : ℕ) (t f : ℤ) (hf : |f| ≤ D₀) :
    coordinateExcess D (t + f) ≤ coordinateExcess D t + 2 * D₀ - 0 := by
  unfold coordinateExcess
  rcases abs_cases f with hf' | hf' <;> rcases abs_cases t with h | h <;>
    rcases abs_cases (t + f) with h' | h' <;> omega

private theorem reduction_measure_sub_two_mul_lt {s : ℕ} (D : ℕ) (hD : 1 ≤ D) (v : Fin s → ℤ)
    (j : Fin s) (hj : (D : ℤ) ≤ v j) :
    reductionMeasure D (v + Pi.single j (-(2 * D : ℤ))) < reductionMeasure D v := by
  by_cases hIdentity : 2 * (D : ℤ) ≤ v j
  · apply reduction_measure_lt_of_total_excess_lt
    have := total_excess_le_of_coordinate_bounds D v (v + Pi.single j (-(2 * D : ℤ))) j 1 0 (fun l => by
      by_cases hl : l = j
      · subst hl; simpa using coordinate_excess_sub_two_mul_le D (v l) hD hIdentity
      · simp [hl])
    linarith
  · have hΦ := total_excess_le_of_coordinate_bounds D v (v + Pi.single j (-(2 * D : ℤ))) j 0 0 (fun l => by
      by_cases hl : l = j
      · subst hl; simpa using coordinate_excess_sub_two_mul_le2 D (v l) hj
      · simp [hl])
    have hout : outOfBoxCount D (v + Pi.single j (-(2 * D : ℤ))) < outOfBoxCount D v := by
      unfold outOfBoxCount
      have hss : (Finset.univ.filter fun l =>
          ¬(-(D : ℤ) ≤ (v + Pi.single j (-(2 * D : ℤ)) : Fin s → ℤ) l ∧
          (v + Pi.single j (-(2 * D : ℤ)) : Fin s → ℤ) l < D)) ⊂
          Finset.univ.filter fun l => ¬(-(D : ℤ) ≤ v l ∧ v l < D) := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨j, by simp; omega, by simp; omega⟩
        · intro l hl
          by_cases hlj : l = j
          · subst hlj; simp at hl; omega
          · simpa [Pi.single_eq_of_ne hlj] using hl
      exact_mod_cast Finset.card_lt_card hss
    unfold reductionMeasure
    have : totalExcess D (v + Pi.single j (-(2 * D : ℤ))) * (s + 1) ≤ totalExcess D v * (s + 1) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith

private theorem reduction_measure_add_two_mul_lt {s : ℕ} (D : ℕ) (hD : 1 ≤ D) (v : Fin s → ℤ)
    (j : Fin s) (hj : v j < -(D : ℤ)) :
    reductionMeasure D (v + Pi.single j (2 * D : ℤ)) < reductionMeasure D v := by
  by_cases hIdentity : v j < -(2 * D : ℤ)
  · apply reduction_measure_lt_of_total_excess_lt
    have := total_excess_le_of_coordinate_bounds D v (v + Pi.single j (2 * D : ℤ)) j 1 0 (fun l => by
      by_cases hl : l = j
      · subst hl; simpa using coordinate_excess_add_two_mul_le_sub_one D (v l) hD hIdentity
      · simp [hl])
    linarith
  · have hΦ := total_excess_le_of_coordinate_bounds D v (v + Pi.single j (2 * D : ℤ)) j 0 0 (fun l => by
      by_cases hl : l = j
      · subst hl; simpa using coordinate_excess_add_two_mul_le D (v l) hj
      · simp [hl])
    have hout : outOfBoxCount D (v + Pi.single j (2 * D : ℤ)) < outOfBoxCount D v := by
      unfold outOfBoxCount
      have hss : (Finset.univ.filter fun l =>
          ¬(-(D : ℤ) ≤ (v + Pi.single j (2 * D : ℤ) : Fin s → ℤ) l ∧
          (v + Pi.single j (2 * D : ℤ) : Fin s → ℤ) l < D)) ⊂
          Finset.univ.filter fun l => ¬(-(D : ℤ) ≤ v l ∧ v l < D) := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨j, by simp; omega, by simp; omega⟩
        · intro l hl
          by_cases hlj : l = j
          · subst hlj; simp at hl; omega
          · simpa [Pi.single_eq_of_ne hlj] using hl
      exact_mod_cast Finset.card_lt_card hss
    unfold reductionMeasure
    have : totalExcess D (v + Pi.single j (2 * D : ℤ)) * (s + 1) ≤ totalExcess D v * (s + 1) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith

private theorem reduction_measure_sub_shift_lt {s : ℕ} (D D₀ : ℕ) (hD : (D : ℤ) = 2 * s * D₀ + 1)
    (v f : Fin s → ℤ) (j : Fin s) (hj : (D : ℤ) ≤ v j) (hf : ∀ l, |f l| ≤ D₀) :
    reductionMeasure D (v + Pi.single j (-(D : ℤ)) + f) < reductionMeasure D v := by
  apply reduction_measure_lt_of_total_excess_lt
  have := total_excess_le_of_coordinate_bounds D v (v + Pi.single j (-(D : ℤ)) + f) j D (2 * D₀) (fun l => by
    by_cases hl : l = j
    · subst hl; simpa using coordinate_excess_sub_shift_le D D₀ (v l) (f l) hj (hf l)
    · simpa [hl, Pi.single_eq_of_ne hl] using coordinate_excess_add_le D D₀ (v l) (f l) (hf l))
  linarith

private theorem reduction_measure_lt_of_coord_lt_neg {s : ℕ} (D D₀ : ℕ) (hD : (D : ℤ) = 2 * s * D₀ + 1)
    (v f : Fin s → ℤ) (j : Fin s) (hj : v j < -(D : ℤ)) (hf : ∀ l, |f l| ≤ D₀) :
    reductionMeasure D (v + Pi.single j (D : ℤ) + f) < reductionMeasure D v := by
  apply reduction_measure_lt_of_total_excess_lt
  have := total_excess_le_of_coordinate_bounds D v (v + Pi.single j (D : ℤ) + f) j D (2 * D₀) (fun l => by
    by_cases hl : l = j
    · subst hl; simpa using coordinate_excess_add_shift_le D D₀ (v l) (f l) hj (hf l)
    · simpa [hl, Pi.single_eq_of_ne hl] using coordinate_excess_add_le D D₀ (v l) (f l) (hf l))
  linarith

private theorem reduction_measure_lt_monomial_count_bound {s : ℕ} (D₀ : ℕ)
    (a : Fin s → Fin (2 * exponentRange s D₀)) (f : Fin s → ℤ) (hf : ∀ l, |f l| ≤ D₀) :
    reductionMeasure (exponentRange s D₀) (centeredIntegerVector (exponentRange s D₀) a + f) <
      (monomialCountBound s D₀ : ℤ) := by
  have hD : ((exponentRange s D₀ : ℕ) : ℤ) = 2 * s * D₀ + 1 := by simp [exponentRange]
  have hPoint4 : ∀ l, coordinateExcess (exponentRange s D₀) ((centeredIntegerVector (exponentRange s D₀) a + f) l) ≤
      (exponentRange s D₀ : ℤ) + 2 * D₀ := by
    intro l
    have h1 := (a l).isLt
    have h2 := hf l
    simp only [Pi.add_apply, centeredIntegerVector, coordinateExcess]
    rcases abs_cases (f l) with h | h <;>
      rcases abs_cases (((a l : ℕ) : ℤ) - (exponentRange s D₀ : ℤ) + f l) with h' | h' <;> omega
  have hΦ : totalExcess (exponentRange s D₀) (centeredIntegerVector (exponentRange s D₀) a + f) ≤
      s * ((exponentRange s D₀ : ℤ) + 2 * D₀) := by
    unfold totalExcess
    calc _ ≤ ∑ _l : Fin s, ((exponentRange s D₀ : ℤ) + 2 * D₀) := Finset.sum_le_sum fun l _ => hPoint4 l
      _ = _ := by simp
  have hout := outside_box_count_le (exponentRange s D₀) (centeredIntegerVector (exponentRange s D₀) a + f)
  unfold reductionMeasure
  have hmul : totalExcess (exponentRange s D₀) (centeredIntegerVector (exponentRange s D₀) a + f) * (s + 1) ≤
      s * ((exponentRange s D₀ : ℤ) + 2 * D₀) * (s + 1) :=
    mul_le_mul_of_nonneg_right hΦ (by positivity)
  rw [hD] at hmul
  simp only [monomialCountBound]
  push_cast
  nlinarith

private def boxIndex {s : ℕ} (D : ℕ) (v : Fin s → ℤ) (hWitness : ∀ j, -(D : ℤ) ≤ v j ∧ v j < D) :
    Fin s → Fin (2 * D) :=
  fun j => ⟨(v j + D).toNat, by have := hWitness j; omega⟩

private theorem decode_box_index {s : ℕ} (D : ℕ) (v : Fin s → ℤ)
    (hWitness : ∀ j, -(D : ℤ) ≤ v j ∧ v j < D) : centeredIntegerVector D (boxIndex D v hWitness) = v := by
  funext j
  have := hWitness j
  simp only [centeredIntegerVector, boxIndex]
  omega

def monomialReduction {R : Type} [CommRing R] {s m : ℕ} (D : ℕ) (c : Fin m → R)
    (e : Fin m → Fin s → ℤ) : ℕ → (Fin s → ℤ) → (Fin s → Fin (2 * D)) → R[X]
  | 0, _ => 0
  | n + 1, v =>
    if hWitness : ∀ j, -(D : ℤ) ≤ v j ∧ v j < D then Pi.single (boxIndex D v hWitness) 1
    else if hu : ∃ j, (D : ℤ) ≤ v j then fun b =>
      monomialReduction D c e n (v + Pi.single hu.choose (-(2 * D : ℤ))) b +
        ∑ i, C (-(e i hu.choose : R) * c i) * X *
          monomialReduction D c e n (v + Pi.single hu.choose (-(D : ℤ)) + e i) b
    else if hd : ∃ j, v j < -(D : ℤ) then fun b =>
      monomialReduction D c e n (v + Pi.single hd.choose (2 * D : ℤ)) b +
        ∑ i, C ((e i hd.choose : R) * c i) * X *
          monomialReduction D c e n (v + Pi.single hd.choose (D : ℤ) + e i) b
    else 0

private theorem sum_eval_add_scaled_polynomials {R : Type} [CommRing R] {m : ℕ} {β : Type} [Fintype β]
    (σ : R →+* ℂ) (u : ℂ) (P : β → R[X]) (Q : Fin m → β → R[X]) (a : Fin m → R) (y : β → ℂ) :
    ∑ b, (P b + ∑ i, C (a i) * X * Q i b).eval₂ σ u * y b =
      ∑ b, (P b).eval₂ σ u * y b + ∑ i, σ (a i) * u * ∑ b, (Q i b).eval₂ σ u * y b := by
  simp only [eval₂_add, eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_X, add_mul,
    Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => by ring

private theorem eval_monomial_reduction {R : Type} [CommRing R] {s m : ℕ} (D D₀ : ℕ)
    (hD : (D : ℤ) = 2 * s * D₀ + 1) (σ : R →+* ℂ) (c : Fin m → R) (e : Fin m → Fin s → ℤ)
    (he : ∀ i j, |e i j| ≤ D₀) (u : ℂ) (x : Fin s → ℂ) (hx : ∀ j, x j ≠ 0)
    (hrel : ∀ j, x j ^ (D : ℤ) - x j ^ (-(D : ℤ)) =
      -u * ∑ i, (e i j : ℂ) * σ (c i) * monomialEval x (e i)) :
    ∀ (n : ℕ) (v : Fin s → ℤ), reductionMeasure D v < n →
      ∑ b, (monomialReduction D c e n v b).eval₂ σ u * monomialEval x (centeredIntegerVector D b) =
        monomialEval x v := by
  intro n
  induction n with
  | zero =>
    intro v hWitness
    have := reduction_measure_nonneg D v
    push_cast at hWitness
    omega
  | succ n ih =>
    intro v hWitness
    have hD1 : 1 ≤ D := by
      have h0 : (0 : ℤ) ≤ 2 * s * D₀ := by positivity
      have h1 : (1 : ℤ) ≤ D := by linarith
      exact_mod_cast h1
    have hvSpec : reductionMeasure D v ≤ n := by push_cast at hWitness; omega
    rw [monomialReduction]
    split_ifs with hBounds2 hu hd
    · rw [Finset.sum_eq_single (boxIndex D v hBounds2)]
      · simp [decode_box_index]
      · intro b _ hb
        simp [Pi.single_eq_of_ne hb]
      · simp
    · rw [sum_eval_add_scaled_polynomials]
      have hj : (D : ℤ) ≤ v hu.choose := hu.choose_spec
      generalize hu.choose = j at hj ⊢
      have hMainBound := reduction_measure_sub_two_mul_lt D hD1 v j hj
      have hValid2 := fun i => reduction_measure_sub_shift_lt D D₀ hD v (e i) j hj (he i)
      rw [ih _ (lt_of_lt_of_le hMainBound hvSpec)]
      have hSection := fun i => ih _ (lt_of_lt_of_le (hValid2 i) hvSpec)
      simp only [hSection]
      have hP : monomialEval x v =
          monomialEval x (v + Pi.single j (-(D : ℤ))) * x j ^ (D : ℤ) := by
        rw [← monomial_eval_single x j, ← monomial_eval_add hx, add_assoc, ← Pi.single_add]
        simp
      have hM : monomialEval x (v + Pi.single j (-(2 * D : ℤ))) =
          monomialEval x (v + Pi.single j (-(D : ℤ))) * x j ^ (-(D : ℤ)) := by
        rw [← monomial_eval_single x j, ← monomial_eval_add hx, add_assoc, ← Pi.single_add]
        congr 3
        ring
      have hr : x j ^ (D : ℤ) = x j ^ (-(D : ℤ)) +
          -u * ∑ i, (e i j : ℂ) * σ (c i) * monomialEval x (e i) := by
        rw [← hrel j]
        ring
      rw [hP, hM, hr]
      simp only [monomial_eval_add hx, map_mul, map_neg, map_intCast, mul_add, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    · rw [sum_eval_add_scaled_polynomials]
      have hj : v hd.choose < -(D : ℤ) := hd.choose_spec
      generalize hd.choose = j at hj ⊢
      have hMainBound := reduction_measure_add_two_mul_lt D hD1 v j hj
      have hValid2 := fun i => reduction_measure_lt_of_coord_lt_neg D D₀ hD v (e i) j hj (he i)
      rw [ih _ (lt_of_lt_of_le hMainBound hvSpec)]
      have hSection := fun i => ih _ (lt_of_lt_of_le (hValid2 i) hvSpec)
      simp only [hSection]
      have hP : monomialEval x v =
          monomialEval x (v + Pi.single j (D : ℤ)) * x j ^ (-(D : ℤ)) := by
        rw [← monomial_eval_single x j, ← monomial_eval_add hx, add_assoc, ← Pi.single_add]
        simp
      have hM : monomialEval x (v + Pi.single j (2 * D : ℤ)) =
          monomialEval x (v + Pi.single j (D : ℤ)) * x j ^ (D : ℤ) := by
        rw [← monomial_eval_single x j, ← monomial_eval_add hx, add_assoc, ← Pi.single_add]
        congr 3
        ring
      have hr : x j ^ (-(D : ℤ)) = x j ^ (D : ℤ) +
          u * ∑ i, (e i j : ℂ) * σ (c i) * monomialEval x (e i) := by
        have := hrel j
        linear_combination -this
      rw [hP, hM, hr]
      simp only [monomial_eval_add hx, map_mul, map_intCast, mul_add, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    · exfalso
      apply hBounds2
      intro j
      constructor
      · by_contra h
        exact hd ⟨j, by omega⟩
      · by_contra h
        exact hu ⟨j, by omega⟩

private theorem nat_degree_add_sum_scaled_le {R : Type} [CommRing R] {m : ℕ} (n : ℕ) (P : R[X])
    (Q : Fin m → R[X]) (a : Fin m → R) (hP : P.natDegree ≤ n) (hQ : ∀ i, (Q i).natDegree ≤ n) :
    (P + ∑ i, C (a i) * X * Q i).natDegree ≤ n + 1 := by
  refine (natDegree_add_le _ _).trans (max_le (hP.trans (Nat.le_succ n)) ?_)
  refine natDegree_sum_le_of_forall_le _ _ fun i _ => natDegree_mul_le.trans ?_
  have h1 : (C (a i) * X : R[X]).natDegree ≤ 1 :=
    natDegree_mul_le.trans (by simp [natDegree_X_le])
  have h2 := hQ i
  omega

private theorem nat_degree_monomial_reduction_le {R : Type} [CommRing R] {s m : ℕ} (D : ℕ) (c : Fin m → R)
    (e : Fin m → Fin s → ℤ) :
    ∀ (n : ℕ) (v : Fin s → ℤ) (b : Fin s → Fin (2 * D)), (monomialReduction D c e n v b).natDegree ≤ n := by
  intro n
  induction n with
  | zero => intro v b; simp [monomialReduction]
  | succ n ih =>
    intro v b
    rw [monomialReduction]
    split_ifs with hBounds2 hu hd
    · rw [Pi.single_apply]
      split_ifs <;> simp
    · exact nat_degree_add_sum_scaled_le n _ _ _ (ih _ _) fun i => ih _ _
    · exact nat_degree_add_sum_scaled_le n _ _ _ (ih _ _) fun i => ih _ _
    · simp


def laurentReductionMatrix {R : Type} [CommRing R] {s m : ℕ} (D₀ : ℕ) (c : Fin m → R)
    (e : Fin m → Fin s → ℤ) :
    Matrix (Fin s → Fin (2 * exponentRange s D₀)) (Fin s → Fin (2 * exponentRange s D₀)) R[X] :=
  fun a b => ∑ i, C (c i) * monomialReduction (exponentRange s D₀) c e (monomialCountBound s D₀)
    (centeredIntegerVector (exponentRange s D₀) a + e i) b

theorem reduction_matrix_nat_degree_le {R : Type} [CommRing R] {s m : ℕ} (D₀ : ℕ) (c : Fin m → R)
    (e : Fin m → Fin s → ℤ) (a b : Fin s → Fin (2 * exponentRange s D₀)) :
    (laurentReductionMatrix D₀ c e a b).natDegree ≤ monomialCountBound s D₀ :=
  natDegree_sum_le_of_forall_le _ _ fun _ _ =>
    (natDegree_C_mul_le _ _).trans (nat_degree_monomial_reduction_le _ _ _ _ _ _)

theorem reduction_matrix_eval_mul_monomials {R : Type} [CommRing R] {s m : ℕ} (D₀ : ℕ) (c : Fin m → R)
    (e : Fin m → Fin s → ℤ) (he : ∀ i j, |e i j| ≤ D₀) (σ : R →+* ℂ) (u : ℂ) (x : Fin s → ℂ)
    (hx : ∀ j, x j ≠ 0)
    (hrel : ∀ j, x j ^ (exponentRange s D₀ : ℤ) - x j ^ (-(exponentRange s D₀ : ℤ)) =
      -u * ∑ i, (e i j : ℂ) * σ (c i) * monomialEval x (e i))
    (a : Fin s → Fin (2 * exponentRange s D₀)) :
    ∑ b, (laurentReductionMatrix D₀ c e a b).eval₂ σ u * monomialEval x (centeredIntegerVector (exponentRange s D₀) b) =
      laurentPolyEval (fun i => σ (c i)) e x * monomialEval x (centeredIntegerVector (exponentRange s D₀) a) := by
  have hD : ((exponentRange s D₀ : ℕ) : ℤ) = 2 * s * D₀ + 1 := by simp [exponentRange]
  simp only [laurentReductionMatrix, eval₂_finsetSum, eval₂_mul, eval₂_C, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc, ← Finset.mul_sum]
  have hi : ∀ i, ∑ b, (monomialReduction (exponentRange s D₀) c e (monomialCountBound s D₀)
      (centeredIntegerVector (exponentRange s D₀) a + e i) b).eval₂ σ u *
        monomialEval x (centeredIntegerVector (exponentRange s D₀) b) =
      monomialEval x (centeredIntegerVector (exponentRange s D₀) a + e i) := fun i =>
    eval_monomial_reduction (exponentRange s D₀) D₀ hD σ c e he u x hx hrel _ _
      (reduction_measure_lt_monomial_count_bound D₀ a (e i) (he i))
  simp only [hi]
  unfold laurentPolyEval
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [monomial_eval_add hx]; ring

theorem map_monomial_reduction {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {s m : ℕ} (D : ℕ)
    (c : Fin m → R) (e : Fin m → Fin s → ℤ) :
    ∀ (n : ℕ) (v : Fin s → ℤ) (b : Fin s → Fin (2 * D)),
      (monomialReduction D c e n v b).map f = monomialReduction D (fun i => f (c i)) e n v b := by
  intro n
  induction n with
  | zero => intro v b; simp [monomialReduction]
  | succ n ih =>
    intro v b
    rw [monomialReduction, monomialReduction]
    split_ifs with hBounds2 hu hd
    · rw [Pi.single_apply, Pi.single_apply]
      split_ifs <;> simp
    · rw [Polynomial.map_add, Polynomial.map_sum, ih]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, ih]
      simp
    · rw [Polynomial.map_add, Polynomial.map_sum, ih]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, ih]
      simp
    · simp

theorem map_laurent_reduction_matrix {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {s m : ℕ} (D₀ : ℕ)
    (c : Fin m → R) (e : Fin m → Fin s → ℤ) :
    (laurentReductionMatrix D₀ c e).map (Polynomial.map f) = laurentReductionMatrix D₀ (fun i => f (c i)) e := by
  ext a b : 1
  simp only [Matrix.map_apply, laurentReductionMatrix, Polynomial.map_sum, Polynomial.map_mul, map_C,
    map_monomial_reduction]

end ArithmeticCore.Roth2.Positivity2
