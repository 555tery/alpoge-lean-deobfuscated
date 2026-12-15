/- Reading edition
Constructs finite place shifts from rounded logarithms and combines local estimates to
bound the weighted logarithmic sum for selected linear forms and their rescalings.
-/

import P.ExplicitBounds.L.LocalSchemesAndExteriorCoordinates
section

noncomputable section
namespace ArithBounds.SubspaceTheorem2
open ArithmeticCore ArithmeticCore.Roth2.Subspace2
open _root_.NumberField Matrix

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem two_le_place_norm (v : FinitePlace K) : (2 : ℝ) ≤ placeNorm2 v := by
  have h0 : Ideal.absNorm v.maximalIdeal.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact v.maximalIdeal.ne_bot
  have h1 : Ideal.absNorm v.maximalIdeal.asIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]
    exact v.maximalIdeal.isPrime.ne_top
  have h2 : 2 ≤ Ideal.absNorm v.maximalIdeal.asIdeal := by omega
  unfold placeNorm2
  exact_mod_cast h2

theorem finite_place_le_one_of_integral2 (v : FinitePlace K) {y : K} (hy : IsIntegral ℤ y) :
    v y ≤ 1 := by
  have h := FinitePlace.norm_le_one K v.maximalIdeal (⟨y, hy⟩ : 𝓞 K)
  rw [FinitePlace.norm_embedding_eq] at h
  exact h

omit [NumberField K] in
theorem is_integral_dot_product {l z : Fin n → K} (hl : ∀ j, IsIntegral ℤ (l j))
    (hz : ∀ j, IsIntegral ℤ (z j)) : IsIntegral ℤ (l ⬝ᵥ z) := by
  unfold dotProduct
  exact IsIntegral.sum _ fun j _ => (hl j).mul (hz j)

theorem infinite_place_dot_product_le (w : InfinitePlace K) {l : Fin n → K} {h₁ : ℝ}
    (hl : ∀ j, house (l j) ≤ Real.exp h₁) (z : Fin n → K) :
    w (l ⬝ᵥ z) ≤ n * Real.exp h₁ * infiniteNorm2 w z := by
  have key : ∀ j, ‖w.embedding (l j * z j)‖ ≤ Real.exp h₁ * infiniteNorm2 w z := by
    intro j
    rw [map_mul, norm_mul, InfinitePlace.norm_embedding_eq w (z j)]
    exact mul_le_mul ((norm_embedding_le_house _ _).trans (hl j))
      (le_ciSup (Finite.bddAbove_range fun i => w (z i)) j) (apply_nonneg w _)
      (Real.exp_pos _).le
  rw [← InfinitePlace.norm_embedding_eq]
  unfold dotProduct
  rw [map_sum]
  calc ‖∑ j, w.embedding (l j * z j)‖ ≤ ∑ j, ‖w.embedding (l j * z j)‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin n, Real.exp h₁ * infiniteNorm2 w z := Finset.sum_le_sum fun j _ => key j
    _ = n * Real.exp h₁ * infiniteNorm2 w z := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

def finiteLogShift (v : FinitePlace K) (y : K) : ℕ := ⌊-Real.log (v y) / Real.log (placeNorm2 v)⌋₊

theorem shift_mul_log_le_neg_log (v : FinitePlace K) {y : K} (hy : y ≠ 0) (hy1 : v y ≤ 1) :
    (finiteLogShift v y : ℝ) * Real.log (placeNorm2 v) ≤ -Real.log (v y) := by
  have hN : 0 < Real.log (placeNorm2 v) := Real.log_pos (by linarith [two_le_place_norm v])
  have hr : 0 ≤ -Real.log (v y) / Real.log (placeNorm2 v) :=
    div_nonneg (neg_nonneg.mpr (Real.log_nonpos (apply_nonneg v y) hy1)) hN.le
  have h := Nat.floor_le hr
  unfold finiteLogShift
  calc (⌊-Real.log (v y) / Real.log (placeNorm2 v)⌋₊ : ℝ) * Real.log (placeNorm2 v)
      ≤ -Real.log (v y) / Real.log (placeNorm2 v) * Real.log (placeNorm2 v) :=
        mul_le_mul_of_nonneg_right h hN.le
    _ = -Real.log (v y) := div_mul_cancel₀ _ hN.ne'

theorem neg_log_sub_log_le_shift_mul_log (v : FinitePlace K) (y : K) :
    -Real.log (v y) - Real.log (placeNorm2 v) ≤ (finiteLogShift v y : ℝ) * Real.log (placeNorm2 v) := by
  have hN : 0 < Real.log (placeNorm2 v) := Real.log_pos (by linarith [two_le_place_norm v])
  have h := Nat.lt_floor_add_one (-Real.log (v y) / Real.log (placeNorm2 v))
  unfold finiteLogShift
  have h2 : (-Real.log (v y) / Real.log (placeNorm2 v) - 1) * Real.log (placeNorm2 v) ≤
      (⌊-Real.log (v y) / Real.log (placeNorm2 v)⌋₊ : ℝ) * Real.log (placeNorm2 v) :=
    mul_le_mul_of_nonneg_right (by linarith) hN.le
  rw [sub_mul, div_mul_cancel₀ _ hN.ne', one_mul] at h2
  exact h2

theorem finite_place_le_neg_shift_power (v : FinitePlace K) {y : K} (hy : y ≠ 0) (hy1 : v y ≤ 1) :
    v y ≤ placeNorm2 v ^ (-(finiteLogShift v y : ℤ)) := by
  have hNormPos : 0 < placeNorm2 v := by linarith [two_le_place_norm v]
  have hWitness : 0 < v y := FinitePlace.pos_iff.mpr hy
  rw [← Real.log_le_log_iff hWitness (zpow_pos hNormPos _), Real.log_zpow]
  have := shift_mul_log_le_neg_log v hy hy1
  push_cast
  linarith

theorem frame_inf_mul_vec_apply {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (matrixIndex2 : InfinitePlace K → Fin n → Fin R) (hSmulFixed5 : FinitePlace K → Fin n → Fin R)
    (w : InfinitePlace K) (z : Fin n → K) (i : Fin n) :
    ((LocalFormMatrices.ofLinearForms L T matrixIndex2 hSmulFixed5).inf w *ᵥ z) i = L (matrixIndex2 w i) ⬝ᵥ z := by
  simp [LocalFormMatrices.ofLinearForms, Matrix.mulVec, dotProduct]

theorem frame_fin_mul_vec_apply {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (matrixIndex2 : InfinitePlace K → Fin n → Fin R) (hSmulFixed5 : FinitePlace K → Fin n → Fin R)
    (v : FinitePlace K) (z : Fin n → K) (i : Fin n) :
    ((LocalFormMatrices.ofLinearForms L T matrixIndex2 hSmulFixed5).fin v *ᵥ z) i = L (hSmulFixed5 v i) ⬝ᵥ z := by
  simp [LocalFormMatrices.ofLinearForms, Matrix.mulVec, dotProduct]

theorem mem_local_shift_point_of_integral {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (matrixIndex2 : InfinitePlace K → Fin n → Fin R) (hSmulFixed5 : FinitePlace K → Fin n → Fin R) {x : Fin n → K}
    (hLIntegral : ∀ r j, IsIntegral ℤ (L r j)) (hxi : ∀ j, IsIntegral ℤ (x j))
    (hT : ∀ v ∈ T, ∀ i, L (hSmulFixed5 v i) ⬝ᵥ x ≠ 0) :
    x ∈ locallyAdmissibleVectors (LocalFormMatrices.ofLinearForms L T matrixIndex2 hSmulFixed5) (fun v i =>
        finiteLogShift v (L (hSmulFixed5 v i) ⬝ᵥ x)) := by
  refine ⟨hxi, fun v hWitness i => ?_⟩
  rw [frame_fin_mul_vec_apply]
  exact finite_place_le_neg_shift_power v (hT v hWitness i)
    (finite_place_le_one_of_integral2 v (is_integral_dot_product (hLIntegral _) hxi))

theorem weighted_sup_eq_one_of_log_values {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (matrixIndex2 : InfinitePlace K → Fin n → Fin R) (hSmulFixed5 : FinitePlace K → Fin n → Fin R) {x : Fin n → K}
    (hn : 0 < n) (hI : ∀ w i, L (matrixIndex2 w i) ⬝ᵥ x ≠ 0) :
    weightedInfiniteNorm (LocalFormMatrices.ofLinearForms L T matrixIndex2 hSmulFixed5)
      (fun (w : InfinitePlace K) i => Real.log (w (L (matrixIndex2 w i) ⬝ᵥ x))) x = 1 := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have key : ∀ (w : InfinitePlace K) i, Real.exp (-Real.log (w (L (matrixIndex2 w i) ⬝ᵥ x))) *
      w (((LocalFormMatrices.ofLinearForms L T matrixIndex2 hSmulFixed5).inf w *ᵥ x) i) = 1 := by
    intro w i
    have hp : 0 < w (L (matrixIndex2 w i) ⬝ᵥ x) := InfinitePlace.pos_iff.mpr (hI w i)
    rw [frame_inf_mul_vec_apply, Real.exp_neg, Real.exp_log hp]
    exact inv_mul_cancel₀ hp.ne'
  unfold weightedInfiniteNorm
  simp only [key, ciSup_const]

theorem sum_comp_injective_eq_sum_ite {R : ℕ} (f : Fin n → Fin R) (hf : Function.Injective f)
    (g : Fin R → ℝ) : ∑ i, g (f i) = ∑ r, if ∃ i, f i = r then g r else 0 := by
  classical
  rw [← Finset.sum_filter]
  have e : Finset.univ.filter (fun r => ∃ i, f i = r) = Finset.univ.image f := by
    ext r
    simp
  rw [e, Finset.sum_image fun i _ j _ h => hf h]

theorem selected_neg_log_sum_le {y : K} (hy : y ≠ 0) (hyi : IsIntegral ℤ y) {B : ℝ}
    (hB0 : 0 ≤ B) (hB : ∀ w : InfinitePlace K, Real.log (w y) ≤ B) (P : InfinitePlace K → Prop)
    [DecidablePred P] (Q : Finset (FinitePlace K)) :
    (∑ w : InfinitePlace K, if P w then (w.mult : ℝ) * -Real.log (w y) else 0) +
      ∑ v ∈ Q, -Real.log (v y) ≤
      (Module.finrank ℚ K : ℝ) * B := by
  classical
  have hwp : ∀ w : InfinitePlace K, 0 < w y := fun w => InfinitePlace.pos_iff.mpr hy
  have hvp : ∀ v : FinitePlace K, 0 < v y := fun v => FinitePlace.pos_iff.mpr hy
  have hsupp : (Function.mulSupport fun v : FinitePlace K => v y).Finite :=
    FinitePlace.hasFiniteMulSupport hy
  have hfin : ∏ᶠ v : FinitePlace K, v y ≤ ∏ v ∈ Q, v y := by
    have hsub : Function.mulSupport (fun v : FinitePlace K => v y) ⊆ ↑(hsupp.toFinset ∪ Q) :=
      fun v hWitness => Finset.mem_coe.mpr (Finset.mem_union_left _ (hsupp.mem_toFinset.mpr hWitness))
    rw [finprod_eq_prod_of_mulSupport_subset _ hsub,
      ← Finset.prod_sdiff (Finset.subset_union_right (s₁ := hsupp.toFinset))]
    have hle : ∏ v ∈ (hsupp.toFinset ∪ Q) \ Q, v y ≤ 1 :=
      Finset.prod_le_one₀ (fun v _ => (hvp v).le) fun v _ => finite_place_le_one_of_integral2 v hyi
    calc (∏ v ∈ (hsupp.toFinset ∪ Q) \ Q, v y) * ∏ v ∈ Q, v y ≤ 1 * ∏ v ∈ Q, v y :=
          mul_le_mul_of_nonneg_right hle (Finset.prod_nonneg fun v _ => (hvp v).le)
      _ = ∏ v ∈ Q, v y := one_mul _
  have hI0 : 0 < ∏ w : InfinitePlace K, w y ^ w.mult :=
    Finset.prod_pos fun w _ => pow_pos (hwp w) _
  have hProdPos : 0 < ∏ v ∈ Q, v y := Finset.prod_pos fun v _ => hvp v
  have h1 : 1 ≤ (∏ w : InfinitePlace K, w y ^ w.mult) * ∏ v ∈ Q, v y := by
    rw [← prod_abs_eq_one hy]
    exact mul_le_mul_of_nonneg_left hfin hI0.le
  have h2 : 0 ≤ (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w y)) +
      ∑ v ∈ Q, Real.log (v y) := by
    have h3 := Real.log_nonneg h1
    rw [Real.log_mul hI0.ne' hProdPos.ne', Real.log_prod (fun w _ => (pow_pos (hwp w) _).ne'),
      Real.log_prod (fun v _ => (hvp v).ne')] at h3
    simpa only [Real.log_pow] using h3
  have h4 : ∀ w : InfinitePlace K, (if P w then (w.mult : ℝ) * -Real.log (w y) else 0) +
      (w.mult : ℝ) * Real.log (w y) ≤ (w.mult : ℝ) * B := by
    intro w
    have hm : (0 : ℝ) ≤ w.mult := Nat.cast_nonneg _
    split_ifs
    · nlinarith
    · simpa using mul_le_mul_of_nonneg_left (hB w) hm
  have h5 : ∑ w : InfinitePlace K, (w.mult : ℝ) * B = (Module.finrank ℚ K : ℝ) * B := by
    rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  have hSumLe := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) => h4 w
  rw [Finset.sum_add_distrib, h5] at hSumLe
  have h7 : ∑ v ∈ Q, -Real.log (v y) = -∑ v ∈ Q, Real.log (v y) :=
    Finset.sum_neg_distrib _
  linarith

theorem neg_frame_log_sum_le {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (matrixIndex2 : InfinitePlace K → Fin n → Fin R) (hSmulFixed5 : FinitePlace K → Fin n → Fin R)
    (hF : PlacewiseLinearIndependent L T matrixIndex2 hSmulFixed5) {x : Fin n → K} (hLIntegral : ∀ r j, IsIntegral ℤ (L r j))
    (hxi : ∀ j, IsIntegral ℤ (x j)) (hT : ∀ v ∈ T, ∀ i, L (hSmulFixed5 v i) ⬝ᵥ x ≠ 0) {B : ℝ}
    (hB0 : 0 ≤ B) (hB : ∀ r (w : InfinitePlace K), Real.log (w (L r ⬝ᵥ x)) ≤ B) :
    -logVolume (LocalFormMatrices.ofLinearForms L T matrixIndex2 hSmulFixed5) (fun v i => finiteLogShift v (L (hSmulFixed5 v i) ⬝ᵥ x))
      (fun (w : InfinitePlace K) i => Real.log (w (L (matrixIndex2 w i) ⬝ᵥ x))) ≤
        R * (Module.finrank ℚ K) * B := by
  classical
  have hFIInj : ∀ w, Function.Injective (matrixIndex2 w) := fun w =>
    Function.Injective.of_comp (f := L) (g := matrixIndex2 w) (hF.1 w).injective
  have hFFInj : ∀ v ∈ T, Function.Injective (hSmulFixed5 v) := fun v hWitness =>
    Function.Injective.of_comp (f := L) (g := hSmulFixed5 v) (hF.2 v hWitness).injective
  have ha : ∀ v ∈ T, ∀ i, (finiteLogShift v (L (hSmulFixed5 v i) ⬝ᵥ x) : ℝ) * Real.log (placeNorm2 v) ≤
      -Real.log (v (L (hSmulFixed5 v i) ⬝ᵥ x)) := fun v hWitness i =>
    shift_mul_log_le_neg_log v (hT v hWitness i)
      (finite_place_le_one_of_integral2 v (is_integral_dot_product (hLIntegral _) hxi))
  have hNegSum : -logVolume (LocalFormMatrices.ofLinearForms L T matrixIndex2 hSmulFixed5) (fun v i =>
      finiteLogShift v (L (hSmulFixed5 v i) ⬝ᵥ x))
      (fun (w : InfinitePlace K) i => Real.log (w (L (matrixIndex2 w i) ⬝ᵥ x))) ≤
      (∑ w : InfinitePlace K, ∑ i, (w.mult : ℝ) * -Real.log (w (L (matrixIndex2 w i) ⬝ᵥ x))) +
        ∑ v ∈ T, ∑ i, -Real.log (v (L (hSmulFixed5 v i) ⬝ᵥ x)) := by
    have h1 : ∑ v ∈ T, ∑ i, (finiteLogShift v (L (hSmulFixed5 v i) ⬝ᵥ x) : ℝ) * Real.log (placeNorm2 v) ≤
        ∑ v ∈ T, ∑ i, -Real.log (v (L (hSmulFixed5 v i) ⬝ᵥ x)) :=
      Finset.sum_le_sum fun v hWitness => Finset.sum_le_sum fun i _ => ha v hWitness i
    have h2 : ∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, Real.log (w (L (matrixIndex2 w i) ⬝ᵥ x)) =
        -∑ w : InfinitePlace K, ∑ i, (w.mult : ℝ) * -Real.log (w (L (matrixIndex2 w i) ⬝ᵥ x)) := by
      simp only [Finset.mul_sum, mul_neg, Finset.sum_neg_distrib, neg_neg]
    simp only [logVolume, LocalFormMatrices.ofLinearForms]
    linarith
  have hInfSum : ∀ w : InfinitePlace K, ∑ i, (w.mult : ℝ) * -Real.log (w (L (matrixIndex2 w i) ⬝ᵥ x)) =
      ∑ r, if ∃ i, matrixIndex2 w i = r then (w.mult : ℝ) * -Real.log (w (L r ⬝ᵥ x)) else 0 := fun w =>
    sum_comp_injective_eq_sum_ite (matrixIndex2 w) (hFIInj w) fun r => (w.mult : ℝ) * -Real.log (w (L r ⬝ᵥ x))
  have hFinSum : ∀ v ∈ T, ∑ i, -Real.log (v (L (hSmulFixed5 v i) ⬝ᵥ x)) =
      ∑ r, if ∃ i, hSmulFixed5 v i = r then -Real.log (v (L r ⬝ᵥ x)) else 0 := fun v hWitness =>
    sum_comp_injective_eq_sum_ite (hSmulFixed5 v) (hFFInj v hWitness) fun r => -Real.log (v (L r ⬝ᵥ x))
  rw [Finset.sum_congr rfl fun w _ => hInfSum w, Finset.sum_congr rfl hFinSum, Finset.sum_comm,
    Finset.sum_comm (s := T), ← Finset.sum_add_distrib] at hNegSum
  have hRowSum : ∀ r, (∑ w : InfinitePlace K,
      if ∃ i, matrixIndex2 w i = r then (w.mult : ℝ) * -Real.log (w (L r ⬝ᵥ x)) else 0) +
      ∑ v ∈ T, (if ∃ i, hSmulFixed5 v i = r then -Real.log (v (L r ⬝ᵥ x)) else 0) ≤
      (Module.finrank ℚ K : ℝ) * B := by
    intro r
    by_cases h0 : L r ⬝ᵥ x = 0
    · simp only [h0, map_zero, Real.log_zero, neg_zero, mul_zero, ite_self,
        Finset.sum_const_zero, add_zero]
      exact mul_nonneg (Nat.cast_nonneg _) hB0
    · rw [← Finset.sum_filter (s := T)]
      exact selected_neg_log_sum_le h0 (is_integral_dot_product (hLIntegral r) hxi) hB0
        (fun w => hB r w) (fun w => ∃ i, matrixIndex2 w i = r) _
  have h3 := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) => hRowSum r
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
  linarith

omit [NumberField K] in
theorem infinite_norm_pos (w : InfinitePlace K) {x : Fin n → K} (hx : x ≠ 0) :
    0 < infiniteNorm2 w x := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
  exact lt_of_lt_of_le (InfinitePlace.pos_iff.mpr hj)
    (le_ciSup (f := fun i => w (x i)) (Finite.bddAbove_range _) j)

theorem finite_norm_pos (v : FinitePlace K) {x : Fin n → K} (hx : x ≠ 0) :
    0 < finiteNorm2 v x := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
  exact lt_of_lt_of_le (FinitePlace.pos_iff.mpr hj)
    (le_ciSup (f := fun i => v (x i)) (Finite.bddAbove_range _) j)

theorem lhs_pos_of_nonvanishing {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (matrixIndex2 : InfinitePlace K → Fin n → Fin R) (hSmulFixed5 : FinitePlace K → Fin n → Fin R) {x : Fin n → K}
    (hx : x ≠ 0) (hI : ∀ w i, L (matrixIndex2 w i) ⬝ᵥ x ≠ 0) (hT : ∀ v ∈ T, ∀ i, L (hSmulFixed5 v i) ⬝ᵥ x ≠ 0) :
    0 < lhs L T matrixIndex2 hSmulFixed5 x := by
  have hFiniteNormPos2 : ∀ v : FinitePlace K, 0 < finiteNorm2 v x := fun v => finite_norm_pos v hx
  unfold lhs
  exact mul_pos (Finset.prod_pos fun w _ => Finset.prod_pos fun i _ =>
      pow_pos (div_pos (InfinitePlace.pos_iff.mpr (hI w i)) (infinite_norm_pos w hx)) _)
    (Finset.prod_pos fun v hWitness => Finset.prod_pos fun i _ =>
      div_pos (FinitePlace.pos_iff.mpr (hT v hWitness i)) (hFiniteNormPos2 v))

theorem log_lhs_eq_sum_log_ratios {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (matrixIndex2 : InfinitePlace K → Fin n → Fin R) (hSmulFixed5 : FinitePlace K → Fin n → Fin R) {x : Fin n → K}
    (hx : x ≠ 0) (hI : ∀ w i, L (matrixIndex2 w i) ⬝ᵥ x ≠ 0) (hT : ∀ v ∈ T, ∀ i, L (hSmulFixed5 v i) ⬝ᵥ x ≠ 0) :
    Real.log (lhs L T matrixIndex2 hSmulFixed5 x) =
      (∑ w : InfinitePlace K,
        (w.mult : ℝ) * ∑ i, (Real.log (w (L (matrixIndex2 w i) ⬝ᵥ x)) - Real.log (infiniteNorm2 w x))) +
        ∑ v ∈ T, ∑ i, (Real.log (v (L (hSmulFixed5 v i) ⬝ᵥ x)) - Real.log (finiteNorm2 v x)) := by
  have hnI : ∀ w : InfinitePlace K, 0 < infiniteNorm2 w x := fun w => infinite_norm_pos w hx
  have hFiniteNormPos2 : ∀ v : FinitePlace K, 0 < finiteNorm2 v x := fun v => finite_norm_pos v hx
  have hInfRatioPos : ∀ w i, 0 < (w (L (matrixIndex2 w i) ⬝ᵥ x) / infiniteNorm2 w x) ^ w.mult := fun w i =>
    pow_pos (div_pos (InfinitePlace.pos_iff.mpr (hI w i)) (hnI w)) _
  have hFinRatioPos : ∀ v ∈ T, ∀ i, 0 < v (L (hSmulFixed5 v i) ⬝ᵥ x) / finiteNorm2 v x := fun v hWitness i =>
    div_pos (FinitePlace.pos_iff.mpr (hT v hWitness i)) (hFiniteNormPos2 v)
  unfold lhs
  rw [Real.log_mul (Finset.prod_pos fun w _ => Finset.prod_pos fun i _ => hInfRatioPos w i).ne'
      (Finset.prod_pos fun v hWitness => Finset.prod_pos fun i _ => hFinRatioPos v hWitness i).ne',
    Real.log_prod (fun w _ => (Finset.prod_pos fun i _ => hInfRatioPos w i).ne'),
    Real.log_prod (fun v hWitness => (Finset.prod_pos fun i _ => hFinRatioPos v hWitness i).ne')]
  congr 1
  · refine Finset.sum_congr rfl fun w _ => ?_
    rw [Real.log_prod (fun i _ => (hInfRatioPos w i).ne'), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.log_pow, Real.log_div (InfinitePlace.pos_iff.mpr (hI w i)).ne' (hnI w).ne']
  · refine Finset.sum_congr rfl fun v hWitness => ?_
    rw [Real.log_prod (fun i _ => (hFinRatioPos v hWitness i).ne')]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.log_div (FinitePlace.pos_iff.mpr (hT v hWitness i)).ne' (hFiniteNormPos2 v).ne']

omit [NumberField K] in
theorem infinite_place_nat_cast (w : InfinitePlace K) (m : ℕ) : w (m : K) = m := by
  rw [← InfinitePlace.norm_embedding_eq, map_natCast, Complex.norm_natCast]

omit [NumberField K] in
theorem is_integral_nat_cast (m : ℕ) : IsIntegral ℤ (m : K) := by
  simpa using (isIntegral_algebraMap : IsIntegral ℤ (algebraMap ℤ K (m : ℤ)))

theorem rescaled_frame_log_sum_le {R : ℕ} (L L' : Fin R → Fin n → K) (m : Fin R → ℕ)
    (hL' : ∀ r j, L' r j = (m r : K) * L r j) (T : Finset (FinitePlace K))
    (matrixIndex2 : InfinitePlace K → Fin n → Fin R) (hSmulFixed5 : FinitePlace K → Fin n → Fin R) {x : Fin n → K}
    (hx : x ≠ 0) (hxi : ∀ j, IsIntegral ℤ (x j)) (hm : ∀ r, 0 < m r) {c : ℝ}
    (hc : ∀ r, Real.log (m r) ≤ c) (hI : ∀ w i, L (matrixIndex2 w i) ⬝ᵥ x ≠ 0)
    (hT : ∀ v ∈ T, ∀ i, L (hSmulFixed5 v i) ⬝ᵥ x ≠ 0) :
    logVolume (LocalFormMatrices.ofLinearForms L' T matrixIndex2 hSmulFixed5) (fun v i => finiteLogShift v (L' (hSmulFixed5 v i) ⬝ᵥ x))
        (fun (w : InfinitePlace K) i => Real.log (w (L' (matrixIndex2 w i) ⬝ᵥ x))) ≤
      Real.log (lhs L T matrixIndex2 hSmulFixed5 x) + n * ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infiniteNorm2 w x) +
        n * Real.log (placesNormProduct T) + n * Module.finrank ℚ K * c := by
  have hnI : ∀ w : InfinitePlace K, 0 < infiniteNorm2 w x := fun w => infinite_norm_pos w hx
  have hFiniteNormPos2 : ∀ v : FinitePlace K, 0 < finiteNorm2 v x := fun v => finite_norm_pos v hx
  have hFiniteNormLeOne : ∀ v : FinitePlace K, finiteNorm2 v x ≤ 1 := fun v =>
    Real.iSup_le (fun j => finite_place_le_one_of_integral2 v (hxi j)) zero_le_one
  have hScaleDot : ∀ r, L' r ⬝ᵥ x = (m r : K) * (L r ⬝ᵥ x) := by
    intro r
    simp only [dotProduct, hL', Finset.mul_sum, mul_assoc]
  have hMCastNeZero : ∀ r, (m r : K) ≠ 0 := fun r => by exact_mod_cast (hm r).ne'
  have hInfLogLe : ∀ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, Real.log (w (L' (matrixIndex2 w i) ⬝ᵥ x)) ≤
      (w.mult : ℝ) * ∑ i, (Real.log (w (L (matrixIndex2 w i) ⬝ᵥ x)) - Real.log (infiniteNorm2 w x)) +
        (w.mult : ℝ) * (n * (Real.log (infiniteNorm2 w x) + c)) := by
    intro w
    have h1 : ∑ i, Real.log (w (L' (matrixIndex2 w i) ⬝ᵥ x)) ≤
        ∑ i, ((Real.log (w (L (matrixIndex2 w i) ⬝ᵥ x)) - Real.log (infiniteNorm2 w x)) +
          (Real.log (infiniteNorm2 w x) + c)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hm0 : (0 : ℝ) < m (matrixIndex2 w i) := by exact_mod_cast hm _
      rw [hScaleDot, map_mul, infinite_place_nat_cast,
        Real.log_mul hm0.ne' (InfinitePlace.pos_iff.mpr (hI w i)).ne']
      linarith [hc (matrixIndex2 w i)]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h1
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
  have hFinLogLe : ∀ v ∈ T, -∑ i, (finiteLogShift v (L' (hSmulFixed5 v i) ⬝ᵥ x) : ℝ) * Real.log (placeNorm2 v) ≤
      ∑ i, (Real.log (v (L (hSmulFixed5 v i) ⬝ᵥ x)) - Real.log (finiteNorm2 v x)) + n * Real.log (placeNorm2 v) := by
    intro v hWitness
    have h1 : ∀ i, -((finiteLogShift v (L' (hSmulFixed5 v i) ⬝ᵥ x) : ℝ) * Real.log (placeNorm2 v)) ≤
        (Real.log (v (L (hSmulFixed5 v i) ⬝ᵥ x)) - Real.log (finiteNorm2 v x)) + Real.log (placeNorm2 v) := by
      intro i
      have hy : 0 < v (L (hSmulFixed5 v i) ⬝ᵥ x) := FinitePlace.pos_iff.mpr (hT v hWitness i)
      have hy' : 0 < v (L' (hSmulFixed5 v i) ⬝ᵥ x) := by
        rw [hScaleDot]
        exact FinitePlace.pos_iff.mpr (mul_ne_zero (hMCastNeZero _) (hT v hWitness i))
      have hle : v (L' (hSmulFixed5 v i) ⬝ᵥ x) ≤ v (L (hSmulFixed5 v i) ⬝ᵥ x) := by
        rw [hScaleDot, map_mul]
        exact mul_le_of_le_one_left (apply_nonneg v _)
          (finite_place_le_one_of_integral2 v (is_integral_nat_cast _))
      have h2 := neg_log_sub_log_le_shift_mul_log v (L' (hSmulFixed5 v i) ⬝ᵥ x)
      have h3 := Real.log_le_log hy' hle
      have h4 := Real.log_nonpos (hFiniteNormPos2 v).le (hFiniteNormLeOne v)
      linarith
    calc -∑ i, (finiteLogShift v (L' (hSmulFixed5 v i) ⬝ᵥ x) : ℝ) * Real.log (placeNorm2 v)
        = ∑ i, -((finiteLogShift v (L' (hSmulFixed5 v i) ⬝ᵥ x) : ℝ) * Real.log (placeNorm2 v)) :=
          (Finset.sum_neg_distrib _).symm
      _ ≤ ∑ i, ((Real.log (v (L (hSmulFixed5 v i) ⬝ᵥ x)) - Real.log (finiteNorm2 v x)) + Real.log (placeNorm2 v)) :=
          Finset.sum_le_sum fun i _ => h1 i
      _ = ∑ i, (Real.log (v (L (hSmulFixed5 v i) ⬝ᵥ x)) - Real.log (finiteNorm2 v x)) + n * Real.log (placeNorm2 v) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
  have hInfSumLe := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) => hInfLogLe w
  have hFinSumLe := Finset.sum_le_sum hFinLogLe
  rw [Finset.sum_add_distrib] at hInfSumLe hFinSumLe
  rw [Finset.sum_neg_distrib] at hFinSumLe
  have e1 : ∑ w : InfinitePlace K, (w.mult : ℝ) * (n * (Real.log (infiniteNorm2 w x) + c)) =
      n * ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infiniteNorm2 w x) +
        n * Module.finrank ℚ K * c := by
    have e2 : ∀ w : InfinitePlace K, (w.mult : ℝ) * (n * (Real.log (infiniteNorm2 w x) + c)) =
        n * ((w.mult : ℝ) * Real.log (infiniteNorm2 w x)) + n * c * (w.mult : ℝ) := fun w => by ring
    rw [Finset.sum_congr rfl fun w _ => e2 w, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
    ring
  have hLogSum : ∑ v ∈ T, (n : ℝ) * Real.log (placeNorm2 v) = n * Real.log (placesNormProduct T) := by
    have hPlacesEq : placesNormProduct T = ∏ v ∈ T, placeNorm2 v := rfl
    rw [← Finset.mul_sum, hPlacesEq,
      Real.log_prod fun v _ => (lt_of_lt_of_le two_pos (two_le_place_norm v)).ne']
  have hMain := log_lhs_eq_sum_log_ratios L T matrixIndex2 hSmulFixed5 hx hI hT
  simp only [logVolume, LocalFormMatrices.ofLinearForms]
  rw [e1] at hInfSumLe
  rw [hLogSum] at hFinSumLe
  linarith

end ArithBounds.SubspaceTheorem2
