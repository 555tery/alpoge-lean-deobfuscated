/- Reading edition
Combines pair relation estimates with induction on consecutive pole orders to bound
standard filtration coefficients for archimedean and nonarchimedean absolute values.
-/

import P.GeometricBounds.F.FiltrationTheoremDependencies

noncomputable section

open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.Genus2.LaurentFiltrations

variable {E : Type} [Field E] {v : AbsoluteValue E ℝ} {g : ℕ} {C : SaturatedFiltration E g}

private lemma coeff_zero_of_monic_pole {j : ℕ} (h : IsMonicPole j (C.f j)) : C.c j 0 = 1 := by
  simpa [SaturatedFiltration.c] using h.1

private lemma matched_base_coeff_le_one (hN : C.MatchedGenerated) (w : ℕ) : v (C.c (2 * g) w) ≤ 1 := by
  simp only [SaturatedFiltration.c, hN.1, HahnSeries.coeff_single]
  split_ifs <;> simp

private lemma coeff_le_one_of_scaling_box (hProduct3 : ∀ p ∈ scalingBox g, v (C.c p.1 p.2) ≤ 1) {j : ℕ}
    (hj : j ∈ Set.Icc (2 * g) (4 * g + 1)) (hm : IsMonicPole j (C.f j)) {w : ℕ}
    (hw : w ≤ (4 * g + 2) ^ 2) : v (C.c j w) ≤ 1 := by
  rcases Nat.eq_zero_or_pos w with rfl | hw0
  · rw [Nat.cast_zero, coeff_zero_of_monic_pole hm, map_one]
  · apply hProduct3 (j, (w : ℤ))
    simp only [scalingBox, Finset.mem_product, Finset.mem_Icc]
    exact ⟨hj, by exact_mod_cast hw0, by exact_mod_cast hw⟩

variable [CharZero E]

private lemma successor_pair_coeff_bounds (hTorsionProd : BasisReduction) (hHeightEstimates : TwoElementRelation)
    (hPairing2 : PairRelationCoeffBounds) (hg : 0 < g)
    (hC : C.IsStandard) (hProduct3 : ∀ p ∈ scalingBox g, v (C.c p.1 p.2) ≤ 1) {k : ℕ}
    (hk : 2 * g + k + 1 ≤ 4 * g + 1) {B : ℝ} (hB : 1 ≤ B)
    (hy : ∀ w : ℕ, v (C.c (2 * g + k) w) ≤ B ^ w) (w : ℕ) :
    (1 ≤ v ((2 * g + k : ℕ) : E) → v (C.c (2 * g + k + 1) w) ≤
        (B * 2 ^ 2 ^ ((2 * g + k) * (2 * g + k + 1) + 5)) ^ w) ∧
      (IsNonarchimedean v → v (C.c (2 * g + k + 1) w) * v ((2 * g + k : ℕ) : E) ^ (2 * w) ≤ B ^ w) := by
  have hmono := (hTorsionProd E g C hC).2.1
  have hMeanBound : IsMonicPole (2 * g + k) (C.f (2 * g + k)) := hmono _ (by omega)
  have hZBound : IsMonicPole (2 * g + k + 1) (C.f (2 * g + k + 1)) := hmono _ (by omega)
  have hmem : ∀ j, C.f j ∈ C.ring := fun j => Algebra.subset_adjoin ⟨j, rfl⟩
  have hcop : (2 * g + k).Coprime (2 * g + k + 1) := by simp
  obtain ⟨F, hF⟩ := (hHeightEstimates E _ _ _ _ (by omega) (by omega) hcop hMeanBound hZBound).2.2.2 g C inferInstance hC
    (hmem _) (hmem _)
  have hab : (2 * g + k) * (2 * g + k + 1) ≤ (4 * g + 2) ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
  exact hPairing2 E v _ _ _ _ F B (by omega) (by omega) hcop hMeanBound hZBound hF (by linarith) hy
    (fun w hw => (coeff_le_one_of_scaling_box hProduct3 ⟨by omega, by omega⟩ hZBound (hw.trans hab)).trans (one_le_pow₀ hB)) w

private lemma coeff_bound_of_nat_abs_ge_one (hTorsionProd : BasisReduction) (hHeightEstimates : TwoElementRelation)
    (hPairing2 : PairRelationCoeffBounds) (hg : 0 < g)
    (hC : C.IsStandard) (hN : C.MatchedGenerated) (hProduct3 : ∀ p ∈ scalingBox g, v (C.c p.1 p.2) ≤ 1)
    (hSup4 : ∀ a : ℕ, 0 < a → 1 ≤ v a) (k : ℕ) (hk : k ≤ 2 * g + 1) (w : ℕ) :
    v (C.c (2 * g + k) w) ≤ (((2 : ℝ) ^ 2 ^ (4 * g * (4 * g + 1) + 5)) ^ k) ^ w := by
  induction k generalizing w with
  | zero => simpa using matched_base_coeff_le_one hN w
  | succ k ih =>
    have hD : (1 : ℝ) ≤ 2 ^ 2 ^ (4 * g * (4 * g + 1) + 5) := one_le_pow₀ (by norm_num)
    have h := (successor_pair_coeff_bounds hTorsionProd hHeightEstimates hPairing2 hg hC hProduct3 (by omega) (one_le_pow₀ hD)
      (ih (by omega)) w).1 (hSup4 _ (by omega))
    refine h.trans (pow_le_pow_left₀ (by positivity) ?_ w)
    have hab : (2 * g + k) * (2 * g + k + 1) ≤ 4 * g * (4 * g + 1) := Nat.mul_le_mul (by omega) (by omega)
    rw [pow_succ _ k]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega))) (by positivity)

private def poleOrderProduct (g k : ℕ) : ℕ := ∏ i ∈ Finset.Ico (2 * g) (2 * g + k), i

private lemma pole_order_product_ne_zero (hg : 0 < g) (k : ℕ) : poleOrderProduct g k ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
  simp only [Finset.mem_Ico] at hi
  omega

private lemma pole_order_product_dvd_small (hg : 0 < g) {k : ℕ} (hk : k ≤ 2 * g + 1) : poleOrderProduct g k ∣ small g := by
  have h1 : poleOrderProduct g k ∣ (2 * g + k).factorial := by
    rw [← Finset.prod_Ico_id_eq_factorial]
    refine Finset.prod_dvd_prod_of_subset _ _ _ fun i hi => ?_
    simp only [Finset.mem_Ico] at hi ⊢
    omega
  refine h1.trans (Nat.factorial_dvd_factorial ?_)
  calc 2 * g + k ≤ 4 * g + 2 := by omega
    _ ≤ (4 * g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _

private lemma nonarchimedean_coeff_bound (hTorsionProd : BasisReduction) (hHeightEstimates : TwoElementRelation)
    (hPairing2 : PairRelationCoeffBounds) (hg : 0 < g)
    (hC : C.IsStandard) (hN : C.MatchedGenerated) (hProduct3 : ∀ p ∈ scalingBox g, v (C.c p.1 p.2) ≤ 1)
    (hna : IsNonarchimedean v) (k : ℕ) (hk : k ≤ 2 * g + 1) (w : ℕ) :
    v (C.c (2 * g + k) w) ≤ ((v (poleOrderProduct g k : E) ^ 2)⁻¹) ^ w := by
  have hle : ∀ n : ℕ, v (n : E) ≤ 1 := fun n =>
    IsNonarchimedean.apply_natCast_le_one (by simp) (by simp) hna
  have hpos : ∀ n : ℕ, n ≠ 0 → 0 < v (n : E) := fun n hn => v.pos (Nat.cast_ne_zero.mpr hn)
  induction k generalizing w with
  | zero => simpa [poleOrderProduct] using matched_base_coeff_le_one hN w
  | succ k ih =>
    have hP := hpos _ (pole_order_product_ne_zero hg k)
    have hB : (1 : ℝ) ≤ (v (poleOrderProduct g k : E) ^ 2)⁻¹ :=
      one_le_inv₀ (by positivity) |>.mpr (pow_le_one₀ (v.nonneg _) (hle _))
    have h := (successor_pair_coeff_bounds hTorsionProd hHeightEstimates hPairing2 hg hC hProduct3 (by omega) hB (ih (by omega)) w).2 hna
    have ha := hpos (2 * g + k) (by omega)
    have hsucc : poleOrderProduct g (k + 1) = poleOrderProduct g k * (2 * g + k) := by
      rw [poleOrderProduct, ← add_assoc, Finset.prod_Ico_succ_top (by omega)]; rfl
    have key : (v (poleOrderProduct g (k + 1) : E) ^ 2)⁻¹ ^ w =
        (v (poleOrderProduct g k : E) ^ 2)⁻¹ ^ w * (v ((2 * g + k : ℕ) : E) ^ (2 * w))⁻¹ := by
      rw [hsucc, Nat.cast_mul, map_mul, pow_mul]
      ring
    rw [← add_assoc, key, le_mul_inv_iff₀ (by positivity)]
    exact h

theorem standard_bounds_from_pair_bounds : StandardBoundsFromPairBounds := by
  intro hTorsionProd hHeightEstimates hPairing2 E _ _ v g C hg hC hN hProduct3 j hj w
  obtain ⟨k, rfl⟩ : ∃ k, j = 2 * g + k := ⟨j - 2 * g, by have := hj.1; omega⟩
  have hk : k ≤ 2 * g + 1 := by have := hj.2; omega
  refine ⟨fun hSup4 => ?_, fun hna => ?_⟩
  · refine (coeff_bound_of_nat_abs_ge_one hTorsionProd hHeightEstimates hPairing2 hg hC hN hProduct3 hSup4 k hk w).trans
      (pow_le_pow_left₀ (by positivity) ?_ w)
    have hN2 : 2 ^ (4 * g * (4 * g + 1) + 5) * k ≤ 2 ^ (4 * g + 4) ^ 2 :=
      calc 2 ^ (4 * g * (4 * g + 1) + 5) * k ≤ 2 ^ (4 * g * (4 * g + 1) + 5) * 2 ^ (2 * g + 1) :=
            Nat.mul_le_mul_left _ (hk.trans Nat.lt_two_pow_self.le)
        _ = 2 ^ (4 * g * (4 * g + 1) + 5 + (2 * g + 1)) := (pow_add _ _ _).symm
        _ ≤ 2 ^ (4 * g + 4) ^ 2 := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) hN2
  · have h := nonarchimedean_coeff_bound hTorsionProd hHeightEstimates hPairing2 hg hC hN hProduct3 hna k hk w
    have hP := v.pos (Nat.cast_ne_zero.mpr (pole_order_product_ne_zero hg k) : (poleOrderProduct g k : E) ≠ 0)
    have hUpper : v (small g : E) ≤ v (poleOrderProduct g k : E) := by
      obtain ⟨m, hm⟩ := pole_order_product_dvd_small hg hk
      rw [hm, Nat.cast_mul, map_mul]
      exact mul_le_of_le_one_right (v.nonneg _)
        (IsNonarchimedean.apply_natCast_le_one (by simp) (by simp) hna)
    rw [inv_pow, ← pow_mul] at h
    calc v (C.c (2 * g + k) w) * v (small g : E) ^ (2 * w)
        ≤ (v (poleOrderProduct g k : E) ^ (2 * w))⁻¹ * v (poleOrderProduct g k : E) ^ (2 * w) :=
          mul_le_mul h (pow_le_pow_left₀ (v.nonneg _) hUpper _) (by positivity) (by positivity)
      _ = 1 := inv_mul_cancel₀ (by positivity)

end ArithmeticCore.MilnorWood2.Genus2.LaurentFiltrations
