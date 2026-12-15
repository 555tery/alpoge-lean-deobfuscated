/- Reading edition
Combines subspace, local place, height and counting hypotheses to establish step bound
statements, proves computability of the step bound via bounded suprema, and derives
computable final bounds.
-/

module
public import P.Roth.P.PolynomialExponentialSumBounds
public import P.Roth.S.SubspaceTheoremCorollaries

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open NumberField

private theorem nat_mul_le_of_le {b a : ℕ} {X k : ℝ} (hb : b ≤ a) (hX : 0 ≤ X)
    (hk : (a : ℝ) * X ≤ k) : (b : ℝ) * X ≤ k :=
  le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hb) hX) hk

theorem step_bound_of_place_bound {A R : ℕ → ℕ → ℕ → ℕ} {c1_2 : ℕ → ℕ} (hS : UniformZeroSumProximityBound A)
    (hR : ExponentialPolynomialZeroBounds R) (hL : NonTorsionHeightLowerBound c1_2) (hP : infinitePlaceSumFrameBound) (hSub : nonvanishingTermSelection)
    (hH : selectedTermHeightBounds) (hC : exponentialSumErrorEstimate) : InfinitePlaceExponentialSumBounds (exponentialSumThreshold A R c1_2) := by
  intro n e d t hn K _ _ hd α P hnd hIndexWeightEq k hk w i hi
  obtain ⟨hNonneg, hAD⟩ := height_basic_bounds.1 K n α
  have hD0 : 0 ≤ Real.log |(discr K : ℝ)| := by simp only [formHeightWithDiscriminant] at hAD; linarith
  have hTotalHeightNonneg : 0 ≤ exponentialPolynomialHeight e α P := by
    simp only [exponentialPolynomialHeight]; exact add_nonneg hNonneg (Finset.sum_nonneg fun l _ => (height_basic_bounds.1 K _ _).1)
  set X : ℝ := 1 + exponentialPolynomialHeight e α P + Real.log |(discr K : ℝ)| with hX
  have hX1 : 1 ≤ X := by linarith
  have hBasicBound : 1 ≤ d := by rw [← hd]; exact Module.finrank_pos
  have hRBound2 : ((maxSubsumBound R n e d : ℝ) + 1) * X ≤ k := by
    have h := nat_mul_le_of_le (b := maxSubsumBound R n e d + 1) (by simp only [exponentialSumThreshold]; omega) (by linarith) hk
    push_cast at h; exact h
  obtain ⟨m, ι, hinj, hSubAux, hsupp, hsum, hy0, hu0, hNormV⟩ := hSub R hR K n e d hd α P hnd hIndexWeightEq k hRBound2 ⟨i, hi⟩
  obtain ⟨relativeMass, rfl⟩ := hsupp i hi
  obtain ⟨hUpperBound10, hhy, hCancels7, ⟨T, hT, hTBound⟩, hMulLe24, -, hENonneg, hDetermined⟩ :=
    hH c1_2 hL K n e d hd hn α P hnd hIndexWeightEq k m ι hinj hSubAux
  set y := selectedExponentialTerms α P ι k with hy
  set E := polynomialEvalHeightBound e α P k with hE
  have hm1 : 1 ≤ m := relativeMass.pos
  have hmn : m ≤ n := by simpa using Fintype.card_le_of_injective ι hinj
  have ha0 : 0 ≤ absoluteLogProjectiveHeight α := by
    by_contra h; push_neg at h; nlinarith [show (0 : ℝ) ≤ c1_2 d from Nat.cast_nonneg _]
  have hkReal : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hKey5 : exponentialSumErrorThreshold (maxAdjustedSubspaceBound A n d t) (c1_2 d) n e d t ≤ exponentialSumThreshold A R c1_2 n e d t := by
    simp only [exponentialSumThreshold]; omega
  have hFinrankPos : (d : ℝ) * E ≤ 1 / ((t : ℝ) + 1) * k * absoluteLogProjectiveHeight α := by
    have h := (hC _ _ (c1_2 d) n e d t 1 k X E 0 (absoluteLogProjectiveHeight α) 0 0 hKey5 hk hBasicBound le_rfl (by omega) hX1 hENonneg le_rfl
      (by linarith) hUpperBound10 (by push_cast; nlinarith) (fun h => absurd h (by norm_num))
      (mul_nonneg (by positivity) (by linarith))).2
    simp only [mul_zero, zero_div, add_zero] at h; exact h
  rw [hsum]
  have hu : 0 < w (∑ l, y l) := InfinitePlace.pos_iff.mpr hu0
  have general_type_specialization_of_inputs : 0 < w (y relativeMass) := InfinitePlace.pos_iff.mpr (hy0 relativeMass)
  have hNPos3 : w (y relativeMass) ≤ infiniteNorm2 w y := le_ciSup (f := fun j => w (y j)) (Set.finite_range _).bddAbove relativeMass
  have hNPos : 0 < infiniteNorm2 w y := lt_of_lt_of_le general_type_specialization_of_inputs hNPos3
  set Λ := Real.log (infiniteNorm2 w y / w (∑ l, y l)) with hΛ
  have hfin : (d : ℝ) * E + Λ ≤ 1 / ((t : ℝ) + 1) * k * absoluteLogProjectiveHeight α := by
    rcases le_or_gt Λ 0 with hLambdaNonneg | hLambdaNonneg
    · linarith
    have hHalfBound : 2 ≤ m := by
      by_contra hm
      obtain rfl : m = 1 := by omega
      have h1 : infiniteNorm2 w y = w (∑ l, y l) := by
        simp only [infiniteNorm2, Fin.sum_univ_one]; exact ciSup_unique
      rw [hΛ, h1, div_self (ne_of_gt hu), Real.log_one] at hLambdaNonneg
      exact lt_irrefl _ hLambdaNonneg
    set x : Fin (m + 1) → K := Fin.cons (-(∑ l, y l)) y with hx
    have hxs : (fun j : Fin m => x j.succ) = y := funext fun j => by simp [hx]
    have hx0 : ∑ j, x j = 0 := by simp [hx, Fin.sum_cons]
    have hComposite := hC _ _ (c1_2 d) n e d t m k X E 0 (absoluteLogProjectiveHeight α) (absoluteLogProjectiveHeight y) (Real.log (placesNormProduct T)) hKey5 hk hBasicBound hm1 hmn
      hX1 hENonneg le_rfl (by linarith) hUpperBound10 hhy hCancels7 (by linarith)
    have hAs : (A m d (4 * d * (t + 1)) : ℝ) * hhNonneg2 (sumAndCoordinateForms (K := K) m) <
        absoluteLogProjectiveHeight (fun j : Fin m => x j.succ) := by
      rw [hxs, sum_coordinate_forms_discriminant_identity K m]
      have hle : A m d (4 * d * (t + 1)) ≤ maxAdjustedSubspaceBound A n d t :=
        Finset.le_sup (f := fun m => A m d (4 * d * (t + 1))) (Finset.mem_range.mpr (by omega))
      have hle' : (A m d (4 * d * (t + 1)) : ℝ) ≤ maxAdjustedSubspaceBound A n d t := by exact_mod_cast hle
      calc (A m d (4 * d * (t + 1)) : ℝ) * (1 + Real.log |(discr K : ℝ)|)
          ≤ (maxAdjustedSubspaceBound A n d t : ℝ) * X := mul_le_mul hle' (by linarith) (by linarith) (Nat.cast_nonneg _)
        _ < absoluteLogProjectiveHeight y := hComposite.1 hHalfBound
    obtain ⟨archIndex, finiteIndex3, hFApplied, hMain7⟩ := hP K m hHalfBound y hy0 hu0 T hT w
    have hs1 := hS m d (4 * d * (t + 1)) hHalfBound K hd x hx0 hNormV hAs T archIndex finiteIndex3 hFApplied
    rw [hxs] at hs1
    have hdAux2 : (Module.finrank ℚ K : ℝ) = d := by rw [hd]
    rw [hdAux2] at hMain7 hs1
    have hdNonneg : (0 : ℝ) < d := by exact_mod_cast hBasicBound
    have hdCastNe : (d : ℝ) ≠ 0 := hdNonneg.ne'
    set q : ℝ := ((4 * d * (t + 1) : ℕ) : ℝ) + 1 with hq
    have hqPos2 : q ≠ 0 := by rw [hq]; positivity
    have h1 : (w.mult : ℝ) / d * Λ ≤ absoluteLogProjectiveHeight y / q + (m.choose 2 : ℝ) * (Real.log (placesNormProduct T) / d) := by
      have e1 : ((m : ℝ) + 1 / q) * absoluteLogProjectiveHeight y = m * absoluteLogProjectiveHeight y + absoluteLogProjectiveHeight y / q := by ring
      linarith
    have h2 : (w.mult : ℝ) * Λ ≤ d * absoluteLogProjectiveHeight y / q + (m.choose 2 : ℝ) * Real.log (placesNormProduct T) := by
      have h3 := mul_le_mul_of_nonneg_left h1 hdNonneg.le
      have e2 : (d : ℝ) * ((w.mult : ℝ) / d * Λ) = w.mult * Λ := by field_simp
      have e3 : (d : ℝ) * (absoluteLogProjectiveHeight y / q + (m.choose 2 : ℝ) * (Real.log (placesNormProduct T) / d)) =
          d * absoluteLogProjectiveHeight y / q + (m.choose 2 : ℝ) * Real.log (placesNormProduct T) := by field_simp
      linarith
    have h4 : Λ ≤ (w.mult : ℝ) * Λ := le_mul_of_one_le_left hLambdaNonneg.le InfinitePlace.one_le_mult
    linarith [hComposite.2]
  have key : w (α (ι relativeMass)) ^ k * Real.exp (-(d * E)) ≤ infiniteNorm2 w y := by
    have h1 : w (y relativeMass) = w ((P (ι relativeMass)).eval (k : K)) * w (α (ι relativeMass)) ^ k := by
      simp only [hy, selectedExponentialTerms, map_mul, map_pow]
    calc w (α (ι relativeMass)) ^ k * Real.exp (-(d * E)) ≤ w (α (ι relativeMass)) ^ k * w ((P (ι relativeMass)).eval (k : K)) :=
          mul_le_mul_of_nonneg_left (hMulLe24 w relativeMass) (pow_nonneg (apply_nonneg _ _) _)
      _ = w (y relativeMass) := by rw [h1]; ring
      _ ≤ infiniteNorm2 w y := hNPos3
  have hwu : w (∑ l, y l) = infiniteNorm2 w y * Real.exp (-Λ) := by
    rw [Real.exp_neg, hΛ, Real.exp_log (div_pos hNPos hu)]; field_simp
  rw [hwu]
  calc w (α (ι relativeMass)) ^ k * Real.exp (-(1 / ((t : ℝ) + 1)) * k * absoluteLogProjectiveHeight α)
      ≤ w (α (ι relativeMass)) ^ k * Real.exp (-(d * E)) * Real.exp (-Λ) := by
        rw [mul_assoc (w (α (ι relativeMass)) ^ k), ← Real.exp_add]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (pow_nonneg (apply_nonneg _ _) _)
    _ ≤ infiniteNorm2 w y * Real.exp (-Λ) := mul_le_mul_of_nonneg_right key (Real.exp_pos _).le


open Classical in
theorem step_bound_of_alt_place_bound {A R : ℕ → ℕ → ℕ → ℕ} {c1_2 : ℕ → ℕ} (hS : UniformZeroSumProximityBound A)
    (hR : ExponentialPolynomialZeroBounds R) (hL : NonTorsionHeightLowerBound c1_2) (hP : finitePlaceSumFrameBound) (hSub : nonvanishingTermSelection)
    (hH : selectedTermHeightBounds) (hC : exponentialSumErrorEstimate) : FinitePlaceExponentialSumBounds (exponentialSumThreshold A R c1_2) := by
  intro n e d t hn K _ _ hd α P hnd hIndexWeightEq v k hk i hi
  obtain ⟨hNonneg, hAD⟩ := height_basic_bounds.1 K n α
  have hD0 : 0 ≤ Real.log |(discr K : ℝ)| := by simp only [formHeightWithDiscriminant] at hAD; linarith
  have hTotalHeightNonneg : 0 ≤ exponentialPolynomialHeight e α P := by
    simp only [exponentialPolynomialHeight]; exact add_nonneg hNonneg (Finset.sum_nonneg fun l _ => (height_basic_bounds.1 K _ _).1)
  set Y : ℝ := Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) with hYBound7
  have hYNonneg : 0 ≤ Y := Real.log_nonneg (by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr fun h => v.maximalIdeal.ne_bot (Ideal.absNorm_eq_zero_iff.mp h))
  set X : ℝ := 1 + exponentialPolynomialHeight e α P + Real.log |(discr K : ℝ)| + Y with hX
  have hX1 : 1 ≤ X := by linarith
  have hBasicBound : 1 ≤ d := by rw [← hd]; exact Module.finrank_pos
  have hRBound2 : ((maxSubsumBound R n e d : ℝ) + 1) * (1 + exponentialPolynomialHeight e α P + Real.log |(discr K : ℝ)|) ≤ k := by
    have h := nat_mul_le_of_le (b := maxSubsumBound R n e d + 1) (by simp only [exponentialSumThreshold]; omega) (by linarith) hk
    push_cast at h
    have h' : ((maxSubsumBound R n e d : ℝ) + 1) * (1 + exponentialPolynomialHeight e α P + Real.log |(discr K : ℝ)|) ≤
        ((maxSubsumBound R n e d : ℝ) + 1) * X := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  obtain ⟨m, ι, hinj, hSubAux, hsupp, hsum, hy0, hu0, hNormV⟩ := hSub R hR K n e d hd α P hnd hIndexWeightEq k hRBound2 ⟨i, hi⟩
  obtain ⟨relativeMass, rfl⟩ := hsupp i hi
  obtain ⟨hUpperBound10, hhy, hCancels7, ⟨T, hT, hTBound⟩, -, hvProp, hENonneg, hDetermined⟩ :=
    hH c1_2 hL K n e d hd hn α P hnd hIndexWeightEq k m ι hinj hSubAux
  set y := selectedExponentialTerms α P ι k with hy
  set E := polynomialEvalHeightBound e α P k with hE
  have hm1 : 1 ≤ m := relativeMass.pos
  have hmn : m ≤ n := by simpa using Fintype.card_le_of_injective ι hinj
  have ha0 : 0 ≤ absoluteLogProjectiveHeight α := by
    by_contra h; push_neg at h; nlinarith [show (0 : ℝ) ≤ c1_2 d from Nat.cast_nonneg _]
  have hkReal : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg _
  have hEstimate43 : E ≤ (1 + e) * X + e * Real.log ((k : ℝ) + 1) := by
    have : (1 + (e : ℝ)) * X = (1 + e) * (1 + exponentialPolynomialHeight e α P + Real.log |(discr K : ℝ)|) + (1 + e) * Y := by
      rw [hX]; ring
    nlinarith [mul_nonneg he0 hYNonneg]
  have hIndep3 : E + Y ≤ (1 + e) * X + e * Real.log ((k : ℝ) + 1) := by
    have : (1 + (e : ℝ)) * X = (1 + e) * (1 + exponentialPolynomialHeight e α P + Real.log |(discr K : ℝ)|) + Y + e * Y := by
      rw [hX]; ring
    nlinarith [mul_nonneg he0 hYNonneg]
  have hKey5 : exponentialSumErrorThreshold (maxAdjustedSubspaceBound A n d t) (c1_2 d) n e d t ≤ exponentialSumThreshold A R c1_2 n e d t := by
    simp only [exponentialSumThreshold]; omega
  have hFinrankPos : (d : ℝ) * E ≤ 1 / ((t : ℝ) + 1) * k * absoluteLogProjectiveHeight α := by
    have h := (hC _ _ (c1_2 d) n e d t 1 k X E 0 (absoluteLogProjectiveHeight α) 0 0 hKey5 hk hBasicBound le_rfl (by omega) hX1 hENonneg le_rfl
      (by linarith) hUpperBound10 (by push_cast; nlinarith) (fun h => absurd h (by norm_num))
      (mul_nonneg (by positivity) (by linarith))).2
    simp only [mul_zero, zero_div, add_zero] at h; exact h
  rw [hsum]
  have hu : 0 < v (∑ l, y l) := FinitePlace.pos_iff.mpr hu0
  have general_type_specialization_of_inputs : 0 < v (y relativeMass) := FinitePlace.pos_iff.mpr (hy0 relativeMass)
  have hNPos3 : v (y relativeMass) ≤ finiteNorm2 v y := le_ciSup (f := fun j => v (y j)) (Set.finite_range _).bddAbove relativeMass
  have hNPos : 0 < finiteNorm2 v y := lt_of_lt_of_le general_type_specialization_of_inputs hNPos3
  set Λ := Real.log (finiteNorm2 v y / v (∑ l, y l)) with hΛ
  have hfin : (d : ℝ) * E + Λ ≤ 1 / ((t : ℝ) + 1) * k * absoluteLogProjectiveHeight α := by
    rcases le_or_gt Λ 0 with hLambdaNonneg | hLambdaNonneg
    · linarith
    have hHalfBound : 2 ≤ m := by
      by_contra hm
      obtain rfl : m = 1 := by omega
      have h1 : finiteNorm2 v y = v (∑ l, y l) := by
        simp only [finiteNorm2, Fin.sum_univ_one]; exact ciSup_unique
      rw [hΛ, h1, div_self (ne_of_gt hu), Real.log_one] at hLambdaNonneg
      exact lt_irrefl _ hLambdaNonneg
    set x : Fin (m + 1) → K := Fin.cons (-(∑ l, y l)) y with hx
    have hxs : (fun j : Fin m => x j.succ) = y := funext fun j => by simp [hx]
    have hx0 : ∑ j, x j = 0 := by simp [hx, Fin.sum_cons]
    obtain ⟨archIndex, finiteIndex3, hFApplied, hMain7, hnorm⟩ := hP K m hHalfBound y hy0 hu0 T hT v
    have hdNonneg : (0 : ℝ) < d := by exact_mod_cast hBasicBound
    have hdCastNe : (d : ℝ) ≠ 0 := hdNonneg.ne'
    have hm0 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    have hYBound11 : Y ≤ 4 * d * m * Y := by
      have hTranslatedDist : (1 : ℝ) ≤ d := by exact_mod_cast hBasicBound
      have hPowFortyOne : (1 : ℝ) ≤ 4 * d * m := by
        calc (1 : ℝ) ≤ 4 * 1 * 1 := by norm_num
          _ ≤ 4 * d * m := by gcongr
      exact le_mul_of_one_le_left hYNonneg hPowFortyOne
    have hComposite := hC _ _ (c1_2 d) n e d t m k X E Y (absoluteLogProjectiveHeight α) (absoluteLogProjectiveHeight y) (Real.log (placesNormProduct (insert v T))) hKey5 hk
      hBasicBound hm1 hmn hX1 hENonneg hYNonneg hIndep3 hUpperBound10 hhy hCancels7 (by linarith)
    have hAs : (A m d (4 * d * (t + 1)) : ℝ) * hhNonneg2 (sumAndCoordinateForms (K := K) m) <
        absoluteLogProjectiveHeight (fun j : Fin m => x j.succ) := by
      rw [hxs, sum_coordinate_forms_discriminant_identity K m]
      have hle : A m d (4 * d * (t + 1)) ≤ maxAdjustedSubspaceBound A n d t :=
        Finset.le_sup (f := fun m => A m d (4 * d * (t + 1))) (Finset.mem_range.mpr (by omega))
      have hle' : (A m d (4 * d * (t + 1)) : ℝ) ≤ maxAdjustedSubspaceBound A n d t := by exact_mod_cast hle
      calc (A m d (4 * d * (t + 1)) : ℝ) * (1 + Real.log |(discr K : ℝ)|)
          ≤ (maxAdjustedSubspaceBound A n d t : ℝ) * X := mul_le_mul hle' (by linarith) (by linarith) (Nat.cast_nonneg _)
        _ < absoluteLogProjectiveHeight y := hComposite.1 hHalfBound
    have hs1 := hS m d (4 * d * (t + 1)) hHalfBound K hd x hx0 hNormV hAs _ archIndex finiteIndex3 hFApplied
    rw [hxs] at hs1
    have hdAux2 : (Module.finrank ℚ K : ℝ) = d := by rw [hd]
    rw [hdAux2] at hMain7 hs1
    set q : ℝ := ((4 * d * (t + 1) : ℕ) : ℝ) + 1 with hq
    have hqPos2 : q ≠ 0 := by rw [hq]; positivity
    have h1 : Λ / d ≤ absoluteLogProjectiveHeight y / q + (m.choose 2 : ℝ) * (Real.log (placesNormProduct (insert v T)) / d) := by
      have e1 : ((m : ℝ) + 1 / q) * absoluteLogProjectiveHeight y = m * absoluteLogProjectiveHeight y + absoluteLogProjectiveHeight y / q := by ring
      linarith
    have h2 : Λ ≤ d * absoluteLogProjectiveHeight y / q + (m.choose 2 : ℝ) * Real.log (placesNormProduct (insert v T)) := by
      have h3 := mul_le_mul_of_nonneg_left h1 hdNonneg.le
      have e2 : (d : ℝ) * (Λ / d) = Λ := by field_simp
      have e3 : (d : ℝ) * (absoluteLogProjectiveHeight y / q + (m.choose 2 : ℝ) * (Real.log (placesNormProduct (insert v T)) / d)) =
          d * absoluteLogProjectiveHeight y / q + (m.choose 2 : ℝ) * Real.log (placesNormProduct (insert v T)) := by field_simp
      linarith
    linarith [hComposite.2]
  have key : v (α (ι relativeMass)) ^ k * Real.exp (-(d * E)) ≤ finiteNorm2 v y := by
    have h1 : v (y relativeMass) = v ((P (ι relativeMass)).eval (k : K)) * v (α (ι relativeMass)) ^ k := by
      simp only [hy, selectedExponentialTerms, map_mul, map_pow]
    calc v (α (ι relativeMass)) ^ k * Real.exp (-(d * E)) ≤ v (α (ι relativeMass)) ^ k * v ((P (ι relativeMass)).eval (k : K)) :=
          mul_le_mul_of_nonneg_left (hvProp v relativeMass) (pow_nonneg (apply_nonneg _ _) _)
      _ = v (y relativeMass) := by rw [h1]; ring
      _ ≤ finiteNorm2 v y := hNPos3
  have hvu : v (∑ l, y l) = finiteNorm2 v y * Real.exp (-Λ) := by
    rw [Real.exp_neg, hΛ, Real.exp_log (div_pos hNPos hu)]; field_simp
  rw [hvu]
  calc v (α (ι relativeMass)) ^ k * Real.exp (-(1 / ((t : ℝ) + 1)) * k * absoluteLogProjectiveHeight α)
      ≤ v (α (ι relativeMass)) ^ k * Real.exp (-(d * E)) * Real.exp (-Λ) := by
        rw [mul_assoc (v (α (ι relativeMass)) ^ k), ← Real.exp_add]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (pow_nonneg (apply_nonneg _ _) _)
    _ ≤ finiteNorm2 v y * Real.exp (-Λ) := mul_le_mul_of_nonneg_right key (Real.exp_pos _).le


theorem final_bound_of_place_bound {A : ℕ → ℕ → ℕ → ℕ} (hS : UniformZeroSumProximityBound A) (hP : infinitePlaceSumFrameBound)
    (hSub : nonvanishingTermSelection) (hH : selectedTermHeightBounds) (hC : exponentialSumErrorEstimate) : InfinitePlaceSumBoundExistence :=
  fun n e d t hn => ⟨_, step_bound_of_place_bound hS (recurrence_bound_of_subspace hS)
    height_gap_of_not_root_of_unity hP hSub hH hC n e d t hn⟩

theorem final_bound_of_alt_place_bound {A : ℕ → ℕ → ℕ → ℕ} (hS : UniformZeroSumProximityBound A) (hP : finitePlaceSumFrameBound)
    (hSub : nonvanishingTermSelection) (hH : selectedTermHeightBounds) (hC : exponentialSumErrorEstimate) : FinitePlaceSumBoundExistence :=
  fun n e d t hn => ⟨_, step_bound_of_alt_place_bound hS (recurrence_bound_of_subspace hS)
    height_gap_of_not_root_of_unity hP hSub hH hC n e d t hn⟩

private theorem computable_range_sup {σ : Type} [Primcodable σ] {F : σ × ℕ → ℕ} (hF : Computable F)
    {g : σ → ℕ} (hg : Computable g) :
    Computable fun a : σ => (Finset.range (g a + 1)).sup fun m => F (a, m) := by
  have hStep17 : Computable fun x : σ × ℕ × ℕ => max (F (x.1, x.2.1)) x.2.2 :=
    Primrec.nat_max.to_comp.comp (hF.comp (Computable.fst.pair (Computable.fst.comp Computable.snd)))
      (Computable.snd.comp Computable.snd)
  exact (Computable.nat_rec (σ := ℕ) (Primrec.succ.to_comp.comp hg) (computable_nat_const 0) hStep17.to₂).of_eq fun a =>
    (range_sup_eq_nat_rec (fun m => F (a, m)) (g a + 1)).symm

theorem step_bound_computable {A R : ℕ × ℕ × ℕ → ℕ} {c1_2 : ℕ → ℕ} (hA : Computable A) (hR : Computable R)
    (hc : Computable c1_2) : Computable fun p : ℕ × ℕ × ℕ × ℕ =>
      exponentialSumThreshold (fun n d t => A (n, d, t)) (fun n e d => R (n, e, d)) c1_2 p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  have hn : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.1 := Computable.fst
  have he : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
  have hd : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have ht : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.2 :=
    Computable.snd.comp (Computable.snd.comp Computable.snd)
  have hFAux : Computable fun x : (ℕ × ℕ × ℕ × ℕ) × ℕ =>
      A (x.2, x.1.2.2.1, 4 * x.1.2.2.1 * (x.1.2.2.2 + 1)) :=
    hA.comp (Computable.snd.pair ((hd.comp Computable.fst).pair
      (computable_nat_mul (computable_nat_mul (computable_nat_const 4) (hd.comp Computable.fst)) (computable_nat_add (ht.comp Computable.fst) (computable_nat_const 1)))))
  have hS : Computable fun p : ℕ × ℕ × ℕ × ℕ => maxAdjustedSubspaceBound (fun n d t => A (n, d, t)) p.1 p.2.2.1 p.2.2.2 :=
    (computable_range_sup hFAux hn).of_eq fun p => rfl
  have hFBound : Computable fun x : (ℕ × ℕ × ℕ × ℕ) × ℕ => R (x.2, x.1.2.1, x.1.2.2.1) :=
    hR.comp (Computable.snd.pair ((he.comp Computable.fst).pair (hd.comp Computable.fst)))
  have hM : Computable fun p : ℕ × ℕ × ℕ × ℕ => maxSubsumBound (fun n e d => R (n, e, d)) p.1 p.2.1 p.2.2.1 :=
    (computable_range_sup hFBound hn).of_eq fun p => rfl
  have hc' : Computable fun p : ℕ × ℕ × ℕ × ℕ => c1_2 p.2.2.1 := hc.comp hd
  have h6 : Computable fun p : ℕ × ℕ × ℕ × ℕ => 6 * c1_2 p.2.2.1 * (p.2.2.2 + 1) * p.2.2.1 * p.1 ^ 3 :=
    computable_nat_mul (computable_nat_mul (computable_nat_mul (computable_nat_mul (computable_nat_const 6) hc') (computable_nat_add ht (computable_nat_const 1))) hd) (computable_nat_pow hn (computable_nat_const 3))
  have hB1 := computable_nat_mul h6 (computable_nat_add (computable_nat_const 1) he)
  have hTwoLe := computable_nat_mul h6 he
  have hp1 := computable_nat_add (computable_nat_add (computable_nat_mul (computable_nat_const 2) hB1) (computable_nat_pow hTwoLe (computable_nat_const 2))) (computable_nat_const 1)
  have hEvalEq2 := computable_nat_add (computable_nat_mul hc' hS) (computable_nat_mul (computable_nat_mul (computable_nat_const 2) hc') (computable_nat_add (computable_nat_const 1) he))
  have hCompAux6 := computable_nat_mul (computable_nat_mul (computable_nat_const 2) hc') he
  have hp2 := computable_nat_add (computable_nat_add (computable_nat_mul (computable_nat_const 2) hEvalEq2) (computable_nat_pow hCompAux6 (computable_nat_const 2))) (computable_nat_const 1)
  exact (computable_nat_add (computable_nat_add (computable_nat_add hp1 hp2) hM) (computable_nat_const 1)).of_eq fun p => rfl

theorem computable_final_bound_of_place_bound (hS : ComputableZeroSumProximityBound) (hP : infinitePlaceSumFrameBound) (hSub : nonvanishingTermSelection)
    (hH : selectedTermHeightBounds) (hC : exponentialSumErrorEstimate) : ComputableInfinitePlaceSumBounds := by
  obtain ⟨A, hA, hW⟩ := hS
  have hWeighted2 := rec_bound_computable2 _ heightGapDenominator (computable_derived_ternary_bound A hA) dimBound_computable
  exact ⟨_, step_bound_computable hA hWeighted2 dimBound_computable,
    step_bound_of_place_bound hW (recurrence_bound_of_subspace hW) height_gap_of_not_root_of_unity hP hSub hH hC⟩

theorem computable_final_bound_of_alt_place (hS : ComputableZeroSumProximityBound) (hP : finitePlaceSumFrameBound) (hSub : nonvanishingTermSelection)
    (hH : selectedTermHeightBounds) (hC : exponentialSumErrorEstimate) : ComputableFinitePlaceSumBounds := by
  obtain ⟨A, hA, hW⟩ := hS
  have hWeighted2 := rec_bound_computable2 _ heightGapDenominator (computable_derived_ternary_bound A hA) dimBound_computable
  exact ⟨_, step_bound_computable hA hWeighted2 dimBound_computable,
    step_bound_of_alt_place_bound hW (recurrence_bound_of_subspace hW) height_gap_of_not_root_of_unity hP hSub
      hH hC⟩

end ArithmeticCore.Roth2.Subspace2
