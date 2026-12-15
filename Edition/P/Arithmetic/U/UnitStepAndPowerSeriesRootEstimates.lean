/- Reading edition
Assembles the unit induction step, derives Taylor identities for logarithmic ratios, and
proves root valuation and nonzero constant coefficient results under the stated
hypotheses.
-/

import P.Arithmetic.P.PowerSeriesRootFactorizationBounds

section

noncomputable section
namespace ArithmeticCore.ExtendedVars.PrimeDefects.InvariantTangentHeightBound
open Polynomial ArithmeticCore.One

namespace RootLogDerivIntegralStepOfAuxiliaryBounds

section Ring
variable {R : Type} [CommRing R] [Algebra ℚ R]

theorem normalized_derivative_monic_and_degree2 [Nontrivial R] {n : ℕ} {g : R[X]} (hg : g.Monic)
    (hd : g.natDegree = n + 1) :
    (normalizedDerivative n g).Monic ∧ (normalizedDerivative n g).natDegree = n := by
  have hc : ∀ m, (normalizedDerivative n g).coeff m =
      ((n + 1 : ℚ)⁻¹) • (g.coeff (m + 1) * ((m : R) + 1)) := by
    intro m
    rw [normalizedDerivative, coeff_smul, coeff_derivative]
  have hlead : g.coeff (n + 1) = 1 := hd ▸ hg.coeff_natDegree
  have hn : (normalizedDerivative n g).coeff n = 1 := by
    rw [hc, hlead, one_mul, Algebra.smul_def]
    have h : ((n : R) + 1) = algebraMap ℚ R (n + 1) := by simp
    rw [h, ← map_mul, inv_mul_cancel₀ (by positivity), map_one]
  have hle : (normalizedDerivative n g).natDegree ≤ n := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
    rw [hc, coeff_eq_zero_of_natDegree_lt (by omega), zero_mul, smul_zero]
  have hIndexWeightEq : (normalizedDerivative n g).natDegree = n :=
    natDegree_eq_of_le_of_coeff_ne_zero hle (by rw [hn]; exact one_ne_zero)
  exact ⟨by rw [Monic, leadingCoeff, hIndexWeightEq, hn], hIndexWeightEq⟩

theorem hasse_charpoly_monic_and_degree2 [Nontrivial R] (n k : ℕ) (g : R[X]) :
    (hasseDerivativeCompanionCharpoly n k g).Monic ∧ (hasseDerivativeCompanionCharpoly n k g).natDegree = n := by
  refine ⟨Matrix.charpoly_monic _, ?_⟩
  rw [hasseDerivativeCompanionCharpoly, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

theorem coeff_mem_root_invariants_of_lt {m k : ℕ} (g : R[X]) (hk : k < m) : g.coeff k ∈ recursiveCoeffs m g := by
  cases m with
  | zero => omega
  | succ m =>
    simp only [recursiveCoeffs, List.mem_append, List.mem_map, List.mem_range]
    exact Or.inl (Or.inl ⟨k, hk, rfl⟩)

theorem mem_root_invariants_of_normalized_deriv2 {n : ℕ} {g : R[X]} {s : R}
    (hs : s ∈ recursiveCoeffs n (normalizedDerivative n g)) :
    s ∈ recursiveCoeffs (n + 1) g := by
  simp only [recursiveCoeffs, List.mem_append]
  exact Or.inl (Or.inr hs)

theorem mem_root_invariants_of_hasse_charpoly2 {n k : ℕ} {g : R[X]} {s : R} (hk : k ≤ n)
    (hs : s ∈ recursiveCoeffs n (hasseDerivativeCompanionCharpoly n k g)) : s ∈ recursiveCoeffs (n + 1) g := by
  simp only [recursiveCoeffs, List.mem_append, List.mem_flatMap, List.mem_range]
  exact Or.inr ⟨k, by omega, hs⟩

end Ring

variable {L : Type} [Field L]

theorem coeff_eq_zero_of_constant_coeff_eq_zero [CharZero L] {m : ℕ} {P : (PowerSeries L)[X]} (hP : P.Monic)
    (hd : P.natDegree = m)
    (h : ∀ s ∈ recursiveCoeffs m P, PowerSeries.coeff 0 s = 0 → s = 0) (k : ℕ) :
    PowerSeries.coeff 0 (P.coeff k) = 0 → P.coeff k = 0 := by
  intro h0
  rcases lt_trichotomy k m with hk | rfl | hk
  · exact h _ (coeff_mem_root_invariants_of_lt P hk) h0
  · rw [← hd, hP.coeff_natDegree] at h0
    simp at h0
  · exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem coeff_one_eq_coeff_zero_mul_log_deriv {s : PowerSeries L} (h : PowerSeries.coeff 0 s = 0 → s = 0) :
    PowerSeries.coeff 1 s = PowerSeries.coeff 0 s * logDerivativeAtZero s := by
  by_cases h0 : PowerSeries.coeff 0 s = 0
  · simp [h h0]
  · rw [logDerivativeAtZero]
    field_simp

theorem eval_map_constant_coeff_eq_coeff_zero (p : (PowerSeries L)[X]) (s : PowerSeries L) :
    (p.map PowerSeries.constantCoeff).eval (PowerSeries.coeff 0 s) =
        PowerSeries.coeff 0 (p.eval s) := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      eval_map,
    eval₂_at_apply]

theorem eval_derivative_one_eq_sum2 (G : L[X]) (N : ℕ) (hG : G.natDegree ≤ N) :
    (derivative G).eval 1 = ∑ k ∈ Finset.range (N + 1), (k : L) * G.coeff k := by
  rw [derivative_eval, sum_over_range' G (fun m => by simp) (N + 1) (by omega)]
  exact Finset.sum_congr rfl fun k _ => by simp [mul_comm]

theorem nonarch_abv_sum_le (w : AbsoluteValue L ℝ) (hna : IsNonarchimedean w) (s : Finset ℕ)
    (f : ℕ → L) {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ i ∈ s, w (f i) ≤ B) : w (∑ i ∈ s, f i) ≤ B := by
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hna _ _).trans (max_le (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem abv_factorial_eq_one_of_le (w : AbsoluteValue L ℝ) (hna : IsNonarchimedean w) {m d : ℕ}
    (hmLe2 : m ≤ d)
    (hd : w (d.factorial : L) = 1) : w (m.factorial : L) = 1 := by
  obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial hmLe2
  have h1 : ∀ k : ℕ, w (k : L) ≤ 1 := fun k =>
      IsNonarchimedean.apply_natCast_le_one (by simp) (by simp) hna
  have h2 : w (d.factorial : L) = w (m.factorial : L) * w (c : L) := by
    rw [hc, Nat.cast_mul, map_mul]
  refine le_antisymm (h1 _) ?_
  nlinarith [h1 c, w.nonneg (m.factorial : L), w.nonneg (c : L)]

end RootLogDerivIntegralStepOfAuxiliaryBounds

theorem root_log_deriv_integral_step_of_aux_bounds : RootLogDerivIntegralStepOfAuxiliaryBounds := by
  intro hCB hContainment hTAux hConeValue hCP L _ _ _ w d n hnd hna hParam hB g hg hIndexWeightEq hS x hx hx0
  have hmLe2 := RootLogDerivIntegralStepOfAuxiliaryBounds.normalized_derivative_monic_and_degree2 hg hIndexWeightEq
  have hSubS : LevelConstantCoeffAndLogDerivCondition w n (normalizedDerivative n g) :=
    fun s hs => hS s (RootLogDerivIntegralStepOfAuxiliaryBounds.mem_root_invariants_of_normalized_deriv2 hs)
  have hunit : ∀ s ∈ recursiveCoeffs (n + 1) g, PowerSeries.coeff 0 s = 0 → s = 0 := fun s hs => (hS s hs).1
  have hlead : g.coeff (n + 1) = 1 := hIndexWeightEq ▸ hg.coeff_natDegree
  have hCoeffZeroNe : PowerSeries.coeff 0 x ≠ 0 :=
    hContainment L g x hg (RootLogDerivIntegralStepOfAuxiliaryBounds.coeff_eq_zero_of_constant_coeff_eq_zero
        hg hIndexWeightEq hunit) hx hx0
  obtain ⟨a, ha, hy, hwy, hApproxDist, hc, hApproxSpec⟩ := hCP L w n g x hg hIndexWeightEq hunit hx
  have hValLeOne : w (logDerivativeAtZero a) ≤ 1 := by
    by_cases ha0 : a = 0
    · simp [ha0, logDerivativeAtZero]
    · exact hB _ hmLe2.1 hmLe2.2 hSubS a (ha.resolve_left ha0) ha0
  have hCoeffOne : PowerSeries.coeff 1 a = PowerSeries.coeff 0 a * logDerivativeAtZero a := by
    refine RootLogDerivIntegralStepOfAuxiliaryBounds.coeff_one_eq_coeff_zero_mul_log_deriv fun h0 => ?_
    by_contra ha0
    exact hContainment L _ a hmLe2.1 (RootLogDerivIntegralStepOfAuxiliaryBounds.coeff_eq_zero_of_constant_coeff_eq_zero
        hmLe2.1 hmLe2.2 fun s hs => (hSubS s hs).1)
      (ha.resolve_left ha0) ha0 h0
  obtain ⟨y, rfl⟩ : ∃ y, x = a + y := ⟨x - a, by ring⟩
  simp only [add_sub_cancel_left] at hy hwy hApproxDist
  rcases hy with hy0 | hy0
  · rw [hy0, add_zero]
    exact hValLeOne
  have hjc : ∀ k ∈ Finset.range (n + 1 + 1), w (logDerivativeAtZero ((hasseDeriv k g).eval a)) ≤ 1 := by
    intro k hk
    rw [Finset.mem_range] at hk
    by_cases hkEq3 : k = n + 1
    · subst hkEq3
      have h1 : hasseDeriv (n + 1) g = 1 := by
        ext m
        rw [hasseDeriv_coeff, coeff_one]
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · simp [hlead]
        · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
          simp [hm.ne']
      rw [h1, eval_one]
      simp [logDerivativeAtZero]
    have hk' : k ≤ n := by omega
    by_cases hEvalZero21 : (hasseDeriv k g).eval a = 0
    · rw [hEvalZero21]
      simp [logDerivativeAtZero]
    by_cases ha0 : a = 0
    · have h0 : (hasseDeriv k g).eval a = g.coeff k := by
        rw [ha0, ← coeff_zero_eq_eval_zero, hasseDeriv_coeff]
        simp
      rw [h0]
      exact (hS _ (RootLogDerivIntegralStepOfAuxiliaryBounds.coeff_mem_root_invariants_of_lt g (by omega))).2
    · have hPair := RootLogDerivIntegralStepOfAuxiliaryBounds.hasse_charpoly_monic_and_degree2 n k g
      exact hB _ hPair.1 hPair.2 (fun s hs => hS s (RootLogDerivIntegralStepOfAuxiliaryBounds.mem_root_invariants_of_hasse_charpoly2 hk' hs)) _
        (hApproxSpec ha0 k hk') hEvalZero21
  have hsub : PowerSeries.coeff 0 (a + y) - PowerSeries.coeff 0 a = PowerSeries.coeff 0 y := by
    rw [map_add]
    ring
  have hRoot : (g.map PowerSeries.constantCoeff).eval (PowerSeries.coeff 0 (a + y)) = 0 := by
    rw [RootLogDerivIntegralStepOfAuxiliaryBounds.eval_map_constant_coeff_eq_coeff_zero, hx, map_zero]
  have hNonzero : PowerSeries.coeff 0 a ≠ PowerSeries.coeff 0 (a + y) := by
    intro h
    apply hy0
    rw [map_add] at h
    linear_combination -h
  obtain ⟨hGOne, hG3, hDegreeAux, hIdentity, hGAux⟩ := hConeValue L w (g.map PowerSeries.constantCoeff) _ _ hRoot hNonzero
    fun b hb => by rw [hsub]; exact hApproxDist b hb
  rw [hsub] at hGOne hG3 hIdentity hGAux
  set G := (g.map PowerSeries.constantCoeff).comp
    (C (PowerSeries.coeff 0 a) + C (PowerSeries.coeff 0 y) * X)
  have hz : ∀ k, PowerSeries.coeff 0 ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k =
      G.coeff k := by
    intro k
    rw [hGAux, hasseDeriv_map, RootLogDerivIntegralStepOfAuxiliaryBounds.eval_map_constant_coeff_eq_coeff_zero]
  have hNatDegreeLe : G.natDegree ≤ n + 1 := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
    rw [← hz, hasseDeriv_eq_zero_of_lt_natDegree g m (by omega), eval_zero, map_zero, zero_mul]
  have hD0 : (derivative G).eval 1 ≠ 0 := by
    rw [hG3]
    exact mul_ne_zero hy0 hDegreeAux
  have hfac : w ((n + 1).factorial : L) = 1 := RootLogDerivIntegralStepOfAuxiliaryBounds.abv_factorial_eq_one_of_le w hna hnd hParam
  have hCoeffLeDeriv : ∀ k, w (G.coeff k) ≤ w ((derivative G).eval 1) := by
    intro k
    have := (hCB L w G (n + 1) k hNatDegreeLe hGOne hIdentity).2 hna
    rwa [hfac, inv_one, one_mul] at this
  obtain ⟨-, hT⟩ := hTAux L g a y hx hy0 hc
  rw [hIndexWeightEq] at hT
  simp only [hz] at hT
  rw [← RootLogDerivIntegralStepOfAuxiliaryBounds.eval_derivative_one_eq_sum2 G (n + 1) hNatDegreeLe] at hT
  have hValYLeOne : w (logDerivativeAtZero y) ≤ 1 := by
    have hpos : 0 < w ((derivative G).eval 1) := w.pos hD0
    have hsum : w ((derivative G).eval 1 * logDerivativeAtZero y) ≤ w ((derivative G).eval 1) * 1 := by
      rw [eq_neg_of_add_eq_zero_left hT, w.map_neg, mul_one]
      refine RootLogDerivIntegralStepOfAuxiliaryBounds.nonarch_abv_sum_le w hna _ _ hpos.le fun k hk => ?_
      rw [map_mul]
      calc w (G.coeff k) * w (logDerivativeAtZero ((hasseDeriv k g).eval a))
          ≤ w ((derivative G).eval 1) * 1 := mul_le_mul (hCoeffLeDeriv k) (hjc k hk) (w.nonneg _) hpos.le
        _ = w ((derivative G).eval 1) := mul_one _
    rw [map_mul] at hsum
    exact le_of_mul_le_mul_left hsum hpos
  have hy1 : PowerSeries.coeff 1 y = PowerSeries.coeff 0 y * logDerivativeAtZero y :=
      RootLogDerivIntegralStepOfAuxiliaryBounds.coeff_one_eq_coeff_zero_mul_log_deriv fun h => absurd h hy0
  have hAddFormula : logDerivativeAtZero (a + y) =
      (PowerSeries.coeff 0 a * logDerivativeAtZero a + PowerSeries.coeff 0 y * logDerivativeAtZero y) / PowerSeries.coeff 0
          (a + y) := by
    rw [logDerivativeAtZero, map_add, hCoeffOne, hy1]
  have hxpos : 0 < w (PowerSeries.coeff 0 (a + y)) := w.pos hCoeffZeroNe
  have hwa : w (PowerSeries.coeff 0 a) ≤ w (PowerSeries.coeff 0 (a + y)) := by
    have h := hna (PowerSeries.coeff 0 (a + y)) (-PowerSeries.coeff 0 y)
    have e : PowerSeries.coeff 0 (a + y) + -PowerSeries.coeff 0 y = PowerSeries.coeff 0 a := by
      rw [map_add]
      ring
    rw [e, w.map_neg] at h
    exact h.trans (max_le le_rfl hwy)
  rw [hAddFormula, map_div₀, div_le_one hxpos]
  refine (hna _ _).trans (max_le ?_ ?_) <;> rw [map_mul]
  · exact (mul_le_mul hwa hValLeOne (w.nonneg _) hxpos.le).trans (mul_one _).le
  · exact (mul_le_mul hwy hValYLeOne (w.nonneg _) hxpos.le).trans (mul_one _).le

end ArithmeticCore.ExtendedVars.PrimeDefects.InvariantTangentHeightBound

end

end

section

noncomputable section
namespace ArithmeticCore.ExtendedVars.PrimeDefects.InvariantTangentHeightBound
open Polynomial ArithmeticCore.One

private lemma eval_add_eq_sum_hasse_deriv {R : Type} [CommRing R] (g : R[X]) (a y : R) :
    g.eval (a + y) = ∑ k ∈ Finset.range (g.natDegree + 1), (hasseDeriv k g).eval a * y ^ k := by
  rw [add_comm, ← taylor_eval, eval_eq_sum_range, natDegree_taylor]
  simp only [taylor_coeff]

private lemma coeff_one_mul_pow_eq_log_deriv {L : Type} [Field L] (c y : PowerSeries L) (k : ℕ)
    (hy : PowerSeries.coeff 0 y ≠ 0) (hc : PowerSeries.coeff 0 c = 0 → c = 0) :
    PowerSeries.coeff 1 (c * y ^ k) =
      (k : L) * (PowerSeries.coeff 0 c * PowerSeries.coeff 0 y ^ k) * logDerivativeAtZero y +
        PowerSeries.coeff 0 c * PowerSeries.coeff 0 y ^ k * logDerivativeAtZero c := by
  by_cases h0 : PowerSeries.coeff 0 c = 0
  · simp [hc h0]
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] at hy h0
    simp only [logDerivativeAtZero, PowerSeries.coeff_one_mul, PowerSeries.coeff_one_pow, map_pow,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
    rcases k with _ | k
    · field_simp
      simp
    · field_simp
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      ring

theorem taylor_log_ratio_identity : TranslatedRootLogDerivIdentity := by
  intro L _ g a y hg hy hc
  have hsum := eval_add_eq_sum_hasse_deriv g a y
  rw [hg] at hsum
  constructor
  · have h := congrArg (PowerSeries.coeff 0) hsum
    simpa [map_sum, PowerSeries.coeff_zero_eq_constantCoeff_apply] using h.symm
  · have h := congrArg (PowerSeries.coeff 1) hsum
    rw [map_zero, map_sum] at h
    simp_rw [coeff_one_mul_pow_eq_log_deriv _ _ _ hy (hc _)] at h
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact h.symm

end ArithmeticCore.ExtendedVars.PrimeDefects.InvariantTangentHeightBound

end

end

section

noncomputable section
namespace ArithmeticCore.ExtendedVars.PrimeDefects.InvariantTangentHeightBound

open Finset

private theorem abs_sum_lt_of_pos {L : Type} [Field L] {w : AbsoluteValue L ℝ} (hna : IsNonarchimedean w)
    (s : Finset ℕ) (t : ℕ → L) {M : ℝ} (hM : 0 < M) (h : ∀ k ∈ s, w (t k) < M) :
    w (∑ k ∈ s, t k) < M := by
  induction s using Finset.induction_on with
  | empty => simpa using hM
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact lt_of_le_of_lt (hna _ _)
      (max_lt (h a (Finset.mem_insert_self a s)) (ih fun k hk => h k (Finset.mem_insert_of_mem hk)))

private theorem exists_ne_zero_pair_abs_eq_of_sum_eq_zero {L : Type} [Field L] {w : AbsoluteValue L ℝ}
    (hna : IsNonarchimedean w) (N : ℕ)
    (t : ℕ → L) (hN : t N ≠ 0) (hsum : ∑ k ∈ range (N + 1), t k = 0) :
    ∃ a b : ℕ, a < b ∧ b ≤ N ∧ t a ≠ 0 ∧ t b ≠ 0 ∧ w (t a) = w (t b) := by
  obtain ⟨m, hm, hmax⟩ := (range (N + 1)).exists_max_image (fun k => w (t k)) ⟨N, by simp⟩
  have hWeightLeMax : w (t N) ≤ w (t m) := hmax N (by simp)
  have hMaxWeightPos : 0 < w (t m) := lt_of_lt_of_le (w.pos hN) hWeightLeMax
  have hm0 : t m ≠ 0 := fun h => by simp [h] at hMaxWeightPos
  have hmN : m ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hm)
  have key : ∃ k ∈ (range (N + 1)).erase m, w (t k) = w (t m) := by
    by_contra H
    push Not at H
    have hlt : w (∑ k ∈ (range (N + 1)).erase m, t k) < w (t m) :=
      abs_sum_lt_of_pos hna _ t hMaxWeightPos fun k hk => lt_of_le_of_ne (hmax k (mem_of_mem_erase hk)) (H k hk)
    have hEraseSum : ∑ k ∈ (range (N + 1)).erase m, t k = -t m := by
      rw [← Finset.add_sum_erase _ _ hm] at hsum
      exact eq_neg_of_add_eq_zero_right hsum
    rw [hEraseSum, map_neg_eq_map] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨k, hk, hkWeight⟩ := key
  have hkNeM : k ≠ m := ne_of_mem_erase hk
  have hkLeN : k ≤ N := Nat.lt_succ_iff.mp (mem_range.mp (mem_of_mem_erase hk))
  have htkNeZero : t k ≠ 0 := fun h => by simp [h] at hkWeight; linarith
  rcases lt_or_gt_of_ne hkNeM with h | h
  · exact ⟨k, m, h, hmN, htkNeZero, hm0, hkWeight⟩
  · exact ⟨m, k, h, hkLeN, hm0, htkNeZero, hkWeight.symm⟩

private theorem not_dvd_den_sub_div_succ {q : ℕ} (hq : q.Prime) (u v : ℚ) (n : ℕ) (hu : ¬ q ∣ u.den)
    (hWitness : ¬ q ∣ v.den)
    (hn : ¬ q ∣ n + 1) : ¬ q ∣ ((u - v) / ((n + 1 : ℕ) : ℚ)).den := by
  have hf : (u - v) / ((n + 1 : ℕ) : ℚ) =
      Rat.divInt (u - v).num (((u - v).den * (n + 1) : ℕ) : ℤ) := by
    rw [Rat.divInt_eq_div]
    push_cast
    rw [← div_div, Rat.num_div_den]
  have h1 : ((u - v) / ((n + 1 : ℕ) : ℚ)).den ∣ (u - v).den * (n + 1) := by
    rw [hf]
    exact Int.natCast_dvd_natCast.mp (Rat.den_dvd _ _)
  have h2 : ((u - v) / ((n + 1 : ℕ) : ℚ)).den ∣ u.den * v.den * (n + 1) :=
    h1.trans (Nat.mul_dvd_mul_right (Rat.sub_den_dvd u v) _)
  intro hd
  rcases (Nat.Prime.dvd_mul hq).mp (hd.trans h2) with h | h
  · rcases (Nat.Prime.dvd_mul hq).mp h with h | h
    · exact hu h
    · exact hWitness h
  · exact hn h

theorem root_valuation_of_coeff_valuations : RootValuationOfCoeffValuations := by
  intro L _ w q N c e y hq hqBound hna hy hLeading hsum hSubseq
  have hQ : (0 : ℝ) < q := by exact_mod_cast hq.pos
  obtain ⟨a, b, hab, hbLeN, ha0, hbNeZero, heq⟩ :=
    exists_ne_zero_pair_abs_eq_of_sum_eq_zero hna N (fun k => c k * y ^ k) (mul_ne_zero hLeading (pow_ne_zero _ hy)) hsum
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hab
  have hca : c a ≠ 0 := left_ne_zero_of_mul ha0
  have hcb : c (a + n + 1) ≠ 0 := left_ne_zero_of_mul hbNeZero
  obtain ⟨hda, hwa⟩ := hSubseq a (by omega) hca
  obtain ⟨hdb, hwb⟩ := hSubseq (a + n + 1) hbLeN hcb
  have hn : ¬ q ∣ n + 1 := fun h => by
    have := Nat.le_of_dvd (Nat.succ_pos n) h
    omega
  refine ⟨(e a - e (a + n + 1)) / ((n + 1 : ℕ) : ℚ), not_dvd_den_sub_div_succ hq _ _ n hda hdb hn, ?_⟩
  have hwy : 0 < w y := w.pos hy
  simp only [map_mul, map_pow, hwa, hwb] at heq
  have hWeightPowEq : w y ^ (n + 1) = (q : ℝ) ^ ((e (a + n + 1) : ℝ) - e a) := by
    have hya : 0 < w y ^ a := pow_pos hwy a
    have h1 : (q : ℝ) ^ (-(e a : ℝ)) = (q : ℝ) ^ (-(e (a + n + 1) : ℝ)) * w y ^ (n + 1) := by
      have : (q : ℝ) ^ (-(e a : ℝ)) * w y ^ a =
          ((q : ℝ) ^ (-(e (a + n + 1) : ℝ)) * w y ^ (n + 1)) * w y ^ a := by
        rw [heq]; ring
      exact mul_right_cancel₀ hya.ne' this
    have h2 : (q : ℝ) ^ ((e (a + n + 1) : ℝ) - e a) =
        (q : ℝ) ^ (-(e a : ℝ)) / (q : ℝ) ^ (-(e (a + n + 1) : ℝ)) := by
      rw [← Real.rpow_sub hQ]; ring_nf
    rw [h2, h1, mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hQ _).ne']
  rw [← pow_left_inj₀ hwy.le (Real.rpow_pos_of_pos hQ _).le (Nat.succ_ne_zero n), hWeightPowEq,
    ← Real.rpow_natCast, ← Real.rpow_mul hQ.le]
  congr 1
  push_cast
  field_simp
  ring

end ArithmeticCore.ExtendedVars.PrimeDefects.InvariantTangentHeightBound

end

end

section

noncomputable section
namespace ArithmeticCore.ExtendedVars.PrimeDefects.InvariantTangentHeightBound
open Polynomial

namespace NonzeroRootHasNonzeroConstantCoeff

variable {L : Type} [Field L]

theorem order_mul_pow_of_coeff_zero_ne_zero {c y : PowerSeries L} {m : ℕ} (hc : PowerSeries.coeff 0 c ≠ 0)
    (hy : y.order = m)
    (e : ℕ) : (c * y ^ e).order = ((e * m : ℕ) : ℕ∞) := by
  have hc0 : c.order = 0 := by
    simpa using (PowerSeries.order_eq_nat (φ := c) (n := 0)).2
        ⟨hc, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  rw [PowerSeries.order_mul, PowerSeries.order_pow, hc0, hy, zero_add, nsmul_eq_mul]
  push_cast
  rfl

end NonzeroRootHasNonzeroConstantCoeff

open NonzeroRootHasNonzeroConstantCoeff in
theorem constant_coeff_ne_zero_of_nonzero_root : NonzeroRootHasNonzeroConstantCoeff := by
  intro L _ P y hP hunit hyRoot hy
  by_contra h0
  set m := y.order.toNat
  have hOrderEqM : y.order = m := (ENat.natCast_toNat (by rwa [Ne, PowerSeries.order_eq_top])).symm
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · exfalso
      have : y.order = ((0 : ℕ) : ℕ∞) := by rw [hOrderEqM, h]
      exact ((PowerSeries.order_eq_nat.1 this).1) h0
    · exact h
  have hP0 : P ≠ 0 := hP.ne_zero
  set k₀ := P.natTrailingDegree
  have hConstCoeffNeZero : ∀ k ∈ P.support, PowerSeries.coeff 0 (P.coeff k) ≠ 0 := fun k hk h =>
    (mem_support_iff.1 hk) (hunit k h)
  have key : PowerSeries.coeff (k₀ * m) (P.eval y) ≠ 0 := by
    rw [eval_eq_sum, Polynomial.sum_def, map_sum,
      Finset.sum_eq_single_of_mem k₀ (natTrailingDegree_mem_support_of_nonzero hP0)]
    · have := order_mul_pow_of_coeff_zero_ne_zero (hConstCoeffNeZero k₀ (natTrailingDegree_mem_support_of_nonzero hP0)) hOrderEqM k₀
      exact (PowerSeries.order_eq_nat.1 this).1
    · intro k hk hNonzero
      have hlt : k₀ < k := lt_of_le_of_ne (natTrailingDegree_le_of_mem_supp k hk) (Ne.symm hNonzero)
      apply PowerSeries.coeff_of_lt_order
      rw [order_mul_pow_of_coeff_zero_ne_zero (hConstCoeffNeZero k hk) hOrderEqM k]
      exact_mod_cast Nat.mul_lt_mul_of_pos_right hlt hm1
  rw [hyRoot, map_zero] at key
  exact key rfl

end ArithmeticCore.ExtendedVars.PrimeDefects.InvariantTangentHeightBound

end

end
