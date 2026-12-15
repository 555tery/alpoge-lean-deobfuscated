/- Reading edition
Combines prime-integral valuation estimates, recursive polynomial transformations, and a
rule for adding logarithmic ratios to establish the congruence induction step.
-/

import P.Arithmetic.P.PowerSeriesRootFactorizationBounds

section

noncomputable section
namespace ArithmeticCore.ExtendedVars.PrimeDefects.InvariantTangentHeightBound
open Polynomial ArithmeticCore.One

namespace RootValuationStepOfAuxiliaryBounds

section Values
variable {L : Type} [Field L] (w : AbsoluteValue L ℝ) {q : ℕ}

theorem abv_nat_cast_eq_one_of_not_dvd (hw : IsNonarchimedean w) (hq : q.Prime)
    (hwq : w (q : L) = (q : ℝ)⁻¹) {m : ℕ}
    (hm : ¬ q ∣ m) : w (m : L) = 1 := by
  have hint : ∀ k : ℤ, w (k : L) ≤ 1 := fun k =>
    hw.apply_intCast_le_one (by simp) (by simp) (fun a => w.map_neg a)
  refine le_antisymm (hw.apply_natCast_le_one (by simp) (by simp)) (le_of_not_gt fun hlt => ?_)
  have hcop : Nat.Coprime m q := (hq.coprime_iff_not_dvd.mpr hm).symm
  have hb := Nat.gcd_eq_gcd_ab m q
  rw [Nat.Coprime.gcd_eq_one hcop] at hb
  have h1 : (1 : L) = (m : L) * (m.gcdA q : L) + (q : L) * (m.gcdB q : L) := by
    have h := congrArg (Int.cast : ℤ → L) hb
    push_cast at h
    exact h
  have hInvLt2 : (q : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hq.one_lt)
  have hmax := hw ((m : L) * (m.gcdA q : L)) ((q : L) * (m.gcdB q : L))
  rw [← h1, map_one, map_mul, map_mul, hwq] at hmax
  have ha : w (m : L) * w (m.gcdA q : L) < 1 :=
    calc _ ≤ w (m : L) * 1 := mul_le_mul_of_nonneg_left (hint _) (w.nonneg _)
      _ < 1 := by rw [mul_one]; exact hlt
  have hb' : (q : ℝ)⁻¹ * w (m.gcdB q : L) < 1 :=
    calc _ ≤ (q : ℝ)⁻¹ * 1 := mul_le_mul_of_nonneg_left (hint _) (by positivity)
      _ < 1 := by rw [mul_one]; exact hInvLt2
  exact absurd hmax (not_le.mpr (max_lt ha hb'))

theorem norm_rat_le_one [CharZero L] (hw : IsNonarchimedean w) (hq : q.Prime)
    (hwq : w (q : L) = (q : ℝ)⁻¹)
    {r : ℚ} (hr : ¬ q ∣ r.den) : w (r : L) ≤ 1 := by
  rw [Rat.cast_def, map_div₀, abv_nat_cast_eq_one_of_not_dvd w hw hq hwq hr, div_one]
  exact hw.apply_intCast_le_one (by simp) (by simp) (fun a => w.map_neg a)

theorem norm_factorial_eq_one (hw : IsNonarchimedean w) (hq : q.Prime)
    (hwq : w (q : L) = (q : ℝ)⁻¹) {m : ℕ}
    (hm : m < q) : w (m.factorial : L) = 1 :=
  abv_nat_cast_eq_one_of_not_dvd w hw hq hwq fun h => absurd (hq.dvd_factorial.mp h) (by omega)

end Values

section Symbols
variable {R : Type} [CommRing R] [Algebra ℚ R]

theorem coeff_mem_root_invariants_succ {n k : ℕ} (g : R[X]) (hk : k ≤ n) : g.coeff k ∈ recursiveCoeffs (n + 1) g := by
  rw [recursiveCoeffs]
  exact List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.mpr ⟨k, List.mem_range.mpr (by omega), rfl⟩))

theorem mem_root_invariants_of_normalized_deriv {n : ℕ} {g : R[X]} {s : R}
    (hs : s ∈ recursiveCoeffs n (normalizedDerivative n g)) :
    s ∈ recursiveCoeffs (n + 1) g := by
  rw [recursiveCoeffs]
  exact List.mem_append_left _ (List.mem_append_right _ hs)

theorem mem_root_invariants_of_hasse_charpoly {n k : ℕ} {g : R[X]} (hk : k ≤ n) {s : R}
    (hs : s ∈ recursiveCoeffs n (hasseDerivativeCompanionCharpoly n k g)) : s ∈ recursiveCoeffs (n + 1) g := by
  rw [recursiveCoeffs]
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr (by omega), hs⟩)

theorem normalized_derivative_monic_and_degree [Nontrivial R] {n : ℕ} {g : R[X]} (hg : g.Monic)
    (hd : g.natDegree = n + 1) :
    (normalizedDerivative n g).Monic ∧ (normalizedDerivative n g).natDegree = n := by
  have hcoeff : ∀ m, (normalizedDerivative n g).coeff m =
      ((n + 1 : ℚ)⁻¹) • (g.coeff (m + 1) * (m + 1)) := fun m => by
    rw [normalizedDerivative, coeff_smul, coeff_derivative]
  have htop : (normalizedDerivative n g).coeff n = 1 := by
    rw [hcoeff, ← hd, hg.coeff_natDegree, one_mul, Algebra.smul_def,
      show ((n : R) + 1) = algebraMap ℚ R (n + 1) by
        simp, ← map_mul, inv_mul_cancel₀ (by positivity), map_one]
  have hle : (normalizedDerivative n g).natDegree ≤ n := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro m hm
    rw [hcoeff, coeff_eq_zero_of_natDegree_lt (by rw [hd]; exact_mod_cast Nat.succ_lt_succ hm),
        zero_mul, smul_zero]
  have hNatDegreeEq : (normalizedDerivative n g).natDegree = n :=
    le_antisymm hle (le_natDegree_of_ne_zero (by rw [htop]; exact one_ne_zero))
  exact ⟨by rw [Monic, leadingCoeff, hNatDegreeEq, htop], hNatDegreeEq⟩

theorem hasse_charpoly_monic_and_degree [Nontrivial R] (n k : ℕ) (g : R[X]) :
    (hasseDerivativeCompanionCharpoly n k g).Monic ∧ (hasseDerivativeCompanionCharpoly n k g).natDegree = n := by
  refine ⟨Matrix.charpoly_monic _, ?_⟩
  rw [hasseDerivativeCompanionCharpoly, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

end Symbols

section Hasse
variable {R : Type} [CommRing R]

theorem hasse_deriv_top_eq_one_of_monic {n : ℕ} {g : R[X]} (hg : g.Monic) (hd : g.natDegree = n + 1) :
    hasseDeriv (n + 1) g = 1 := by
  ext m
  rw [hasseDeriv_coeff, coeff_one]
  rcases m with _ | m
  · simp [← hd, hg.coeff_natDegree]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    simp

theorem eval_hasse_deriv_zero_eq_coeff (k : ℕ) (g : R[X]) : (hasseDeriv k g).eval 0 = g.coeff k := by
  rw [← coeff_zero_eq_eval_zero, hasseDeriv_coeff]
  simp

end Hasse

section AbsoluteValues
variable {L : Type} [Field L] (w : AbsoluteValue L ℝ) {q : ℕ}

theorem abv_mul_lt_one {u v : L} (hu : w u ≤ 1) (hWitness : w v < 1) : w (u * v) < 1 := by
  rw [map_mul]
  calc w u * w v ≤ 1 * w v := mul_le_mul_of_nonneg_right hu (w.nonneg _)
    _ < 1 := by rw [one_mul]; exact hWitness

theorem eval_derivative_one_eq_sum {G : L[X]} {N : ℕ} (hG : G.natDegree ≤ N) :
    (derivative G).eval 1 = ∑ i ∈ Finset.range (N + 1), (i : L) * G.coeff i := by
  rw [derivative_eval, sum_over_range' G (fun _ => by simp) (N + 1) (by omega)]
  exact Finset.sum_congr rfl fun i _ => by simp only [one_pow, mul_one]; ring

theorem exists_valuation_ratio_step [CharZero L] (hw : IsNonarchimedean w) (hq : q.Prime)
    (hwq : w (q : L) = (q : ℝ)⁻¹) {ρ : L}
    (hρ : w ρ ≤ 1) {a₀ y₀ a₁ y₁ : L} {expA3 f : ℚ} (hNotDvdDen : ¬ q ∣ expA3.den) (hf : ¬ q ∣ f.den)
    (hyx : w y₀ ≤ w (a₀ + y₀)) (ha : w a₀ = (q : ℝ) ^ (-(expA3 : ℝ)))
    (hy : w y₀ = (q : ℝ) ^ (-(f : ℝ)))
    (hajNe : w (a₁ / a₀ - ρ * expA3) < 1) (hYApprox2 : w (y₁ / y₀ - ρ * f) < 1) :
    ∃ e : ℚ, ¬ q ∣ e.den ∧ w (a₀ + y₀) = (q : ℝ) ^ (-(e : ℝ)) ∧
        w ((a₁ + y₁) / (a₀ + y₀) - ρ * e) < 1 := by
  have hqPos2 : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hInvLt2 : (1 : ℝ) < q := by exact_mod_cast hq.one_lt
  have ha0 : a₀ ≠ 0 := fun h => by
    rw [h, map_zero] at ha; exact (Real.rpow_pos_of_pos hqPos2 _).ne' ha.symm
  have hy0 : y₀ ≠ 0 := fun h => by
    rw [h, map_zero] at hy; exact (Real.rpow_pos_of_pos hqPos2 _).ne' hy.symm
  have hx0 : a₀ + y₀ ≠ 0 := fun h => by
    rw [h, map_zero] at hyx; exact (w.pos hy0).not_ge hyx
  have hax : w a₀ ≤ w (a₀ + y₀) := by
    have h := hw (a₀ + y₀) (-y₀)
    rw [add_neg_cancel_right, w.map_neg] at h
    exact h.trans (max_le le_rfl hyx)
  have key : ∀ e : L, (a₁ + y₁) / (a₀ + y₀) - ρ * e =
      a₀ / (a₀ + y₀) * (a₁ / a₀ - ρ * expA3) + y₀ / (a₀ + y₀) * (y₁ / y₀ - ρ * f) +
        ρ * (a₀ / (a₀ + y₀) * (expA3 - e) + y₀ / (a₀ + y₀) * (f - e)) := by
    intro e
    field_simp
    ring
  have hu : w (a₀ / (a₀ + y₀)) ≤ 1 := by rw [map_div₀]; exact div_le_one_of_le₀ hax (w.nonneg _)
  have hWitness : w (y₀ / (a₀ + y₀)) ≤ 1 := by rw [map_div₀]; exact div_le_one_of_le₀ hyx (w.nonneg _)
  have hdiff : ∀ r s : ℚ, ¬ q ∣ r.den → ¬ q ∣ s.den → w ((r : L) - s) ≤ 1 := fun r s hr hs => by
    rw [sub_eq_add_neg]
    exact (hw _ _).trans (max_le (norm_rat_le_one w hw hq hwq hr)
        (by rw [w.map_neg]; exact norm_rat_le_one w hw hq hwq hs))
  have three : ∀ s t u : L, w s < 1 → w t < 1 → w u < 1 → w (s + t + u) < 1 := fun s t u hs ht hu =>
    (hw _ _).trans_lt (max_lt ((hw _ _).trans_lt (max_lt hs ht)) hu)
  rcases hax.lt_or_eq with hlt | heq
  · have hValYEqValSum : w y₀ = w (a₀ + y₀) := le_antisymm hyx (by
      rcases le_max_iff.mp (hw a₀ y₀) with h | h
      exacts [absurd h hlt.not_ge, h])
    have hu' : w (a₀ / (a₀ + y₀)) < 1 := by rw [map_div₀]; exact (div_lt_one (w.pos hx0)).mpr hlt
    refine ⟨f, hf, by rw [← hValYEqValSum]; exact hy, ?_⟩
    rw [key, sub_self, mul_zero, add_zero]
    refine three _ _ _ (abv_mul_lt_one w hu hajNe) (abv_mul_lt_one w hWitness hYApprox2) (abv_mul_lt_one w hρ ?_)
    rw [mul_comm]
    exact abv_mul_lt_one w (hdiff expA3 f hNotDvdDen hf) hu'
  · refine ⟨expA3, hNotDvdDen, by rw [← heq]; exact ha, ?_⟩
    rw [key, sub_self, mul_zero, zero_add]
    refine three _ _ _ (abv_mul_lt_one w hu hajNe) (abv_mul_lt_one w hWitness hYApprox2) (abv_mul_lt_one w hρ ?_)
    rcases hyx.lt_or_eq with hylt | hValYEqValSum
    · have hv' : w (y₀ / (a₀ + y₀)) < 1 := by rw [map_div₀]; exact (div_lt_one (w.pos hx0)).mpr hylt
      rw [mul_comm]
      exact abv_mul_lt_one w (hdiff f expA3 hf hNotDvdDen) hv'
    · have hfe : (q : ℝ) ^ (-(f : ℝ)) = (q : ℝ) ^ (-(expA3 : ℝ)) := by rw [← hy, ← ha, hValYEqValSum, heq]
      have h := congrArg (Real.logb q) hfe
      rw [Real.logb_rpow hqPos2 hInvLt2.ne', Real.logb_rpow hqPos2 hInvLt2.ne', neg_inj] at h
      have h' : f = expA3 := by exact_mod_cast h
      rw [h', sub_self, mul_zero, map_zero]
      exact one_pos

end AbsoluteValues

end RootValuationStepOfAuxiliaryBounds

open RootValuationStepOfAuxiliaryBounds in
theorem root_valuation_step_of_auxiliary_bounds : RootValuationStepOfAuxiliaryBounds := by
  intro hB hU hT hN hP h2 hBound L _ _ _ w q n ρ hq hnq hw hwq hρ ih g hg hd hVanish hValExponent x hx hx0
  have hqPos2 : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hZeroOfConstCoeffZero : ∀ s ∈ recursiveCoeffs (n + 1) g, PowerSeries.coeff 0 s = 0 → s = 0 := fun s hs => (hVanish s hs).1
  obtain ⟨a, ha, hy, hyx, hyb, hcz, hDecompSpec⟩ := hP L w n g x hg hd hZeroOfConstCoeffZero hx
  have hPolySpec := normalized_derivative_monic_and_degree hg hd
  have hA : a ≠ 0 → ∃ e : ℚ, ¬ q ∣ e.den ∧ w (PowerSeries.coeff 0 a) = (q : ℝ) ^ (-(e : ℝ)) ∧
      w (logDerivativeAtZero a - ρ * e) < 1 := fun ha0 =>
    ih _ hPolySpec.1 hPolySpec.2 (fun s hs => hVanish s (mem_root_invariants_of_normalized_deriv hs))
      (fun s hs => hValExponent s (mem_root_invariants_of_normalized_deriv hs)) a (ha.resolve_left ha0) ha0
  have hC : ∀ k ≤ n + 1, (hasseDeriv k g).eval a ≠ 0 → ∃ e : ℚ, ¬ q ∣ e.den ∧
      w (PowerSeries.coeff 0 ((hasseDeriv k g).eval a)) = (q : ℝ) ^ (-(e : ℝ)) ∧
      w (logDerivativeAtZero ((hasseDeriv k g).eval a) - ρ * e) < 1 := by
    intro k hk hc0
    rcases hk.lt_or_eq with hk | rfl
    · by_cases ha0 : a = 0
      · rw [ha0, eval_hasse_deriv_zero_eq_coeff] at hc0 ⊢
        obtain ⟨e, he1, hValEq⟩ := hValExponent _ (coeff_mem_root_invariants_succ g (by omega)) hc0
        refine ⟨e, by simpa using hq.ne_one, ?_, by simpa using hValEq⟩
        rw [he1, ← Real.rpow_intCast]
        push_cast
        rfl
      · have hDerivSpec := hasse_charpoly_monic_and_degree n k g
        exact ih _ hDerivSpec.1 hDerivSpec.2 (fun s hs => hVanish s (mem_root_invariants_of_hasse_charpoly (by omega) hs))
          (fun s hs => hValExponent s (mem_root_invariants_of_hasse_charpoly (by omega) hs)) _
              (hDecompSpec ha0 k (by omega)) hc0
    · refine ⟨0, by simpa using hq.ne_one, ?_, ?_⟩ <;> simp [hasse_deriv_top_eq_one_of_monic hg hd, logDerivativeAtZero]
  rcases hy with hy0 | hy1
  · rw [sub_eq_zero.mp hy0] at hx0 ⊢
    exact hA hx0
  set y := x - a with hyDef2
  have hXEqAdd : x = a + y := by rw [hyDef2]; ring
  obtain ⟨hsum, hTaylorAux⟩ := hT L g a y (by rw [← hXEqAdd]; exact hx) hy1 hcz
  rw [hd] at hsum hTaylorAux
  have hEvalAux : ∀ (p : (PowerSeries L)[X]) (b : PowerSeries L),
      (p.map PowerSeries.constantCoeff).eval (PowerSeries.coeff 0 b) =
          PowerSeries.coeff 0 (p.eval b) := by
    intro p b
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, eval_map,
      eval₂_at_apply]
  have hy₀ : PowerSeries.coeff 0 y = PowerSeries.coeff 0 x - PowerSeries.coeff 0 a := map_sub _ _ _
  obtain ⟨hGOne, hG3, hgx, hIdentity, hGAux⟩ := hN L w (g.map PowerSeries.constantCoeff)
      (PowerSeries.coeff 0 x)
    (PowerSeries.coeff 0 a) (by rw [hEvalAux, hx, map_zero]) (fun h => hy1 (by rw [hy₀, h, sub_self]))
    (fun b hb => by rw [← hy₀]; exact hyb b hb)
  set G := (g.map PowerSeries.constantCoeff).comp
    (C (PowerSeries.coeff 0 a) + C (PowerSeries.coeff 0 x - PowerSeries.coeff 0 a) * X) with hG
  have hGDegreeLe : G.natDegree ≤ n + 1 := by
    refine natDegree_comp_le.trans ?_
    have h1 : (g.map PowerSeries.constantCoeff).natDegree ≤ n + 1 := natDegree_map_le.trans hd.le
    have h2 : (C (PowerSeries.coeff 0 a) + C
        (PowerSeries.coeff 0 x - PowerSeries.coeff 0 a) * X).natDegree ≤ 1 := by
      compute_degree
    simpa using Nat.mul_le_mul h1 h2
  have hGCoeff : ∀ k, G.coeff k = PowerSeries.coeff 0
      ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k := by
    intro k
    rw [hGAux k, hasseDeriv_map, hEvalAux, hy₀]
  have hG' : (derivative G).eval 1 = ∑ i ∈ Finset.range (n + 1 + 1),
      (i : L) * (PowerSeries.coeff 0 ((hasseDeriv i g).eval a) * PowerSeries.coeff 0 y ^ i) := by
    rw [eval_derivative_one_eq_sum hGDegreeLe]
    simp_rw [hGCoeff]
  have hWeightedSum : ∑ i ∈ Finset.range (n + 1 + 1),
      (i : L) * (PowerSeries.coeff 0 ((hasseDeriv i g).eval a) * PowerSeries.coeff 0
          y ^ i) ≠ 0 := by
    rw [← hG', hG3]
    exact mul_ne_zero (fun h => hy1 (by rw [hy₀, h])) hgx
  have hHasseTermBound : ∀ k ≤ n + 1, w (PowerSeries.coeff 0
      ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k) ≤
      w (∑ i ∈ Finset.range (n + 1 + 1),
        (i : L) * (PowerSeries.coeff 0 ((hasseDeriv i g).eval a) * PowerSeries.coeff 0 y ^ i)) := by
    intro k _
    have h := (hB L w G (n + 1) k hGDegreeLe hGOne hIdentity).2 hw
    rwa [norm_factorial_eq_one w hw hq hwq hnq, inv_one, one_mul, hGCoeff, hG'] at h
  have hE : ∀ k, ∃ e : ℚ, k ≤ n + 1 → PowerSeries.coeff 0 ((hasseDeriv k g).eval a) ≠ 0 →
      ¬ q ∣ e.den ∧
      w (PowerSeries.coeff 0 ((hasseDeriv k g).eval a)) = (q : ℝ) ^ (-(e : ℝ)) ∧
      w (logDerivativeAtZero ((hasseDeriv k g).eval a) - ρ * e) < 1 := by
    intro k
    by_cases h : k ≤ n + 1 ∧ PowerSeries.coeff 0 ((hasseDeriv k g).eval a) ≠ 0
    · obtain ⟨e, he⟩ := hC k h.1 (fun h0 => h.2 (by rw [h0, map_zero]))
      exact ⟨e, fun _ _ => he⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose e he using hE
  have htop : PowerSeries.coeff 0 ((hasseDeriv (n + 1) g).eval a) = 1 := by
    simp [hasse_deriv_top_eq_one_of_monic hg hd]
  obtain ⟨f, hf1, hf2⟩ := h2 L w q (n + 1)
      (fun k => PowerSeries.coeff 0 ((hasseDeriv k g).eval a)) e
    (PowerSeries.coeff 0 y) hq hnq hw hy1 (by rw [htop]; exact one_ne_zero) hsum
    (fun k hk hCoeffNeZero => ⟨(he k hk hCoeffNeZero).1, (he k hk hCoeffNeZero).2.1⟩)
  have hHasseTermNonzeroSpec : ∀ k ≤ n + 1, PowerSeries.coeff 0
      ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k ≠ 0 →
      ¬ q ∣ (e k).den ∧ w (PowerSeries.coeff 0
          ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k) =
        (q : ℝ) ^ (-((e k + k * f : ℚ) : ℝ)) ∧
            w (logDerivativeAtZero ((hasseDeriv k g).eval a) - ρ * (e k : L)) < 1 := by
    intro k hk hMulNeZero
    obtain ⟨h1, h2, h3⟩ := he k hk (left_ne_zero_of_mul hMulNeZero)
    refine ⟨h1, ?_, h3⟩
    rw [map_mul, map_pow, h2, hf2, ← Real.rpow_natCast, ← Real.rpow_mul hqPos2.le, ← Real.rpow_add hqPos2]
    congr 1
    push_cast
    ring
  have hYApprox2 := hBound L w q (n + 1) ρ (logDerivativeAtZero y)
    (fun k => PowerSeries.coeff 0 ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k)
    (fun k => logDerivativeAtZero ((hasseDeriv k g).eval a)) e f hq hw hwq hρ hf1 hsum hWeightedSum hHasseTermBound hHasseTermNonzeroSpec hTaylorAux
  by_cases ha0 : a = 0
  · rw [hXEqAdd, ha0, zero_add]
    exact ⟨f, hf1, hf2, hYApprox2⟩
  obtain ⟨expA3, hDenNotDvd, hValAEq, hAAux⟩ := hA ha0
  have hyx' : w (PowerSeries.coeff 0 y) ≤ w (PowerSeries.coeff 0 a + PowerSeries.coeff 0 y) := by
    rw [← map_add, ← hXEqAdd]; exact hyx
  obtain ⟨ex, h1, h2, h3⟩ := exists_valuation_ratio_step w hw hq hwq hρ (a₁ := PowerSeries.coeff 1 a)
    (y₁ := PowerSeries.coeff 1 y) hDenNotDvd hf1 hyx' hValAEq hf2 hAAux hYApprox2
  refine ⟨ex, h1, by rw [hXEqAdd, map_add]; exact h2, ?_⟩
  rw [logDerivativeAtZero, hXEqAdd, map_add, map_add]
  exact h3

end ArithmeticCore.ExtendedVars.PrimeDefects.InvariantTangentHeightBound
