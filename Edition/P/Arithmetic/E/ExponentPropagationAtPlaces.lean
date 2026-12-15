/- Reading edition
Shows that q-integral valuation exponents and tangent congruences pass to sums under
nonarchimedean conditions, then proves the general exponent propagation statement by
induction.
-/

import P.Arithmetic.N.NonarchimedeanRootExponentInduction
import P.Arithmetic.N.NonarchimedeanCongruenceStep

section

noncomputable section
namespace ArithmeticCore.UniformExplicitBoundsForm
open Polynomial ArithmeticCore.One ArithmeticCore.ExtendedVars.PrimeDefects.InvariantTangentHeightBound

namespace ValuationExponentPropagation

section Values
variable {L : Type} [Field L] (w : AbsoluteValue L ℝ) {q : ℕ}

theorem norm_rat_le_one [CharZero L] (hC : coprimeNatAbsValueOne) (hw : IsNonarchimedean w) (hq : q.Prime)
    (hwq : w (q : L) < 1) {r : ℚ} (hr : ¬ q ∣ r.den) : w (r : L) ≤ 1 := by
  rw [Rat.cast_def, map_div₀, hC L w q r.den hq hw hwq hr, div_one]
  exact hw.apply_intCast_le_one (by simp) (by simp) (fun a => w.map_neg a)

theorem norm_factorial_eq_one (hC : coprimeNatAbsValueOne) (hw : IsNonarchimedean w) (hq : q.Prime)
    (hwq : w (q : L) < 1)
    {m : ℕ} (hm : m < q) : w (m.factorial : L) = 1 :=
  hC L w q _ hq hw hwq fun h => absurd (hq.dvd_factorial.mp h) (by omega)

theorem exists_valuation_ratio_step [CharZero L] (hC : coprimeNatAbsValueOne) (hw : IsNonarchimedean w)
    (hq : q.Prime)
    (hwq : w (q : L) < 1) {N : ℝ} (hN : 1 < N) {ρ : L} (hρ : w ρ ≤ 1) {a₀ y₀ a₁ y₁ : L} {expA3 f : ℚ}
    (hNotDvdDen : ¬ q ∣ expA3.den) (hf : ¬ q ∣ f.den) (hyx : w y₀ ≤ w (a₀ + y₀)) (ha : w a₀ = N ^ (-(expA3 : ℝ)))
    (hy : w y₀ = N ^ (-(f : ℝ))) (hajNe : w (a₁ / a₀ - ρ * expA3) < 1) (hYApprox2 : w (y₁ / y₀ - ρ * f) < 1) :
    ∃ e : ℚ, ¬ q ∣ e.den ∧ w (a₀ + y₀) = N ^ (-(e : ℝ)) ∧
        w ((a₁ + y₁) / (a₀ + y₀) - ρ * e) < 1 := by
  have hNBound : (0 : ℝ) < N := one_pos.trans hN
  have ha0 : a₀ ≠ 0 := fun h => by
    rw [h, map_zero] at ha; exact (Real.rpow_pos_of_pos hNBound _).ne' ha.symm
  have hy0 : y₀ ≠ 0 := fun h => by
    rw [h, map_zero] at hy; exact (Real.rpow_pos_of_pos hNBound _).ne' hy.symm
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
  have hRatioLeOne : w (y₀ / (a₀ + y₀)) ≤ 1 := by rw [map_div₀]; exact div_le_one_of_le₀ hyx (w.nonneg _)
  have hdiff : ∀ r s : ℚ, ¬ q ∣ r.den → ¬ q ∣ s.den → w ((r : L) - s) ≤ 1 := fun r s hr hs => by
    rw [sub_eq_add_neg]
    exact (hw _ _).trans (max_le (norm_rat_le_one w hC hw hq hwq hr)
      (by rw [w.map_neg]; exact norm_rat_le_one w hC hw hq hwq hs))
  have three : ∀ s t u : L, w s < 1 → w t < 1 → w u < 1 → w (s + t + u) < 1 := fun s t u hs ht hu =>
    (hw _ _).trans_lt (max_lt ((hw _ _).trans_lt (max_lt hs ht)) hu)
  rcases hax.lt_or_eq with hlt | heq
  · have hValYEqValSum : w y₀ = w (a₀ + y₀) := le_antisymm hyx (by
      rcases le_max_iff.mp (hw a₀ y₀) with h | h
      exacts [absurd h hlt.not_ge, h])
    have hu' : w (a₀ / (a₀ + y₀)) < 1 := by rw [map_div₀]; exact (div_lt_one (w.pos hx0)).mpr hlt
    refine ⟨f, hf, by rw [← hValYEqValSum]; exact hy, ?_⟩
    rw [key, sub_self, mul_zero, add_zero]
    refine three _ _ _ (RootValuationStepOfAuxiliaryBounds.abv_mul_lt_one w hu hajNe) (RootValuationStepOfAuxiliaryBounds.abv_mul_lt_one w hRatioLeOne hYApprox2)
      (RootValuationStepOfAuxiliaryBounds.abv_mul_lt_one w hρ ?_)
    rw [mul_comm]
    exact RootValuationStepOfAuxiliaryBounds.abv_mul_lt_one w (hdiff expA3 f hNotDvdDen hf) hu'
  · refine ⟨expA3, hNotDvdDen, by rw [← heq]; exact ha, ?_⟩
    rw [key, sub_self, mul_zero, zero_add]
    refine three _ _ _ (RootValuationStepOfAuxiliaryBounds.abv_mul_lt_one w hu hajNe) (RootValuationStepOfAuxiliaryBounds.abv_mul_lt_one w hRatioLeOne hYApprox2)
      (RootValuationStepOfAuxiliaryBounds.abv_mul_lt_one w hρ ?_)
    rcases hyx.lt_or_eq with hylt | hValYEqValSum
    · have hv' : w (y₀ / (a₀ + y₀)) < 1 := by rw [map_div₀]; exact (div_lt_one (w.pos hx0)).mpr hylt
      rw [mul_comm]
      exact RootValuationStepOfAuxiliaryBounds.abv_mul_lt_one w (hdiff f expA3 hf hNotDvdDen) hv'
    · have hfe : N ^ (-(f : ℝ)) = N ^ (-(expA3 : ℝ)) := by rw [← hy, ← ha, hValYEqValSum, heq]
      have h := congrArg (Real.logb N) hfe
      rw [Real.logb_rpow hNBound hN.ne', Real.logb_rpow hNBound hN.ne', neg_inj] at h
      have h' : f = expA3 := by exact_mod_cast h
      rw [h', sub_self, mul_zero, map_zero]
      exact one_pos

end Values

end ValuationExponentPropagation

open ValuationExponentPropagation RootValuationStepOfAuxiliaryBounds in
theorem valuation_exponent_propagation : ValuationExponentPropagation := by
  intro hC hB hU hT hConeValue hP h2 hBound L _ _ _ w q n N ρ hq hnq hw hwq hN hρ ih g hg hd hSeriesSpec hFourK x hx hx0
  have hNBound : (0 : ℝ) < N := one_pos.trans hN
  have hZeroOfConstCoeffZero : ∀ s ∈ recursiveCoeffs (n + 1) g, PowerSeries.coeff 0 s = 0 → s = 0 := fun s hs => (hSeriesSpec s hs).1
  obtain ⟨a, ha, hy, hyx, hyb, hcz, hDecompSpec⟩ := hP L w n g x hg hd hZeroOfConstCoeffZero hx
  have hGSpec := normalized_derivative_monic_and_degree hg hd
  have hA : a ≠ 0 → ∃ e : ℚ, ¬ q ∣ e.den ∧ w (PowerSeries.coeff 0 a) = N ^ (-(e : ℝ)) ∧
      w (logDerivativeAtZero a - ρ * e) < 1 := fun ha0 =>
    ih _ hGSpec.1 hGSpec.2 (fun s hs => hSeriesSpec s (mem_root_invariants_of_normalized_deriv hs))
      (fun s hs => hFourK s (mem_root_invariants_of_normalized_deriv hs)) a (ha.resolve_left ha0) ha0
  have hHasseValueExists : ∀ k ≤ n + 1, (hasseDeriv k g).eval a ≠ 0 → ∃ e : ℚ, ¬ q ∣ e.den ∧
      w (PowerSeries.coeff 0 ((hasseDeriv k g).eval a)) = N ^ (-(e : ℝ)) ∧
      w (logDerivativeAtZero ((hasseDeriv k g).eval a) - ρ * e) < 1 := by
    intro k hk hc0
    rcases hk.lt_or_eq with hk | rfl
    · by_cases ha0 : a = 0
      · rw [ha0, eval_hasse_deriv_zero_eq_coeff] at hc0 ⊢
        obtain ⟨e, he1, hValEq⟩ := hFourK _ (coeff_mem_root_invariants_succ g (by omega)) hc0
        refine ⟨e, by simpa using hq.ne_one, ?_, by simpa using hValEq⟩
        rw [he1, ← Real.rpow_intCast]
        push_cast
        rfl
      · have hDerivSpec := hasse_charpoly_monic_and_degree n k g
        exact ih _ hDerivSpec.1 hDerivSpec.2 (fun s hs => hSeriesSpec s (mem_root_invariants_of_hasse_charpoly (by omega) hs))
          (fun s hs => hFourK s (mem_root_invariants_of_hasse_charpoly (by omega) hs)) _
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
  obtain ⟨hGOne, hG2, hgx, hIdentity, hGAux⟩ := hConeValue L w (g.map PowerSeries.constantCoeff)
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
    rw [← hG', hG2]
    exact mul_ne_zero (fun h => hy1 (by rw [hy₀, h])) hgx
  have hHasseTermBound : ∀ k ≤ n + 1, w (PowerSeries.coeff 0
      ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k) ≤
      w (∑ i ∈ Finset.range (n + 1 + 1),
        (i : L) * (PowerSeries.coeff 0 ((hasseDeriv i g).eval a) * PowerSeries.coeff 0 y ^ i)) := by
    intro k _
    have h := (hB L w G (n + 1) k hGDegreeLe hGOne hIdentity).2 hw
    rwa [norm_factorial_eq_one w hC hw hq hwq hnq, inv_one, one_mul, hGCoeff, hG'] at h
  have hE : ∀ k, ∃ e : ℚ, k ≤ n + 1 → PowerSeries.coeff 0 ((hasseDeriv k g).eval a) ≠ 0 →
      ¬ q ∣ e.den ∧
      w (PowerSeries.coeff 0 ((hasseDeriv k g).eval a)) = N ^ (-(e : ℝ)) ∧
      w (logDerivativeAtZero ((hasseDeriv k g).eval a) - ρ * e) < 1 := by
    intro k
    by_cases h : k ≤ n + 1 ∧ PowerSeries.coeff 0 ((hasseDeriv k g).eval a) ≠ 0
    · obtain ⟨e, he⟩ := hHasseValueExists k h.1 (fun h0 => h.2 (by rw [h0, map_zero]))
      exact ⟨e, fun _ _ => he⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose e he using hE
  have htop : PowerSeries.coeff 0 ((hasseDeriv (n + 1) g).eval a) = 1 := by
    simp [hasse_deriv_top_eq_one_of_monic hg hd]
  obtain ⟨f, hf1, hf2⟩ := h2 L w q (n + 1) N
      (fun k => PowerSeries.coeff 0 ((hasseDeriv k g).eval a)) e
    (PowerSeries.coeff 0 y) hq hnq hw hN hy1 (by rw [htop]; exact one_ne_zero) hsum
    (fun k hk hCoeffNeZero => ⟨(he k hk hCoeffNeZero).1, (he k hk hCoeffNeZero).2.1⟩)
  have hHasseTermNonzeroSpec : ∀ k ≤ n + 1, PowerSeries.coeff 0
      ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k ≠ 0 →
      ¬ q ∣ (e k).den ∧ w (PowerSeries.coeff 0
          ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k) =
        N ^ (-((e k + k * f : ℚ) : ℝ)) ∧
            w (logDerivativeAtZero ((hasseDeriv k g).eval a) - ρ * (e k : L)) < 1 := by
    intro k hk hMulNeZero
    obtain ⟨h1, h2, h3⟩ := he k hk (left_ne_zero_of_mul hMulNeZero)
    refine ⟨h1, ?_, h3⟩
    rw [map_mul, map_pow, h2, hf2, ← Real.rpow_natCast, ← Real.rpow_mul hNBound.le, ← Real.rpow_add hNBound]
    congr 1
    push_cast
    ring
  have hYApprox2 := hBound L w q (n + 1) N ρ (logDerivativeAtZero y)
    (fun k => PowerSeries.coeff 0 ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k)
    (fun k => logDerivativeAtZero ((hasseDeriv k g).eval a)) e f hq hw hwq hN hρ hf1 hsum hWeightedSum hHasseTermBound hHasseTermNonzeroSpec hTaylorAux
  by_cases ha0 : a = 0
  · rw [hXEqAdd, ha0, zero_add]
    exact ⟨f, hf1, hf2, hYApprox2⟩
  obtain ⟨expA3, hDenNotDvd, hValAEq, hAAux⟩ := hA ha0
  have hyx' : w (PowerSeries.coeff 0 y) ≤ w (PowerSeries.coeff 0 a + PowerSeries.coeff 0 y) := by
    rw [← map_add, ← hXEqAdd]; exact hyx
  obtain ⟨ex, h1, h2, h3⟩ := exists_valuation_ratio_step w hC hw hq hwq hN hρ (a₁ := PowerSeries.coeff 1 a)
    (y₁ := PowerSeries.coeff 1 y) hDenNotDvd hf1 hyx' hValAEq hf2 hAAux hYApprox2
  refine ⟨ex, h1, by rw [hXEqAdd, map_add]; exact h2, ?_⟩
  rw [logDerivativeAtZero, hXEqAdd, map_add, map_add]
  exact h3

end ArithmeticCore.UniformExplicitBoundsForm
