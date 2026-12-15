/- Reading edition
Combines coefficient estimates and Taylor identities to propagate the unit logarithmic
derivative bound when the controlling factorial has absolute value one.
-/

module

public import P.Arithmetic.P.PowerSeriesRootBoundAssembly

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.PrimeDefects.InvariantTangentHeightBound
open Polynomial ArithmeticCore.One

namespace RootLogDerivIntegralStepOfAuxiliaryBounds

section Ring
variable {R : Type} [CommRing R] [Algebra ℚ R]

theorem normalized_derivative_monic_and_degree2 [Nontrivial R] {n : ℕ} {g : R[X]} (hg : g.Monic) (hd : g.natDegree = n + 1) :
    (normalizedDerivative n g).Monic ∧ (normalizedDerivative n g).natDegree = n := by
  have hc : ∀ m, (normalizedDerivative n g).coeff m = ((n + 1 : ℚ)⁻¹) • (g.coeff (m + 1) * ((m : R) + 1)) := by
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

theorem coeff_mem_root_invariants_of_lt {m k : ℕ} (g : R[X]) (hk : k < m) : g.coeff k ∈ rootInvariants2 m g := by
  cases m with
  | zero => omega
  | succ m =>
    simp only [rootInvariants2, List.mem_append, List.mem_map, List.mem_range]
    exact Or.inl (Or.inl ⟨k, hk, rfl⟩)

theorem mem_root_invariants_of_normalized_deriv2 {n : ℕ} {g : R[X]} {s : R} (hs : s ∈ rootInvariants2 n (normalizedDerivative n g)) :
    s ∈ rootInvariants2 (n + 1) g := by
  simp only [rootInvariants2, List.mem_append]
  exact Or.inl (Or.inr hs)

theorem mem_root_invariants_of_hasse_charpoly2 {n k : ℕ} {g : R[X]} {s : R} (hk : k ≤ n)
    (hs : s ∈ rootInvariants2 n (hasseDerivativeCompanionCharpoly n k g)) : s ∈ rootInvariants2 (n + 1) g := by
  simp only [rootInvariants2, List.mem_append, List.mem_flatMap, List.mem_range]
  exact Or.inr ⟨k, by omega, hs⟩

end Ring

variable {L : Type} [Field L]

theorem coeff_eq_zero_of_constant_coeff_eq_zero [CharZero L] {m : ℕ} {P : (PowerSeries L)[X]} (hP : P.Monic) (hd : P.natDegree = m)
    (h : ∀ s ∈ rootInvariants2 m P, PowerSeries.coeff 0 s = 0 → s = 0) (k : ℕ) :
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
    (p.map PowerSeries.constantCoeff).eval (PowerSeries.coeff 0 s) = PowerSeries.coeff 0 (p.eval s) := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_zero_eq_constantCoeff_apply, eval_map,
    eval₂_at_apply]

theorem eval_derivative_one_eq_sum2 (G : L[X]) (N : ℕ) (hG : G.natDegree ≤ N) :
    (derivative G).eval 1 = ∑ k ∈ Finset.range (N + 1), (k : L) * G.coeff k := by
  rw [derivative_eval, sum_over_range' G (fun m => by simp) (N + 1) (by omega)]
  exact Finset.sum_congr rfl fun k _ => by simp [mul_comm]

theorem nonarch_abv_sum_le (w : AbsoluteValue L ℝ) (hna : IsNonarchimedean w) (s : Finset ℕ) (f : ℕ → L) {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ i ∈ s, w (f i) ≤ B) : w (∑ i ∈ s, f i) ≤ B := by
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hna _ _).trans (max_le (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem abv_factorial_eq_one_of_le (w : AbsoluteValue L ℝ) (hna : IsNonarchimedean w) {m d : ℕ} (hmLeD2 : m ≤ d)
    (hd : w (d.factorial : L) = 1) : w (m.factorial : L) = 1 := by
  obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial hmLeD2
  have h1 : ∀ k : ℕ, w (k : L) ≤ 1 := fun k => IsNonarchimedean.apply_natCast_le_one (by simp) (by simp) hna
  have h2 : w (d.factorial : L) = w (m.factorial : L) * w (c : L) := by rw [hc, Nat.cast_mul, map_mul]
  refine le_antisymm (h1 _) ?_
  nlinarith [h1 c, w.nonneg (m.factorial : L), w.nonneg (c : L)]

end RootLogDerivIntegralStepOfAuxiliaryBounds

theorem root_log_deriv_integral_step_of_aux_bounds : RootLogDerivIntegralStepOfAuxiliaryBounds := by
  intro hCB hContainment hTAux hConeValue hCP L _ _ _ w d n hnd hna hParam hB g hg hIndexWeightEq hS x hx hx0
  have hmLeD2 := RootLogDerivIntegralStepOfAuxiliaryBounds.normalized_derivative_monic_and_degree2 hg hIndexWeightEq
  have hSubS : LevelConstantCoeffAndLogDerivCondition w n (normalizedDerivative n g) :=
    fun s hs => hS s (RootLogDerivIntegralStepOfAuxiliaryBounds.mem_root_invariants_of_normalized_deriv2 hs)
  have hunit : ∀ s ∈ rootInvariants2 (n + 1) g, PowerSeries.coeff 0 s = 0 → s = 0 := fun s hs => (hS s hs).1
  have hlead : g.coeff (n + 1) = 1 := hIndexWeightEq ▸ hg.coeff_natDegree
  have hCoeffZeroNe : PowerSeries.coeff 0 x ≠ 0 :=
    hContainment L g x hg (RootLogDerivIntegralStepOfAuxiliaryBounds.coeff_eq_zero_of_constant_coeff_eq_zero hg hIndexWeightEq hunit) hx hx0
  obtain ⟨a, ha, hy, hwy, hApproxDist, hc, hApproxSpec⟩ := hCP L w n g x hg hIndexWeightEq hunit hx
  have hValLeOne : w (logDerivativeAtZero a) ≤ 1 := by
    by_cases ha0 : a = 0
    · simp [ha0, logDerivativeAtZero]
    · exact hB _ hmLeD2.1 hmLeD2.2 hSubS a (ha.resolve_left ha0) ha0
  have hCoeffOne : PowerSeries.coeff 1 a = PowerSeries.coeff 0 a * logDerivativeAtZero a := by
    refine RootLogDerivIntegralStepOfAuxiliaryBounds.coeff_one_eq_coeff_zero_mul_log_deriv fun h0 => ?_
    by_contra ha0
    exact hContainment L _ a hmLeD2.1 (RootLogDerivIntegralStepOfAuxiliaryBounds.coeff_eq_zero_of_constant_coeff_eq_zero hmLeD2.1 hmLeD2.2 fun s hs => (hSubS s hs).1)
      (ha.resolve_left ha0) ha0 h0
  obtain ⟨y, rfl⟩ : ∃ y, x = a + y := ⟨x - a, by ring⟩
  simp only [add_sub_cancel_left] at hy hwy hApproxDist
  rcases hy with hy0 | hy0
  · rw [hy0, add_zero]
    exact hValLeOne
  have hjc : ∀ k ∈ Finset.range (n + 1 + 1), w (logDerivativeAtZero ((hasseDeriv k g).eval a)) ≤ 1 := by
    intro k hk
    rw [Finset.mem_range] at hk
    by_cases hUpper13 : k = n + 1
    · subst hUpper13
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
  have hCoeffNe : PowerSeries.coeff 0 a ≠ PowerSeries.coeff 0 (a + y) := by
    intro h
    apply hy0
    rw [map_add] at h
    linear_combination -h
  obtain ⟨hGOne, hG3, hDegreeAux, hIdentity, hGAux⟩ := hConeValue L w (g.map PowerSeries.constantCoeff) _ _ hRoot hCoeffNe
    fun b hb => by rw [hsub]; exact hApproxDist b hb
  rw [hsub] at hGOne hG3 hIdentity hGAux
  set G := (g.map PowerSeries.constantCoeff).comp
    (C (PowerSeries.coeff 0 a) + C (PowerSeries.coeff 0 y) * X)
  have hz : ∀ k, PowerSeries.coeff 0 ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k = G.coeff k := by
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
  have hy1 : PowerSeries.coeff 1 y = PowerSeries.coeff 0 y * logDerivativeAtZero y := RootLogDerivIntegralStepOfAuxiliaryBounds.coeff_one_eq_coeff_zero_mul_log_deriv fun h => absurd h hy0
  have hLogDerivAdd : logDerivativeAtZero (a + y) =
      (PowerSeries.coeff 0 a * logDerivativeAtZero a + PowerSeries.coeff 0 y * logDerivativeAtZero y) / PowerSeries.coeff 0 (a + y) := by
    rw [logDerivativeAtZero, map_add, hCoeffOne, hy1]
  have hxpos : 0 < w (PowerSeries.coeff 0 (a + y)) := w.pos hCoeffZeroNe
  have hwa : w (PowerSeries.coeff 0 a) ≤ w (PowerSeries.coeff 0 (a + y)) := by
    have h := hna (PowerSeries.coeff 0 (a + y)) (-PowerSeries.coeff 0 y)
    have e : PowerSeries.coeff 0 (a + y) + -PowerSeries.coeff 0 y = PowerSeries.coeff 0 a := by
      rw [map_add]
      ring
    rw [e, w.map_neg] at h
    exact h.trans (max_le le_rfl hwy)
  rw [hLogDerivAdd, map_div₀, div_le_one hxpos]
  refine (hna _ _).trans (max_le ?_ ?_) <;> rw [map_mul]
  · exact (mul_le_mul hwa hValLeOne (w.nonneg _) hxpos.le).trans (mul_one _).le
  · exact (mul_le_mul hwy hValYLeOne (w.nonneg _) hxpos.le).trans (mul_one _).le

end ArithmeticCore.ExtendedVars.PrimeDefects.InvariantTangentHeightBound
