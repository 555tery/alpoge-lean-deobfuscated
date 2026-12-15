/- Reading edition
Constructs a factorization of an integer multiple of a nonzero algebraic integer with
controlled partial products and a radical-dependent lower bound for the reduced product
norm.
-/

import P.ExplicitBounds.N.NumberFieldReductionParameters
import P.ExplicitBounds.L.LogHouseAndAbsoluteNormArithmetic
import P.ExplicitBounds.I.IdealElementWithPrescribedPlaceBounds
import P.ExplicitBounds.I.IdealPowerDivisorBounds
import P.Arithmetic.H.HeightBoundEliminationSetup

section

noncomputable section

namespace ArithBounds.NumberFieldReduction2

open _root_.NumberField Module
open AuxiliaryTheory.CoordinateModels.PrimeFactorGroups (ex)

section Helpers

variable {F : Type} [Field F] [NumberField F]

private theorem lD_nonneg : 0 ≤ ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  unfold ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant
  linarith [Real.log_nonneg h]

private theorem sum_ex_le_fourth_pow {r : ℕ} (hr : 2 ≤ r) : ∑ j, ex r j ≤ r ^ 4 := by
  have h : ∑ j, ex r j = r + ∑ i ∈ Finset.range (r ^ 2 + 1), i := by
    have h1 : ∀ i : Fin (r ^ 2), ex r i.succ = (i : ℕ) + 1 := fun i => by
      simp [ex, Fin.succ_ne_zero]
    rw [Fin.sum_univ_succ, Finset.sum_range_succ', Finset.sum_congr rfl fun i _ => h1 i,
      Fin.sum_univ_eq_sum_range (fun i => i + 1)]
    simp [ex]
  have hsum := Finset.sum_range_id_mul_two (r ^ 2 + 1)
  rw [Nat.add_sub_cancel] at hsum
  have h4 : 4 * r ^ 2 ≤ r ^ 4 := by
    rw [show r ^ 4 = r ^ 2 * r ^ 2 by ring]
    exact Nat.mul_le_mul_right _ (by nlinarith)
  have h2 : 2 * r ≤ r ^ 2 := by nlinarith
  rw [h]
  nlinarith

private theorem exists_small_principal_multiple (U : Ideal (𝓞 F)) (hU : U ≠ ⊥) :
    ∃ (u : 𝓞 F) (m : Ideal (𝓞 F)), u ≠ 0 ∧ Ideal.span {u} = U * m ∧
      ArithmeticCore.HeightElimination.logHouse u ≤ ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F +
          Real.log (Ideal.absNorm U : ℝ) / finrank ℚ F ∧
      logNorm2 u = Real.log (Ideal.absNorm U : ℝ) + Real.log (Ideal.absNorm m : ℝ) ∧
      0 < Ideal.absNorm m ∧ Real.log (Ideal.absNorm m : ℝ) ≤ finrank ℚ F * ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F :=
          by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hN : (0 : ℝ) < Ideal.absNorm U :=
    Nat.cast_pos.2 (Nat.pos_of_ne_zero (by rwa [ne_eq, Ideal.absNorm_eq_zero_iff]))
  obtain ⟨t, htDef⟩ : ∃ t : ℝ, t = (Ideal.absNorm U : ℝ) ^ ((1 : ℝ) / finrank ℚ F) := ⟨_, rfl⟩
  have ht : t = Real.exp (Real.log (Ideal.absNorm U : ℝ) / finrank ℚ F) := by
    rw [htDef, Real.rpow_def_of_pos hN, mul_one_div]
  have htd : t ^ finrank ℚ F = Ideal.absNorm U := by
    rw [htDef, ← Real.rpow_natCast, ← Real.rpow_mul hN.le, one_div_mul_cancel hd.ne',
      Real.rpow_one]
  obtain ⟨u, auxIdeals, hu0, hw⟩ := exists_ideal_element_place_bounds U hU (fun _ => t)
    (fun _ => htDef ▸ Real.rpow_pos_of_pos hN _)
    (by rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, htd])
  have hlh : ArithmeticCore.HeightElimination.logHouse u ≤ ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F +
      Real.log (Ideal.absNorm U : ℝ) / finrank ℚ F := by
    refine logHouse_le_of_infinitePlace_le u
      (add_nonneg lD_nonneg (div_nonneg (Real.log_nonneg (Nat.one_le_cast.2 ?_)) hd.le))
      fun w => (hw w).trans_eq (by rw [ht, Real.exp_add])
    exact_mod_cast hN
  obtain ⟨m, hm⟩ := Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 auxIdeals)
  have hm0 : 0 < Ideal.absNorm m := by
    refine Nat.pos_of_ne_zero fun h => hu0 ?_
    rw [← Ideal.span_singleton_eq_bot, hm, Ideal.absNorm_eq_zero_iff.1 h, Ideal.mul_bot]
  have hsplit : logNorm2 u = Real.log (Ideal.absNorm U : ℝ) + Real.log (Ideal.absNorm m : ℝ) := by
    rw [logAbsNorm_eq_log_span_norm, hm, map_mul, Nat.cast_mul,
      Real.log_mul hN.ne' (Nat.cast_pos.2 hm0).ne']
  refine ⟨u, m, hu0, hm, hlh, hsplit, hm0, ?_⟩
  have h1 := (logAbsNorm_bounds u hu0).2
  have h2 : (finrank ℚ F : ℝ) * ArithmeticCore.HeightElimination.logHouse u ≤ finrank ℚ F *
      ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F + Real.log
      (Ideal.absNorm U : ℝ) := by
    calc (finrank ℚ F : ℝ) * ArithmeticCore.HeightElimination.logHouse u
        ≤ finrank ℚ F * (ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F + Real.log (Ideal.absNorm U : ℝ) / finrank ℚ F) :=
          mul_le_mul_of_nonneg_left hlh hd.le
      _ = _ := by rw [mul_add, mul_div_cancel₀ _ hd.ne']
  have h3 := h1.trans h2
  rw [hsplit, add_comm (_ * ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F)] at h3
  exact (add_le_add_iff_left _).1 h3

end Helpers

theorem exists_splitting_of_ker_le_range {F : Type} [Field F] [NumberField F] (r : ℕ) (hr : 2 ≤ r) (y : 𝓞 F)
    (hy : y ≠ 0) :
    ∃ (u : Fin (r ^ 2 + 1) → 𝓞 F) (n : ℤ) (y₂ : 𝓞 F), n ≠ 0 ∧
      Real.log |(n : ℝ)| ≤ (r : ℝ) ^ 4 * finrank ℚ F * ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F ∧
      (n : 𝓞 F) * y = (∏ j, u j ^ ex r j) * y₂ ∧
      (∀ k : Fin (r ^ 2 + 1) → ℕ, (∀ j, k j ≤ ex r j) →
        ArithmeticCore.HeightElimination.logHouse (∏ j, u j ^ k j) ≤ ArithmeticCore.HeightElimination.logHouse y + (r :
            ℝ) ^ 4 * ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F) ∧
      (1 - 2 / (r : ℝ)) * logNorm2 y - idealLogRadical (Ideal.span {y}) ≤
        logNorm2 (∏ j, u j ^ (ex r j - 1)) := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hyb : Ideal.span {y} ≠ ⊥ := by rwa [ne_eq, Ideal.span_singleton_eq_bot]
  obtain ⟨U, hdvd, hineq⟩ := exists_ideal_power_divisors r hr _ hyb
  have hex : ∀ j, 1 ≤ ex r j := fun j => (AuxiliaryTheory.CoordinateModels.PrimeFactorGroups.ex_bounds (by omega) j).1
  have hU : ∀ j, U j ≠ ⊥ := fun j hj => hyb <| by
    rw [← Ideal.zero_eq_bot, ← zero_dvd_iff]
    refine dvd_trans ?_ hdvd
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hj, ← Ideal.zero_eq_bot,
      zero_pow (by have := hex j; omega)])]
  have hAbsNormPos : ∀ j, 0 < Ideal.absNorm (U j) := fun j =>
    Nat.pos_of_ne_zero (by rw [ne_eq, Ideal.absNorm_eq_zero_iff]; exact hU j)
  choose u m hu0 hum hlh hLevelParam hm0 hNormBound22 using fun j => exists_small_principal_multiple (U j) (hU j)
  obtain ⟨n, hn⟩ : ∃ n : ℤ, n = ∏ j, (Ideal.absNorm (m j) : ℤ) ^ ex r j := ⟨_, rfl⟩
  have hSpanProdEq : Ideal.span {∏ j, u j ^ ex r j} = (∏ j, U j ^ ex r j) * ∏ j, m j ^ ex r j := by
    rw [← Ideal.prod_span_singleton]
    simp only [← Ideal.span_singleton_pow, hum, mul_pow, Finset.prod_mul_distrib]
  have hmem : (n : 𝓞 F) * y ∈ Ideal.span {∏ j, u j ^ ex r j} := by
    rw [hSpanProdEq, mul_comm (n : 𝓞 F) y]
    refine Ideal.mul_mem_mul ((Ideal.dvd_iff_le.1 hdvd) (Ideal.mem_span_singleton_self y)) ?_
    rw [hn]
    push_cast
    exact Ideal.prod_mem_prod fun j _ => Ideal.pow_mem_pow (Ideal.absNorm_mem _) _
  obtain ⟨y₂, hy₂⟩ := Ideal.mem_span_singleton'.1 hmem
  have hLogNormSumLe : ∑ j, (ex r j : ℝ) * Real.log (Ideal.absNorm (U j) : ℝ) ≤ logNorm2 y := by
    have hle : Ideal.absNorm (∏ j, U j ^ ex r j) ≤ Ideal.absNorm (Ideal.span {y}) :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero (by rwa [ne_eq, Ideal.absNorm_eq_zero_iff]))
        (map_dvd Ideal.absNorm hdvd)
    have hc : (Ideal.absNorm (∏ j, U j ^ ex r j) : ℝ) =
        ∏ j, (Ideal.absNorm (U j) : ℝ) ^ ex r j := by
      simp [map_prod, map_pow]
    rw [logAbsNorm_eq_log_span_norm]
    calc ∑ j, (ex r j : ℝ) * Real.log (Ideal.absNorm (U j) : ℝ)
        = Real.log (∏ j, (Ideal.absNorm (U j) : ℝ) ^ ex r j) := by
          rw [Real.log_prod fun j _ => pow_ne_zero _ (Nat.cast_ne_zero.2 (hAbsNormPos j).ne')]
          simp only [Real.log_pow]
      _ ≤ _ := Real.log_le_log (Finset.prod_pos fun j _ => pow_pos (Nat.cast_pos.2 (hAbsNormPos j)) _)
          (hc ▸ Nat.cast_le.2 hle)
  refine ⟨u, n, y₂, ?_, ?_, (by rw [← hy₂, mul_comm]), fun k hk => ?_, ?_⟩
  · rw [hn]
    exact Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (by exact_mod_cast (hm0 j).ne')
  · have hLogAbsEq : Real.log |(n : ℝ)| = ∑ j, (ex r j : ℝ) * Real.log (Ideal.absNorm (m j) : ℝ) := by
      rw [hn]
      push_cast
      rw [abs_of_nonneg (by positivity),
        Real.log_prod fun j _ => pow_ne_zero _ (by exact_mod_cast (hm0 j).ne')]
      simp only [Real.log_pow]
    rw [hLogAbsEq]
    calc ∑ j, (ex r j : ℝ) * Real.log (Ideal.absNorm (m j) : ℝ)
        ≤ ∑ j, (ex r j : ℝ) * (finrank ℚ F * ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hNormBound22 j) (Nat.cast_nonneg _)
      _ = ((∑ j, ex r j : ℕ) : ℝ) * (finrank ℚ F * ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F) :=
          by rw [Nat.cast_sum, Finset.sum_mul]
      _ ≤ ((r ^ 4 : ℕ) : ℝ) * (finrank ℚ F * ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast sum_ex_le_fourth_pow hr)
            (mul_nonneg hd.le lD_nonneg)
      _ = _ := by rw [Nat.cast_pow]; ring
  · have hyh := (logAbsNorm_bounds y hy).2
    have hj : ∀ j, (k j : ℝ) * ArithmeticCore.HeightElimination.logHouse (u j) ≤
        (ex r j : ℝ) * (ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F + Real.log (Ideal.absNorm (U j) :
            ℝ) / finrank ℚ F) :=
            fun j =>
      mul_le_mul (by exact_mod_cast hk j) (hlh j)
        (by unfold ArithmeticCore.HeightElimination.logHouse; exact Real.log_nonneg (le_max_left _ _)) (Nat.cast_nonneg _)
    calc ArithmeticCore.HeightElimination.logHouse (∏ j, u j ^ k j) ≤ ∑ j,
        (k j : ℝ) * ArithmeticCore.HeightElimination.logHouse (u j) := logHouse_prod_pow_le _ u k
      _ ≤ ∑ j, (ex r j : ℝ) * (ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F + Real.log
          (Ideal.absNorm (U j) : ℝ) / finrank ℚ
          F) :=
          Finset.sum_le_sum fun j _ => hj j
      _ = ((∑ j, ex r j : ℕ) : ℝ) * ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F +
            (∑ j, (ex r j : ℝ) * Real.log (Ideal.absNorm (U j) : ℝ)) / finrank ℚ F := by
          rw [Nat.cast_sum, Finset.sum_div, Finset.sum_mul, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ ((r ^ 4 : ℕ) : ℝ) * ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F + logNorm2 y / finrank ℚ F :=
          add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast sum_ex_le_fourth_pow hr) lD_nonneg)
            (div_le_div_of_nonneg_right hLogNormSumLe hd.le)
      _ ≤ (r : ℝ) ^ 4 * ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F + ArithmeticCore.HeightElimination.logHouse y := by
          rw [Nat.cast_pow]
          gcongr
          rw [div_le_iff₀ hd]
          exact hyh.trans_eq (mul_comm _ _)
      _ = ArithmeticCore.HeightElimination.logHouse y + (r : ℝ) ^ 4 *
          ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F := add_comm _ _
  · rw [logAbsNorm_prod_pow u (fun j => ex r j - 1) hu0, logAbsNorm_eq_log_span_norm y]
    refine hineq.trans (Finset.sum_le_sum fun j _ => ?_)
    rw [Nat.cast_sub (hex j), Nat.cast_one, hLevelParam j]
    have hm1 : 0 ≤ Real.log (Ideal.absNorm (m j) : ℝ) :=
      Real.log_nonneg (Nat.one_le_cast.2 (hm0 j))
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hm1)
      (sub_nonneg.2 (Nat.one_le_cast.2 (hex j)))

end ArithBounds.NumberFieldReduction2
