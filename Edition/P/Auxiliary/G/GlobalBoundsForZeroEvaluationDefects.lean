/- Reading edition
Identifies the zero-evaluation kernel with shifted sections and sums successive degree
bounds to control logarithmically weighted local defects over finite prime sets.
-/

module

public import P.Auxiliary.S.SupportDegreeAndReductionDefectBounds
public import P.Auxiliary.P.PadicEvaluationAndTruncationBounds
import P.Auxiliary.L.LocalHeightsAndReductionOfBoxSums

@[expose] public section

open scoped NNReal ENNReal
noncomputable section
namespace AuxiliaryTheory.EvaluationDefects
open SubmoduleModel SubmoduleModel.Sub LocalModels ArithmeticModel
variable {A : ArithmeticModel} (d : DegreeTheory A) {k : ℕ} (E : IntegralSupportData A k)

abbrev zeroShift (e : ℕ) : Matrix (Fin (e + 1)) (Fin e) ℤ := shiftMatrix 1 0 e

theorem cast_zero_shift (e : ℕ) : intMatrixCast ℚ (zeroShift e) = shiftMatrix 1 0 e := by
  ext i j
  simp [shiftMatrix]

theorem select_succ_mul_zero_shift (e : ℕ) : coordinateMatrix ℤ (Fin.succ : Fin e → Fin (e + 1)) * zeroShift e = 1 := by
  rw [coordinateMatrix_mul]
  ext i j
  simp [shiftMatrix, Matrix.one_apply, Fin.ext_iff]

theorem ker_eval_zero_sections_eq_shift (h₀ : E.IsAdapted (0, 1)) (e : ℕ) :
    nsmul_eq_zero_of_mem_kernel (ev 0 (e + 1)) (E.product_le_sections (e + 1)) = commutant_bound_of_pow_sub
        (zeroShift e) (E.product_le_sections e) := by
  have off : E.IsAdapted (0, -1) := ⟨by simp, fun v => by simpa [Data2.ratio_scalar_descends] using h₀.2 v⟩
  rw [nsmul_eq_zero_of_mem_kernel, commutant_bound_of_pow_sub, cast_ev, cast_zero_shift,
      comap_evalRow_bot_eq_map_shiftMatrix (by simp), ← E.sections_comap_linear off e, map_comap_eq2, inf_comm]
  simp

theorem degree_zero_shift_le {e : ℕ} {S : A.M.Sub (Fin e)} (hS : A.Generated S) :
    d.deg (commutant_bound_of_pow_sub (zeroShift e) S) ≤ d.deg S + 2 * sizeLogCost (2 * e + 1) := by
  have div := d.eventually_div_le_add hS (p := (0, 1)) isCoprime_one_right
  have split := d.volume_eq_add_of_split (LocalPointData.triv A) (select_succ_mul_zero_shift e) hS
  rw [d.adjustedDegree_triv, d.adjustedDegree_triv, ← d.rationalVolume_intMatrixCast hS, cast_zero_shift] at split
  simp only [ht, Int.natAbs_zero, Int.natAbs_one, zero_le, max_eq_right, Nat.cast_one, Real.log_one, mul_zero,
    Int.cast_one, Int.cast_zero, neg_zero] at div
  linarith

theorem volume_eval_zero_le {e : ℕ} {S : A.M.Sub (Fin e)} (hS : A.Generated S) : d.volume3 S (ev 0 e) ≤ 2 * sizeLogCost (e + 1) := by
  have norm : entriesBoundedBy (intMatrixCast ℚ (ev 0 e)) 1 := fun k i => by
    rcases Nat.eq_zero_or_pos i with h | h
    · simp [ev_apply, h]
    · simp [ev_apply, h.ne']
  simpa [d.rationalVolume_intMatrixCast hS] using d.rationalVolume_le_of_entriesBoundedBy hS one_pos norm

theorem tau_eval_zero_le_degree_sub (h₀ : E.IsAdapted (0, 1)) (e : ℕ) : A.tau2 (ev 0 (e + 1)) (E.product_le_sections (e + 1)) ≤
    d.deg (E.product_le_sections e) - d.deg (E.product_le_sections (e + 1)) + 4 * sizeLogCost (2 * e + 2) := by
  have word := generated_sections_of_finite_basic E.toData2 E.fin
  have h₁ := volume_eval_zero_le d (word (e + 1))
  have h₂ := degree_zero_shift_le d (word e)
  have h₃ := d.nonpos _ (generated_map (intMatrixCast ℚ (ev 0 (e + 1))) (word (e + 1)))
  have h₄ : sizeLogCost (e + 1 + 1) ≤ sizeLogCost (2 * e + 2) := sizeLogCost_mono (by omega)
  have h₅ : sizeLogCost (2 * e + 1) ≤ sizeLogCost (2 * e + 2) := sizeLogCost_mono (by omega)
  rw [DegreeTheory.volume3, ker_eval_zero_sections_eq_shift E h₀] at h₁
  linarith

theorem one_le_height_of_totalRadius_pos (hR : 1 ≤ E.degree2) : 1 ≤ E.H := by
  obtain ⟨v, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.one_le_iff_ne_zero.1 hR)
  by_contra h
  have zero : E.mappedLift v = 0 := by
    ext i j
    have : (E.mappedLift v i j).natAbs ≤ matrixHeight (E.mappedLift v) :=
      Finset.le_sup (f := fun p : Fin 2 × Fin 2 => (E.mappedLift v p.1 p.2).natAbs) (Finset.mem_univ (i, j))
    have := E.bound v
    exact Int.natAbs_eq_zero.1 (by omega)
  simpa [zero] using E.one v

theorem tower_error_le {R H : ℕ} (hR : 1 ≤ R) (hH : 1 ≤ H) :
    2 * R * (4 * sizeLogCost (4 * R)) ≤ 96 * R ^ 2 * Real.log (2 * H * R) := by
  have hR' : (1 : ℝ) ≤ R := Nat.one_le_cast.2 hR
  have hOneLeH : (1 : ℝ) ≤ H := Nat.one_le_cast.2 hH
  have h₁ : (R : ℝ) ≤ H * R := le_mul_of_one_le_left (by linarith) hOneLeH
  have h₂ : (H * R : ℝ) ≤ (H * R) ^ 3 := le_self_pow₀ (hR'.trans h₁) three_ne_zero
  have log : Real.log (2 * (4 * R : ℕ)) ≤ 3 * Real.log (2 * H * R) := by
    rw [show (3 : ℝ) = (3 : ℕ) by norm_num, ← Real.log_pow]
    refine Real.log_le_log (by positivity) ?_
    rw [mul_assoc 2 (H : ℝ), mul_pow]
    push_cast
    linarith
  have := mul_le_mul_of_nonneg_left log (by positivity : (0 : ℝ) ≤ 32 * R ^ 2)
  rw [sizeLogCost]
  push_cast at this ⊢
  linarith

def totalLocalDefect (ℓ : Nat.Primes) : ℝ := ∑ e ∈ Finset.range (2 * E.degree2), A.localDefect ℓ (ev 0 (e + 1))
    (E.product_le_sections (e + 1))

theorem total_local_defect_nonneg (ℓ : Nat.Primes) : 0 ≤ totalLocalDefect E ℓ := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg

theorem sum_defect_log_le_neg_degree (h₀ : E.IsAdapted (0, 1)) (s : Finset Nat.Primes) :
    ∑ ℓ ∈ s, totalLocalDefect E ℓ * Real.log ℓ ≤ -d.deg (E.product_le_sections (2 * E.degree2)) + 2 * E.degree2 *
        (4 * sizeLogCost (4 * E.degree2)) := by
  have word := generated_sections_of_finite_basic E.toData2 E.fin
  have one : ∀ e ∈ Finset.range (2 * E.degree2), ∑ ℓ ∈ s, A.localDefect ℓ (ev 0 (e + 1)) (E.product_le_sections (e + 1)) * Real.log ℓ ≤
      d.deg (E.product_le_sections e) - d.deg (E.product_le_sections (e + 1)) + 4 * sizeLogCost (4 * E.degree2) := fun e he => by
    have part := (summable_log_mul_localDefect (d.summable (ev 0 (e + 1)) _ (word (e + 1)))).sum_le_tsum s fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
    have hSizeCostLe : sizeLogCost (2 * e + 2) ≤ sizeLogCost (4 * E.degree2) := sizeLogCost_mono (by have := Finset.mem_range.1 he; omega)
    simp only [mul_comm _ (Real.log _)]
    exact part.trans ((tau_eval_zero_le_degree_sub d E h₀ e).trans (by linarith))
  have sum := Finset.sum_le_sum one
  rw [Finset.sum_add_distrib, Finset.sum_range_sub' fun e => d.deg (E.product_le_sections e), Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, Finset.sum_comm] at sum
  simp only [totalLocalDefect, Finset.sum_mul]
  push_cast at sum
  linarith [d.nonpos _ (word 0)]

theorem sum_defect_log_le_global_bound {C₀ C : ℝ} (hC₀ : d.SectionDegreeAndDefectBound C₀) (hC : C₀ + 96 ≤ C) (h₀ : E.IsAdapted (0, 1))
    (s : Finset Nat.Primes) :
    ∑ ℓ ∈ s, totalLocalDefect E ℓ * Real.log ℓ ≤ ∑ v, d.D (E.z v) + C * E.degree2 ^ 2 * Real.log (2 * E.H * E.degree2) := by
  rcases Nat.eq_zero_or_pos E.degree2 with hR | hR
  · simpa [totalLocalDefect, hR] using Finset.sum_nonneg fun v _ => d.D_nonneg (E.fin v)
  have hRadiusBound := (hC₀ E (2 * E.degree2) (Nat.le_succ _) hR).1
  have log : 0 ≤ Real.log (2 * E.H * E.degree2) := by exact_mod_cast Real.log_natCast_nonneg (2 * E.H * E.degree2)
  have := mul_le_mul_of_nonneg_right hC (mul_nonneg (sq_nonneg (E.degree2 : ℝ)) log)
  rw [Finset.sum_neg_distrib] at hRadiusBound
  linarith [sum_defect_log_le_neg_degree d E h₀ s, tower_error_le hR (one_le_height_of_totalRadius_pos E hR)]

end AuxiliaryTheory.EvaluationDefects
