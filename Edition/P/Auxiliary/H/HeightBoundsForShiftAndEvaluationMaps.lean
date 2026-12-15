/- Reading edition
Bounds adjusted degrees and evaluation volumes using projective height and factors
evaluation through a Laurent evaluation matrix to refine the bound under filtration
constraints.
-/

module

public import P.Auxiliary.I.IntegralEvaluationAndFiltrationNorms
public import P.Auxiliary.R.RestrictedHeightEstimates
import P.AdditionalResults.P.PairedImportBundleE

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace IntegralEvaluation
open ArithmeticModel LocalModels SubmoduleModel.Sub
variable {A : ArithmeticModel} (d : DegreeTheory A) {p : ℤ × ℤ}

theorem one_le_max_abs_of_coprime (h : IsCoprime p.1 p.2) : 1 ≤ max p.1.natAbs p.2.natAbs := by
  by_contra hlt
  have h₁ : p.1 = 0 := by omega
  have h₂ : p.2 = 0 := by omega
  rw [h₁, h₂] at h
  exact not_isCoprime_zero_zero h

theorem height_eq_log_abs_snd (h : p.1.natAbs < p.2.natAbs) : ht p = Real.log |(p.2 : ℝ)| := by
  rw [ht, max_eq_right h.le, Nat.cast_natAbs, Int.cast_abs]

theorem bound_pow_natAbs_max (p : ℤ × ℤ) (j : ℕ) :
    entriesBoundedBy (evalRow (intPairToRat p) (j + 1)) (((max p.1.natAbs p.2.natAbs : ℕ) : ℝ) ^ j) := fun _ i => by
  have h₁ : |(p.1 : ℝ)| ≤ (max p.1.natAbs p.2.natAbs : ℕ) := by
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast le_max_left _ _
  have h₂ : |(p.2 : ℝ)| ≤ (max p.1.natAbs p.2.natAbs : ℕ) := by
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast le_max_right _ _
  have split : j = i + (j + 1 - 1 - i) := by omega
  conv_rhs => rw [split, pow_add]
  simp only [evalRow, intPairToRat, Rat.cast_mul, Rat.cast_pow, Rat.cast_intCast, abs_mul, abs_pow]
  gcongr

theorem adjusted_degree_shift_matrix_le (ν : LocalPointData A) (h : IsCoprime p.1 p.2) {e : ℕ} {S :
    A.M.Sub (Fin e)} (hS : A.Generated S) :
    d.adjustedDegree2 ν (commutant_bound_of_pow_sub (shiftMatrix p.2 (-p.1) e) S) ≤ d.adjustedDegree2 ν S -
        FiniteRankModel.size2 S * ht p + 2 * sizeLogCost (2 * e + 1) := by
  obtain ⟨s, hs⟩ := exists_left_inverse_shiftMatrix h.symm.neg_right e
  have div := d.eventually_div_le_add hS h
  rw [← Int.cast_neg, ← cast_shiftMatrix_rat, d.rationalVolume_intMatrixCast hS, d.volume_eq_add_of_split ν hs hS] at div
  linarith

theorem volume_eval_row_le_height (h : IsCoprime p.1 p.2) {j : ℕ} {S : A.M.Sub (Fin (j + 1))} (hS : A.Generated S) :
    d.volume3 S (evalRow p (j + 1)) ≤ j * ht p * FiniteRankModel.size2 (commutant_bound_of_pow_sub (evalRow p (j +
        1)) S) + 2 * sizeLogCost (j + 2) := by
  have pos : (0 : ℝ) < (max p.1.natAbs p.2.natAbs : ℕ) := by exact_mod_cast one_le_max_abs_of_coprime h
  have K := d.rationalVolume_le_of_entriesBoundedBy hS (pow_pos pos j) (bound_pow_natAbs_max p j)
  rw [← cast_evalRow_rat, d.rationalVolume_intMatrixCast hS, Real.log_pow, Fintype.card_fin, Fintype.card_unit] at K
  rw [ht]
  linarith

def toTowerConstants2 (s : ℚ) (R e : ℕ) : Matrix (Fin (2 * R + 1)) (Fin e) ℚ :=
  fun i j => if (i : ℕ) = 2 * R - j then s ^ (j - 2 * R) else 0

theorem entries_bounded_to_laurent {s : ℚ} (hs : |s| ≤ 1) (R e : ℕ) : entriesBoundedBy (toTowerConstants2 s R e) 1 := fun i j => by
  rw [toTowerConstants2]
  split_ifs
  · exact_mod_cast (abs_pow s _).trans_le (pow_le_one₀ (abs_nonneg s) hs)
  · simp

theorem map_to_laurent_le_step_tensor {z : A.M.F} {R : ℕ} (hz : IsIntegerStep z R) (s : ℚ) (e : ℕ) :
    (productSub fun j : Fin e => z.step (R - j)).map (toTowerConstants2 s R e) ≤ stepTensor z R := by
  rintro _ ⟨x, hx, rfl⟩
  refine (mem_sigmaTensor_iff _ _).2 fun i => arithmeticAction_mem_of_terms fun j => ?_
  rw [toTowerConstants2]
  split_ifs with h
  · refine Submodule.smul_mem _ _ ?_
    rcases le_total (j : ℕ) (2 * R) with hj | hj
    · rw [h, Nat.cast_sub hj, show ((2 * R : ℕ) : ℝ) - j - R = R - j by push_cast; ring]
      exact (mem_sigmaTensor_iff _ _).1 hx j
    · rw [h, Nat.sub_eq_zero_of_le hj, Nat.cast_zero, zero_sub, hz.2.1]
      exact mem_top2 _
  · rw [zero_smul]
    exact Submodule.zero_mem _

theorem eval_row_eq_smul_laurent_product {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (R j : ℕ) : evalRow (a, b) (j + 1) =
    (b ^ j * (a / b) ^ R) • (laurentEvaluation (b / a) R * toTowerConstants2 (a / b) R (j + 1)) := by
  ext u i
  have hi : (i : ℕ) ≤ j := Nat.lt_succ_iff.1 i.2
  have hs : a / b ≠ 0 := div_ne_zero ha hb
  have entry : (laurentEvaluation (b / a) R * toTowerConstants2 (a / b) R (j + 1)) u i = (a / b) ^ ((i : ℤ) - R) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single ⟨2 * R - i, by omega⟩
      (fun l _ hl => by rw [toTowerConstants2, ite_eq_right fun e => hl (Fin.ext e), mul_zero]) (by simp),
      laurentEvaluation, toTowerConstants2, ite_eq_left rfl, ← inv_div a b, inv_zpow', ← zpow_natCast, ← zpow_add₀ hs]
    congr 1
    simp only
    omega
  rw [Matrix.smul_apply, entry, smul_eq_mul, mul_assoc, ← zpow_natCast (a / b) R, ← zpow_add₀ hs, add_sub_cancel,
    zpow_natCast, evalRow, add_tsub_cancel_right, div_pow, pow_sub₀ _ hb hi]
  ring

theorem volume_eval_row_le_laurent_bound (h₀ : p.1 ≠ 0) (h : p.1.natAbs < p.2.natAbs) {z : A.M.F} {R : ℕ} (fin : A.isFiniteBasic z)
    (hz : IsIntegerStep z R) {j : ℕ} {S : A.M.Sub (Fin (j + 1))} (hS : A.Generated S)
    (le : S ≤ productSub fun i : Fin (j + 1) => z.step (R - i)) :
    d.volume3 S (evalRow p (j + 1)) ≤
      (j * ht p - R * Real.log |((p.2 / p.1 : ℚ) : ℝ)|) * FiniteRankModel.size2 (commutant_bound_of_pow_sub (evalRow p (j + 1)) S) +
      d.restrictedVolume (stepTensor z R) (laurentEvaluation (p.2 / p.1) R) (commutant_bound_of_pow_sub (evalRow p (j +
          1)) S) + 3 * sizeLogCost (2 * R + 1 + (j + 1)) := by
  have ha : (p.1 : ℚ) ≠ 0 := Int.cast_ne_zero.2 h₀
  have hb : (p.2 : ℚ) ≠ 0 := Int.cast_ne_zero.2 (by omega)
  have hs : |(p.1 / p.2 : ℚ)| ≤ 1 := by
    rw [abs_div, div_le_one (abs_pos.2 hb), ← Int.cast_abs, ← Int.cast_abs, Int.cast_le,
      ← Int.natCast_natAbs, ← Int.natCast_natAbs, Nat.cast_le]
    exact h.le
  have inf := d.height_le_restrictedHeight_of_factor (generated_of_integral_steps fin R) hS (t :=
      laurentEvaluation (p.2 / p.1) R) (t' := evalRow (intPairToRat p) (j + 1))
    (mul_ne_zero (pow_ne_zero j hb) (pow_ne_zero R (div_ne_zero ha hb))) (entries_bounded_to_laurent hs R _)
    ((map_mono2 _ le).trans (map_to_laurent_le_step_tensor hz _ _))
    (by rw [← eval_row_eq_smul_laurent_product ha hb, intPairToRat, sub_self, comap_zero2]; exact le_top)
  have log : Real.log |((p.2 ^ j * (p.1 / p.2) ^ R : ℚ) : ℝ)| =
      j * ht p - R * Real.log |((p.2 / p.1 : ℚ) : ℝ)| := by
    have ha' : (p.1 : ℝ) ≠ 0 := by exact_mod_cast ha
    have hb' : (p.2 : ℝ) ≠ 0 := by exact_mod_cast hb
    push_cast
    simp only [height_eq_log_abs_snd h, Real.log_abs, Real.log_mul (pow_ne_zero j hb') (pow_ne_zero R (div_ne_zero ha' hb')),
      Real.log_pow, Real.log_div ha' hb', Real.log_div hb' ha']
    ring
  rw [log, ← cast_evalRow_rat, d.rationalVolume_intMatrixCast hS, Fintype.card_fin, Fintype.card_fin] at inf
  linarith

theorem sections_le_step_sum_of_identity {k : ℕ} (E : IntegralSupportData A k) {v : Fin k} (h : E.mappedLift v = 1) (e : ℕ) :
    E.product_le_sections e ≤ productSub fun j : Fin e => (E.z v).step (E.R v - j) := by
  refine (iInf_le _ v).trans_eq ?_
  rw [E.cast, ← cast_symPowMatrix_rat, h, symPowMatrix_one, intMatrixCast, Matrix.map_one _ Int.cast_zero Int.cast_one,
      SubmoduleModel.Sub.map_one2]

theorem tower_error_le (R : ℕ) : (2 * R : ℕ) * (5 * sizeLogCost (4 * R + 1)) ≤ 200 * (R : ℝ) ^ 2 * Real.log (2 * R) := by
  rcases R.eq_zero_or_pos with rfl | hR
  · simp
  have h : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have h₁ : Real.log (2 * (4 * R + 1)) ≤ 4 * Real.log (2 * R) := by
    have : (R : ℝ) ≤ R ^ 4 := le_self_pow₀ h (by norm_num)
    calc Real.log (2 * (4 * R + 1)) ≤ Real.log ((2 * R) ^ 4) := Real.log_le_log (by positivity) (by linarith)
      _ = 4 * Real.log (2 * R) := by rw [Real.log_pow]; norm_num
  have h₂ : sizeLogCost (4 * R + 1) ≤ 5 * R * (4 * Real.log (2 * R)) := by
    rw [sizeLogCost, show ((4 * R + 1 : ℕ) : ℝ) = 4 * R + 1 by push_cast; ring]
    exact mul_le_mul (by linarith) h₁ (Real.log_nonneg (by linarith)) (by positivity)
  push_cast
  nlinarith

end IntegralEvaluation
end AuxiliaryTheory
