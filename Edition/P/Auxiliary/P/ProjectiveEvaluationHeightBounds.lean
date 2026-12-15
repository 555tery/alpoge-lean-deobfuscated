/- Reading edition
Combines bounds for individual levels and logarithmic error terms to control evaluated
filtration steps at coprime integer pairs under reduction modulo primes.
-/

module

public import P.Auxiliary.S.SupportDegreeAndReductionDefectBounds
public import P.Auxiliary.P.PrimeDefectWitnesses
import P.Auxiliary.I.IntegralMatricesForSupportFiltrations
import P.Auxiliary.R.RelativeMeasureAndDimensionIdentities

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace PrimeDefects2
open ArithmeticModel LocalModels

theorem eventually_error_le_mul_scale {n H m : ℕ} (hn : n ≤ 4 * m ^ 2) (hm : 1 ≤ m) (hH : 1 ≤ H) :
    sizeLogCost n ≤ 12 * m ^ 2 * Real.log (2 * H * m) := by
  have hm' : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
  have hOneLeH3 : (1 : ℝ) ≤ H := Nat.one_le_cast.2 hH
  have hTwoMLe : (2 * m : ℝ) ≤ 2 * H * m := by nlinarith
  have log : Real.log (2 * (4 * m ^ 2 : ℕ)) ≤ 3 * Real.log (2 * H * m) := by
    rw [show (3 : ℝ) = (3 : ℕ) by norm_num, ← Real.log_pow]
    refine Real.log_le_log (by positivity) (le_trans ?_ (pow_le_pow_left₀ (by positivity) hTwoMLe 3))
    rw [mul_pow]
    push_cast
    linarith [pow_le_pow_right₀ hm' (show 2 ≤ 3 by norm_num)]
  refine (sizeLogCost_mono hn).trans ((mul_le_mul_of_nonneg_left log (Nat.cast_nonneg _)).trans_eq ?_)
  push_cast
  ring

theorem ht_nonneg (p : ℤ × ℤ) : 0 ≤ ht p := Real.log_natCast_nonneg _

theorem degree_factor_le_exp_log_sq {j R H : ℕ} (hj : j < 2 * R) (hH : 1 ≤ H) (p : ℤ × ℤ) :
    transferCost ((j + 1) * (j + 1 + 2 * R - (j + 1) + 1)) (j + 1 + 2 * R) 1 +
        transferCost (j + 1 + (j + 1 + 2 * R)) (j + 1 + 2 * R) ((2 * H) ^ (2 * R)) +
        transferCost (j + 1 + (j + 1 + 2 * R)) (j + 1) 1 + transferCost (j + 1) 1 ((max p.1.natAbs p.2.natAbs : ℕ) ^ j) ≤
      104 * (R + 1) ^ 2 * Real.log (2 * H * (R + 1)) + 2 * (R + 1) * ht p := by
  have hOneLeH3 : (1 : ℝ) ≤ H := Nat.one_le_cast.2 hH
  have hR : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hj' : (j : ℝ) + 1 ≤ 2 * R := by exact_mod_cast hj
  have hTermBound : ∀ n ≤ 4 * (R + 1) ^ 2, sizeLogCost n ≤ 12 * (R + 1) ^ 2 * Real.log (2 * H * (R + 1)) := fun n hn => by
    exact_mod_cast eventually_error_le_mul_scale hn (Nat.le_add_left 1 R) hH
  have sq : ∀ n : ℕ, n ≤ 10 * R → n ≤ 4 * (R + 1) ^ 2 := fun n hn => by nlinarith
  have m₁ := hTermBound ((j + 1) * (j + 1 + 2 * R - (j + 1) + 1) + (j + 1 + 2 * R)) (by
    rw [Nat.add_sub_cancel_left]
    nlinarith)
  have m₂ := hTermBound _ (sq (j + 1 + (j + 1 + 2 * R) + (j + 1 + 2 * R)) (by omega))
  have m₃ := hTermBound _ (sq (j + 1 + (j + 1 + 2 * R) + (j + 1)) (by omega))
  have m₄ := hTermBound _ (sq (j + 1 + 1) (by omega))
  have productPolynomial_mul : (j + 1 + 2 * R) * (2 * R) * Real.log (2 * H) ≤ 8 * (R + 1) ^ 2 * Real.log (2 * H * (R + 1)) :=
    mul_le_mul (by nlinarith) (Real.log_le_log (by positivity) (by nlinarith)) (Real.log_nonneg (by linarith))
      (by positivity)
  have ev : j * ht p ≤ 2 * (R + 1) * ht p := mul_le_mul_of_nonneg_right (by linarith) (ht_nonneg p)
  simp only [transferCost, Real.log_one, Real.log_pow, ← ht.eq_1]
  push_cast
  linarith

variable {A : ArithmeticModel} (d : DegreeTheory A) {k : ℕ} (E : IntegralSupportData A k)

abbrev IntegralChangeOfBasis (P : Nat.Primes) : Type := {E' : Data2 (A.res P).M k // E.IsReduction P E'}

def base_proof (C : ℝ) : ℝ := ∑ v, d.D (E.z v) + C * E.degree2 ^ 2 * Real.log (2 * E.H * E.degree2)

theorem exists_level_reduction_bound {C : ℝ} (hC : d.SectionDegreeAndDefectBound C) {e : ℕ} (he : e ≤ 2 *
    E.degree2 + 1) (hR : 1 ≤ E.degree2) :
    ∃ ε, DefectWitness d (E.product_le_sections e) (fun P (E' : IntegralChangeOfBasis E P) =>
        E'.1.product_le_sections e) ε (2 * base_proof d E C) := by
  obtain ⟨deg, δ, nonneg, sum, hBound⟩ := hC E e he hR
  rw [Finset.sum_neg_distrib] at deg
  refine ⟨δ, generated_sections_of_finite_basic E.toData2 E.fin e, nonneg, fun s => ?_, fun P E' => ?_⟩
  · rw [base_proof]
    linarith [sum s]
  · rw [ValuedLattice.valDist_comm, FiniteRankModel.valDist_of_le (red_sections_le E P E'.1 E'.2 e), A.dim_red]
    linarith [hBound P E'.1 E'.2, nonneg P]

theorem cast_coprime_pair_ne_zero (K : Type) [Field K] {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2) : ((p.1 : K), (p.2 : K)) ≠ 0 :=
  fun h => (hp.map (Int.castRingHom K)).ne_zero_or_ne_zero.elim (· (congrArg Prod.fst h)) (· (congrArg Prod.snd h))

theorem reduction_radius_eq {P : Nat.Primes} (E' : IntegralChangeOfBasis E P) : E'.1.degree2 =
    E.degree2 := by rw [Data2.degree2, E'.2.2.2, Data2.degree2]

def importedProjectiveLevelBound (C : ℝ) (p : ℤ × ℤ) : ℝ := (2 * E.degree2 + 1) * (2 * base_proof d E C) +
  (104 * (E.degree2 + 1) ^ 2 * Real.log (2 * E.H * (E.degree2 + 1)) + 2 * (E.degree2 + 1) * ht p)

theorem exists_eval_step_reduction_bound {C : ℝ} (hC : d.SectionDegreeAndDefectBound C) {p : ℤ × ℤ} (hp :
    IsCoprime p.1 p.2) {j : ℕ} (hj : j < 2 * E.degree2) :
    ∃ ε, DefectWitness d ((E.supportFiltration.eval2 (intPairToRat p)).step (E.degree2 - j))
      (fun P (E' : IntegralChangeOfBasis E P) => (E'.1.supportFiltration.eval2 (p.1, p.2)).step (E.degree2 -
          j)) ε (importedProjectiveLevelBound d E C p) := by
  have hR : 1 ≤ E.degree2 := by omega
  have hH := SupportReduction.one_le_height_of_totalRadius_pos E hR
  have size : (1 : ℝ) ≤ (2 * E.H) ^ (2 * E.degree2) := one_le_pow₀ (by linarith [(Nat.one_le_cast (α := ℝ)).2 hH])
  have height : (1 : ℝ) ≤ (max p.1.natAbs p.2.natAbs : ℕ) ^ j := one_le_pow₀ (Nat.one_le_cast.2 (by
    rcases hp.ne_zero_or_ne_zero with h | h
    exacts [le_max_of_le_left (Int.natAbs_pos.2 h), le_max_of_le_right (Int.natAbs_pos.2 h)]))
  obtain ⟨_, start⟩ := exists_level_reduction_bound d E hC (e := j + 1) (by omega) hR
  obtain ⟨_, middle⟩ := ((start.replicate2 _).commutant_bound_of_pow_sub _ le_rfl (stackedShiftMatrix_entries_le_one (j +
      1) (j + 1 + 2 * E.degree2))).comap2 _ size
    (product_multMatrix_entries_bound E (j + 1) _)
  have hHeight := middle.commutant_bound_of_pow_sub _ height (evalRow_entries_bound p j)
  rw [intPairToRat, supportFiltration_step_eq_matrix_image E.toData2 E.cast (cast_coprime_pair_ne_zero ℚ hp) hj]
  refine ⟨_, (hHeight.congr fun P E' => ?_).mono ?_⟩
  · have step := supportFiltration_step_eq_matrix_image E'.1 E'.2.1 (cast_coprime_pair_ne_zero _ hp) (j :=
      j) (by rwa [reduction_radius_eq])
    rwa [E'.2.2.2, reduction_radius_eq] at step
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  have count : ((j + 1 + 2 * E.degree2 - (j + 1) + 1 : ℕ) : ℝ) = 2 * E.degree2 + 1 := by
    rw [Nat.add_sub_cancel_left]
    push_cast
    rfl
  rw [importedProjectiveLevelBound, count]
  linarith [degree_factor_le_exp_log_sq hj hH p]

end PrimeDefects2
end AuxiliaryTheory
