/- Reading edition
Constructs integral data from primitive linear forms and derives a height inequality at
(1, −1) for four forms associated with coprime positive integers satisfying a + b = c.
-/

module

public import P.Auxiliary.E.EvaluationBoundsFromPrimeValuations
public import P.Auxiliary.S.SymmetricPowerJetAndSectionSpaces
public import P.Auxiliary.P.PrimeDivisorsAndCodimensionProfiles

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace FourPointHeights
open MetricCone ArithmeticModel Matrix
variable {A : ArithmeticModel}

theorem exists_integral_data_of_primitive {k : ℕ} (E : LocalModels.Data2 A.M k) (fin : ∀ v, A.isFiniteBasic (E.z v)) (l : Fin k → ℤ × ℤ)
    (prim : ∀ v, IsCoprime (l v).1 (l v).2) (importedIteratedJumpAckermannBound : ∀ v, E.g v 0 = ![((l v).1 : ℚ), (l v).2]) :
    ∃ E' : IntegralSupportData A k, (∀ v, E'.g v 0 = E.g v 0) ∧ E'.z = E.z ∧ E'.R = E.R ∧
      ∀ v p, E'.u v p = (l v).1 * p.1 + (l v).2 * p.2 := by
  choose x y h using prim
  let matrixFamily : Fin k → Matrix (Fin 2) (Fin 2) ℤ := fun v => !![(l v).1, (l v).2; -y v, x v]
  have one : ∀ v, (matrixFamily v).det = 1 := fun v => by
    rw [det_fin_two_of, ← h v]
    ring
  have first : ∀ v, intMatrixCast ℚ (matrixFamily v) 0 = E.g v 0 := fun v => by
    rw [importedIteratedJumpAckermannBound]
    ext i
    fin_cases i <;> rfl
  refine ⟨⟨⟨fun v => intMatrixCast ℚ (matrixFamily v), fun v => ?_, fun v w h => ?_, E.z, E.R, E.int⟩,
      matrixFamily, fun _ => rfl, one, fin,
    Finset.univ.sup fun v => matrixHeight (matrixFamily v), fun v => Finset.le_sup (f := fun v => matrixHeight (matrixFamily v))
      (Finset.mem_univ v)⟩, first, rfl, rfl, fun _ _ => rfl⟩
  · rw [intMatrixCast, ← Int.cast_det, one]
    simp
  · simpa only [first] using E.pairwise_first_rows_independent h

structure FourPointHypotheses (a b c : ℕ) (E : LocalModels.Data2 A.M 4) (R₀ R₁ : ℕ) (ν : LocalPointData A) : Prop where
  a_pos : 1 ≤ a
  le : a ≤ b
  add : a + b = c
  wittAdditionPullback : Nat.Coprime a b
  one_le_left_radius : 1 ≤ R₀
  one_le_right_radius : 1 ≤ R₁
  fin : ∀ v, A.isFiniteBasic (E.z v)
  range : E.R = ![R₀, R₀, R₀, R₁]
  importedIteratedJumpAckermannBound : (fun v => E.g v 0) = ![![1, 0], ![-1, 1], ![0, 1], ![(c : ℚ), -(a : ℚ)]]
  off : ∀ ℓ ∈ ν.supp, ¬ (ℓ : ℕ) ∣ a * b * c * (a + c)

namespace FourPointHypotheses
variable {a b c : ℕ} {E : LocalModels.Data2 A.M 4} {R₀ R₁ : ℕ} {ν : LocalPointData A} (h : FourPointHypotheses a b c E R₀ R₁ ν)
include h

theorem degree2 : E.degree2 = 3 * R₀ + R₁ := by
  simp [LocalModels.Data2.degree2, h.range, Fin.sum_univ_four]
  ring
theorem a_ne_zero2 : a ≠ 0 := by have := h.a_pos; omega
theorem b_ne_zero : b ≠ 0 := by have := h.a_pos; have := h.le; omega
theorem c_ne_zero : c ≠ 0 := by have := h.a_pos; have := h.add; omega
theorem coprime_a_c : Nat.Coprime a c := by rw [← h.add]; simpa using h.wittAdditionPullback
theorem coprime_b_c : Nat.Coprime b c := by rw [← h.add]; simpa using h.wittAdditionPullback.symm
theorem fourth_boundedBy : LocalModels.IsIntegerStep (E.z 3) R₁ := by simpa [h.range] using E.int 3
theorem int (v : Fin 3) : LocalModels.IsIntegerStep (E.z v.castSucc) R₀ := by
  have := E.int v.castSucc
  fin_cases v <;> simpa [h.range] using this
theorem primeFactors_disjoint_support {u : ℕ} (hu : u ∣ a * b * c * (a + c)) (hUPos : u ≠ 0) : Disjoint (primeDivisors u) ν.supp :=
  Finset.disjoint_left.2 fun ℓ h₁ h₂ => h.off ℓ h₂ (((mem_primeDivisors hUPos).1 h₁).trans hu)

theorem one_neg_one_off_support : E.IsAdapted (1, -1) := by
  refine ⟨by simp, fun v => ?_⟩
  have : (c : ℚ) + a ≠ 0 := by have := h.a_pos; positivity
  rw [LocalModels.Data2.ratio_scalar_descends, congrFun h.importedIteratedJumpAckermannBound v]
  fin_cases v <;> simp [this]

theorem four_point_height_bound (d : DegreeTheory A) {C : ℝ} (hC : d.DisjointPrimeEvaluationBound C) :
    d.adjustedDegree2 ν (E.product_le_sections (2 * E.degree2)) + Real.log c * ((E.degree2 + ∑ v, (E.z v).mean2) * (R₁ - (E.z 3).mean2)) ≤
      -d.adjustedD ν (E.eval2 (1, -1)) + Real.log c * norm2 (E.z 3).center2 * norm2 (E.eval2 (1, -1)).center2 +
        Real.log 2 * (R₁ * E.degree2) + C * E.degree2 ^ 2 * Real.log (2 * E.degree2) := by
  obtain ⟨E', hg, hz, hR, hu⟩ := exists_integral_data_of_primitive E h.fin ![(1, 0), (-1, 1), (0, 1), (c, -a)]
    (fun v => by
      fin_cases v
      exacts [isCoprime_one_left, isCoprime_one_right, isCoprime_one_right,
        (Nat.isCoprime_iff_coprime.2 h.coprime_a_c.symm).neg_right])
    (fun v => by rw [congrFun h.importedIteratedJumpAckermannBound v]; fin_cases v <;> simp)
  have pt : intPairToRat (1, -1) = (1, -1) := by simp [intPairToRat]
  have hac : a + c ≠ 0 := by have := h.a_pos; omega
  obtain ⟨off, fib⟩ := adapted_eval_eq_of_first_rows_eq hg hz hR h.one_neg_one_off_support
  have degree2 : E'.degree2 = E.degree2 := by rw [LocalModels.Data2.degree2, hR]; rfl
  have u₃ : E'.u 3 (1, -1) = (a + c : ℕ) := by simp [hu, add_comm]
  have star := (hC E' (1, -1) ν (fun v => if v = 3 then primeDivisors (a + c) else ∅) isCoprime_one_left (pt ▸ off)
    (fun v w hvw => by by_cases hWitness : v = 3 <;> simp [hWitness, show v = 3 → w ≠ 3 from fun e e' => hvw (e.trans e'.symm)])
    (fun v => by
      split_ifs
      exacts [h.primeFactors_disjoint_support (dvd_mul_left _ _) hac, Finset.disjoint_empty_left _])).1
  have ln : primeLogWeight (primeDivisors (a + c)) (a + c : ℕ) = Real.log (a + c : ℕ) := by
    simp only [primeLogWeight, ← sum_log_padicVal_eq_log hac, mul_comm]
  have hEmptyZero : ∀ u, primeLogWeight ∅ u = 0 := fun _ => Finset.sum_empty
  have ht₀ : ht (1, -1) = 0 := by simp [ht]
  simp only [pt, fib, degree2, sections_eq_of_first_rows_eq hg hz hR, hz, hR, h.range, Fin.sum_univ_four, Fin.reduceEq, reduceIte, u₃, ln,
    hEmptyZero, ht₀, ← localization_eq_sum_primes hac, Finset.sum_empty, mul_zero, zero_mul, zero_add, add_zero] at star
  have hp : ((1, -1) : ℚ × ℚ) ≠ 0 := h.one_neg_one_off_support.1
  have hGenericFiber : LocalModels.IsIntegerStep (E.eval2 (1, -1)) E.degree2 :=
      E.supportFiltration_eval_of_adapted h.one_neg_one_off_support ▸ E.supportFiltration_eval_boundedBy hp
  have mean : (E.eval2 (1, -1)).mean2 = ∑ v, (E.z v).mean2 :=
      E.supportFiltration_eval_of_adapted h.one_neg_one_off_support ▸ E.supportFiltration_degree_eq_sum hp
  have hAbsBound := (abs_le.1 (abs_valuationPairing_le (Int.natCast_ne_zero.2 hac) (E.eval2 (1, -1)) (E.z 3))).2
  rw [Int.cast_natCast, Nat.abs_cast] at hAbsBound
  have hc : (0 : ℝ) < c := Nat.cast_pos.2 (Nat.pos_of_ne_zero h.c_ne_zero)
  have low : Real.log c ≤ Real.log (a + c : ℕ) := Real.log_le_log hc (by exact_mod_cast Nat.le_add_left c a)
  have high : Real.log (a + c : ℕ) ≤ Real.log 2 + Real.log c := by
    rw [← Real.log_mul two_ne_zero hc.ne']
    refine Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hac) ?_
    exact_mod_cast (by have := h.add; omega : a + c ≤ 2 * c)
  have n₀ := mul_nonneg (normOf_nonneg (E.z 3).center2) (normOf_nonneg (E.eval2 (1, -1)).center2)
  have n₁ := mul_le_mul (norm_truncation_le h.fourth_boundedBy) (norm_truncation_le hGenericFiber) (normOf_nonneg _) R₁.cast_nonneg
  have m₀ : 0 ≤ (E.degree2 + (E.eval2 (1, -1)).mean2) * (R₁ - (E.z 3).mean2) :=
    mul_nonneg (by linarith [(abs_le.1 (abs_degree_le hGenericFiber)).1]) (by linarith [(abs_le.1 (abs_degree_le h.fourth_boundedBy)).2])
  have h₁ := mul_le_mul_of_nonneg_right low m₀
  have h₂ := mul_le_mul_of_nonneg_right high n₀
  have h₃ := mul_le_mul_of_nonneg_left n₁ (Real.log_nonneg one_le_two)
  rw [← mean]
  simp only [cons_val] at star
  rw [degree2] at star
  linarith

end FourPointHypotheses
end FourPointHeights
end AuxiliaryTheory
