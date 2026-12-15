import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import EffectiveRoth.Basic
import RationalAbc.WeightedPoint.Vanishing

/-!
# Value-encoding and logarithmic height bounds for binary forms

Reading edition of Alpöge–Anonymous–Claude, project 11, P.M79108
(together with the supporting value-encoding definitions from P.M97282 and P.M05058).

To study a binary form `Φ(x, y)` via three-coordinate prime selection, we encode
`z = (x, y, Φ(x, y))` so that `X₂ - Φ(X₀, X₁)` vanishes at `z`. Elementary
logarithmic height estimates and coefficient bounds control `Φ`'s norm, its
total degree under weighted homogeneity, and its axis evaluations `Φ(0, y)` and
`Φ(x, 0)`. Combining these with a nonvanishing witness yields the weighted
Liouville-type lower bound `weighted_form_lower_bound`.
-/

open MvPolynomial
open RationalAbcReading
open RationalAbcReading.Certificates
open RationalAbcReading.WeightedCount.Support
open RationalAbcReading.WeightedPoint

noncomputable section

namespace EffectiveRothReading.ValueBounds

-- Project 11 · P.M97282 · lines 9, 15, 17
/-- Weight vector `![a, b]` on two variables. -/
def weightVec (a b : ℕ) : Fin 2 → ℕ := ![a, b]

/-- Weighted maximum coordinate norm `max (|x|^(1/a)) (|y|^(1/b))`. -/
def weightedMaxCoord (a b : ℕ) (x y : ℤ) : ℝ :=
  max (|(x : ℝ)| ^ ((1 : ℝ) / a)) (|(y : ℝ)| ^ ((1 : ℝ) / b))

/-- Weighted exponent slack `√(δ(a + b))`. -/
def weightedSlack (a b δ : ℕ) : ℝ := Real.sqrt (δ * (a + b))

-- Project 11 · P.M97282 · lines 19–26
/-- Admissible weighted-homogeneous binary form of weight `(a, b)` and weighted degree `δ`. -/
structure IsWeightedSquarefreeForm (a b δ : ℕ) (Φ : MvPolynomial (Fin 2) ℤ) : Prop where
  pos : 0 < a
  le : a ≤ b
  coprime : Nat.Coprime a b
  degree_gt : a + b < δ
  iso : IsWeightedHomogeneous (weightVec a b) Φ δ
  squarefree : Squarefree (MvPolynomial.map (Int.castRingHom ℚ) Φ)
  no_coord_dvd : (a = 1 ∧ b = 1) ∨
    (¬ (X 0 : MvPolynomial (Fin 2) ℤ) ∣ Φ ∧ ¬ (X 1 : MvPolynomial (Fin 2) ℤ) ∣ Φ)

-- Project 11 · P.M97282 · lines 28–30
/-- Lower bound on `|Φ(x, y)|` in terms of `weightedMaxCoord a b x y`. -/
def WeightedFormLowerBound (a b δ : ℕ) (β C₀ C₁ : ℝ) (Φ : MvPolynomial (Fin 2) ℤ) : Prop :=
  ∀ x y : ℤ, evalForm Φ x y ≠ 0 →
    C₀ + C₁ * Real.log (formNorm Φ) ≤ Real.log (weightedMaxCoord a b x y) →
    weightedMaxCoord a b x y ^ ((δ : ℝ) - weightedSlack a b δ - β) < |(evalForm Φ x y : ℝ)|

-- Project 11 · P.M05058 · lines 23–28
/-- The three-variable relation `X₂ - Φ(X₀, X₁)` encoding the form value in the third coordinate. -/
def valueRelation (Φ : MvPolynomial (Fin 2) ℤ) : Unit → MvPolynomial (Fin 3) ℤ :=
  fun _ => X 2 - rename (Fin.castSucc : Fin 2 → Fin 3) Φ

/-- Linear factor `σ · Xᵢ` used in the weighted single-stage argument. -/
def signedCoordFactor (i : Fin 2) (σ : ℤ) : ℕ → Unit → MvPolynomial (Fin 3) ℤ :=
  fun _ _ => C σ * X (Fin.castSucc i)

/-- Three-coordinate integer point `![x, y, Φ(x, y)]`. -/
def encodedPoint (Φ : MvPolynomial (Fin 2) ℤ) (x y : ℤ) : Fin 3 → ℤ :=
  ![x, y, evalForm Φ x y]

-- Project 11 · P.M05058 · lines 30–45
/-- Existence of a polynomial in the one-stage null filtration not vanishing at `encodedPoint Φ x y`. -/
def WeightedNonvanishingAtPrime (p : ℕ) [Fact p.Prime] (k K : ℕ) (Φ : MvPolynomial (Fin 2) ℤ)
    (i : Fin 2) (σ x y : ℤ) (τ : Fin 3 → ℝ) (γ : ℝ) : Prop :=
  ∃ F ∈ nullFiltration p (PrimeFieldClosure p) 2 k
      (fun j => aeval (wittVariables p (fun _ : Fin 3 => 2) (PrimeFieldClosure p)) (valueRelation Φ j))
      τ (fun _ => γ)
      (fun j f => liftForm p _ _ (MvPolynomial.map (Int.castRingHom _) (signedCoordFactor i σ j f)) ^ K) 1,
    evalWitt (PrimeFieldClosure p) (fun _ : Fin 3 => 2)
      (integerWittPoint p (PrimeFieldClosure p) (encodedPoint Φ x y)) F ≠ 0

/-- Nonvanishing witness hypothesis for weighted-homogeneous binary forms. -/
def WeightedNonvanishingWitness (a b δ k K : ℕ) (e μ : ℝ) : Prop :=
  ∀ Φ : MvPolynomial (Fin 2) ℤ, IsWeightedSquarefreeForm a b δ Φ →
    ∃ D : ℤ, D ≠ 0 ∧ integerLogHeight D ≤ k * (1 + Real.log (formNorm Φ)) ∧
      ∀ (i : Fin 2) (σ x y : ℤ), (σ = 1 ∨ σ = -1) → x ≠ 0 → y ≠ 0 → evalForm Φ x y ≠ 0 →
      ∀ (p : ℕ) (_ : Fact p.Prime), k < p → ¬ (p : ℤ) ∣ x * y * evalForm Φ x y * D →
      ∀ (s : ℝ) (τ : Fin 3 → ℝ), 0 ≤ s → 0 ≤ τ 0 → τ 0 ≤ a * s → 0 ≤ τ 1 → τ 1 ≤ b * s →
        0 ≤ τ 2 → τ 2 ≤ δ * s →
        WeightedNonvanishingAtPrime p k K Φ i σ x y τ
          (s * ((weightVec a b i : ℝ) * K + e) - (s * δ - τ 2) * μ)

/-- Parameter inequalities for the weighted-homogeneous contradiction. -/
def WeightedGoodParams (a b δ n k K : ℕ) (e μ : ℝ) : Prop :=
  3 ≤ k ∧ δ ≤ k ∧ K ≤ k ∧ 0 < μ ∧ (δ : ℝ) * μ ≤ a * K + e ∧
    e + 4 * ((max δ b : ℕ) : ℝ) / k ≤ μ * (weightedSlack a b δ + 1 / ((n : ℝ) + 1))

-- Project 11 · P.M05058 · lines 51–54
/-- Target weighted-homogeneous lower bound from `WeightedNonvanishingWitness` and `PrimeSelection`. -/
def WeightedFormBoundFromWitness : Prop :=
  ∀ (a b δ n k K J₀ Q : ℕ) (e μ : ℝ), 0 < a → a ≤ b → a + b < δ →
    WeightedGoodParams a b δ n k K e μ → WeightedNonvanishingWitness a b δ k K e μ →
    PrimeSelection terminalVanishing (Fin 3) Unit Unit 2 1 k J₀ Q →
    ∀ Φ : MvPolynomial (Fin 2) ℤ, IsWeightedSquarefreeForm a b δ Φ →
      WeightedFormLowerBound a b δ (1 / ((n : ℝ) + 1)) (J₀ + 1) (Q + 1) Φ

section LogHeightAndCoefficients

-- Project 11 · P.M79108 · lines 13–25
theorem integerLogHeight_mul_le (u v : ℤ) :
    integerLogHeight (u * v) ≤ integerLogHeight u + integerLogHeight v := by
  unfold integerLogHeight
  rw [← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (by positivity)
  push_cast
  rw [abs_mul]
  have h1 : (1 : ℝ) ≤ max 1 |(u : ℝ)| := le_max_left _ _
  have h2 : (1 : ℝ) ≤ max 1 |(v : ℝ)| := le_max_left _ _
  have h3 : |(u : ℝ)| ≤ max 1 |(u : ℝ)| := le_max_right _ _
  have h4 : |(v : ℝ)| ≤ max 1 |(v : ℝ)| := le_max_right _ _
  apply max_le
  · nlinarith
  · exact mul_le_mul h3 h4 (abs_nonneg _) (by linarith)

-- Project 11 · P.M79108 · lines 27–31
theorem integerLogHeight_eq_log_abs {c : ℤ} (h : c ≠ 0) :
    integerLogHeight c = Real.log |(c : ℝ)| := by
  unfold integerLogHeight
  rw [max_eq_right]
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs h

-- Project 11 · P.M79108 · lines 33–35
theorem integerLogHeight_eq_zero_of_abs_le_one {c : ℤ} (h : |c| ≤ 1) :
    integerLogHeight c = 0 := by
  unfold integerLogHeight
  rw [max_eq_left (by rw [← Int.cast_abs]; exact_mod_cast h), Real.log_one]

-- Project 11 · P.M79108 · lines 37–39
theorem integerLogHeight_le_log {c : ℤ} {R : ℝ} (h1 : 1 ≤ R) (h : |(c : ℝ)| ≤ R) :
    integerLogHeight c ≤ Real.log R :=
  Real.log_le_log (by positivity) (max_le h1 h)

-- Project 11 · P.M79108 · lines 41–44
theorem integerLogHeight_le_mul_log {c : ℤ} {X : ℝ} {e : ℕ} (hX : 1 ≤ X) (h : |(c : ℝ)| ≤ X ^ e) :
    integerLogHeight c ≤ e * Real.log X := by
  rw [← Real.log_pow]
  exact integerLogHeight_le_log (one_le_pow₀ hX) h

-- Project 11 · P.M79108 · lines 46–47
theorem formNorm_nonneg (Φ : MvPolynomial (Fin 2) ℤ) : 0 ≤ formNorm Φ :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

-- Project 11 · P.M79108 · lines 49–57
theorem abs_coeff_le_formNorm (Φ : MvPolynomial (Fin 2) ℤ) (d : Fin 2 →₀ ℕ) :
    |(Φ.coeff d : ℝ)| ≤ formNorm Φ := by
  by_cases hd : d ∈ Φ.support
  · exact Finset.single_le_sum (f := fun m => |(Φ.coeff m : ℝ)|) (fun _ _ => abs_nonneg _) hd
  · have h0 : Φ.coeff d = 0 := by
      by_contra h
      exact hd (MvPolynomial.mem_support_iff.2 h)
    rw [h0, Int.cast_zero, abs_zero]
    exact formNorm_nonneg Φ

-- Project 11 · P.M79108 · lines 59–68
theorem abs_coeff_rename_le_formNorm (Φ : MvPolynomial (Fin 2) ℤ) (d : Fin 3 →₀ ℕ) :
    |((rename (Fin.castSucc : Fin 2 → Fin 3) Φ).coeff d : ℝ)| ≤ formNorm Φ := by
  by_cases h : ∃ u : Fin 2 →₀ ℕ, u.mapDomain Fin.castSucc = d
  · obtain ⟨u, rfl⟩ := h
    rw [MvPolynomial.coeff_rename_mapDomain _ (Fin.castSucc_injective 2)]
    exact abs_coeff_le_formNorm Φ u
  · push Not at h
    rw [MvPolynomial.coeff_rename_eq_zero _ _ _ (fun u hu => absurd hu (h u)), Int.cast_zero, abs_zero]
    exact formNorm_nonneg Φ

-- Project 11 · P.M79108 · lines 70–79
theorem coeff_rename_single_two_eq_zero (Φ : MvPolynomial (Fin 2) ℤ) :
    (rename (Fin.castSucc : Fin 2 → Fin 3) Φ).coeff (Finsupp.single 2 1) = 0 := by
  apply MvPolynomial.coeff_rename_eq_zero
  intro u hu
  have h2 : (2 : Fin 3) ∉ Set.range (Fin.castSucc : Fin 2 → Fin 3) := by
    rintro ⟨j, hj⟩
    fin_cases j <;> exact absurd hj (by decide)
  have := congrArg (fun f : Fin 3 →₀ ℕ => f 2) hu
  simp only [Finsupp.mapDomain_of_notMem_range _ _ h2, Finsupp.single_eq_same] at this
  exact absurd this (by decide)

-- Project 11 · P.M79108 · lines 81–90
theorem abs_coeff_valueRelation_le_formNorm (Φ : MvPolynomial (Fin 2) ℤ) (hL : 1 ≤ formNorm Φ)
    (d : Fin 3 →₀ ℕ) (j : Unit) :
    |((valueRelation Φ j).coeff d : ℝ)| ≤ formNorm Φ := by
  simp only [valueRelation, MvPolynomial.coeff_sub, MvPolynomial.coeff_X]
  split_ifs with h
  · subst h
    rw [coeff_rename_single_two_eq_zero, sub_zero, Int.cast_one, abs_one]
    exact hL
  · rw [zero_sub, Int.cast_neg, abs_neg]
    exact abs_coeff_rename_le_formNorm Φ d

end LogHeightAndCoefficients

section WeightedHomogeneousBounds

-- Project 11 · P.M79108 · lines 92–97
theorem weightedDegree_eq_of_coeff_ne_zero {a b δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ}
    (h : IsWeightedHomogeneous (weightVec a b) Φ δ) {d : Fin 2 →₀ ℕ} (hd : Φ.coeff d ≠ 0) :
    d 0 * a + d 1 * b = δ := by
  have hw := h hd
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at hw
  simpa [Fin.sum_univ_two, weightVec] using hw

-- Project 11 · P.M79108 · lines 99–107
theorem totalDegree_le_of_isWeightedHomogeneous {a b δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ}
    (ha : 0 < a) (hb : 0 < b) (h : IsWeightedHomogeneous (weightVec a b) Φ δ) :
    Φ.totalDegree ≤ δ := by
  unfold MvPolynomial.totalDegree
  apply Finset.sup_le
  intro d hd
  have hw := weightedDegree_eq_of_coeff_ne_zero h (MvPolynomial.mem_support_iff.1 hd)
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
  nlinarith

-- Project 11 · P.M79108 · lines 109–116
theorem totalDegree_valueRelation_le {a b δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ}
    (ha : 0 < a) (hb : 0 < b) (hδ : 1 ≤ δ) (h : IsWeightedHomogeneous (weightVec a b) Φ δ)
    (j : Unit) :
    (valueRelation Φ j).totalDegree ≤ δ := by
  unfold valueRelation
  refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
  · rw [totalDegree_X]
    exact hδ
  · exact (totalDegree_rename_le _ _).trans (totalDegree_le_of_isWeightedHomogeneous ha hb h)

-- Project 11 · P.M79108 · lines 118–142
theorem pow_dvd_evalForm_zero_left {a b δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ} (hb : 0 < b)
    (h : IsWeightedHomogeneous (weightVec a b) Φ δ) (y : ℤ) (hm : evalForm Φ 0 y ≠ 0) :
    ∃ j : ℕ, j * b = δ ∧ y ^ j ∣ evalForm Φ 0 y := by
  have he : evalForm Φ 0 y = ∑ d ∈ Φ.support, Φ.coeff d * (0 ^ d 0 * y ^ d 1) := by
    rw [evalForm, MvPolynomial.eval_eq']
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Fin.prod_univ_two]
    rfl
  rw [he] at hm ⊢
  obtain ⟨d, hd, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  have hd0 : d 0 = 0 := by
    by_contra h0
    rw [zero_pow h0, zero_mul, mul_zero] at hterm
    exact hterm rfl
  have hw := weightedDegree_eq_of_coeff_ne_zero h (MvPolynomial.mem_support_iff.1 hd)
  rw [hd0, zero_mul, zero_add] at hw
  refine ⟨d 1, hw, Finset.dvd_sum fun d' hd' => ?_⟩
  have hw' := weightedDegree_eq_of_coeff_ne_zero h (MvPolynomial.mem_support_iff.1 hd')
  by_cases h0 : d' 0 = 0
  · rw [h0, zero_mul, zero_add] at hw'
    have h1 : d' 1 = d 1 := Nat.eq_of_mul_eq_mul_right hb (hw'.trans hw.symm)
    rw [h0, h1, pow_zero, one_mul]
    exact dvd_mul_left _ _
  · rw [zero_pow h0, zero_mul, mul_zero]
    exact dvd_zero _

-- Project 11 · P.M79108 · lines 144–168
theorem pow_dvd_evalForm_zero_right {a b δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ} (ha : 0 < a)
    (h : IsWeightedHomogeneous (weightVec a b) Φ δ) (x : ℤ) (hm : evalForm Φ x 0 ≠ 0) :
    ∃ j : ℕ, j * a = δ ∧ x ^ j ∣ evalForm Φ x 0 := by
  have he : evalForm Φ x 0 = ∑ d ∈ Φ.support, Φ.coeff d * (x ^ d 0 * 0 ^ d 1) := by
    rw [evalForm, MvPolynomial.eval_eq']
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Fin.prod_univ_two]
    rfl
  rw [he] at hm ⊢
  obtain ⟨d, hd, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  have hd1 : d 1 = 0 := by
    by_contra h0
    rw [zero_pow h0, mul_zero, mul_zero] at hterm
    exact hterm rfl
  have hw := weightedDegree_eq_of_coeff_ne_zero h (MvPolynomial.mem_support_iff.1 hd)
  rw [hd1, zero_mul, add_zero] at hw
  refine ⟨d 0, hw, Finset.dvd_sum fun d' hd' => ?_⟩
  have hw' := weightedDegree_eq_of_coeff_ne_zero h (MvPolynomial.mem_support_iff.1 hd')
  by_cases h0 : d' 1 = 0
  · rw [h0, zero_mul, add_zero] at hw'
    have h1 : d' 0 = d 0 := Nat.eq_of_mul_eq_mul_right ha (hw'.trans hw.symm)
    rw [h0, h1, pow_zero, mul_one]
    exact dvd_mul_left _ _
  · rw [zero_pow h0, mul_zero, mul_zero]
    exact dvd_zero _

-- Project 11 · P.M79108 · lines 170–186
theorem weightedMaxCoord_nonneg (a b : ℕ) (x y : ℤ) : 0 ≤ weightedMaxCoord a b x y :=
  le_max_of_le_left (Real.rpow_nonneg (abs_nonneg _) _)

theorem abs_fst_le_weightedMaxCoord_pow {a : ℕ} (b : ℕ) (ha : 0 < a) (x y : ℤ) :
    |(x : ℝ)| ≤ weightedMaxCoord a b x y ^ a := by
  calc |(x : ℝ)| = (|(x : ℝ)| ^ ((1 : ℝ) / a)) ^ a := by
        rw [one_div, Real.rpow_inv_natCast_pow (abs_nonneg _) ha.ne']
    _ ≤ weightedMaxCoord a b x y ^ a := by
        gcongr
        exact le_max_left _ _

theorem abs_snd_le_weightedMaxCoord_pow (a : ℕ) {b : ℕ} (hb : 0 < b) (x y : ℤ) :
    |(y : ℝ)| ≤ weightedMaxCoord a b x y ^ b := by
  calc |(y : ℝ)| = (|(y : ℝ)| ^ ((1 : ℝ) / b)) ^ b := by
        rw [one_div, Real.rpow_inv_natCast_pow (abs_nonneg _) hb.ne']
    _ ≤ weightedMaxCoord a b x y ^ b := by
        gcongr
        exact le_max_right _ _

-- Project 11 · P.M79108 · lines 188–205
theorem weightedMaxCoord_pow_le_abs_evalForm_zero_left {a b δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ}
    (ha : 0 < a) (hb : 0 < b) (h : IsWeightedHomogeneous (weightVec a b) Φ δ)
    {y : ℤ} (hm : evalForm Φ 0 y ≠ 0) :
    weightedMaxCoord a b 0 y ^ (δ : ℝ) ≤ |(evalForm Φ 0 y : ℝ)| := by
  obtain ⟨j, hj, hdvd⟩ := pow_dvd_evalForm_zero_left hb h y hm
  have hX : weightedMaxCoord a b 0 y = |(y : ℝ)| ^ ((1 : ℝ) / b) := by
    unfold weightedMaxCoord
    rw [Int.cast_zero, abs_zero, Real.zero_rpow (one_div_ne_zero (Nat.cast_ne_zero.2 ha.ne'))]
    exact max_eq_right (Real.rpow_nonneg (abs_nonneg _) _)
  have hle : |y ^ j| ≤ |evalForm Φ 0 y| := Int.le_of_dvd (abs_pos.2 hm) ((abs_dvd_abs _ _).2 hdvd)
  have hb' : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hb.ne'
  have hdeg : (1 : ℝ) / b * (δ : ℝ) = j := by
    rw [← hj]
    push_cast
    field_simp
  rw [hX, ← Real.rpow_mul (abs_nonneg _), hdeg, Real.rpow_natCast]
  have h2 : ((|y ^ j| : ℤ) : ℝ) ≤ ((|evalForm Φ 0 y| : ℤ) : ℝ) := by exact_mod_cast hle
  push_cast at h2
  rwa [abs_pow] at h2

-- Project 11 · P.M79108 · lines 207–225
theorem weightedMaxCoord_pow_le_abs_evalForm_zero_right {a b δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ}
    (ha : 0 < a) (hb : 0 < b) (h : IsWeightedHomogeneous (weightVec a b) Φ δ)
    {x : ℤ} (hm : evalForm Φ x 0 ≠ 0) :
    weightedMaxCoord a b x 0 ^ (δ : ℝ) ≤ |(evalForm Φ x 0 : ℝ)| := by
  obtain ⟨j, hj, hdvd⟩ := pow_dvd_evalForm_zero_right ha h x hm
  have hX : weightedMaxCoord a b x 0 = |(x : ℝ)| ^ ((1 : ℝ) / a) := by
    unfold weightedMaxCoord
    rw [Int.cast_zero, abs_zero, Real.zero_rpow (one_div_ne_zero (Nat.cast_ne_zero.2 hb.ne'))]
    exact max_eq_left (Real.rpow_nonneg (abs_nonneg _) _)
  have hle : |x ^ j| ≤ |evalForm Φ x 0| := Int.le_of_dvd (abs_pos.2 hm) ((abs_dvd_abs _ _).2 hdvd)
  have ha' : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.2 ha.ne'
  have hdeg : (1 : ℝ) / a * (δ : ℝ) = j := by
    rw [← hj]
    push_cast
    field_simp
  rw [hX, ← Real.rpow_mul (abs_nonneg _), hdeg, Real.rpow_natCast]
  have h2 : ((|x ^ j| : ℤ) : ℝ) ≤ ((|evalForm Φ x 0| : ℤ) : ℝ) := by exact_mod_cast hle
  push_cast at h2
  rwa [abs_pow] at h2

end WeightedHomogeneousBounds

-- Project 11 · P.M79108 · lines 227–406
/-- Contradiction at a selected prime when `x ≠ 0`, `y ≠ 0`, and `|Φ(x, y)|` violates
the weighted-homogeneous lower bound. -/
theorem weighted_prime_contradiction {a b δ k K J₀ Q : ℕ} {e μ β : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hdeg : a + b < δ) (hδk : δ ≤ k) (hKk : K ≤ k)
    (hμ : 0 < μ) (hβ : 0 < β) (hδμ : (δ : ℝ) * μ ≤ a * K + e)
    (hsl : e + 4 * ((max δ b : ℕ) : ℝ) / k ≤ μ * (weightedSlack a b δ + β))
    (hN : WeightedNonvanishingWitness a b δ k K e μ)
    (hC : PrimeSelection terminalVanishing (Fin 3) Unit Unit 2 1 k J₀ Q)
    {Φ : MvPolynomial (Fin 2) ℤ} (hΦ : IsWeightedSquarefreeForm a b δ Φ)
    {x y : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) (hm : evalForm Φ x y ≠ 0)
    (hL : 1 ≤ formNorm Φ) (hJ₀ : (J₀ : ℝ) + 1 ≤ Real.log (weightedMaxCoord a b x y))
    (hQ : (Q : ℝ) * Real.log (formNorm Φ) ≤ Real.log (weightedMaxCoord a b x y))
    (hlogL : 1 + Real.log (formNorm Φ) ≤ Real.log (weightedMaxCoord a b x y))
    (i : Fin 2) (hai : a ≤ weightVec a b i) (hib : weightVec a b i ≤ b)
    (hcoord : |((![x, y] i : ℤ) : ℝ)| = weightedMaxCoord a b x y ^ (weightVec a b i))
    (hval : |(evalForm Φ x y : ℝ)| ≤ weightedMaxCoord a b x y ^ ((δ : ℝ) - weightedSlack a b δ - β)) :
    False := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  obtain ⟨X, hXeq⟩ : ∃ X, X = weightedMaxCoord a b x y := ⟨_, rfl⟩
  have hxa : |(x : ℝ)| ≤ X ^ a := hXeq ▸ abs_fst_le_weightedMaxCoord_pow b ha x y
  have hyb : |(y : ℝ)| ≤ X ^ b := hXeq ▸ abs_snd_le_weightedMaxCoord_pow a hb x y
  have hXnonneg : 0 ≤ X := hXeq ▸ weightedMaxCoord_nonneg a b x y
  rw [← hXeq] at hJ₀ hQ hlogL hcoord hval
  obtain ⟨lX, hlX⟩ : ∃ lX, lX = Real.log X := ⟨_, rfl⟩
  rw [← hlX] at hJ₀ hQ hlogL
  have hJ₀0 : (0 : ℝ) ≤ J₀ := Nat.cast_nonneg _
  have hlX1 : 1 ≤ lX := by linarith
  have hlX0 : 0 ≤ lX := by linarith
  have hXpos : 0 < X := by
    rcases hXnonneg.lt_or_eq with h0 | h0
    · exact h0
    · rw [← h0, Real.log_zero] at hlX
      linarith
  have hX1 : 1 ≤ X := by
    by_contra hc
    push Not at hc
    have := Real.log_nonpos hXpos.le hc.le
    linarith
  have hlogL0 : 0 ≤ Real.log (formNorm Φ) := Real.log_nonneg hL
  have hxHeight : integerLogHeight x ≤ a * lX := hlX ▸ integerLogHeight_le_mul_log hX1 hxa
  have hyHeight : integerLogHeight y ≤ b * lX := hlX ▸ integerLogHeight_le_mul_log hX1 hyb
  have hmpos : 0 < |(evalForm Φ x y : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 hm)
  have hslack0 : 0 ≤ weightedSlack a b δ := Real.sqrt_nonneg _
  have hvalδ : |(evalForm Φ x y : ℝ)| ≤ X ^ δ := by
    rw [← Real.rpow_natCast]
    exact hval.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith))
  have hΦHeight : integerLogHeight (evalForm Φ x y) ≤ δ * lX :=
    hlX ▸ integerLogHeight_le_mul_log hX1 hvalδ
  have hΦSharp : integerLogHeight (evalForm Φ x y) ≤ ((δ : ℝ) - weightedSlack a b δ - β) * lX := by
    rw [integerLogHeight_eq_log_abs hm, hlX, ← Real.log_rpow hXpos]
    exact Real.log_le_log hmpos hval
  obtain ⟨B, hBeq⟩ : ∃ B : ℝ, B = ((max δ b : ℕ) : ℝ) := ⟨_, rfl⟩
  rw [← hBeq] at hsl
  have hδB : (δ : ℝ) ≤ B := by rw [hBeq]; exact_mod_cast le_max_left δ b
  have hbB : (b : ℝ) ≤ B := by rw [hBeq]; exact_mod_cast le_max_right δ b
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  have h3δ : (3 : ℝ) ≤ δ := by exact_mod_cast (show 3 ≤ δ by omega)
  obtain ⟨J, hJeq⟩ : ∃ J : ℝ, J = 4 * B * lX := ⟨_, rfl⟩
  have hB0 : 0 < B := by linarith
  have hJpos : 0 < J := by rw [hJeq]; exact mul_pos (mul_pos (by norm_num) hB0) (by linarith)
  have hJne : J ≠ 0 := hJpos.ne'
  have h3lXJ : 3 * lX ≤ J := by
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ 4 * B - 3) hlX0
    rw [hJeq]
    linarith
  obtain ⟨s, hseq⟩ : ∃ s : ℝ, s = lX / J := ⟨_, rfl⟩
  obtain ⟨τ, hτeq⟩ : ∃ τ : Fin 3 → ℝ, τ = fun l => integerLogHeight (encodedPoint Φ x y l) / J := ⟨_, rfl⟩
  obtain ⟨γ, hγeq⟩ : ∃ γ : ℝ, γ = s * ((weightVec a b i : ℝ) * K + e) - (s * δ - τ 2) * μ := ⟨_, rfl⟩
  have hsJ : s * J = lX := by rw [hseq, div_mul_cancel₀ _ hJne]
  have hτJ : ∀ l, τ l * J = integerLogHeight (encodedPoint Φ x y l) := fun l => by
    rw [hτeq, div_mul_cancel₀ _ hJne]
  have hz0 : encodedPoint Φ x y 0 = x := rfl
  have hz1 : encodedPoint Φ x y 1 = y := rfl
  have hz2 : encodedPoint Φ x y 2 = evalForm Φ x y := rfl
  have hzb : ∀ l, integerLogHeight (encodedPoint Φ x y l) ≤ B * lX := by
    intro l
    fin_cases l
    · exact hxHeight.trans (mul_le_mul_of_nonneg_right (hab'.trans hbB) hlX0)
    · exact hyHeight.trans (mul_le_mul_of_nonneg_right hbB hlX0)
    · exact hΦHeight.trans (mul_le_mul_of_nonneg_right hδB hlX0)
  have hτ0 : ∀ l, 0 ≤ τ l := fun l => by
    rw [hτeq]
    exact div_nonneg (Real.log_nonneg (le_max_left _ _)) hJpos.le
  obtain ⟨D, hD0, hDHeight, hWitness⟩ := hN Φ hΦ
  have hci : (![x, y] i : ℤ) ≠ 0 := by fin_cases i <;> assumption
  obtain ⟨σ, hσ, hσeq⟩ : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ σ * (![x, y] i : ℤ) = |(![x, y] i : ℤ)| := by
    rcases lt_or_gt_of_ne hci with h | h
    · exact ⟨-1, Or.inr rfl, by rw [abs_of_neg h]; ring⟩
    · exact ⟨1, Or.inl rfl, by rw [abs_of_pos h]; ring⟩
  have hzi : encodedPoint Φ x y (Fin.castSucc i) = ![x, y] i := by fin_cases i <;> rfl
  have hfacEval : ∀ j f, eval (encodedPoint Φ x y) (signedCoordFactor i σ j f) = |(![x, y] i : ℤ)| := by
    intro j f
    simp only [signedCoordFactor, eval_mul, eval_C, eval_X]
    rw [hzi, hσeq]
  have hfacHeight : integerLogHeight |(![x, y] i : ℤ)| = (weightVec a b i : ℝ) * lX := by
    rw [integerLogHeight_eq_log_abs (abs_ne_zero.2 hci), Int.cast_abs, abs_abs, hcoord,
      Real.log_pow, hlX]
  have hwB : ((weightVec a b i : ℕ) : ℝ) ≤ B :=
    (by exact_mod_cast hib : ((weightVec a b i : ℕ) : ℝ) ≤ b).trans hbB
  have hwa : (a : ℝ) ≤ ((weightVec a b i : ℕ) : ℝ) := by exact_mod_cast hai
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have hγ0 : 0 ≤ γ := by
    have hs0 : 0 ≤ s := by rw [hseq]; exact div_nonneg hlX0 hJpos.le
    have h1 : (a : ℝ) * K ≤ (weightVec a b i : ℝ) * K := mul_le_mul_of_nonneg_right hwa hK0
    have h2 : 0 ≤ s * ((a : ℝ) * K + e - δ * μ) := mul_nonneg hs0 (by linarith)
    have h3 : 0 ≤ τ 2 * μ := mul_nonneg (hτ0 2) hμ.le
    have h4 : s * ((a : ℝ) * K) ≤ s * ((weightVec a b i : ℝ) * K) := mul_le_mul_of_nonneg_left h1 hs0
    have hdecomp : s * ((weightVec a b i : ℝ) * K + e) - (s * δ - τ 2) * μ =
        s * ((a : ℝ) * K + e - δ * μ) +
          (s * ((weightVec a b i : ℝ) * K) - s * ((a : ℝ) * K)) + τ 2 * μ := by ring
    rw [hγeq, hdecomp]
    exact add_nonneg (add_nonneg h2 (sub_nonneg.2 h4)) h3
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hγSlack : γ + 1 / (k : ℝ) ≤ (K : ℝ) * ((weightVec a b i : ℝ) * lX / J) := by
    have e1 : (γ + 1 / (k : ℝ)) * J = lX * ((weightVec a b i : ℝ) * K + e) -
        (lX * δ - integerLogHeight (evalForm Φ x y)) * μ + J / k := by
      have h := hτJ 2
      rw [hz2] at h
      rw [hγeq, ← hsJ, ← h]
      ring
    have e2 : ((K : ℝ) * ((weightVec a b i : ℝ) * lX / J)) * J = K * (weightVec a b i : ℝ) * lX := by
      rw [mul_assoc, div_mul_cancel₀ _ hJne]
      ring
    have g1 : lX * (e + 4 * B / k) ≤ lX * (μ * (weightedSlack a b δ + β)) :=
      mul_le_mul_of_nonneg_left hsl hlX0
    have g2 : integerLogHeight (evalForm Φ x y) * μ ≤
        ((δ : ℝ) - weightedSlack a b δ - β) * lX * μ :=
      mul_le_mul_of_nonneg_right hΦSharp hμ.le
    have hJk : J / k = lX * (4 * B / k) := by rw [hJeq]; ring
    refine le_of_mul_le_mul_right ?_ hJpos
    rw [e1, e2, hJk]
    linarith
  have hM0 : x * y * evalForm Φ x y * D ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hx hy) hm) hD0
  have hMHeight : integerLogHeight (x * y * evalForm Φ x y * D) ≤ k * J := by
    have h1 := integerLogHeight_mul_le (x * y * evalForm Φ x y) D
    have h2 := integerLogHeight_mul_le (x * y) (evalForm Φ x y)
    have h3 := integerLogHeight_mul_le x y
    have h4 : (k : ℝ) * (1 + Real.log (formNorm Φ)) ≤ k * lX :=
      mul_le_mul_of_nonneg_left hlogL hkpos.le
    have h5 : ((a : ℝ) + b + δ) ≤ 2 * k := by exact_mod_cast (show a + b + δ ≤ 2 * k by omega)
    have h6 : ((a : ℝ) + b + δ) * lX ≤ 2 * k * lX := mul_le_mul_of_nonneg_right h5 hlX0
    have h7 : (k : ℝ) * (3 * lX) ≤ k * J := mul_le_mul_of_nonneg_left h3lXJ hkpos.le
    linarith
  obtain ⟨p, hp, hpDvd, hkp, hF⟩ := hC J (encodedPoint Φ x y) (valueRelation Φ)
    (signedCoordFactor i σ) (fun _ _ => K) τ (fun _ => γ)
    (x * y * evalForm Φ x y * D) (by linarith)
    (fun l => ⟨(hτJ l).ge, by
      rw [hτeq, div_le_iff₀ hJpos]
      have := hzb l
      rw [hJeq]
      linarith⟩)
    (fun j => ⟨⟨(totalDegree_valueRelation_le ha hb (by omega) hΦ.iso j).trans hδk, fun d => by
      have h1 := integerLogHeight_le_log hL (abs_coeff_valueRelation_le_formNorm Φ hL d j)
      have h2 : (Q : ℝ) * integerLogHeight ((valueRelation Φ j).coeff d) ≤ Q * Real.log (formNorm Φ) :=
        mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      linarith⟩, by
      simp only [valueRelation, map_sub, eval_X, eval_rename]
      have hcomp : (encodedPoint Φ x y ∘ Fin.castSucc : Fin 2 → ℤ) = ![x, y] := by
        funext j
        fin_cases j <;> rfl
      rw [hcomp]
      exact sub_self _⟩)
    (fun j _ => ⟨fun f => ⟨⟨by
        simp only [signedCoordFactor]
        refine (totalDegree_mul _ _).trans ?_
        rw [totalDegree_C, totalDegree_X]
        omega, fun d => by
        have h : |(signedCoordFactor i σ j f).coeff d| ≤ 1 := by
          simp only [signedCoordFactor, coeff_C_mul, coeff_X]
          rcases hσ with rfl | rfl <;> split_ifs <;> simp
        rw [integerLogHeight_eq_zero_of_abs_le_one h, mul_zero]
        exact hJpos.le⟩, hKk, by
        rw [hfacEval]
        exact abs_pos.2 hci, by
        rw [hfacEval, hfacHeight, hJeq]
        have := mul_le_mul_of_nonneg_right hwB hlX0
        linarith⟩,
      fun f f' h => absurd (Subsingleton.elim f f') h, hγ0, by
        rw [Fintype.sum_unique, hfacEval, hfacHeight]
        exact hγSlack⟩)
    hM0 hMHeight
  have hs0 : 0 ≤ s := by rw [hseq]; exact div_nonneg hlX0 hJpos.le
  have hτbound : ∀ l, ∀ c : ℕ, integerLogHeight (encodedPoint Φ x y l) ≤ c * lX → τ l ≤ c * s :=
    fun l c h => by
      rw [hτeq, hseq, ← mul_div_assoc]
      exact (div_le_div_iff_of_pos_right hJpos).2 h
  obtain ⟨F, hFmem, hFne⟩ := hWitness i σ x y hσ hx hy hm p hp hkp hpDvd s τ hs0
    (hτ0 0) (hτbound 0 a hxHeight) (hτ0 1) (hτbound 1 b hyHeight) (hτ0 2) (hτbound 2 δ hΦHeight)
  rw [← hγeq] at hFmem
  exact hFne (hF F hFmem)

-- Project 11 · P.M79108 · lines 411–462
/-- Derives the weighted-homogeneous binary form lower bound from `WeightedGoodParams`,
`WeightedNonvanishingWitness`, and two-variable prime selection. -/
theorem weighted_form_lower_bound : WeightedFormBoundFromWitness := by
  intro a b δ n k K J₀ Q e μ ha hab hdeg hG hN hC Φ hΦ x y hm hX
  obtain ⟨hk3, hδk, hKk, hμ, hδμ, hsl⟩ := hG
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hβ : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have hΦ0 : Φ ≠ 0 := by
    rintro rfl
    exact hm (by simp [evalForm])
  have hL : 1 ≤ formNorm Φ := @EffectiveRothReading.one_le_formNorm Φ hΦ0
  have hlogL0 : 0 ≤ Real.log (formNorm Φ) := Real.log_nonneg hL
  have hQ0 : (0 : ℝ) ≤ Q * Real.log (formNorm Φ) := mul_nonneg (Nat.cast_nonneg _) hlogL0
  have hJ₀0 : (0 : ℝ) ≤ J₀ := Nat.cast_nonneg _
  have hJ₀ : (J₀ : ℝ) + 1 ≤ Real.log (weightedMaxCoord a b x y) := by linarith
  have hQ : (Q : ℝ) * Real.log (formNorm Φ) ≤ Real.log (weightedMaxCoord a b x y) := by linarith
  have hlogL : 1 + Real.log (formNorm Φ) ≤ Real.log (weightedMaxCoord a b x y) := by linarith
  have hlog1 : 1 ≤ Real.log (weightedMaxCoord a b x y) := by linarith
  have hXpos : 0 < weightedMaxCoord a b x y := by
    rcases (weightedMaxCoord_nonneg a b x y).lt_or_eq with h0 | h0
    · exact h0
    · rw [← h0, Real.log_zero] at hlog1
      linarith
  have hX1 : 1 < weightedMaxCoord a b x y := by
    by_contra hc
    push Not at hc
    have := Real.log_nonpos hXpos.le hc
    linarith
  have hslack0 : 0 ≤ weightedSlack a b δ := Real.sqrt_nonneg _
  have hlt : weightedMaxCoord a b x y ^ ((δ : ℝ) - weightedSlack a b δ - 1 / ((n : ℝ) + 1)) <
      weightedMaxCoord a b x y ^ (δ : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt hX1 (by linarith)
  by_cases hx0 : x = 0
  · subst hx0
    exact hlt.trans_le (weightedMaxCoord_pow_le_abs_evalForm_zero_left ha hb hΦ.iso hm)
  by_cases hy0 : y = 0
  · subst hy0
    exact hlt.trans_le (weightedMaxCoord_pow_le_abs_evalForm_zero_right ha hb hΦ.iso hm)
  by_contra hcon
  push Not at hcon
  by_cases hxy : |(y : ℝ)| ^ ((1 : ℝ) / b) ≤ |(x : ℝ)| ^ ((1 : ℝ) / a)
  · have hXmax : weightedMaxCoord a b x y = |(x : ℝ)| ^ ((1 : ℝ) / a) := max_eq_left hxy
    refine weighted_prime_contradiction ha hab hdeg hδk hKk hμ hβ hδμ hsl hN hC hΦ
      hx0 hy0 hm hL hJ₀ hQ hlogL 0 le_rfl hab ?_ hcon
    show |(x : ℝ)| = weightedMaxCoord a b x y ^ a
    rw [hXmax, one_div, Real.rpow_inv_natCast_pow (abs_nonneg _) ha.ne']
  · have hXmax : weightedMaxCoord a b x y = |(y : ℝ)| ^ ((1 : ℝ) / b) :=
      max_eq_right (not_le.1 hxy).le
    refine weighted_prime_contradiction ha hab hdeg hδk hKk hμ hβ hδμ hsl hN hC hΦ
      hx0 hy0 hm hL hJ₀ hQ hlogL 1 hab le_rfl ?_ hcon
    show |(y : ℝ)| = weightedMaxCoord a b x y ^ b
    rw [hXmax, one_div, Real.rpow_inv_natCast_pow (abs_nonneg _) hb.ne']

end EffectiveRothReading.ValueBounds
