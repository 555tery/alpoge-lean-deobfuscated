/- Reading edition
Encodes the leading part u³v − rv³ of a weighted bivariate polynomial as a coefficient
array, computes its Taylor coefficients, and bounds |u³ − rv²| on scaled boxes where the
polynomial is small.
-/

module
public import P.Arithmetic.P.PolynomialValueSetsOnIntegerLattice
public import P.Arithmetic.W.WeightedBivariateTaylorRemainders

@[expose] public section

noncomputable section
namespace ArithmeticCore.Deduction2.BinaryValues2.CuspThreePointExclusion
open MvPolynomial

def leadingCoeffs (r : ℝ) : ℕ → ℕ → ℝ := fun i j =>
  if i = 3 ∧ j = 1 then 1 else if i = 0 ∧ j = 3 then -r else 0

def realCoeffs (g : BinaryPolynomial2) : ℕ → ℕ → ℝ := fun i j =>
  ((g.coeff (Finsupp.single 0 i + Finsupp.single 1 j) : ℚ) : ℝ)

theorem leadingCoeffs_weighted (r : ℝ) : HasWeightedDegreeBound (leadingCoeffs r) 54 := by
  intro i j h
  simp only [leadingCoeffs] at h
  split_ifs at h with h1 h2
  · omega
  · omega
  · exact absurd rfl h

theorem evalCoeffs_leading (r u v : ℝ) : evalBivariate3 (leadingCoeffs r) u v = u ^ 3 * v - r * v ^ 3 := by
  simp [evalBivariate3, leadingCoeffs, Finset.sum_range_succ]
  ring

theorem taylor_u_leading (r u v : ℝ) :
    bivariateTaylorCoeff (leadingCoeffs r) 1 0 u v = 3 * u ^ 2 * v := by
  simp [bivariateTaylorCoeff, leadingCoeffs, Finset.sum_range_succ]

theorem taylor_v_leading (r u v : ℝ) :
    bivariateTaylorCoeff (leadingCoeffs r) 0 1 u v = u ^ 3 - 3 * r * v ^ 2 := by
  simp [bivariateTaylorCoeff, leadingCoeffs, Finset.sum_range_succ]
  ring

theorem taylor_uu_leading (r u v : ℝ) :
    bivariateTaylorCoeff (leadingCoeffs r) 2 0 u v = 3 * u * v := by
  simp [bivariateTaylorCoeff, leadingCoeffs, Finset.sum_range_succ]

theorem taylor_uv_leading (r u v : ℝ) :
    bivariateTaylorCoeff (leadingCoeffs r) 1 1 u v = 3 * u ^ 2 := by
  simp [bivariateTaylorCoeff, leadingCoeffs, Finset.sum_range_succ]

theorem taylor_vv_leading (r u v : ℝ) :
    bivariateTaylorCoeff (leadingCoeffs r) 0 2 u v = -(3 * r * v) := by
  simp only [bivariateTaylorCoeff, leadingCoeffs, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [Nat.choose]
  exact Or.inl (mul_comm r 3)

theorem single_add_single_apply (i j : ℕ) :
    (Finsupp.single 0 i + Finsupp.single 1 j : Fin 2 →₀ ℕ) 0 = i ∧
      (Finsupp.single 0 i + Finsupp.single 1 j : Fin 2 →₀ ℕ) 1 = j := by
  simp

theorem coeffVal_weighted {g : BinaryPolynomial2} (hg : ∀ m ∈ g.support, 2 * m 0 + 3 * m 1 ≤ 8) :
    HasWeightedDegreeBound (realCoeffs g) 48 := by
  intro i j h
  have hc : g.coeff (Finsupp.single 0 i + Finsupp.single 1 j) ≠ 0 := by
    intro h0
    exact h (by simp [realCoeffs, h0])
  have hm := hg _ (MvPolynomial.mem_support_iff.mpr hc)
  obtain ⟨h0, h1⟩ := single_add_single_apply i j
  rw [h0, h1] at hm
  omega

theorem eval_eq_double_sum_of_weight_le_eight {g : BinaryPolynomial2} (hg : ∀ m ∈ g.support, 2 * m 0 + 3 * m 1 ≤ 8) (a b : ℚ) :
    eval ![a, b] g = ∑ i ∈ Finset.range 5, ∑ j ∈ Finset.range 4,
      g.coeff (Finsupp.single 0 i + Finsupp.single 1 j) * a ^ i * b ^ j := by
  classical
  set e : ℕ × ℕ → (Fin 2 →₀ ℕ) := fun p => Finsupp.single 0 p.1 + Finsupp.single 1 p.2
  have he : Set.InjOn e ↑(Finset.range 5 ×ˢ Finset.range 4) := by
    intro p _ q _ h
    have h0 := congrArg (fun d : Fin 2 →₀ ℕ => d 0) h
    have h1 := congrArg (fun d : Fin 2 →₀ ℕ => d 1) h
    simp only [e, (single_add_single_apply _ _).1, (single_add_single_apply _ _).2] at h0 h1
    exact Prod.ext h0 h1
  have hsub : g.support ⊆ (Finset.range 5 ×ˢ Finset.range 4).image e := by
    intro m hm
    have := hg m hm
    refine Finset.mem_image.mpr ⟨(m 0, m 1), ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_range]
      omega
    · ext k
      fin_cases k <;> simp [e]
  rw [MvPolynomial.eval_eq', ← Finset.sum_product' (f := fun i j =>
    g.coeff (Finsupp.single 0 i + Finsupp.single 1 j) * a ^ i * b ^ j)]
  rw [Finset.sum_subset hsub, Finset.sum_image he]
  · refine Finset.sum_congr rfl fun p _ => ?_
    simp only [e, Fin.prod_univ_two, (single_add_single_apply _ _).1,
      (single_add_single_apply _ _).2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · intro d _ hd
    rw [MvPolynomial.notMem_support_iff.mp hd, zero_mul]

theorem cast_cusp_val_eq_eval_bivariate {g : BinaryPolynomial2} (hg : ∀ m ∈ g.support, 2 * m 0 + 3 * m 1 ≤ 8) (r : ℚ) (z : ℤ × ℤ) :
    ((val (X 1 * (X 0 ^ 3 - C r * X 1 ^ 2) + g) z : ℚ) : ℝ) =
      evalBivariate3 (leadingCoeffs r + realCoeffs g) (z.1 : ℝ) (z.2 : ℝ) := by
  rw [eval_bivariate_add, evalCoeffs_leading]
  have hVal2 : val (X 1 * (X 0 ^ 3 - C r * X 1 ^ 2) + g) z =
      (z.2 : ℚ) * ((z.1 : ℚ) ^ 3 - r * (z.2 : ℚ) ^ 2) + eval ![(z.1 : ℚ), (z.2 : ℚ)] g := by
    simp [val, ev]
  rw [hVal2, eval_eq_double_sum_of_weight_le_eight hg]
  simp only [evalBivariate3, realCoeffs]
  push_cast
  ring

def inScaledBox (e s u v : ℝ) : Prop :=
  e * s ^ 12 ≤ u ∧ e * u ≤ s ^ 12 ∧ e * s ^ 18 ≤ v ∧ e * v ≤ s ^ 18

theorem abs_le_of_two_sided {e t x : ℝ} (he : 0 < e) (ht : 0 ≤ t) (hx : e * t ≤ x)
    (hx' : e * x ≤ t) : |x| ≤ (1 + 1 / e) * t := by
  have hx0 : 0 ≤ x := le_trans (mul_nonneg he.le ht) hx
  rw [abs_of_nonneg hx0]
  have h1 : x ≤ 1 / e * t := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ he, mul_comm]
    exact hx'
  nlinarith

theorem inScaledBox.abs_coords_le {e s u v : ℝ} (he : 0 < e) (hs : 1 ≤ s) (h : inScaledBox e s u v) :
    |u| ≤ (1 + 1 / e) * s ^ 12 ∧ |v| ≤ (1 + 1 / e) * s ^ 18 := by
  have hs0 : 0 ≤ s := by linarith
  exact ⟨abs_le_of_two_sided he (pow_nonneg hs0 _) h.1 h.2.1,
    abs_le_of_two_sided he (pow_nonneg hs0 _) h.2.2.1 h.2.2.2⟩

theorem cubic_deviation_bound {γ : ℕ → ℕ → ℝ} (hγ : HasWeightedDegreeBound γ 48) {e : ℝ} (he : 0 < e) (r : ℝ) :
    ∃ K₁ : ℝ, ∀ s u v : ℝ, 1 ≤ s → inScaledBox e s u v → |evalBivariate3 (leadingCoeffs r + γ) u v| ≤ s ^ 27 →
      |u ^ 3 - r * v ^ 2| ≤ K₁ * s ^ 30 := by
  set K : ℝ := 1 + 1 / e with hKDef
  set B : ℝ := weightedAbsCoeffSum γ * K ^ 7 with hBDef
  refine ⟨(1 + B) / e, fun s u v hs hProduct3 hVal2 => ?_⟩
  obtain ⟨hu, hWitness⟩ := hProduct3.abs_coords_le he hs
  have hK : 1 ≤ K := by
    have : 0 < 1 / e := by positivity
    linarith
  have hP : |evalBivariate3 γ u v| ≤ B * s ^ 48 := by
    have := abs_taylor_coeff_le hγ 0 0 hK hs hu hWitness
    simpa [taylor_coeff_zero_zero, hBDef] using this
  have hsplit : evalBivariate3 (leadingCoeffs r + γ) u v = v * (u ^ 3 - r * v ^ 2) + evalBivariate3 γ u v := by
    rw [eval_bivariate_add, evalCoeffs_leading]
    ring
  have hs0 : 0 < s := by linarith
  have exists_integer_log_deriv_relation : 0 < e * s ^ 18 := by positivity
  have hNz2 : 0 < v := lt_of_lt_of_le exists_integer_log_deriv_relation hProduct3.2.2.1
  have hPow27 : s ^ 27 ≤ s ^ 48 := pow_le_pow_right₀ hs (by norm_num)
  have hMainBound : v * |u ^ 3 - r * v ^ 2| ≤ (1 + B) * s ^ 48 := by
    have habs : |v * (u ^ 3 - r * v ^ 2)| ≤
        |evalBivariate3 (leadingCoeffs r + γ) u v| + |evalBivariate3 γ u v| := by
      have : v * (u ^ 3 - r * v ^ 2) = evalBivariate3 (leadingCoeffs r + γ) u v - evalBivariate3 γ u v := by
        rw [hsplit]
        ring
      rw [this]
      exact abs_sub _ _
    rw [abs_mul, abs_of_pos hNz2] at habs
    linarith
  have hLow4 : e * s ^ 18 * |u ^ 3 - r * v ^ 2| ≤ v * |u ^ 3 - r * v ^ 2| :=
    mul_le_mul_of_nonneg_right hProduct3.2.2.1 (abs_nonneg _)
  have hgoal : |u ^ 3 - r * v ^ 2| * (e * s ^ 18) ≤ (1 + B) / e * s ^ 30 * (e * s ^ 18) := by
    have auxiliaryBlockCompatibility : (1 + B) / e * s ^ 30 * (e * s ^ 18) = (1 + B) * s ^ 48 := by
      field_simp
    rw [auxiliaryBlockCompatibility]
    linarith
  exact le_of_mul_le_mul_right hgoal exists_integer_log_deriv_relation

end ArithmeticCore.Deduction2.BinaryValues2.CuspThreePointExclusion
