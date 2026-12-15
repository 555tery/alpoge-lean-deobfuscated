/- Reading edition
Classifies the monomials of weight four at slope 2/3 and uses a positive double root to
isolate the leading part of the second partial derivative.
-/

module
public import P.Arithmetic.P.PolynomialValueSetsOnIntegerLattice

@[expose] public section

noncomputable section
namespace ArithmeticCore.Deduction2.BinaryValues2
open MvPolynomial Finsupp

namespace TwoThirdsDoubleRoot

theorem finsupp_fin_two_ext {m n : Fin 2 →₀ ℕ} (h0 : m 0 = n 0) (h1 : m 1 = n 1) : m = n := by
  ext i; fin_cases i
  · exact h0
  · exact h1

theorem three_mul_weight_two_thirds (m : Fin 2 →₀ ℕ) : 3 * wt (2 / 3) m = ((2 * m 0 + 3 * m 1 : ℕ) : ℚ) := by
  simp only [wt]; push_cast; ring

theorem weight_two_thirds_le_four_iff (m : Fin 2 →₀ ℕ) : wt (2 / 3) m ≤ 4 ↔ 2 * m 0 + 3 * m 1 ≤ 12 := by
  have h := three_mul_weight_two_thirds m
  constructor
  · intro hw; have : ((2 * m 0 + 3 * m 1 : ℕ) : ℚ) ≤ 12 := by linarith
    exact_mod_cast this
  · intro hw; have : ((2 * m 0 + 3 * m 1 : ℕ) : ℚ) ≤ 12 := by exact_mod_cast hw
    linarith

theorem weight_two_thirds_eq_four_iff (m : Fin 2 →₀ ℕ) : wt (2 / 3) m = 4 ↔ 2 * m 0 + 3 * m 1 = 12 := by
  have h := three_mul_weight_two_thirds m
  constructor
  · intro hw; have : ((2 * m 0 + 3 * m 1 : ℕ) : ℚ) = 12 := by linarith
    exact_mod_cast this
  · intro hw; have : ((2 * m 0 + 3 * m 1 : ℕ) : ℚ) = 12 := by exact_mod_cast hw
    linarith

abbrev sixthPowerExponent : Fin 2 →₀ ℕ := single 0 6

abbrev cubicSquareExponent : Fin 2 →₀ ℕ := single 0 3 + single 1 2

abbrev fourthPowerExponent : Fin 2 →₀ ℕ := single 1 4

theorem weight_twelve_exponent_cases {m : Fin 2 →₀ ℕ} (h : 2 * m 0 + 3 * m 1 = 12) :
    m = sixthPowerExponent ∨ m = cubicSquareExponent ∨ m = fourthPowerExponent := by
  rcases (by omega : (m 0 = 6 ∧ m 1 = 0) ∨ (m 0 = 3 ∧ m 1 = 2) ∨ (m 0 = 0 ∧ m 1 = 4))
    with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
  · exact Or.inl (finsupp_fin_two_ext (by simp [h0]) (by simp [h1]))
  · exact Or.inr (Or.inl (finsupp_fin_two_ext (by simp [h0]) (by simp [h1])))
  · exact Or.inr (Or.inr (finsupp_fin_two_ext (by simp [h0]) (by simp [h1])))

theorem two_thirds_slice_expansion (f : BinaryPolynomial2) : edgePolynomial f (2 / 3) 4 =
    Polynomial.C (f.coeff sixthPowerExponent) * Polynomial.X ^ 6 +
    Polynomial.C (f.coeff cubicSquareExponent) * Polynomial.X ^ 3 + Polynomial.C (f.coeff fourthPowerExponent) := by
  classical
  have hW : ∀ m ∈ ({sixthPowerExponent, cubicSquareExponent, fourthPowerExponent} : Finset (Fin 2 →₀ ℕ)),
      wt (2 / 3) m = 4 := by
    intro m hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rw [weight_two_thirds_eq_four_iff]
    rcases hm with rfl | rfl | rfl <;> simp
  unfold edgePolynomial
  rw [Finset.sum_subset (s₂ := ({sixthPowerExponent, cubicSquareExponent, fourthPowerExponent} : Finset (Fin 2 →₀ ℕ)))]
  · rw [Finset.sum_insert
      (by simp [Finset.mem_insert, Finset.mem_singleton, Finsupp.ext_iff, Fin.forall_fin_two]),
      Finset.sum_insert (by simp [Finset.mem_singleton, Finsupp.ext_iff, Fin.forall_fin_two]),
      Finset.sum_singleton]
    simp [Polynomial.C_mul_X_pow_eq_monomial, add_assoc]
  · intro m hm
    rw [Finset.mem_filter, weight_two_thirds_eq_four_iff] at hm
    rcases weight_twelve_exponent_cases hm.2 with rfl | rfl | rfl <;> simp
  · intro m hm hm'
    have : m ∉ f.support := fun hs => hm' (Finset.mem_filter.2 ⟨hs, hW m hm⟩)
    rw [MvPolynomial.mem_support_iff, not_not] at this
    simp [this]

theorem cube_of_positive_double_root (hPowerLower2 finiteness_branch_of_auxiliary_results c0 : ℚ) (a : ℝ) (ha : 0 < a)
    (hm : ((Polynomial.C hPowerLower2 * Polynomial.X ^ 6 + Polynomial.C finiteness_branch_of_auxiliary_results * Polynomial.X ^ 3 +
      Polynomial.C c0).map (algebraMap ℚ ℝ)).rootMultiplicity a = 2) :
    finiteness_branch_of_auxiliary_results ≠ 0 ∧ ((-2 * c0 / finiteness_branch_of_auxiliary_results : ℚ) : ℝ) = a ^ 3 := by
  set p := (Polynomial.C hPowerLower2 * Polynomial.X ^ 6 + Polynomial.C finiteness_branch_of_auxiliary_results * Polynomial.X ^ 3 +
      Polynomial.C c0).map (algebraMap ℚ ℝ) with hp
  have hp0 : p ≠ 0 := by
    intro h; rw [h, Polynomial.rootMultiplicity_zero] at hm; exact absurd hm (by norm_num)
  have h2 := (Polynomial.one_lt_rootMultiplicity_iff_isRoot hp0).1 (by rw [hm]; norm_num)
  obtain ⟨he, hd⟩ := h2
  simp only [hp, Polynomial.IsRoot, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_C, Polynomial.map_X, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.derivative_add,
    Polynomial.derivative_C_mul_X_pow, Polynomial.derivative_C,
    add_zero, eq_ratCast] at he hd
  push_cast at he hd
  have haAux6 : a ^ 2 ≠ 0 := by positivity
  have hk : 3 * a ^ 2 * (2 * (hPowerLower2 : ℝ) * a ^ 3 + finiteness_branch_of_auxiliary_results) = 0 := by linear_combination hd
  have hk' : 2 * (hPowerLower2 : ℝ) * a ^ 3 + finiteness_branch_of_auxiliary_results = 0 := by
    rcases mul_eq_zero.1 hk with h | h
    · exact absurd h (by positivity)
    · exact h
  have hc3 : finiteness_branch_of_auxiliary_results ≠ 0 := by
    intro h3
    have hTLe : (finiteness_branch_of_auxiliary_results : ℝ) = 0 := by exact_mod_cast h3
    have h6 : (hPowerLower2 : ℝ) = 0 := by
      have : (hPowerLower2 : ℝ) * (2 * a ^ 3) = 0 := by linear_combination hk' - hTLe
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · exact absurd h (by positivity)
    have h0 : (c0 : ℝ) = 0 := by linear_combination he - a ^ 6 * h6 - a ^ 3 * hTLe
    apply hp0
    have hCastZero3 : hPowerLower2 = 0 := by exact_mod_cast h6
    have h0q : c0 = 0 := by exact_mod_cast h0
    rw [hp, hCastZero3, h3, h0q]; simp
  refine ⟨hc3, ?_⟩
  have hC3Ne : (finiteness_branch_of_auxiliary_results : ℝ) ≠ 0 := by exact_mod_cast hc3
  have key : -2 * (c0 : ℝ) = finiteness_branch_of_auxiliary_results * a ^ 3 := by linear_combination (-2) * he + a ^ 3 * hk'
  push_cast
  rw [key]; field_simp

theorem cubic_square_factor_expansion (r : ℚ) : (X 1 * (X 0 ^ 3 - C r * X 1 ^ 2) : BinaryPolynomial2) =
    monomial (single 0 3 + single 1 1) 1 - monomial (single 1 3) r := by
  rw [X_pow_eq_monomial, X_pow_eq_monomial, C_mul_monomial,
    show (X 1 : BinaryPolynomial2) = monomial (single 1 1) 1 from rfl, mul_sub,
    monomial_mul_monomial, monomial_mul_monomial,
    add_comm (single 1 1), ← single_add]
  norm_num

end TwoThirdsDoubleRoot

open TwoThirdsDoubleRoot in
theorem second_partial_of_two_thirds_double_root : TwoThirdsDerivForm := by
  intro f a htop ha hm
  rw [edgeRootMultiplicity, two_thirds_slice_expansion] at hm
  obtain ⟨hc3, hr⟩ := cube_of_positive_double_root _ _ _ a ha hm
  have hc : 2 * f.coeff cubicSquareExponent ≠ 0 := mul_ne_zero two_ne_zero hc3
  have hw : ∀ n ∈ f.support, 2 * n 0 + 3 * n 1 ≤ 12 := fun n hn => (weight_two_thirds_le_four_iff n).1 (htop.1 n hn)
  refine ⟨2 * f.coeff cubicSquareExponent, -2 * f.coeff fourthPowerExponent / f.coeff cubicSquareExponent,
    C (1 / (2 * f.coeff cubicSquareExponent)) * pderiv 1 f -
      X 1 * (X 0 ^ 3 - C (-2 * f.coeff fourthPowerExponent / f.coeff cubicSquareExponent) * X 1 ^ 2),
    hc, ?_, ?_, ?_⟩
  · have : (0 : ℝ) < ((-2 * f.coeff fourthPowerExponent / f.coeff cubicSquareExponent : ℚ) : ℝ) := hr ▸ pow_pos ha 3
    exact_mod_cast this
  · intro m hm'
    by_contra hlt
    apply (MvPolynomial.mem_support_iff.1 hm')
    rw [coeff_sub, coeff_C_mul, coeff_pderiv, cubic_square_factor_expansion, coeff_sub, coeff_monomial, coeff_monomial]
    have hNonzero : (single 1 3 : Fin 2 →₀ ℕ) ≠ single 0 3 + single 1 1 := fun h => by
      simpa using congrArg (fun n => n 0) h
    by_cases hGrowth : 2 * m 0 + 3 * m 1 = 9
    · rcases (by omega : (m 0 = 3 ∧ m 1 = 1) ∨ (m 0 = 0 ∧ m 1 = 3)) with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · have hm1 : m = single 0 3 + single 1 1 := finsupp_fin_two_ext (by simp [h0]) (by simp [h1])
        have he : single 0 3 + single 1 1 + single 1 1 = cubicSquareExponent := finsupp_fin_two_ext (by simp) (by simp)
        rw [hm1, he, ite_eq_left rfl, ite_eq_right hNonzero]
        simp only [Finsupp.add_apply, single_eq_same, single_apply]
        field_simp
        norm_num
      · have hm1 : m = single 1 3 := finsupp_fin_two_ext (by simp [h0]) (by simp [h1])
        have he : single 1 3 + single 1 1 = fourthPowerExponent := finsupp_fin_two_ext (by simp) (by simp)
        rw [hm1, he, ite_eq_left rfl, ite_eq_right (Ne.symm hNonzero)]
        simp only [single_eq_same]
        field_simp
        norm_num
        ring
    · have hz : f.coeff (m + single 1 1) = 0 := by
        by_contra h
        have := hw _ (MvPolynomial.mem_support_iff.2 h)
        simp at this
        omega
      have hn1 : single 0 3 + single 1 1 ≠ m := fun h => hGrowth (by subst h; simp)
      have hn2 : single 1 3 ≠ m := fun h => hGrowth (by subst h; simp)
      rw [hz, ite_eq_right hn1, ite_eq_right hn2]
      simp
  · have hsub : ∀ x y : BinaryPolynomial2, x + (y - x) = y := fun x y => by ring
    rw [hsub, ← mul_assoc, ← C_mul, mul_one_div_cancel hc, C_1,    one_mul]

end ArithmeticCore.Deduction2.BinaryValues2
