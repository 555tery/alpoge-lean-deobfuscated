/- Reading edition
Bounds the degree of a nonconstant coefficient by the outer degree of a bivariate
polynomial dividing the difference of that coefficient in the two variables.
-/

module
public import P.Arithmetic.P.PolynomialValueSetsOnIntegerLattice

@[expose] public section

noncomputable section

namespace ArithmeticCore.Deduction2.BinaryValues2
namespace RationalCurveParam.PolynomialParametrization2

open MvPolynomial
open scoped Polynomial

variable {K : Type*} [Field K]

theorem coeff_coeff_swap2 (p : K[X][X]) (j k : ℕ) :
    ((Polynomial.Bivariate.swap p).coeff j).coeff k = (p.coeff k).coeff j := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Polynomial.coeff_add, hp, hq]
  | monomial n f =>
    induction f using Polynomial.induction_on' with
    | add f g hf hg => simp only [map_add, Polynomial.coeff_add, hf, hg]
    | monomial m r =>
      rw [Polynomial.Bivariate.swap_monomial_monomial]
      by_cases hm : m = j <;> by_cases hn : n = k <;> simp [Polynomial.coeff_monomial, hm, hn]

theorem nat_degree_map_sub_constant (c : K[X]) :
    (c.map Polynomial.C - Polynomial.C c).natDegree = c.natDegree := by
  rw [Polynomial.natDegree_sub_C,
    Polynomial.natDegree_map_eq_of_injective (Polynomial.C_injective) c]

theorem coeff_degree_le_of_dvd_difference {Φ : K[X][X]} {c : K[X]} {i : ℕ}
    (hi : Φ.coeff i = c) (hc : 0 < c.natDegree)
    (hdvd : Φ ∣ c.map Polynomial.C - Polynomial.C c) : c.natDegree ≤ Φ.natDegree := by
  classical
  set D : K[X][X] := c.map Polynomial.C - Polynomial.C c with hD
  obtain ⟨χ, hχ⟩ := hdvd
  have hDWeight : D.natDegree = c.natDegree := nat_degree_map_sub_constant c
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc
  have hlc : c.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hc0
  have hLeadingCoeffD : D.leadingCoeff = Polynomial.C c.leadingCoeff := by
    rw [Polynomial.leadingCoeff, hDWeight, hD, Polynomial.coeff_sub,
      Polynomial.coeff_C_of_ne_zero (Nat.pos_iff_ne_zero.mp hc), sub_zero, Polynomial.coeff_map]
    rfl
  have hD0 : D ≠ 0 := by
    intro h; rw [h, Polynomial.natDegree_zero] at hDWeight; omega
  have hD3 : Polynomial.Bivariate.swap D = -D := by
    rw [hD, map_sub, Polynomial.Bivariate.swap_C, Polynomial.Bivariate.swap_map_C, neg_sub]
  have hPhi : Φ ≠ 0 := by rintro rfl; exact hD0 (by simpa using hχ)
  have hChiNeZero : χ ≠ 0 := by rintro rfl; exact hD0 (by simpa using hχ)
  have hSwapPhiNeZero : Polynomial.Bivariate.swap Φ ≠ 0 := by
    simpa using (Polynomial.Bivariate.swap (R := K)).injective.ne hPhi
  have hSwapChiNeZero : Polynomial.Bivariate.swap χ ≠ 0 := by
    simpa using (Polynomial.Bivariate.swap (R := K)).injective.ne hChiNeZero
  have hDegreeCLe : c.natDegree ≤ (Polynomial.Bivariate.swap Φ).natDegree := by
    apply Polynomial.le_natDegree_of_ne_zero
    intro h
    have := congrArg (fun q : K[X] => q.coeff i) h
    simp only [coeff_coeff_swap2, hi, Polynomial.coeff_zero] at this
    exact hlc this
  have hProdBound : Polynomial.Bivariate.swap D =
      Polynomial.Bivariate.swap Φ * Polynomial.Bivariate.swap χ := by
    rw [hχ, map_mul]
  have hNatDegreeEq3 := congrArg Polynomial.natDegree hProdBound
  rw [Polynomial.natDegree_mul hSwapPhiNeZero hSwapChiNeZero, hD3, Polynomial.natDegree_neg, hDWeight] at hNatDegreeEq3
  have hSwapChiDegreeZero : (Polynomial.Bivariate.swap χ).natDegree = 0 := by omega
  set w := (Polynomial.Bivariate.swap χ).coeff 0 with hw
  have hChiEq6 : Polynomial.Bivariate.swap χ = Polynomial.C w :=
    Polynomial.eq_C_of_natDegree_eq_zero hSwapChiDegreeZero
  have hw0 : w ≠ 0 := by
    intro h; rw [h, map_zero] at hChiEq6; exact hSwapChiNeZero hChiEq6
  have hLeadingCoeffEq := congrArg Polynomial.leadingCoeff hProdBound
  rw [hChiEq6, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hD3,
    Polynomial.leadingCoeff_neg, hLeadingCoeffD] at hLeadingCoeffEq
  have hWDegree : w.natDegree = 0 := by
    have h1 := congrArg Polynomial.natDegree hLeadingCoeffEq
    rw [Polynomial.natDegree_neg, Polynomial.natDegree_C,
      Polynomial.natDegree_mul (Polynomial.leadingCoeff_ne_zero.mpr hSwapPhiNeZero) hw0] at h1
    omega
  obtain ⟨e, he⟩ : ∃ e : K, w = Polynomial.C e := ⟨_, Polynomial.eq_C_of_natDegree_eq_zero hWDegree⟩
  have he0 : e ≠ 0 := by
    intro h; rw [h, map_zero] at he; exact hw0 he
  have hChiSpec2 : χ = Polynomial.C (Polynomial.C e) := by
    rw [← Polynomial.Bivariate.swap_swap_apply χ, hChiEq6, he, Polynomial.Bivariate.swap_C_C]
  have hfin := congrArg Polynomial.natDegree hχ
  rw [hChiSpec2, Polynomial.natDegree_mul_C (by simpa using he0), hDWeight] at hfin
  exact hfin.le

end RationalCurveParam.PolynomialParametrization2

end ArithmeticCore.Deduction2.BinaryValues2
