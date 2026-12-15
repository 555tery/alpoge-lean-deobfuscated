/- Reading edition
Bounds the size of a padded monic polynomial, an exact polynomial quotient, and a modular
inverse in terms of the input sizes, each by a few more growth-function iterates.
-/

module
public import P.Arithmetic.S.ScaledHeightSizesAndPolynomialLifts
public import P.Arithmetic.S.SizeBoundsForResultantsAndCharpolys
public import P.Arithmetic.P.PolynomialDescentByJointDetection

@[expose] public section

noncomputable section

open NumberField Polynomial
open ArithmeticCore.V.Vojta
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {F : Type} [Field F] [NumberField F] {J : ℝ} {G : ℕ → ℕ} (hG : Good G) {i b : ℕ}
include hG

theorem pad_monic_size_le {p : F[X]} {r : ℕ} (hr : r ≤ G^[i] b) (hp : (scaledHeightSize F J).doubleCoverPoly.size p ≤ G^[i] b) :
    (scaledHeightSize F J).doubleCoverPoly.size (padMonic r p) ≤ G^[i + 8] b := by
  unfold padMonic
  have hc : (scaledHeightSize F J).size p.leadingCoeff⁻¹ ≤ G^[i + 1] b := by
    rw [scaled_height_size_inv]
    exact (scaledHeightSize F J).size_coeff_le_iterate hG hp _
  have h1 : (scaledHeightSize F J).doubleCoverPoly.size (p * C p.leadingCoeff⁻¹) ≤ G^[i + 2] b :=
    (scaledHeightSize F J).doubleCoverPoly.val_prod_le_add hG (hG.up hp (by omega)) ((scaledHeightSize F J).polySize_C_le_iterate hG hc)
  have h2 : (scaledHeightSize F J).doubleCoverPoly.size ((X : F[X]) ^ (r - p.natDegree)) ≤ G^[i + 2] b :=
    (scaledHeightSize F J).doubleCoverPoly.twice_pow_le hG ((scaledHeightSize F J).polySize_X_le_iterate hG)
      (hG.up ((Nat.sub_le _ _).trans hr) (by omega))
  exact hG.up ((scaledHeightSize F J).doubleCoverPoly.val_prod_le_add hG h2 h1) (by omega)

theorem div_size_le {p q D : F[X]} (hD : D ≠ 0) (h : q * D = p)
    (hp : (scaledHeightSize F J).doubleCoverPoly.size p ≤ G^[i] b) (hD' : (scaledHeightSize F J).doubleCoverPoly.size D ≤ G^[i] b) :
    (scaledHeightSize F J).doubleCoverPoly.size q ≤ G^[i + 16] b := by
  have hMon := monic_mul_leadingCoeff_inv hD
  have hq : q = (p * C D.leadingCoeff⁻¹) /ₘ (D * C D.leadingCoeff⁻¹) := by
    rw [← h, mul_assoc, mul_comm q, mul_divByMonic_cancel_left q hMon]
  have hc : (scaledHeightSize F J).size D.leadingCoeff⁻¹ ≤ G^[i + 1] b := by
    rw [scaled_height_size_inv]
    exact (scaledHeightSize F J).size_coeff_le_iterate hG hD' _
  have h1 : (scaledHeightSize F J).doubleCoverPoly.size (p * C D.leadingCoeff⁻¹) ≤ G^[i + 2] b :=
    (scaledHeightSize F J).doubleCoverPoly.val_prod_le_add hG (hG.up hp (by omega)) ((scaledHeightSize F J).polySize_C_le_iterate hG hc)
  have h2 : (scaledHeightSize F J).doubleCoverPoly.size (D * C D.leadingCoeff⁻¹) ≤ G^[i + 2] b :=
    (scaledHeightSize F J).doubleCoverPoly.val_prod_le_add hG (hG.up hD' (by omega)) ((scaledHeightSize F J).polySize_C_le_iterate hG hc)
  rw [hq]
  exact hG.up ((scaledHeightSize F J).div_by_monic_size_le hG h1 h2) (by omega)

theorem mod_inverse_size_le {m n a : F[X]} (hm : m.Monic) (hIndexWeightEq : a.degree < m.degree) (h : m ∣ 1 - a * n)
    (hm' : (scaledHeightSize F J).doubleCoverPoly.size m ≤ G^[i] b) (hn : (scaledHeightSize F J).doubleCoverPoly.size n ≤ G^[i] b) :
    (scaledHeightSize F J).doubleCoverPoly.size a ≤ G^[i + 16] b := by
  by_cases hd : m.natDegree = 0
  · rw [eq_one_of_monic_natDegree_zero hm hd, degree_one] at hIndexWeightEq
    have ha : a = 0 := by
      by_contra ha
      exact absurd (zero_le_degree_iff.mpr ha) (not_le.mpr hIndexWeightEq)
    rw [ha]
    exact (scaledHeightSize F J).doubleCoverPoly.size_zero_le_iterate hG
  obtain ⟨k, hk⟩ := h
  have hcop : IsCoprime m n := ⟨k, a, by linear_combination -hk⟩
  obtain ⟨u, v, -, hWitness, huv, -, hvs⟩ := (scaledHeightSize F J).exists_bezout_size_le hG hm' hn
    ((scaledHeightSize F J).natDegree_le2 hG hm') ((scaledHeightSize F J).natDegree_le2 hG hn) le_rfl le_rfl (Or.inl hd)
  have hres : resultant m n m.natDegree n.natDegree ≠ 0 := resultant_ne_zero m n hcop
  set r := resultant m n m.natDegree n.natDegree with hr
  have hrSq : C r⁻¹ * C r = 1 := by rw [← C_mul, inv_mul_cancel₀ hres, C_1]
  have hw : m ∣ (a - C r⁻¹ * v) * n :=
    ⟨-k + C r⁻¹ * u, by linear_combination -hk - C r⁻¹ * huv - hrSq⟩
  have hdAux : (a - C r⁻¹ * v).degree < m.degree := by
    refine (degree_sub_le _ _).trans_lt (max_lt hIndexWeightEq ?_)
    rw [degree_C_mul (inv_ne_zero hres), degree_eq_natDegree hm.ne_zero]
    exact hWitness
  have ha : a = C r⁻¹ * v :=
    sub_eq_zero.mp (eq_zero_of_dvd_of_degree_lt (hcop.dvd_of_dvd_mul_right hw) hdAux)
  have hrs : (scaledHeightSize F J).size r⁻¹ ≤ G^[i + 9] b := by
    rw [scaled_height_size_inv]
    exact hG.up ((scaledHeightSize F J).resultant_size_le2 hG hm' hn ((scaledHeightSize F J).natDegree_le2 hG hm')
      ((scaledHeightSize F J).natDegree_le2 hG hn)) (by omega)
  rw [ha]
  exact hG.up ((scaledHeightSize F J).doubleCoverPoly.val_prod_le_add hG ((scaledHeightSize F J).polySize_C_le_iterate
      hG hrs) hvs) (by omega)

end ArithmeticCore.FrobeniusProjectiveFiltration
