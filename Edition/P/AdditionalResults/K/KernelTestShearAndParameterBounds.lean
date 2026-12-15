/- Reading edition
Establishes numerical bounds for kernel test parameters, proves degree and norm properties
of shear substitutions, and computes the elimination polynomial’s constant coefficient.
-/

import Mathlib
import P.AdditionalResults.P.PolynomialEliminationAndCoreReduction
import P.AdditionalResults.T.TaylorTailAndEliminationAdicEstimates
import P.AdditionalResults.P.PolynomialCoefficientNormAndDegreeBounds
import P.AdditionalResults.I.IteratedPolynomialDerivationEstimates
import P.AdditionalResults.T.TaylorTailEliminationNormBounds
import P.AdditionalResults.S.ShearCoordinateChangeLemmas

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.X.KernelTestConstruction

open MvPolynomial NumberField IsDedekindDomain CyclicIsogenyBounds.G CyclicIsogenyBounds.E

noncomputable section

section Num

theorem add_powers_le_higher_power {δ a b e : ℕ} (hδ : 2 ≤ δ) (ha : a < e) (hb : b < e) : δ ^ a + δ ^ b ≤ δ ^ e := by
  have h1 : δ ^ a ≤ δ ^ (e - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : δ ^ b ≤ δ ^ (e - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have : δ ^ e = δ * δ ^ (e - 1) := by rw [← pow_succ']; congr 1; omega
  calc δ ^ a + δ ^ b ≤ δ ^ (e - 1) + δ ^ (e - 1) := Nat.add_le_add h1 h2
    _ = 2 * δ ^ (e - 1) := by ring
    _ ≤ δ * δ ^ (e - 1) := Nat.mul_le_mul_right _ hδ
    _ = δ ^ e := this.symm

theorem mul_le_two_pow_pow {δ x y a b e : ℕ} (hδ : 2 ≤ δ) (hx : x ≤ 2 ^ δ ^ a) (hy : y ≤ 2 ^ δ ^ b) (ha : a < e)
    (hb : b < e) : x * y ≤ 2 ^ δ ^ e :=
  calc x * y ≤ 2 ^ δ ^ a * 2 ^ δ ^ b := Nat.mul_le_mul hx hy
    _ = 2 ^ (δ ^ a + δ ^ b) := (pow_add _ _ _).symm
    _ ≤ 2 ^ δ ^ e := Nat.pow_le_pow_right (by norm_num) (add_powers_le_higher_power hδ ha hb)

theorem two_pow_delta_pow_bound_mono {δ x a e : ℕ} (hδ : 1 ≤ δ) (hx : x ≤ 2 ^ δ ^ a) (h : a ≤ e) : x ≤ 2 ^ δ ^ e :=
  hx.trans (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right hδ h))

theorem flow_comp_of_combined_direction {δ x y a b e : ℕ} (hδ : 2 ≤ δ) (hx : x ≤ 2 ^ δ ^ a) (hy : y ≤ 2 ^ δ ^ b) (ha : a < e)
    (hb : b < e) : x + y ≤ 2 ^ δ ^ e := by
  have h1 := two_pow_delta_pow_bound_mono (by omega) hx (show a ≤ e - 1 by omega)
  have h2 := two_pow_delta_pow_bound_mono (by omega) hy (show b ≤ e - 1 by omega)
  calc x + y ≤ 2 ^ δ ^ (e - 1) * 2 ^ δ ^ 0 := by simp; omega
    _ ≤ _ := mul_le_two_pow_pow hδ le_rfl le_rfl (by omega) (by omega)

theorem pow_le_two_pow_delta_pow {δ x k a b e : ℕ} (hδ : 1 ≤ δ) (hx : x ≤ 2 ^ δ ^ a) (hk : k ≤ δ ^ b) (h : a + b ≤ e) :
    x ^ k ≤ 2 ^ δ ^ e :=
  calc x ^ k ≤ (2 ^ δ ^ a) ^ k := Nat.pow_le_pow_left hx k
    _ = 2 ^ (δ ^ a * k) := (pow_mul _ _ _).symm
    _ ≤ 2 ^ (δ ^ a * δ ^ b) := Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul le_rfl hk)
    _ = 2 ^ δ ^ (a + b) := by rw [pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right hδ h)

theorem le_two_pow_of_le_delta_pow {δ x a : ℕ} (hx : x ≤ δ ^ a) : x ≤ 2 ^ δ ^ a :=
  hx.trans Nat.lt_two_pow_self.le

theorem factorial_le_two_pow_delta_pow {δ n a : ℕ} (hδ : 1 ≤ δ) (hn : n ≤ δ ^ a) : n.factorial ≤ 2 ^ δ ^ (2 * a) :=
  (Nat.factorial_le_pow n).trans (pow_le_two_pow_delta_pow hδ (le_two_pow_of_le_delta_pow hn) hn (by omega))

theorem intermediate_bounds_of_final_bound (δ K : ℕ) (hδ : 1024 ≤ δ) (hK1 : 1 ≤ K) (hK : K ≤ δ) :
    K * (10 * (δ ^ 86 * (20 * δ ^ 63 * K) ^ 9 + 1)) ≤ δ ^ 673 ∧
    10 * (δ ^ 86 * (20 * δ ^ 63 * K) ^ 9 + 1) + δ ^ 63 * (K * (10 * (δ ^ 86 * (20 * δ ^ 63 * K) ^ 9 + 1))) + 1 ≤
      (20 * δ ^ 63 * K) * (δ ^ 86 * (20 * δ ^ 63 * K) ^ 9 + 1) ∧
    10 * K * δ ^ 86 * (20 * δ ^ 63 * K) ^ 8 < δ ^ 86 * (20 * δ ^ 63 * K) ^ 9 + 1 ∧
    δ ^ 86 * (20 * δ ^ 63 * K) ^ 9 + 1 ≤ δ ^ 673 := by
  set A := 20 * δ ^ 63 * K with hA
  have hOneLeDeltaPow : 1 ≤ δ ^ 63 := Nat.one_le_pow _ _ (by omega)
  have hA1 : 20 * K ≤ A := by rw [hA]; nlinarith
  have hALeDeltaPow : A ≤ 20 * δ ^ 64 := by rw [hA, pow_succ]; nlinarith
  have hTwentyPowLeDeltaPow : 20 ^ 10 ≤ δ ^ 5 := (show 20 ^ 10 ≤ 1024 ^ 5 by norm_num).trans (Nat.pow_le_pow_left hδ 5)
  have hAPowLe : A ^ 9 ≤ 20 ^ 9 * δ ^ 576 := by
    calc A ^ 9 ≤ (20 * δ ^ 64) ^ 9 := Nat.pow_le_pow_left hALeDeltaPow 9
      _ = _ := by ring
  have hpos : 1 ≤ δ ^ 86 * A ^ 9 := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hD1 : δ ^ 86 * A ^ 9 + 1 ≤ 2 * 20 ^ 9 * δ ^ 662 := by
    calc _ ≤ 2 * (δ ^ 86 * A ^ 9) := by omega
      _ ≤ 2 * (δ ^ 86 * (20 ^ 9 * δ ^ 576)) := by gcongr
      _ = _ := by ring
  have hDeltaPowMul : δ ^ 662 * δ ^ 6 = δ ^ 668 := by rw [← pow_add]
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc K * (10 * (δ ^ 86 * A ^ 9 + 1)) ≤ δ * (10 * (2 * 20 ^ 9 * δ ^ 662)) := by gcongr
      _ = 20 ^ 10 * δ ^ 663 := by ring
      _ ≤ δ ^ 5 * δ ^ 663 := by gcongr
      _ = δ ^ 668 := by rw [← pow_add]
      _ ≤ δ ^ 673 := Nat.pow_le_pow_right (by omega) (by omega)
  · have hX : 2 ≤ δ ^ 63 * K := by
      have : δ ≤ δ ^ 63 := Nat.le_self_pow (by norm_num) δ
      nlinarith
    set D := δ ^ 86 * A ^ 9 + 1 with hDDef
    have hD : 1 ≤ D := by omega
    have e2 : δ ^ 63 * (K * (10 * D)) = 10 * (δ ^ 63 * K * D) := by ring
    have hADFactor : A * D = 20 * (δ ^ 63 * K * D) := by rw [hA]; ring
    have h4 : 2 * D ≤ δ ^ 63 * K * D := Nat.mul_le_mul_right D hX
    rw [e2, hADFactor]; omega
  · calc 10 * K * δ ^ 86 * A ^ 8 < A * δ ^ 86 * A ^ 8 + 1 := by
          have : 0 < δ ^ 86 * A ^ 8 := by positivity
          nlinarith
      _ = _ := by ring
  · calc _ ≤ 2 * 20 ^ 9 * δ ^ 662 := hD1
      _ ≤ 20 ^ 10 * δ ^ 662 := by gcongr; norm_num
      _ ≤ δ ^ 5 * δ ^ 662 := by gcongr
      _ = δ ^ 667 := by rw [← pow_add]
      _ ≤ δ ^ 673 := Nat.pow_le_pow_right (by omega) (by omega)

theorem kernel_constraint_count_lt_box_card (δ K z ρ : ℕ) (hδ : 1024 ≤ δ) (hK1 : 1 ≤ K) (hK : K ≤ δ) (hz2 : 2 ≤ z) (hz : z ≤ 10)
    (hρ : ρ ≤ δ ^ 86) :
    K * (10 * (δ ^ 86 * (20 * δ ^ 63 * K) ^ 9 + 1)) * ρ *
      (10 * (δ ^ 86 * (20 * δ ^ 63 * K) ^ 9 + 1) + δ ^ 63 * (K * (10 * (δ ^ 86 * (20 * δ ^ 63 * K) ^ 9 + 1))) + 1) ^ (z - 2) <
      (δ ^ 86 * (20 * δ ^ 63 * K) ^ 9 + 1) ^ z := by
  obtain ⟨-, h2, h3, -⟩ := intermediate_bounds_of_final_bound δ K hδ hK1 hK
  set A := 20 * δ ^ 63 * K
  set D1 := δ ^ 86 * A ^ 9 + 1
  have hA : 1 ≤ A := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hD : 0 < D1 := by positivity
  calc _ ≤ (10 * K * D1) * δ ^ 86 * (A * D1) ^ (z - 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul (le_of_eq (by ring)) hρ) (Nat.pow_le_pow_left h2 _)
    _ = (10 * K * δ ^ 86 * A ^ (z - 2)) * D1 ^ (z - 1) := by
        rw [mul_pow, show z - 1 = (z - 2) + 1 by omega, pow_succ]; ring
    _ ≤ (10 * K * δ ^ 86 * A ^ 8) * D1 ^ (z - 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hA (by omega)))
    _ < D1 * D1 ^ (z - 1) := Nat.mul_lt_mul_of_pos_right h3 (by positivity)
    _ = D1 ^ z := by rw [← pow_succ']; congr 1; omega

end Num

section AuxiliaryResults4

theorem support_C_mul_of_ne_zero (n : ℤ) (hn : n ≠ 0) (p : TenVarPoly) : (C n * p).support = p.support := by
  ext m
  rw [MvPolynomial.mem_support_iff, MvPolynomial.mem_support_iff, coeff_C_mul]
  exact not_congr ⟨fun h => (mul_eq_zero.1 h).resolve_left hn, fun h => by rw [h, mul_zero]⟩

theorem total_degree_C_mul_of_ne_zero (n : ℤ) (hn : n ≠ 0) (p : TenVarPoly) : (C n * p).totalDegree = p.totalDegree := by
  simp only [totalDegree, support_C_mul_of_ne_zero n hn]

theorem is_lead_output_C_mul (j : Fin 10) (n : ℤ) (hn : n ≠ 0) (p : TenVarPoly) (h : IsLeadingNonconstant j p) : IsLeadingNonconstant j (C n * p) := by
  refine ⟨⟨by rw [vars_C_mul n hn]; exact h.1.1, ?_⟩, by rw [total_degree_C_mul_of_ne_zero n hn]; exact h.2⟩
  rw [total_degree_C_mul_of_ne_zero n hn, coeff_C_mul]; exact mul_ne_zero hn h.1.2

theorem total_degree_le_one_of_homogeneous (p : TenVarPoly) (h : p.IsHomogeneous 1) : p.totalDegree ≤ 1 := by
  by_cases hp : p = 0
  · simp [hp]
  · exact (h.totalDegree hp).le

variable (j : Fin 10) (c : Fin 10 → ℕ) (b : ℕ) (hc : ∀ i, c i ≤ b)
include hc

theorem totalDegree_shear_eq (H : TenVarPoly) : (bind₁ (shearMap j c) H).totalDegree = H.totalDegree :=
  (noetherian_points 10 j c b hc H).1

theorem total_degree_inverse_shear (H : TenVarPoly) : (bind₁ (shearInverse2 j c) H).totalDegree = H.totalDegree :=
  (noetherian_points 10 j c b hc H).2.1

theorem coeffNorm_shear_le2 (H : TenVarPoly) : mvPolynomialCoeffNorm (bind₁ (shearMap j c) H) ≤ mvPolynomialCoeffNorm H * (b + 1) ^ H.totalDegree :=
  (noetherian_points 10 j c b hc H).2.2.1

theorem inverse_shear_coeff_norm_le (H : TenVarPoly) : mvPolynomialCoeffNorm (bind₁ (shearInverse2 j c) H) ≤ mvPolynomialCoeffNorm H * (b + 1) ^ H.totalDegree :=
  (noetherian_points 10 j c b hc H).2.2.2.1

theorem shear_after_inverse_shear (H : TenVarPoly) : bind₁ (shearMap j c) (bind₁ (shearInverse2 j c) H) = H :=
  (noetherian_points 10 j c b hc H).2.2.2.2.1

theorem inverse_shear_after_shear (H : TenVarPoly) : bind₁ (shearInverse2 j c) (bind₁ (shearMap j c) H) = H :=
  (noetherian_points 10 j c b hc H).2.2.2.2.2.1

theorem is_lead_output_shear_of_lt (j' : Fin 10) (hj : j < j') (H : TenVarPoly) (h : IsLeadingNonconstant j' H) : IsLeadingNonconstant j' (bind₁ (shearMap j c) H) :=
  ⟨((noetherian_points 10 j c b hc H).2.2.2.2.2.2 j' hj).1 h.1, by rw [totalDegree_shear_eq j c b hc]; exact h.2⟩

theorem coeff_degree_bound_map_shear (P : Polynomial TenVarPoly) {a b' : ℕ} (h : LatticeExpression P a b') :
    LatticeExpression (P.map (bind₁ (shearMap j c) : TenVarPoly →ₐ[ℤ] TenVarPoly).toRingHom) a b' :=
  coeff_degree_bound_map _ (fun p => (totalDegree_shear_eq j c b hc p).le) h

theorem poly_coeff_norm_map_shear_le (P : Polynomial TenVarPoly) (D : ℕ) (h : LatticeExpression P D 0) :
    dominanceTransferBound (P.map (bind₁ (shearMap j c) : TenVarPoly →ₐ[ℤ] TenVarPoly).toRingHom) ≤ dominanceTransferBound P * (b + 1) ^ D :=
  poly_coeff_norm_map_le _ P D _ (fun a ha => (coeffNorm_shear_le2 j c b hc a).trans
    (Nat.mul_le_mul le_rfl (Nat.pow_le_pow_right (by omega) ha))) (fun n => by simpa using h n)

theorem aeval_shear_at_inverse_shear {F : Type*} [Field F] (ξ : Fin 10 → F) (i : Fin 10) :
    aeval (fun i => aeval ξ (shearInverse2 j c i)) (shearMap j c i) = ξ i := by
  rw [← aeval_bind₁ ξ (shearInverse2 j c), show shearMap j c i = bind₁ (shearMap j c) (X i) by simp,
    inverse_shear_after_shear j c b hc]
  simp

end AuxiliaryResults4

theorem elimination_coeff_zero (lam : Fin 10 → TenVarPoly) (μ T' c : ℕ) (N weightAt : Polynomial TenVarPoly) (α β' : TenVarPoly) :
    (combinedEliminationPolynomial lam μ T' c N weightAt α β').coeff 0 =
      C (((T' + μ).factorial ^ weightAt.natDegree : ℕ) : ℤ) * (α * N.coeff 0 + β' * weightAt.leadingCoeff) := by
  unfold combinedEliminationPolynomial
  rw [Finset.sum_range_succ']
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff, mul_pow,
    pow_zero, mul_one, Nat.sub_zero, Polynomial.coeff_C_zero, Polynomial.leadingCoeff]
  have h0 : ∀ (i : ℕ) (p : Polynomial TenVarPoly), (Polynomial.X ^ (i + 1) * p).coeff 0 = 0 := fun i p => by
    rw [Polynomial.coeff_X_pow_mul', if_neg (by omega)]
  simp only [h0, mul_zero, Finset.sum_const_zero, zero_add]
  ring

end
end CyclicIsogenyBounds.X.KernelTestConstruction
