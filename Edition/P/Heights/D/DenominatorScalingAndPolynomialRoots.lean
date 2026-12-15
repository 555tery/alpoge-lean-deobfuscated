/- Reading edition
Combines logarithmic estimates with denominator scaling, preservation of separability, and
transport of polynomial roots through integral normalization.
-/

import Mathlib
set_option autoImplicit false

namespace CanonicalHeights2.P.DenominatorScaling
open Polynomial

theorem exists_aux_bound_of_ack_estimates {G x : ℕ} (h : G + 16 ≤ x) : 2000 * (G + (G + 1) * ((G + 1) * 4 ^ 2) ^ G + 4 ^ G * 4 ^ G + 2) ^ 10 * ((G + 2) ^ ((G + 1) * ((G + 1) * 4 ^ 2) ^ G)) ^ 2 ≤
    (x ^ x ^ x ^ x ^ x).factorial := by
  have x1 : 1 < x := by omega
  have a : (G + 1) * ((G + 1) * 4 ^ 2) ^ G ≤ x ^ (2 * x) := by
    refine (Nat.mul_le_mul (show G + 1 ≤ x by omega) (Nat.pow_le_pow_left (Nat.mul_le_mul (show G + 1 ≤ x by omega) (show 4 ^ 2 ≤ x by omega)) G)).trans ?_
    rw [← sq, ← pow_mul, ← pow_succ']
    exact Nat.pow_le_pow_right x1.le (by omega)
  have b : 4 ^ G * 4 ^ G ≤ x ^ (2 * x) := by
    rw [← mul_pow]
    exact (Nat.pow_le_pow_left (show 4 * 4 ≤ x by omega) G).trans (Nat.pow_le_pow_right x1.le (by omega))
  have c : x ≤ x ^ (2 * x) := Nat.le_self_pow (by omega) x
  have d : x * x ^ (2 * x) ≤ x ^ x ^ x ^ x := by
    rw [← pow_succ']
    refine Nat.pow_le_pow_right x1.le (le_trans ?_ (Nat.pow_le_pow_right x1.le (x1.trans (Nat.lt_pow_self x1))))
    show 2 * x + 1 ≤ x ^ 2
    nlinarith
  refine le_trans ?_ ((Nat.pow_le_pow_right x1.le d).trans (Nat.self_le_factorial _))
  generalize (G + 1) * ((G + 1) * 4 ^ 2) ^ G = δ at a ⊢
  generalize 4 ^ G * 4 ^ G = s at b ⊢
  generalize x ^ (2 * x) = w at a b c ⊢
  have e1 : 2000 ≤ x ^ 3 := le_trans (by norm_num) (Nat.pow_le_pow_left (show 16 ≤ x by omega) 3)
  have e2 : G + δ + s + 2 ≤ x ^ (w + 1) := by
    rw [pow_succ']
    exact le_trans (show _ ≤ 4 * w by omega) (Nat.mul_le_mul (by omega) (Nat.lt_pow_self x1).le)
  have hPowLe2 : (G + 2) ^ δ ≤ x ^ w := (Nat.pow_le_pow_left (by omega) δ).trans (Nat.pow_le_pow_right x1.le a)
  refine (Nat.mul_le_mul (Nat.mul_le_mul e1 (Nat.pow_le_pow_left e2 10)) (Nat.pow_le_pow_left hPowLe2 2)).trans ?_
  rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
  exact Nat.pow_le_pow_right x1.le (le_trans (show _ ≤ 13 * w by omega) (Nat.mul_le_mul_right w (by omega)))

theorem log_scaled_denominator_le {G δ s D T m n : ℕ} {h : ℝ} (hDPos12 : 0 < D) (h0 : 0 ≤ h) (m0 : m ≠ 0) (n0 : n ≠ 0) (hT : 2000 * (G + δ + s + 2) ^ 10 * ((G + 2) ^ δ) ^ 2 ≤ T)
    (hm : Real.log m ≤ s * (D * (2 * h))) (hn : Real.log n ≤ ((G + δ + s + D : ℕ) + 2) ^ 9 * (1 + 2 * ((G + 2) ^ δ * ((G + 2) ^ δ * D + δ * h)))) :
    Real.log ((4 ^ G * m ^ 2 * n : ℕ) : ℝ) ≤ T * D ^ 12 * (1 + h) := by
  have hT' : (2000 : ℝ) * (G + δ + s + 2) ^ 10 * ((G + 2) ^ δ) ^ 2 ≤ T := by exact_mod_cast hT
  have hGNonneg : (0 : ℝ) ≤ G := Nat.cast_nonneg _
  have δ0 : (0 : ℝ) ≤ δ := Nat.cast_nonneg _
  have s0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have D1 : (1 : ℝ) ≤ D := by exact_mod_cast hDPos12
  have hOneLePow : (1 : ℝ) ≤ (G + 2) ^ δ := one_le_pow₀ (by linarith)
  have hLogFourLe := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
  push_cast at hn ⊢
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  generalize ((G : ℝ) + 2) ^ δ = E at *
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = G + δ + s + 2 := ⟨_, rfl⟩
  rw [← hc] at hT'
  rw [show (G : ℝ) + δ + s + D + 2 = c + D by rw [hc]; ring] at hn
  have c1 : 1 ≤ c := by linarith
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = c * D * (1 + h) := ⟨_, rfl⟩
  have hCLe : c ≤ c * D := le_mul_of_one_le_right (by linarith) D1
  have hDLe : (D : ℝ) ≤ c * D := le_mul_of_one_le_left (by linarith) c1
  have u1 : c * D ≤ u := by rw [hu]; exact le_mul_of_one_le_right (by linarith) (by linarith)
  have hCDHLe : c * D * h ≤ u := by rw [hu]; nlinarith
  have a1 : G * Real.log 4 ≤ 3 * u := by nlinarith
  have a2 : s * (D * (2 * h)) ≤ 2 * u := by nlinarith [mul_le_mul_of_nonneg_right (show (s : ℝ) ≤ c by linarith) (show 0 ≤ D * h by positivity)]
  have a3 : E * D + δ * h ≤ E * u := by
    have : δ * h ≤ E * (c * D * h) := le_trans (mul_le_mul_of_nonneg_right (by linarith) h0) (le_mul_of_one_le_left (by positivity) hOneLePow)
    have : E * D ≤ E * (c * D) := mul_le_mul_of_nonneg_left hDLe (by linarith)
    rw [hu]; linarith
  have E2 : 1 ≤ E ^ 2 := one_le_pow₀ hOneLePow
  have hBoundE : 1 + 2 * (E * (E * D + δ * h)) ≤ 3 * (E ^ 2 * u) := by nlinarith [mul_le_mul_of_nonneg_left a3 (show 0 ≤ E by linarith)]
  have hPowLe : (c + D) ^ 9 ≤ (2 * (c * D)) ^ 9 := pow_le_pow_left₀ (by linarith) (by linarith) 9
  have hnBound := hn.trans (mul_le_mul hPowLe hBoundE (by positivity) (by positivity))
  have a7 : u ≤ (c * D) ^ 9 * (E ^ 2 * u) := le_trans (le_mul_of_one_le_left (by linarith) E2) (le_mul_of_one_le_left (mul_nonneg (by linarith) (by linarith)) (one_le_pow₀ (by linarith)))
  have hFinal : 2000 * ((c * D) ^ 9 * (E ^ 2 * u)) ≤ T * D ^ 12 * (1 + h) := by
    rw [show 2000 * ((c * D) ^ 9 * (E ^ 2 * u)) = 2000 * c ^ 10 * E ^ 2 * D ^ 10 * (1 + h) by rw [hu]; ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hT' (pow_le_pow_right₀ D1 (by norm_num)) (by positivity) (Nat.cast_nonneg _)) (by linarith)
  rw [mul_pow] at hnBound
  generalize (c * D) ^ 9 = p at hnBound a7 hFinal
  push_cast
  nlinarith

theorem nat_degree_pos_and_separable_C_mul {R : Type} [CommRing R] [IsDomain R] {P : R[X]} {d : R} (d0 : d ≠ 0) (h : 0 < P.natDegree ∧ (P.map (algebraMap R (FractionRing R))).Separable) :
    0 < (C d * P).natDegree ∧ ((C d * P).map (algebraMap R (FractionRing R))).Separable := by
  rw [natDegree_C_mul d0, Polynomial.map_mul, map_C]
  exact ⟨h.1, Separable.unit_mul (isUnit_C.2 (Ne.isUnit ((map_ne_zero_iff _ (IsFractionRing.injective R _)).2 d0))) h.2⟩

theorem exists_integral_scale_of_house_bound {L κ : Type} [Field L] [NumberField L] (y : κ → L) {a b : ℝ} (l : a ≤ b)
    (h : y ≠ 0 → ∃ d : L, d ≠ 0 ∧ ∀ i, IsIntegral ℤ (d * y i) ∧ NumberField.house (d * y i) ≤ Real.exp (2 * a)) :
    ∃ d : L, d ≠ 0 ∧ ∀ i, IsIntegral ℤ (d * y i) ∧ NumberField.house (d * y i) ≤ Real.exp (2 * b) := by
  by_cases e : y = 0
  · refine ⟨1, one_ne_zero, fun i => ?_⟩
    rw [e, Pi.zero_apply, mul_zero, NumberField.house, map_zero, norm_zero]
    exact ⟨isIntegral_zero, (Real.exp_pos _).le⟩
  · obtain ⟨d, d0, hd⟩ := h e
    exact ⟨d, d0, fun i => ⟨(hd i).1, (hd i).2.trans (Real.exp_le_exp.2 (by linarith))⟩⟩

theorem coordWeight {K : Type} [Field K] {c : K} {n : ℕ} (m : ℕ) (h : ∃ c', IsIntegral ℤ c' ∧ c * c' = n) : ∃ c', IsIntegral ℤ c' ∧ c * c' = (m * n : ℕ) := by
  obtain ⟨c', a, b⟩ := h
  exact ⟨m * c', (isIntegral_natCast m).mul a, by rw [mul_left_comm, b, Nat.cast_mul]⟩

theorem extendedGroupLaw {K ι : Type} [Field K] [Algebra K ℂ] [Fintype ι] {n : ℕ} (m : ℕ) {T : ι → K} {x : ι → ℂ} {w : ℂ} (h : n * w = ∑ a, T a • x a) :
    (n * m : ℕ) * w = ∑ a, ((m : K) * T a) • x a := by
  rw [Nat.cast_mul, mul_right_comm, h, Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ => by rw [mul_smul, Nat.cast_smul_eq_nsmul, nsmul_eq_mul, mul_comm]

theorem rep {L ι : Type} [Field L] (i : L →+* ℂ) {d : L} (d0 : d ≠ 0) {x : ι → L} {v : ι → ℂ} (h : ∃ κ : ℂ, κ ≠ 0 ∧ v = κ • (i ∘ x)) :
    ∃ κ : ℂ, κ ≠ 0 ∧ v = κ • fun b => i (d * x b) := by
  obtain ⟨κ, hKappa, rfl⟩ := h
  have := (map_ne_zero i).2 d0
  refine ⟨κ / i d, div_ne_zero hKappa this, funext fun b => ?_⟩
  simp only [Pi.smul_apply, Function.comp, smul_eq_mul, map_mul]
  field_simp

theorem rel {K L σ ι : Type} [Field K] [Field L] [Fintype ι] (f : L →+* K) (d : L) (v : ι → L) (p : ι → (MvPolynomial σ K)[X]) :
    ∑ m, C (MvPolynomial.C (f (d * v m))) * p m = C (MvPolynomial.C (f d)) * ∑ m, C (MvPolynomial.C (f (v m))) * p m := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ => by rw [map_mul, map_mul, map_mul, mul_assoc]

theorem exists_root_of_pow_eq {R S : Type} [CommRing R] [CommRing S] {P : R[X]} {d : R} (h : 0 < (C d * P).natDegree) (f : R →+* S) {x : S} (e : P.eval₂ f x = 0) :
    (C d * P).integralNormalization.eval₂ f (f (C d * P).leadingCoeff * x) = 0 := by
  rw [integralNormalization_eval₂_leadingCoeff_mul h, eval₂_mul, e, mul_zero, mul_zero]

end CanonicalHeights2.P.DenominatorScaling
