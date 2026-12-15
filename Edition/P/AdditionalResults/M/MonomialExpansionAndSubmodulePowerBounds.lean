/- Reading edition
Proves algebraic identities and submodule-power membership bounds for weighted products,
together with degree bounds on monomial exponents and the expansion of a scaled polynomial
evaluation into monomials.
-/

import Mathlib

set_option autoImplicit false
namespace UniformBounds2.GeneralTypeDescentAndProducts
open Submodule
variable {Ω R : Type} [Field Ω] [Field R] [Algebra Ω R]

theorem field_identity_rearrange {t₁ t₂ t₃ d sz sizeFactor4 scaleElem leadFactor xl xA xM xFactor eB eFactor P G H v o ω : R} (d0 : d ≠ 0) (s0 : scaleElem ≠ 0) (hGNeZero9 : G ≠ 0) (hoNeZero : o ≠ 0) (w0 : ω ≠ 0) (e : scaleElem * (H * G) = eB * eFactor * o) :
    t₁ * t₂ * t₃ * (sz * sizeFactor4) * (leadFactor * xl * xA * xM * xFactor) * v / (o * ω) * (P * H * ω) = t₁ * (sz * (t₂ * (leadFactor * sizeFactor4 / scaleElem * (xl * eFactor) * (xA * eB * (xM * P / (d * G))) * v * xFactor))) * (t₃ * d) := by
  have a : (o * ω)⁻¹ * (H * ω) = scaleElem⁻¹ * (eB * eFactor) * ((d * G)⁻¹ * d) := by
    field_simp
    linear_combination e
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  generalize (o * ω)⁻¹ = i₁, scaleElem⁻¹ = i₂, (d * G)⁻¹ = i₃ at a ⊢
  linear_combination (t₁ * t₂ * t₃ * sz * sizeFactor4 * leadFactor * xl * xA * xM * xFactor * v * P) * a

theorem power_mem_span_product {S V : Submodule Ω R} {θ d s scaleElem X E v P G H Y ω : R} {l N m c a q j J A B Q : ℕ} (tr : span Ω {θ} * V ≤ S ^ c) (d0 : d ≠ 0) (m0 : 0 < m) (ha : a = l + 2 + N)
    (hQ : Q = m * (c * a + 1) * j) (hIndexJ : J + m * c * q = (m * (c * a + 1) - 1) * j + 1) (hq : m * q ≤ a * j) (hB : B ≤ j) (hA : A + m * (c * a + 1) * q ≤ Q + 1)
    (ms : s ∈ S) (hXMem18 : X ∈ V) (hXPowMem : X ^ l * E ∈ V ^ l) (hXsMem : X * s / scaleElem ∈ V) (mv : v ∈ V ^ N) (s0 : scaleElem ≠ 0) (hScaleEq29 : scaleElem = E * (ω / Y) ^ m) (hHGEq : H * G = Y ^ Q)
    (hMainMem : X ^ A * E ^ B * (X ^ (m * (c * a + 1) * q) * P / (d * G)) ∈ V ^ A) :
    (θ ^ a * s * X ^ (l + 2) * v / ω) ^ (Q + 1) * (P * H * ω) ∈ (span Ω {θ ^ a} * S * V ^ a) ^ J * span Ω {θ ^ (m * (c * a + 1) * q) * d} := by
  obtain ⟨w0, hDenNeZero⟩ := div_ne_zero_iff.1 ((pow_ne_zero_iff m0.ne').1 (right_ne_zero_of_mul (hScaleEq29.symm.trans_ne s0)))
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero m0.ne'
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hq
  obtain ⟨w', hw⟩ := Nat.exists_eq_add_of_le (hB.trans (Nat.le_mul_of_pos_left j (c * a).succ_pos))
  rw [show (m + 1) * (c * a + 1) - 1 = m * (c * a + 1) + c * a from Nat.sub_eq_of_eq_add (by ring)] at hIndexJ
  rw [Nat.succ_eq_add_one] at hw
  generalize hM : (m + 1) * (c * a + 1) * q = M at *
  have hQEq : Q = (m + 1) * (B + w') := by rw [hQ, mul_assoc, hw]
  have hJEq : J = m * (B + w') + 1 + c * r := by
    zify at hIndexJ hr hw ⊢
    linear_combination hIndexJ + m * hw + c * hr
  have f670928 : Q + 1 = m * (B + w') + 1 + (B + w') := by rw [hQEq]; ring
  have hAQEq : a * (Q + 1) = a * J + r + M := by
    zify at hJEq f670928 hr hw hM ⊢
    linear_combination a * f670928 - a * hJEq - a * hw + (c * a + 1) * hr + hM
  obtain ⟨n, hn⟩ : ∃ n, (l + 2) * (Q + 1) = B + w' + l * w' + A + M + n := Nat.exists_eq_add_of_le (by
    have : w' ≤ Q + 1 := by omega
    nlinarith [Nat.mul_le_mul_left l this, Nat.zero_le (m * (B + w'))])
  have hRAJEq : r + a * J = B + w' + l * w' + A + N * (Q + 1) + n := by
    zify at hAQEq hn ha ⊢
    linear_combination hn - hAQEq + (Q + 1) * ha
  have e₁ : (θ ^ a) ^ (Q + 1) = (θ ^ a) ^ J * θ ^ r * θ ^ M := by rw [← pow_mul, hAQEq, pow_add, pow_add, pow_mul]
  have e₃ : (X ^ (l + 2)) ^ (Q + 1) = X ^ (B + w') * (X ^ l) ^ w' * X ^ A * X ^ M * X ^ n := by rw [← pow_mul, hn, pow_add, pow_add, pow_add, pow_add _ (B + w'), pow_mul]
  have e₅ : scaleElem ^ (B + w') * (H * G) = E ^ B * E ^ w' * ω ^ Q := by
    rw [hHGEq, hScaleEq29, mul_pow, ← pow_mul, ← hQEq, div_pow, mul_assoc, div_mul_cancel₀ _ (pow_ne_zero Q hDenNeZero), pow_add]
  have hProdMem4 : (X * s / scaleElem) ^ (B + w') * (X ^ l * E) ^ w' * (X ^ A * E ^ B * (X ^ M * P / (d * G))) * v ^ (Q + 1) * X ^ n ∈ V ^ (r + a * J) := by
    rw [hRAJEq, pow_add V, pow_add V, pow_add V, pow_add V (B + w'), pow_mul V, pow_mul V]
    exact mul_mem_mul (mul_mem_mul (mul_mem_mul (mul_mem_mul (pow_mem_pow _ hXsMem _) (pow_mem_pow _ hXPowMem _)) hMainMem) (pow_mem_pow _ mv _)) (pow_mem_pow _ hXMem18 _)
  have le : span Ω {θ} ^ r * V ^ (r + a * J) ≤ (S ^ c) ^ r * V ^ (a * J) := by
    rw [pow_add, ← mul_assoc, ← mul_pow]
    exact mul_le_mul' (pow_le_pow_left' tr r) le_rfl
  have eT : (span Ω {θ ^ a} * S * V ^ a) ^ J = span Ω {θ ^ a} ^ J * (S ^ (m * (B + w') + 1) * ((S ^ c) ^ r * V ^ (a * J))) := by
    rw [mul_pow, mul_pow, ← pow_mul V, ← pow_mul S, ← mul_assoc (S ^ _), ← pow_add, ← hJEq, mul_assoc]
  rw [div_pow, mul_pow, mul_pow] at hProdMem4
  rw [eT, div_pow, mul_pow, mul_pow, mul_pow, e₁, e₃, pow_succ ω, show s ^ (Q + 1) = s ^ (m * (B + w') + 1) * s ^ (B + w') by rw [f670928, pow_add],
    field_identity_rearrange d0 (pow_ne_zero _ s0) (right_ne_zero_of_mul (hHGEq.trans_ne (pow_ne_zero Q hDenNeZero))) (pow_ne_zero Q w0) w0 e₅]
  exact mul_mem_mul (mul_mem_mul (pow_mem_pow _ (mem_span_singleton_self _) _) (mul_mem_mul (pow_mem_pow _ ms _)
    (le (mul_mem_mul (pow_mem_pow _ (mem_span_singleton_self _) _) hProdMem4)))) (mem_span_singleton_self _)
theorem exponent_le_of_totalDegree_lt {κ : Type} {P : MvPolynomial κ Ω} {q : ℕ} (l : P.totalDegree < q + 1) {γ : κ →₀ ℕ} (m : γ ∈ P.support) (i : κ) : γ i ≤ q :=
  Nat.lt_succ_iff.1 (((MvPolynomial.monomial_le_degreeOf i m).trans (MvPolynomial.degreeOf_le_totalDegree P i)).trans_lt l)
theorem smul_aeval_mul_prod_pow_eq_sum {κ : Type} [Fintype κ] (P : MvPolynomial κ Ω) (u : κ → R) (n : κ → ℕ) (c : Ω) :
    c • (MvPolynomial.aeval u P * ∏ b, u b ^ n b) = ∑ γ ∈ P.support, (c * P.coeff γ) • ∏ b, u b ^ (γ b + n b) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  simp only [pow_add, Finset.prod_mul_distrib, Algebra.smul_def, map_mul]
  ring
theorem add_sub_mod_ne {a b q : ℕ} (ha : a ≤ q) (hb : b ≤ q) (n : a ≠ b) : (a + (q - b)) % (q + 1) ≠ q := by
  rcases lt_or_gt_of_ne n with r | r
  · rw [Nat.mod_eq_of_lt] <;> omega
  · rw [Nat.mod_eq_sub_mod, Nat.mod_eq_of_lt] <;> omega
end UniformBounds2.GeneralTypeDescentAndProducts
