/- Reading edition
Computes weights of powers of zeroth-coordinate variables, identifies Frobenius lifts of
variables, and shows coefficient powers lie in the relation space, proving power transfer
for factor relations.
-/

import P.NumberFields.W.WittFactorExtensionVanishingCriteria

noncomputable section
namespace ArithmeticCore.NumberFields.PositivelyHomogeneous.FactorExtension
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

namespace FactorRelationPowerTransfer

section degrees
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

omit [Fact p.Prime] in
theorem index_weight_X_pow {v : CoordIndex dep} {k : ℕ} {a : WittMultiIndex dep} (ha : a ∈ ((X v ^ k : CoordPolynomial K dep)).support) :
    indexWeight p 1 a = k * coordWeight p v := by
  classical
  rw [X_pow_eq_monomial] at ha
  have := support_monomial_subset ha
  rw [Finset.mem_singleton] at this
  subst this
  simp [indexWeight, Finsupp.weight_apply, Finsupp.sum_single_index]

theorem mem_weight_at_most_of_le30 {γ γ' : ℝ} (h : γ ≤ γ') {Q : CoordPolynomial K dep} (hQ : Q ∈ weightAtMost p dep K 1 γ) : Q ∈ weightAtMost p dep K 1 γ' :=
  mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 hQ a ha).trans h

def zeroCoordIndex9 {n : ℕ} (hn : 0 < n) (l : ι) : CoordIndex fun _ : ι => n := ⟨(l, 0), hn⟩

theorem prime_pow_mul_zeroth_weight {n : ℕ} (hn : 0 < n) (l : ι) :
    ((p ^ (n - 1) : ℕ) : ℝ) * coordWeight p (zeroCoordIndex9 hn l) = 1 := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpn : (p : ℝ) ^ n = (p : ℝ) ^ (n - 1) * p := by
    rw [← pow_succ]; congr 1; omega
  simp only [coordWeight, zeroCoordIndex9, Nat.cast_pow, hpn, zero_add, pow_one]
  field_simp

theorem zeroth_coord_pow_index_weight {n : ℕ} (hn : 0 < n) (l : ι) (t : ℕ) {a : WittMultiIndex fun _ : ι => n}
    (ha : a ∈ ((X (zeroCoordIndex9 hn l) ^ (p ^ (n - 1) * t) : CoordPolynomial K fun _ : ι => n)).support) : indexWeight p 1 a = t := by
  rw [index_weight_X_pow ha, Nat.cast_mul, mul_comm ((p ^ (n - 1) : ℕ) : ℝ), mul_assoc, prime_pow_mul_zeroth_weight, mul_one]

theorem zeroth_coord_pow_mem_weight_one2 {n : ℕ} (hn : 0 < n) (l : ι) :
    (X (zeroCoordIndex9 hn l) ^ p ^ (n - 1) : CoordPolynomial K fun _ : ι => n) ∈ weightAtMost p (fun _ : ι => n) K 1 1 := by
  refine mem_weightAtMost_iff.2 fun a ha => ?_
  rw [← mul_one (p ^ (n - 1))] at ha
  rw [zeroth_coord_pow_index_weight hn l 1 ha, Nat.cast_one]
end degrees

variable {p : ℕ} [Fact p.Prime] {ν κ : Type} {n : ℕ}

theorem witt_eval_x_eq_zero_coord_pow (hn : 0 < n) (l : ν) :
    wittFrobeniusSubstitution p (fun _ : ν => n) (PrimeCoordinates.PrimeFieldClosure p) (X l) = X (zeroCoordIndex9 hn l) ^ p ^ (n - 1) := by
  simp [wittFrobeniusSubstitution, wittVariables, zeroCoordIndex9, hn]

theorem coeff_zero_eval_linear_sub_product (hn : 0 < n) (m : ResidueClosureWittVectors p) (a b c : ν) :
    (eval₂ (WittVector.map C) (wittVariables p (fun _ : ν => n) (PrimeCoordinates.PrimeFieldClosure p)) (C m * X a - X b * X c)).coeff 0 =
      C (m.coeff 0) * X (zeroCoordIndex9 hn a) - X (zeroCoordIndex9 hn b) * X (zeroCoordIndex9 hn c) := by
  change WittVector.constantCoeff _ = _
  simp only [eval₂_sub, eval₂_mul, eval₂_C, eval₂_X, map_sub, map_mul]
  simp [WittVector.map_coeff, wittVariables, zeroCoordIndex9, hn]

theorem nat_cast_mul_mem_weight_at_most {γ : ℝ} (N : ℕ) {Q : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : ν => n}
    (hQ : Q ∈ weightAtMost p (fun _ : ν => n) (PrimeCoordinates.PrimeFieldClosure p) 1 γ) :
    (N : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : ν => n) * Q ∈ weightAtMost p (fun _ : ν => n) (PrimeCoordinates.PrimeFieldClosure p) 1 γ := by
  rw [← nsmul_eq_mul]
  exact nsmul_mem hQ N

theorem coeff_zero_frobenius_pow_mem_relation (hn : 0 < n) (r : CoordinateFamily p κ (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : ν => n)) (i : κ) {t k' : ℕ}
    (ht : 1 ≤ t) (htLe3 : t ≤ k') : ((r i).coeff 0 ^ p ^ (n - 1)) ^ t ∈ relationSpace p (PrimeCoordinates.PrimeFieldClosure p) n k' r := by
  rw [← pow_mul, relationSpace]
  refine ⟨X (zeroCoordIndex9 hn i) ^ (p ^ (n - 1) * t), ⟨mem_weightedDegGeOne.2 fun a ha => ?_, mem_weightAtMost_iff.2 fun a ha => ?_⟩, ?_⟩
  · rw [zeroth_coord_pow_index_weight hn i t ha]; exact_mod_cast ht
  · rw [zeroth_coord_pow_index_weight hn i t ha]; exact_mod_cast htLe3
  · change ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : κ => n) r (X (zeroCoordIndex9 hn i) ^ _) = _
    rw [map_pow, ev, aeval_X]
    rfl

end FactorRelationPowerTransfer

open FactorRelationPowerTransfer in
theorem transfer_frobenius_power_mod_relation : FactorRelationPowerTransfer := by
  intro p _ ν κ n k k' g r i m a b c hn hm hgk hk hr
  rw [witt_eval_x_eq_zero_coord_pow hn a, witt_eval_x_eq_zero_coord_pow hn b]
  have hR : (r i).coeff 0 = C (m.coeff 0) * X (zeroCoordIndex9 hn a) - X (zeroCoordIndex9 hn b) * X (zeroCoordIndex9 hn c) := by
    rw [hr, coeff_zero_eval_linear_sub_product hn]
  have hm0 : m.coeff 0 ≠ 0 := (hm.map WittVector.constantCoeff).ne_zero
  have hc0 : m.coeff 0 ^ p ^ (n - 1) ≠ 0 := pow_ne_zero _ hm0
  have hCoeffZero : (r i).coeff 0 ^ p ^ (n - 1) = C (m.coeff 0 ^ p ^ (n - 1)) * X (zeroCoordIndex9 hn a) ^ p ^ (n - 1) -
      X (zeroCoordIndex9 hn b) ^ p ^ (n - 1) * X (zeroCoordIndex9 hn c) ^ p ^ (n - 1) := by
    rw [hR, sub_pow_char_pow, mul_pow, mul_pow, map_pow]
  have hA : X (zeroCoordIndex9 hn a) ^ p ^ (n - 1) = C (m.coeff 0 ^ p ^ (n - 1))⁻¹ *
      ((r i).coeff 0 ^ p ^ (n - 1) + X (zeroCoordIndex9 hn b) ^ p ^ (n - 1) * X (zeroCoordIndex9 hn c) ^ p ^ (n - 1)) := by
    rw [hCoeffZero, sub_add_cancel, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hc0, C_1, one_mul]
  rw [Submodule.mul_le]
  intro x hx y hy
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hx
  rw [smul_mul_assoc]
  refine Submodule.smul_mem _ s ?_
  rw [hA, mul_pow, ← map_pow, mul_assoc, ← smul_eq_C_mul, add_pow, Finset.sum_mul]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun t ht => ?_)
  have htLeG : t ≤ g := Nat.lt_succ_iff.1 (Finset.mem_range.1 ht)
  have hb := zeroth_coord_pow_mem_weight_one2 (p := p) (K := PrimeCoordinates.PrimeFieldClosure p) hn b
  have hc := zeroth_coord_pow_mem_weight_one2 (p := p) (K := PrimeCoordinates.PrimeFieldClosure p) hn c
  rcases Nat.eq_zero_or_pos t with rfl | hScalarCondition
  · rw [pow_zero, one_mul, Nat.sub_zero, mul_pow, show ∀ u v w z : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ν => n),
      u * v * w * z = u * (w * v * z) from fun u v w z => by ring]
    refine Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)) ?_
    refine mem_weight_at_most_of_le30 ?_ (mul_mem_weightAtMost (nat_cast_mul_mem_weight_at_most _ (pow_mem_weight_le hc g)) hy)
    have : g + k ≤ k' := by omega
    have : ((g + k : ℕ) : ℝ) ≤ k' := by exact_mod_cast this
    push_cast at this
    linarith
  · rw [show ∀ u v w z : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ν => n),
      u * v * w * z = u * (w * v * z) from fun u v w z => by ring]
    refine Submodule.mul_mem_mul (Submodule.mem_sup_right (coeff_zero_frobenius_pow_mem_relation hn r i hScalarCondition (k' := k') (by omega))) ?_
    refine mem_weight_at_most_of_le30 ?_ (mul_mem_weightAtMost (nat_cast_mul_mem_weight_at_most _ (pow_mem_weight_le (mul_mem_weightAtMost hb hc) (g - t))) hy)
    have : (g - t) * 2 + k ≤ k' := by omega
    have : (((g - t) * 2 + k : ℕ) : ℝ) ≤ k' := by exact_mod_cast this
    push_cast [Nat.cast_sub htLeG] at this ⊢
    linarith
end ArithmeticCore.NumberFields.PositivelyHomogeneous.FactorExtension
