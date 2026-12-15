/- Reading edition
Uses a recurrence for powers of X modulo a monic polynomial to bound each remainder
coefficient by the exponent times the original coefficient bound plus one per step.
-/

module
public import P.Vojta.E.EffectiveAlgebraicDependenceBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Vojta.Size2

section TranscendenceBasisAlgSize
open MvPolynomial

private def coeffNorm {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem coeff_norm_eq_sum_of_support_subset {σ : Type} (P : MvPolynomial σ ℤ) {S : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ S) : coeffNorm P = ∑ a ∈ S, (P.coeff a).natAbs := by
  unfold coeffNorm
  refine Finset.sum_subset h fun a _ ha => ?_
  simp [MvPolynomial.notMem_support_iff.mp ha]

private theorem coeff_norm_add_le {σ : Type} (P Q : MvPolynomial σ ℤ) :
    coeffNorm (P + Q) ≤ coeffNorm P + coeffNorm Q := by
  classical
  rw [coeff_norm_eq_sum_of_support_subset (P + Q) (S := P.support ∪ Q.support) support_add,
    coeff_norm_eq_sum_of_support_subset P Finset.subset_union_left, coeff_norm_eq_sum_of_support_subset Q Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)

private theorem coeff_norm_neg3 {σ : Type} (P : MvPolynomial σ ℤ) : coeffNorm (-P) = coeffNorm P := by
  simp [coeffNorm, support_neg]

private theorem coeff_norm_monomial {σ : Type} (s : σ →₀ ℕ) (c : ℤ) : coeffNorm (monomial s c) = c.natAbs := by
  classical
  rw [coeff_norm_eq_sum_of_support_subset _ (S := {s}) support_monomial_subset]
  simp

private theorem coeff_norm_mul_le3 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    coeffNorm (P * Q) ≤ coeffNorm P * coeffNorm Q := by
  have hz : coeffNorm (0 : MvPolynomial σ ℤ) = 0 := by simp [coeffNorm]
  conv_lhs => rw [P.as_sum, Q.as_sum, Finset.sum_mul_sum]
  refine (Finset.le_sum_of_subadditive coeffNorm hz.le coeff_norm_add_le _ _).trans ?_
  refine (Finset.sum_le_sum fun a _ => Finset.le_sum_of_subadditive coeffNorm hz.le coeff_norm_add_le _ _).trans ?_
  simp only [monomial_mul_monomial, coeff_norm_monomial, Int.natAbs_mul]
  rw [coeffNorm, coeffNorm, Finset.sum_mul_sum]

private theorem bounded_zero {σ : Type} (b : ℕ) : Bounded2 b (0 : MvPolynomial σ ℤ) := by
  simp [Bounded2]

private theorem bounded_sub_mul {σ : Type} {b g : ℕ} {P c w : MvPolynomial σ ℤ} (hP : Bounded2 b P)
    (hc : Bounded2 b c) (hw : Bounded2 g w) : Bounded2 (b + g + 1) (P - c * w) := by
  refine ⟨(totalDegree_sub _ _).trans (max_le (by have := hP.1; omega) ?_), ?_⟩
  · exact (totalDegree_mul _ _).trans (by have := hc.1; have := hw.1; omega)
  · have h1 : coeffNorm (P - c * w) ≤ coeffNorm P + coeffNorm c * coeffNorm w := by
      rw [sub_eq_add_neg]
      exact (coeff_norm_add_le _ _).trans (by rw [coeff_norm_neg3]; exact Nat.add_le_add_left (coeff_norm_mul_le3 _ _) _)
    have h2 : coeffNorm c * coeffNorm w ≤ 2 ^ b * 2 ^ g := Nat.mul_le_mul hc.2 hw.2
    have h3 : 1 ≤ 2 ^ g := Nat.one_le_two_pow
    have h4 : 2 ^ b ≤ 2 ^ b * 2 ^ g := Nat.le_mul_of_pos_right _ h3
    have h5 : coeffNorm P ≤ 2 ^ b := hP.2
    show coeffNorm (P - c * w) ≤ 2 ^ (b + g + 1)
    rw [pow_succ, pow_add]
    linarith

end TranscendenceBasisAlgSize

open Polynomial

private theorem pow_succ_mod_by_monic {σ : Type} {W : Polynomial (MvPolynomial σ ℤ)} (hW : W.Monic)
    (hd : 1 ≤ W.natDegree) (k : ℕ) :
    X ^ (k + 1) %ₘ W = X * (X ^ k %ₘ W) - C ((X ^ k %ₘ W).coeff (W.natDegree - 1)) * W := by
  set r := X ^ k %ₘ W with hr
  set c := r.coeff (W.natDegree - 1)
  have hWNe : W ≠ 0 := hW.ne_zero
  have hrd : r.degree < W.natDegree := by
    rw [← degree_eq_natDegree hWNe]; exact degree_modByMonic_lt _ hW
  have hDegLt : (X * r - C c * W).degree < W.degree := by
    rw [degree_eq_natDegree hWNe, degree_lt_iff_coeff_zero]
    intro m hm
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [coeff_sub, coeff_X_mul, coeff_C_mul]
    rcases hm.lt_or_eq with hlt | heq
    · rw [coeff_eq_zero_of_degree_lt (hrd.trans_le (by exact_mod_cast (by omega : W.natDegree ≤ m))),
        coeff_eq_zero_of_natDegree_lt hlt]
      simp
    · have h1 : m = W.natDegree - 1 := by omega
      rw [← heq, ← Polynomial.leadingCoeff, hW.leadingCoeff, h1]
      simp [c]
  rw [← (modByMonic_eq_self_iff hW).mpr hDegLt]
  refine modByMonic_eq_of_dvd_sub hW ⟨X * (X ^ k /ₘ W) + C c, ?_⟩
  have h := modByMonic_add_div (X ^ k) W
  rw [← hr] at h
  linear_combination (-X) * h

theorem bounded_coeff_pow_mod_by_monic : MonicRemainderBound := by
  intro σ g k W hW hWProp
  by_cases hOneLeW4 : W = 1
  · subst hOneLeW4
    intro j
    simpa [modByMonic_one] using bounded_zero _
  have hd : 1 ≤ W.natDegree := by
    by_contra h
    exact hOneLeW4 (hW.natDegree_eq_zero.mp (by omega))
  induction k with
  | zero =>
    intro j
    have h1 : (1 : Polynomial (MvPolynomial σ ℤ)) %ₘ W = 1 := by
      rw [modByMonic_eq_self_iff hW, degree_one, degree_eq_natDegree hW.ne_zero]
      exact_mod_cast (by omega : 0 < W.natDegree)
    rw [pow_zero, h1, coeff_one]
    split_ifs
    · simp [Bounded2]
    · exact bounded_zero _
  | succ k ih =>
    intro j
    rw [pow_succ_mod_by_monic hW hd, coeff_sub, coeff_C_mul]
    have hb : (g + 1) * (k + 1) = (g + 1) * k + g + 1 := by ring
    rw [hb]
    refine bounded_sub_mul ?_ (ih _) (hWProp j)
    rcases j with _ | j
    · rw [coeff_X_mul_zero]; exact bounded_zero _
    · rw [coeff_X_mul]; exact ih j

end ArithmeticCore.V.Vojta.Size2
