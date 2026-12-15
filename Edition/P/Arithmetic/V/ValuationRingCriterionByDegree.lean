/- Reading edition
Shows that a subring satisfying a polynomial extension criterion contains each nonzero
element or its inverse, using reflected polynomials and a descent on degrees of
vanishing-reduction equations.
-/

import P.Arithmetic.P.PartialRingMapExtensionDichotomy

noncomputable section
namespace ArithmeticCore.Pipeline.ValuationExtension
open Polynomial

variable {K Ω : Type} [Field K] [Field Ω] {B : Subring K} {g : B →+* Ω}

def CoeffsInKernel (g : B →+* Ω) (p : B[X]) : Prop := ∀ i, g (p.coeff i) = 0

theorem eval_reflect_of_eval_inv {x : K} (x0 : x ≠ 0) (q : B[X]) (h : eval₂ B.subtype x⁻¹ q = 1) :
    eval₂ B.subtype x (reflect q.natDegree q) = x ^ q.natDegree := by
  let _ : Invertible x⁻¹ := invertibleOfNonzero (inv_ne_zero x0)
  have e := eval₂_reflect_mul_pow B.subtype x⁻¹ q.natDegree q le_rfl
  rw [h, invOf_eq_inv, inv_inv] at e
  calc eval₂ B.subtype x (reflect q.natDegree q)
      = eval₂ B.subtype x (reflect q.natDegree q) * x⁻¹ ^ q.natDegree * x ^ q.natDegree := by
        rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ x0, one_pow, mul_one]
    _ = x ^ q.natDegree := by rw [e, one_mul]

theorem reduce (hE : IsMaximalPartialHom B g) {x : K} (x0 : x ≠ 0) {p q : B[X]} (hp : CoeffsInKernel g p) (hq : CoeffsInKernel g q)
    (hpx : eval₂ B.subtype x p = 1) (hEvalQ2 : eval₂ B.subtype x⁻¹ q = 1) (hd : q.natDegree ≤ p.natDegree)
    (hn : 0 < p.natDegree) :
    ∃ p' : B[X], CoeffsInKernel g p' ∧ eval₂ B.subtype x p' = 1 ∧ p'.natDegree < p.natDegree := by
  set n := p.natDegree
  set k := q.natDegree
  set s : B[X] := reflect k q - X ^ k
  have hStab2 : eval₂ B.subtype x s = 0 := by
    rw [eval₂_sub, eval_reflect_of_eval_inv x0 q hEvalQ2, eval₂_X_pow, sub_self]
  set u : B := q.coeff 0 - 1
  have hEq10 : g u ≠ 0 := by simp [u, hq 0]
  set v : B := ⟨_, compare_of_coordinate_dependence hE hEq10⟩
  have unflatten2 : u * v = 1 := Subtype.ext (mul_inv_cancel₀ (coe_ne_zero_of_map_ne_zero hEq10))
  have sk : s.coeff k = u := by
    rw [coeff_sub, coeff_reflect, revAt_le le_rfl, Nat.sub_self, coeff_X_pow_self]
  have sum_exponents_le_totalDegree2 : s.natDegree ≤ k := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro j hj
    have rj : revAt k j = j := by rw [← revAtFun_eq]; exact ite_eq_right (by omega)
    rw [coeff_sub, coeff_reflect, rj,
      coeff_eq_zero_of_natDegree_lt hj, coeff_X_pow, ite_eq_right (by omega), sub_zero]
  set r : B[X] := X ^ (n - k) * s
  have unmatchedRankBits : r.coeff n = u := by
    rw [coeff_X_pow_mul', ite_eq_left (Nat.sub_le n k), show n - (n - k) = k by omega, sk]
  have hrNatDegree : r.natDegree ≤ n :=
    natDegree_mul_le.trans (by have := natDegree_X_pow_le (R := B) (n - k); omega)
  set c : B := p.coeff n * v
  refine ⟨p - C c * r, fun i => ?_, ?_, ?_⟩
  · rw [coeff_sub, coeff_C_mul, map_sub, map_mul, map_mul, hp i, hp n]
    ring
  · rw [eval₂_sub, eval₂_mul, eval₂_mul, hStab2, mul_zero, mul_zero, sub_zero, hpx]
  · have norm_det_le_factorial_mul_pow : (p - C c * r).natDegree ≤ n :=
      (natDegree_sub_le _ _).trans (max_le le_rfl ((natDegree_C_mul_le _ _).trans hrNatDegree))
    have cn : (p - C c * r).coeff n = 0 := by
      rw [coeff_sub, coeff_C_mul, unmatchedRankBits, mul_assoc, mul_comm v u, unflatten2, mul_one, sub_self]
    refine lt_of_le_of_ne norm_det_le_factorial_mul_pow fun e => ?_
    have relativeMass : (p - C c * r).leadingCoeff = 0 := by rw [leadingCoeff, e, cn]
    rw [leadingCoeff_eq_zero] at relativeMass
    rw [relativeMass, natDegree_zero] at e
    omega

theorem false_of_eval_one_of_nat_degree_zero {x : K} {p : B[X]} (hp : CoeffsInKernel g p) (hpx : eval₂ B.subtype x p = 1) (h0 : p.natDegree = 0) : False := by
  rw [eq_C_of_natDegree_eq_zero h0, eval₂_C] at hpx
  have e : p.coeff 0 = 1 := Subtype.ext hpx
  have z := hp 0
  rw [e, map_one] at z
  exact one_ne_zero z

theorem o097893 (hE : IsMaximalPartialHom B g) (N : ℕ) : ∀ x : K, x ≠ 0 → ∀ p q : B[X], CoeffsInKernel g p → CoeffsInKernel g q →
    eval₂ B.subtype x p = 1 → eval₂ B.subtype x⁻¹ q = 1 → p.natDegree + q.natDegree ≤ N → False := by
  induction N with
  | zero => intro x _ p q hp _ hpx _ hN; exact false_of_eval_one_of_nat_degree_zero hp hpx (by omega)
  | succ N ih =>
    intro x x0 p q hp hq hpx hEvalQ2 hN
    rcases le_total q.natDegree p.natDegree with h | h
    · rcases Nat.eq_zero_or_pos p.natDegree with h0 | h0
      · exact false_of_eval_one_of_nat_degree_zero hp hpx h0
      · obtain ⟨p', h1, h2, h3⟩ := reduce hE x0 hp hq hpx hEvalQ2 h h0
        exact ih x x0 p' q h1 hq h2 hEvalQ2 (by omega)
    · rcases Nat.eq_zero_or_pos q.natDegree with h0 | h0
      · exact false_of_eval_one_of_nat_degree_zero hq hEvalQ2 h0
      · have hpEq2 : eval₂ B.subtype x⁻¹⁻¹ p = 1 := by rwa [inv_inv]
        obtain ⟨q', h1, h2, h3⟩ := reduce hE (inv_ne_zero x0) hq hp hEvalQ2 hpEq2 h h0
        exact ih x x0 p q' hp h1 hpx h2 (by omega)

theorem val [IsAlgClosed Ω] (hE : IsMaximalPartialHom B g) {x : K} (x0 : x ≠ 0) : x ∈ B ∨ x⁻¹ ∈ B := by
  by_contra c
  rw [not_or] at c
  rcases exists_common_root_or_kernel_eval_one hE x with ⟨ω, hω⟩ | ⟨p, hp, hpx⟩
  · exact c.1 (hE x ω hω)
  rcases exists_common_root_or_kernel_eval_one hE x⁻¹ with ⟨ω, hω⟩ | ⟨q, hq, hEvalQ2⟩
  · exact c.2 (hE _ ω hω)
  exact o097893 hE _ x x0 p q hp hq hpx hEvalQ2 le_rfl

end ArithmeticCore.Pipeline.ValuationExtension
