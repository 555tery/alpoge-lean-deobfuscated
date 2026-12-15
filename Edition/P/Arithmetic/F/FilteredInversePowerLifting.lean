/- Reading edition
Lifts an inverse of Q modulo P to an inverse of Q raised to p + 1 modulo P raised to p + 1
with explicit filtration control.
-/

module

public import P.Arithmetic.F.FilteredChartTreeStatements

@[expose] public section

namespace ArithmeticCore.FrobeniusProjectiveFiltration.Difference

open Polynomial

private theorem pow_mem_polynomial_level_mul (hF : polynomialLevelAxioms) {k A : Type} [CommRing k]
    [CommRing A] [Algebra k A] (F : AlgebraFiltration k A) {m : ℕ} {G : A[X]}
    (hG : G ∈ polynomialLevel F m) : ∀ j : ℕ, G ^ j ∈ polynomialLevel F (j * m)
  | 0 => by simpa using (hF k A F).2.1
  | j + 1 => by
    rw [pow_succ, add_mul, one_mul]
    exact (hF k A F).2.2 _ _ _ _ (pow_mem_polynomial_level_mul hF F hG j) hG

private theorem pow_succ_dvd_sq_one_sub_pow_two_mul {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
    [CharP R p] {P T : R} (h : P ∣ 1 - T) : P ^ (p + 1) ∣ (1 - T ^ (2 * p)) ^ 2 := by
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_le
  have e : 1 - T ^ (2 * p) = (1 - T) ^ p * (1 + T ^ p) := by
    rw [sub_pow_char, one_pow, pow_mul']
    ring
  have h1 : P ^ p ∣ 1 - T ^ (2 * p) := e ▸ (pow_dvd_pow_of_dvd h p).mul_right _
  refine (pow_dvd_pow P (by omega : p + 1 ≤ p * 2)).trans ?_
  rw [pow_mul]
  exact pow_dvd_pow_of_dvd h1 2

theorem inverse_power_lift_of_filtration_laws : filtrationLawsImplyInverseLift := by
  intro _ hF _ p _ k A _ _ _ _ F P Q V c e hV hQ h
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_le
  have hmul := (hF k A F).2.2
  have hW := pow_mem_polynomial_level_mul hF F (hmul _ _ _ _ hV hQ) (2 * p)
  have hBase4 : (1 : A[X]) ∈ polynomialLevel F (2 * p * (c + e)) :=
    (hF k A F).1 (Nat.zero_le _) (hF k A F).2.1
  refine ⟨V ^ (2 * p) * Q ^ (p - 1) * (1 + (1 - (V * Q) ^ (2 * p))), (hF k A F).1 ?_
    (hmul _ _ _ _ (hmul _ _ _ _ (pow_mem_polynomial_level_mul hF F hV _) (pow_mem_polynomial_level_mul hF F hQ _))
      (add_mem hBase4 (sub_mem hBase4 hW))), ?_⟩
  · have : (p - 1) * e ≤ p * e := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    nlinarith
  have e2 : Q ^ (p - 1) * Q ^ (p + 1) = Q ^ (2 * p) := by
    rw [← pow_add]
    congr 1
    omega
  have key : 1 - V ^ (2 * p) * Q ^ (p - 1) * (1 + (1 - (V * Q) ^ (2 * p))) * Q ^ (p + 1) =
      (1 - (V * Q) ^ (2 * p)) ^ 2 := by
    rw [mul_pow, ← e2]
    ring
  rw [key]
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact ⟨0, Subsingleton.elim _ _⟩
  have := charP_of_injective_algebraMap (algebraMap k A).injective p
  exact pow_succ_dvd_sq_one_sub_pow_two_mul h

end ArithmeticCore.FrobeniusProjectiveFiltration.Difference
