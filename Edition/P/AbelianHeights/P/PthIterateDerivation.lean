/- Reading edition
Proves the Leibniz formula for iterated derivations and deduces that in characteristic p
the p-th iterate Dᵖ of a derivation is again a derivation.
-/

module

public import P.AbelianHeights.A.AlgebraicInputStatements

@[expose] public section

namespace ArithmeticCore.AbelianHeights2.SlotRelation

open Finset

private theorem iterate_derivation_leibniz {R K : Type*} [CommRing R] [CommRing K]
    [Algebra R K] (D : Derivation R K K) (n : ℕ) (a b : K) :
    D^[n] (a * b) = ∑ ij ∈ antidiagonal n, n.choose ij.1 • (D^[ij.1] a * D^[ij.2] b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_antidiagonal_choose_succ_nsmul (fun i j => D^[i] a * D^[j] b) n]
    simp only [Function.iterate_succ_apply', ih, map_sum, map_nsmul, ← sum_add_distrib]
    refine sum_congr rfl fun ij hij => ?_
    rw [n.choose_symm_of_eq_add (HasAntidiagonal.mem_antidiagonal.1 hij).symm, ← smul_add,
      Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm (D^[ij.2] b)]

theorem pth_iterate_derivation : PthIterateDerivation := by
  intro p hp R K _ _ _ _ D
  refine ⟨Derivation.mk' ((D : K →ₗ[R] K) ^ p) fun a b => ?_, fun z => ?_⟩
  · simp only [Module.End.coe_pow, Derivation.coeFn_coe, iterate_derivation_leibniz, smul_eq_mul]
    rw [sum_eq_add_of_mem (0, p) (p, 0) (by simp) (by simp) (by simp [hp.out.ne_zero])]
    · simp only [Nat.choose_zero_right, Nat.choose_self, one_smul, Function.iterate_zero, id_eq]
      ring
    · rintro ⟨i, j⟩ hij hijCond
      rw [HasAntidiagonal.mem_antidiagonal] at hij
      have hi : i ≠ 0 := by rintro rfl; exact hijCond.1 (Prod.ext rfl (by omega))
      have hip : i < p := (by omega : i ≤ p).lt_of_ne fun h => hijCond.2 (Prod.ext h (by omega))
      rw [nsmul_eq_mul, (CharP.cast_eq_zero_iff K p _).2 (hp.out.dvd_choose_self hi hip), zero_mul]
  · simp [Module.End.coe_pow]

end ArithmeticCore.AbelianHeights2.SlotRelation
