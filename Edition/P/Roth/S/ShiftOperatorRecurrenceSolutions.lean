/- Reading edition
Defines the sequence shift endomorphism and polynomial-exponential basis sequences,
showing that powers of linear factors annihilate lower-degree terms to prove that
characteristic roots yield linear recurrence solutions.
-/

module

public import P.Roth.S.SkolemProblemSpecifications

@[expose] public section

namespace ArithmeticCore.Roth2.Subspace2

open Polynomial

variable {F : Type} [Field F]

private noncomputable def shiftOp : Module.End F (ℕ → F) :=
  LinearMap.funLeft F F fun k : ℕ => k + 1

private theorem shiftOp_pow_apply (n : ℕ) (s : ℕ → F) (k : ℕ) :
    ((shiftOp : Module.End F (ℕ → F)) ^ n) s k = s (k + n) := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Module.End.mul_apply, ih]
    simp [shiftOp, LinearMap.funLeft_apply, add_assoc]

private def polyExpSeq (a : F) (j : ℕ) : ℕ → F := fun k => (k : F) ^ j * a ^ k

private theorem shiftOp_sub_smul_polyExpSeq (a : F) (j : ℕ) :
    aeval (shiftOp : Module.End F (ℕ → F)) (X - C a) (polyExpSeq a j) =
      ∑ i ∈ Finset.range j, (a * (j.choose i : F)) • polyExpSeq a i := by
  funext k
  have h1 := shiftOp_pow_apply (F := F) 1 (polyExpSeq a j) k
  rw [pow_one] at h1
  simp only [map_sub, aeval_X, aeval_C, LinearMap.sub_apply, Module.algebraMap_end_apply,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h1, Finset.sum_apply]
  have hsum : ∑ i ∈ Finset.range j, a * (j.choose i : F) * polyExpSeq a i k =
      a ^ (k + 1) * ∑ i ∈ Finset.range j, (k : F) ^ i * (j.choose i : F) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [polyExpSeq]
    ring
  rw [hsum]
  simp only [polyExpSeq, Nat.cast_add, Nat.cast_one]
  rw [add_pow, Finset.sum_range_succ, Nat.choose_self]
  simp only [one_pow, mul_one, Nat.cast_one]
  ring

private theorem shiftOp_sub_pow_polyExpSeq_eq_zero (a : F) (m : ℕ) :
    ∀ j < m, aeval (shiftOp : Module.End F (ℕ → F)) ((X - C a) ^ m) (polyExpSeq a j) = 0 := by
  induction m with
  | zero => intro j hj; exact absurd hj (Nat.not_lt_zero j)
  | succ m ih =>
    intro j hj
    rw [pow_succ, map_mul, Module.End.mul_apply, shiftOp_sub_smul_polyExpSeq, map_sum]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [map_smul, ih i (by simp at hi; omega), smul_zero]

private theorem satisfies_recurrence_of_aeval_zero (N : ℕ) (c : Fin N → ℤ) (s : ℕ → F)
    (h : aeval (shiftOp : Module.End F (ℕ → F))
      ((reverseStateCharacteristicPolynomial N c).map (Int.castRingHom F)) s = 0) : SatisfiesReverseStateRecurrence N c s := by
  intro k
  have hk := congrFun h k
  simp only [reverseStateCharacteristicPolynomial, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, map_sub, map_pow, aeval_X,
    map_sum, map_mul, aeval_C, LinearMap.sub_apply, LinearMap.sum_apply, Finset.sum_apply,
    Module.End.mul_apply, Module.algebraMap_end_apply, Pi.sub_apply, Pi.smul_apply,
    Pi.zero_apply, smul_eq_mul] at hk
  simp only [eq_intCast, shiftOp_pow_apply, sub_eq_zero] at hk
  exact hk

theorem polyExpSeq_satisfies_recurrence : PolyExpRecurrenceSolutionSpec := by
  intro F _ N c a m _ hdvd j hj
  obtain ⟨g, hg⟩ := hdvd
  apply satisfies_recurrence_of_aeval_zero
  rw [hg, mul_comm, map_mul, Module.End.mul_apply]
  rw [show (fun k : ℕ => (k : F) ^ j * a ^ k) = polyExpSeq a j from rfl,
    shiftOp_sub_pow_polyExpSeq_eq_zero a m j hj, map_zero]

end ArithmeticCore.Roth2.Subspace2
