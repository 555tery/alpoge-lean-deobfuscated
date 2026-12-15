/- Reading edition
Uses trace pairings to prove that the constant-coordinate multiplication matrix has
nonzero determinant and express the dual basis through its adjugate.
-/

module
public import P.Consequences.B.BasisHeightBoundStatements

@[expose] public section

noncomputable section

namespace ArithmeticResults.Curves2

open Polynomial IntermediateField

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private lemma aeval_eq_map_aeval_gen (𝓑 : IntegralBasisData k K) (p : k[X]) :
    aeval 𝓑.t p = algebraMap k⟮𝓑.t⟯ K (aeval (AdjoinSimple.gen k 𝓑.t) p) := by
  rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]

private lemma trace_basis_eq (𝓑 : IntegralBasisData k K) (a : Fin (𝓑.m + 1)) :
    Algebra.trace k⟮𝓑.t⟯ K (𝓑.ω a) = if a = 0 then ((𝓑.m : k⟮𝓑.t⟯) + 1) else 0 := by
  split_ifs with h
  · subst h
    have : Module.Finite k⟮𝓑.t⟯ K := Module.Finite.of_basis 𝓑.ω
    rw [𝓑.atZero, ← map_one (algebraMap k⟮𝓑.t⟯ K), Algebra.trace_algebraMap,
      Module.finrank_eq_card_basis 𝓑.ω]
    simp
  · exact 𝓑.trace_pow_eq a h

private lemma trace_basis_mul_basis (𝓑 : IntegralBasisData k K) (l c : Fin (𝓑.m + 1)) :
    Algebra.trace k⟮𝓑.t⟯ K (𝓑.ω l * 𝓑.ω c) =
      ((𝓑.m : k⟮𝓑.t⟯) + 1) * aeval (AdjoinSimple.gen k 𝓑.t) (𝓑.table l c 0) := by
  rw [𝓑.mul_eq, map_sum]
  simp_rw [aeval_eq_map_aeval_gen, ← Algebra.smul_def, map_smul, trace_basis_eq, smul_eq_mul]
  simp [mul_comm]

private lemma dual_eq_sum_repr (𝓑 : IntegralBasisData k K) (l' : Fin (𝓑.m + 1)) :
    𝓑.dual l' = ∑ c, algebraMap k⟮𝓑.t⟯ K (𝓑.ω.repr (𝓑.dual l') c) * 𝓑.ω c := by
  conv_lhs => rw [← 𝓑.ω.sum_repr (𝓑.dual l')]
  simp_rw [Algebra.smul_def]

private def evaluatedTableMatrix (𝓑 : IntegralBasisData k K) : Matrix (Fin (𝓑.m + 1)) (Fin (𝓑.m + 1)) k⟮𝓑.t⟯ :=
  (aeval (AdjoinSimple.gen k 𝓑.t)).mapMatrix (Matrix.of fun l l' => 𝓑.table l l' 0)

private def dualCoordinateMatrix (𝓑 : IntegralBasisData k K) : Matrix (Fin (𝓑.m + 1)) (Fin (𝓑.m + 1)) k⟮𝓑.t⟯ :=
  Matrix.of fun c l' => 𝓑.ω.repr (𝓑.dual l') c

private lemma table_mul_scaled_dual_eq_one (𝓑 : IntegralBasisData k K) :
    evaluatedTableMatrix 𝓑 * (((𝓑.m : k⟮𝓑.t⟯) + 1) • dualCoordinateMatrix 𝓑) = 1 := by
  ext l l'
  have h := 𝓑.trace_dualBasis_mul l l'
  rw [dual_eq_sum_repr 𝓑 l', Finset.mul_sum, map_sum] at h
  simp_rw [mul_left_comm (𝓑.ω l), ← Algebra.smul_def, map_smul, trace_basis_mul_basis,
    smul_eq_mul] at h
  rw [Matrix.mul_apply, Matrix.one_apply, ← h]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  simp [evaluatedTableMatrix, dualCoordinateMatrix]
  ring

private lemma basis_rank_cast_ne_zero (𝓑 : IntegralBasisData k K) [CharZero k] : ((𝓑.m : k⟮𝓑.t⟯) + 1) ≠ 0 := by
  have h : ((𝓑.m : k) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero 𝓑.m
  have := (algebraMap k k⟮𝓑.t⟯).injective.ne h
  simpa using this

public theorem trace_dual_adjugate_formula : DualBasisAdjugateFormula := by
  intro k K _ _ _ _ 𝓑
  set T : Matrix (Fin (𝓑.m + 1)) (Fin (𝓑.m + 1)) k[X] := Matrix.of fun l l' => 𝓑.table l l' 0
    with hT
  have hmul := table_mul_scaled_dual_eq_one 𝓑
  have hDetEval : (evaluatedTableMatrix 𝓑).det = aeval (AdjoinSimple.gen k 𝓑.t) T.det := by
    rw [AlgHom.map_det]; rfl
  have hDetAux4 : (evaluatedTableMatrix 𝓑).det ≠ 0 := by
    have := congrArg Matrix.det hmul
    rw [Matrix.det_mul, Matrix.det_one] at this
    exact left_ne_zero_of_mul_eq_one this
  refine ⟨fun h => hDetAux4 (by rw [hDetEval, h, map_zero]), fun l' => ?_⟩
  have hadj : (evaluatedTableMatrix 𝓑).adjugate =
      (evaluatedTableMatrix 𝓑).det • (((𝓑.m : k⟮𝓑.t⟯) + 1) • dualCoordinateMatrix 𝓑) := by
    calc (evaluatedTableMatrix 𝓑).adjugate
        = (evaluatedTableMatrix 𝓑).adjugate * (evaluatedTableMatrix 𝓑 * (((𝓑.m : k⟮𝓑.t⟯) + 1) • dualCoordinateMatrix 𝓑)) := by
          rw [hmul, Matrix.mul_one]
      _ = (evaluatedTableMatrix 𝓑).det • (((𝓑.m : k⟮𝓑.t⟯) + 1) • dualCoordinateMatrix 𝓑) := by
          rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
  have hentry : ∀ c, aeval (AdjoinSimple.gen k 𝓑.t) (T.adjugate c l') =
      (evaluatedTableMatrix 𝓑).det * (((𝓑.m : k⟮𝓑.t⟯) + 1) * 𝓑.ω.repr (𝓑.dual l') c) := by
    intro c
    have h1 : (evaluatedTableMatrix 𝓑).adjugate c l' = aeval (AdjoinSimple.gen k 𝓑.t) (T.adjugate c l') := by
      rw [evaluatedTableMatrix, ← hT, ← AlgHom.map_adjugate]; rfl
    rw [← h1, hadj]
    simp [dualCoordinateMatrix]
  have hm := basis_rank_cast_ne_zero 𝓑
  rw [dual_eq_sum_repr, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← mul_assoc, aeval_eq_map_aeval_gen, aeval_eq_map_aeval_gen, ← map_mul, map_mul (aeval _),
    aeval_C, hentry, ← hDetEval]
  congr 2
  rw [map_inv₀, map_add, map_natCast, map_one]
  field_simp

end ArithmeticResults.Curves2
