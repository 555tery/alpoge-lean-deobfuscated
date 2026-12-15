/- Reading edition
Shows that a matrix preserving two distinct projective points as a pair commutes or
anticommutes with 2A − tr(A)I when A fixes both points.
-/

module

public import P.Consequences.Q.QuadraticFieldProjectiveAction

@[expose] public section

namespace ArithmeticResults

open scoped LinearAlgebra.Projectivization
open Matrix

section Field

variable {K : Type*} [Field K]

private lemma matrix_eq_of_mul_vec_eq_on_basis_pair {M N : Matrix (Fin 2) (Fin 2) K} {u w : Fin 2 → K}
    (hli : LinearIndependent K ![u, w]) (hu : M *ᵥ u = N *ᵥ u) (hw : M *ᵥ w = N *ᵥ w) :
    M = N := by
  let bas := basisOfLinearIndependentOfCardEqFinrank hli (by simp)
  refine Matrix.toLin'.injective (bas.ext fun i => ?_)
  fin_cases i
  · simpa [bas, coe_basisOfLinearIndependentOfCardEqFinrank] using hu
  · simpa [bas, coe_basisOfLinearIndependentOfCardEqFinrank] using hw

private lemma eigenvalue_sq_sub_trace_mul_add_det {A : Matrix (Fin 2) (Fin 2) K} {v : Fin 2 → K} {e : K} (hWitness : v ≠ 0)
    (h : A *ᵥ v = e • v) : e ^ 2 - A.trace * e + A.det = 0 := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [mulVec, dotProduct, Fin.isValue, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at h0 h1
  rw [Matrix.trace_fin_two, Matrix.det_fin_two]
  by_contra hNonzero
  apply hWitness
  ext i
  fin_cases i
  · have : (e ^ 2 - (A 0 0 + A 1 1) * e + (A 0 0 * A 1 1 - A 0 1 * A 1 0)) * v 0 = 0 := by
      linear_combination (A 1 1 - e) * h0 - A 0 1 * h1
    simpa using (mul_eq_zero.mp this).resolve_left hNonzero
  · have : (e ^ 2 - (A 0 0 + A 1 1) * e + (A 0 0 * A 1 1 - A 0 1 * A 1 0)) * v 1 = 0 := by
      linear_combination (A 0 0 - e) * h1 - A 1 0 * h0
    simpa using (mul_eq_zero.mp this).resolve_left hNonzero

private lemma trace_free_mul_vec_of_eigenvector {A : Matrix (Fin 2) (Fin 2) K} {v : Fin 2 → K} {e : K}
    (h : A *ᵥ v = e • v) : (2 • A - A.trace • 1) *ᵥ v = (2 * e - A.trace) • v := by
  rw [Matrix.sub_mulVec, two_nsmul, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, h,
    sub_smul, two_mul, add_smul]

private lemma commute_or_neg_of_eigenline_pair {A B : Matrix (Fin 2) (Fin 2) K} {u w : Fin 2 → K}
    (hli : LinearIndependent K ![u, w]) {a b : K} (hu : A *ᵥ u = a • u) (hw : A *ᵥ w = b • w)
    (hB : (∃ α β : K, B *ᵥ u = α • u ∧ B *ᵥ w = β • w) ∨
      (∃ α β : K, B *ᵥ u = α • w ∧ B *ᵥ w = β • u)) :
    B * (2 • A - A.trace • 1) = (2 • A - A.trace • 1) * B ∨
      B * (2 • A - A.trace • 1) = -((2 • A - A.trace • 1) * B) := by
  have hu0 : u ≠ 0 := by simpa using hli.ne_zero 0
  have hw0 : w ≠ 0 := by simpa using hli.ne_zero 1
  have hJPow := trace_free_mul_vec_of_eigenvector hu
  have hJAux3 := trace_free_mul_vec_of_eigenvector hw
  rcases hB with ⟨α, β, hBAux3, hGramLower⟩ | ⟨α, β, hBAux3, hGramLower⟩
  · left
    refine matrix_eq_of_mul_vec_eq_on_basis_pair hli ?_ ?_ <;>
      simp only [← Matrix.mulVec_mulVec, hJPow, hJAux3, hBAux3, hGramLower, Matrix.mulVec_smul, smul_smul,
        mul_comm]
  have key : (a - b) * (a + b - A.trace) = 0 := by
    linear_combination eigenvalue_sq_sub_trace_mul_add_det hu0 hu - eigenvalue_sq_sub_trace_mul_add_det hw0 hw
  rcases mul_eq_zero.mp key with hab | hab
  · left
    obtain rfl : a = b := sub_eq_zero.mp hab
    refine matrix_eq_of_mul_vec_eq_on_basis_pair hli ?_ ?_ <;>
      simp only [← Matrix.mulVec_mulVec, hJPow, hJAux3, hBAux3, hGramLower, Matrix.mulVec_smul, smul_smul,
        mul_comm]
  · right
    refine matrix_eq_of_mul_vec_eq_on_basis_pair hli ?_ ?_ <;>
      simp only [Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, hJPow, hJAux3, hBAux3, hGramLower, Matrix.mulVec_smul,
        smul_smul, ← neg_smul] <;>
      congr 1
    · linear_combination 2 * α * hab
    · linear_combination 2 * β * hab

end Field

private lemma map_twice_sub_trace_smul_one {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (M : Matrix (Fin 2) (Fin 2) R) :
    (2 • M - M.trace • 1).map φ = 2 • M.map φ - (M.map φ).trace • 1 := by
  rw [two_nsmul, two_nsmul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.trace_fin_two]

variable {p : ℕ} [Fact p.Prime]

private lemma mul_vec_rep_eq_smul_of_projective_eq {g : GL (Fin 2) (ZMod p)}
    {x y : ℙ (GaloisField p 2) (Fin 2 → GaloisField p 2)} (h : quadraticProjectiveAction p g x = y) :
    ∃ a : GaloisField p 2,
      (g : Matrix (Fin 2) (Fin 2) (ZMod p)).map (algebraMap (ZMod p) (GaloisField p 2)) *ᵥ x.rep =
        a • y.rep := by
  have e : quadraticProjectiveAction p g (Projectivization.mk _ x.rep x.rep_nonzero) =
      Projectivization.mk _ y.rep y.rep_nonzero := by
    rw [Projectivization.mk_rep, Projectivization.mk_rep, h]
  simp only [quadraticProjectiveAction, MonoidHom.comp_apply, MulAction.toPermHom_apply, MulAction.toPerm_apply,
    Projectivization.smul_mk] at e
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' _ _ _ _ _).mp e
  refine ⟨a, ?_⟩
  rw [ha]
  rfl

theorem trace_free_commute_or_neg_of_pair {g g' : GL (Fin 2) (ZMod p)}
    {x y : ℙ (GaloisField p 2) (Fin 2 → GaloisField p 2)}
    (hxy : x ≠ y) (hgx : quadraticProjectiveAction p g x = x) (hgy : quadraticProjectiveAction p g y = y)
    (hg' : quadraticProjectiveAction p g' x = x ∧ quadraticProjectiveAction p g' y = y ∨
      quadraticProjectiveAction p g' x = y ∧ quadraticProjectiveAction p g' y = x) :
    (g' : Matrix (Fin 2) (Fin 2) (ZMod p)) *
        (2 • (g : Matrix (Fin 2) (Fin 2) (ZMod p)) -
          Matrix.trace (g : Matrix (Fin 2) (Fin 2) (ZMod p)) • 1) =
      (2 • (g : Matrix (Fin 2) (Fin 2) (ZMod p)) -
          Matrix.trace (g : Matrix (Fin 2) (Fin 2) (ZMod p)) • 1) * g' ∨
    (g' : Matrix (Fin 2) (Fin 2) (ZMod p)) *
        (2 • (g : Matrix (Fin 2) (Fin 2) (ZMod p)) -
          Matrix.trace (g : Matrix (Fin 2) (Fin 2) (ZMod p)) • 1) =
      -((2 • (g : Matrix (Fin 2) (Fin 2) (ZMod p)) -
          Matrix.trace (g : Matrix (Fin 2) (Fin 2) (ZMod p)) • 1) * g') := by
  have hli := Projectivization.linearIndependent_pair_iff_ne.mpr hxy
  obtain ⟨a, ha⟩ := mul_vec_rep_eq_smul_of_projective_eq hgx
  obtain ⟨b, hb⟩ := mul_vec_rep_eq_smul_of_projective_eq hgy
  have key := commute_or_neg_of_eigenline_pair hli ha hb (by
    rcases hg' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨_, _, (mul_vec_rep_eq_smul_of_projective_eq h1).choose_spec,
        (mul_vec_rep_eq_smul_of_projective_eq h2).choose_spec⟩
    · exact Or.inr ⟨_, _, (mul_vec_rep_eq_smul_of_projective_eq h1).choose_spec,
        (mul_vec_rep_eq_smul_of_projective_eq h2).choose_spec⟩)
  have hinj := Matrix.map_injective (algebraMap (ZMod p) (GaloisField p 2)).injective
    (m := Fin 2) (n := Fin 2)
  refine key.imp (fun h => hinj ?_) (fun h => hinj ?_)
  · dsimp only
    rw [Matrix.map_mul, Matrix.map_mul, map_twice_sub_trace_smul_one]
    exact h
  · dsimp only
    rw [Matrix.map_mul, Matrix.map_neg _ (map_neg _), Matrix.map_mul, map_twice_sub_trace_smul_one]
    exact h

end ArithmeticResults
