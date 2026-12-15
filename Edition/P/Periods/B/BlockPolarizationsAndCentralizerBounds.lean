/- Reading edition
Uses block matrix flattening and preservation of principal polarizations to transfer a
finiteness bound for repeated complex structures to their integral centralizer.
-/

import P.AdditionalResults.H.HermitianTraceAndSimilitudeDefinitions
import P.Periods.E.EndomorphismRingsAndPeriodLattices

namespace PeriodLatticeRealization

open Matrix WeilHeight

variable {κ : Type} [Fintype κ] [DecidableEq κ] {j : Matrix κ κ ℝ} {E : Matrix κ κ ℤ} {N : ℕ}

section
variable {ι S : Type} [Fintype ι] [DecidableEq ι] [CommRing S]

private def flattenBlockMatrix (M : Matrix ι ι (Matrix κ κ S)) : Matrix (κ × ι) (κ × ι) S := of fun p q => M p.2 q.2 p.1 q.1

omit [DecidableEq κ] [DecidableEq ι] in
private theorem flatten_mul2 (M M' : Matrix ι ι (Matrix κ κ S)) : flattenBlockMatrix (M * M') = flattenBlockMatrix M * flattenBlockMatrix M' := by
  ext p q
  simp [flattenBlockMatrix, mul_apply, Fintype.sum_prod_type_right, Matrix.sum_apply]

omit [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] [CommRing S] in
private theorem flatten_bijective : Function.Bijective (flattenBlockMatrix : Matrix ι ι (Matrix κ κ S) → _) :=
  ⟨fun _ _ e => by ext i k a b; exact congrFun₂ e (a, i) (b, k),
    fun T => ⟨of fun i k => of fun a b => T (a, i) (b, k), rfl⟩⟩

omit [Fintype κ] [DecidableEq κ] [Fintype ι] in
private theorem flatten_diagonal_eq_block_diagonal (A : Matrix κ κ S) :
    flattenBlockMatrix (diagonal fun _ : ι => A) = blockDiagonal fun _ => A := by
  ext p q
  simp only [flattenBlockMatrix, of_apply, diagonal_apply, blockDiagonal_apply]
  split_ifs <;> rfl

private theorem mem_endomorphisms_iff_commute {T : Matrix κ κ ℤ} :
    T ∈ endomorphismRing j ↔ j * T.map ((↑) : ℤ → ℝ) = T.map ((↑) : ℤ → ℝ) * j := by
  simp only [endomorphismRing, Subring.mem_comap, Subring.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq]
  rfl

private theorem flatten_mem_endomorphisms_iff {M : Matrix ι ι (Matrix κ κ ℤ)} :
    flattenBlockMatrix M ∈ endomorphismRing (blockDiagonal fun _ : ι => j) ↔ ∀ i k, M i k ∈ endomorphismRing j := by
  have e : (flattenBlockMatrix M).map ((↑) : ℤ → ℝ) = flattenBlockMatrix (M.map fun A => A.map (↑)) := rfl
  rw [mem_endomorphisms_iff_commute, e, ← flatten_diagonal_eq_block_diagonal, ← flatten_mul2, ← flatten_mul2, flatten_bijective.1.eq_iff, ← ext_iff]
  simp only [diagonal_mul, mul_diagonal, map_apply, mem_endomorphisms_iff_commute]

omit [DecidableEq κ] in
private theorem pos_def_block_diagonal {P : Matrix κ κ ℝ} (h : P.PosDef) : (blockDiagonal fun _ : ι => P).PosDef := by
  refine .of_dotProduct_mulVec_pos (isHermitian_blockDiagonal_iff.2 fun _ => h.1) fun x hx => ?_
  have e : star x ⬝ᵥ (blockDiagonal fun _ : ι => P) *ᵥ x =
      ∑ i, star (fun a => x (a, i)) ⬝ᵥ P *ᵥ fun a => x (a, i) := by
    simp [dotProduct, mulVec, Fintype.sum_prod_type_right, blockDiagonal_apply]
  obtain ⟨p, hp⟩ := Function.ne_iff.1 hx
  rw [e]
  exact Finset.sum_pos' (fun _ _ => h.posSemidef.dotProduct_mulVec_nonneg _)
    ⟨p.2, Finset.mem_univ _, h.dotProduct_mulVec_pos (Function.ne_iff.2 ⟨p.1, hp⟩)⟩

private theorem IsPrincipalPolarization.blockDiagonal4 (h : IsPrincipalPolarization j E) :
    IsPrincipalPolarization (blockDiagonal fun _ : ι => j) (blockDiagonal fun _ : ι => E) where
  square := by
    rw [← blockDiagonal_mul, ← blockDiagonal_one, ← blockDiagonal_neg]
    simp only [h.square]
    rfl
  alternating := by
    rw [blockDiagonal_transpose, ← blockDiagonal_neg]
    simp only [h.alternating]
    rfl
  positive := by
    rw [blockDiagonal_transpose, blockDiagonal_map _ _ Int.cast_zero, ← blockDiagonal_mul]
    exact pos_def_block_diagonal h.positive
  detIsUnit := by
    rw [det_blockDiagonal]
    exact IsUnit.prod_univ_iff.2 fun _ => h.detIsUnit

end

private theorem IsPrincipalPolarization.of_scaled_congruence (h : IsPrincipalPolarization j E) {F Γ : Matrix κ κ ℤ} {d : ℕ} (hd : d ≠ 0)
    (hΓ : Γ ∈ endomorphismRing j) (hF : IsUnit F.det) (alt : Fᵀ = -F) (e : d • F = Γᵀ * E * Γ) : IsPrincipalPolarization j F := by
  refine ⟨h.square, alt, ?_, hF⟩
  have hDetAux4 : Γ.det ≠ 0 := fun h0 => by
    have := congrArg det e
    rw [det_mul, h0, mul_zero, ← Nat.cast_smul_eq_nsmul ℤ, det_smul] at this
    exact mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 hd)) hF.ne_zero this
  have hinj : Function.Injective (Γ.map ((↑) : ℤ → ℝ)).mulVec := by
    refine mulVec_injective_of_det_ne_zero ?_
    rw [← Int.cast_det]
    exact Int.cast_ne_zero.2 hDetAux4
  have e' : (d : ℝ) • F.map ((↑) : ℤ → ℝ) = (Γ.map (↑))ᵀ * E.map (↑) * Γ.map (↑) := by
    ext a b
    have := congrArg (Int.cast : ℤ → ℝ) (congrFun₂ e a b)
    simpa [mul_apply] using this
  have hpos := (h.positive.conjTranspose_mul_mul_same hinj).smul (inv_pos.2 (Nat.cast_pos.2 hd.bot_lt : (0 : ℝ) < d))
  rwa [conjTranspose_eq_transpose_of_trivial, ← mul_assoc, ← transpose_mul, mem_endomorphisms_iff_commute.1 hΓ, transpose_mul,
    mul_assoc jᵀ, mul_assoc jᵀ, ← e', Matrix.mul_smul, inv_smul_smul₀ (Nat.cast_ne_zero.2 hd)] at hpos

theorem FinitelyManyPolarizations.hermitian_finiteness_bound {ι : Type} [Fintype ι] [DecidableEq ι] (h : IsPrincipalPolarization j E) [StarRing (endomorphismRing j)]
    (hs : ∀ x : endomorphismRing j, E * (star x).1 = x.1ᵀ * E) (hN : FinitelyManyPolarizations (blockDiagonal fun _ : ι => j) N) :
    GoodReductionFinitenessBound (endomorphismRing j) ι N := by
  intro q hq
  let Ψ : Matrix ι ι (endomorphismRing j) → Matrix (κ × ι) (κ × ι) ℤ := fun x => flattenBlockMatrix (x.map (endomorphismRing j).subtype)
  have hP : IsPrincipalPolarization (blockDiagonal fun _ : ι => j) (blockDiagonal fun _ : ι => E) := h.blockDiagonal4
  set D : Matrix (κ × ι) (κ × ι) ℤ := blockDiagonal fun _ : ι => E with hD
  have hmul : ∀ x y, Ψ (x * y) = Ψ x * Ψ y := fun x y => by simp only [Ψ, Matrix.map_mul, flatten_mul2]
  have hBase4 : Ψ 1 = 1 := by
    simp only [Ψ, Matrix.map_one _ (map_zero _) (map_one _)]
    exact (flatten_diagonal_eq_block_diagonal 1).trans blockDiagonal_one
  have hmem : ∀ x, Ψ x ∈ endomorphismRing (blockDiagonal fun _ : ι => j) := fun x => flatten_mem_endomorphisms_iff.2 fun i k => (x i k).2
  have hStarEq : ∀ x, D * Ψ xᴴ = (Ψ x)ᵀ * D := fun x => by
    have e : (Ψ x)ᵀ = flattenBlockMatrix (of fun i k => (x k i).1ᵀ) := rfl
    rw [e, hD, ← flatten_diagonal_eq_block_diagonal, ← flatten_mul2, ← flatten_mul2]
    congr 1
    ext1 i k
    rw [diagonal_mul, mul_diagonal]
    exact hs (x k i)
  obtain ⟨a, b, hab, U, hU, e⟩ := hN (fun k => D * Ψ (q k)) fun k => by
    obtain ⟨hu, hh, d, γ, hd, e⟩ := hq k
    obtain ⟨y, hy⟩ := hu.exists_right_inv
    refine hP.of_scaled_congruence hd (hmem γ) ?_ ?_ ?_
    · rw [det_mul]
      refine hP.detIsUnit.mul (IsUnit.of_mul_eq_one (Ψ y).det ?_)
      rw [← det_mul, ← hmul, hy, hBase4, det_one]
    · rw [transpose_mul, hP.alternating, Matrix.mul_neg, ← hStarEq, hh]
    · rw [← hStarEq, mul_assoc, ← hmul, ← e, ← mul_smul_comm]
      rfl
  obtain ⟨M, rfl⟩ := flatten_bijective.2 U
  let u : Matrix ι ι (endomorphismRing j) := of fun i k => ⟨M i k, flatten_mem_endomorphisms_iff.1 hU i k⟩
  refine ⟨a, b, hab, u, ?_⟩
  rw [show flattenBlockMatrix M = Ψ u from rfl, ← mul_assoc, ← hStarEq, mul_assoc, mul_assoc, ← hmul, ← hmul,
    ((isUnit_iff_isUnit_det D).2 hP.detIsUnit).mul_right_inj, ← mul_assoc] at e
  exact map_injective Subtype.val_injective (flatten_bijective.1 e)

end PeriodLatticeRealization
