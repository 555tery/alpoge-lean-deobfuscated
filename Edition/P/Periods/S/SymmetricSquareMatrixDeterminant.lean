/- Reading edition
Constructs the matrix of congruence on symmetric matrices and proves its determinant
equals det(A) raised to the power g + 1.
-/

import P.AdditionalResults.M.MathlibPairedImportEntry

namespace PeriodLatticeRealization

open ArithmeticCore.AbelianHeights2 Matrix

variable {g : ℕ}

noncomputable def symmetricCoord (Z : Matrix (Fin g) (Fin g) ℂ) (p : SymmetricIndex g) : ℂ :=
  Z p.1.1 p.1.2 / if p.1.1 = p.1.2 then 2 else 1

noncomputable def symmetricSquare (A : Matrix (Fin g) (Fin g) ℂ) : Matrix (SymmetricIndex g) (SymmetricIndex g) ℂ :=
  of fun q p => symmetricCoord (A * symmetricDirection p * Aᵀ) q

theorem symmetricDirection_isSymm (p : SymmetricIndex g) : (symmetricDirection p).IsSymm := by
  simp [symmetricDirection, Matrix.IsSymm, add_comm]

theorem symmetricCoord_symmetricDirection (p q : SymmetricIndex g) :
    symmetricCoord (symmetricDirection p) q = if p = q then 1 else 0 := by
  obtain ⟨⟨i, j⟩, h : i ≤ j⟩ := p
  obtain ⟨⟨k, l⟩, h' : k ≤ l⟩ := q
  simp only [symmetricCoord, symmetricDirection, Matrix.add_apply, single_apply, Subtype.mk.injEq, Prod.mk.injEq]
  split_ifs <;> first | omega | norm_num

theorem sum_symmetricCoord_smul_direction {Z : Matrix (Fin g) (Fin g) ℂ} (h : Z.IsSymm) :
    ∑ p, symmetricCoord Z p • symmetricDirection p = Z := by
  have key : ∀ q : SymmetricIndex g, (∑ p, symmetricCoord Z p • symmetricDirection p) q.1.1 q.1.2 = Z q.1.1 q.1.2 :=
    fun q => by
      have h0 : (if q.1.1 = q.1.2 then 2 else 1 : ℂ) ≠ 0 := by split_ifs <;> norm_num
      rw [← div_left_inj' h0, Matrix.sum_apply, Finset.sum_div]
      simp only [Matrix.smul_apply, smul_eq_mul, mul_div_assoc]
      change ∑ p, symmetricCoord Z p * symmetricCoord (symmetricDirection p) q = symmetricCoord Z q
      simp [symmetricCoord_symmetricDirection]
  ext i j
  rcases le_total i j with k | k
  · exact key ⟨(i, j), k⟩
  · rw [← h.apply i j, ← key ⟨(j, i), k⟩, Matrix.sum_apply, Matrix.sum_apply]
    exact Finset.sum_congr rfl fun p _ => congrArg (symmetricCoord Z p * ·) ((symmetricDirection_isSymm p).apply j i)

theorem sum_symmetricSquare_smul_direction (A : Matrix (Fin g) (Fin g) ℂ) (p : SymmetricIndex g) :
    ∑ q, symmetricSquare A q p • symmetricDirection q = A * symmetricDirection p * Aᵀ :=
  sum_symmetricCoord_smul_direction (by simp [Matrix.IsSymm, (symmetricDirection_isSymm p).eq, Matrix.mul_assoc])

theorem symmetricSquare_mul (A B : Matrix (Fin g) (Fin g) ℂ) :
    symmetricSquare (A * B) = symmetricSquare A * symmetricSquare B := by
  ext q p
  have : A * B * symmetricDirection p * (A * B)ᵀ = A * (B * symmetricDirection p * Bᵀ) * Aᵀ := by
    simp [Matrix.mul_assoc]
  rw [symmetricSquare, of_apply, this, ← sum_symmetricSquare_smul_direction, Matrix.mul_sum, Matrix.sum_mul, symmetricCoord,
    Matrix.sum_apply, Finset.sum_div, mul_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, mul_div_assoc, mul_comm]
  rfl

theorem symmetricSquare_diagonal (d : Fin g → ℂ) :
    symmetricSquare (diagonal d) = diagonal fun p => d p.1.1 * d p.1.2 := by
  ext q p
  have : symmetricSquare (diagonal d) q p = d q.1.1 * d q.1.2 * symmetricCoord (symmetricDirection p) q := by
    simp only [symmetricSquare, of_apply, symmetricCoord, diagonal_transpose, mul_diagonal, diagonal_mul]
    ring
  simp [this, symmetricCoord_symmetricDirection, diagonal_apply, eq_comm]

theorem prod_symmetricIndex (d : Fin g → ℂ) : ∏ p : SymmetricIndex g, d p.1.1 * d p.1.2 = (∏ i, d i) ^ (g + 1) := by
  have h (f : Fin g × Fin g → ℂ) : ∏ p : SymmetricIndex g, f p.1 = ∏ i, ∏ j, if i ≤ j then f (i, j) else 1 := by
    rw [← Fintype.prod_prod_type' fun i j => if i ≤ j then f (i, j) else 1, ← Finset.prod_filter]
    exact (Finset.prod_subtype _ (by simp) f).symm
  rw [Finset.prod_mul_distrib, h fun p => d p.1, h fun p => d p.2,
    Finset.prod_comm (f := fun i j => ite (i ≤ j) (d j) 1), ← Finset.prod_mul_distrib, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  have k (j : Fin g) : ((if i ≤ j then d i else 1) * if j ≤ i then d i else 1) = d i * if i = j then d i else 1 := by
    split_ifs <;> first | omega | simp
  rw [← Finset.prod_mul_distrib, Finset.prod_congr rfl fun j _ => k j, Finset.prod_mul_distrib]
  simp [pow_succ]

theorem det_symmetricSquare (A : Matrix (Fin g) (Fin g) ℂ) : (symmetricSquare A).det = A.det ^ (g + 1) := by
  have hd (d : Fin g → ℂ) : (symmetricSquare (diagonal d)).det = (diagonal d).det ^ (g + 1) := by
    rw [symmetricSquare_diagonal, det_diagonal, det_diagonal, prod_symmetricIndex]
  have hm (A B : Matrix (Fin g) (Fin g) ℂ) :
      (symmetricSquare (A * B)).det = (symmetricSquare A).det * (symmetricSquare B).det := by
    rw [symmetricSquare_mul, det_mul]
  refine diagonal_transvection_induction (fun A => (symmetricSquare A).det = A.det ^ (g + 1)) A (fun d _ => hd d)
    (fun t => ?_) fun A B hA hB => by rw [hm, hA, hB, det_mul, mul_pow]
  obtain ⟨i, j, h, c⟩ := t
  have e : diagonal (Function.update 1 i 2) * transvection i j c =
      transvection i j c * transvection i j c * diagonal (Function.update 1 i 2) := by
    rw [transvection_mul_transvection_same _ _ h]
    ext k l
    simp only [diagonal_mul, mul_diagonal, transvection, Matrix.add_apply, Matrix.one_apply, single_apply,
      Function.update_apply, Pi.one_apply]
    split_ifs <;> first | omega | ring
  have h₁ := hm (transvection i j c) (transvection i j (-c))
  rw [transvection_mul_transvection_same _ _ h, add_neg_cancel, transvection_zero, ← diagonal_one, hd] at h₁
  have h₂ : (symmetricSquare (transvection i j c)).det ≠ 0 := left_ne_zero_of_mul (h₁.symm.trans_ne (by simp))
  have h₃ : (symmetricSquare (diagonal (Function.update 1 i 2))).det ≠ 0 := by
    rw [hd, det_diagonal]
    exact pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun k _ => by
      rw [Function.update_apply]; split_ifs <;> simp)
  have h₄ := congrArg (fun A => (symmetricSquare A).det) e
  simp only [hm] at h₄
  rw [mul_comm, mul_left_inj' h₃, left_eq_mul₀ h₂] at h₄
  rw [TransvectionStruct.toMatrix_mk, h₄, det_transvection_of_ne _ _ h, one_pow]

theorem card_symmetricIndex (g : ℕ) : Fintype.card (SymmetricIndex g) = g * (g + 1) / 2 := by
  have h := prod_symmetricIndex (g := g) fun _ => 2
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← sq, ← pow_mul] at h
  have h' : 2 * Fintype.card (SymmetricIndex g) = g * (g + 1) :=
    Nat.pow_right_injective le_rfl (by exact_mod_cast h)
  omega

theorem dotProduct_symmetricBasis_mulVec (u : Fin g → ℂ) (p : SymmetricIndex g) :
    u ⬝ᵥ symmetricDirection p *ᵥ u = 2 * (u p.1.1 * u p.1.2) := by
  simp only [symmetricDirection, add_mulVec, single_mulVec, dotProduct_add, one_mul]
  change u ⬝ᵥ Pi.single _ _ + u ⬝ᵥ Pi.single _ _ = _
  rw [dotProduct_single, dotProduct_single]
  ring

theorem exists_quadratic_monomial_transform (A : Matrix (Fin g) (Fin g) ℂ) : ∃ B : Matrix (SymmetricIndex g) (SymmetricIndex g) ℂ,
    B.det = A.det ^ (g + 1) ∧ ∀ (u : Fin g → ℂ) (p : SymmetricIndex g),
      (u ᵥ* A) p.1.1 * (u ᵥ* A) p.1.2 = ∑ q : SymmetricIndex g, u q.1.1 * u q.1.2 * B q p := by
  refine ⟨_, det_symmetricSquare A, fun u p => mul_left_cancel₀ two_ne_zero ?_⟩
  rw [← dotProduct_symmetricBasis_mulVec, ← dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, mulVec_mulVec,
    ← sum_symmetricSquare_smul_direction, sum_mulVec, dotProduct_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [smul_mulVec, dotProduct_smul, dotProduct_symmetricBasis_mulVec, smul_eq_mul]
  ring

end PeriodLatticeRealization
