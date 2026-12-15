/- Reading edition
Constructs coordinate projections from separating characters, decomposes a Kronecker image
into stacked row images and derives dimension formulas and inequalities.
-/

import P.NumberFields.A.ArithmeticModelsByRestrictionOfScalarsPart2

open scoped Kronecker
noncomputable section
namespace ArithmeticCore.NumberFields.ReductionPreservesDimension2
open AuxiliaryTheory Matrix

variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {ι n : Type} [Fintype ι] [Fintype n] [DecidableEq ι]

def blockDiagonalMatrix (ι : Type) [DecidableEq ι] (v : n → K) : Matrix ι (ι × n) K :=
  Matrix.of fun k i => if k = i.1 then v i.2 else 0

def BoundedTensorSublattice (X : M.Sub (ι × n)) (T : Matrix n n K) : Prop :=
  X.map ((1 : Matrix ι ι K) ⊗ₖ T) ≤ X

theorem map_add_le_sup {κ μ : Type} [Fintype κ] [Fintype μ] (t t' : Matrix κ μ K) (X : M.Sub μ) :
    X.map (t + t') ≤ X.map t ⊔ X.map t' := by
  rintro _ ⟨x, hx, rfl⟩
  rw [arithmeticAction_add_apply]
  exact Submodule.add_mem_sup ⟨x, hx, rfl⟩ ⟨x, hx, rfl⟩

theorem map_smul_matrix_le {κ μ : Type} [Fintype κ] [Fintype μ] (s : K) (t : Matrix κ μ K) (X : M.Sub μ) :
    X.map (s • t) ≤ X.map t := by
  rintro _ ⟨x, hx, rfl⟩
  rw [arithmeticAction_smul_apply]
  exact Submodule.smul_mem _ s ⟨x, hx, rfl⟩

theorem boundedTensor_one [DecidableEq n] (X : M.Sub (ι × n)) : BoundedTensorSublattice X 1 := by
  rw [BoundedTensorSublattice, one_kronecker_one, SubmoduleModel.Sub.map_one2]

theorem BoundedTensorSublattice.add {X : M.Sub (ι × n)} {T T' : Matrix n n K} (h : BoundedTensorSublattice X T) (h' : BoundedTensorSublattice X T') :
    BoundedTensorSublattice X (T + T') := by
  rw [BoundedTensorSublattice, kronecker_add]
  exact (map_add_le_sup _ _ X).trans (sup_le h h')

theorem BoundedTensorSublattice.smul {X : M.Sub (ι × n)} {T : Matrix n n K} (h : BoundedTensorSublattice X T) (s : K) : BoundedTensorSublattice X (s • T) := by
  rw [BoundedTensorSublattice, kronecker_smul]
  exact (map_smul_matrix_le s _ X).trans h

theorem one_kronecker_mul {a b c : Type} [Fintype b] (T : Matrix a b K) (T' : Matrix b c K) :
    (1 : Matrix ι ι K) ⊗ₖ (T * T') = ((1 : Matrix ι ι K) ⊗ₖ T) * ((1 : Matrix ι ι K) ⊗ₖ T') := by
  rw [← mul_kronecker_mul, Matrix.one_mul]

theorem BoundedTensorSublattice.mul {X : M.Sub (ι × n)} {T T' : Matrix n n K} (h : BoundedTensorSublattice X T) (h' : BoundedTensorSublattice X T') :
    BoundedTensorSublattice X (T * T') := by
  rw [BoundedTensorSublattice, one_kronecker_mul, ← SubmoduleModel.Sub.map_map2]
  exact (SubmoduleModel.Sub.map_mono2 _ h').trans h

section Kronecker3
variable {f : ℕ} (V : Matrix (Fin f) n K)

theorem vandermonde_mul_one [DecidableEq n] : V * (1 : Matrix n n K) = diagonal (fun _ : Fin f => (1 : K)) * V := by
  rw [Matrix.mul_one, diagonal_one, Matrix.one_mul]

theorem intertwine_mul {A B : Matrix n n K} {a b : Fin f → K} (hA : V * A = diagonal a * V)
    (hB : V * B = diagonal b * V) : V * (A * B) = diagonal (fun k => a k * b k) * V := by
  rw [← Matrix.mul_assoc, hA, Matrix.mul_assoc, hB, ← Matrix.mul_assoc, diagonal_mul_diagonal]

theorem intertwine_add {A B : Matrix n n K} {a b : Fin f → K} (hA : V * A = diagonal a * V)
    (hB : V * B = diagonal b * V) : V * (A + B) = diagonal (fun k => a k + b k) * V := by
  rw [Matrix.mul_add, hA, hB, ← Matrix.add_mul, diagonal_add]

theorem intertwine_smul (s : K) {A : Matrix n n K} {a : Fin f → K} (hA : V * A = diagonal a * V) :
    V * (s • A) = diagonal (fun k => s * a k) * V := by
  rw [Matrix.mul_smul, hA, ← Matrix.smul_mul]
  congr 1
  ext i j
  by_cases h : i = j <;> simp [h]

end Kronecker3

variable {R : Type} (ρ : R → Matrix n n K) {f : ℕ} (V : Matrix (Fin f) n K) (χ : Fin f → R → K)
  (c : Fin f → Fin f → R)

theorem exists_diagonal_projector [DecidableEq n] (X : M.Sub (ι × n)) (hX : ∀ r, BoundedTensorSublattice X (ρ r))
    (hχ : ∀ r, V * ρ r = diagonal (fun i => χ i r) * V) (hc : ∀ i j, i ≠ j → χ i (c i j) ≠ χ j (c i j))
    (i : Fin f) : ∃ D, BoundedTensorSublattice X D ∧ V * D = diagonal (Pi.single i (1 : K)) * V := by
  classical
  let g : Fin f → Fin f → K := fun j k => (χ i (c i j) - χ j (c i j))⁻¹ * (χ k (c i j) + -χ j (c i j) * 1)
  have key : ∀ s : Finset (Fin f), ∃ D, BoundedTensorSublattice X D ∧ V * D = diagonal (fun k => ∏ j ∈ s, g j k) * V := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨1, boundedTensor_one X, by simp⟩
    | insert j s hj ih =>
      obtain ⟨D, hD, hDLe24⟩ := ih
      have h1 := intertwine_add V (hχ (c i j)) (intertwine_smul V (-χ j (c i j)) (vandermonde_mul_one V))
      have h2 := intertwine_mul V (intertwine_smul V (χ i (c i j) - χ j (c i j))⁻¹ h1) hDLe24
      refine ⟨_, (((hX _).add ((boundedTensor_one X).smul _)).smul _).mul hD, h2.trans ?_⟩
      congr 2
      funext k
      rw [Finset.prod_insert hj]
  obtain ⟨D, hD, hDLe24⟩ := key (Finset.univ.erase i)
  refine ⟨D, hD, hDLe24.trans ?_⟩
  congr 2
  funext k
  by_cases hk : k = i
  · subst hk
    rw [Pi.single_eq_same]
    refine Finset.prod_eq_one fun j hj => ?_
    have hSubNeZero := sub_ne_zero.2 (hc k j (Finset.ne_of_mem_erase hj).symm)
    simp only [g, mul_one, ← sub_eq_add_neg]
    exact inv_mul_cancel₀ hSubNeZero
  · rw [Pi.single_eq_of_ne hk]
    exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hk, Finset.mem_univ _⟩) (by simp [g])

theorem kronecker_action_apply (x : ι × n → M.W) (k : ι) (i : Fin f) :
    act2 M.W ((1 : Matrix ι ι K) ⊗ₖ V) x (k, i) = act2 M.W (blockDiagonalMatrix ι (V i)) x k := by
  simp only [arithmeticAction_apply, kroneckerMap_apply, blockDiagonalMatrix, of_apply, one_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs <;> simp

omit [Fintype ι] [Fintype n] in
theorem blockDiagonalMatrix_smul (s : K) (v : n → K) : blockDiagonalMatrix ι (fun l => s * v l) = s • blockDiagonalMatrix ι v := by
  ext k p
  simp only [blockDiagonalMatrix, of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

theorem map_kronecker_eq_stack [DecidableEq n] (X : M.Sub (ι × n)) (hX : ∀ r, BoundedTensorSublattice X (ρ r))
    (hχ : ∀ r, V * ρ r = diagonal (fun i => χ i r) * V) (hc : ∀ i j, i ≠ j → χ i (c i j) ≠ χ j (c i j)) :
    X.map ((1 : Matrix ι ι K) ⊗ₖ V) = SubmoduleModel.Sub.stack fun i => X.map (blockDiagonalMatrix ι (V i)) := by
  classical
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    refine SubmoduleModel.Sub.mem_pi2.2 fun i => ⟨x, hx, ?_⟩
    funext k
    exact (kronecker_action_apply V x k i).symm
  · intro z hz
    have hz' := fun i => SubmoduleModel.Sub.mem_pi2.1 hz i
    choose y hy hyz using hz'
    choose D hD hDLe24 using exists_diagonal_projector ρ V χ c X hX hχ hc
    refine ⟨∑ i, act2 M.W ((1 : Matrix ι ι K) ⊗ₖ D i) (y i),
      Submodule.sum_mem _ fun i _ => hD i ⟨y i, hy i, rfl⟩, ?_⟩
    funext ⟨k, j⟩
    rw [map_sum, Finset.sum_apply]
    have e : ∀ i, act2 M.W ((1 : Matrix ι ι K) ⊗ₖ V) (act2 M.W ((1 : Matrix ι ι K) ⊗ₖ D i) (y i)) (k, j) =
        (Pi.single i (1 : K) : Fin f → K) j • act2 M.W (blockDiagonalMatrix ι (V j)) (y i) k := by
      intro i
      have row : (diagonal (Pi.single i (1 : K)) * V) j = fun l => (Pi.single i (1 : K) : Fin f → K) j * V j l :=
        funext fun l => diagonal_mul _ _ _ _
      rw [← arithmeticAction_mul_apply, ← one_kronecker_mul, hDLe24 i, kronecker_action_apply, row, blockDiagonalMatrix_smul, arithmeticAction_smul_apply, Pi.smul_apply]
    simp only [e]
    rw [Finset.sum_eq_single j (fun i _ hi => by rw [Pi.single_eq_of_ne' hi, zero_smul]) (by simp),
      Pi.single_eq_same, one_smul, hyz j]

theorem dim_map_kronecker_eq_sum [DecidableEq n] (X : M.Sub (ι × n)) (hX : ∀ r, BoundedTensorSublattice X (ρ r))
    (hχ : ∀ r, V * ρ r = diagonal (fun i => χ i r) * V) (hc : ∀ i j, i ≠ j → χ i (c i j) ≠ χ j (c i j)) :
    FiniteRankModel.size2 (X.map ((1 : Matrix ι ι K) ⊗ₖ V)) = ∑ i, FiniteRankModel.size2 (X.map (blockDiagonalMatrix ι (V i))) := by
  rw [map_kronecker_eq_stack ρ V χ c X hX hχ hc, FiniteRankModel.dim_prod]

theorem dim_map_add_kernel_le (X : M.Sub (ι × n)) {A : Matrix n n K} (hA : V * A = 0) (hXA : BoundedTensorSublattice X A) :
    FiniteRankModel.size2 (X.map ((1 : Matrix ι ι K) ⊗ₖ V)) + FiniteRankModel.size2 (X.map ((1 : Matrix ι ι K) ⊗ₖ A)) ≤ FiniteRankModel.size2 X := by
  have h := FiniteRankModel.dim_eq_map_add_ker ((1 : Matrix ι ι K) ⊗ₖ V) X
  have hle : X.map ((1 : Matrix ι ι K) ⊗ₖ A) ≤ X ⊓ SubmoduleModel.Sub.comap2 ((1 : Matrix ι ι K) ⊗ₖ V) ⊥ := by
    refine le_inf hXA (SubmoduleModel.Sub.map_le_iff_le_comap2.1 ?_)
    rw [SubmoduleModel.Sub.map_map2, ← one_kronecker_mul, hA, kronecker_zero, SubmoduleModel.Sub.map_zero2]
  linarith [FiniteRankModel.dim_strictMono.monotone hle]

theorem dim_map_factored_le {κ : Type} [Fintype κ] (X : M.Sub (ι × n)) {B : Matrix n n K} (C : Matrix n κ K)
    (W : Matrix κ n K) (hB : B = C * W) :
    FiniteRankModel.size2 (X.map ((1 : Matrix ι ι K) ⊗ₖ B)) ≤ FiniteRankModel.size2 (X.map ((1 : Matrix ι ι K) ⊗ₖ W)) := by
  rw [hB, one_kronecker_mul, ← SubmoduleModel.Sub.map_map2]
  exact FiniteRankModel.dim_map_le _ _

end ArithmeticCore.NumberFields.ReductionPreservesDimension2
