/- Reading edition
Uses zero extension of coefficient vectors to transfer admissibility and archimedean sizes
to initial columns and show that they realize successive minima.
-/

import P.Arithmetic.L.LatticeMinimaAndCovolumeReductions

noncomputable section
namespace ArithmeticCore.FixedDegree2
open NumberField Module Matrix
open scoped Classical

namespace InitialColumnsRealizeMinima

variable {F ι : Type} [Field F] {s : ℕ}

def extendByZero9 (j : Fin (s + 1)) (a : Fin j → F) : Fin s → F :=
  fun i => if h : i.val < j.val then a ⟨i.val, h⟩ else 0

theorem extend_by_zero_castLE (j : Fin (s + 1)) (a : Fin j → F) (k : Fin j) :
    extendByZero9 j a (Fin.castLE j.is_le k) = a k := by
  simp [extendByZero9]

theorem extend_by_zero_injective (j : Fin (s + 1)) :
    Function.Injective (extendByZero9 (F := F) j) := by
  intro a b h
  funext k
  rw [← extend_by_zero_castLE j a k, ← extend_by_zero_castLE j b k, h]

theorem extend_by_zero_single (j : Fin (s + 1)) (k : Fin j) :
    extendByZero9 (F := F) j (Pi.single k 1) = Pi.single (Fin.castLE j.is_le k) 1 := by
  funext i
  by_cases h : i.val < j.val
  · simp [extendByZero9, h, Pi.single_apply, Fin.ext_iff]
  · have hNonzero : i ≠ Fin.castLE j.is_le k := fun e => h (e ▸ k.is_lt)
    simp [extendByZero9, h, hNonzero]

theorem initial_submatrix_mulVec (M : Matrix ι (Fin s) F) (j : Fin (s + 1)) (a : Fin j → F) :
    M.submatrix id (Fin.castLE j.is_le) *ᵥ a = M *ᵥ extendByZero9 j a := by
  funext l
  simp only [mulVec, dotProduct, submatrix_apply, id]
  refine Fintype.sum_of_injective (Fin.castLE j.is_le) (Fin.castLE_injective _) _ _ ?_ ?_
  · intro i hi
    have h : ¬ i.val < j.val := fun h => hi ⟨⟨i.val, h⟩, rfl⟩
    simp [extendByZero9, h]
  · intro k
    rw [extend_by_zero_castLE]

theorem initial_column_matrix_mulVec [NumberField F] [Fintype ι] [DecidableEq ι] (V : Matrix ι (Fin s) F) (C : Matrix (Fin s) (Fin s) F)
    (j : Fin (s + 1)) (a : Fin j → F) :
    initialColumnMatrix V C j *ᵥ a = V *ᵥ (C *ᵥ extendByZero9 j a) := by
  rw [initialColumnMatrix, initial_submatrix_mulVec, mulVec_mulVec]

theorem mul_initial_column_matrix_mulVec [NumberField F] [Fintype ι] [DecidableEq ι] (V : Matrix ι (Fin s) F) (C : Matrix (Fin s) (Fin s) F)
    (P : Matrix ι ι F) (j : Fin (s + 1)) (a : Fin j → F) :
    (P * initialColumnMatrix V C j) *ᵥ a = (P * V) *ᵥ (C *ᵥ extendByZero9 j a) := by
  rw [← mulVec_mulVec, initial_column_matrix_mulVec, mulVec_mulVec]

section NumberFieldCase
variable [NumberField F] [Fintype ι] [DecidableEq ι]

theorem mem_initial_admissible_vectors_iff (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
    (C : Matrix (Fin s) (Fin s) F) (j : Fin (s + 1)) (a : Fin j → F) :
    a ∈ integralLattice2 (initialColumnMatrix V C j) Φ ↔
      C *ᵥ extendByZero9 j a ∈ integralLattice2 V Φ := by
  simp only [integralLattice2, Set.mem_ofPred_eq, mul_initial_column_matrix_mulVec]

theorem initial_column_archimedean_size (V : Matrix ι (Fin s) F) (C : Matrix (Fin s) (Fin s) F)
    (j : Fin (s + 1)) (a : Fin j → F) :
    archimedeanSize (initialColumnMatrix V C j) a = archimedeanSize V (C *ᵥ extendByZero9 j a) := by
  simp only [archimedeanSize, initial_column_matrix_mulVec]

end NumberFieldCase

def initialColumnLinearMap (C : Matrix (Fin s) (Fin s) F) (j : Fin (s + 1)) :
    (Fin j → F) →ₗ[F] (Fin s → F) where
  toFun a := C *ᵥ extendByZero9 j a
  map_add' a b := by
    rw [← mulVec_add]
    congr 1
    funext i
    simp only [extendByZero9, Pi.add_apply]
    split_ifs <;> simp
  map_smul' c a := by
    rw [RingHom.id_apply, ← mulVec_smul]
    congr 1
    funext i
    simp only [extendByZero9, Pi.smul_apply]
    split_ifs <;> simp

theorem coe_initial_column_linear_map (C : Matrix (Fin s) (Fin s) F) (j : Fin (s + 1)) :
    ⇑(initialColumnLinearMap C j) = fun a => C *ᵥ extendByZero9 j a :=
  rfl

theorem mulVec_extend_by_zero_single (C : Matrix (Fin s) (Fin s) F) (j : Fin (s + 1)) (k : Fin j) :
    C *ᵥ extendByZero9 j (Pi.single k 1) = fun i => C i (Fin.castLE j.is_le k) := by
  rw [extend_by_zero_single, mulVec_single_one]
  rfl

theorem earlier_columns_subset_basis_image (C : Matrix (Fin s) (Fin s) F) (j : Fin (s + 1)) (k : Fin j) :
    (fun k' i => C i k') '' {k' | k' < Fin.castLE j.is_le k} ⊆
      (fun a => C *ᵥ extendByZero9 j a) ''
        ((fun k' => (Pi.single k' 1 : Fin j → F)) '' {k' | k' < k}) := by
  rintro _ ⟨k', hk', rfl⟩
  have hlt : k'.val < k.val := hk'
  refine ⟨Pi.single ⟨k'.val, hlt.trans k.is_lt⟩ 1, ⟨⟨k'.val, hlt.trans k.is_lt⟩, hlt, rfl⟩, ?_⟩
  change C *ᵥ extendByZero9 j _ = _
  rw [mulVec_extend_by_zero_single]
  rfl

end InitialColumnsRealizeMinima

open InitialColumnsRealizeMinima in
theorem initial_columns_realize_minima : InitialColumnsRealizeMinima := by
  intro F ι _ _ _ _ s V Φ S hV C hC j
  have hinj : Function.Injective fun a => C *ᵥ extendByZero9 j a :=
    (mulVec_injective_of_det_ne_zero hC.1).comp (extend_by_zero_injective j)
  refine ⟨⟨fun a b h => ?_, hV.2⟩, fun k => ⟨?_, fun a ha hSpan => ?_⟩, fun k => ?_⟩
  · rw [initial_column_matrix_mulVec, initial_column_matrix_mulVec] at h
    exact hinj (hV.1 h)
  · rw [mem_initial_admissible_vectors_iff, mulVec_extend_by_zero_single]
    exact (hC.2 _).1
  · rw [mem_initial_admissible_vectors_iff] at ha
    rw [initial_column_archimedean_size, initial_column_archimedean_size, mulVec_extend_by_zero_single]
    refine (hC.2 _).2 _ ha fun hmem => hSpan ?_
    have h' := Submodule.span_mono (R := F) (earlier_columns_subset_basis_image C j k) hmem
    rw [← coe_initial_column_linear_map (C := C), Submodule.span_image] at h'
    obtain ⟨b, hb, hba⟩ := h'
    rwa [← hinj hba]
  · rw [initial_column_archimedean_size, mulVec_extend_by_zero_single]

end ArithmeticCore.FixedDegree2
