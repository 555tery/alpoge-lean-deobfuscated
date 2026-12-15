/- Reading edition
Combines realization of minima by initial columns with a matrix bound to estimate partial
sums of successive minima using local bounds on leading minors.
-/

import P.Arithmetic.L.LatticeMinimaAndCovolumeReductions

noncomputable section
namespace ArithmeticCore.FixedDegree2
open NumberField Module Matrix
open ArithmeticCore.One (lead)

namespace MinimaBoundFromInitialColumns
variable {F ι : Type} [Field F] {s : ℕ}

theorem mul_initial_column_matrix [Fintype ι] (A : Matrix ι ι F) (V : Matrix ι (Fin s) F)
    (C : Matrix (Fin s) (Fin s) F) (j : Fin (s + 1)) :
    A * initialColumnMatrix V C j = (A * (V * C)).submatrix id (Fin.castLE j.is_le) := by
  ext i k
  simp [initialColumnMatrix, Matrix.mul_apply]

theorem reduction_baseChange (τ₀ : Fin s → ι) (j : Fin (s + 1)) (τ : Fin j → ι) :
    ∃ τ' : Fin s → ι, τ' ∘ Fin.castLE j.is_le = τ := by
  refine ⟨fun k => if h : k.val < j.val then τ ⟨k.val, h⟩ else τ₀ k, ?_⟩
  funext k
  simp [Fin.castLE, k.isLt]

theorem nonempty_row_map_of_mulVec_injective [Fintype ι] (V : Matrix ι (Fin s) F) (hV : Function.Injective V.mulVec) :
    Nonempty (Fin s → ι) := by
  by_cases hι : Nonempty ι
  · exact ⟨fun _ => hι.some⟩
  · rcases Nat.eq_zero_or_pos s with hs | hs
    · subst hs
      exact ⟨Fin.elim0⟩
    · exfalso
      have hSingleNe : (Pi.single (⟨0, hs⟩ : Fin s) (1 : F) : Fin s → F) ≠ 0 := by
        intro h
        have := congrFun h ⟨0, hs⟩
        simp at this
      exact hSingleNe (hV (funext fun i => (hι ⟨i⟩).elim))

theorem sum_cast_le_eq_sum_filter_lt (j : Fin (s + 1)) (f : Fin s → ℝ) :
    ∑ k : Fin j, f (Fin.castLE j.is_le k) = ∑ k : Fin s with k.val < j.val, f k := by
  refine Finset.sum_nbij (fun k => Fin.castLE j.is_le k) ?_ ?_ ?_ ?_
  · intro k _
    simp [Fin.castLE, k.isLt]
  · intro a _ b _ h
    exact Fin.castLE_injective _ h
  · intro k hk
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hk
    exact ⟨⟨k.val, hk⟩, by simp, rfl⟩
  · intro k _
    rfl

end MinimaBoundFromInitialColumns

open MinimaBoundFromInitialColumns in
theorem minima_bound_from_initial_columns : MinimaBoundFromInitialColumns := by
  intro hFAux hAux F ι _ _ _ _ s V Φ S hSt C hC j T o o' ho ho'
  obtain ⟨witness, hWitness, hSpec⟩ := hFAux F ι s V Φ S hSt C hC j
  obtain ⟨τ₀⟩ := nonempty_row_map_of_mulVec_injective V hSt.1
  have key := hAux F ι j (initialColumnMatrix V C j) Φ S witness hWitness T o o' ?_ ?_
  · rw [← sum_cast_le_eq_sum_filter_lt j (fun k => Real.log (archimedeanSize V (fun i => C i k)))]
    simpa only [hSpec] using key
  · intro w hw τ
    obtain ⟨τ', hτ'⟩ := reduction_baseChange τ₀ j τ
    have h := ho w hw τ'
    rw [mul_initial_column_matrix, Matrix.submatrix_submatrix, ← hτ']
    simpa [lead] using h
  · intro w τ
    obtain ⟨τ', hτ'⟩ := reduction_baseChange τ₀ j τ
    have h := ho' w τ'
    rw [← hτ']
    simpa [lead, initialColumnMatrix, Matrix.submatrix_submatrix] using h

end ArithmeticCore.FixedDegree2
