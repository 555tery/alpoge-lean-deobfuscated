/- Reading edition
Shows that lower triangular matrices preserve the coordinate submodule of a monotone
family and that nonzero diagonal entries give equality under pullback.
-/

module

public import P.Auxiliary.C.CoordinateFiltrationsAndSupportBounds

@[expose] public section

namespace AuxiliaryTheory.LocalModels
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {n : ℕ} {U : Fin n → M.Sub Unit} {T : Matrix (Fin n) (Fin n) K}

theorem map_sigmaTensor_le_of_lowerTriangular (hU : Monotone U) (hT : ∀ i j, i < j → T i j =
    0) : (productSub U).map T ≤ productSub U := by
  rintro _ ⟨x, hx, rfl⟩
  refine (mem_sigmaTensor_iff U _).2 fun i => ?_
  have e : (fun _ : Unit => act2 M.W T x i) = ∑ j, T i j • fun _ : Unit => x j := by
    funext u
    simp [act2]
  rw [e]
  refine Submodule.sum_mem _ fun j _ => ?_
  rcases lt_or_ge i j with h | h
  · rw [hT i j h, zero_smul]
    exact Submodule.zero_mem _
  · exact Submodule.smul_mem _ _ (hU h ((mem_sigmaTensor_iff U x).1 hx j))

theorem comap_sigmaTensor_of_lowerTriangular (hU : Monotone U) (hT : ∀ i j, i < j → T i j = 0) (hd : ∀ i, T i i ≠ 0) :
    (productSub U).comap2 T = productSub U := by
  refine le_antisymm (fun x hx => (mem_sigmaTensor_iff U x).2 fun i => ?_) fun x hx =>
      map_sigmaTensor_le_of_lowerTriangular hU hT ⟨x, hx, rfl⟩
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have e : (fun _ : Unit => x i) = (T i i)⁻¹ • ((fun _ : Unit => act2 M.W T x i) -
        ∑ j ∈ Finset.univ.erase i, T i j • fun _ : Unit => x j) := by
      funext u
      simp [act2, smul_smul, hd i]
    rw [e]
    refine Submodule.smul_mem _ _ (Submodule.sub_mem _ ((mem_sigmaTensor_iff U _).1 hx i) (Submodule.sum_mem _ fun j hj => ?_))
    rcases (Finset.ne_of_mem_erase hj).lt_or_gt with h | h
    · exact Submodule.smul_mem _ _ (hU h.le (ih j h))
    · rw [hT i j h, zero_smul]
      exact Submodule.zero_mem _

end AuxiliaryTheory.LocalModels
