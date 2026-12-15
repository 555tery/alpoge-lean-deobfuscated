/- Reading edition
Proves finitely many nonzero vector families over field extensions of an infinite field
admit a single coefficient choice whose linear combination is nonzero in every family.
-/

module
public import P.AbelianHeights.A.AlgebraicInputStatements

@[expose] public section

namespace ArithmeticCore.AbelianHeights2.SlotRelation

theorem exists_common_nonvanishing_combination : GenericLinearCombinationNonzero := by
  classical
  intro k Λ D _ _ _ _ S _ _ v hWitness
  have hNonzero : ∀ j, LinearMap.ker (Fintype.linearCombination k (v j)) ≠ ⊤ := by
    intro j htop
    obtain ⟨l, hl⟩ := Function.ne_iff.mp (hWitness j)
    have hmem : Pi.single l (1 : k) ∈ LinearMap.ker (Fintype.linearCombination k (v j)) :=
      htop ▸ Submodule.mem_top
    exact hl (by simpa [Fintype.linearCombination_apply_single] using hmem)
  obtain ⟨c, hc⟩ := Submodule.exists_forall_notMem_of_forall_ne_top _ hNonzero
  exact ⟨c, fun j => by simpa [Fintype.linearCombination_apply] using hc j⟩

end ArithmeticCore.AbelianHeights2.SlotRelation
