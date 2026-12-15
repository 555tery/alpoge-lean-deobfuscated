/- Reading edition
Replaces zero entries by one and prepends one to construct nonzero coordinates generating
the same field, then packages them with a derivation basis.
-/

module
public import P.Vojta.A.AlgebraicSizeEstimateAssembly
public import P.Vojta.A.ArithmeticHeightConjectureForms
public import P.Vojta.E.ExplicitHeightBoundImplications

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.CoordinateHeightReduction
open MvPolynomial Module StatementData ArithmeticCore.V ArithmeticCore.V.Vojta

variable {C : Type} [Field C] [CharZero C] {ι : Type} [Fintype ι]

open Classical in
def nonzeroEntry (W : ι → C) (i : ι) : C := if W i = 0 then 1 else W i

theorem nonzero_entry_ne_zero (W : ι → C) (i : ι) : nonzeroEntry W i ≠ 0 := by
  unfold nonzeroEntry
  split_ifs with h
  · exact one_ne_zero
  · exact h

theorem nonzero_entry_mem_gen (W : ι → C) (i : ι) : nonzeroEntry W i ∈ gen W := by
  unfold nonzeroEntry
  split_ifs
  · exact one_mem _
  · exact IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩

def paddedCoordinates (W : ι → C) : Fin (Fintype.card ι + 1) → C :=
  Fin.cons 1 fun b => nonzeroEntry W ((Fintype.equivFin ι).symm b)

theorem padded_coordinates_mem_gen (W : ι → C) (b : Fin (Fintype.card ι + 1)) : paddedCoordinates W b ∈ gen W := by
  induction b using Fin.cases with
  | zero => simp [paddedCoordinates]
  | succ b => simpa [paddedCoordinates] using nonzero_entry_mem_gen W _

theorem adjoin_padded_coordinates_eq_gen (W : ι → C) : IntermediateField.adjoin ℚ (Set.range (paddedCoordinates W)) = gen W := by
  refine le_antisymm (IntermediateField.adjoin_le_iff.2 ?_) (IntermediateField.adjoin_le_iff.2 ?_)
  · rintro _ ⟨b, rfl⟩
    exact padded_coordinates_mem_gen W b
  · rintro _ ⟨i, rfl⟩
    by_cases hi : W i = 0
    · rw [hi]; exact zero_mem _
    · refine IntermediateField.subset_adjoin _ _ ⟨(Fintype.equivFin ι i).succ, ?_⟩
      simp [paddedCoordinates, nonzeroEntry, hi]

def pairCoords (W : ι → C) (b : Fin (Fintype.card ι + 1)) : gen W := ⟨paddedCoordinates W b, padded_coordinates_mem_gen W b⟩

theorem adjoin_pair_coords_eq_top (W : ι → C) : IntermediateField.adjoin ℚ (Set.range (pairCoords W)) = ⊤ := by
  refine eq_top_iff.2 fun z _ => ?_
  have hz : (z : C) ∈ (IntermediateField.adjoin ℚ (Set.range (pairCoords W))).map (gen W).val := by
    rw [IntermediateField.adjoin_map, ← Set.range_comp]
    exact (adjoin_padded_coordinates_eq_gen W).symm ▸ z.2
  obtain ⟨z', hz', hzAux⟩ := hz
  exact (Subtype.ext hzAux : z' = z) ▸ hz'

def pairOfGenerators (W : ι → C) {n : ℕ} (shiftDerivation : Basis (Fin n) (gen W) (Derivation ℚ (gen W) (gen W))) : Pair where
  K := gen W
  M := Fintype.card ι
  x := pairCoords W
  x_zero := Subtype.ext (by simp [pairCoords, paddedCoordinates])
  x_ne b h := by
    have h' : paddedCoordinates W b = 0 := congrArg Subtype.val h
    induction b using Fin.cases with
    | zero => simp [paddedCoordinates] at h'
    | succ b => exact nonzero_entry_ne_zero W _ (by simpa [paddedCoordinates] using h')
  auxProof := adjoin_pair_coords_eq_top W
  n := n
  shiftDerivation := shiftDerivation
  r := 1
  g _ := 1
  deg _ := 0
  homogeneous _ := isHomogeneous_one _ _
  proper := ⟨0, by simp⟩

def pairCoordIndex (T₀ : Finset ι) (s : Fin T₀.card) : Fin (Fintype.card ι + 1) :=
  (Fintype.equivFin ι (T₀.equivFin.symm s : ι)).succ

end ArithmeticResults.LogCotangent2.CoordinateHeightReduction
