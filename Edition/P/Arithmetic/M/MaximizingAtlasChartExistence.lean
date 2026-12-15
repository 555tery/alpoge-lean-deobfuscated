/- Reading edition
Shows that a point lying in some atlas chart admits a chart satisfying the maximizing
condition at each place.
-/

module
public import P.Arithmetic.A.ArithmeticReductionStatements
public import P.Arithmetic.L.LocalRingsAndPointEvaluation

@[expose] public section

noncomputable section
namespace ArithmeticCore.Complete2.AtlasMainInequalityReduction
open NumberField Module TopologicalSpace ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.SchemeSetting2
    ArithmeticCore.Complete2 Variety2

theorem exists_isMaximizingPair2 {k : Type} [Field k] [NumberField k] {V : Variety2 k} {q s : ℕ} (𝒜 : V.Atlas2 q s)
    {F : Type} [Field F] [NumberField F] [Algebra k F] (P : V.RationalPoint2 F) (hP : ∃ i, P.pt ∈ (𝒜.U i).1) (w : IndexSet F) :
    ∃ i, 𝒜.IsMaximizingPair P w i := by
  classical
  obtain ⟨i, hi, hMin2⟩ := Finset.exists_min_image (Finset.univ.filter fun i => P.pt ∈ (𝒜.U i).1)
    (fun i => Finset.univ.fold max 1 fun j => w.norm (P.value2 (𝒜.t i j)))
    (by obtain ⟨i, h⟩ := hP; exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩)
  refine ⟨i, (Finset.mem_filter.1 hi).2, fun i' hi' B hB hb j => ?_⟩
  have h1 : w.norm (P.value2 (𝒜.t i j)) ≤ Finset.univ.fold max 1 fun j => w.norm (P.value2 (𝒜.t i j)) :=
    (Finset.le_fold_max _).2 (Or.inr ⟨j, Finset.mem_univ _, le_rfl⟩)
  have h2 := hMin2 i' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi'⟩)
  have h3 : (Finset.univ.fold max 1 fun j => w.norm (P.value2 (𝒜.t i' j))) ≤ B :=
    (Finset.fold_max_le _).2 ⟨hB, fun j _ => hb j⟩
  linarith

end ArithmeticCore.Complete2.AtlasMainInequalityReduction
