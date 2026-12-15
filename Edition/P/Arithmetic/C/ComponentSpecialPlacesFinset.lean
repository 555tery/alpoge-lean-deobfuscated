/- Reading edition
Defines the finite set of special places on a reduction component coming from nodes and
marked branches, proves injectivity of branch inclusion, characterizes membership, and
bounds its cardinality by the component special count.
-/

import P.Arithmetic.H.HypothesisBundleChainFirstHalf

noncomputable section
namespace ArithmeticCore.Pipeline.NodalParameterChange
open coordinateData.V IsLocalRing
open scoped Classical

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {f : L} {m : ℕ}
  {Q : Fin m → Place2 K L}

theorem inj_on_branch_mk (V : ResidualTranscendentalValuation L W) (s : Set (Place2 (ResidueField W) V.residueField4)) :
    Set.InjOn (fun P : Place2 (ResidueField W) V.residueField4 => (⟨V, P⟩ : GoodReductionData L W)) s := fun _ _ _ _ h => by simpa using h

def spec (ν : MarkedReductionData W f Q) (V : ResidualTranscendentalValuation L W) : Finset (Place2 (ResidueField W) V.residueField4) :=
  (ν.N ∪ Finset.univ.image ν.points9).preimage (fun P => (⟨V, P⟩ : GoodReductionData L W)) (inj_on_branch_mk V _)

theorem mem_spec_iff (ν : MarkedReductionData W f Q) {V : ResidualTranscendentalValuation L W} {P : Place2 (ResidueField W) V.residueField4} :
    P ∈ spec ν V ↔ ⟨V, P⟩ ∈ ν.N ∨ ⟨V, P⟩ ∈ Set.range ν.points9 := by
  rw [spec, Finset.mem_preimage]
  simp

theorem card_spec_le_special_count (ν : MarkedReductionData W f Q) (V : ResidualTranscendentalValuation L W) : ((spec ν V).card : ℤ) ≤ ν.formally_smooth_special_fiber V := by
  have h1 : (spec ν V).card ≤ ((ν.N ∪ Finset.univ.image ν.points9).filter fun b => b.1 = V).card :=
    Finset.card_le_card_of_injOn (fun P => ⟨V, P⟩) (fun P hP => by
      simp only [Finset.coe_filter, Set.mem_setOf_eq]
      exact ⟨Finset.mem_preimage.1 (Finset.mem_coe.1 hP), trivial⟩) (inj_on_branch_mk V _)
  have h2 : ((ν.N ∪ Finset.univ.image ν.points9).filter fun b => b.1 = V).card ≤
      (ν.N.filter fun b => b.1 = V).card + (Finset.univ.filter fun j => (ν.points9 j).1 = V).card := by
    rw [Finset.filter_union]
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
    rw [Finset.filter_image]
    exact Finset.card_image_le
  simp only [MarkedReductionData.formally_smooth_special_fiber, MarkedReductionData.componentBranchCount]
  omega

end ArithmeticCore.Pipeline.NodalParameterChange
