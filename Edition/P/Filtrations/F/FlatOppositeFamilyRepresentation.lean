/- Reading edition
Establishes complement and splitting identities for represented sets and realizes finite
compatible opposite filtration pairs in one flat by functions and their negatives.
-/

module

public import P.Filtrations.F.FlatSetRepresentationsAndTailMoments
public import P.Auxiliary.O.OppositeFiltrationsAndStepDistances

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.Filtration2
open MetricCone
namespace Flat
variable {L : Type*} [CompleteValuedLattice L] {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {Φ : Flat L ν}
  {f g : Ω → ℝ} {x y z : Filtration2 L} {A B : Set Ω} {S T : L}

theorem consistentBlockSum.unique2 (hS : Φ.consistentBlockSum A S) (hT : Φ.consistentBlockSum A T) : S = T :=
    le_antisymm (hS.mono hT subset_rfl) (hT.mono hS subset_rfl)

theorem consistentBlockSum.congr (hS : Φ.consistentBlockSum A S) (h : A = B) : Φ.consistentBlockSum B S := h ▸ hS

theorem of_equiv2 (hx : Φ.Rep f x) (hy : Φ.Rep (fun ω => -f ω) y) : IsOpposite x y := by
  have := Φ.add hx hy
  simp only [add_neg_cancel] at this
  exact unique2 this Φ.topPath

theorem eval_pairing_cancels (hx : Φ.Rep f x) (hy : Φ.Rep (fun ω => -f ω) y) (hz : Φ.Rep g z) : CancelsOnSteps x y z := by
  rw [(of_equiv2 hx hy).compatible_iff_inner_add_eq_zero, Φ.inner_eq_integral_mul hz hx, Φ.inner_eq_integral_mul hz hy]
  simp only [mul_neg, integral_neg, add_neg_cancel]

theorem rep_neg (hx : Φ.Rep f x) (hy : Φ.Rep g y) (h : IsOpposite x y) : Φ.Rep (fun ω => -f ω) y := by
  obtain ⟨u, hu⟩ := Φ.ex (Φ.measurable_coe_real hx).neg (Φ.memLp hx).neg
  rwa [(of_equiv2 hx hu).eq_of_compatible_opposite h (eval_pairing_cancels hx hu hy)]

variable [IsFiniteMeasure ν]
theorem consistentBlockSum_empty (Φ : Flat L ν) : Φ.consistentBlockSum ∅ ⊥ := by
  obtain ⟨S, hS⟩ := Φ.exists_consistentBlockSum .empty
  rwa [← CompleteValuedLattice.eq_bot_of_val_nonpos (a := S) (by rw [hS.val_eq_measure, measureReal_empty])]

theorem consistentBlockSum_univ (Φ : Flat L ν) : Φ.consistentBlockSum univ ⊤ := by
  obtain ⟨S, hS⟩ := Φ.exists_consistentBlockSum .univ
  rwa [← CompleteValuedLattice.eq_top_of_total_le (a := S) (by rw [hS.val_eq_measure, Φ.real_univ_eq_rank])]

theorem consistentBlockSum.finset_sup2 {J : Type*} (s : Finset J) {E : J → Set Ω} {U : J → L} (h : ∀ j ∈ s,
    Φ.consistentBlockSum (E j) (U j)) :
    Φ.consistentBlockSum (⋃ j ∈ s, E j) (s.sup U) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Φ.consistentBlockSum_empty
  | insert j s _ ih =>
    rw [Finset.set_biUnion_insert, Finset.sup_insert]
    exact (h j (Finset.mem_insert_self j s)).sup2 (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem consistentBlockSum.isCompl_step_of_no_atom (hS : Φ.consistentBlockSum A S) (hT : Φ.consistentBlockSum Aᶜ T) : IsCompl S T :=
  ⟨disjoint_iff.2 (((hS.inf2 hT).congr (inter_compl_self A)).unique2 Φ.consistentBlockSum_empty),
    codisjoint_iff.2 (((hS.sup2 hT).congr (union_compl_self A)).unique2 Φ.consistentBlockSum_univ)⟩

theorem consistentBlockSum.split {U : L} (hS : Φ.consistentBlockSum A S) (hT : Φ.consistentBlockSum Aᶜ T) (hU :
    Φ.consistentBlockSum B U) : U = (U ⊓ S) ⊔ (U ⊓ T) :=
  hU.unique2 (((hU.inf2 hS).sup2 (hU.inf2 hT)).congr (inter_union_compl B A))

theorem rep_of_superlevel_steps (hf : Measurable f) (h2 : MemLp f 2 ν) (h : ∀ a, Φ.consistentBlockSum (f ⁻¹' Ici a)
    (x.step a)) : Φ.Rep f x := by
  obtain ⟨u, hu⟩ := Φ.ex hf h2
  rwa [show x = u from Filtration2.ext (funext fun a => (h a).unique2 (consistentBlockSum_superlevel hu a))]

theorem translate2 (hx : Φ.Rep f x) (c : ℝ) : Φ.Rep (fun ω => f ω + c) (x.translate2 c) :=
  rep_of_superlevel_steps ((Φ.measurable_coe_real hx).add_const c) ((Φ.memLp hx).add (memLp_const c)) fun a =>
    (consistentBlockSum_superlevel hx (a - c)).congr (by ext ω; simp)
end Flat

theorem CompatibleOppositePairs.exists_flat_rep_neg {L : Type*} [CompleteValuedLattice L] {J : Type} [Fintype J]
    {x x' : J → Filtration2 L} (h : CompatibleOppositePairs x x') :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (ν : Measure Ω) (_ : IsFiniteMeasure ν) (Φ : Flat L ν) (f : J → Ω → ℝ),
      ∀ j, Φ.Rep (f j) (x j) ∧ Φ.Rep (fun ω => -f j ω) (x' j) := by
  have H : CompatibleOppositePairs (Sum.elim x x') (Sum.elim x' x) := by
    refine ⟨fun j => ?_, fun i j => ?_⟩
    · cases j with
      | inl j => exact h.of_equiv2 j
      | inr j => exact (h.of_equiv2 j).symm
    · rcases i with i | i <;> rcases j with j | j
      exacts [h.eval_pairing_cancels i j, (h.eval_pairing_cancels i j).symm,
          (h.eval_pairing_cancels i j).imp CancelsOnSteps.symm CancelsOnSteps.symm,
        (h.eval_pairing_cancels i j).symm.imp CancelsOnSteps.symm CancelsOnSteps.symm]
  obtain ⟨ν, fin, Φ, rep⟩ := H.exists_flat_coordinate_representation
  exact ⟨_, _, ν, fin, Φ, fun j ω => ω (.inl j), fun j =>
    ⟨rep (.inl j), Flat.rep_neg (rep (.inl j)) (rep (.inr j)) (h.of_equiv2 j)⟩⟩

end AuxiliaryTheory.Filtration2
