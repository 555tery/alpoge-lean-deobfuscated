/- Reading edition
Proves basic facts about proper closed subsets of an integral variety, namely finitely
many nonzero functions are units off one, divisor supports lie in one, and finite unions
stay proper.
-/

module
public import P.Arithmetic.A.ArithmeticReductionStatements
public import P.Arithmetic.L.LocalRingsAndPointEvaluation

@[expose] public section

namespace ArithmeticCore.Complete2

open AlgebraicGeometry TopologicalSpace ArithmeticCore.V.SchemeSetting2 Variety2

namespace GenericProperClosedFacts

variable {k : Type} [Field k] {V : Variety2 k}

private theorem ne_top_iff_genericPoint_not_mem (Z : Closeds V.X) : Z ≠ ⊤ ↔ genericPoint V.X ∉ Z := by
  constructor
  · intro hDataZ hη
    refine hDataZ (eq_top_iff.2 fun x _ => ?_)
    exact ((genericPoint_spec V.X).specializes (Set.mem_univ x)).mem_closed Z.isClosed hη
  · rintro hη rfl
    exact hη trivial

private theorem exists_open_genericPoint_unit (f : V.K) :
    ∃ U : V.X.Opens, genericPoint V.X ∈ U ∧ (f ≠ 0 → ∀ y ∈ U, IsUnitAt2 y f) := by
  obtain ⟨U₁, h₁, hU₁⟩ := exists_open_regular_of_regularAt (is_regular_at_generic_point (X := V.X) f)
  obtain ⟨U₂, h₂, hU₂⟩ := exists_open_regular_of_regularAt (is_regular_at_generic_point (X := V.X) f⁻¹)
  exact ⟨U₁ ⊓ U₂, ⟨h₁, h₂⟩, fun hf y hy => ⟨hf, hU₁ y hy.1, hU₂ y hy.2⟩⟩

private theorem exists_proper_closed_isUnitAt_of_finite (Φ : Set V.K) (hΦ : Φ.Finite) (h0 : 0 ∉ Φ) :
    ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ ∀ x ∉ Z, ∀ f ∈ Φ, IsUnitAt2 x f := by
  choose U hGenericMem3 hU using exists_open_genericPoint_unit (V := V)
  refine ⟨⟨⋃ f ∈ Φ, ((U f : Set V.X))ᶜ,
    hΦ.isClosed_biUnion fun f _ => (U f).isOpen.isClosed_compl⟩, ?_, ?_⟩
  · refine (ne_top_iff_genericPoint_not_mem _).2 fun hη => ?_
    obtain ⟨f, _, hf⟩ := Set.mem_iUnion₂.mp hη
    exact hf (hGenericMem3 f)
  · intro x hx f hf
    refine hU f (fun h => h0 (h ▸ hf)) x ?_
    by_contra hn
    exact hx (Set.mem_iUnion₂.mpr ⟨f, hf, hn⟩)

private theorem exists_proper_closed_supset_support (D : V.Divisor2) : ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ D.exists_proper_closed_supset_support ⊆ Z := by
  obtain ⟨U, hGenericMem3, hU⟩ := D.locally (genericPoint V.X)
  obtain ⟨U', hUOpen, hU'⟩ := exists_open_genericPoint_unit (D.eqn (genericPoint V.X))
  refine ⟨⟨((U ⊓ U' : V.X.Opens) : Set V.X)ᶜ, (U ⊓ U').isOpen.isClosed_compl⟩, ?_, ?_⟩
  · exact (ne_top_iff_genericPoint_not_mem _).2 fun hη => hη ⟨hGenericMem3, hUOpen⟩
  · intro y hy hyU
    apply hy
    have h₁ := hU y hyU.1
    have h₂ := hU' (D.eqn_ne_zero _) y hyU.2
    have hy0 := D.eqn_ne_zero y
    have hEta := D.eqn_ne_zero (genericPoint V.X)
    have heq : D.eqn y = D.eqn (genericPoint V.X) * (D.eqn (genericPoint V.X) / D.eqn y)⁻¹ := by
      field_simp
    rw [heq]
    exact h₂.mul h₁.inv2

private theorem exists_proper_closed_ge_of_finite (ι : Type) [Finite ι] (Z : ι → Closeds V.X) (hDataZ : ∀ i, Z i ≠ ⊤) :
    ∃ Z' : Closeds V.X, Z' ≠ ⊤ ∧ ∀ i, Z i ≤ Z' := by
  refine ⟨⟨⋃ i, (Z i : Set V.X), isClosed_iUnion_of_finite fun i => (Z i).isClosed⟩, ?_, ?_⟩
  · refine (ne_top_iff_genericPoint_not_mem _).2 fun hη => ?_
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hη
    exact (ne_top_iff_genericPoint_not_mem _).1 (hDataZ i) hi
  · intro i x hx
    exact Set.mem_iUnion.mpr ⟨i, hx⟩

end GenericProperClosedFacts

open GenericProperClosedFacts in
theorem generic_closed_facts_hold : GenericProperClosedFacts := fun _ _ _ =>
  ⟨exists_proper_closed_isUnitAt_of_finite, exists_proper_closed_supset_support, exists_proper_closed_ge_of_finite⟩

end ArithmeticCore.Complete2
