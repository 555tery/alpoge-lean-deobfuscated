/- Reading edition
Shows that all normalised coordinates of a finitely generated subgroup over an algebraic
extension lie in a single finite extension of the base field.
-/

module
public import P.Consequences.D.DenseSubgroupsAndLogFormCriteria

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open MvPolynomial

theorem fg_subgroup_field_of_definition : FinitelyGeneratedFieldOfDefinition := by
  intro k _ r ι ρ hρ ω G E _ _ _ Γ hΓ
  classical
  obtain ⟨S, hS⟩ := hΓ
  let T : Set E := ⋃ P ∈ (S : Set (G.RationalPoint2 E)), Set.range fun shiftedVertexProduct : Fin (r + 1) × Fin (r + 1) =>
    (P : ω.RationalPoint2 E).1.rep shiftedVertexProduct.2 / (P : ω.RationalPoint2 E).1.rep shiftedVertexProduct.1
  have hT : T.Finite := Set.Finite.biUnion S.finite_toSet fun _ _ => Set.finite_range _
  haveI : Finite T := hT.to_subtype
  let F := IntermediateField.adjoin k T
  have hrange : Γ ≤ (G.map hρ F.val).range := by
    rw [← hS, AddSubgroup.closure_le]
    intro P hP
    have hrep : (P : ω.RationalPoint2 E).1.rep ≠ 0 := (importedLogForms.RationalPoint2.has_rep (P :
        ω.RationalPoint2 E)).ne_zero_of_ne_zero
    obtain ⟨b, hb⟩ := Function.ne_iff.1 hrep
    replace hb : (P : ω.RationalPoint2 E).1.rep b ≠ 0 := hb
    have hx := (importedLogForms.RationalPoint2.has_rep (P : ω.RationalPoint2 E)).smul (inv_ne_zero hb)
    refine (G.mem_range_map_iff_coords_mem hρ F.val (b := b) hx (by simp [hb])).2 fun l => ⟨⟨_, IntermediateField.subset_adjoin k T
      (Set.mem_biUnion hP ⟨(b, l), rfl⟩)⟩, ?_⟩
    simp [div_eq_inv_mul]
  refine ⟨F, IntermediateField.finiteDimensional_adjoin fun x _ =>
    (Algebra.IsAlgebraic.isAlgebraic x).isIntegral, fun γ hγ x b hx hb l => ?_⟩
  obtain ⟨y, hy⟩ := (G.mem_range_map_iff_coords_mem hρ F.val hx hb).1 (hrange hγ) l
  rw [← hy]
  exact y.2

end ArithmeticResults.LogCotangent2
