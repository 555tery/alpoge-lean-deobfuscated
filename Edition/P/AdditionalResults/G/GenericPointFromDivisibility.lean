/- Reading edition
Uses divisibility of algebraic points and the closed subgroup hypothesis to obtain a
generic point over a field extension for a model with spanning closed forms.
-/

import P.AdditionalResults.S.SemiabelianChartsAndHeightStatements
import P.Consequences.S.StabilizersDifferentialsAndArithmeticDescent
import P.Consequences.S.SpecialisationLocusInterface
import P.Consequences.L.LogFormGenericityAndHeightStatements
import P.Consequences.G.GenericPointDerivationFrameExistence
import P.AdditionalResults.P.PolynomialVanishingAcrossFieldExtensions

namespace AbelianSetting2.AbelianGroupModel.SemiabelianCosetBoundTransfer

open ArithmeticResults.LogCotangent2 MvPolynomial

theorem exists_generic_point_of_divisible (closed_subgroup_structure : ClosedSubgroupFiniteIndexModel) {K : Ground2} [NumberField K] {r n : ℕ}
    {ρ : Fin n → MvPolynomial (Fin (r + 1)) K} (hρ : Homogeneous2 ρ) {ω : importedLogForms ρ} (H : ω.importedGroupLaw)
    (span : ω.Spanning2) (closed : ω.Closed2) (hDivisible4 : ∀ m : ℕ, m ≠ 0 → ∀ p : H.RationalPoint2 Algebraic2, ∃ q, m • q = p) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (o : Fin (r + 1)) (ζ : Fin (r + 1) → L), ω.IsGenericPoint2 o ζ := by
  classical
  have : IsAlgClosure K Algebraic2 := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) K⟩
  let S : ProductCompatibility := ⟨K, r, Fin n, ρ, hρ, ω, H, span, closed, Algebraic2⟩
  obtain ⟨H₀, hc⟩ := closed_subgroup_structure S ⊤ fun _ _ => trivial
  obtain ⟨N, hN, hIdealMem8⟩ := ProductCompatibility.isGenericDivisibleSubgroup.exists_smul_mem_of_finiteIndex S hc
  obtain ⟨-, -, -, K₀, _, _, _, _, Z, ⟨o, ξ, hBounds2, hDataZ, -⟩, hloc⟩ := hc
  have imported_bound_spec : ∀ p : S.G.RationalPoint2 S.E, Z.Specialises2 S.E p := fun p => by
    obtain ⟨q, rfl⟩ := hDivisible4 N hN p
    change N • q ∈ S.specialisations Z
    rw [hloc]
    exact hIdealMem8 q trivial
  let L := IntermediateField.adjoin K (Set.range ξ)
  let ζ : Fin (r + 1) → L := fun l => ⟨ξ l, IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩⟩
  have hVal2 : ∀ q : MvPolynomial (Fin (r + 1)) K, aeval ξ q = L.val (aeval ζ q) := fun q =>
    GenericFrameExistenceReduction.aeval_comp_alg_hom L.val ζ q
  refine ⟨L, inferInstance, inferInstance, o, ζ, ⟨hBounds2.1, Subtype.ext hBounds2.2.1, fun i => ?_⟩, ?_, ?_⟩
  · exact L.val.injective (show L.val (aeval ζ (ρ i)) = L.val 0 by rw [map_zero, ← hVal2]; exact hBounds2.2.2 i)
  · apply IntermediateField.lift_injective
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    rfl
  intro L' _ _ P q m hq h0
  have hAeval2 : aeval ξ q = 0 := by rw [hVal2, h0, map_zero]
  have hE : ∀ p : S.G.RationalPoint2 S.E, aeval p.1.rep q = 0 := by
    intro p
    have hqAux6 := imported_bound_spec p (q.map (algebraMap K Algebraic2)) m (hq.map _) (by
      obtain ⟨u, -, hu⟩ := importedLogForms.RationalPoint2.Has2.exists_finite_approx_smul hDataZ (importedLogForms.RationalPoint2.has_rep Z)
      rw [hu, GenericFrameExistenceReduction.aeval_smul_of_is_homogeneous4 (hq.map _), aeval_map_algebraMap, hAeval2, mul_zero])
    rwa [aeval_map_algebraMap] at hqAux6
  obtain ⟨o', x, hx, hPx⟩ := importedLogForms.RationalPoint2.exists_normalized_rep hρ P
  have hxq : aeval x q = 0 := by
    refine HomogeneousGenericPoints.aeval_eq_zero_of_vanishes_on_algClosed_zeros (E := Algebraic2) (Set.range ρ ∪ {X o' - 1}) x ?_ q fun y hy => ?_
    · rintro _ (⟨i, rfl⟩ | h)
      · exact hx.2.2 i
      · rw [Set.mem_singleton_iff.1 h, map_sub, aeval_X, hx.2.1, map_one, sub_self]
    · have hyo : y o' = 1 := by
        have := hy (X o' - 1) (.inr rfl)
        rwa [map_sub, aeval_X, map_one, sub_eq_zero] at this
      obtain ⟨p, hp⟩ := importedLogForms.RationalPoint2.exists_point_of_equations (ω := ω) hρ (fun i => hy _ (.inl ⟨i, rfl⟩))
        ⟨o', hx.1, by rw [hyo]; exact one_ne_zero⟩
      obtain ⟨u, hu0, hu⟩ := importedLogForms.RationalPoint2.Has2.exists_finite_approx_smul hp (importedLogForms.RationalPoint2.has_rep p)
      have := hE p
      rw [hu, GenericFrameExistenceReduction.aeval_smul_of_is_homogeneous4 hq] at this
      exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ hu0)
  obtain ⟨u, -, hu⟩ := importedLogForms.RationalPoint2.Has2.exists_finite_approx_smul hPx (importedLogForms.RationalPoint2.has_rep P)
  rw [hu, GenericFrameExistenceReduction.aeval_smul_of_is_homogeneous4 hq, hxq, mul_zero]

end AbelianSetting2.AbelianGroupModel.SemiabelianCosetBoundTransfer
