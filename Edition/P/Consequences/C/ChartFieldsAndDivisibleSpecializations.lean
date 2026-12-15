/- Reading edition
Shows that normalized chart representatives generate the same intermediate field and that
a specialization set forming a subgroup is divisible.
-/

module
public import P.Consequences.U.UniformBoundsForArithmeticPointActions
public import P.Consequences.D.DivisibilityByGenericMultiplication
public import P.Consequences.D.DerivationExtensionAndCompatibleSteps

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.UniformFrameExistenceStatement
open importedLogForms

theorem adjoin_eq_of_chart_representatives {S : ProductCompatibility} {L : Type} [Field L] [Algebra S.k L]
    [Algebra S.E L] {W : S.G.RationalPoint2 L}
    {b b' : Fin (S.r + 1)} {y y' : Fin (S.r + 1) → L} (hy : W.Has2 y) (hy' : W.Has2 y') (hb : S.ω.InChart2 b y)
    (hb' : S.ω.InChart2 b' y') :
    IntermediateField.adjoin S.E (Set.range y) = IntermediateField.adjoin S.E (Set.range y') := by
  have key : ∀ {c : Fin (S.r + 1)} {z z' : Fin (S.r + 1) → L}, W.Has2 z → W.Has2 z' → S.ω.InChart2 c z →
      IntermediateField.adjoin S.E (Set.range z) ≤ IntermediateField.adjoin S.E (Set.range z') := by
    intro c z z' hz hz' hc
    obtain ⟨u, -, hzu⟩ := hz'.exists_finite_approx_smul hz
    have hu : u = (z' c)⁻¹ := by
      have := congrFun hzu c
      simp only [hc.2.1, Pi.smul_apply, smul_eq_mul] at this
      exact eq_inv_of_mul_eq_one_left this.symm
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨l, rfl⟩
    rw [hzu, Pi.smul_apply, smul_eq_mul, hu]
    exact mul_mem (inv_mem (IntermediateField.subset_adjoin _ _ ⟨c, rfl⟩))
      (IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩)
  exact le_antisymm (key hy hy' hb) (key hy' hy hb')

theorem divisible_of_specialisations_eq_group {S : ProductCompatibility} {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L]
    [IsScalarTower S.k S.E L] (δ : S.G.RationalPoint2 L) {H : AddSubgroup (S.G.RationalPoint2 S.E)} (h : S.specialisations δ = H) :
    isDivisibleSubgroup H := by
  have hClosed4 : ∀ p : S.G.RationalPoint2 S.E, S.zariskiDominated (H : Set (S.G.RationalPoint2 S.E)) p → p ∈ H := by
    intro p hp
    rw [← h] at hp
    have hp' : p ∈ S.specialisations δ := (ProductCompatibility.SpecialisationLemmas.locus_vanishing_iff_specialises S δ p).1 hp
    rwa [h] at hp'
  obtain ⟨b, y, hb, hy⟩ := RationalPoint2.exists_normalized_rep S.homogeneous δ
  obtain ⟨d, hd⟩ := Cardinal.lt_aleph0.1
    ((GenericPointTranslateCover.trdeg_adjoin_le_coord_count S.E y).trans_lt Cardinal.natCast_lt_aleph0)
  have hδ : S.zariskiDominated (H : Set (S.G.RationalPoint2 S.E)) δ := by
    rw [← h]
    exact (ProductCompatibility.SpecialisationLemmas.locus_vanishing_iff_specialises S δ δ).2 fun _ _ _ h0 => h0
  refine ClosedSubgroupFiniteIndexModel.divisible_of_maximal_trdeg S H hClosed4 (d := d) ?_ hδ hy hb hd.ge H h
  intro L' _ _ _ _ W hW b' y' hy' hb'
  rw [← h, ProductCompatibility.SpecialisationLemmas.locus_vanishing_iff_specialises] at hW
  obtain ⟨c, ξ, x, hξ, hx, hNormalizedChart, hxc, hrel⟩ := hW.local_model_log_estimate S.homogeneous
  rw [← hd, adjoin_eq_of_chart_representatives hy' hx hb' hxc, adjoin_eq_of_chart_representatives hy hξ hb hNormalizedChart]
  exact UsesStepsOfStabilizerClosure.trdeg_le_of_vanishing_imp ξ x hrel

end ArithmeticResults.LogCotangent2.UniformFrameExistenceStatement
