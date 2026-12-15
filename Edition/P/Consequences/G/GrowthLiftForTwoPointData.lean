/- Reading edition
Combines a prior growth estimate with effective size hypotheses for two points, one having
every base field point as a specialisation.
-/

module
public import P.Consequences.N.NonvanishingLeadingCoeffSpecLift
public import P.Consequences.J.JointSpecializationOfGroupSums
public import P.Consequences.G.GenericSumCompositumConstruction
public import P.Consequences.R.RelativeAlgebraicClosureSlicing

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open MvPolynomial ArithmeticCore.V.Vojta DifferenceEquationsReduction importedLogForms

theorem lift_bound_for_two_point_data : DifferenceEquationsReduction := by
  intro G G' hIndexJ hT hG3 S g θ hS K₀ _ _ _ _ Z pt0 ζ T₀ hDataZ hZNondeg L _ _ _ _ δ o b T hδ
  classical
  have hG : Good G := hIndexJ.1
  have hba : ∀ l, IsAlgebraic (IntermediateField.adjoin S.E (Set.range fun t : T => b t)) (b l) :=
    fun l => is_algebraic_adjoin_of_alg_of_size2 hδ.2.2.1 (hδ.2.2.2 l)
  obtain ⟨Ω, _, _, _, _, _, i₀, i₁, xc, t, hxh, hxo, hSpecializes5, hZetaSpec9, htSpec5, hcard, hNormLe, hva, hyi⟩ :=
    exists_disjoint_sum_extension S Z pt0 ζ T₀ hDataZ.1 hDataZ.2.1 hDataZ.2.2.1 hDataZ.2.2.2 hZNondeg δ o b T hδ.1 hδ.2.1 hδ.2.2.1
  obtain ⟨C, _, _, _, _, _, _, _, κ, hcAux7, R, hκ, hOrderTauBound, hRb, hRadius2, hR, hka, hDeltaLe⟩ :=
    exists_slice_of_third_eq S hG hT hG3 hS Z pt0 ζ T₀ hDataZ δ o b T hδ i₀ i₁ xc t hxh hxo hSpecializes5
        hZetaSpec9 htSpec5 hNormLe hva hyi
  have hxi : AlgebraicIndependent S.E fun s : T₀ => xc s := hNormLe.comp Sum.inl Sum.inl_injective
  have hCardCast : (T₀ \ t).card + T.card ≤ T₀.card := by
    rw [Finset.card_sdiff_of_subset htSpec5]
    have := Finset.card_le_card htSpec5
    omega
  have hgen : ∀ (M : Type) [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M]
      (X : S.G.RationalPoint2 M), (S.G.map S.homogeneous (i₀.restrictScalars S.k) Z +
        S.G.map S.homogeneous (i₁.restrictScalars S.k) δ).Specialises2 S.E X := by
    intro M _ _ _ _ X
    have h1 := (RationalPoint2.specialises_iff_normalized_aeval (E := S.E) hxh hDataZ.2.1 hxo hDataZ.1.2.1).2 hZetaSpec9
    exact h1.trans (specialises_of_witt_subst_family_eq_univ S hZNondeg M X)
  have hle : G^[40] g ≤ G' g := (IteratedLift.lift (i := 0) hIndexJ).le le_rfl (by norm_num)
  refine ⟨R, C, inferInstance, inferInstance, inferInstance, κ,
    fun l => ⟨⟨(hRb l).1.trans hle, fun k => ((hRb l).2 k).mono hle⟩, hRadius2 l⟩, ?_⟩
  intro M _ _ _ _ X x hX hoPrimeSpec
  refine ⟨fun η y hκη hEtaBound13 hη hyo l => ?_, fun hM hlead => ?_⟩
  · have homogeneous_eq_span_variable_pow := joint_spec_of_sub_spec S δ b T hδ.2.1 hba _ pt0 xc hxh hxo T₀ hxi
      κ hcAux7 hκ hOrderTauBound t hka hCardCast
      hDeltaLe M X x hX hoPrimeSpec η y hκη hEtaBound13 hη hyo
    obtain ⟨Q, hQ⟩ : ∃ Q, optionEquivLeft ℤ (Fin (S.r + 1)) Q = R l := ⟨_, AlgEquiv.apply_symm_apply _ _⟩
    let f : Option (Fin (S.r + 1)) → Fin (S.r + 1) ⊕ Fin (S.r + 1) := fun o => o.elim (Sum.inr l) Sum.inl
    have hRealization : ∀ {K : Type} [CommRing K] (v w : Fin (S.r + 1) → K),
        (R l).eval₂ (aeval v).toRingHom (w l) = aeval (Sum.elim v w) (rename f Q) := by
      intro K _ v w
      have e : (fun o : Option (Fin (S.r + 1)) => o.elim (w l) v) = Sum.elim v w ∘ f := by
        funext o
        cases o <;> rfl
      rw [← hQ, eval_two_option_equiv_left_eq_aeval, aeval_rename, e]
    have h0 := homogeneous_eq_span_variable_pow (MvPolynomial.map (algebraMap ℤ S.E) (rename f Q))
      (by rw [aeval_map_algebraMap, ← hRealization]; exact hR l)
    rw [aeval_map_algebraMap, ← hRealization] at h0
    exact h0
  · exact exists_split_spec_of_lead_ne_zero S δ _ pt0 xc hxh hxo hDataZ.1.1 hgen κ hcAux7 hκ hOrderTauBound R
      hR hDeltaLe M X x hX hoPrimeSpec hlead

end ArithmeticResults.LogCotangent2
