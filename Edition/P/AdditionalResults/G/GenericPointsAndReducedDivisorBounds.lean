/- Reading edition
Recognizes normalized field-generating coordinates as generic points through homogeneous
vanishing and transfers the logarithmic reduced-divisor height bound to abelian varieties.
-/

import P.AdditionalResults.I.IrreducibilityOfProjectiveZeroLoci
import P.AdditionalResults.G.GenericPointsOfHomogeneousZeroSets
import P.AdditionalResults.P.PolynomialVanishingAcrossFieldExtensions
import P.AdditionalResults.R.RadicalIdealsFromChartDivisibility

namespace AbelianSetting2

open CategoryTheory AlgebraicGeometry MonObj NumberField Module MvPolynomial ArithmeticResults.LogCotangent2

namespace HomogeneousGenericPoints

variable {K : Ground2} {A : AbelianVariety2 K} {r n : ℕ} {c : A.importedCharts (r + 1)}
  {ρ : Fin n → MvPolynomial (Fin (r + 1)) K} {ω : importedLogForms ρ} {G : ω.importedGroupLaw}
  {f : Additive (A.RationalPoint2 (algebraMap K Algebraic2)) ≃+ G.RationalPoint2 Algebraic2}

theorem isGenericPoint_of_homogeneous_vanishing (hρ : Homogeneous2 ρ) (hΛ : ∀ b, ω.Λ b = ∅) {ValuedField : Type} [Field ValuedField] [Algebra K ValuedField]
    {o : Fin (r + 1)} {ξ : Fin (r + 1) → ValuedField} (hXiOne2 : ξ o = 1) (hXiSpan : ∀ i, aeval ξ (ρ i) = 0)
    (hadj : IntermediateField.adjoin K (Set.range ξ) = ⊤)
    (hAeval2 : ∀ (q : MvPolynomial (Fin (r + 1)) K) (m : ℕ), q.IsHomogeneous m →
      (aeval ξ q = 0 ↔ ∀ y : Fin (r + 1) → Algebraic2, IsNonzeroCommonZero ρ y → aeval y q = 0)) :
    ω.IsGenericPoint2 o ξ := by
  refine ⟨⟨hΛ o, hXiOne2, hXiSpan⟩, hadj, fun L _ _ P q m hq h0 => ?_⟩
  obtain ⟨o', x, hx, hPx⟩ := importedLogForms.RationalPoint2.exists_normalized_rep hρ P
  have hxq : aeval x q = 0 := by
    refine aeval_eq_zero_of_vanishes_on_algClosed_zeros (E := Algebraic2) (Set.range ρ ∪ {X o' - 1}) x ?_ q fun y hy => ?_
    · rintro _ (⟨i, rfl⟩ | h)
      · exact hx.2.2 i
      · rw [Set.mem_singleton_iff.1 h, map_sub, aeval_X, hx.2.1, map_one, sub_self]
    · have hyo : y o' = 1 := by
        have := hy (X o' - 1) (.inr rfl)
        rwa [map_sub, aeval_X, map_one, sub_eq_zero] at this
      refine (hAeval2 q m hq).1 h0 y ⟨fun h => ?_, fun i => hy _ (.inl ⟨i, rfl⟩)⟩
      simp [h] at hyo
  obtain ⟨u, -, hu⟩ := hPx.exists_finite_approx_smul (importedLogForms.RationalPoint2.has_rep P)
  rw [hu, aeval_smul_of_isHomogeneous19 hq, hxq, mul_zero]

end HomogeneousGenericPoints

open AbelianHeightBoundTransfer HomogeneousGenericPoints in
theorem reduced_divisor_height_transfer : HomogeneousGenericPoints := by
  intro hProjModel presentation closed_locus_and_inclusion_properties identity_equations_valuation_condition sharp_inequalities_and_all_degrees K _ A r c s e hs hNonzero hReductionBound ε hε
  obtain ⟨n, ρ, ω, G, f, hρ, span, closed, hΛ, hf⟩ := exists_projective_group_model hProjModel presentation c
  have hirr := irreducible_zero_locus_empty closed_locus_and_inclusion_properties hρ hΛ hf
  obtain ⟨ValuedField, _, _, o, ξ, hXiOne2, hXiSpan, hadj, hξ⟩ := exists_limit_of_approx (E := Algebraic2) hρ hirr
  have hAeval2 : ∀ (q : MvPolynomial (Fin (r + 1)) K) (m : ℕ), q.IsHomogeneous m →
      (aeval ξ q = 0 ↔ ∀ y : Fin (r + 1) → Algebraic2, IsNonzeroCommonZero ρ y → aeval y q = 0) :=
    fun q m hq => generic_aeval_zero_iff_vanishes hρ hirr hXiOne2 hξ hq
  have hgen := isGenericPoint_of_homogeneous_vanishing (ω := ω) hρ hΛ hXiOne2 hXiSpan hadj hAeval2
  have hSelection := exists_coordinates_iff_common_zero hρ hΛ hf
  have hEvalNe12 : aeval ξ s ≠ 0 := by
    obtain ⟨P, y, hy, hsy⟩ := hNonzero
    exact fun h => hsy ((hAeval2 s e hs).1 h y ((hSelection y).1 ⟨P, hy⟩))
  have hLatticeCoordBound : ω.KernelSpanIsRadical ξ s := fun b _ hb => is_radical_sup_span_of_chart_dvd hρ (hξ b hb) hs fun g m hg hgs j => by
    obtain ⟨t, ht⟩ := hReductionBound g m hg (fun P y hy hsy => hgs y ((hSelection y).1 ⟨P, hy⟩) hsy) j
    exact ⟨t, fun y hy hyAux6 => by obtain ⟨P, hP⟩ := (hSelection y).2 hy; exact ht P y hP hyAux6⟩
  have hValuationCondition3 := identity_equations_valuation_condition K r (Fin n) ρ hρ ω G span closed ValuedField o ξ hgen hΛ Unit (fun _ => s) (fun _ => ⟨e, hs⟩)
    ⟨(), hEvalNe12⟩
  obtain ⟨q, m, A₀, B₀, hq, hEvalQNe2, h⟩ := sharp_inequalities_and_all_degrees K r (Fin n) ρ hρ ω G span closed ValuedField o ξ hgen s e hs hLatticeCoordBound hValuationCondition3 ε hε
  obtain ⟨Z, hDataZ, hLowerBound12⟩ := (closed_locus_and_inclusion_properties K A r c).1 q m hq
  refine ⟨Z, B₀, hDataZ, fun hZNondeg => hEvalQNe2 ((hAeval2 q m hq).2 fun y hy => ?_), fun F _ hLeAux3 P z hz => ?_⟩
  · obtain ⟨P, hP⟩ := (hSelection y).2 hy
    exact (hLowerBound12 P y hP).1 (hZNondeg ▸ Set.subset_univ _)
  letI : Algebra K F := (IntermediateField.inclusion hLeAux3).toRingHom.toAlgebra
  haveI : IsScalarTower K F Algebraic2 := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsAlgClosure F Algebraic2 := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) F⟩
  rcases h F Algebraic2 z (f (.ofMul P)) ((hf P _).2 hz) with ⟨H, hH, hb⟩ | hz'
  · refine .inl ⟨comapAdditiveEquiv f H, ?_, fun b hb' => ?_⟩
    · exact Infinite.of_injective (β := H) (fun h => ⟨(f.symm h.1).toMul, by simp [mem_pulled_back_subgroup_iff, h.2]⟩)
        fun h h' e => Subtype.ext (f.symm.injective (by simpa using congrArg (fun x => Additive.ofMul x.1) e))
    · have hPb := hb _ ((mem_pulled_back_subgroup_iff f H b).1 hb')
      rw [← map_add, ← ofMul_mul] at hPb
      exact (hLowerBound12 _ _ ((hf _ _).1 (importedLogForms.RationalPoint2.has_rep _))).2 (hPb ())
  · rw [boundaryCount_eq_zero_of_empty_boundary hΛ, mul_zero, add_zero] at hz'
    exact .inr hz'

end AbelianSetting2
