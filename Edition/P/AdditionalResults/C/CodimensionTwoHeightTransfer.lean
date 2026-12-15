/- Reading edition
Uses closed homogeneous zero loci and enlargement of irreducible subsets to transfer the
logarithmic codimension-two height bound to abelian varieties.
-/

import P.AdditionalResults.G.GenericPointsAndReducedDivisorBounds
import P.AdditionalResults.A.AffineChartTranscendenceDegreeDrop

namespace AbelianSetting2

open CategoryTheory AlgebraicGeometry MonObj NumberField Module MvPolynomial ArithmeticResults.LogCotangent2

namespace CodimensionTwoHeightTransfer

open HomogeneousGenericPoints

variable {K : Ground2} {A : AbelianVariety2 K} {r n : ℕ} {c : A.importedCharts (r + 1)}
  {ρ : Fin n → MvPolynomial (Fin (r + 1)) K} {ω : importedLogForms ρ} {G : ω.importedGroupLaw}
  {f : Additive (A.RationalPoint2 (algebraMap K Algebraic2)) ≃+ G.RationalPoint2 Algebraic2}

theorem is_irreducible_point_range (P : A.RationalPoint2 (algebraMap K Algebraic2)) : IsIrreducible (Set.range P.left) := by
  rw [← Set.image_univ]
  have h : IsIrreducible (Set.univ : Set (Spec (.of Algebraic2))) := IrreducibleSpace.isIrreducible_univ _
  exact h.image _ P.left.continuous.continuousOn

noncomputable def homogeneousZeroLocus (closed_locus_and_inclusion_properties : ClosedLocusAndInclusionProperties) (c : A.importedCharts (r + 1)) (p : MvPolynomial (Fin (r + 1)) K) :
    Set A.X.left :=
  open Classical in
  if h : ∃ m, p.IsHomogeneous m then Classical.choose ((closed_locus_and_inclusion_properties K A r c).1 p _ (Classical.choose_spec h)) else ∅

theorem is_closed_homogeneous_zero_locus (closed_locus_and_inclusion_properties : ClosedLocusAndInclusionProperties) (c : A.importedCharts (r + 1)) (p : MvPolynomial (Fin (r + 1)) K) :
    IsClosed (homogeneousZeroLocus closed_locus_and_inclusion_properties c p) := by
  unfold homogeneousZeroLocus
  split_ifs with h
  · exact (Classical.choose_spec ((closed_locus_and_inclusion_properties K A r c).1 p _ (Classical.choose_spec h))).1
  · exact isClosed_empty

theorem range_subset_zero_locus_iff (closed_locus_and_inclusion_properties : ClosedLocusAndInclusionProperties) {p : MvPolynomial (Fin (r + 1)) K} (hp : ∃ m, p.IsHomogeneous m)
    {P : A.RationalPoint2 (algebraMap K Algebraic2)} {y} (hy : c.RepresentsPoint P y) :
    Set.range P.left ⊆ homogeneousZeroLocus closed_locus_and_inclusion_properties c p ↔ aeval y p = 0 := by
  unfold homogeneousZeroLocus
  rw [dif_pos hp]
  exact (Classical.choose_spec ((closed_locus_and_inclusion_properties K A r c).1 p _ (Classical.choose_spec hp))).2 P y hy

theorem exists_larger_admissible_scale (cut : ClosedSetHomogeneousCuts) (closed_locus_and_inclusion_properties : ClosedLocusAndInclusionProperties) (hρ : Homogeneous2 ρ) (hΛ : ∀ b, ω.Λ b = ∅)
    (hf : ∀ P x, (f (.ofMul P)).Has2 x ↔ c.RepresentsPoint P x) {n' : ℕ} (σ : Fin n' → MvPolynomial (Fin (r + 1)) K)
    {W : Set A.X.left} (hW : IsClosed W) (hMapInvariant : ∀ P y, c.RepresentsPoint P y → (∀ i, aeval y (σ i) = 0) → Set.range P.left ⊆ W)
    (hValid3 : ∀ Y ⊆ W, IsClosed Y → IsIrreducible Y → ∃ Y', IsClosed Y' ∧ IsIrreducible Y' ∧ Y ⊂ Y' ∧ Y' ≠ Set.univ)
    (S : Set (MvPolynomial (Fin (r + 1)) K)) (hS : ∀ p ∈ S, ∃ m, p.IsHomogeneous m) (hInvLe : IsIrreducibleZeroLocus ρ S Algebraic2)
    (hSigmaAux14 : ∀ y : Fin (r + 1) → Algebraic2, IsConstrainedCommonZero ρ S y → ∀ i, aeval y (σ i) = 0) :
    ∃ S' : Set (MvPolynomial (Fin (r + 1)) K), (∀ p ∈ S', ∃ m, p.IsHomogeneous m) ∧ IsIrreducibleZeroLocus ρ S' Algebraic2 ∧
      (∀ y : Fin (r + 1) → Algebraic2, IsConstrainedCommonZero ρ S y → IsConstrainedCommonZero ρ S' y) ∧
      (∃ y : Fin (r + 1) → Algebraic2, IsConstrainedCommonZero ρ S' y ∧ ¬ IsConstrainedCommonZero ρ S y) ∧
      ∃ y : Fin (r + 1) → Algebraic2, IsNonzeroCommonZero ρ y ∧ ¬ IsConstrainedCommonZero ρ S' y := by
  have hDense2 := (closed_locus_and_inclusion_properties K A r c).2
  have hSelection := exists_coordinates_iff_common_zero hρ hΛ hf
  set Y := ⋂ p ∈ S, homogeneousZeroLocus closed_locus_and_inclusion_properties c p with hYDef
  have hYProperty : IsClosed Y := isClosed_biInter fun p _ => is_closed_homogeneous_zero_locus closed_locus_and_inclusion_properties c p
  have hYSpec18 : ∀ P y, c.RepresentsPoint P y → (Set.range P.left ⊆ Y ↔ ∀ p ∈ S, aeval y p = 0) := by
    intro P y hy
    simp only [hYDef, Set.subset_iInter_iff]
    exact forall₂_congr fun p hp => range_subset_zero_locus_iff closed_locus_and_inclusion_properties (hS p hp) hy
  have hon : ∀ P y, c.RepresentsPoint P y → Set.range P.left ⊆ Y → IsConstrainedCommonZero ρ S y := fun P y hy hPLeY =>
    ⟨(hSelection y).1 ⟨P, hy⟩, (hYSpec18 P y hy).1 hPLeY⟩
  have hYW : Y ⊆ W := hDense2 Y W hYProperty hW fun P hPLeY => by
    obtain ⟨y, hy⟩ := exists_chart_coordinates3 hf P
    exact hMapInvariant P y hy (hSigmaAux14 y (hon P y hy hPLeY))
  have hYPos : IsIrreducible Y := by
    refine ⟨?_, isPreirreducible_iff_isClosed_union_isClosed.2 fun C₁ C₂ hC₁ hC₂ hsub => ?_⟩
    · obtain ⟨y, hy⟩ := hInvLe.1
      obtain ⟨P, hP⟩ := (hSelection y).2 hy.1
      obtain ⟨x, hx⟩ := (is_irreducible_point_range P).nonempty
      exact ⟨x, (hYSpec18 P y hP).2 hy.2 hx⟩
    obtain ⟨a₁, τ₁, hτ₁, h₁⟩ := cut K A r c C₁ hC₁
    obtain ⟨a₂, τ₂, hτ₂, h₂⟩ := cut K A r c C₂ hC₂
    have hProdBound : ∀ j l, ∀ y : Fin (r + 1) → Algebraic2, IsConstrainedCommonZero ρ S y → aeval y (τ₁ j * τ₂ l) = 0 := by
      intro j l y hy
      obtain ⟨P, hP⟩ := (hSelection y).2 hy.1
      rcases isPreirreducible_iff_isClosed_union_isClosed.1 (is_irreducible_point_range P).isPreirreducible C₁ C₂ hC₁ hC₂
        (((hYSpec18 P y hP).2 hy.2).trans hsub) with h | h
      · rw [map_mul, (h₁ P y hP).1 h j, zero_mul]
      · rw [map_mul, (h₂ P y hP).1 h l, mul_zero]
    have key : (∀ j, ∀ y : Fin (r + 1) → Algebraic2, IsConstrainedCommonZero ρ S y → aeval y (τ₁ j) = 0) ∨
        ∀ l, ∀ y : Fin (r + 1) → Algebraic2, IsConstrainedCommonZero ρ S y → aeval y (τ₂ l) = 0 := by
      by_contra hno
      push_neg at hno
      obtain ⟨⟨j, y, hy, hj⟩, ⟨l, y', hy', hl⟩⟩ := hno
      obtain ⟨d₁, hd₁⟩ := hτ₁ j
      obtain ⟨d₂, hd₂⟩ := hτ₂ l
      rcases hInvLe.2 _ _ _ _ hd₁ hd₂ (hProdBound j l) with h | h
      · exact hj (h y hy)
      · exact hl (h y' hy')
    rcases key with h | h
    · refine .inl (hDense2 Y C₁ hYProperty hC₁ fun P hPLeY => ?_)
      obtain ⟨y, hy⟩ := exists_chart_coordinates3 hf P
      exact (h₁ P y hy).2 fun j => h j y (hon P y hy hPLeY)
    · refine .inr (hDense2 Y C₂ hYProperty hC₂ fun P hPLeY => ?_)
      obtain ⟨y, hy⟩ := exists_chart_coordinates3 hf P
      exact (h₂ P y hy).2 fun l => h l y (hon P y hy hPLeY)
  obtain ⟨Y', hYPrimeBound3, hYPrimeAux3, hIs2, hYPrimeSpec4⟩ := hValid3 Y hYW hYProperty hYPos
  obtain ⟨a, τ, hτ, hY'⟩ := cut K A r c Y' hYPrimeBound3
  have hYPrimeEquations : ∀ P y, c.RepresentsPoint P y → (Set.range P.left ⊆ Y' ↔ ∀ p ∈ Set.range τ, aeval y p = 0) :=
    fun P y hy => (hY' P y hy).trans (Set.forall_mem_range (p := fun p => aeval y p = 0)).symm
  refine ⟨Set.range τ, (Set.forall_mem_range (p := fun p : MvPolynomial (Fin (r + 1)) K => ∃ m, p.IsHomogeneous m)).2 fun i => hτ i, irreducible_zero_locus_of_closed_set closed_locus_and_inclusion_properties hρ hΛ hf hYPrimeBound3 hYPrimeAux3 _ hYPrimeEquations,
    fun y hy => ?_, ?_, ?_⟩
  · obtain ⟨P, hP⟩ := (hSelection y).2 hy.1
    exact ⟨hy.1, (hYPrimeEquations P y hP).1 (((hYSpec18 P y hP).2 hy.2).trans hIs2.1)⟩
  · by_contra hno
    push_neg at hno
    refine hIs2.2 (hDense2 Y' Y hYPrimeBound3 hYProperty fun P hP => ?_)
    obtain ⟨y, hy⟩ := exists_chart_coordinates3 hf P
    exact (hYSpec18 P y hy).2 (hno y ⟨(hSelection y).1 ⟨P, hy⟩, (hYPrimeEquations P y hy).1 hP⟩).2
  · by_contra hno
    push_neg at hno
    refine hYPrimeSpec4 (Set.eq_univ_of_univ_subset (hDense2 _ Y' isClosed_univ hYPrimeBound3 fun P _ => ?_))
    obtain ⟨y, hy⟩ := exists_chart_coordinates3 hf P
    exact (hYPrimeEquations P y hy).2 (hno y ((hSelection y).1 ⟨P, hy⟩)).2

end CodimensionTwoHeightTransfer

open AbelianHeightBoundTransfer HomogeneousGenericPoints CodimensionTwoHeightTransfer in
theorem codimension_two_height_transfer : CodimensionTwoHeightTransfer := by
  intro hProjModel cut presentation closed_locus_and_inclusion_properties identity_equations_valuation_condition sharp_inequalities_and_all_degrees K _ A r c n' σ e hσ W hW hMapInvariant hValid3 ε hε
  obtain ⟨n, ρ, ω, G, f, hρ, span, closed, hΛ, hf⟩ := exists_projective_group_model hProjModel presentation c
  have hirr := irreducible_zero_locus_empty closed_locus_and_inclusion_properties hρ hΛ hf
  obtain ⟨ValuedField, _, _, o, ξ, hXiBase, hXiSpan, hadj, hξ⟩ := exists_limit_of_approx (E := Algebraic2) hρ hirr
  have hAeval2 : ∀ (q : MvPolynomial (Fin (r + 1)) K) (m : ℕ), q.IsHomogeneous m →
      (aeval ξ q = 0 ↔ ∀ y : Fin (r + 1) → Algebraic2, IsNonzeroCommonZero ρ y → aeval y q = 0) :=
    fun q m hq => generic_aeval_zero_iff_vanishes hρ hirr hXiBase hξ hq
  have hgen := isGenericPoint_of_homogeneous_vanishing (ω := ω) hρ hΛ hXiBase hXiSpan hadj hAeval2
  have hSelection := exists_coordinates_iff_common_zero hρ hΛ hf
  have hSigmaHalf : Homogeneous2 σ := fun i => ⟨e, hσ i⟩
  have hSigma13 : ∃ i, aeval ξ (σ i) ≠ 0 := by
    by_contra hno
    push_neg at hno
    have hWNondeg : Set.univ ⊆ W := (closed_locus_and_inclusion_properties K A r c).2 _ W isClosed_univ hW fun P _ => by
      obtain ⟨y, hy⟩ := exists_chart_coordinates3 hf P
      exact hMapInvariant P y hy fun i => (hAeval2 (σ i) e (hσ i)).1 (hno i) y ((hSelection y).1 ⟨P, hy⟩)
    obtain ⟨Y', -, -, hY', -⟩ := hValid3 Set.univ hWNondeg isClosed_univ (is_irreducible_univ A)
    exact hY'.2 (Set.subset_univ _)
  have hValuationCondition3 := identity_equations_valuation_condition K r (Fin n) ρ hρ ω G span closed ValuedField o ξ hgen hΛ (Fin n') σ hSigmaHalf hSigma13
  have hBaseLocus : ω.BaseLocusCodimensionAtLeastTwo ValuedField σ := fun L _ _ b x hx hSigmaX =>
    trdeg_adjoin_add_two_le_trdeg (E := Algebraic2) hρ hirr hXiSpan hξ hAeval2 σ hSigmaHalf
      (fun S hS hInvLe hSigmaAux14 => exists_larger_admissible_scale cut closed_locus_and_inclusion_properties hρ hΛ hf σ hW hMapInvariant hValid3 S hS hInvLe hSigmaAux14) L b x hx.2.1 hx.2.2 hSigmaX
  obtain ⟨q, m, A₀, B₀, hq, hEvalQNe2, h⟩ :=
    sharp_inequalities_and_all_degrees K r (Fin n) ρ hρ ω G span closed ValuedField o ξ hgen (Fin n') σ e hσ hBaseLocus hValuationCondition3 ε hε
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
