/- Reading edition
Identifies coordinate vectors with nonzero common zeros and transfers irreducibility of
closed subsets to their corresponding polynomial zero loci.
-/

import P.AdditionalResults.H.HomogeneousZeroLocusIrreducibility

namespace AbelianSetting2

namespace HomogeneousGenericPoints

open CategoryTheory AlgebraicGeometry MonObj MvPolynomial ArithmeticResults.LogCotangent2

variable {K : Ground2} {A : AbelianVariety2 K} {r n : ℕ} {c : A.importedCharts (r + 1)}
  {ρ : Fin n → MvPolynomial (Fin (r + 1)) K} {ω : importedLogForms ρ} {G : ω.importedGroupLaw}
  {f : Additive (A.RationalPoint2 (algebraMap K Algebraic2)) ≃+ G.RationalPoint2 Algebraic2}

theorem exists_coordinates_iff_common_zero (hρ : Homogeneous2 ρ) (hΛ : ∀ b, ω.Λ b = ∅)
    (hf : ∀ P x, (f (.ofMul P)).Has2 x ↔ c.RepresentsPoint P x) (y : Fin (r + 1) → Algebraic2) :
    (∃ P, c.RepresentsPoint P y) ↔ IsNonzeroCommonZero ρ y := by
  constructor
  · rintro ⟨P, hP⟩
    have h := (hf P y).2 hP
    exact ⟨importedLogForms.RationalPoint2.Has2.ne_zero_of_ne_zero h, importedLogForms.RationalPoint2.Has2.satisfies_equations hρ h⟩
  · rintro ⟨hy, hyAux12⟩
    obtain ⟨o, ho⟩ := Function.ne_iff.1 hy
    obtain ⟨Q, hQ⟩ := importedLogForms.RationalPoint2.exists_point_of_equations (ω := ω) hρ hyAux12 ⟨o, hΛ o, ho⟩
    refine ⟨(f.symm Q).toMul, (hf _ y).1 ?_⟩
    have e : f (.ofMul (f.symm Q).toMul) = Q := f.apply_symm_apply Q
    rw [e]
    exact hQ

theorem exists_chart_coordinates3 (hf : ∀ P x, (f (.ofMul P)).Has2 x ↔ c.RepresentsPoint P x)
    (P : A.RationalPoint2 (algebraMap K Algebraic2)) : ∃ y, c.RepresentsPoint P y :=
  ⟨_, (hf P _).1 (importedLogForms.RationalPoint2.has_rep (f (.ofMul P)))⟩

theorem irreducible_zero_locus_of_closed_set (closed_locus_and_inclusion_properties : ClosedLocusAndInclusionProperties) (hρ : Homogeneous2 ρ) (hΛ : ∀ b, ω.Λ b = ∅)
    (hf : ∀ P x, (f (.ofMul P)).Has2 x ↔ c.RepresentsPoint P x) {Y : Set A.X.left} (hY : IsClosed Y)
    (hYPos : IsIrreducible Y) (S : Set (MvPolynomial (Fin (r + 1)) K))
    (hYSpec18 : ∀ P y, c.RepresentsPoint P y → (Set.range P.left ⊆ Y ↔ ∀ p ∈ S, aeval y p = 0)) :
    IsIrreducibleZeroLocus ρ S Algebraic2 := by
  obtain ⟨hZeroTerm, hDense2⟩ := closed_locus_and_inclusion_properties K A r c
  have hPoint4 : ∀ y : Fin (r + 1) → Algebraic2, IsConstrainedCommonZero ρ S y → ∃ P, c.RepresentsPoint P y ∧ Set.range P.left ⊆ Y := by
    intro y hy
    obtain ⟨P, hP⟩ := (exists_coordinates_iff_common_zero hρ hΛ hf y).2 hy.1
    exact ⟨P, hP, (hYSpec18 P y hP).2 hy.2⟩
  refine ⟨?_, fun p q a b hp hq hpq => ?_⟩
  · by_contra hno
    push_neg at hno
    obtain ⟨x, hx⟩ := hYPos.nonempty
    have := hDense2 Y ∅ hY isClosed_empty fun P hP => by
      obtain ⟨y, hy⟩ := exists_chart_coordinates3 hf P
      exact absurd ⟨(exists_coordinates_iff_common_zero hρ hΛ hf y).1 ⟨P, hy⟩, (hYSpec18 P y hy).1 hP⟩ (hno y)
    exact this hx
  · obtain ⟨isDefinable, hZPow, hp'⟩ := hZeroTerm p a hp
    obtain ⟨FixedPointSamplingData, hLowerBound12, hq'⟩ := hZeroTerm q b hq
    have hsub : Y ⊆ isDefinable ∪ FixedPointSamplingData := hDense2 Y _ hY (hZPow.union hLowerBound12) fun P hP => by
      obtain ⟨y, hy⟩ := exists_chart_coordinates3 hf P
      have h0 := hpq y ⟨(exists_coordinates_iff_common_zero hρ hΛ hf y).1 ⟨P, hy⟩, (hYSpec18 P y hy).1 hP⟩
      rw [map_mul] at h0
      rcases mul_eq_zero.1 h0 with h | h
      · exact ((hp' P y hy).2 h).trans Set.subset_union_left
      · exact ((hq' P y hy).2 h).trans Set.subset_union_right
    rcases isPreirreducible_iff_isClosed_union_isClosed.1 hYPos.isPreirreducible isDefinable FixedPointSamplingData hZPow hLowerBound12 hsub with h | h
    · refine .inl fun y hy => ?_
      obtain ⟨P, hP, hPLeY⟩ := hPoint4 y hy
      exact (hp' P y hP).1 (hPLeY.trans h)
    · refine .inr fun y hy => ?_
      obtain ⟨P, hP, hPLeY⟩ := hPoint4 y hy
      exact (hq' P y hP).1 (hPLeY.trans h)

theorem is_irreducible_univ (A : AbelianVariety2 K) : IsIrreducible (Set.univ : Set A.X.left) := by
  haveI := A.integral
  haveI := GeometricallyIrreducible.irreducibleSpace_of_subsingleton A.X.hom
  exact IrreducibleSpace.isIrreducible_univ _

theorem irreducible_zero_locus_empty (closed_locus_and_inclusion_properties : ClosedLocusAndInclusionProperties) (hρ : Homogeneous2 ρ) (hΛ : ∀ b, ω.Λ b = ∅)
    (hf : ∀ P x, (f (.ofMul P)).Has2 x ↔ c.RepresentsPoint P x) : IsIrreducibleZeroLocus ρ ∅ Algebraic2 :=
  irreducible_zero_locus_of_closed_set closed_locus_and_inclusion_properties hρ hΛ hf isClosed_univ (is_irreducible_univ A) ∅ fun _ _ _ => by simp

end HomogeneousGenericPoints

end AbelianSetting2
