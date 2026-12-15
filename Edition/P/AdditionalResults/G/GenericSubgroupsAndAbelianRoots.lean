/- Reading edition
Uses homogeneous separation to show a generic divisible subgroup is the whole group under
the full substitution hypothesis and establishes divisibility of abelian variety points.
-/

import P.AdditionalResults.A.AbelianProjectiveTransferStatements
import P.AdditionalResults.C.ClosedLociAndHeightTransferCriteria
import P.Consequences.S.StabilizersDifferentialsAndArithmeticDescent
import P.AdditionalResults.A.AbelianHeightBoundsOffInfiniteCosets
import P.AdditionalResults.G.GenericPointsAndReducedDivisorBounds
import P.Consequences.G.GenericPointWithFullClosure

namespace AbelianSetting2.AbelianGroupModel.SemiabelianCosetBoundTransfer

open CategoryTheory AlgebraicGeometry MonObj ArithmeticResults.LogCotangent2 MvPolynomial

private theorem exists_homogeneous_separator (S : ProductCompatibility) {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K]
    [IsScalarTower S.k S.E K] {P : S.G.RationalPoint2 K} {p : S.G.RationalPoint2 S.E} (hp : p ∉ S.specialisations P) :
    ∃ (q : MvPolynomial (Fin (S.r + 1)) S.E) (e : ℕ), q.IsHomogeneous e ∧
      (∀ p' ∈ S.specialisations P, aeval p'.1.rep q = 0) ∧ aeval p.1.rep q ≠ 0 := by
  have h : ¬ S.zariskiDominated (S.specialisations P) p := fun h => hp ((S.locus_vanishing_iff_specialises P p).1 h)
  unfold ProductCompatibility.zariskiDominated at h
  push Not at h
  exact h

theorem generic_divisible_subgroup_eq_top (S : ProductCompatibility) {K₀ : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀]
    [IsScalarTower S.k S.E K₀] {Z : S.G.RationalPoint2 K₀} (hDataZ : S.specialisations Z = Set.univ) {H₀ : AddSubgroup (S.G.RationalPoint2 S.E)}
    (hInitialHeightNonneg : S.isGenericDivisibleSubgroup H₀ ⊤) : H₀ = ⊤ := by
  classical
  obtain ⟨-, hfi, -, K₁, _, _, _, _, Z₀, -, hCoeffZero⟩ := hInitialHeightNonneg
  have hrel : H₀.relIndex ⊤ ≠ 0 := hfi.index_ne_zero
  rw [AddSubgroup.relIndex_top_right] at hrel
  have : H₀.FiniteIndex := ⟨hrel⟩
  let : Fintype (S.G.RationalPoint2 S.E ⧸ H₀) := Fintype.ofFinite _
  have hCoset : ∀ c p : S.G.RationalPoint2 S.E, p ∈ S.specialisations (Z₀ + S.const K₁ c) ↔ -c + p ∈ H₀ := by
    intro c p
    rw [ProductCompatibility.TranslationStabilizer.specialisations_add_const, hCoeffZero]
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa using hx
    · intro h
      exact ⟨-c + p, h, by simp⟩
  have hBase4 : ∃ c : S.G.RationalPoint2 S.E, ∀ y, -c + y ∈ H₀ := by
    by_contra hno
    push Not at hno
    choose y hyc using hno
    choose q e hq hqc hEvalY using fun c => exists_homogeneous_separator S ((hCoset c (y c)).not.2 (hyc c))
    let T := (Finset.univ : Finset (S.G.RationalPoint2 S.E ⧸ H₀)).image Quotient.out
    have hZT : aeval Z.1.rep (∏ c ∈ T, q c) = 0 := by
      refine (S.locus_vanishing_iff_specialises Z Z).2 (fun _ _ _ h0 => h0) _ _
        (IsHomogeneous.prod T q e fun c _ => hq c) fun p _ => ?_
      rw [map_prod]
      refine Finset.prod_eq_zero (Finset.mem_image_of_mem _ (Finset.mem_univ (p : S.G.RationalPoint2 S.E ⧸ H₀)))
        (hqc _ p ((hCoset _ p).2 ?_))
      exact QuotientAddGroup.eq.1 (QuotientAddGroup.out_eq' _)
    rw [map_prod, Finset.prod_eq_zero_iff] at hZT
    obtain ⟨c, -, hc⟩ := hZT
    have hmem : y c ∈ S.specialisations Z := hDataZ ▸ Set.mem_univ _
    exact hEvalY c (hmem (q c) (e c) (hq c) hc)
  obtain ⟨c, hc⟩ := hBase4
  have hc0 : -c ∈ H₀ := by simpa using hc 0
  exact eq_top_iff.2 fun y _ => by simpa using H₀.add_mem (H₀.neg_mem hc0) (hc y)

theorem exists_abelian_variety_pow_eq (abelian_charts_exist : AbelianChartsExist) (projModel : ProjectiveGroupModel) (presentation : OrdinaryCotangentRealization)
    (closed_locus_and_inclusion_properties : ClosedLocusAndInclusionProperties) (closed_subgroup_structure : ClosedSubgroupFiniteIndexModel) (K : Ground2) [NumberField K] (A : AbelianVariety2 K)
    (m : ℕ) (hm : m ≠ 0) (P : A.RationalPoint2 (algebraMap K Algebraic2)) : ∃ Q, Q ^ m = P := by
  obtain ⟨_, ⟨c⟩⟩ := abelian_charts_exist K A
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (AbelianHeightBoundTransfer.ne_zero_of_ne_zero c)
  obtain ⟨n, ρ, ω, G', f, hρ, span, closed, hΛ, hf⟩ := AbelianHeightBoundTransfer.exists_projective_group_model projModel presentation c
  have hirr := HomogeneousGenericPoints.irreducible_zero_locus_empty closed_locus_and_inclusion_properties hρ hΛ hf
  obtain ⟨ValuedField, _, _, o, ξ, hXiBase, hXiSpan, hadj, hξ⟩ := HomogeneousGenericPoints.exists_limit_of_approx (E := Algebraic2) hρ hirr
  have hgen := HomogeneousGenericPoints.isGenericPoint_of_homogeneous_vanishing (ω := ω) hρ hΛ hXiBase hXiSpan hadj
    fun q e hq => HomogeneousGenericPoints.generic_aeval_zero_iff_vanishes hρ hirr hXiBase hξ hq
  have : IsAlgClosure K Algebraic2 := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) K⟩
  let S : ProductCompatibility :=
    { k := K, r := r, «ι» := Fin n, ρ := ρ, homogeneous := hρ, ω := ω, G := G', spanning := span
      closed := closed, E := Algebraic2 }
  obtain ⟨K₀, _, _, _, _, Z, -, hDataZ⟩ := S.exists_generic_point_full_closure closed_subgroup_structure (K := ValuedField) hgen
  obtain ⟨H₀, hInitialHeightNonneg⟩ := closed_subgroup_structure S ⊤ fun p _ => AddSubgroup.mem_top p
  have htop := generic_divisible_subgroup_eq_top S hDataZ hInitialHeightNonneg
  obtain ⟨-, -, hDivEq2, -⟩ := hInitialHeightNonneg
  obtain ⟨s, -, hs⟩ := hDivEq2 m hm (f (.ofMul P)) (htop ▸ AddSubgroup.mem_top _)
  refine ⟨(f.symm s).toMul, Additive.ofMul.injective ?_⟩
  rw [ofMul_pow, ofMul_toMul, ← map_nsmul]
  change f.symm (m • s) = _
  rw [hs, f.symm_apply_apply]

end AbelianSetting2.AbelianGroupModel.SemiabelianCosetBoundTransfer
