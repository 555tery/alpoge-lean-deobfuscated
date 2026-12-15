/- Reading edition
Combines two auxiliary hypotheses to construct a derivation frame at a generic point and
transfers the construction from bundled data to the general statement.
-/

module
public import P.Consequences.G.GenericFramesAndHeightReductions
public import P.Consequences.S.SpecialisationLocusInterface
public import P.Consequences.A.ArithmeticStabilityOfSpecialisationSubgroups
public import P.Consequences.A.AlgebraicConstantsFromArithmeticStability
public import P.Consequences.D.DescentOfGeneratedAlgebraMembership
public import P.Consequences.D.DerivationBasisWithConstantFormValues
public import P.Consequences.R.RegularityOfChartCoordinateDerivatives

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open MvPolynomial

namespace GenericFrameExistenceReduction

theorem aeval_comp_alg_hom {σ R A B : Type} [CommSemiring R] [CommSemiring A] [CommSemiring B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (x : σ → A) (p : MvPolynomial σ R) :
    aeval (fun l => f (x l)) p = f (aeval x p) := by
  rw [← AlgHom.comp_apply, comp_aeval]

theorem aeval_smul_of_is_homogeneous4 {R T σ : Type} [CommSemiring R] [CommSemiring T] [Algebra R T]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : T) (x : σ → T) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  ring

variable (S : ProductCompatibility)

theorem nonempty_frame_of_generic_point (hC : ClosedSubgroupFiniteIndexModel) (hlBound : UsesStepsOfStabilizerClosure)
    {K : Type} [Field K] [Algebra S.k K]
    {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → K} (hgen : S.ω.IsGenericPoint2 o ξ) :
    Nonempty (S.ω.GenericFrame o ξ) := by
  classical
  obtain ⟨hBounds2, hadj, imported_bound_spec⟩ := hgen
  let Ω := AlgebraicClosure K
  let j : S.E →ₐ[S.k] Ω := IsAlgClosed.lift
  letI : Algebra S.E Ω := j.toRingHom.toAlgebra
  haveI : IsScalarTower S.k S.E Ω := IsScalarTower.of_algebraMap_eq fun c => (j.commutes c).symm
  let K₁ : IntermediateField S.E Ω := IntermediateField.adjoin S.E (Set.range fun l => algebraMap K Ω (ξ l))
  have hmem : ∀ t : K, algebraMap K Ω t ∈ K₁ := by
    intro t
    have ht : t ∈ IntermediateField.adjoin S.k (Set.range ξ) := hadj ▸ IntermediateField.mem_top
    have h1 : algebraMap K Ω t ∈ (IntermediateField.adjoin S.k (Set.range ξ)).map
        (IsScalarTower.toAlgHom S.k K Ω) := ⟨t, ht, rfl⟩
    rw [IntermediateField.adjoin_map] at h1
    have hle : IntermediateField.adjoin S.k (⇑(IsScalarTower.toAlgHom S.k K Ω) '' Set.range ξ) ≤
        K₁.restrictScalars S.k := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨_, ⟨l, rfl⟩, rfl⟩
      exact IntermediateField.subset_adjoin S.E _ ⟨l, rfl⟩
    exact hle h1
  let ι : K →ₐ[S.k] K₁ :=
    { toFun := fun t => ⟨algebraMap K Ω t, hmem t⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b => Subtype.ext (map_mul _ a b)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b => Subtype.ext (map_add _ a b)
      commutes' := fun c => Subtype.ext (by
        change algebraMap K Ω (algebraMap S.k K c) = algebraMap S.k Ω c
        rw [← IsScalarTower.algebraMap_apply]) }
  have hXi4 : S.ω.InChart2 o fun l => ι (ξ l) :=
    ⟨hBounds2.1, show ι (ξ o) = 1 by rw [hBounds2.2.1, map_one], fun i => by rw [aeval_comp_alg_hom, hBounds2.2.2 i, map_zero]⟩
  obtain ⟨P, hP⟩ : ∃ P : S.G.RationalPoint2 K₁, P.Has2 fun l => ι (ξ l) :=
    importedLogForms.RationalPoint2.exists_point_of_equations S.homogeneous hXi4.2.2 ⟨o, hBounds2.1, by rw [hXi4.2.1]; exact one_ne_zero⟩
  have hPointSpec3 : S.Generates2 P := by
    refine ⟨o, _, hXi4, hP, ?_⟩
    apply IntermediateField.lift_injective
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    rfl
  have hk : ∀ (q : MvPolynomial (Fin (S.r + 1)) S.k) (m : ℕ), q.IsHomogeneous m → aeval P.1.rep q = 0 →
      ∀ p : S.G.RationalPoint2 S.E, aeval p.1.rep q = 0 := by
    intro q m hq h0 p
    obtain ⟨u, hu, hx⟩ := importedLogForms.RationalPoint2.Has2.exists_finite_approx_smul hP (importedLogForms.RationalPoint2.has_rep P)
    rw [hx, aeval_smul_of_is_homogeneous4 hq, mul_eq_zero, or_iff_right (pow_ne_zero _ hu), aeval_comp_alg_hom,
      map_eq_zero_iff ι ι.toRingHom.injective] at h0
    exact imported_bound_spec S.E p q m hq h0
  obtain ⟨H, hH, hGalois⟩ := exists_stable_subgroup_of_generic S hC hk
  have hstab : ∀ τ : S.E ≃ₐ[S.k] S.E, ∀ p ∈ S.specialisations P, S.act2 τ p ∈ S.specialisations P := by
    rw [hH]
    exact hGalois
  have halg : ∀ c : K, IsAlgebraic S.k c → c ∈ Set.range (algebraMap S.k K) :=
    fun c hc => mem_range_of_is_algebraic_of_stable S hstab ι hBounds2 hadj hP hc
  have hUsesSteps : S.UsesStepsOf P P := by
    refine hlBound S K₁ K₁ P P hPointSpec3 fun q e hq h0 => ?_
    refine (S.locus_vanishing_iff_specialises P P).2 (fun _ _ _ h => h) q e hq fun p hp => h0 p ?_
    rw [SetLike.mem_coe, S.mem_stabilizer_iff2]
    intro p' hp'
    rw [hH] at hp hp' ⊢
    exact H.add_mem hp' hp
  obtain ⟨n, D, e, he, hVal2, hLimit4⟩ := exists_basis_with_constant_values S hUsesSteps ι hBounds2 hadj hP halg
  refine ⟨⟨hBounds2, hadj, n, D, e, he, hVal2, ?_⟩⟩
  intro b hb i l
  by_cases hXiAux2 : ξ b = 0
  · rw [hXiAux2, div_zero, map_zero]
    exact Subalgebra.zero_mem _
  obtain ⟨D', hD'⟩ := hLimit4 i
  have hLogDerivativeEq : S.logDerivative D' P = fun a => algebraMap S.E K₁ (algebraMap S.k S.E (e i a)) := by
    funext a
    have h1 := congrArg ι (hVal2 i a)
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply S.k S.E K₁] at h1
    rw [← h1]
    change S.G.tripleForm S.homogeneous a (D'.restrictScalars S.k) P = _
    rw [importedLogForms.importedGroupLaw.sum_term_eq_triple_form S.G S.homogeneous a _ hP hXi4]
    simp only [importedLogForms.value2, map_sum, map_mul, aeval_comp_alg_hom, Derivation.coe_restrictScalars, hD']
  have hIotaCoeffNe : ι (ξ b) ≠ 0 := (map_ne_zero ι).2 hXiAux2
  have hreg := deriv_ratio_mem_chart_algebra S hPointSpec3 H hH D' _ hLogDerivativeEq hP hb hIotaCoeffNe l
  simp only [← map_div₀, hD'] at hreg
  exact mem_adjoin_of_mem_alg_closure_adjoin ι halg (fun j => ξ j / ξ b) hreg

end GenericFrameExistenceReduction

theorem derive_generic_frame_existence : GenericFrameExistenceReduction := by
  intro hC hlBound k _ _ r ι ρ hρ ω G homogeneous_eq_span_variable_pow hClosed4 K _ _ o ξ hgen
  exact GenericFrameExistenceReduction.nonempty_frame_of_generic_point
    { k := k, r := r, ι := ι, ρ := ρ, homogeneous := hρ, ω := ω, G := G, spanning := homogeneous_eq_span_variable_pow, closed := hClosed4,
      E := AlgebraicClosure k } hC hlBound hgen

end ArithmeticResults.LogCotangent2
