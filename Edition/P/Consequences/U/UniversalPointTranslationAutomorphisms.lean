/- Reading edition
Obtains a bounded universal point whose coordinates generate its field and realizes every
constant translation of its image by an algebraic closure automorphism.
-/

module
public import P.Consequences.B.BoundedSpecializationAndFrameMonotonicity
public import P.Consequences.S.SpecialisationLocusInterface

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.PolynomialQuotientMapStatement
open MvPolynomial ArithmeticCore.V.Vojta

private theorem exceptional_of_injective_map {σ A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (hf : Function.Injective f) {e : ℕ} {v : σ → A} (h : Exceptional2 e fun i => f (v i)) : Exceptional2 e v := by
  obtain ⟨H, hH, hb, hz⟩ := h
  refine ⟨H, hH, hb, hf ?_⟩
  rw [map_zero, ← hz]
  exact (SpecialisationsClosedUnderSubAdd.aeval_comp_alg_hom4 f.toIntAlgHom v H).symm

theorem exists_limit_of_approx (S : ProductCompatibility) {g : ℕ} {θ : S.k} (hA : S.BoundedDataWithUniversalPoint g θ) :
    ∃ (K₀ : Type) (_ : Field K₀) (_ : Algebra S.k K₀) (_ : Algebra S.E K₀) (_ : IsScalarTower S.k S.E K₀)
      (Z : S.G.RationalPoint2 K₀) (chartIndex4 : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K₀) (T₀ : Finset (Fin (S.r + 1))),
      S.PointOfSize g Z chartIndex4 ζ T₀ ∧ S.specialisations Z = Set.univ ∧ IntermediateField.adjoin S.E (Set.range ζ) = ⊤ := by
  obtain ⟨-, -, K, _, _, _, _, Z, chartIndex4, ζ, T₀, hDataZ, hloc⟩ := hA
  let K₀ := IntermediateField.adjoin S.E (Set.range ζ)
  let zetaZero : Fin (S.r + 1) → K₀ := fun l => ⟨ζ l, IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩⟩
  have hZeroChart : S.ω.InChart2 chartIndex4 zetaZero := by
    refine ⟨hDataZ.1.1, Subtype.ext hDataZ.1.2.1, fun i => Subtype.val_injective ?_⟩
    have := SpecialisationsClosedUnderSubAdd.aeval_comp_alg_hom4 (K₀.val.restrictScalars S.k) zetaZero (S.ρ i)
    exact this.symm.trans (hDataZ.1.2.2 i)
  obtain ⟨Z₀, hCoeffZero⟩ := importedLogForms.RationalPoint2.exists_point_of_equations (ω := S.ω) S.homogeneous hZeroChart.2.2
    ⟨chartIndex4, hZeroChart.1, by rw [hZeroChart.2.1]; exact one_ne_zero⟩
  have hMapEq12 : S.G.map S.homogeneous (K₀.val.restrictScalars S.k) Z₀ = Z :=
    importedLogForms.RationalPoint2.Has2.ext (S.G.map_has_coords S.homogeneous _ hCoeffZero) hDataZ.2.1
  refine ⟨K₀, inferInstance, inferInstance, inferInstance, inferInstance, Z₀, chartIndex4, zetaZero, T₀,
    ⟨hZeroChart, hCoeffZero, AlgebraicIndependent.of_comp K₀.val hDataZ.2.2.1, fun l => ?_⟩, ?_, ?_⟩
  · refine exceptional_of_injective_map K₀.val.toRingHom K₀.val.toRingHom.injective ?_
    have h := hDataZ.2.2.2 l
    unfold AlgOfSize2 at h
    convert h using 2 with o
    rcases o with _ | o <;> rfl
  · rw [← S.locus_map_eq K₀.val Z₀, hMapEq12, hloc]
  · apply IntermediateField.lift_injective
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    rfl

theorem exists_closure_aut_of_universal_point (S : ProductCompatibility) {K₀ : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀]
    [IsScalarTower S.k S.E K₀] {Z : S.G.RationalPoint2 K₀} {chartIndex4 : Fin (S.r + 1)} {ζ : Fin (S.r + 1) → K₀}
    (hζ : S.ω.InChart2 chartIndex4 ζ) (hDataZ : Z.Has2 ζ) (hgen : IntermediateField.adjoin S.E (Set.range ζ) = ⊤)
    (hUniv3 : S.specialisations Z = Set.univ) (Ω : Type) [Field Ω] [Algebra K₀ Ω] [IsAlgClosure K₀ Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] [IsScalarTower S.E K₀ Ω] [IsScalarTower S.k K₀ Ω]
    (c : S.G.RationalPoint2 S.E) :
    ∃ σ : Ω ≃ₐ[S.E] Ω, S.G.map S.homogeneous ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k)
        (S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k K₀ Ω) Z) =
      S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k K₀ Ω) Z + S.const Ω c := by
  have hc : c ∈ S.specialisationStabilizer Z := (S.mem_stabilizer_iff2 Z c).2 fun p _ => by rw [hUniv3]; exact Set.mem_univ _
  obtain ⟨τ, hτ⟩ := ProductCompatibility.Generates2.exists_stabilizer_galois_action S ⟨chartIndex4, ζ, hζ, hDataZ, hgen⟩
  set t : K₀ ≃ₐ[S.E] K₀ := τ (.ofAdd ⟨c, hc⟩)
  have ht : S.G.map S.homogeneous ((t : K₀ →ₐ[S.E] K₀).restrictScalars S.k) Z = Z + S.const K₀ c := hτ _
  let e : Ω ≃+* Ω := IsAlgClosure.equivOfEquiv Ω Ω (t : K₀ ≃+* K₀)
  have he : ∀ x : K₀, e (algebraMap K₀ Ω x) = algebraMap K₀ Ω (t x) := fun x =>
    IsAlgClosure.equivOfEquiv_algebraMap Ω Ω _ x
  let σ : Ω ≃ₐ[S.E] Ω := AlgEquiv.ofRingEquiv (f := e) fun a => by
    rw [IsScalarTower.algebraMap_apply S.E K₀ Ω, he, t.commutes]
  refine ⟨σ, ?_⟩
  have hcomp : ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k).comp (IsScalarTower.toAlgHom S.k K₀ Ω) =
      (IsScalarTower.toAlgHom S.k K₀ Ω).comp ((t : K₀ →ₐ[S.E] K₀).restrictScalars S.k) :=
    AlgHom.ext fun x => he x
  have hconst : S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k K₀ Ω) (S.const K₀ c) = S.const Ω c := by
    have e : (IsScalarTower.toAlgHom S.k K₀ Ω).comp (IsScalarTower.toAlgHom S.k S.E K₀) =
        IsScalarTower.toAlgHom S.k S.E Ω :=
      AlgHom.ext fun a => (IsScalarTower.algebraMap_apply S.E K₀ Ω a).symm
    unfold ProductCompatibility.const
    rw [S.G.map_map2, e]
  rw [S.G.map_map2, hcomp, ← S.G.map_map2, ht, map_add, hconst]

end ArithmeticResults.LogCotangent2.PolynomialQuotientMapStatement
