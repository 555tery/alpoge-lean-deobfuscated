/- Reading edition
Shows restriction maps send local Witt polynomial families to the generic family by
uniqueness, then uses existence and wedge evaluation to deduce the tower height bound.
-/

module

public import P.AbelianHeights.A.AtlasPolynomialFamilyStatements

@[expose] public section

namespace ArithmeticCore.AbelianHeights2.SlotRelation

open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] [Infinite k] {𝒮 : ProductCompatibility k}
  (𝒜 : LiftingAtlas 𝒮)

private theorem map_local_family_eq_generic (hu : ModelPolynomialUniqueness) (hWitness : DeterminantTransformationLaw)
    {a : 𝒜.Index} {localPolys : 𝒮.FunctionDualIndex → 𝒮.Frame → MvPolynomial 𝒮.Coord (𝒜.Loc a)}
    {P : 𝒮.FunctionDualIndex → 𝒮.Frame → MvPolynomial 𝒮.Coord 𝒜.Gen} (ha : (𝒜.loc a).isWittPolynomialFamily p localPolys)
    (hP : 𝒜.gen.isWittPolynomialFamily p P) (l : 𝒮.FunctionDualIndex) (f : 𝒮.Frame) :
    map (𝒜.res a).onBase2 (localPolys l f) = P l f := by
  have : Nontrivial (𝒜.Loc a) := (𝒜.res a).onBase2.domain_nontrivial
  have : CharP (𝒜.Loc a) p := charP_of_injective_algebraMap' k p
  have : CharP 𝒜.Gen p := charP_of_injective_algebraMap' k p
  have : CharP 𝒜.gen.Total p := charP_of_injective_algebraMap 𝒜.gen.dualNumberDatum.injective p
  obtain ⟨primeIdeal2, hDeltaMem2, ϖ, hDeltaA, hϖ, hPa⟩ := ha
  have hbase : 𝒜.gen.dualNumberDatum.base.comp (𝒜.res a).onBase =
      (𝒜.res a).onBase2.comp (𝒜.loc a).dualNumberDatum.base :=
    RingHom.ext (𝒜.res a).toLiftedMorphism.base_onBase
  rw [hu p k 𝒮 𝒜.Gen 𝒜.gen P l f (map (𝒜.res a).onBase2 (localPolys l f)) 1 hP (𝒜.hJacobianUnit f)
    fun δ uniformizer hδ hTwoFifthsBetaLeVarpi => ?_, C_1, one_mul]
  have := hWitness p 𝒮.dim 𝒮.order 𝒮.depth10 𝒮.rank 𝒮.GaussianRayAgreement (𝒜.loc a).Red2 (𝒜.loc a).Lift
    (𝒜.Loc a) (𝒜.loc a).Total 𝒜.gen.Red2 𝒜.gen.Lift 𝒜.Gen 𝒜.gen.Total 𝒮.Func 𝒮.CoordDual
    𝒮.Coord (𝒜.loc a).dualNumberDatum 𝒜.gen.dualNumberDatum (𝒜.res a).toMorphism2 (𝒜.loc a).dualFormData 𝒜.gen.dualFormData 1 1
    _ _ ((𝒜.loc a).polynomialJacobianCoords f) primeIdeal2 (hDeltaMem2 f) (ϖ f) (fun b => δ ((𝒜.res a).onBase b)) uniformizer l.1 l.2
    𝒜.gen.dual_form_orthonormal (𝒜.res a).compatible hDeltaA (hϖ f) (hbase ▸ hδ.comp (𝒜.res a).onBase)
    (hTwoFifthsBetaLeVarpi.comap2 (𝒜.res a).toLiftedMorphism)
  simp only [(𝒜.res a).onBase_algebraMap, (𝒜.res a).det_eq2, (𝒜.loc a).hBaseCoord,
    (𝒜.res a).coord_act, one_pow, one_mul] at this
  rw [eval_map, hPa, this, one_mul]

theorem tower_height_bound6 : SectionExistenceReduction := by
  intro he hu hWitness p _ k _ _ _ 𝒮 𝒜
  obtain ⟨P, hP⟩ := he p k 𝒮 𝒜.Gen 𝒜.gen
  have hloc : ∀ a, ∃ localPolys, (𝒜.loc a).isWittPolynomialFamily p localPolys := fun a =>
    have : Nontrivial (𝒜.Loc a) := (𝒜.res a).onBase2.domain_nontrivial
    he p k 𝒮 _ (𝒜.loc a)
  choose localPolys ha using hloc
  have hMapEq12 a := map_local_family_eq_generic 𝒜 hu hWitness (ha a) hP
  have hrange l f : P l f ∈ Set.range (map (𝒜.gen.coord : 𝒮.Red →+* 𝒜.Gen)) :=
    mem_range_map_iff_coeffs_subset.2 fun z hz => 𝒜.exists_lp_coordinate_of_cells z fun a => by
      rw [← hMapEq12 a l f] at hz
      obtain ⟨w, -, hw⟩ := coe_coeffs_map _ _ hz
      exact ⟨w, hw⟩
  choose Q hQ using hrange
  refine ⟨Q, by simpa only [hQ] using hP, fun a => ?_⟩
  have hcomp : (𝒜.res a).onBase2.comp ((𝒜.loc a).coord : 𝒮.Red →+* 𝒜.Loc a) = 𝒜.gen.coord :=
    RingHom.ext (𝒜.res a).coord_act
  have hQa l f : map ((𝒜.loc a).coord : 𝒮.Red →+* 𝒜.Loc a) (Q l f) = localPolys a l f :=
    map_injective _ (𝒜.res a).injective4 (by rw [map_map, hcomp, hQ, hMapEq12])
  simpa only [hQa] using ha a

end ArithmeticCore.AbelianHeights2.SlotRelation
