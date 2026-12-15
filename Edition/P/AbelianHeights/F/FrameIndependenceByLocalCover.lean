/- Reading edition
Proves frame-weighted polynomial values agree between frames by checking equality after
localizing at each element of a cover generating the unit ideal.
-/

module

public import P.AbelianHeights.A.AtlasPolynomialFamilyStatements

@[expose] public section

namespace ArithmeticCore.AbelianHeights2.SlotRelation

open MvPolynomial

private theorem eq_of_localization_away_cover {A : Type} [CommRing A] {s : Set A} (hs : Ideal.span s = ⊤)
    {u v : A} (h : ∀ c ∈ s, algebraMap A (Localization.Away c) u = algebraMap A _ v) :
    u = v :=
  Localization.algebraMap_injective_of_span_eq_top s hs (funext fun c => h c c.2)

private theorem value_frame_eq_localized (hIndexJ : SmoothPDerivationLift) (hP : frameChangeInvariance) {p : ℕ}
    [hp : Fact p.Prime] {k : Type} [Field k] [CharP k p] {𝒮 : ProductCompatibility k} {𝒜 : LiftingAtlas 𝒮}
    {P : 𝒮.FunctionDualIndex → 𝒮.Frame → MvPolynomial 𝒮.Coord 𝒮.Red} (hD : 𝒜.isAtlasPolynomialFamily p P) (l : 𝒮.FunctionDualIndex)
    {A : Type} [CommRing A] (x : 𝒮.Red →+* A) (δ : 𝒮.Base → A)
    (hδ : IsPDerivation p (x.comp 𝒮.red) 1 δ) (c : A) (a : 𝒜.Index)
    (y : 𝒜.Loc a →+* Localization.Away c)
    (hy : ∀ w, y ((𝒜.loc a).coord w) = algebraMap A _ (x w)) (f f' : 𝒮.Frame) :
    algebraMap A (Localization.Away c)
        (x (𝒮.red (𝒮.jacobian f')) ^ (p * 𝒮.dim) * 𝒮.value2 x δ f (P l f)) =
      algebraMap A (Localization.Away c)
        (x (𝒮.red (𝒮.jacobian f)) ^ (p * 𝒮.dim) * 𝒮.value2 x δ f' (P l f')) := by
  nontriviality Localization.Away c
  have := y.domain_nontrivial
  have : CharP (𝒜.Loc a) p := charP_of_injective_algebraMap (algebraMap k _).injective p
  have : CharP (Localization.Away c) p := (CharP.charP_iff_prime_eq_zero hp.out).2 <| by
    rw [← map_natCast y, CharP.cast_eq_zero, map_zero]
  have : CharP (𝒜.loc a).Total p := charP_of_injective_ringHom (𝒜.loc a).dualNumberDatum.injective p
  have := (𝒜.loc a).smoothOverBase
  have hyx : y.comp ((𝒜.loc a).coord : 𝒮.Red →+* 𝒜.Loc a) =
      (algebraMap A (Localization.Away c)).comp x := RingHom.ext hy
  obtain ⟨δ', hDeltaPos, hLimit4⟩ := hIndexJ p 𝒮.Base (𝒜.loc a).Red2 (Localization.Away c)
    (y.comp (𝒜.loc a).dualNumberDatum.base) 1 (fun t => algebraMap A _ (δ t)) <| by
      convert hδ.map (algebraMap A (Localization.Away c)) using 2
      · ext t; simp [(𝒜.loc a).hBaseCoord, hy]
      · exact (map_one _).symm
  obtain ⟨δ₀, hDeltaMem2, ϖ, hδ₀, hF, hValuationAux12⟩ := hD.2 a
  have key := hP p _ _ _ _ _ _ _ _ _ _ _ _ _ (𝒜.loc a).dualNumberDatum (𝒜.loc a).dualFormData _ _ _ _
    ((𝒜.loc a).polynomialJacobianCoords f) ((𝒜.loc a).polynomialJacobianCoords f') δ₀ (hDeltaMem2 f) (hDeltaMem2 f') (ϖ f) (ϖ f') y δ' l.1 l.2
    (𝒜.loc a).dual_form_orthonormal hδ₀ (hF f) (hF f') hDeltaPos
  rw [← hValuationAux12, ← hValuationAux12, eval₂_map, eval₂_map, hyx] at key
  simp only [(𝒜.loc a).hBaseCoord, hy, hLimit4] at key
  simpa only [map_mul, map_pow, ProductCompatibility.value2, eval₂_comp_left, Function.comp_def] using key

theorem value_frame_independence : FrameCrossAgreementReduction := by
  intro hIndexJ hP p _ k _ _ 𝒮 𝒜 P hD l A _ x δ ⟨s, hs, hc⟩ hδ f f'
  refine eq_of_localization_away_cover hs fun c hcs => ?_
  obtain ⟨a, y, hy⟩ := hc c hcs
  exact value_frame_eq_localized hIndexJ hP hD l x δ hδ c a y hy f f'

end ArithmeticCore.AbelianHeights2.SlotRelation
