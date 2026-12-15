/- Reading edition
Combines regularity, field generation, lifted coordinate bounds, algebraic independence
and chart construction to derive the pair extension reduction from regular lifting.
-/

module
public import P.Arithmetic.R.RegularLiftExtensionCriteria

@[expose] public section

namespace ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.RegularSystemPrimeLifting
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Main7 ArithmeticCore.V.Main7.SubstMap

private theorem algOfSize_mono30 {g g' : ℕ} {τ K : Type} [CommRing K] {y : τ → K} {x : K} (h : g ≤ g')
    (hx : AlgOfSize2 g y x) : AlgOfSize2 g' y x := by
  unfold AlgOfSize2 Exceptional2 at hx ⊢
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, ⟨hb.1.trans h, hb.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, he⟩

theorem pair_extension_of_regular_lift2 (above : SpecializedExtensionRegularity) (closure : PointDomainGeneratesField) (sizes : LiftedCoordinateSizeBounds)
    (indep : CombinedLiftedIndependence) (paramBound : ParametersAlgebraicOverSelected) (deriv : DerivationVanishingOnGenerators) (hBaseChange10 : AlgOfSizeMapExtend)
    (basis : LiftedTranscendenceBasis) (chart2 : LiftedChartOfBasisAndDuals) (basisInput3 : Field.DerivationFrame.TranscendenceBasisOverParameters) :
    DifferentialExtensionFromLift := by
  intro dual lift etale G G' hL additionLawsExistIff X g τ _ ω S c hX hτ hS hAuxBound17
  obtain ⟨hApprox, hT, a, ha⟩ := hAuxBound17
  have hp : ∀ k, X.y k ∈ X.z.A := by
    rintro (k | i)
    · exact X.mem.1 _
    · exact X.mem.2.2 _
  obtain ⟨K', _, _, x', z', hloc, hVal2, hx', heq, hind, htop⟩ :=
    lift X.K ℚ (Fin X.m ⊕ Fin X.s) (S.γ ⊕ τ) X.z X.y (freeCoordinates2 X S a) (extensionEquations X S a) (Sum.elim c ω) hp
      (closure X g hX) (above X τ ω S c a hApprox hT ha)
  have : CharZero K' := charZero_of_injective_algebraMap (algebraMap X.K K').injective
  have hs : X.s ≤ g := by
    have := hX.card_le
    simp only [Fintype.card_sum, Fintype.card_fin] at this
    omega
  obtain ⟨hU, imported_bound_spec⟩ := sizes etale G additionLawsExistIff.2.2.2.2.2.2.2.2.2.1 X g τ ω S c a K' x' z' (by omega) hS hApprox hT ha
    hVal2 hx' heq
  have auxiliaryBlockCompatibility : ∀ b, 3 * b ≤ G b := fun b => by
    have h1 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 := hL.1.2 b
    nlinarith
  have hInd2 : ∀ m b, b ≤ G^[m] b := by
    intro m
    induction m with
    | zero => intro b; rfl
    | succ m ih =>
      intro b
      rw [Function.iterate_succ_apply']
      exact (ih b).trans (by have := auxiliaryBlockCompatibility (G^[m] b); omega)
  have hle : G (3 * g) ≤ G' g :=
    calc G (3 * g) ≤ G^[2] g := hL.1.1 (by have := auxiliaryBlockCompatibility g; simpa using this)
      _ ≤ G^[97] (G^[2] g) := hInd2 97 _
      _ = G^[99] g := (Function.iterate_add_apply G 97 2 g).symm
      _ ≤ G' g := hL.2 g
  have hAuxBound : 8 * g ≤ G' g := by have := auxiliaryBlockCompatibility (3 * g); omega
  have hb := basis basisInput3 indep paramBound hBaseChange10 X g (G' g) τ S a K' x' hX hT (fun k => (ha k).1) heq hind htop
    (fun j => algOfSize_mono30 hle (hU j)) (fun l => algOfSize_mono30 hle (imported_bound_spec l))
  exact chart2 dual indep deriv hBaseChange10 X g (G' g) τ ω S c a K' x' z' hX hτ hS hAuxBound hT ha hloc hVal2 hx' heq hind htop
    (fun l => algOfSize_mono30 hle (imported_bound_spec l)) hb

end ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.RegularSystemPrimeLifting
