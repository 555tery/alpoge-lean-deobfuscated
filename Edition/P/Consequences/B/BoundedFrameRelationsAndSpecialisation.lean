/- Reading edition
Constructs bounded polynomial relations for frame coordinates over differential basis data
and extends local specialisations to families of bounded algebraic size.
-/

module
public import P.Consequences.D.DerivationCriterionForBoundedRelations
public import P.Consequences.L.LocalSpecialisationsAndRootExtensions
public import P.Consequences.D.DerivationCriteriaForBoundedRelations
public import P.Consequences.D.DerivationVanishingOnFrameCoordinates

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.UniformArithmeticBoundsReduction
open MvPolynomial ArithmeticCore.V.Vojta CosetListReduction

theorem alg_of_size_comp_equiv {τ τ' K : Type} [CommRing K] (e : τ ≃ τ') {y : τ' → K} {a : K} {g : ℕ}
    (h : AlgOfSize2 g y a) : AlgOfSize2 g (y ∘ e) a := by
  obtain ⟨H, hHNonneg, hErrorBound, hH⟩ := h
  refine ⟨rename (Option.map e.symm) H, fun h0 => hHNonneg ?_, hErrorBound.rename _, ?_⟩
  · exact rename_injective _ (Option.map_injective e.symm.injective) (h0.trans (map_zero _).symm)
  · rw [aeval_rename]
    refine (congrArg (fun v => aeval v H) ?_).trans hH
    funext o
    cases o <;> simp

theorem exists_bounded_frame_coord_relations {G : ℕ → ℕ} (hT : QuantitativeInputs G) (hG : Good G) (S : ProductCompatibility) {g₁ g₂ : ℕ} {θ : S.k} {Ω : Type}
    [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]
    {point8 : S.G.RationalPoint2 Ω} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω} {T : Finset (Fin (S.r + 1))}
    (Ψ : S.SpecialisationSubgroupData g₁ point8 o ξ T) {R : ℕ} (hR : R ≠ 0) {o' : Fin (S.r + 1)} {compositeMap : Fin (S.r + 1) → Ω}
    (C : IntermediateField S.E Ω) (Γ : S.DifferentialBasisData g₂ θ (R • point8) o' compositeMap C) {N : ℕ} (y : Fin N → Fin (S.r + 1) → C)
    (hDerivZero11 : ∀ D' : Derivation S.E C C, (∀ j l, D' (y j l) = 0) → D' = 0)
    (hind : AlgebraicIndependent ℚ fun t : T => ξ t) {e : ℕ} (hcard : T.card + N * (S.r + 1) + 1 ≤ e)
    (hsy : ∀ j l, AlgOfSize2 e (fun t : T => ξ t) (algebraMap C Ω (y j l)))
    (hη : ∀ l, AlgOfSize2 e (fun t : T => ξ t) (Ψ.η l)) (l : Fin (S.r + 1)) :
    ∃ UniformPowerComparison : Polynomial (MvPolynomial (Fin N × Fin (S.r + 1)) ℤ), UnivariateCoefficientBound (G (G e)) UniformPowerComparison ∧
      (∃ k, aeval (fun q => algebraMap C Ω (y q.1 q.2)) (UniformPowerComparison.coeff k) ≠ 0) ∧
      UniformPowerComparison.eval₂ (aeval fun q => algebraMap C Ω (y q.1 q.2)).toRingHom (Ψ.η l) = 0 := by
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  obtain ⟨eT⟩ : Nonempty (Fin T.card ≃ T) := ⟨T.equivFin.symm⟩
  have hc : T.card + Fintype.card (Fin N × Fin (S.r + 1)) + 1 ≤ e := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact hcard
  let u : Fin T.card → Ω := (fun t : T => ξ t) ∘ eT
  exact bounded_relation_of_deriv_vanishing hT.1 hG (E := S.E) u (hind.comp eT eT.injective) _ hc
    (fun q => alg_of_size_comp_equiv eT (hsy q.1 q.2)) (Ψ.η l) (alg_of_size_comp_equiv eT (hη l))
    fun D hD => derivation_eta_eq_zero_of_vanish S Ψ hR C Γ y hDerivZero11 D (fun j l => hD (j, l)) l

theorem extend_specialisation_of_alg_of_size {E Ω ι ν : Type} [Field E] [CharZero E] [IsAlgClosed E] [Field Ω] [CharZero Ω]
    [Algebra E Ω] {W : ι → Ω} {x : ι → E} {T : Finset ι} {e : ℕ} (hgen : ImportedGeneralCase e W T x) (A : Subalgebra E Ω)
    (φ : A →ₐ[E] E) (hunit : ∀ a : A, φ a ≠ 0 → IsUnit a) (hWAux5 : ∀ i, W i ∈ A)
    (hPhiMem10 : ∀ i, φ ⟨W i, hWAux5 i⟩ = x i) (hind : AlgebraicIndependent ℚ fun t : T => W t) (η : ν → Ω)
    (hη : ∀ l, AlgOfSize2 e (fun t : T => W t) (η l)) :
    ∃ (A' : Subalgebra E Ω) (hA : A ≤ A') (φ' : A' →ₐ[E] E) (_ : ∀ l, η l ∈ A'), ∀ a : A, φ' ⟨a, hA a.2⟩ = φ a := by
  choose minPoly hMinPolySpec hLeadNe2 hEta3 using fun l => exists_bounded_relation_lead_ne_zero hind (hη l)
  let quotientMap3 : MvPolynomial T ℤ →+* A := (aeval fun t : T => (⟨W t, hWAux5 t⟩ : A)).toRingHom
  have hLiftMap2 : (algebraMap A Ω).comp quotientMap3 = (aeval fun t : T => W t).toRingHom :=
    MvPolynomial.ringHom_ext (fun c => by simp [quotientMap3]) (fun t => by simp [quotientMap3])
  have hPhiEval5 : ∀ q, φ (quotientMap3 q) = aeval (fun t : T => x t) q := fun q => by
    have h : φ.toRingHom.comp quotientMap3 = (aeval fun t : T => x t).toRingHom :=
      MvPolynomial.ringHom_ext (fun c => by simp [quotientMap3]) (fun t => by simp [quotientMap3, hPhiMem10])
    exact RingHom.congr_fun h q
  refine reduction_baseChange A φ hunit η (fun l => (minPoly l).map quotientMap3)
    (fun l => by rw [Polynomial.eval₂_map, hLiftMap2]; exact hEta3 l) fun l => ?_
  have hNonzero : quotientMap3 (minPoly l).leadingCoeff ≠ 0 := fun h0 => hLeadNe2 l (by
    have h := RingHom.congr_fun hLiftMap2 (minPoly l).leadingCoeff
    rw [RingHom.comp_apply, h0, map_zero] at h
    exact h.symm)
  rw [Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero quotientMap3 hNonzero, hPhiEval5]
  intro h0
  refine hgen.2 ⟨(minPoly l).leadingCoeff, fun h1 => hLeadNe2 l ?_, (hMinPolySpec l).2 _, h0⟩
  rw [h1, map_zero]

end ArithmeticResults.LogCotangent2.UniformArithmeticBoundsReduction
