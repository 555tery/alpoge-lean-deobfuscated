/- Reading edition
Extends algebra homomorphisms into an algebraically closed field across coordinates
satisfying polynomials with nonvanishing leading coefficients and deduces a specialization
splitting of a point into two summands.
-/

module
public import P.Consequences.P.ProductCompatibilityBoundStatements
public import P.Consequences.S.SpecialisationLocusInterface
public import P.Consequences.V.ValuationControlledAlgebraExtension

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.DifferenceEquationsReduction
open MvPolynomial importedLogForms

variable (S : ProductCompatibility) {Ω C : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]
  [Field C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C] [Algebra C Ω] [IsScalarTower S.E C Ω]
  [IsScalarTower S.k C Ω] {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]

private theorem exists_point_has_map_of_in_chart {K M : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
    [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M] {A : Type} [CommRing A] [Algebra S.E A]
    (i : A →ₐ[S.E] K) (hi : Function.Injective i) (φ : A →ₐ[S.E] M) {x : Fin (S.r + 1) → A} {o : Fin (S.r + 1)}
    (ho : S.ω.InChart2 o fun l => i (x l)) : ∃ p : S.G.RationalPoint2 M, p.Has2 fun l => φ (x l) := by
  refine RationalPoint2.exists_point_of_equations S.homogeneous (fun j => ?_) ⟨o, ho.1, ?_⟩
  · have h1 : aeval (fun l => i (x l)) (map (algebraMap S.k S.E) (S.ρ j)) = 0 := by
      rw [aeval_map_algebraMap]
      exact ho.2.2 j
    rw [SpecialisationsClosedUnderSubAdd.aeval_comp_alg_hom4] at h1
    have h2 : aeval x (map (algebraMap S.k S.E) (S.ρ j)) = 0 := hi (h1.trans (map_zero i).symm)
    have h3 := SpecialisationsClosedUnderSubAdd.aeval_comp_alg_hom4 φ x (map (algebraMap S.k S.E) (S.ρ j))
    rwa [h2, map_zero, aeval_map_algebraMap] at h3
  · have hxo : x o = 1 := hi (by rw [map_one]; exact ho.2.1)
    show φ (x o) ≠ 0
    rw [hxo, map_one]
    exact one_ne_zero

private theorem exists_algHom_extend_of_lead_ne_zero {E Ω M : Type} [Field E] [Field Ω] [Algebra E Ω] [Field M] [Algebra E M]
    [IsAlgClosed M] {n : ℕ} (indexedWittVariables k : Fin n → Ω) (x : Fin n → M)
    (φ₀ : (aeval indexedWittVariables : MvPolynomial (Fin n) E →ₐ[E] Ω).range →ₐ[E] M)
    (hφ₀ : ∀ l, φ₀ ⟨indexedWittVariables l, MvPolynomial.X l, aeval_X indexedWittVariables l⟩ = x l)
    (R : Fin n → Polynomial (MvPolynomial (Fin n) ℤ)) (hR : ∀ l, (R l).eval₂ (aeval indexedWittVariables).toRingHom (k l) = 0)
    (hlead : ∀ l, aeval x (R l).leadingCoeff ≠ 0) :
    ∃ χ : (Algebra.adjoin E (Set.range indexedWittVariables ∪ Set.range k) →ₐ[E] M),
      ∀ l, χ ⟨indexedWittVariables l, Algebra.subset_adjoin (Or.inl ⟨l, rfl⟩)⟩ = x l := by
  classical
  let A := (aeval indexedWittVariables : MvPolynomial (Fin n) E →ₐ[E] Ω).range
  have hRF : Function.Injective (algebraMap A Ω) := Subtype.val_injective
  let ι : MvPolynomial (Fin n) ℤ →+* A :=
    (aeval indexedWittVariables : MvPolynomial (Fin n) E →ₐ[E] Ω).rangeRestrict.toRingHom.comp (MvPolynomial.map (algebraMap ℤ E))
  have hIotaAux : ∀ l, ι (MvPolynomial.X l) = ⟨indexedWittVariables l, MvPolynomial.X l, aeval_X indexedWittVariables l⟩ := fun l =>
    Subtype.ext (by simp [ι])
  have hCompEqAeval : (algebraMap A Ω).comp ι = (aeval indexedWittVariables : MvPolynomial (Fin n) ℤ →ₐ[ℤ] Ω).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) fun l => ?_
    · exact RingHom.congr_fun (RingHom.ext_int (((algebraMap A Ω).comp ι).comp MvPolynomial.C)
        ((aeval indexedWittVariables : MvPolynomial (Fin n) ℤ →ₐ[ℤ] Ω).toRingHom.comp MvPolynomial.C)) c
    · show ((ι (MvPolynomial.X l) : A) : Ω) = aeval indexedWittVariables (MvPolynomial.X l)
      rw [hIotaAux, aeval_X]
  have hCardLt : φ₀.toRingHom.comp ι = (aeval x : MvPolynomial (Fin n) ℤ →ₐ[ℤ] M).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) fun l => ?_
    · exact RingHom.congr_fun (RingHom.ext_int ((φ₀.toRingHom.comp ι).comp MvPolynomial.C)
        ((aeval x : MvPolynomial (Fin n) ℤ →ₐ[ℤ] M).toRingHom.comp MvPolynomial.C)) c
    · show φ₀ (ι (MvPolynomial.X l)) = aeval x (MvPolynomial.X l)
      rw [hIotaAux, hφ₀, aeval_X]
  have hLeadCoeffNe : ∀ l, φ₀ (ι (R l).leadingCoeff) ≠ 0 := fun l => by
    have := RingHom.congr_fun hCardLt (R l).leadingCoeff
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at this
    rw [this]
    exact hlead l
  set f : A := ∏ l, ι (R l).leadingCoeff with hF4
  have hPhiFNe : φ₀ f ≠ 0 := by
    rw [hF4, map_prod]
    exact Finset.prod_ne_zero_iff.2 fun l _ => hLeadCoeffNe l
  have hf : f ≠ 0 := fun h => hPhiFNe (by rw [h, map_zero])
  have hint : ∀ l, IsIntegral A (f • k l) := by
    intro l
    have hNonzero : ι (R l).leadingCoeff ≠ 0 := fun h => hLeadCoeffNe l (by rw [h, map_zero])
    have hp : Polynomial.aeval (k l) ((R l).map ι) = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, hCompEqAeval]
      exact hR l
    have h1 := isIntegral_leadingCoeff_smul _ _ hp
    rw [Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero ι hNonzero] at h1
    rw [hF4, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l), mul_comm, mul_smul]
    exact h1.smul _
  let T := Algebra.adjoin E (Set.range indexedWittVariables ∪ Set.range k)
  have hLeT : A ≤ T := by
    show (aeval indexedWittVariables : MvPolynomial (Fin n) E →ₐ[E] Ω).range ≤ T
    rw [← Algebra.adjoin_range_eq_range_aeval]
    exact Algebra.adjoin_mono Set.subset_union_left
  letI : Algebra A T := (Subalgebra.inclusion hLeT).toRingHom.toAlgebra
  haveI : IsScalarTower E A T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let χ : T →ₐ[A] Ω := { T.val.toRingHom with commutes' := fun _ => rfl }
  have hχ : ∀ y : T, ∃ m : ℕ, IsIntegral A (f ^ m • χ y) := by
    rintro ⟨y, hy⟩
    show ∃ m : ℕ, IsIntegral A (f ^ m • y)
    induction hy using Algebra.adjoin_induction with
    | mem z hz =>
      rcases hz with ⟨l, rfl⟩ | ⟨l, rfl⟩
      · exact ⟨0, by
          rw [pow_zero, one_smul]
          exact isIntegral_algebraMap (x := (⟨indexedWittVariables l, MvPolynomial.X l, aeval_X indexedWittVariables l⟩ : A))⟩
      · exact ⟨1, by rw [pow_one]; exact hint l⟩
    | algebraMap e =>
      exact ⟨0, by rw [pow_zero, one_smul]; exact isIntegral_algebraMap (x := algebraMap E A e)⟩
    | add a b _ _ ha hb =>
      obtain ⟨m, hm⟩ := ha
      obtain ⟨j, hj⟩ := hb
      refine ⟨m + j, ?_⟩
      have e : f ^ (m + j) • (a + b) = f ^ j • (f ^ m • a) + f ^ m • (f ^ j • b) := by
        rw [smul_add, smul_smul, smul_smul, ← pow_add, ← pow_add, add_comm j m]
      rw [e]
      exact (hm.smul _).add (hj.smul _)
    | mul a b _ _ ha hb =>
      obtain ⟨m, hm⟩ := ha
      obtain ⟨j, hj⟩ := hb
      refine ⟨m + j, ?_⟩
      rw [pow_add, ← smul_mul_smul_comm]
      exact hm.mul hj
  obtain ⟨ψ, hψ, -⟩ := ValuationControlledExtension.extend2 (F := Ω) hRF χ f hf hχ φ₀.toRingHom hPhiFNe
  have hPsi9 : ∀ a : A, ψ (algebraMap A T a) = φ₀ a := fun a => RingHom.congr_fun hψ a
  have hcomm : ∀ e : E, ψ (algebraMap E T e) = algebraMap E M e := fun e => by
    have := hPsi9 (algebraMap E A e)
    rw [← IsScalarTower.algebraMap_apply, AlgHom.commutes] at this
    exact this
  exact ⟨{ ψ with commutes' := hcomm }, fun l => (hPsi9 ⟨indexedWittVariables l, MvPolynomial.X l, aeval_X indexedWittVariables l⟩).trans (hφ₀ l)⟩

theorem exists_split_spec_of_lead_ne_zero (δ : S.G.RationalPoint2 L) (monomialOf : S.G.RationalPoint2 Ω) (chartIndex4 : Fin (S.r + 1))
    (indexedWittVariables : Fin (S.r + 1) → Ω) (hx : monomialOf.Has2 indexedWittVariables) (hxo : indexedWittVariables chartIndex4 = 1) (hΛ : S.ω.Λ chartIndex4 = ∅)
    (hgen : ∀ (M : Type) [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M] (X : S.G.RationalPoint2 M),
      monomialOf.Specialises2 S.E X)
    (κ : S.G.RationalPoint2 C) (hcAux7 : Fin (S.r + 1) → C) (hκ : κ.Has2 hcAux7) (hOrderTauBound : hcAux7 chartIndex4 = 1)
    (R : Fin (S.r + 1) → Polynomial (MvPolynomial (Fin (S.r + 1)) ℤ))
    (hR : ∀ l, (R l).eval₂ (aeval indexedWittVariables).toRingHom (algebraMap C Ω (hcAux7 l)) = 0)
    (hδ : δ.Specialises2 S.E (monomialOf - S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) κ))
    (M : Type) [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M] [IsAlgClosed M]
    (X : S.G.RationalPoint2 M) (x : Fin (S.r + 1) → M) (hX : X.Has2 x) (hoPrimeSpec : x chartIndex4 = 1)
    (hlead : ∀ l, aeval x (R l).leadingCoeff ≠ 0) :
    ∃ (η : S.G.RationalPoint2 M) (y : Fin (S.r + 1) → M), κ.Specialises2 S.E η ∧ δ.Specialises2 S.E (X - η) ∧ η.Has2 y ∧
      y chartIndex4 = 1 := by
  obtain ⟨φ₀, hφ₀⟩ := SpecialisationsClosedUnderSubAdd.exists_lift_of_relations (E := S.E) indexedWittVariables x
    ((RationalPoint2.specialises_iff_normalized_aeval hx hX hxo hoPrimeSpec).1 (hgen M X))
  obtain ⟨χ, hRoot2⟩ := exists_algHom_extend_of_lead_ne_zero indexedWittVariables (fun l => algebraMap C Ω (hcAux7 l)) x φ₀ hφ₀ R hR hlead
  let T := Algebra.adjoin S.E (Set.range indexedWittVariables ∪ Set.range fun l => algebraMap C Ω (hcAux7 l))
  let coord9 : Fin (S.r + 1) → T := fun l => ⟨indexedWittVariables l, Algebra.subset_adjoin (Or.inl ⟨l, rfl⟩)⟩
  let transpose_killing_mul : Fin (S.r + 1) → T := fun l => ⟨algebraMap C Ω (hcAux7 l), Algebra.subset_adjoin (Or.inr ⟨l, rfl⟩)⟩
  have hRepr6 : (S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) κ).Has2 fun l => T.val (transpose_killing_mul l) :=
    S.G.map_has_coords S.homogeneous _ hκ
  have hInChart3 : S.ω.InChart2 chartIndex4 fun l => T.val (transpose_killing_mul l) :=
    ⟨hΛ, by simp [transpose_killing_mul, hOrderTauBound], fun i => hRepr6.satisfies_equations S.homogeneous i⟩
  obtain ⟨η, hη⟩ := exists_point_has_map_of_in_chart S T.val Subtype.val_injective χ hInChart3
  have hyo : χ (transpose_killing_mul chartIndex4) = 1 := by
    have : transpose_killing_mul chartIndex4 = 1 := Subtype.ext (by simp [transpose_killing_mul, hOrderTauBound])
    rw [this, map_one]
  have hκη : κ.Specialises2 S.E η := by
    refine (RationalPoint2.specialises_iff_normalized_aeval hκ hη hOrderTauBound hyo).2 fun q hq => ?_
    have h1 := SpecialisationsClosedUnderSubAdd.aeval_comp_alg_hom4 (IsScalarTower.toAlgHom S.E C Ω) hcAux7 q
    rw [hq, map_zero] at h1
    have h2 := SpecialisationsClosedUnderSubAdd.aeval_comp_alg_hom4 T.val transpose_killing_mul q
    have h3 : aeval transpose_killing_mul q = 0 := Subtype.val_injective (h2.symm.trans h1)
    rw [SpecialisationsClosedUnderSubAdd.aeval_comp_alg_hom4, h3, map_zero]
  obtain ⟨J, hIndexJ, -⟩ := S.exists_coupling T.val Subtype.val_injective χ
  have h1 : (monomialOf, X) ∈ J := (hIndexJ _ _).2 ⟨coord9, hx, by convert hX using 1; exact funext hRoot2⟩
  have h2 : (S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) κ, η) ∈ J := (hIndexJ _ _).2 ⟨transpose_killing_mul, hRepr6, hη⟩
  have h3 := J.sub_mem h1 h2
  rw [Prod.mk_sub_mk] at h3
  obtain ⟨z, hLt, hz2⟩ := (hIndexJ _ _).1 h3
  exact ⟨η, _, hκη, hδ.trans (RationalPoint2.specialises_of_common_coordinates T.val Subtype.val_injective χ z hLt hz2), hη, hyo⟩

end ArithmeticResults.LogCotangent2.DifferenceEquationsReduction
