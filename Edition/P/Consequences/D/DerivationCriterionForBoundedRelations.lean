/- Reading edition
Uses vanishing of derivations annihilating a tuple to establish algebraicity over its
generated field and obtains bounded polynomial relations for independent coordinates.
-/

module
public import P.Consequences.P.ProductCompatibilityBoundStatements
public import P.Consequences.S.SpecializationOfBoundedAlgebraicTuples
public import P.Consequences.D.DerivationsAndTranscendenceBases

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.CosetListReduction
open MvPolynomial ArithmeticCore.V.Vojta

namespace BoundedAlgebraicRelations

theorem aeval_int_ne_zero_of_algebraic_independent {σ C : Type} [Field C] [CharZero C] {x : σ → C} (hx : AlgebraicIndependent ℚ x)
    {P : MvPolynomial σ ℤ} (hP : P ≠ 0) : aeval x P ≠ 0 := by
  rw [← MvPolynomial.aeval_map_algebraMap ℚ]
  intro h
  refine hP (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int ?_)
  rw [map_zero]
  exact hx (h.trans (map_zero _).symm)

theorem is_algebraic_of_derivations_vanish {E C : Type} [Field E] [CharZero E] [Field C] [CharZero C] [Algebra E C]
    [Algebra.IsAlgebraic ℚ E] {κ : Type} (y : κ → C) (hD : ∀ D : Derivation E C C, (∀ l, D (y l) = 0) → D = 0)
    (c : C) : IsAlgebraic (IntermediateField.adjoin ℚ (Set.range y)) c := by
  set F := IntermediateField.adjoin ℚ (Set.range y)
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap ℚ F).injective
  by_contra hc
  have hi : AlgebraicIndependent F (fun _ : Unit => c) := algebraicIndependent_unique_type_iff.mpr hc
  obtain ⟨D, hD1⟩ := FieldDerivations.exists_derivation_of_independent (E := F) (C := C) (K := C) hi fun _ => (1 : C)
  let D' : Derivation ℚ C C := D.restrictScalars ℚ
  have hE : ∀ e : E, D' (algebraMap E C e) = 0 := fun e =>
    FieldDerivations.derivation_eq_zero_of_isAlgebraic (E := ℚ) (K := C) D'
      ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) e).algHom (algebraMap E C).toRatAlgHom)
  obtain ⟨v, hWitness⟩ := FieldDerivations.exists_derivation_over_of_vanishes (E := ℚ) (C := E) (K := C) D' hE
  have hNz2 : v = 0 := hD v fun l => by
    rw [hWitness]
    exact D.map_algebraMap (⟨y l, IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩⟩ : F)
  have h1 : v c = 1 := (hWitness c).trans (hD1 ())
  rw [hNz2, Derivation.zero_apply] at h1
  exact zero_ne_one h1

theorem alg_of_size_coord_of_two_le {τ C : Type} [CommRing C] (u : τ → C) (i : τ) {g : ℕ} (hg : 2 ≤ g) :
    AlgOfSize2 g u (u i) := by
  refine ⟨X none - X (some i), sub_ne_zero.2 fun h => Option.some_ne_none i (X_injective h).symm, ?_, by simp⟩
  have hX : ∀ j : Option τ, Bounded2 1 (X j : MvPolynomial (Option τ) ℤ) := fun j =>
    (polynomial_bound_properties2 (Option τ) (Option τ) 0 0 0 0).2.2.1 j
  have hn : Bounded2 1 (-X (some i) : MvPolynomial (Option τ) ℤ) :=
    (polynomial_bound_properties2 (Option τ) (Option τ) 1 1 (X (some i)) 0).2.2.2.2.1 (hX _)
  have h2 : Bounded2 (1 + 1) (X none + -X (some i) : MvPolynomial (Option τ) ℤ) :=
    (polynomial_bound_properties2 (Option τ) (Option τ) 1 1 (X none) (-X (some i))).2.2.2.2.2.1 (hX _) hn
  rw [sub_eq_add_neg]
  exact BoundedSpecialisation.bounded_mono91 (by omega) h2

end BoundedAlgebraicRelations

open BoundedAlgebraicRelations

theorem exists_bounded_reverse_relation {G : ℕ → ℕ} (hG : Size2.BoxEstimates G) (hGrowth9 : Good G) {E C : Type} [Field E]
    [CharZero E] [Field C] [CharZero C]
    [Algebra E C] [Algebra.IsAlgebraic ℚ E] {a : ℕ} (u : Fin a → C) (hu : AlgebraicIndependent ℚ u)
    {κ : Type} [Fintype κ] (y : κ → C) {g : ℕ}
    (hcard : a + Fintype.card κ + 1 ≤ g) (hy : ∀ l, AlgOfSize2 g u (y l))
    (hD : ∀ D : Derivation E C C, (∀ l, D (y l) = 0) → D = 0) (i : Fin a) :
    ∃ R : Polynomial (MvPolynomial κ ℤ), UnivariateCoefficientBound (G (G g)) R ∧ (∃ k, aeval y (R.coeff k) ≠ 0) ∧
      R.eval₂ (aeval y).toRingHom (u i) = 0 := by
  classical
  have ha : 1 ≤ a := Nat.one_le_iff_ne_zero.2 fun h => (h ▸ i).elim0
  have halg : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) C := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
    exact ⟨is_algebraic_of_derivations_vanish y hD⟩
  obtain ⟨t, hScaledY, ht⟩ := exists_isTranscendenceBasis_subset (R := ℚ) (Set.range y)
  have : Fintype t := ((Set.finite_range y).subset hScaledY).fintype
  choose e he using fun s : t => hScaledY s.2
  have heInj : Function.Injective e := fun s s' h => Subtype.ext (by rw [← he s, ← he s', h])
  let z : Option t → C := fun o => o.elim (u i) Subtype.val
  let EB : IndependentParameterField := ⟨C, Fin a, u, hu⟩
  have hFrameCond : EB.StructuralData g z := by
    refine ⟨by simp only [EB, Fintype.card_fin]; omega, ?_, ?_⟩
    · rw [Fintype.card_option]
      have := Fintype.card_le_of_injective e heInj
      omega
    · rintro (_ | s)
      · exact alg_of_size_coord_of_two_le u i (by omega)
      · change AlgOfSize2 g u (s : C)
        rw [← he s]
        exact hy _
  have hOneLe : ¬ AlgebraicIndependent ℚ z := by
    rw [ht.1.option_iff_transcendental]
    intro hStepError
    refine hStepError ?_
    have := ht.isAlgebraic
    rw [Subtype.range_coe] at this ⊢
    exact Algebra.IsAlgebraic.isAlgebraic (u i)
  obtain ⟨H, hHNe5, hHBound9, hEstimate11⟩ := hG.2.2.1 EB g (Option t) z hFrameCond hOneLe
  have hgLe : G g ≤ G (G g) := by
    refine hGrowth9.1 ?_
    have h1 := hGrowth9.2 g
    have h2 : g + 2 ≤ (g + 2) ^ (g + 2) := Nat.le_self_pow (by omega) _
    omega
  have hP0 : optionEquivLeft ℤ t H ≠ 0 := fun h => hHNe5 ((optionEquivLeft ℤ t).injective (h.trans (map_zero _).symm))
  have hPb := BoundedSpecialisation.univariateCoefficientBound_optionEquivLeft hHBound9
  have hyEq2 : (y ∘ e) = Subtype.val := funext he
  refine ⟨(optionEquivLeft ℤ t H).map (rename e).toRingHom, ⟨(Polynomial.natDegree_map_le).trans
    (hPb.1.trans hgLe), fun k => ?_⟩, ?_, ?_⟩
  · rw [Polynomial.coeff_map]
    obtain ⟨-, -, -, -, -, -, -, -, -, hRename, -⟩ := polynomial_bound_properties2 t κ (G (G g)) 0 ((optionEquivLeft ℤ t H).coeff k) 0
    exact hRename (BoundedSpecialisation.bounded_mono91 hgLe (hPb.2 k)) e
  · obtain ⟨k, hk⟩ : ∃ k, (optionEquivLeft ℤ t H).coeff k ≠ 0 := by
      by_contra imported_bound_spec
      push_neg at imported_bound_spec
      exact hP0 (Polynomial.ext fun k => by rw [imported_bound_spec k, Polynomial.coeff_zero])
    refine ⟨k, ?_⟩
    rw [Polynomial.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_rename, hyEq2]
    exact aeval_int_ne_zero_of_algebraic_independent ht.1 hk
  · rw [Polynomial.eval₂_map]
    have hcomp : (aeval y).toRingHom.comp (rename e).toRingHom =
        ((aeval (Subtype.val : t → C) : MvPolynomial t ℤ →ₐ[ℤ] C) : MvPolynomial t ℤ →+* C) := by
      ext p
      · simp
      · simp [hyEq2.symm]
    rw [hcomp, BoundedSpecialisation.eval2_optionEquivLeft_aeval]
    exact hEstimate11

theorem exists_bounded_relation_lead_ne_zero {C : Type} [Field C] [CharZero C] {τ : Type} {u : τ → C}
    (hu : AlgebraicIndependent ℚ u) {g : ℕ} {c : C} (hc : AlgOfSize2 g u c) :
    ∃ R : Polynomial (MvPolynomial τ ℤ), UnivariateCoefficientBound g R ∧ aeval u R.leadingCoeff ≠ 0 ∧
      R.eval₂ (aeval u).toRingHom c = 0 := by
  obtain ⟨H, hHNe5, hHBound9, hEstimate11⟩ := hc
  refine ⟨optionEquivLeft ℤ τ H, BoundedSpecialisation.univariateCoefficientBound_optionEquivLeft hHBound9, ?_, ?_⟩
  · refine aeval_int_ne_zero_of_algebraic_independent hu (Polynomial.leadingCoeff_ne_zero.2 fun h => hHNe5 ?_)
    exact (optionEquivLeft ℤ τ).injective (h.trans (map_zero _).symm)
  · rw [AlgHom.toRingHom_eq_coe, BoundedSpecialisation.eval2_optionEquivLeft_aeval]
    exact hEstimate11

end ArithmeticResults.LogCotangent2.CosetListReduction
