/- Reading edition
Derives algebraicity and bounded polynomial relations from a derivation vanishing
criterion and shows that inclusions and equalities of linear kernels persist under scalar
extension.
-/

module
public import P.Consequences.D.DerivationCriterionForBoundedRelations

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.UniformArithmeticBoundsReduction
open MvPolynomial ArithmeticCore.V.Vojta

namespace AlgebraicCriterion

theorem is_algebraic_of_deriv_vanishing {E C : Type} [Field E] [CharZero E] [Field C] [CharZero C] [Algebra E C]
    [Algebra.IsAlgebraic ℚ E] {κ : Type} (y : κ → C) (c : C)
    (hD : ∀ D : Derivation E C C, (∀ l, D (y l) = 0) → D c = 0) :
    IsAlgebraic (IntermediateField.adjoin ℚ (Set.range y)) c := by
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
  have h0 : v c = 0 := hD v fun l => by
    rw [hWitness]
    exact D.map_algebraMap (⟨y l, IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩⟩ : F)
  have h1 : v c = 1 := (hWitness c).trans (hD1 ())
  rw [h0] at h1
  exact zero_ne_one h1

theorem kernel_inclusion_base_change {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω] {n p p' : ℕ} (lam : Fin p → Fin n → E)
    (alpha2 : Fin p' → Fin n → E)
    (h : ∀ v : Fin n → E, (∀ i, ∑ a, lam i a * v a = 0) → ∀ i, ∑ a, alpha2 i a * v a = 0) (w : Fin n → Ω)
    (hw : ∀ i, ∑ a, lam i a • w a = 0) (j : Fin p') : ∑ a, alpha2 j a • w a = 0 := by
  classical
  let L : Fin p → (Fin n → E) →ₗ[E] E := fun i => ∑ a, lam i a • LinearMap.proj a
  let L' : (Fin n → E) →ₗ[E] E := ∑ a, alpha2 j a • LinearMap.proj a
  have hL : ∀ i v, L i v = ∑ a, lam i a * v a := fun i v => by simp [L]
  have hL' : ∀ v, L' v = ∑ a, alpha2 j a * v a := fun v => by simp [L']
  have hmem : L' ∈ Submodule.span E (Set.range L) := mem_span_of_iInf_ker_le_ker fun v hWitness => by
    simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hWitness
    rw [LinearMap.mem_ker, hL']
    exact h v (fun i => (hL i v) ▸ hWitness i) j
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun E).1 hmem
  have hCoeffBound : ∀ a, alpha2 j a = ∑ i, c i * lam i a := fun a => by
    have := congrArg (fun f : (Fin n → E) →ₗ[E] E => f (Pi.single a 1)) hc
    simp [hL, hL', Pi.single_apply] at this
    exact this.symm
  calc ∑ a, alpha2 j a • w a = ∑ a, ∑ i, (c i * lam i a) • w a := by simp_rw [hCoeffBound, Finset.sum_smul]
    _ = ∑ i, c i • ∑ a, lam i a • w a := by
      rw [Finset.sum_comm]
      simp_rw [Finset.smul_sum, mul_smul]
    _ = 0 := by simp [hw]

end AlgebraicCriterion

open CosetListReduction.BoundedAlgebraicRelations

theorem bounded_relation_of_deriv_vanishing {G : ℕ → ℕ} (hG : Size2.BoxEstimates G) (hGrowth9 : Good G) {E C : Type} [Field E] [CharZero E]
    [Field C] [CharZero C] [Algebra E C] [Algebra.IsAlgebraic ℚ E] {a : ℕ} (u : Fin a → C)
    (hu : AlgebraicIndependent ℚ u) {κ : Type} [Fintype κ] (y : κ → C) {g : ℕ}
    (hcard : a + Fintype.card κ + 1 ≤ g) (hy : ∀ l, AlgOfSize2 g u (y l)) (c : C) (hc : AlgOfSize2 g u c)
    (hD : ∀ D : Derivation E C C, (∀ l, D (y l) = 0) → D c = 0) :
    ∃ R : Polynomial (MvPolynomial κ ℤ), UnivariateCoefficientBound (G (G g)) R ∧ (∃ k, aeval y (R.coeff k) ≠ 0) ∧
      R.eval₂ (aeval y).toRingHom c = 0 := by
  classical
  have hCastAlg : IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) c :=
    IntermediateField.isAlgebraic_adjoin_iff.1 (AlgebraicCriterion.is_algebraic_of_deriv_vanishing y c hD)
  obtain ⟨t, htBound5⟩ := (AlgebraicIndependent.matroid ℚ C).exists_isBasis (Set.range y)
  obtain ⟨hind, hScaledY, -⟩ := AlgebraicIndependent.matroid_isBasis_iff.1 htBound5
  have hct : IsAlgebraic (Algebra.adjoin ℚ t) c :=
    (AlgebraicIndependent.isAlgebraic_adjoin_iff_of_matroid_isBasis htBound5).2 hCastAlg
  have hti : AlgebraicIndependent ℚ (Subtype.val : t → C) := hind
  have : Fintype t := ((Set.finite_range y).subset hScaledY).fintype
  choose e he using fun s : t => hScaledY s.2
  have heInj : Function.Injective e := fun s s' h => Subtype.ext (by rw [← he s, ← he s', h])
  let z : Option t → C := fun o => o.elim c Subtype.val
  let EB : IndependentParameterField := ⟨C, Fin a, u, hu⟩
  have hFrameCond : EB.StructuralData g z := by
    refine ⟨by simp only [EB, Fintype.card_fin]; omega, ?_, ?_⟩
    · rw [Fintype.card_option]
      have := Fintype.card_le_of_injective e heInj
      omega
    · rintro (_ | s)
      · exact hc
      · change AlgOfSize2 g u (s : C)
        rw [← he s]
        exact hy _
  have hOneLe : ¬ AlgebraicIndependent ℚ z := by
    rw [hti.option_iff_transcendental]
    intro hStepError
    refine hStepError ?_
    rw [Subtype.range_coe]
    exact hct
  obtain ⟨H, hHNonneg, hErrorBound, hEstimate11⟩ := hG.2.2.1 EB g (Option t) z hFrameCond hOneLe
  have hgLe : G g ≤ G (G g) := by
    refine hGrowth9.1 ?_
    have h1 := hGrowth9.2 g
    have h2 : g + 2 ≤ (g + 2) ^ (g + 2) := Nat.le_self_pow (by omega) _
    omega
  have hP0 : optionEquivLeft ℤ t H ≠ 0 := fun h => hHNonneg ((optionEquivLeft ℤ t).injective (h.trans (map_zero _).symm))
  have hPb := BoundedSpecialisation.univariateCoefficientBound_optionEquivLeft hErrorBound
  have hyEq2 : (y ∘ e) = Subtype.val := funext he
  refine ⟨(optionEquivLeft ℤ t H).map (rename e).toRingHom, ⟨(Polynomial.natDegree_map_le).trans
    (hPb.1.trans hgLe), fun k => ?_⟩, ?_, ?_⟩
  · rw [Polynomial.coeff_map]
    obtain ⟨-, -, -, -, -, -, -, -, -, hRename, -⟩ := polynomial_bound_properties2 t κ (G (G g)) 0 ((optionEquivLeft ℤ t H).coeff k) 0
    exact hRename (BoundedSpecialisation.bounded_mono91 hgLe (hPb.2 k)) e
  · obtain ⟨k, hk⟩ : ∃ k, (optionEquivLeft ℤ t H).coeff k ≠ 0 := by
      by_contra imported_bound_spec
      push Not at imported_bound_spec
      exact hP0 (Polynomial.ext fun k => by rw [imported_bound_spec k, Polynomial.coeff_zero])
    refine ⟨k, ?_⟩
    rw [Polynomial.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_rename, hyEq2]
    exact aeval_int_ne_zero_of_algebraic_independent hti hk
  · rw [Polynomial.eval₂_map]
    have hcomp : (aeval y).toRingHom.comp (rename e).toRingHom =
        ((aeval (Subtype.val : t → C) : MvPolynomial t ℤ →ₐ[ℤ] C) : MvPolynomial t ℤ →+* C) := by
      ext p
      · simp
      · simp [hyEq2.symm]
    rw [hcomp, BoundedSpecialisation.eval2_optionEquivLeft_aeval]
    exact hEstimate11

theorem kernel_equivalence_base_change {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω] {n p p' : ℕ} (lam : Fin p → Fin n → E)
    (alpha2 : Fin p' → Fin n → E)
    (h : ∀ v : Fin n → E, (∀ i, ∑ a, lam i a * v a = 0) ↔ ∀ i, ∑ a, alpha2 i a * v a = 0) (w : Fin n → Ω) :
    (∀ i, ∑ a, lam i a • w a = 0) ↔ ∀ i, ∑ a, alpha2 i a • w a = 0 := by
  exact ⟨fun hw => AlgebraicCriterion.kernel_inclusion_base_change lam alpha2 (fun v => (h v).1) w hw,
    fun hw => AlgebraicCriterion.kernel_inclusion_base_change alpha2 lam (fun v => (h v).2) w hw⟩

end ArithmeticResults.LogCotangent2.UniformArithmeticBoundsReduction
