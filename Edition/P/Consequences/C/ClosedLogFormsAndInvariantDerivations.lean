/- Reading edition
Uses the Lie bracket identity for closed logarithmic forms to study derivations preserving
the evaluation range and characterize them through an intermediate field.
-/

module
public import P.Consequences.D.DifferentialImagesAndDenseSpecialisations
public import P.Consequences.D.DerivationsAndTranscendenceBases

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open Module MvPolynomial

namespace ExactFormsToStableDerivations

section Linear
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} (ω : importedLogForms ρ)
  {E K : Type} [Field E] [Field K] [Algebra k E] [Algebra E K] [Algebra k K] [IsScalarTower k E K]
  (o : Fin (r + 1)) (ξ : Fin (r + 1) → K)

def logFormLinearMap : Derivation E K K →ₗ[K] (Fin ω.g → K) where
  toFun D a := ω.value2 a o ξ D
  map_add' D D' := by
    funext a
    simp [importedLogForms.value2, mul_add, Finset.sum_add_distrib]
  map_smul' f D := by
    funext a
    simp [importedLogForms.value2, Finset.mul_sum, mul_left_comm]

theorem log_form_linear_map_apply (D : Derivation E K K) (a : Fin ω.g) : logFormLinearMap ω o ξ D a = ω.value2 a o ξ D := rfl

variable {ω o ξ}

theorem value_sub_derivation (D D' : Derivation E K K) (a : Fin ω.g) :
    ω.value2 a o ξ ⇑(D - D') = ω.value2 a o ξ D - ω.value2 a o ξ D' :=
  congrFun (map_sub (logFormLinearMap (E := E) ω o ξ) D D') a

theorem value_add_derivations (D D' : Derivation E K K) (a : Fin ω.g) :
    ω.value2 a o ξ ⇑(D + D') = ω.value2 a o ξ D + ω.value2 a o ξ D' :=
  congrFun (map_add (logFormLinearMap (E := E) ω o ξ) D D') a

theorem value_lie_bracket_of_closed (hC : ω.Closed2) (h : ω.InChart2 o ξ) (t u : Derivation E K K) (a : Fin ω.g) :
    t (ω.value2 a o ξ u) - u (ω.value2 a o ξ t) = ω.value2 a o ξ (⁅t, u⁆ : Derivation E K K) := by
  have hb : (⇑(⁅t.restrictScalars k, u.restrictScalars k⁆ : Derivation k K K)) = ⇑(⁅t, u⁆ : Derivation E K K) := by
    funext x
    simp [Derivation.commutator_apply, Derivation.coe_restrictScalars]
  have := hC K o ξ h a (t.restrictScalars k) (u.restrictScalars k)
  rw [hb] at this
  exact this

theorem exists_range_derivative_swap (hC : ω.Closed2) (h : ω.InChart2 o ξ) {D u : Derivation E K K}
    (hs : ∃ s : Derivation E K K, (fun a => D (logFormLinearMap ω o ξ u a)) = logFormLinearMap ω o ξ s) :
    ∃ s : Derivation E K K, (fun a => u (logFormLinearMap ω o ξ D a)) = logFormLinearMap ω o ξ s := by
  obtain ⟨s, hs⟩ := hs
  refine ⟨s - ⁅D, u⁆, funext fun a => ?_⟩
  have h1 := value_lie_bracket_of_closed hC h D u a
  have h2 := congrFun hs a
  simp only [log_form_linear_map_apply] at h1 h2 ⊢
  rw [value_sub_derivation, ← h1, ← h2]
  ring

theorem preserves_range_iff_value_derivatives (hC : ω.Closed2) (h : ω.InChart2 o ξ) {D : Derivation E K K} :
    PreservesFormImage (logFormLinearMap (E := E) ω o ξ) D ↔ ∀ t : Derivation E K K, ∃ s : Derivation E K K, (fun a => t (logFormLinearMap ω o ξ D a)) = logFormLinearMap ω o ξ s :=
  ⟨fun hD t => exists_range_derivative_swap hC h (hD t), fun hD u => exists_range_derivative_swap hC h (hD u)⟩

theorem preserves_range_of_value_derivative (hC : ω.Closed2) (h : ω.InChart2 o ξ) {D u s : Derivation E K K}
    (hD : PreservesFormImage (logFormLinearMap (E := E) ω o ξ) D) (hu : PreservesFormImage (logFormLinearMap (E := E) ω o ξ) u)
    (hs : (fun a => D (logFormLinearMap ω o ξ u a)) = logFormLinearMap ω o ξ s) : PreservesFormImage (logFormLinearMap (E := E) ω o ξ) s := by
  rw [preserves_range_iff_value_derivatives hC h] at hu ⊢
  intro t
  obtain ⟨s1, h1⟩ := hu t
  obtain ⟨s2, h2⟩ := hD s1
  obtain ⟨hSumEstimate3, h3⟩ := hu ⁅t, D⁆
  refine ⟨s2 + hSumEstimate3, funext fun a => ?_⟩
  have e1 := congrFun h1 a
  have e2 := congrFun h2 a
  have e3 := congrFun h3 a
  have hNegS := congrFun hs a
  simp only [log_form_linear_map_apply] at e1 e2 e3 hNegS ⊢
  rw [value_add_derivations, ← hNegS, ← e2, ← e1, ← e3, Derivation.commutator_apply]
  ring

def rangePreservingDerivations (hC : ω.Closed2) (h : ω.InChart2 o ξ) : Submodule K (Derivation E K K) where
  carrier := {D | PreservesFormImage (logFormLinearMap (E := E) ω o ξ) D}
  add_mem' {D D'} hD hD' u := by
    obtain ⟨s, hs⟩ := hD u
    obtain ⟨s', hs'⟩ := hD' u
    exact ⟨s + s', funext fun a => by simp [← congrFun hs a, ← congrFun hs' a]⟩
  zero_mem' u := ⟨0, funext fun a => by simp⟩
  smul_mem' f D hD u := by
    obtain ⟨s, hs⟩ := hD u
    exact ⟨f • s, funext fun a => by simp [← congrFun hs a]⟩

end Linear

section Echelon
variable {E K : Type} [Field E] [Field K] [Algebra E K] {g m : ℕ} {V : Submodule K (Fin g → K)}
  {e : Fin m → Fin g → K} {σ : Fin m → Fin g}

theorem derivative_mem_of_basis_constant (he : ∀ s, e s ∈ V) (hSpanExpansion : ∀ v ∈ V, v = ∑ s, v (σ s) • e s)
    (D : Derivation E K K) (hD : ∀ s a, D (e s a) = 0) {x : Fin g → K} (hx : x ∈ V) :
    (fun a => D (x a)) ∈ V := by
  have : (fun a => D (x a)) = ∑ s, D (x (σ s)) • e s := by
    funext a
    conv_lhs => rw [hSpanExpansion x hx]
    simp [Finset.sum_apply, Derivation.leibniz, hD, mul_comm]
  rw [this]
  exact V.sum_mem fun s _ => V.smul_mem _ (he s)

theorem pivot_basis_constant_of_stable_range (he : ∀ s, e s ∈ V) (hδ : ∀ s s', e s (σ s') = if s = s' then 1 else 0)
    (hSpanExpansion : ∀ v ∈ V, v = ∑ s, v (σ s) • e s) (D : Derivation E K K)
    (hD : ∀ x ∈ V, (fun a => D (x a)) ∈ V) (s : Fin m) (a : Fin g) : D (e s a) = 0 := by
  have h0 : (fun a => D (e s a)) = 0 := by
    rw [hSpanExpansion _ (hD _ (he s))]
    refine Finset.sum_eq_zero fun s' _ => ?_
    simp only [hδ]
    split_ifs <;> simp
  exact congrFun h0 a

end Echelon

section Main
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : importedLogForms ρ}
  {E K : Type} [Field E] [Field K] [Algebra k E] [Algebra E K] [Algebra k K] [IsScalarTower k E K]
  {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}

theorem exists_algebra_map_eq_of_is_algebraic [IsAlgClosed E] {C : Type} [Field C] [Algebra E C] {x : C}
    (hx : IsAlgebraic E x) : ∃ c : E, algebraMap E C c = x := by
  have hi := hx.isIntegral
  refine ⟨-(minpoly E x).coeff 0, ?_⟩
  have hx0 := minpoly.aeval E x
  rw [Polynomial.eq_X_add_C_of_degree_eq_one (IsAlgClosed.degree_eq_one_of_irreducible E (minpoly.irreducible hi)),
    (minpoly.monic hi).leadingCoeff, Polynomial.C_1, one_mul, Polynomial.aeval_add, Polynomial.aeval_X,
    Polynomial.aeval_C, add_eq_zero_iff_eq_neg] at hx0
  rw [map_neg]
  exact hx0.symm

theorem exists_field_of_range_preservers [CharZero E] (hC : ω.Closed2) (h : ω.InChart2 o ξ) :
    ∃ C : IntermediateField E K, (∀ D : Derivation E K K, PreservesFormImage (logFormLinearMap (E := E) ω o ξ) D ↔ ∀ f ∈ C, D f = 0) ∧
      ∀ f, (∀ D : Derivation E K K, PreservesFormImage (logFormLinearMap (E := E) ω o ξ) D → D f = 0) → f ∈ C := by
  classical
  obtain ⟨m, e, σ, he, hδ, hSpanExpansion⟩ := FieldDerivations.exists_coordinate_basis (LinearMap.range (logFormLinearMap (E := E) ω o ξ))
  obtain ⟨S, hS⟩ : ∃ S : Set K, S = Set.range fun p : Fin m × Fin ω.g => e p.1 p.2 := ⟨_, rfl⟩
  have hmem : ∀ s a, e s a ∈ IntermediateField.adjoin E S := fun s a =>
    IntermediateField.subset_adjoin E S (hS ▸ ⟨(s, a), rfl⟩)
  have hst : ∀ D : Derivation E K K, PreservesFormImage (logFormLinearMap (E := E) ω o ξ) D ↔ ∀ s a, D (e s a) = 0 := by
    intro D
    constructor
    · intro hD
      refine pivot_basis_constant_of_stable_range he hδ hSpanExpansion D ?_
      rintro x ⟨u, rfl⟩
      obtain ⟨s, hs⟩ := hD u
      exact ⟨s, hs.symm⟩
    · intro hD u
      obtain ⟨s, hs⟩ := derivative_mem_of_basis_constant he hSpanExpansion D hD (LinearMap.mem_range_self _ u)
      exact ⟨s, hs.symm⟩
  haveI : CharZero (IntermediateField.adjoin E S) :=
    charZero_of_injective_algebraMap (algebraMap E (IntermediateField.adjoin E S)).injective
  refine ⟨(algebraicClosure (IntermediateField.adjoin E S) K).restrictScalars E, fun D => ?_, fun f hf => ?_⟩
  · rw [hst]
    constructor
    · intro hD f hf
      rw [IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff] at hf
      refine FieldDerivations.derivation_zero_of_algebraic_adjoin D (S := S) ?_ hf
      rw [hS]
      rintro _ ⟨p, rfl⟩
      exact hD p.1 p.2
    · intro hD s a
      apply hD
      rw [IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff]
      exact isAlgebraic_algebraMap (⟨e s a, hmem s a⟩ : IntermediateField.adjoin E S)
  · rw [IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff]
    refine FieldDerivations.isAlgebraic_of_derivations_zero fun D => ?_
    exact hf (D.restrictScalars E) ((hst _).2 fun s a => D.map_algebraMap ⟨e s a, hmem s a⟩)

theorem adjoin_eq_top_over_intermediate_field (C : IntermediateField E K) (hξ : IntermediateField.adjoin E (Set.range ξ) = ⊤) :
    IntermediateField.adjoin (↥C) (Set.range ξ) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hx : x ∈ IntermediateField.adjoin E (Set.range ξ) := hξ ▸ IntermediateField.mem_top
  have hle : IntermediateField.adjoin E (Set.range ξ) ≤
      (IntermediateField.adjoin (↥C) (Set.range ξ)).restrictScalars E :=
    IntermediateField.adjoin_le_iff.2 fun y hy =>
      (IntermediateField.mem_restrictScalars _).2 (IntermediateField.subset_adjoin _ _ hy)
  exact (IntermediateField.mem_restrictScalars _).1 (hle hx)

theorem range_preservers_of_no_exact_forms [CharZero k] (hNoCurve : ExactFormCombinationVanishes) (hρ : Homogeneous2 ρ) (hC : ω.Closed2) [IsAlgClosed E]
    (h : ω.InChart2 o ξ) (hξ : IntermediateField.adjoin E (Set.range ξ) = ⊤) (C : IntermediateField E K)
    (hN : ∀ D : Derivation E K K, PreservesFormImage (logFormLinearMap (E := E) ω o ξ) D ↔ ∀ f ∈ C, D f = 0)
    (hCSpec9 : ∀ f, (∀ D : Derivation E K K, PreservesFormImage (logFormLinearMap (E := E) ω o ξ) D → D f = 0) → f ∈ C) :
    ImageSpannedOverBase (logFormLinearMap (E := E) ω o ξ) (PreservesFormImage (logFormLinearMap (E := E) ω o ξ)) := by
  classical
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  obtain ⟨W, hW⟩ : ∃ W : Submodule K (Fin ω.g → K), W = (rangePreservingDerivations hC h).map (logFormLinearMap (E := E) ω o ξ) := ⟨_, rfl⟩
  have hMemW5 : ∀ x, x ∈ W ↔ ∃ D : Derivation E K K, PreservesFormImage (logFormLinearMap (E := E) ω o ξ) D ∧ logFormLinearMap ω o ξ D = x := by
    intro x
    rw [hW]
    exact Submodule.mem_map
  have hstab : ∀ D : Derivation E K K, PreservesFormImage (logFormLinearMap (E := E) ω o ξ) D → ∀ x ∈ W, (fun a => D (x a)) ∈ W := by
    intro D hD x hx
    obtain ⟨u, hu, rfl⟩ := (hMemW5 x).1 hx
    obtain ⟨s, hs⟩ := hD u
    exact (hMemW5 _).2 ⟨s, preserves_range_of_value_derivative hC h hD hu hs, hs.symm⟩
  obtain ⟨m, e, σ, he, hδ, hSpanExpansion⟩ := FieldDerivations.exists_coordinate_basis W
  have heC : ∀ s a, e s a ∈ C := fun s a =>
    hCSpec9 _ fun D hD => pivot_basis_constant_of_stable_range he hδ hSpanExpansion D (hstab D hD) s a
  have hVanish2 : ∀ (D' : Derivation E C C) (t : Fin m) (j : Fin ω.g), D' ⟨e t j, heC t j⟩ = 0 := by
    intro D' t j
    obtain ⟨Datum2, hDNe⟩ := FieldDerivations.exists_derivation_extension (K := K) D'
    obtain ⟨digitSum, hScaleAux16⟩ : ∃ f : Fin ω.g → C, ∀ a,
        f a = (if a = j then 1 else 0) - ∑ s, if a = σ s then (⟨e s j, heC s j⟩ : C) else 0 := ⟨_, fun _ => rfl⟩
    obtain ⟨μ, hμ⟩ : ∃ f : Fin ω.g → C, ∀ a,
        f a = ∑ s, if a = σ s then D' ⟨e s j, heC s j⟩ else 0 := ⟨_, fun _ => rfl⟩
    have hDerivNegMu : ∀ a, D' (digitSum a) = -μ a := by
      intro a
      rw [hScaleAux16, hμ, map_sub, map_sum]
      simp only [apply_ite D', D'.map_one_eq_zero, map_zero, ite_self, zero_sub]
    have hSumZero2 : ∀ x ∈ W, ∑ a, algebraMap C K (digitSum a) * x a = 0 := by
      intro x hx
      have hxj := congrFun (hSpanExpansion x hx) j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hxj
      simp only [hScaleAux16, map_sub, map_sum, apply_ite (algebraMap C K), map_one, map_zero, sub_mul,
        Finset.sum_sub_distrib, Finset.sum_mul, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, IntermediateField.algebraMap_apply]
      rw [sub_eq_zero, hxj]
      exact Finset.sum_congr rfl fun s _ => mul_comm _ _
    obtain ⟨s0, hs0⟩ : ∃ s0 : K, s0 = ∑ a, algebraMap C K (digitSum a) * ω.value2 a o ξ Datum2 := ⟨_, rfl⟩
    have key : ∀ v : Derivation C K K, v s0 = ∑ a, μ a • ω.value2 a o ξ v := by
      intro v
      obtain ⟨inputCoord, hvBound⟩ : ∃ inputCoord : Derivation E K K, ⇑inputCoord = ⇑v := ⟨v.restrictScalars E, rfl⟩
      have hvChart : ∀ f ∈ C, inputCoord f = 0 := fun f hf => by
        rw [hvBound]
        exact v.map_algebraMap ⟨f, hf⟩
      have hV5 : PreservesFormImage (logFormLinearMap (E := E) ω o ξ) inputCoord := (hN inputCoord).2 hvChart
      have hSumBound : PreservesFormImage (logFormLinearMap (E := E) ω o ξ) ⁅inputCoord, Datum2⁆ := (hN _).2 fun f hf => by
        rw [Derivation.commutator_apply, hvChart f hf, map_zero, sub_zero]
        have : Datum2 f = algebraMap C K (D' ⟨f, hf⟩) := hDNe ⟨f, hf⟩
        rw [this]
        exact hvChart _ (SetLike.coe_mem _)
      have hw1 := hSumZero2 _ ((hMemW5 _).2 ⟨inputCoord, hV5, rfl⟩)
      have hWeightAux4 := hSumZero2 _ ((hMemW5 _).2 ⟨_, hSumBound, rfl⟩)
      simp only [log_form_linear_map_apply] at hw1 hWeightAux4
      have hPoint4 : ∀ a, v (algebraMap C K (digitSum a) * ω.value2 a o ξ Datum2) =
          Datum2 (algebraMap C K (digitSum a) * ω.value2 a o ξ inputCoord) + μ a • ω.value2 a o ξ inputCoord +
            algebraMap C K (digitSum a) * ω.value2 a o ξ ⇑(⁅inputCoord, Datum2⁆ : Derivation E K K) := by
        intro a
        have hc := value_lie_bracket_of_closed hC h inputCoord Datum2 a
        have hl : Datum2 (algebraMap C K (digitSum a)) = -algebraMap C K (μ a) := by rw [hDNe, hDerivNegMu, map_neg]
        rw [hvBound] at hc ⊢
        rw [Derivation.leibniz, Derivation.leibniz, v.map_algebraMap, hl, ← hc]
        simp only [smul_eq_mul]
        rw [Algebra.smul_def]
        ring
      have hVal2 : ∀ a, ω.value2 a o ξ inputCoord = ω.value2 a o ξ v := fun a => by rw [hvBound]
      rw [hs0, map_sum, Finset.sum_congr rfl fun a _ => hPoint4 a, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← map_sum, hw1, hWeightAux4, map_zero, zero_add, add_zero]
      exact Finset.sum_congr rfl fun a _ => by rw [hVal2]
    haveI : IsScalarTower k C K := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have h0 := hNoCurve k r ι ρ hρ ω C K o ξ h (adjoin_eq_top_over_intermediate_field C hξ) s0 μ key
    obtain ⟨D, hD, hScoreEq⟩ := (hMemW5 _).1 (he t)
    obtain ⟨v, hWitness⟩ := FieldDerivations.exists_derivation_over_of_vanishes (C := C) D (fun f => (hN D).1 hD _ f.2)
    have hv' : ⇑v = ⇑D := funext hWitness
    have h1 := h0 v
    rw [key, hv'] at h1
    have hsum : ∑ a, μ a • ω.value2 a o ξ D = algebraMap C K (D' ⟨e t j, heC t j⟩) := by
      have heBound2 : ∀ a, ω.value2 a o ξ D = e t a := fun a => congrFun hScoreEq a
      simp only [heBound2, hμ, Finset.sum_smul, ite_smul, zero_smul]
      rw [Finset.sum_comm]
      simp [Finset.sum_ite_eq', hδ, Algebra.smul_def]
    rw [hsum] at h1
    exact (algebraMap C K).injective (h1.trans (map_zero _).symm)
  choose e' heBound2 using fun s a => exists_algebra_map_eq_of_is_algebraic (C := C)
    (FieldDerivations.isAlgebraic_of_derivations_zero (K := C) fun D' => hVanish2 D' s a)
  have hee : ∀ s, (fun a => algebraMap E K (e' s a)) = e s := fun s => funext fun a => by
    rw [IsScalarTower.algebraMap_apply E C K, heBound2]
    rfl
  refine ⟨m, e', fun t => ⟨?_, fun ht => ?_⟩⟩
  · rintro ⟨D, hD, rfl⟩
    have ht := hSpanExpansion _ ((hMemW5 _).2 ⟨D, hD, rfl⟩)
    rw [ht]
    exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, hee s⟩)
  · have hle : Submodule.span K (Set.range fun j a => algebraMap E K (e' j a)) ≤ W := by
      rw [Submodule.span_le]
      rintro _ ⟨s, rfl⟩
      show (fun a => algebraMap E K (e' s a)) ∈ (W : Set (Fin ω.g → K))
      rw [hee s]
      exact he s
    exact (hMemW5 t).1 (hle ht)

end Main

end ExactFormsToStableDerivations

theorem derivation_field_of_no_exact_forms : ExactFormsToStableDerivations := by
  intro hNoCurve k _ _ r ι ρ hρ ω _ hC E K _ _ _ _ _ _ _ o ξ h hξ
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  obtain ⟨C, hN, hCSpec9⟩ := ExactFormsToStableDerivations.exists_field_of_range_preservers (E := E) hC h
  exact ⟨ExactFormsToStableDerivations.range_preservers_of_no_exact_forms hNoCurve hρ hC h hξ C hN hCSpec9, C, hN, hCSpec9⟩

end ArithmeticResults.LogCotangent2
