/- Reading edition
Uses dual derivations and their uniqueness to transport differential and algebraic size
data across embeddings and realize intermediate fields containing the transcendence basis
as charts.
-/

import P.Vojta.G.GrowthIterationAndJumpClosure
import P.Vojta.B.BoundedIntegerPolynomialClosure
import P.Arithmetic.D.DegreeBoundFromInvertedCoordinate
import P.Arithmetic.V.ValuativeTracePolynomiality
import P.Arithmetic.I.InvertingIndependentCoordinates
import P.GeometricBounds.D.DivisorialSectionBoundsAndSeparation

noncomputable section

namespace ArithmeticCore.MilnorWood2.Cone

open MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Vojta CombinedExplicitBoundsForm
open MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Vojta CombinedExplicitBoundsForm

namespace embedding_facts_of_dual_derivations

variable {n : ℕ}

theorem is_transcendence_basis_over_bot2 {F : Type} [Field F] [CharZero F] {T : Fin n → F}
    (hT : IsTranscendenceBasis ℚ T) : IsTranscendenceBasis (⊥ : IntermediateField ℚ F) T := by
  have : Algebra.IsIntegral ℚ (⊥ : IntermediateField ℚ F) := Algebra.IsIntegral.of_finite ℚ _
  exact (Algebra.IsIntegral.isTranscendenceBasis_iff ℚ _).mp hT

theorem map_derivation_of_map_params (ext : LogJacobianBounds.DerivationBasisExtensionality) (X Y : DifferentialField n) (ι : X.K →+* Y.K)
    (h : ι ∘ X.τ = Y.τ) (j : Fin n) (a : X.K) : ι (X.D j a) = Y.D j (ι a) := by
  let _ : Algebra X.K Y.K := ι.toAlgebra
  have : IsScalarTower ℚ X.K Y.K := IsScalarTower.of_algebraMap_eq fun q => by
    simp [RingHom.algebraMap_toAlgebra, map_ratCast]
  let d₁ : Derivation ℚ X.K Y.K := (Algebra.linearMap X.K Y.K).compDer (X.D j)
  let d₂ : Derivation ℚ X.K Y.K := (Y.D j).compAlgebraMap X.K
  have hd₁ : ∀ x, d₁ x = ι (X.D j x) := fun x => rfl
  have hd₂ : ∀ x, d₂ x = Y.D j (ι x) := fun x => rfl
  have key := ext X.K ⊥ Y.K (Fin n) X.τ (is_transcendence_basis_over_bot2 X.basis) (d₁ - d₂) ?_ ?_
  · have h' := congrArg (fun d : Derivation ℚ X.K Y.K => d a) key
    simp only [Derivation.sub_apply, hd₁, hd₂, Derivation.zero_apply] at h'
    exact sub_eq_zero.mp h'
  · intro x hx
    obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.mp hx
    rw [Derivation.map_algebraMap]
  · intro i
    have hi : ι (X.τ i) = Y.τ i := congrFun h i
    rw [Derivation.sub_apply, hd₁, hd₂, hi, X.dual, Y.dual]
    split_ifs <;> simp

theorem map_jacobian_of_commute (X Y : DifferentialField n) (ι : X.K →+* Y.K)
    (hD : ∀ j a, ι (X.D j a) = Y.D j (ι a)) (u : Fin n → X.K) :
    ι (placeVolumeSum X.D u) = placeVolumeSum Y.D (ι ∘ u) := by
  unfold placeVolumeSum
  rw [RingHom.map_det]
  congr 1
  ext a i
  simp [RingHom.mapMatrix_apply, map_div₀, hD]

theorem alg_of_size_map_iff2 (X Y : DifferentialField n) (ι : X.K →+* Y.K) (h : ι ∘ X.τ = Y.τ) (s : ℕ) (a : X.K) :
    AlgOfSize2 s Y.τ (ι a) ↔ AlgOfSize2 s X.τ a := by
  have hf : (fun o : Option (Fin n) => o.elim (ι a) Y.τ) = ι ∘ fun o => o.elim a X.τ := by
    funext o
    cases o with
    | none => rfl
    | some l => exact (congrFun h l).symm
  have hWitness : ∀ H : MvPolynomial (Option (Fin n)) ℤ,
      aeval (fun o : Option (Fin n) => o.elim (ι a) Y.τ) H =
        ι (aeval (fun o : Option (Fin n) => o.elim a X.τ) H) := by
    intro H
    rw [hf, MvPolynomial.map_aeval, MvPolynomial.aeval_def,
      RingHom.ext_int (ι.comp (algebraMap ℤ X.K)) (algebraMap ℤ Y.K)]
    rfl
  unfold AlgOfSize2 Exceptional2
  simp only [hWitness, map_eq_zero_iff ι ι.injective]

theorem exists_valuation_subring_comap_eq5 (X Y : DifferentialField n) (ι : X.K →+* Y.K) (O : ValuationSubring X.K) :
    ∃ O' : ValuationSubring Y.K, O'.comap ι = O := by
  obtain ⟨V, hV⟩ := LocalSubring.exists_le_valuationSubring (LocalSubring.map ι O.toLocalSubring)
  obtain ⟨hle, hloc⟩ := LocalSubring.le_def.1 hV
  have hMapEq12 : ∀ z, z ∈ O → ι z ∈ (LocalSubring.map ι O.toLocalSubring).toSubring := by
    intro z hz
    rw [LocalSubring.map_toSubring]
    exact ⟨z, hz, rfl⟩
  refine ⟨V, le_antisymm ?_ fun z hz => ValuationSubring.mem_comap.2 (hle (hMapEq12 z hz))⟩
  intro x hx
  rw [ValuationSubring.mem_comap] at hx
  by_contra hXIntegral
  have hx0 : x ≠ 0 := fun h => hXIntegral (h ▸ O.zero_mem)
  have hinv : x⁻¹ ∈ O := (O.mem_or_inv_mem x).resolve_left hXIntegral
  have hIotaX2 : ι x ≠ 0 := (map_ne_zero ι).2 hx0
  have hunit : IsUnit (Subring.inclusion hle ⟨ι x⁻¹, hMapEq12 _ hinv⟩) := by
    refine isUnit_iff_exists_inv.2 ⟨⟨ι x, hx⟩, ?_⟩
    apply Subtype.ext
    show ι x⁻¹ * ι x = 1
    rw [map_inv₀, inv_mul_cancel₀ hIotaX2]
  have hu := isUnit_of_map_unit (Subring.inclusion hle) _ hunit
  obtain ⟨b, hb⟩ := hu.exists_right_inv
  have hb' : (b : Y.K) = ι x := by
    have h1 := congrArg Subtype.val hb
    change ι x⁻¹ * (b : Y.K) = 1 at h1
    rw [eq_inv_of_mul_eq_one_right h1, map_inv₀, inv_inv]
  have hSizeEq2 : (b : Y.K) ∈ Subring.map ι O.toLocalSubring.toSubring := by
    rw [← LocalSubring.map_toSubring]
    exact b.2
  obtain ⟨z, hz, hzb⟩ := hSizeEq2
  exact hXIntegral (ι.injective (hzb.trans hb') ▸ hz)

theorem exists_dual_derivation_basis5 (dual : LogJacobianBounds.DualDerivationsExist2) (ext :
    LogJacobianBounds.DerivationBasisExtensionality)
    {F : Type} [Field F] [CharZero F] (τ : Fin n → F) (hb : IsTranscendenceBasis ℚ τ) :
    ∃ D : Basis (Fin n) F (Derivation ℚ F F), IsDualToCoordinates D τ := by
  obtain ⟨D', -, hDual⟩ := dual F ⊥ (Fin n) τ (is_transcendence_basis_over_bot2 hb)
  have hSpan : ∀ d : Derivation ℚ F F, d = ∑ i, d (τ i) • D' i := by
    intro d
    have h := ext F ⊥ F (Fin n) τ (is_transcendence_basis_over_bot2 hb) (d - ∑ i, d (τ i) • D' i) ?_ ?_
    · exact sub_eq_zero.mp h
    · intro x hx
      obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.mp hx
      rw [Derivation.sub_apply, Derivation.map_algebraMap, Derivation.map_algebraMap, sub_zero]
    · intro i
      simp [Derivation.smul_apply, hDual]
  have hli : LinearIndependent F D' := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    have h' := congrArg (fun d : Derivation ℚ F F => d (τ j)) hg
    simpa [Derivation.smul_apply, hDual] using h'
  have homogeneous_eq_span_variable_pow : ⊤ ≤ Submodule.span F (Set.range D') := by
    intro d _
    rw [hSpan d]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  refine ⟨Basis.mk hli homogeneous_eq_span_variable_pow, fun i j => ?_⟩
  rw [Basis.coe_mk]
  exact hDual i j

theorem intermediate_field_fg_of_basis_mem (Y : DifferentialField n) (K : IntermediateField ℚ Y.K) (hK : ∀ l, Y.τ l ∈ K) : K.FG := by
  let F₀ := IntermediateField.adjoin ℚ (Set.range Y.τ)
  have hAdjoinLe4 : F₀ ≤ K := IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 hK)
  have : Algebra.EssFiniteType ℚ Y.K := IntermediateField.fg_top_iff.1 Y.fg
  have : Algebra.EssFiniteType F₀ Y.K := Algebra.EssFiniteType.of_comp ℚ F₀ Y.K
  have : Algebra.IsAlgebraic F₀ Y.K := Y.basis.isAlgebraic_field
  have : Module.Finite F₀ Y.K := Algebra.finite_of_essFiniteType_of_isAlgebraic
  obtain ⟨t, ht⟩ := IntermediateField.fg_of_noetherian (IntermediateField.extendScalars hAdjoinLe4)
  have hHeightPos3 : K = IntermediateField.adjoin ℚ (Set.range Y.τ ∪ ↑t) := by
    rw [← IntermediateField.adjoin_adjoin_left, ht, IntermediateField.extendScalars_restrictScalars]
  rw [hHeightPos3]
  exact IntermediateField.fg_adjoin_of_finite ((Set.finite_range _).union t.finite_toSet)

theorem exists_chart_embedding_range_eq (dual : LogJacobianBounds.DualDerivationsExist2) (ext :
    LogJacobianBounds.DerivationBasisExtensionality) (Y : DifferentialField n)
    (K : IntermediateField ℚ Y.K) (hK : ∀ l, Y.τ l ∈ K) :
    ∃ (X : DifferentialField n) (ι : X.K →+* Y.K), ι ∘ X.τ = Y.τ ∧ Set.range ι = K := by
  let τ' : Fin n → K := fun l => ⟨Y.τ l, hK l⟩
  have hb : IsTranscendenceBasis ℚ τ' :=
    IsTranscendenceBasis.of_comp K.val Subtype.val_injective Y.basis
  obtain ⟨D, hD⟩ := exists_dual_derivation_basis5 dual ext τ' hb
  have hfg : (⊤ : IntermediateField ℚ K).FG :=
    IntermediateField.fg_top_iff.2 (IntermediateField.essFiniteType_iff.2 (intermediate_field_fg_of_basis_mem Y K hK))
  exact ⟨{ K := K, τ := τ', D := D, basis := hb, dual := hD, fg := hfg }, algebraMap K Y.K, rfl,
    Subtype.range_coe⟩

end embedding_facts_of_dual_derivations

theorem embedding_facts_of_dual_derivations : EmbeddingFactsFromDualDerivations := by
  intro dual ext n Y
  refine ⟨fun X ι h => ?_, fun K hK => embedding_facts_of_dual_derivations.exists_chart_embedding_range_eq dual ext Y K hK⟩
  have hD := embedding_facts_of_dual_derivations.map_derivation_of_map_params ext X Y ι h
  exact ⟨hD, embedding_facts_of_dual_derivations.map_jacobian_of_commute X Y ι hD,
      embedding_facts_of_dual_derivations.alg_of_size_map_iff2 X Y ι h,
    embedding_facts_of_dual_derivations.exists_valuation_subring_comap_eq5 X Y ι⟩

end ArithmeticCore.MilnorWood2.Cone
