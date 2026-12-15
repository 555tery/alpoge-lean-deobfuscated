/- Reading edition
Assuming existence and extensionality of dual derivations, shows that every transcendence
basis of a characteristic zero field admits a basis of derivations dual to it.
-/

import P.GeometricBounds.S.SpecializedFrameHeightsAndDiscriminants

noncomputable section

namespace ArithmeticCore.MilnorWood2.Cone.DualDerivationBasis2
open MvPolynomial Module ArithmeticCore.V.Vojta CombinedExplicitBoundsForm

private theorem sum_derivation_apply14 {K : Type} [Field K] [CharZero K] {ι : Type} (s : Finset ι) (f : ι → Derivation ℚ K K)
    (x : K) : (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

theorem exists_dual_derivation_basis2 (hD : V.LogJacobianBounds.DualDerivationsExist2) (hE :
    V.LogJacobianBounds.DerivationBasisExtensionality)
    {K : Type} [Field K] [CharZero K] {n : ℕ} (τ : Fin n → K) (hτ : IsTranscendenceBasis ℚ τ) :
    ∃ D : Basis (Fin n) K (Derivation ℚ K K), IsDualToCoordinates D τ := by
  have hτ' : IsTranscendenceBasis (⊥ : IntermediateField ℚ K) τ :=
    (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ (⊥ : IntermediateField ℚ K)).1 hτ
  obtain ⟨D, hSumZero2, hDual⟩ := hD K ⊥ (Fin n) τ hτ'
  have hli : LinearIndependent K D := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have := congrArg (fun d : Derivation ℚ K K => d (τ j)) hc
    simpa [sum_derivation_apply14, hDual] using this
  have homogeneous_eq_span_variable_pow : ⊤ ≤ Submodule.span K (Set.range D) := by
    intro d _
    have hd : d = ∑ i, d (τ i) • D i := by
      have h0 := hE K ⊥ K (Fin n) τ hτ' (d - ∑ i, d (τ i) • D i) ?_ ?_
      · exact sub_eq_zero.1 h0
      · intro x hx
        obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
        exact Derivation.map_algebraMap _ q
      · intro i
        simp [hDual]
    rw [hd]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  refine ⟨Basis.mk hli homogeneous_eq_span_variable_pow, fun i j => ?_⟩
  simp [Basis.mk_apply, hDual]

end ArithmeticCore.MilnorWood2.Cone.DualDerivationBasis2
