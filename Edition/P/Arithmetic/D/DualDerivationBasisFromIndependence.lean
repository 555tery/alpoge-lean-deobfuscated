/- Reading edition
Under the stated derivation hypothesis, shows that an algebraically independent tuple
matching the derivation dimension is a transcendence basis admitting dual derivations.
-/

module
public import P.Vojta.L.LogJacobianSpecializationFramework
public import P.Arithmetic.T.TranscendenceBasisOverPrimeSubfield

@[expose] public section
namespace ArithmeticCore.Complete2.DualDerivationBasisReduction

private def evalAtLinearMap {K : Type} [Field K] [CharZero K] (y : K) : Derivation ℚ K K →ₗ[K] K where
  toFun d := d y
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem linearIndependent_of_dual {K : Type} [Field K] [CharZero K] {ι : Type} [DecidableEq ι]
    {D : ι → Derivation ℚ K K} {x : ι → K} (hD : ∀ i j, D i (x j) = if i = j then 1 else 0) :
    LinearIndependent K D := by
  rw [linearIndependent_iff']
  intro s g hg i hi
  have h := congrArg (evalAtLinearMap (x i)) hg
  rw [map_sum, map_zero, Finset.sum_eq_single i] at h
  · simpa [evalAtLinearMap, hD] using h
  · intro j _ hji
    simp [evalAtLinearMap, hD, hji]
  · intro h'
    exact absurd hi h'

theorem transcendenceBasis_and_exists_dual_basis {K : Type} [Field K] [CharZero K] {n : ℕ} (b : Module.Basis (Fin n) K (Derivation ℚ K K))
    (hD : ArithmeticCore.V.LogJacobianBounds.DualDerivationsExist2) (τ : Fin n → K) (hτ : AlgebraicIndependent ℚ τ) :
    IsTranscendenceBasis ℚ τ ∧
      ∃ shiftDerivation : Module.Basis (Fin n) K (Derivation ℚ K K), ∀ a c, shiftDerivation c (τ a) = if a = c then 1 else 0 := by
  classical
  have : Module.Finite K (Derivation ℚ K K) := Module.Finite.of_basis b
  have hrank : Module.finrank K (Derivation ℚ K K) = n := by
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  obtain ⟨T, hsub, hT⟩ := exists_isTranscendenceBasis_superset hτ.to_subtype_range
  obtain ⟨D, -, hDSpec⟩ := hD K ⊥ T (↑) ((isTranscendenceBasis_bot_iff _).mpr hT)
  have hDIndep : LinearIndependent K D := linearIndependent_of_dual (x := (↑)) hDSpec
  have hrange : Set.range τ = T := by
    refine hsub.antisymm fun t ht => ?_
    by_contra hnot
    let f : Option (Fin n) → T := fun o => o.elim ⟨t, ht⟩ fun i => ⟨τ i, hsub ⟨i, rfl⟩⟩
    have hf : Function.Injective f := by
      rintro (_ | i) (_ | j) hij <;> simp only [f, Option.elim, Subtype.mk.injEq] at hij
      · rfl
      · exact absurd ⟨j, hij.symm⟩ hnot
      · exact absurd ⟨i, hij⟩ hnot
      · rw [hτ.injective hij]
    have hle := (hDIndep.comp f hf).fintype_card_le_finrank
    rw [hrank, Fintype.card_option, Fintype.card_fin] at hle
    omega
  have hTrBasis : IsTranscendenceBasis ℚ τ := by
    refine ⟨hτ, fun s hs hRangeSub => ?_⟩
    rw [hrange] at hRangeSub ⊢
    simpa using hT.2 s hs (by simpa using hRangeSub)
  obtain ⟨E, -, hE⟩ := hD K ⊥ (Fin n) τ ((isTranscendenceBasis_bot_iff _).mpr hTrBasis)
  refine ⟨hTrBasis, basisOfLinearIndependentOfCardEqFinrank' E (linearIndependent_of_dual hE)
    (by rw [Fintype.card_fin, hrank]), fun a c => ?_⟩
  rw [coe_basisOfLinearIndependentOfCardEqFinrank', hE]
  exact if_congr eq_comm rfl rfl

end ArithmeticCore.Complete2.DualDerivationBasisReduction
