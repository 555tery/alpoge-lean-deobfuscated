/- Reading edition
Proves linear independence from dual coordinate identities and uses derivation expansion
to establish involutivity of the coordinate derivations of a scaled embedding.
-/

module
public import P.Vojta.P.PrimeSelectionArithmeticFoundations

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AbcCriteria.Assumptions2
theorem derivation_finset_sum_apply2 {K : Type} [Field K] [CharZero K] {τ : Type} (t : Finset τ) (f : τ → Derivation ℚ K K)
    (x : K) : (∑ k ∈ t, f k) x = ∑ k ∈ t, f k x := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih]

theorem linear_independent_of_dual_derivations {K : Type} [Field K] [CharZero K] {s : ℕ} (T : Fin s → K) (D : Fin s → Derivation ℚ K K)
    (dual : ∀ i j, D i (T j) = if i = j then 1 else 0) : LinearIndependent K D := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have h := congrArg (fun E : Derivation ℚ K K => E (T j)) hg
  simp only [derivation_finset_sum_apply2, Derivation.smul_apply, dual, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Derivation.zero_apply] at h
  exact h

theorem ScaledEmbedding.coordinate_derivations_involutive (expansion : DerivationBasisExpansion) {𝒮 : ProductCompatibility} (X : ScaledEmbedding 𝒮) : X.InvolutiveVerticalDerivations X.D := by
  refine ⟨⟨X.vertical, linear_independent_of_dual_derivations X.T X.D X.dual⟩, fun a b => ?_⟩
  have hDual : LogJacobianBounds.IsDualDerivationFamily X.κ X.D X.T := ⟨fun i x hx => X.vertical i x hx, X.dual⟩
  have hVanish2 : ∀ x ∈ X.κ, ⁅X.D a, X.D b⁆ x = 0 := by
    intro x hx
    rw [Derivation.commutator_apply, X.vertical b x hx, X.vertical a x hx, map_zero, map_zero, sub_zero]
  rw [expansion X.K X.κ X.s X.T X.D X.basis hDual _ hVanish2]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

theorem scaled_embedding_foundations : ScaledEmbeddingConstruction := by
  intro finite_dual_derivations_exist exists_kappa generated expansion 𝒮
  refine ⟨fun y => ?_, fun X => ScaledEmbedding.coordinate_derivations_involutive expansion X⟩
  obtain ⟨κ, hκ⟩ := exists_kappa 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸 𝒮.tendsto
  obtain ⟨K, factorialBoundedForms, totalWidth, ι, κ', s, T, hmem, hfg, hbasis, hrange⟩ := generated 𝒮.𝔸.L κ y
  obtain ⟨D, hRestrict2, hDual⟩ := finite_dual_derivations_exist K κ' s T hbasis
  have hLevelSet : ((κ : Set 𝒮.𝔸.L) ∪ (y : Set 𝒮.𝔸.L)) = {x | 𝒮.𝔸.SmallHeight x} ∪ (y : Set 𝒮.𝔸.L) := by
    ext x
    simp only [Set.mem_union, SetLike.mem_coe, Set.mem_ofPred_eq, hκ]
  refine ⟨{ K := K, field := factorialBoundedForms, charZero := totalWidth, ι := ι, κ := κ'
            mem_iff := fun x => (hmem x).trans (hκ _)
            jet_block_map_eq_top := fun z hz => ?_
            fg := hfg, s := s, T := T, basis := hbasis, D := D, vertical := hRestrict2, dual := hDual }, ?_⟩
  · have hz' : z ∈ ι.fieldRange := by
      rw [hrange]
      exact Subfield.subset_closure (Or.inl ((hκ z).2 hz))
    exact RingHom.mem_fieldRange.1 hz'
  · show ι.fieldRange = _
    rw [hrange, hLevelSet]

end ArithmeticCore.V.AbcCriteria.Assumptions2
