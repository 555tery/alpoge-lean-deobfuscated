/- Reading edition
Constructs a finite extension containing a given field with degree at most the factorial
of its degree, preserving the relevant inertia properties at primes. Uses automorphism
stability of adjoined sets.
-/

module
public import P.AbelianHeights.T.ThetaModelHeightAndDiscriminant

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open IntermediateField Polynomial Module

private lemma inertia_conj_of_fixes {K : IntermediateField ℚ (AlgebraicClosure ℚ)}
    {w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)}
    {γ δ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ} (hδ : ∀ x : K, δ x = x)
    (hγ : AbelianVariety2.IsInertiaAt2 w γ) :
    AbelianVariety2.IsInertiaAt2 w ((δ.trans γ).trans δ.symm) := by
  obtain ⟨p, hp, e, he, hGammaVal⟩ := hγ
  refine ⟨p, hp, e.comp (δ : AlgebraicClosure ℚ →+* AlgebraicClosure ℚ), fun z => ?_,
    fun z hz => ?_⟩
  · simpa [hδ] using he z
  · have h := hGammaVal (δ z) hz
    simpa using h

private lemma aut_fixes_adjoin {K : IntermediateField ℚ (AlgebraicClosure ℚ)}
    (γ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (hγ : ∀ x : K, γ x = x)
    {S : Set (AlgebraicClosure ℚ)} (hS : ∀ x ∈ S, γ x = x) :
    ∀ x ∈ adjoin K S, γ x = x := by
  intro x hx
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => exact hS x hx
  | algebraMap x => exact hγ x
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | inv x _ hx => rw [map_inv₀, hx]
  | mul x y _ _ hx hy => rw [map_mul, hx, hy]

private lemma adjoin_stable_of_maps_into {K : IntermediateField ℚ (AlgebraicClosure ℚ)}
    (γ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (hγ : ∀ x : K, γ x = x)
    {S : Set (AlgebraicClosure ℚ)} (hS : ∀ x ∈ S, γ x ∈ adjoin K S) :
    ∀ x ∈ adjoin K S, γ x ∈ adjoin K S := by
  intro x hx
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => exact hS x hx
  | algebraMap x =>
    rw [show (algebraMap K (AlgebraicClosure ℚ)) x = (x : AlgebraicClosure ℚ) from rfl, hγ x]
    exact IntermediateField.algebraMap_mem _ x
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | inv x _ hx => rw [map_inv₀]; exact inv_mem hx
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

private lemma mul_factorial_le_factorial_mul {a m : ℕ} (ha : 1 ≤ a) (hm : 1 ≤ m) :
    a * m.factorial ≤ (a * m).factorial := by
  induction a, ha using Nat.le_induction with
  | base => simp
  | succ a ha ih =>
    have h1 : m.factorial ≤ (a * m).factorial := Nat.factorial_le (Nat.le_mul_of_pos_left m ha)
    have h2 : (a * m + 1).factorial ≤ ((a + 1) * m).factorial := Nat.factorial_le (by nlinarith)
    have h3 : 2 ≤ a * m + 1 := by nlinarith
    rw [Nat.factorial_succ] at h2
    nlinarith

public theorem exists_closure_factorial_degree : galoisClosureBounded := by
  intro K L _ hKL
  classical
  set Transfer4 : IntermediateField K (AlgebraicClosure ℚ) := extendScalars hKL
  have : FiniteDimensional ℚ Transfer4 := inferInstanceAs (FiniteDimensional ℚ L)
  have : FiniteDimensional K Transfer4 := FiniteDimensional.right ℚ K Transfer4
  have : FiniteDimensional ℚ K := FiniteDimensional.left ℚ K Transfer4
  obtain ⟨α, hα⟩ := Field.exists_primitive_element K Transfer4
  set a : AlgebraicClosure ℚ := (α : AlgebraicClosure ℚ)
  have hLimitEq : a ∈ L := α.2
  have hai : IsIntegral K a := (IsIntegral.of_finite K α).map (IsScalarTower.toAlgHom K Transfer4 _)
  set f := minpoly K a
  have hfα : minpoly K α = f := IntermediateField.minpoly_eq α
  have hfNeZero2 : f ≠ 0 := minpoly.ne_zero hai
  have hsep : f.Separable := (minpoly.irreducible hai).separable
  have hsplit : (f.map (algebraMap K (AlgebraicClosure ℚ))).Splits := IsAlgClosed.splits _
  set E := adjoin K (f.rootSet (AlgebraicClosure ℚ))
  have hAMem2 : a ∈ f.rootSet (AlgebraicClosure ℚ) := mem_rootSet.2 ⟨hfNeZero2, minpoly.aeval K a⟩
  have hAdjoinEq2 : Transfer4 = K⟮a⟯ := by
    have h := congrArg (IntermediateField.map Transfer4.val) hα
    rwa [adjoin_map, Set.image_singleton, ← AlgHom.fieldRange_eq_map, fieldRange_val, eq_comm] at h
  have hm : finrank K Transfer4 = f.natDegree := by
    rw [← finrank_top', ← hα, adjoin.finrank (IsIntegral.of_finite K α), hfα]
  have : FiniteDimensional K E :=
    finiteDimensional_adjoin fun x hx => (isAlgebraic_of_mem_rootSet hx).isIntegral
  have : FiniteDimensional ℚ E := FiniteDimensional.trans ℚ K E
  have hWeightEq11 : finrank K E ≤ f.natDegree.factorial := by
    have : Fact (f.map (algebraMap K (AlgebraicClosure ℚ))).Splits := ⟨hsplit⟩
    have : f.IsSplittingField K E := adjoin_rootSet_isSplittingField hsplit
    rw [(IsSplittingField.algEquiv E f).toLinearEquiv.finrank_eq, ← Gal.card_of_separable hsep,
      ← card_rootSet_eq_natDegree hsep hsplit, ← Nat.card_eq_fintype_card, ← Nat.card_perm]
    exact Nat.card_le_card_of_injective _ (Gal.galActionHom_injective f (AlgebraicClosure ℚ))
  refine ⟨E.restrictScalars ℚ, ?_, inferInstanceAs (FiniteDimensional ℚ E), ?_, ?_, ?_⟩
  · intro x hx
    have hx' : x ∈ Transfer4 := hx
    rw [hAdjoinEq2] at hx'
    exact adjoin_simple_le_iff.2 (subset_adjoin _ _ hAMem2) hx'
  · have h1 : finrank ℚ (E.restrictScalars ℚ) = finrank ℚ K * finrank K E :=
      (Module.finrank_mul_finrank ℚ K E).symm
    have h2 : finrank ℚ L = finrank ℚ K * finrank K Transfer4 := (Module.finrank_mul_finrank ℚ K Transfer4).symm
    have hK : 1 ≤ finrank ℚ K := Module.finrank_pos
    have hOneLeFinrank : 1 ≤ finrank K Transfer4 := Module.finrank_pos
    rw [h1, h2]
    calc finrank ℚ K * finrank K E ≤ finrank ℚ K * (finrank K Transfer4).factorial := by
          rw [hm]; exact Nat.mul_le_mul_left _ hWeightEq11
      _ ≤ _ := mul_factorial_le_factorial_mul hK hOneLeFinrank
  · intro σ hσ x hx
    refine adjoin_stable_of_maps_into σ hσ (fun r hr => subset_adjoin _ _ ?_) x hx
    let restrictHom2 : AlgebraicClosure ℚ →ₐ[K] AlgebraicClosure ℚ :=
      { (σ : AlgebraicClosure ℚ →+* AlgebraicClosure ℚ) with commutes' := fun x => hσ x }
    refine mem_rootSet.2 ⟨hfNeZero2, ?_⟩
    have h := Polynomial.aeval_algHom_apply restrictHom2 r f
    rw [(mem_rootSet.1 hr).2, map_zero] at h
    exact h
  · intro w hw γ hGammaMem2 hMapSupported x hx
    refine aut_fixes_adjoin γ hGammaMem2 (fun r hr => ?_) x hx
    have hr' : minpoly K r = minpoly K a :=
      (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hai) (mem_rootSet.1 hr).2
        (minpoly.monic hai)).symm
    have : IsAlgClosure K (AlgebraicClosure ℚ) :=
      ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) K⟩
    obtain ⟨δ, hδ⟩ := (Normal.minpoly_eq_iff_mem_orbit (F := K) (AlgebraicClosure ℚ)).1 hr'
    set deltaRat2 := δ.restrictScalars ℚ
    have hRestriction6 : ∀ x : K, deltaRat2 x = x := fun x => δ.commutes x
    have hConjFixes2 : ∀ x : K, ((deltaRat2.trans γ).trans deltaRat2.symm) x = x := by
      intro x
      simp only [AlgEquiv.trans_apply, hRestriction6, hGammaMem2]
      exact deltaRat2.symm_apply_eq.2 (hRestriction6 x).symm
    have hfix := hw _ hConjFixes2 (inertia_conj_of_fixes hRestriction6 hMapSupported) a hLimitEq
    simp only [AlgEquiv.trans_apply] at hfix
    have h := (deltaRat2.symm_apply_eq.1 hfix).symm
    rw [← show deltaRat2 a = r from hδ]
    exact h.symm
end ArithmeticCore.AbelianHeights2
