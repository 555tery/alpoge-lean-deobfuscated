/- Reading edition
Shows algebraic integers have p-adic norm at most one and links invariance of ratios under
realized automorphisms with inertia fixedness away from a given algebraic integer.
-/

import P.Periods.P.PadicEmbeddingEqualityAndInertiaDetection
import P.Periods.P.PadicNormDominationCriterion
import P.Periods.I.IntegralityAndPowerBasisGenerators

open ArithBounds.IsArithmeticSubgroup
namespace Reduction24.PeriodEncodingEnumeration

variable {s n : ℕ} {f : Fin (s + 1) → ℤ} {Z : Finset (CompanionAlgebra f)} {φ : CompanionAlgebra f →+* AlgebraicClosureRat}

theorem mem_of_mem_adjoin_sup {K : AlgebraicIntermediateField2} {z w : AlgebraicClosureRat} (S : Subalgebra ℚ AlgebraicClosureRat) (hK : ∀ a ∈ K,
    a ∈ S) (hz : z ∈ S)
    (hw : w ∈ K ⊔ IntermediateField.adjoin ℚ {z}) : w ∈ S := by
  have alg : S.IsAlgebraic := fun a _ => (AlgebraicClosure.isAlgebraic ℚ).isAlgebraic a
  have le : K ⊔ IntermediateField.adjoin ℚ {z} ≤ alg.toIntermediateField :=
    sup_le (fun a ha => hK a ha) (IntermediateField.adjoin_simple_le_iff.2 hz)
  exact le hw

theorem mem_of_basis_mem {K : AlgebraicIntermediateField2} (β : Module.Basis (Fin n) ℚ K) (S : Subalgebra ℚ AlgebraicClosureRat)
    (hβ : ∀ i, (β i : AlgebraicClosureRat) ∈ S)
    (a : AlgebraicClosureRat) (ha : a ∈ K) : a ∈ S := by
  have e := congrArg K.val (β.sum_repr ⟨a, ha⟩)
  rw [map_sum] at e
  refine (show _ = a from e) ▸ S.sum_mem fun i _ => ?_
  rw [map_rat_smul]
  exact S.smul_mem (hβ i) _

theorem norm_le_one_of_integral2 {p : ℕ} [Fact p.Prime] (ι : AlgebraicClosureRat →+* PadicAlgCl p) {a : AlgebraicClosureRat}
    (ha : IsIntegral ℤ a) : ‖ι a‖ ≤ 1 := by
  have := (Valuation.integer.integers (NormedField.valuation (K := PadicAlgCl p))).mem_of_integral
    ((ha.map ι.toIntAlgHom).tower_top)
  exact_mod_cast (Valuation.mem_integer_iff _ _).1 this

theorem IsGaloisEmbedding2.exists_basis_element_norm_ge (h : IsGaloisEmbedding2 Z φ) {p : ℕ} [Fact p.Prime]
    (ι : AlgebraicClosureRat →+* PadicAlgCl p)
    (γ : RingAut AlgebraicClosureRat) {t : CompanionAlgebra f} (ht : IsIntegral ℤ (φ t)) (hm : 1 ≤ ‖ι (γ (φ t) - φ t)‖) :
    ∃ v, 1 ≤ ‖ι (γ (φ (filteredPowerBasisElement Z v)) - φ (filteredPowerBasisElement Z v))‖ := by
  by_contra! c
  refine absurd hm (not_le.2 ?_)
  clear hm
  have ht' := h.isIntegral_iff_mem_closure.1 ht
  clear ht
  induction ht' using AddSubgroup.closure_induction with
  | mem _ m =>
    obtain ⟨v, rfl⟩ := m
    exact c v
  | zero => simp
  | add a b _ _ u v =>
    rw [map_add, map_add, add_sub_add_comm, map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt u v)
  | neg a _ u => rwa [map_neg, map_neg, ← neg_sub', map_neg, norm_neg]

theorem IsGaloisEmbedding2.ratioCriterion_iff_inertiaFixed (h : IsGaloisEmbedding2 Z φ) {K : AlgebraicIntermediateField2} [NumberField K]
    {β : Module.Basis (Fin n) ℚ K}
    {κ : Fin n → CompanionAlgebra f} (hκ : ∀ i, φ (κ i) = β i) {δ x y : CompanionAlgebra f} (δ₀ : δ ≠ 0)
      (int : IsIntegral ℤ (φ δ)) :
    RatioInvariantOrScaledDivisibility Z κ δ x y ↔ IsInertiaFixedAwayFrom K (φ δ) (φ x / φ y) := by
  have hw : Function.Injective fun v : Fin (s + 1) → Fin (traceDiscriminant f + 1) =>
      (finFunctionFinEquiv v : ℕ) := Fin.val_injective.comp finFunctionFinEquiv.injective
  have key : ∀ (γ : RingAut AlgebraicClosureRat) (r : CompanionAlgebra f), (∀ a, γ (φ a) = φ (quadratic_packing_normal_form r a)) →
      (quadratic_packing_normal_form r x * y = x * quadratic_packing_normal_form r y ↔ γ (φ x / φ y) = φ x / φ y) := by
    intro γ r e
    rw [← h.injective.eq_iff, map_mul, map_mul, ← e, ← e, map_div₀]
    by_cases y₀ : φ y = 0
    · simp [y₀]
    · exact (div_eq_div_iff ((map_ne_zero γ).2 y₀) y₀).symm
  refine ⟨fun H p _ ι γ unit fr => ?_, fun H r hr fix => ?_⟩
  · obtain ⟨r, hr, e⟩ := h.restrict γ.1
    rcases H r hr (fun i => h.injective (by rw [← e, hκ]; exact γ.2 _ (β i).2)) with u | u
    · exact (key γ.1 r e).1 u
    · obtain ⟨_, ⟨v, rfl⟩, -, le⟩ := (h.scaled_div_iff_norm_dominated hw δ₀ int).1 u p ι unit
      have := fr _ (norm_le_one_of_integral2 ι
        (h.isIntegral_iff_mem_closure.2 (AddSubgroup.subset_closure ⟨v, rfl⟩)))
      beta_reduce at le
      rw [map_one, map_one, norm_one, map_sub, ← e] at le
      rw [pow_one] at this
      exact absurd le (not_le.2 this)
  obtain ⟨γ, e⟩ := (h.extend r hr).2
  by_cases ne : γ (φ x / φ y) = φ x / φ y
  · exact .inl ((key γ r e).2 ne)
  refine .inr ((h.scaled_div_iff_norm_dominated hw δ₀ int).2 fun p _ ι unit => ?_)
  let E : RingAut AlgebraicClosureRat → Subalgebra ℚ AlgebraicClosureRat := fun σ =>
    AlgHom.equalizer (σ : AlgebraicClosureRat →+* AlgebraicClosureRat).toRatAlgHom (AlgHom.id ℚ AlgebraicClosureRat)
  have hγ : γ ∈ absoluteFixingGroup2 K := mem_of_basis_mem β (E γ) fun i => show γ (β i : AlgebraicClosureRat) = β i by
    rw [← hκ, e, fix]
  have alg : IsIntegral ℚ (φ x / φ y) := ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic _).isIntegral
  have := IntermediateField.adjoin.finiteDimensional alg
  let L : AlgebraicIntermediateField2 := K ⊔ IntermediateField.adjoin ℚ {φ x / φ y}
  have : NumberField L := NumberField.mk
  obtain ⟨i, hi⟩ := exists_basis_vector_moved_mod_maximal (K := K) (L := L) (ι := ι) le_sup_left
    (fun σ fr _ hz => mem_of_mem_adjoin_sup (E σ.1) σ.2 (H p ι σ unit fr) hz)
    (NumberField.RingOfIntegers.basis L) (γ := ⟨γ, hγ⟩)
    ((le_sup_right : _ ≤ L) (IntermediateField.mem_adjoin_simple_self ℚ _)) ne
  have ratio : φ x / φ y ∈ φ.toRatAlgHom.range := by
    rw [div_eq_mul_inv]
    exact mul_mem ⟨x, rfl⟩ (φ.toRatAlgHom.range.inv_mem_of_algebraic (x := ⟨φ y, y, rfl⟩)
      ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic _))
  obtain ⟨t, ht⟩ := mem_of_mem_adjoin_sup φ.toRatAlgHom.range
    (mem_of_basis_mem β _ fun i => ⟨κ i, hκ i⟩) ratio (NumberField.RingOfIntegers.basis L i : L).2
  replace ht : φ t = _ := ht
  obtain ⟨v, hWitness⟩ := h.exists_basis_element_norm_ge ι γ (t := t)
    (ht ▸ (NumberField.RingOfIntegers.basis L i).isIntegral_coe.map L.val.toRingHom.toIntAlgHom)
      (ht ▸ hi)
  rw [e, ← map_sub] at hWitness
  refine ⟨_, ⟨v, rfl⟩, fun z₀ => ?_, by simpa only [map_one, norm_one] using hWitness⟩
  beta_reduce at z₀
  rw [z₀, map_zero, norm_zero] at hWitness
  exact absurd hWitness (by norm_num)

end Reduction24.PeriodEncodingEnumeration
