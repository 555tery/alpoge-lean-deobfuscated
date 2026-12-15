/- Reading edition
Constructs integral units in a finite extension that are contracted by a given
automorphism not preserving a valuation subring, and assembles a unit fixed by the
decomposition group and strictly contracted outside it.
-/

import P.Arithmetic.N.NaturalShiftsAvoidingResidues

open KaehlerDifferential

namespace ArithmeticCore.ImportedLogarithmicSpecialAck.DecompositionLogDescent

variable {k E : Type} [Field k] [Field E] [Algebra k E]

variable [CharZero k]

private theorem exists_mem_with_image_not_mem {K : Type} [Field K] [Algebra K E] [FiniteDimensional K E]
    (O : ValuationSubring E) (σ : E ≃ₐ[K] E) (h : ¬ ∀ x, σ x ∈ O ↔ x ∈ O) : ∃ x ∈ O, σ x ∉ O := by
  by_contra hc
  push Not at hc
  apply h
  have hPowBound8 : ∀ n : ℕ, ∀ x ∈ O, (σ ^ n) x ∈ O := by
    intro n
    induction n with
    | zero => intro x hx; simpa using hx
    | succ n ih => intro x hx; rw [pow_succ, AlgEquiv.mul_apply]; exact ih _ (hc x hx)
  intro x
  refine ⟨fun hx => ?_, hc x⟩
  obtain ⟨m, hm⟩ : ∃ m, orderOf σ = m + 1 := Nat.exists_eq_succ_of_ne_zero (orderOf_pos σ).ne'
  have hx' : (σ ^ m) (σ x) = x := by
    rw [← AlgEquiv.mul_apply, ← pow_succ, ← hm, pow_orderOf_eq_one, AlgEquiv.one_apply]
  rw [← hx']
  exact hPowBound8 m _ hx

private theorem exists_unit_contracted_by_aut {K : Type} [Field K] [Algebra K E] [FiniteDimensional K E]
    [Fintype (E ≃ₐ[K] E)] (O : ValuationSubring E) (hk : ∀ a : k, algebraMap k E a ∈ O)
    (σ : E ≃ₐ[K] E) :
    ∃ s : E, O.valuation s = 1 ∧ (∀ ρ : E ≃ₐ[K] E, O.valuation (ρ s) ≤ 1) ∧
      (¬ (∀ x, σ x ∈ O ↔ x ∈ O) → O.valuation (σ s) < 1) := by
  classical
  by_cases h : ∀ x, σ x ∈ O ↔ x ∈ O
  · exact ⟨1, by simp, fun ρ => by simp, fun h' => absurd h h'⟩
  obtain ⟨x, hx, hSigmaEq2⟩ := exists_mem_with_image_not_mem O σ h
  obtain ⟨c, hc⟩ := exists_shift_weighted_dist_le (k := k) O hk (Finset.univ.image fun ρ : E ≃ₐ[K] E => ρ x)
  have hρ : ∀ ρ : E ≃ₐ[K] E, ρ (x - c)⁻¹ = (ρ x - c)⁻¹ := fun ρ => by
    rw [map_inv₀, map_sub, map_natCast]
  have hmem : ∀ ρ : E ≃ₐ[K] E, ρ x ∈ Finset.univ.image fun ρ : E ≃ₐ[K] E => ρ x :=
    fun ρ => Finset.mem_image_of_mem _ (Finset.mem_univ ρ)
  refine ⟨(x - c)⁻¹, ?_, fun ρ => ?_, fun _ => ?_⟩
  · have hx1 := hmem 1
    rw [AlgEquiv.one_apply] at hx1
    rw [map_inv₀, (hc x hx1).1 ((O.valuation_le_one_iff x).2 hx), inv_one]
  · rw [hρ]
    exact (hc _ (hmem ρ)).2.1
  · rw [hρ]
    exact (hc _ (hmem σ)).2.2.2 (lt_of_not_ge fun h' => hSigmaEq2 ((O.valuation_le_one_iff _).1 h'))

theorem exists_stabilizer_fixed_separating_unit {K : Type} [Field K] [Algebra K E] [FiniteDimensional K E] (O : ValuationSubring E)
    (hk : ∀ a : k, algebraMap k E a ∈ O) :
    ∃ θ : E, O.valuation θ = 1 ∧ (∀ σ : E ≃ₐ[K] E, (∀ x, σ x ∈ O ↔ x ∈ O) → σ θ = θ) ∧
      ∀ σ : E ≃ₐ[K] E, ¬ (∀ x, σ x ∈ O ↔ x ∈ O) → O.valuation (σ θ) < 1 := by
  classical
  have := Fintype.ofFinite (E ≃ₐ[K] E)
  choose s hs1 hsle hslt using fun σ : E ≃ₐ[K] E => exists_unit_contracted_by_aut (k := k) O hk σ
  set φ : E := ∏ σ, s σ with hφ
  have hφ1 : O.valuation φ = 1 := by
    rw [hφ, map_prod]
    exact Finset.prod_eq_one fun σ _ => hs1 σ
  have hPhiLe : ∀ ρ : E ≃ₐ[K] E, O.valuation (ρ φ) ≤ 1 := by
    intro ρ
    rw [hφ, map_prod, map_prod]
    exact Finset.prod_le_one fun σ _ => hsle σ ρ
  have hConjugateLt : ∀ τ : E ≃ₐ[K] E, ¬ (∀ x, τ x ∈ O ↔ x ∈ O) → O.valuation (τ φ) < 1 := by
    intro τ hτ
    rw [hφ, map_prod, map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ τ)]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' (Finset.prod_le_one fun σ _ => hsle σ τ)) (hslt τ hτ)
  let D : Subgroup (E ≃ₐ[K] E) :=
    { carrier := {σ | ∀ x, σ x ∈ O ↔ x ∈ O}
      mul_mem' := by
        intro a b ha hb x
        rw [AlgEquiv.mul_apply, ha, hb]
      one_mem' := by
        intro x
        rw [AlgEquiv.one_apply]
      inv_mem' := by
        intro a ha x
        rw [← ha (a⁻¹ x), ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply] }
  have hPhiOMap : φ ∈ O := (O.valuation_le_one_iff φ).1 hφ1.le
  have hPhiNonneg : φ ≠ 0 := fun h0 => by rw [h0, map_zero] at hφ1; exact zero_ne_one hφ1
  have hPhiMem3 : φ⁻¹ ∈ O := (O.valuation_le_one_iff _).1 (by rw [map_inv₀, hφ1, inv_one])
  have hunit : ∀ δ : D, O.valuation ((δ : E ≃ₐ[K] E) φ) = 1 := by
    intro δ
    refine valuation_eq_one_of_mem_of_inv_mem8 ((map_ne_zero _).2 hPhiNonneg) (((δ.2 : ∀ x, _) φ).2 hPhiOMap) ?_
    rw [← map_inv₀]
    exact ((δ.2 : ∀ x, _) _).2 hPhiMem3
  refine ⟨∏ δ : D, (δ : E ≃ₐ[K] E) φ, ?_, fun ε hε => ?_, fun τ hτ => ?_⟩
  · rw [map_prod]
    exact Finset.prod_eq_one fun δ _ => hunit δ
  · rw [map_prod]
    exact Fintype.prod_equiv (Equiv.mulLeft (⟨ε, hε⟩ : D)) _ _ fun δ => rfl
  · rw [map_prod, map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ 1)]
    refine lt_of_le_of_lt (mul_le_of_le_one_right' (Finset.prod_le_one fun δ _ => ?_)) ?_
    · rw [← AlgEquiv.mul_apply]
      exact hPhiLe _
    · simpa using hConjugateLt τ hτ

end ArithmeticCore.ImportedLogarithmicSpecialAck.DecompositionLogDescent
