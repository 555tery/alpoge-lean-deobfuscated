/- Reading edition
Uses minimal matchings and approximate ultrametric inequalities on a symmetric distance
matrix to prove the triple form is at least −32r⁴κ.
-/

import P.AdditionalResults.M.MatchingTripleFormEstimates

set_option autoImplicit false

namespace TwoEmbeddingInterpolation.SchemeSetting2
open Finset

variable {r m : ℕ}

theorem add_le_add_of_sum_le_sum_eq_off_pair {f g : Fin r → ℝ} {k l : Fin r} (hkl2 : k ≠ l) (h : ∀ x, x ≠ k → x ≠ l → f x = g x)
    (hle : ∑ x, f x ≤ ∑ x, g x) : f k + f l ≤ g k + g l := by
  have := Fintype.sum_eq_add (f := fun x => g x - f x) k l hkl2 fun x hx => by rw [h x hx.1 hx.2, sub_self]
  rw [sum_sub_distrib] at this
  linarith

theorem pair_sum_le_repairings_of_minimal {τ₀ : Fin r ⊕ Fin r ≃ Fin (m + 3)} {D : Fin (m + 3) → Fin (m + 3) → ℝ}
    (hMinimal21 : ∀ τ : Fin r ⊕ Fin r ≃ Fin (m + 3), matchingWeight τ₀ D ≤ matchingWeight τ D) {k l : Fin r} (hkl2 : k ≠ l) :
    D (τ₀ (.inl k)) (τ₀ (.inr k)) + D (τ₀ (.inl l)) (τ₀ (.inr l)) ≤
        D (τ₀ (.inl k)) (τ₀ (.inr l)) + D (τ₀ (.inl l)) (τ₀ (.inr k)) ∧
      D (τ₀ (.inl k)) (τ₀ (.inr k)) + D (τ₀ (.inl l)) (τ₀ (.inr l)) ≤
        D (τ₀ (.inl k)) (τ₀ (.inl l)) + D (τ₀ (.inr k)) (τ₀ (.inr l)) := by
  constructor
  · have := add_le_add_of_sum_le_sum_eq_off_pair hkl2 (fun x hk hl => by simp [Equiv.swap_apply_of_ne_of_ne, hk, hl])
      (hMinimal21 ((Equiv.swap (.inr k) (.inr l)).trans τ₀))
    simpa [Equiv.swap_apply_of_ne_of_ne] using this
  · have := add_le_add_of_sum_le_sum_eq_off_pair hkl2 (fun x hk hl => by simp [Equiv.swap_apply_of_ne_of_ne, hk, hl])
      (hMinimal21 ((Equiv.swap (.inr k) (.inl l)).trans τ₀))
    simpa [Equiv.swap_apply_of_ne_of_ne, hkl2, hkl2.symm] using this

theorem triple_form_lower_bound (hr : 5 ≤ r) (τ₀ τ : Fin r ⊕ Fin r ≃ Fin (m + 3)) (p : Fin (m + 2) → Fin (m + 3))
    (hi lo : Fin (m + 3) × Fin (m + 3)) (D : Fin (m + 3) → Fin (m + 3) → ℝ) {κ Λ : ℝ} (hκ : 0 ≤ κ)
    (symm : ∀ i j, D i j = D j i) (diag : ∀ i j k, D i i ≤ D j k) (top : ∀ i j, D i j ≤ Λ)
    (exists_valuation_ratio_ge_one : ∀ j, j ≠ 0 → D 0 j = Λ) (hUltra4 : ∀ i j k, D i k ≤ max (D i j) (D j k) + κ)
    (hMinimal21 : ∀ τ : Fin r ⊕ Fin r ≃ Fin (m + 3), matchingWeight τ₀ D ≤ matchingWeight τ D)
    (hPivotMin : ∀ (k : Fin (m + 2)) j, j < k.succ → D k.succ (p k) ≤ D k.succ j)
    (hlo : lo.1 ≠ lo.2) (hhi : hi.1 ≠ 0 ∧ hi.2 ≠ 0) :
    -(32 * r ^ 4 * κ) ≤ pairWeightFunctional τ₀ τ p hi lo D := by
  classical
  have hcard : (Fintype.card (Fin (m + 3) × Fin (m + 3)) : ℝ) * (2 * κ * (4 * r ^ 2)) = 32 * r ^ 4 * κ := by
    rw [Fintype.card_prod, Fintype.card_fin, ← add_self_eq_of_sum_equiv τ]
    push_cast
    ring
  rw [← hcard]
  refine linear_map_lower_bound_of_threshold_bounds _ D (by linarith) (by positivity) (pair_weight_functional_one τ₀ τ p hi lo) top
    (fun t => pair_weight_functional_le_four_mul_sq (by omega) τ₀ τ p hi lo _ (fun _ _ => indicator_nonneg3 _ _) fun _ _ => indicator_le_one _ _) ?_
  rintro t ht ⟨a, b, hab⟩ importedHeightGapProof
  have trans : ∀ {i j k}, D i j ≤ t → D j k ≤ t → D i k ≤ t := fun {i j k} h1 h2 =>
    (importedHeightGapProof i k).resolve_right fun h => by linarith [hUltra4 i j k, max_le h1 h2]
  let s : Setoid (Fin (m + 3)) := ⟨fun i j => D i j ≤ t, fun i => (diag i a b).trans hab, fun h => by rwa [symm], trans⟩
  let S : Quotient s → Finset (Fin (m + 3)) := fun β => univ.filter fun i => Quotient.mk s i = β
  have hS : ∀ β i, i ∈ S β ↔ Quotient.mk s i = β := fun β i => by simp [S]
  have hBounds2 : ∀ {β i j}, i ∈ S β → j ∈ S β → D i j ≤ t := fun {β i j} hi hj =>
    Quotient.exact (s := s) (((hS β i).1 hi).trans ((hS β j).1 hj).symm)
  have hClosed4 : ∀ {β i j}, i ∈ S β → D i j ≤ t → j ∈ S β := fun {β i j} hi h =>
    (hS β j).2 ((Quotient.sound (s := s) h).symm.trans ((hS β i).1 hi))
  have hsum : (fun i j => indicator2 t (D i j)) =
      ∑ β, fun i j => (if i ∈ S β then (1 : ℝ) else 0) * (if j ∈ S β then 1 else 0) := by
    funext i j
    simp only [Finset.sum_apply, hS, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, if_true, indicator2]
    exact if_congr ⟨fun h => (Quotient.sound (s := s) h).symm, fun h => Quotient.exact (s := s) h.symm⟩ rfl rfl
  rw [hsum, map_sum]
  refine sum_nonpos fun β _ => triple_form_indicator_nonpos hr τ₀ τ p hi lo (S β) (fun k l hk hl => ?_)
    (fun k hk j hj hlt => hClosed4 hk ((hPivotMin k j hlt).trans (hBounds2 hk hj))) (fun h0 j hj => ?_) hlo hhi
  · by_contra hkl2
    have key : ∀ u u' v v', u ∈ S β → u' ∉ S β → v ∈ S β → v' ∉ S β → D u v + D u' v' < D u u' + D v v' := by
      intro u u' v v' hu hu' hWitness hv'
      have h1 := (importedHeightGapProof u u').resolve_left fun h => hu' (hClosed4 hu h)
      have h2 := (importedHeightGapProof v v').resolve_left fun h => hv' (hClosed4 hWitness h)
      have h3 := hBounds2 hu hWitness
      have h4 := hUltra4 u' u v'
      have h5 := hUltra4 u v v'
      rw [symm u' u] at h4
      rw [max_eq_right (by linarith)] at h5
      rcases le_total (D u u') (D u v') with h | h
      · rw [max_eq_right h] at h4; linarith
      · rw [max_eq_left h] at h4; linarith
    obtain ⟨e1, e2⟩ := pair_sum_le_repairings_of_minimal hMinimal21 hkl2
    by_cases h1 : τ₀ (.inl k) ∈ S β <;> by_cases h2 : τ₀ (.inl l) ∈ S β
    · linarith [key _ (τ₀ (.inr k)) _ (τ₀ (.inr l)) h1 (by tauto) h2 (by tauto)]
    · linarith [key _ (τ₀ (.inr k)) (τ₀ (.inr l)) _ h1 (by tauto) (by tauto) h2, symm (τ₀ (.inr k)) (τ₀ (.inl l)),
        symm (τ₀ (.inr l)) (τ₀ (.inl l))]
    · linarith [key (τ₀ (.inr k)) _ _ (τ₀ (.inr l)) (by tauto) h1 h2 (by tauto), symm (τ₀ (.inr k)) (τ₀ (.inl l)),
        symm (τ₀ (.inr k)) (τ₀ (.inl k))]
    · linarith [key (τ₀ (.inr k)) _ (τ₀ (.inr l)) _ (by tauto) h1 (by tauto) h2, symm (τ₀ (.inr k)) (τ₀ (.inl k)),
        symm (τ₀ (.inr l)) (τ₀ (.inl l))]
  · by_contra hj0
    linarith [hBounds2 h0 hj, exists_valuation_ratio_ge_one j hj0]

end TwoEmbeddingInterpolation.SchemeSetting2
