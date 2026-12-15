/- Reading edition
Combines projection reduction, Gram–Schmidt length estimates and unitriangular reduction
to obtain a reduced lattice basis under primal and dual minimum bounds.
-/

import P.NumberFields.A.ArithmeticModelStatementsPart2
import P.NumberFields.I.IntegralBasisHouseBounds

namespace ArithmeticCore.NumberFields
open InnerProductSpace Module Submodule

theorem reduced_basis_of_gram_schmidt : ReducedBasisFromGramSchmidt := by
  intro hKillingScale upper lower _ E _ _ n b ρ ρ' hb hRhoBound hRhoPrimeBound
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨b, rfl, fun j => j.elim0, fun _ i => i.elim0⟩
  obtain ⟨b₁, hb₁, hReducedSpan, hReducedNorm⟩ := hKillingScale E n b hb
  have hSpanEq : span ℝ (Set.range b₁) = span ℝ (Set.range b) := by
    rw [← span_span_of_tower ℤ ℝ (Set.range b₁), hReducedSpan, span_span_of_tower]
  have hGsUpper : ∀ k, ‖gramSchmidt ℝ b₁ k‖ ≤ n * ρ' :=
    upper E n b₁ ρ' hb₁ hReducedNorm fun y hy hy0 hy' => hRhoPrimeBound y (hSpanEq ▸ hy) hy0 (hReducedSpan ▸ hy')
  set Λ := Real.exp (Real.log n * (1 + Real.log n / 2))
  have hLambdaPos : 0 < Λ := Real.exp_pos _
  have h0 := gramSchmidt_def'' ℝ b₁ ⟨0, hn⟩
  rw [Finset.sum_eq_zero fun i hi => absurd (Fin.lt_def.1 (Finset.mem_Iio.1 hi)) (Nat.not_lt_zero _), add_zero] at h0
  have h1 : 1 ≤ ρ * ‖gramSchmidt ℝ b₁ ⟨0, hn⟩‖ := by
    rw [← h0]
    exact hRhoBound _ (hReducedSpan ▸ subset_span ⟨⟨0, hn⟩, rfl⟩) (hb₁.ne_zero _)
  have hρ : 0 < ρ := by
    by_contra h
    nlinarith [norm_nonneg (gramSchmidt ℝ b₁ ⟨0, hn⟩)]
  have hGsLower : ∀ k, 1 / (ρ * Λ) ≤ ‖gramSchmidt ℝ b₁ k‖ := by
    intro k
    have h2 := lower E n b₁ hb₁ hReducedNorm ⟨0, hn⟩ k (Fin.le_def.2 (Nat.zero_le _))
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h2 hρ.le]
  obtain ⟨U, hU, hUProp, hURest⟩ := exists_bounded_unitriangular_basis b₁ (by positivity) hGsUpper hGsLower
  set L := span ℤ (Set.range b₁)
  have hLinIndepInt : LinearIndependent ℤ b₁ := hb₁.restrict_scalars' ℤ
  obtain ⟨ω, hω⟩ := exists_basis_lower_unitriangular L.subtype.toAddMonoidHom Subtype.val_injective
    (Basis.span hLinIndepInt) b₁ hb₁ (by congr 2; funext i; exact (Basis.coe_span_apply hLinIndepInt i).symm) U hU
  have hrows : (fun i => ∑ j, (U i j : ℝ) • b₁ j) = L.subtype ∘ ω := funext fun i => (hω i).symm
  refine ⟨fun i => ∑ j, (U i j : ℝ) • b₁ j, ?_, fun j => ?_, fun c i => ?_⟩
  · rw [hrows, Set.range_comp, ← map_span, ω.span_eq, map_subtype_top, hReducedSpan]
  · calc ‖∑ k, (U j k : ℝ) • b₁ k‖ ≤ n * (n : ℝ) ^ Nat.clog 2 n * (n * ρ') := hUProp j
      _ = (n : ℝ) ^ (Nat.clog 2 n + 2) * ρ' := by ring
  · calc |c i| ≤ n * (n : ℝ) ^ Nat.clog 2 n * ‖∑ k, c k • ∑ j, (U k j : ℝ) • b₁ j‖ / (1 / (ρ * Λ)) := hURest c i
      _ = (n : ℝ) ^ (Nat.clog 2 n + 1) * Λ * ρ * ‖∑ k, c k • ∑ j, (U k j : ℝ) • b₁ j‖ := by
        field_simp
        ring

end ArithmeticCore.NumberFields
