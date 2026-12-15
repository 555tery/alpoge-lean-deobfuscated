/- Reading edition
Derives basis reduction from Gram–Schmidt estimates, establishes simultaneous
approximation lower bounds for two fractional ideals, and obtains basis change and degree
laws from scalar restriction.
-/

import P.NumberFields.A.ArithmeticModelExistenceInterfaces
import P.NumberFields.F.FractionalIdealLatticeApproximation
import P.NumberFields.F.FractionalIdealApproximationVolume
import P.NumberFields.I.InvertibleIntegralMatrixActions
import P.NumberFields.I.IntegralBasisChangeOperatorLaws
import P.NumberFields.D.DegreeBoundsForPairedScalarRestriction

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
  rw [Finset.sum_eq_zero fun i hi => absurd (Fin.lt_def.1 (Finset.mem_Iio.1 hi))
      (Nat.not_lt_zero _), add_zero] at h0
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
  · calc |c i| ≤ n * (n : ℝ) ^ Nat.clog 2 n * ‖∑ k, c k • ∑ j,
          (U k j : ℝ) • b₁ j‖ / (1 / (ρ * Λ)) := hURest c i
      _ = (n : ℝ) ^ (Nat.clog 2 n + 1) * Λ * ρ * ‖∑ k, c k • ∑ j, (U k j : ℝ) • b₁ j‖ := by
        field_simp
        ring

end ArithmeticCore.NumberFields

section

open scoped NNReal ENNReal nonZeroDivisors Classical
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding MeasureTheory ZSpan Module

namespace ArithmeticCore.NumberFields

variable {F : Type} [Field F] [NumberField F]

theorem ideal_lower_bound_of_not_mem {J : FractionalIdeal (𝓞 F)⁰ F} {x : mixedSpace F} {ε : ℝ}
    (hε : 0 < ε)
    (hD : √|(discr F : ℝ)| ≤ (6 / ε) ^ finrank ℚ F) (hx : x ∉ fractionalIdealApproximationSet J ε) :
        isIdealApproxLowerBound x ε J := by
  intro a ha b hb hab
  by_cases ha0 : a = 0
  · subst ha0
    have hbNeZero : b ≠ 0 := hab.resolve_left (by simp)
    obtain ⟨w, hw⟩ := exists_place_pow_ge_ideal_norm hb hbNeZero
    refine ⟨w, ?_⟩
    simp only [map_zero, mul_zero, add_zero, normAtPlace_apply]
    calc √|(discr F : ℝ)| * ((FractionalIdeal.absNorm J : ℚ) : ℝ) ≤
          (6 / ε) ^ finrank ℚ F * w b ^ finrank ℚ F :=
          mul_le_mul hD hw (by exact_mod_cast FractionalIdeal.absNorm_nonneg J) (by positivity)
      _ = (6 * (w b / ε)) ^ finrank ℚ F := by rw [← mul_pow]; ring_nf
      _ ≤ (6 * max 0 (w b / ε)) ^ finrank ℚ F := by gcongr; exact le_max_right _ _
  · by_contra h
    push Not at h
    exact hx ⟨a, ha, ha0, b, hb, h⟩

theorem common_ideal_approximation : CommonIdealApproximation := by
  intro F _ _ I I' hI hI'
  obtain ⟨ε₁, hε₁, h₁⟩ := approximation_volume_lt_half hI
  obtain ⟨ε₂, hε₂, h₂⟩ := approximation_volume_lt_half hI'
  set s := √|(discr F : ℝ)|
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  set ε := min ε₁ (min ε₂ (6 / (s + 1)))
  have hε : 0 < ε := lt_min hε₁ (lt_min hε₂ (by positivity))
  have hD : s ≤ (6 / ε) ^ finrank ℚ F := by
    have hsSuccLe : s + 1 ≤ 6 / ε := by
      rw [le_div_iff₀ hε]
      calc (s + 1) * ε ≤ (s + 1) * (6 / (s + 1)) := by
            gcongr; exact (min_le_right _ _).trans (min_le_right _ _)
        _ = 6 := by field_simp
    calc s ≤ 6 / ε := by linarith
      _ ≤ (6 / ε) ^ finrank ℚ F := le_self_pow₀ (by linarith) finrank_pos.ne'
  set D := fundamentalDomain (latticeBasis F)
  have hA := h₁ ε hε (min_le_left _ _)
  have hB := h₂ ε hε ((min_le_right _ _).trans (min_le_left _ _))
  have hlt : volume ((fractionalIdealApproximationSet I ε ∪ fractionalIdealApproximationSet I' ε) ∩ D) < volume D := by
    have hle : volume ((fractionalIdealApproximationSet I ε ∪ fractionalIdealApproximationSet I' ε) ∩ D) ≤
        volume (fractionalIdealApproximationSet I ε ∩ D) + volume (fractionalIdealApproximationSet I' ε ∩ D) := by
      rw [Set.union_inter_distrib_right]; exact measure_union_le _ _
    refine hle.trans_lt ?_
    have hVolNeTop : volume D ≠ ⊤ := (fundamentalDomain_isBounded (latticeBasis F)).measure_lt_top.ne
    have hA' : volume (fractionalIdealApproximationSet I ε ∩ D) ≠ ⊤ :=
        ne_top_of_le_ne_top hVolNeTop (measure_mono Set.inter_subset_right)
    have hB' : volume (fractionalIdealApproximationSet I' ε ∩ D) ≠ ⊤ :=
        ne_top_of_le_ne_top hVolNeTop (measure_mono Set.inter_subset_right)
    rw [← ENNReal.toReal_lt_toReal (ENNReal.add_ne_top.2 ⟨hA', hB'⟩) hVolNeTop,
        ENNReal.toReal_add hA' hB']
    rw [← ENNReal.toReal_lt_toReal (by finiteness) hVolNeTop, ENNReal.toReal_mul] at hA hB
    norm_num at hA hB
    linarith
  obtain ⟨x, hxD, hx⟩ : ∃ x ∈ D, x ∉ fractionalIdealApproximationSet I ε ∪ fractionalIdealApproximationSet I' ε := by
    by_contra h
    push Not at h
    exact (lt_irrefl _) (hlt.trans_le (measure_mono fun y hy => ⟨h y hy, hy⟩))
  rw [Set.mem_union, not_or] at hx
  exact ⟨x, ε, hε, ideal_lower_bound_of_not_mem hε hD hx.1,
      ideal_lower_bound_of_not_mem hε hD hx.2⟩

end ArithmeticCore.NumberFields

end

namespace ArithmeticCore.NumberFields

theorem integral_basis_change_laws : IntegralBasisChangeLaws := fun _ _ _ _ _ _ h =>
  ⟨fun ℓ _ _ _ _ t X Y => h.op_rel_le ℓ t X Y, fun ℓ _ _ _ t t' S n hTMul hn =>
      h.integral_basis_change_invariance ℓ t t' S n hTMul hn,
    fun ℓ y hy => h.isStable_nu ℓ y hy⟩

end ArithmeticCore.NumberFields

noncomputable section
namespace ArithmeticCore.NumberFields

theorem degree_theory_of_basis_change : DegreeTheoryFromBasisChange := fun _A d _F _ _ _ω e _B he hInputCond =>
  ⟨PairedScalarRestriction.pairRestrictionDegreeTheory hInputCond.toArithmeticRestrictionOfScalars e d he,
      PairedScalarRestriction.scalar_restriction_degree_bound d hInputCond he⟩

end ArithmeticCore.NumberFields

end
