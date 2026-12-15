/- Reading edition
Combines projective models, homogeneous cuts, and bounded logarithmic form reconstruction
to transfer a polynomial image height estimate to abelian varieties.
-/

import P.AdditionalResults.D.DiscriminantAdjustedDivisorHeightBounds
import P.AdditionalResults.C.CodimensionTwoHeightTransfer

namespace AbelianSetting2

open CategoryTheory AlgebraicGeometry MonObj NumberField Height Module MvPolynomial ArithmeticResults.LogCotangent2
  ArithmeticCore.V.Vojta

open AbelianHeightBoundTransfer HomogeneousGenericPoints CodimensionTwoHeightTransfer DivisorHeightBoundTransfer BoundedLogFormModels in
theorem polynomial_image_bound_of_log_bound : PolynomialImageHeightTransfer := by
  intro hProjModel cut presentation closed_locus_and_inclusion_properties identity_equations_valuation_condition center_equivariant G G' hIndexJ resize sharp_inequalities_and_all_degrees g K _ θ A r c hc n' σ e hn' hσ hLeS
    W hW hMapInvariant hValid3
  obtain ⟨n, ρ, ω, G₁, f, _, _, _, _, _, hρ, span, closed, hΛ, hData4, _, _, hf⟩ :=
    exists_bounded_log_form_model hProjModel presentation closed_locus_and_inclusion_properties resize hc
  have hirr := irreducible_zero_locus_empty closed_locus_and_inclusion_properties hρ hΛ hf
  obtain ⟨ValuedField, _, _, o, ξ, hXiBase, hXiSpan, hadj, hξ⟩ := exists_limit_of_approx (E := Algebraic2) hρ hirr
  have hAeval2 : ∀ (q : MvPolynomial (Fin (r + 1)) K) (m : ℕ), q.IsHomogeneous m →
      (aeval ξ q = 0 ↔ ∀ y : Fin (r + 1) → Algebraic2, IsNonzeroCommonZero ρ y → aeval y q = 0) :=
    fun q m hq => generic_aeval_zero_iff_vanishes hρ hirr hXiBase hξ hq
  have hgen := isGenericPoint_of_homogeneous_vanishing (ω := ω) hρ hΛ hXiBase hXiSpan hadj hAeval2
  have hSelection := exists_coordinates_iff_common_zero hρ hΛ hf
  have hSigmaHalf : Homogeneous2 σ := fun i => ⟨e, hσ i⟩
  have hSigma13 : ∃ i, aeval ξ (σ i) ≠ 0 := by
    by_contra hno
    push_neg at hno
    have hWNondeg : Set.univ ⊆ W := (closed_locus_and_inclusion_properties K A r c).2 _ W isClosed_univ hW fun P _ => by
      obtain ⟨y, hy⟩ := exists_chart_coordinates3 hf P
      exact hMapInvariant P y hy fun i => (hAeval2 (σ i) e (hσ i)).1 (hno i) y ((hSelection y).1 ⟨P, hy⟩)
    obtain ⟨Y', -, -, hY', -⟩ := hValid3 Set.univ hWNondeg isClosed_univ (is_irreducible_univ A)
    exact hY'.2 (Set.subset_univ _)
  have hValuationCondition3 := identity_equations_valuation_condition K r (Fin n) ρ hρ ω G₁ span closed ValuedField o ξ hgen hΛ (Fin n') σ hSigmaHalf hSigma13
  have hBaseLocus : ω.BaseLocusCodimensionAtLeastTwo ValuedField σ := fun L _ _ b x hx hSigmaX =>
    trdeg_adjoin_add_two_le_trdeg (E := Algebraic2) hρ hirr hXiSpan hξ hAeval2 σ hSigmaHalf
      (fun S hS hInvLe hSigmaAux14 => exists_larger_admissible_scale cut closed_locus_and_inclusion_properties hρ hΛ hf σ hW hMapInvariant hValid3 S hS hInvLe hSigmaAux14) L b x hx.2.1 hx.2.2 hSigmaX
  have hCenterEquiv := center_equivariant K r (Fin n) ρ hρ ω G₁ span closed ValuedField o ξ hgen hΛ
  have hcard : Fintype.card (Fin n') ≤ G g := by
    rw [Fintype.card_fin]
    exact hn'.trans (hIndexJ.1.lowerTail g).le
  obtain ⟨q, m, hq2, hq, hEvalQNe2, h⟩ := sharp_inequalities_and_all_degrees (G g) K θ r (Fin n) ρ hρ ω G₁ span closed hData4 ValuedField o ξ hgen hCenterEquiv (Fin n')
    σ e hσ hcard (fun i => sized_mono (hIndexJ.1.lowerTail g).le (hLeS i)) hBaseLocus hValuationCondition3
  refine ⟨q, m, sized_mono (comp_self_le_of_iteratedLift hIndexJ g) hq2, hq, ?_, fun F _ hLeAux3 P z hz => ?_⟩
  · by_contra hno
    push_neg at hno
    exact hEvalQNe2 ((hAeval2 q m hq).2 fun y hy => by obtain ⟨P, hP⟩ := (hSelection y).2 hy; exact hno P y hP)
  letI : Algebra K F := (IntermediateField.inclusion hLeAux3).toRingHom.toAlgebra
  haveI : IsScalarTower K F Algebraic2 := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsAlgClosure F Algebraic2 := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) F⟩
  rcases h F Algebraic2 z (f (.ofMul P)) ((hf P _).2 hz) with ⟨H, hH, hb⟩ | hz'
  · refine .inl ⟨comapAdditiveEquiv f H, ?_, fun b hb' y hy => ?_⟩
    · exact Infinite.of_injective (β := H) (fun h => ⟨(f.symm h.1).toMul, by simp [mem_pulled_back_subgroup_iff, h.2]⟩)
        fun h h' e => Subtype.ext (f.symm.injective (by simpa using congrArg (fun x => Additive.ofMul x.1) e))
    · have hPb := hb _ ((mem_pulled_back_subgroup_iff f H b).1 hb')
      rw [← map_add, ← ofMul_mul] at hPb
      exact (aeval_rep_eq_zero_iff_of_isHomogeneous5 ((hf _ _).2 hy) hq).1 (hPb ())
  · rw [boundaryCount_eq_zero_of_empty_boundary hΛ, mul_zero, add_zero] at hz'
    exact .inr (shifted_height_bound_of_iteratedLift hIndexJ (logHeight_nonneg z) (one_le_one_add_log_abs_discr F) hz')

end AbelianSetting2
