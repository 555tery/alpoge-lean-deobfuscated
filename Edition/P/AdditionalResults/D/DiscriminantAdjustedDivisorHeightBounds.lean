/- Reading edition
Uses iterated growth estimates and the discriminant lower bound to absorb presentation
costs when transferring a divisor height inequality to abelian charts.
-/

import P.AdditionalResults.E.EffectiveAbelianBoundTransfers
import P.AdditionalResults.B.BoundedLogFormModelConstruction
import P.AdditionalResults.G.GenericPointsAndReducedDivisorBounds
import P.Vojta.G.GrowthIterationAndJumpClosure

namespace AbelianSetting2

open CategoryTheory AlgebraicGeometry MonObj NumberField Height Module MvPolynomial ArithmeticResults.LogCotangent2
  ArithmeticCore.V.Vojta

namespace DivisorHeightBoundTransfer

theorem comp_self_le_of_iteratedLift {G G' : ℕ → ℕ} (hIndexJ : IteratedLift 1 G G') (g : ℕ) : G (G g) ≤ G' g :=
  hIndexJ.lift.le (i := 2) le_rfl (by norm_num)

theorem shifted_height_bound_of_iteratedLift {G G' : ℕ → ℕ} (hIndexJ : IteratedLift 1 G G') {g d e : ℕ} {h Z L : ℝ} (hh : 0 ≤ h) (hL : 1 ≤ L)
    (hz : ((e : ℝ) - 1 / ((G g : ℕ) + 1 : ℝ)) * h ≤ Z + (growthValue G (G g) d : ℝ) * L) :
    ((e : ℝ) - 1 / (g + 1 : ℝ)) * h ≤ Z + (G' (g + d) : ℝ) * L := by
  have hG := hIndexJ.1
  have hgLe : (g : ℝ) ≤ (G g : ℕ) := by exact_mod_cast (hG.lowerTail g).le
  have hε : 1 / ((G g : ℕ) + 1 : ℝ) ≤ 1 / (g + 1 : ℝ) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have hc : growthValue G (G g) d ≤ G' (g + d) := by
    have h1 : G g ≤ G^[1] (g + d) := hG.1 (by omega)
    have h2 : d ≤ G^[1] (g + d) := (hG.le_growth_iterate 1 (g + d)).trans' (by omega)
    have h3 : G (G g + d) ≤ G^[3] (g + d) := hG.growth_le_step (hG.val_add_le h1 h2)
    exact hIndexJ.lift.le h3 (by norm_num)
  have hc' : (growthValue G (G g) d : ℝ) ≤ G' (g + d) := by exact_mod_cast hc
  calc ((e : ℝ) - 1 / (g + 1 : ℝ)) * h ≤ ((e : ℝ) - 1 / ((G g : ℕ) + 1 : ℝ)) * h :=
        mul_le_mul_of_nonneg_right (by linarith) hh
    _ ≤ Z + (growthValue G (G g) d : ℝ) * L := hz
    _ ≤ Z + (G' (g + d) : ℝ) * L := by gcongr

theorem one_le_one_add_log_abs_discr (F : Type) [Field F] [NumberField F] : 1 ≤ 1 + Real.log |(discr F : ℝ)| := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h
  linarith

end DivisorHeightBoundTransfer

open AbelianHeightBoundTransfer HomogeneousGenericPoints DivisorHeightBoundTransfer BoundedLogFormModels in
theorem divisor_height_bound_of_log_bound : DivisorHeightBoundTransfer := by
  intro hProjModel presentation closed_locus_and_inclusion_properties identity_equations_valuation_condition center_equivariant G G' hIndexJ resize sharp_inequalities_and_all_degrees g K _ θ A r c hc s e hs hsS hNonzero hReductionBound
  obtain ⟨n, ρ, ω, G₁, f, _, _, _, _, _, hρ, span, closed, hΛ, hData4, _, _, hf⟩ :=
    exists_bounded_log_form_model hProjModel presentation closed_locus_and_inclusion_properties resize hc
  have hirr := irreducible_zero_locus_empty closed_locus_and_inclusion_properties hρ hΛ hf
  obtain ⟨ValuedField, _, _, o, ξ, hXiBase, hXiSpan, hadj, hξ⟩ := exists_limit_of_approx (E := Algebraic2) hρ hirr
  have hAeval2 : ∀ (q : MvPolynomial (Fin (r + 1)) K) (m : ℕ), q.IsHomogeneous m →
      (aeval ξ q = 0 ↔ ∀ y : Fin (r + 1) → Algebraic2, IsNonzeroCommonZero ρ y → aeval y q = 0) :=
    fun q m hq => generic_aeval_zero_iff_vanishes hρ hirr hXiBase hξ hq
  have hgen := isGenericPoint_of_homogeneous_vanishing (ω := ω) hρ hΛ hXiBase hXiSpan hadj hAeval2
  have hSelection := exists_coordinates_iff_common_zero hρ hΛ hf
  have hEvalNe12 : aeval ξ s ≠ 0 := by
    obtain ⟨P, y, hy, hsy⟩ := hNonzero
    exact fun h => hsy ((hAeval2 s e hs).1 h y ((hSelection y).1 ⟨P, hy⟩))
  have hLatticeCoordBound : ω.KernelSpanIsRadical ξ s := fun b _ hb => is_radical_sup_span_of_chart_dvd hρ (hξ b hb) hs fun g m hg hgs j => by
    obtain ⟨t, ht⟩ := hReductionBound g m hg (fun P y hy hsy => hgs y ((hSelection y).1 ⟨P, hy⟩) hsy) j
    exact ⟨t, fun y hy hyAux6 => by obtain ⟨P, hP⟩ := (hSelection y).2 hy; exact ht P y hP hyAux6⟩
  have hValuationCondition3 := identity_equations_valuation_condition K r (Fin n) ρ hρ ω G₁ span closed ValuedField o ξ hgen hΛ Unit (fun _ => s) (fun _ => ⟨e, hs⟩)
    ⟨(), hEvalNe12⟩
  have hCenterEquiv := center_equivariant K r (Fin n) ρ hρ ω G₁ span closed ValuedField o ξ hgen hΛ
  obtain ⟨q, m, hq2, hq, hEvalQNe2, h⟩ := sharp_inequalities_and_all_degrees (G g) K θ r (Fin n) ρ hρ ω G₁ span closed hData4 ValuedField o ξ hgen hCenterEquiv s e hs
    (sized_mono (hIndexJ.1.lowerTail g).le hsS) hLatticeCoordBound hValuationCondition3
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
