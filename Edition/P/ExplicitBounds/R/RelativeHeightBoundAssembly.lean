/- Reading edition
Derives a relative height conclusion from three supplied ingredients, a generic bound, a
relation statement and a model statement, assembled into a single implication.
-/

import P.ExplicitBounds.S.SpecializationAndRelativeHeightEstimates
import P.ExplicitBounds.I.IntegerPolynomialComplexityBounds

section

noncomputable section
namespace ArithBounds.ProjectiveEstimates.OrderedLevels
open ArithmeticCore ArithmeticCore.V MvPolynomial NumberField _root_.StatementData ArithmeticCore.V.Vojta
  ProjectiveEstimates.WittBounds ProjectiveEstimates.WittBounds.GrowthMonotone
open Fintype (card)

theorem relative_height_bounds_assembly (hLift15 : WittBounds.RegularSystemIndependentLift) (relation :
    WittBounds.BoundedRelationOfPolynomialRoot)
    (model : WittBounds.SpecializationBoundReduction) :
    PointModelFromMonicGenerator := by
  intro hlift hAux hcover a G G' hStep hquot hRegular hgen hinv g s F γ ι Ψ _ _ _ _ _ c e ρ num den x
      hs hι hrho hρ
    het hx0 hnd
  obtain ⟨hGrowth3, hIterateLe⟩ := hStep
  obtain ⟨K, _, _, x', z, hloc, hF, hx, hRegular2, hind⟩ := hLift15 hlift F γ ι s c e ρ x het
  have hRegularAux := WittBounds.GrowthMonotone.is_regular_system_at_of_algebra_map _ c ρ x' hRegular2
  obtain ⟨γ', _, c', j, θ, W, B, A, hEBound, hθ, hW, hB, hA, hMon, hRest⟩ :=
    hgen g s F K γ ι c e ρ x' hι (by omega) hρ hRegularAux hind
  dsimp only at hRest
  obtain ⟨hRestLeft, hRestMiddle, hRestRight, hBA⟩ := hRest
  have hxA : ∀ l, x' l ∈ z.A := fun l => (hx l).1
  have hvx : z.val ∘ x' = x := funext fun l => (hx l).2
  have hValCompEq : z.val ∘ (x' ∘ e) = x ∘ e := funext fun i => (hx _).2
  have hspec : ∀ P : MvPolynomial (γ ⊕ ι) ℤ, evalParamsAndVars (algebraMap F K ∘ c) x' P ∈ z.A ∧
      z.val (evalParamsAndVars (algebraMap F K ∘ c) x' P) = evalParamsAndVars c x P := by
    intro P
    have h := WittBounds.GrowthMonotone.eval_pair_mem_and_val z hF c x' hxA P
    rwa [hvx] at h
  have hEvalRenameEq : ∀ P : MvPolynomial (γ ⊕ ι) ℤ,
      evalParamsAndVars (algebraMap F K ∘ c') x' (rename (Sum.map j id) P) =
          evalParamsAndVars (algebraMap F K ∘ c) x' P := by
    intro P
    rw [WittBounds.GrowthMonotone.eval_pair_rename_left, Function.comp_assoc, hEBound.1]
  have hEvalNeZeroImp : ∀ P : MvPolynomial (γ ⊕ ι) ℤ, evalParamsAndVars c x P ≠ 0 →
      evalParamsAndVars (algebraMap F K ∘ c') x' (rename (Sum.map j id) P) ≠ 0 := by
    intro P hP h0
    rw [hEvalRenameEq] at h0
    apply hP
    rw [← (hspec P).2, h0, WittBounds.GrowthMonotone.val_zero2]
  have hLiftNeZero : ∀ l, x' l ≠ 0 :=
      fun l h0 => hx0 l (by rw [← (hx l).2, h0, WittBounds.GrowthMonotone.val_zero2])
  set g₁ := G g + a + g with hg₁
  have hGrowthAtG := WittBounds.GrowthMonotone.le_growth_function hGrowth3 g
  have hGOneLeIterateTwo : g₁ ≤ G^[2] g := by
    have h := WittBounds.GrowthMonotone.parameter_add_input_add_two_cube_le_growth hGrowth3 (G g)
    have h2 : 2 ≤ a + G g + 2 := by omega
    have h3 : 2 * (a + G g + 2) ≤ (a + G g + 2) ^ 3 := by
      rw [pow_succ, pow_two]
      exact Nat.mul_le_mul_right _ (le_trans h2 (Nat.le_mul_of_pos_right _ (by omega)))
    rw [show G^[2] g = G (G g) from rfl]
    omega
  have hcard : card γ' + card ι + card Ψ ≤ g₁ := by
    have := hEBound.2.1
    omega
  obtain ⟨Φ, _, 𝓜, modelMap, co, sym, hModelUniv, -, hPoint, hModelSpec, huniv⟩ :=
      model hAux hcover a G hGrowth3 hinv g₁ s F K γ' ι Ψ
    c' e x' θ W B A (fun f => rename (Sum.map j id) (num f))
        (fun f => rename (Sum.map j id) (den f)) hs hcard
    (DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_mono5
        (by omega) hθ) (WittBounds.GrowthMonotone.univariate_coefficient_bound_mono (by omega) hW)
            (WittBounds.GrowthMonotone.univariate_coefficient_bound_mono (by omega) hB)
    (fun l => WittBounds.GrowthMonotone.univariate_coefficient_bound_mono (by omega) (hA l)) hMon hind hLiftNeZero
    (fun f => ⟨DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_mono5 (by omega)
        (DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_rename (hnd f).1 _),
      DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_mono5
          (by omega) (DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_rename (hnd f).2.1 _),
              hEvalNeZeroImp _ (hnd f).2.2.1,
          hEvalNeZeroImp _ (hnd f).2.2.2⟩)
    hRestLeft hRestMiddle hRestRight hBA
  set N := G^[4] g₁ with hN
  have hNLeIterateSix : N ≤ G^[6] g := by
    rw [hN, show G^[6] g = G^[4] (G^[2] g) from (Function.iterate_add_apply G 4 2 g)]
    exact WittBounds.GrowthMonotone.iterate_le_iterate_of_le4 hGrowth3 le_rfl hGOneLeIterateTwo
  have hIteratesLeGPrime : ∀ i ≤ 9, G^[i] g ≤ G' g := fun i hi =>
      (WittBounds.GrowthMonotone.iterate_le_iterate_of_le4 hGrowth3 hi le_rfl).trans (hIterateLe g)
  have hGLeN : G g ≤ N := by
    have h := WittBounds.GrowthMonotone.iterate_le_iterate_of_le4 hGrowth3 (i := 1) (j := 4)
        (by norm_num) (show g ≤ g₁ by omega)
    rw [Function.iterate_one] at h
    exact h
  have hIterateSevenLeGPrime : G (G^[6] g) ≤ G' g := by
    rw [← Function.iterate_succ_apply' G 6 g]
    exact hIteratesLeGPrime 7 (by omega)
  have hS : 0 ≤ ∑ k, ht (c k) := Finset.sum_nonneg
      fun k _ => WittBounds.GrowthMonotone.height_nonneg3 (c k)
  have hC : ∑ k, ht (c' k) ≤ (G g : ℝ) * (G g * (1 + ∑ k, ht (c k))) := by
    calc ∑ k, ht (c' k) ≤ ∑ _k : γ', (G g : ℝ) * (1 + ∑ k, ht (c k)) :=
          Finset.sum_le_sum fun k _ => hEBound.2.2 k
      _ = card γ' * ((G g : ℝ) * (1 + ∑ k, ht (c k))) := by simp [Finset.card_univ]
      _ ≤ (G g : ℝ) * (G g * (1 + ∑ k, ht (c k))) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hEBound.2.1) (by positivity)
  by_cases hDlEvalZero : evalParamsAndVars c' (x ∘ e) 𝓜.dl = 0
  · left
    have hsub : DifferentialSpecialization.RationalExtensions.subst c' 𝓜.dl ≠ 0 := by
      intro h0
      apply hPoint.1.ne_zero
      rw [← WittBounds.GrowthMonotone.aeval_subst_eq_eval_pair_algebra_map, h0, map_zero]
    have hAevalSubstZero : aeval (x ∘ e) (DifferentialSpecialization.RationalExtensions.subst c' 𝓜.dl) = 0 := by
      rw [WittBounds.GrowthMonotone.aeval_subst_eq_eval_pair]
      exact hDlEvalZero
    have hrel := relation N s F γ' c' 𝓜.dl (x ∘ e) hModelUniv.2.2.2.1 hsub hAevalSubstZero
    have hM : (N + 1) * (1 + G g * G g) ≤ G' g :=
      (WittBounds.GrowthMonotone.mul_one_add_sq_le_growth hGrowth3 (by omega) (hGLeN.trans hNLeIterateSix)).trans hIterateSevenLeGPrime
    refine WittBounds.GrowthMonotone.bounded_relation_mono2 hrel (hNLeIterateSix.trans (hIteratesLeGPrime 6 (by omega))) ?_
    have := WittBounds.GrowthMonotone.mul_one_sub_pow_le_of_le (Y := 0) hS le_rfl hC hM
    simpa using this
  have hGLeGPrime : G g ≤ G' g := by
    have h := hIteratesLeGPrime 1 (by omega)
    rwa [Function.iterate_one] at h
  by_cases hRelation17 : ∃ h : MvPolynomial (γ ⊕ ι) ℤ, Bounded2 g h ∧ evalParamsAndVars c x h = 0 ∧
      evalParamsAndVars (algebraMap F K ∘ c) x' h ≠ 0
  · left
    obtain ⟨h, hh, hEvalZero22, hh'⟩ := hRelation17
    have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
    obtain ⟨P, hP, hP0, hPRegular⟩ := hRegular g F K γ ι c (Finset.univ.map e) ρ h x'
        (by omega) hρ hh hRegularAux
    rw [WittBounds.GrowthMonotone.aeval_subst_eq_eval_pair_algebra_map c x' h] at hPRegular
    have hrel := WittBounds.GrowthMonotone.bounded_relation_of_specialized_zero relation z hF e c P hP hP0 x' x hx
        (hspec h).1 hh'
      (by rw [(hspec h).2, hEvalZero22]) hPRegular
    have h2 : G g + 1 ≤ G' g := le_trans
        (show G g + 1 ≤ G (G g) by have := WittBounds.GrowthMonotone.le_growth_function hGrowth3 (G g); omega)
      (hIteratesLeGPrime 2 (by omega))
    refine WittBounds.GrowthMonotone.bounded_relation_mono2 hrel hGLeGPrime (mul_le_mul_of_nonneg_right
        (by exact_mod_cast h2)
        (by positivity))
  · right
    push Not at hRelation17
    obtain ⟨hEvalCompMem, hEvalCompVal⟩ := WittBounds.GrowthMonotone.eval_pair_mem_and_val z hF c' (x' ∘ e)
        (fun i => hxA _) 𝓜.dl
    rw [hValCompEq] at hEvalCompVal
    obtain ⟨hThetaEvalMem, hThetaEvalVal⟩ := WittBounds.GrowthMonotone.eval_pair_mem_and_val z hF c' x' hxA θ
    rw [hvx] at hThetaEvalVal
    have hModelMapSpec : ∀ f, modelMap f ∈ z.A ∧
        evalParamsAndVars c' (x ∘ e) 𝓜.dl * z.val (modelMap f) = evalAtRoot c' (x ∘ e)
            (evalParamsAndVars c' x θ) (𝓜.el f) := by
      intro f
      obtain ⟨hCompMem, hCompVal⟩ := WittBounds.GrowthMonotone.eval_univariate_mem_and_val z hF c' (x' ∘ e)
          (fun i => hxA _) hThetaEvalMem (𝓜.el f)
      rw [hValCompEq, hThetaEvalVal] at hCompVal
      have hinv : (evalParamsAndVars (algebraMap F K ∘ c') (x' ∘ e) 𝓜.dl)⁻¹ ∈ z.A :=
        hloc _ hEvalCompMem (by rw [hEvalCompVal]; exact hDlEvalZero)
      have hmem : modelMap f ∈ z.A := by
        have h := hPoint.2.2 f
        have hq : modelMap f = (evalParamsAndVars (algebraMap F K ∘ c') (x' ∘ e) 𝓜.dl)⁻¹ *
            evalAtRoot (algebraMap F K ∘ c') (x' ∘ e) (evalParamsAndVars (algebraMap F K ∘ c')
                x' θ)
                (𝓜.el f) := by
          rw [← h, inv_mul_cancel_left₀ hPoint.1.ne_zero]
        rw [hq]
        exact z.A.mul_mem hinv hCompMem
      refine ⟨hmem, ?_⟩
      rw [← hEvalCompVal, ← WittBounds.GrowthMonotone.mem_and_val_mul z hEvalCompMem hmem, hPoint.2.2 f, hCompVal]
    have hWx : evalAtRoot c' (x ∘ e) (evalParamsAndVars c' x θ) 𝓜.W = 0 := by
      obtain ⟨-, hValEq⟩ := WittBounds.GrowthMonotone.eval_univariate_mem_and_val z hF c' (x' ∘ e)
          (fun i => hxA _) hThetaEvalMem 𝓜.W
      rw [hValCompEq, hThetaEvalVal, hPoint.2.1, WittBounds.GrowthMonotone.val_zero2] at hValEq
      exact hValEq.symm
    refine ⟨γ', Φ, inferInstance, inferInstance, 𝓜, c', j, evalParamsAndVars c' x θ,
        fun f => z.val (modelMap f),
      co, sym, ⟨hEBound.1, hEBound.2.1.trans hGLeGPrime, fun k => (hEBound.2.2 k).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hGLeGPrime) (by positivity))⟩,
      WittBounds.GrowthMonotone.is_standard_mono (hNLeIterateSix.trans (hIteratesLeGPrime 6 (by omega))) hModelUniv,
          ⟨isUnit_iff_ne_zero.mpr hDlEvalZero, hWx, fun f => (hModelMapSpec f).2⟩,
      ?_, ?_, ?_⟩
    · funext l
      simp only [Function.comp_apply]
      rw [show modelMap (co l) = x' l from congrFun hModelSpec l, (hx l).2]
    · intro f
      have hq := WittBounds.GrowthMonotone.quot_of_size_of_bounded_univariate_eval c' x e θ (𝓜.el f) 𝓜.dl
          (DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_mono5 hGLeN hθ)
          (hModelUniv.2.2.2.2.2.1 f)
        hModelUniv.2.2.2.1 hDlEvalZero (hModelMapSpec f).2
      have hQuotientBound := hquot ((N + 1) ^ 2) F (γ' ⊕ ι) (Sum.elim c' x) _ hq
      rw [Fintype.sum_sum_type] at hQuotientBound
      simp only [Sum.elim_inl, Sum.elim_inr] at hQuotientBound
      have hsq : (N + 1) ^ 2 ≤ G N := by
        refine le_trans ?_ (WittBounds.GrowthMonotone.parameter_add_input_add_two_cube_le_growth hGrowth3 N)
        calc (N + 1) ^ 2 ≤ (a + N + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
          _ ≤ (a + N + 2) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
      have hY : G ((N + 1) ^ 2) ≤ G^[8] g := by
        have h := WittBounds.GrowthMonotone.iterate_le_iterate_of_le4 hGrowth3 (i := 2) (j := 2) le_rfl hNLeIterateSix
        rw [← Function.iterate_add_apply] at h
        exact le_trans (hGrowth3.1 hsq) h
      have hGLeIterateEight : G g ≤ G^[8] g := by
        have h := WittBounds.GrowthMonotone.iterate_le_iterate_of_le4 hGrowth3 (i := 1) (j := 8)
            (by norm_num) (le_refl g)
        rwa [Function.iterate_one] at h
      have hIterateNineLeGPrime : G (G^[8] g) ≤ G' g := by
        rw [← Function.iterate_succ_apply' G 8 g]
        exact hIterateLe g
      have hM : G ((N + 1) ^ 2) * (1 + G g * G g) ≤ G' g :=
        (WittBounds.GrowthMonotone.mul_one_add_sq_le_growth hGrowth3 (by omega) hGLeIterateEight).trans hIterateNineLeGPrime
      have hX : 0 ≤ ∑ l, ht (x l) := Finset.sum_nonneg
          fun l _ => WittBounds.GrowthMonotone.height_nonneg3 _
      rw [← add_assoc] at hQuotientBound
      exact hQuotientBound.trans (WittBounds.GrowthMonotone.mul_one_sub_pow_le_of_le hS hX hC hM)
    · intro S _ c'' T Θ v' hVPrime hVPrimeCondition
      obtain ⟨h1, h2, h3⟩ := huniv S c'' T Θ v' hVPrime hVPrimeCondition
      refine ⟨h1, fun f => ?_, fun h hh hEvalZero22 => ?_⟩
      · simpa only [WittBounds.GrowthMonotone.eval_pair_rename_left] using h2 f
      · have h4 := h3 (rename (Sum.map j id) h) (by rw [hEvalRenameEq]; exact hRelation17 h hh hEvalZero22)
        rwa [WittBounds.GrowthMonotone.eval_pair_rename_left] at h4

end ArithBounds.ProjectiveEstimates.OrderedLevels
