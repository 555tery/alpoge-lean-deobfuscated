/- Reading edition
Combines generic relation existence, derivative extraction, and minimal factor extraction
with explicit growth inequalities to establish the effective monic relation statement.
-/

import P.ExplicitBounds.G.GenericCoefficientAndScalingBounds
import P.ExplicitBounds.I.IntegerPolynomialComplexityBounds

section

noncomputable section
namespace ArithBounds.ProjectiveEstimates.WittBounds.BoundedMonicGenerator
open ArithmeticCore ProjectiveEstimates.OrderedLevels

theorem ht_nonneg {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ StatementData.ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem shifted_power_le_growth {a : ℕ} {G : ℕ → ℕ} (hG : AdmissibleGrowth a G) (b : ℕ) : (b + 2) ^ (2 * a + 4) ≤
    G b := by
  refine le_trans ?_ (hG.2 b)
  unfold baseGrowth
  calc (b + 2) ^ (2 * a + 4) ≤ (a + b + 2) ^ (2 * a + 4) := Nat.pow_le_pow_left (by omega) _
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) (by nlinarith)

theorem le_growth_function {a : ℕ} {G : ℕ → ℕ} (hG : AdmissibleGrowth a G) (b : ℕ) : b + 2 ≤ G b :=
  le_trans (Nat.le_self_pow (by omega) _) (shifted_power_le_growth hG b)

theorem prod_add_sum_add_one_le_growth {a : ℕ} {G : ℕ → ℕ} (hG : AdmissibleGrowth a G) {x y u : ℕ} (hx : x ≤ u) (hy : y ≤ u) :
    x * y + x + y + 1 ≤ G u := by
  refine le_trans ?_ (shifted_power_le_growth hG u)
  calc x * y + x + y + 1 = (x + 1) * (y + 1) := by ring
    _ ≤ (u + 2) * (u + 2) := Nat.mul_le_mul (by omega) (by omega)
    _ = (u + 2) ^ 2 := by ring
    _ ≤ (u + 2) ^ (2 * a + 4) := Nat.pow_le_pow_right (by omega) (by omega)

theorem iterate_le_iterate_of_index_le2 {a : ℕ} {G : ℕ → ℕ} (hG : AdmissibleGrowth a G) (g : ℕ) {i j : ℕ} (h : i ≤ j) :
    G^[i] g ≤ G^[j] g := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [Function.iterate_succ_apply']; exact ih.trans
                   ((Nat.le_add_right _ 2).trans (le_growth_function hG _))

theorem parameter_le_growth {a : ℕ} {G : ℕ → ℕ} (hG : AdmissibleGrowth a G) (b : ℕ) : a ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  unfold baseGrowth
  exact le_trans (by omega) (Nat.le_self_pow (by positivity) _)

theorem mul_one_add_le_of_le_mul {u v : ℕ} {A X : ℝ} (hX : 1 ≤ X) (hA : A ≤ v * X) :
    (u : ℝ) * (1 + A) ≤ ((u * v + u + v + 1 : ℕ) : ℝ) * X := by
  push_cast
  have hu : (0 : ℝ) ≤ u := Nat.cast_nonneg u
  have hWitness : (0 : ℝ) ≤ v := Nat.cast_nonneg v
  nlinarith [mul_le_mul_of_nonneg_left hA hu]

end ArithBounds.ProjectiveEstimates.WittBounds.BoundedMonicGenerator

namespace ArithBounds.ProjectiveEstimates.OrderedLevels
open ArithmeticCore ArithmeticCore.V MvPolynomial ArithmeticCore.V.Vojta ProjectiveEstimates.WittBounds
    ProjectiveEstimates.WittBounds.BoundedMonicGenerator
  ProjectiveEstimates.WittBounds.MonicRelationTools _root_.StatementData
open Fintype (card)

theorem effective_monic_relation_of_inputs (relation : WittBounds.GenericRelationFromElimination) (derivative :
    WittBounds.GenericDerivativeExtraction)
    (factor : WittBounds.MinimalFactorExtraction) :
    ForwardStepReduction := by
  intro a G G' hGrowth hquot hRegular hFactorAux g s F K γ ι _ _ _ _ _ _ c e ρ x hι hγ hρ hx hind
  classical
  have hG := hGrowth.1
  have hB : ∀ i, G^[i + 1] g = G (G^[i] g) := fun i => Function.iterate_succ_apply' G i g
  have hIterateProductBound : ∀ i {u v : ℕ}, u ≤ G^[i] g → v ≤ G^[i] g → u * v + u + v + 1 ≤ G^[i + 1] g :=
    fun i _ _ hu hWitness => (hB i).symm ▸ WittBounds.BoundedMonicGenerator.prod_add_sum_add_one_le_growth hG hu hWitness
  have hmono : ∀ {i j : ℕ}, i ≤ j → G^[i] g ≤ G^[j] g :=
      fun h => WittBounds.BoundedMonicGenerator.iterate_le_iterate_of_index_le2 hG g h
  set S := ∑ k, ht (c k) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun k _ => WittBounds.BoundedMonicGenerator.ht_nonneg (c k)
  obtain ⟨P, hPb, hP0, hPx⟩ := relation a G hG hRegular g s F K γ ι c e ρ x hι hρ hx
  obtain ⟨V, μ, hVW, hV1, hμ, hVx, hDerivativeSpec, hxl⟩ :=
      derivative s F K ι (DifferentialSpecialization.RationalExtensions.subst c P) x (x ∘ e) hP0 hind hPx
  have hSubstDegree : (DifferentialSpecialization.RationalExtensions.subst c P).totalDegree ≤ G^[2] g := by
    refine le_trans ?_ hPb.1
    exact WittBounds.MonicRelationTools.total_degree_aeval_le_of_linear2 _ (fun j => by
      rcases j with k | j
      · exact (totalDegree_C _).le.trans zero_le_one
      · exact (totalDegree_X j).le) P
  have hVDegree : V.totalDegree ≤ G^[2] g := (WittBounds.MonicRelationTools.total_degree_le_of_dvd hP0
      hVW).trans hSubstDegree
  have hs : s ≤ card ι := by simpa using Fintype.card_le_of_embedding e
  have hcard : card (ι ⊕ Option (Fin s)) ≤ 2 * a + 1 := by
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_fin]; omega
  have hSubstCoeffHeight : ∀ α, ht ((DifferentialSpecialization.RationalExtensions.subst c P).coeff α) ≤ G (G^[2] g) * (1 + S) := by
    intro α
    rw [WittBounds.MonicRelationTools.subst_eq_specialize_params,
        WittBounds.MonicRelationTools.coeff_specialize_params]
    exact hquot _ F γ c _ ⟨_, 1, DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_coeff_sum_alg_equiv
        (DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_rename hPb Sum.swap) α,
        WittBounds.MonicRelationTools.bounded_one _, by simp,
      by simp⟩
  have hVFactorBound := hFactorAux (G^[2] g) F (ι ⊕ Option (Fin s)) (DifferentialSpecialization.RationalExtensions.subst c P) V _ hcard
      hP0 hSubstDegree hSubstCoeffHeight hVW hV1
  set theta : K := ∑ l, (μ l : K) * x l with hThetaEq7
  have hEvalSubst : ∀ R : MvPolynomial (ι ⊕ Option (Fin s)) F,
      aeval (fun o : Option (Fin s) => o.elim theta (x ∘ e)) (WittBounds.MonicRelationTools.specializeNat μ R) =
          aeval (WittBounds.specializedPoint μ x (x ∘ e)) R := by
    intro R
    rw [WittBounds.MonicRelationTools.specializeNat, ← AlgHom.comp_apply, comp_aeval]
    refine congrArg (fun f => aeval f R) (funext fun i => ?_)
    rcases i with l | (_ | i) <;> simp [WittBounds.specializedPoint, hThetaEq7]
  set V₁ := WittBounds.MonicRelationTools.specializeNat μ V with hV₁
  have hVOneEval : aeval (fun o : Option (Fin s) => o.elim theta (x ∘ e)) V₁ = 0 := by
    rw [hV₁, hEvalSubst]; exact hVx
  have hVOneNeZero : V₁ ≠ 0 := by
    intro h0
    apply hDerivativeSpec
    rw [← hEvalSubst, ← WittBounds.MonicRelationTools.pderiv_none_specialize_nat, ← hV₁, h0, map_zero, map_zero]
  obtain ⟨V₂, hVTwoDeg2, hVTwoRel, hVTwoHeight, hVTwoSpec, hVTwoEval⟩ := factor s F K V₁ theta (x ∘ e) hVOneNeZero hind hVOneEval
  have hVOneTotalDegree : V₁.totalDegree ≤ G^[2] g := (WittBounds.MonicRelationTools.total_degree_specialize_nat_le μ
      V).trans hVDegree
  have hVTwoTotalDegree : V₂.totalDegree ≤ G^[2] g := (WittBounds.MonicRelationTools.total_degree_le_of_dvd hVOneNeZero
      hVTwoDeg2).trans hVOneTotalDegree
  have h2 : 2 ≤ G^[2] g :=
      by rw [hB 1]; exact (Nat.le_add_left 2 _).trans (WittBounds.BoundedMonicGenerator.le_growth_function hG _)
  have hVariableBound : ∀ {τ : Type} (i : τ ⊕ (ι ⊕ Option (Fin s))), Bounded2 (G^[2] g)
      ((Sum.elim (fun k => X (Sum.inl k))
        (Sum.elim (fun l => C (μ l : ℤ)) (fun o => X (Sum.inr o)))) i :
            MvPolynomial (τ ⊕ Option (Fin s)) ℤ) := by
    intro τ i
    rcases i with k | l | o
    · exact DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_mono5
        (by omega) (DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_variable _)
    · refine DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_const_of_nat_abs_le ?_
      simpa using (hμ l).trans (hSubstDegree.trans Nat.lt_two_pow_self.le)
    · exact DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_mono5
        (by omega) (DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_variable _)
  have hSubstBound : ∀ {τ : Type} {m : ℕ} {R : MvPolynomial (τ ⊕ (ι ⊕ Option (Fin s))) ℤ}, Bounded2 m R →
      Bounded2 (m + m * G^[2] g) (WittBounds.MonicRelationTools.specializeNatWithParams μ R) :=
          fun hR => DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_aeval hR _ hVariableBound
  have hVOneHeightAux : ∀ β, ht (V₁.coeff β) ≤ G ((V.totalDegree + 1 + V.support.card) +
      (V.totalDegree + 1 + V.support.card) * G^[2] g) * (1 + ∑ α : V.support, ht (V.coeff α)) := by
    intro β
    have hVOneEq : V₁ = WittBounds.MonicRelationTools.specializeParams2
        (fun α : V.support => V.coeff α)
            (WittBounds.MonicRelationTools.specializeNatWithParams μ
                (WittBounds.MonicRelationTools.polynomialWithCoeffVariables V id)) := by
      rw [WittBounds.MonicRelationTools.specialize_params_specialize_nat,
          WittBounds.MonicRelationTools.specialize_params_generic V id _ (fun _ => rfl)]
    rw [hVOneEq, WittBounds.MonicRelationTools.coeff_specialize_params]
    exact hquot _ F V.support _ _ ⟨_, 1, DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_coeff_sum_alg_equiv
      (DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_rename (hSubstBound
          (WittBounds.MonicRelationTools.bounded_generic V id)) Sum.swap) β,
              WittBounds.MonicRelationTools.bounded_one _, by simp, by simp⟩
  have hOptionCardBound : card (Option (Fin s)) ≤ 2 * a + 1 := by simp; omega
  obtain ⟨d, hd⟩ : ∃ d, V₂.degreeOf none = d := ⟨_, rfl⟩
  rw [hd] at hVTwoSpec hVTwoEval
  obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := Nat.exists_eq_succ_of_ne_zero hVTwoSpec.ne'
  have hQ₂ : (optionEquivLeft F (Fin s) V₂).natDegree = d + 1 :=
      (natDegree_optionEquivLeft F V₂).trans hd
  set c' : γ ⊕ (V.support ⊕ V₂.support) → F :=
      Sum.elim c (Sum.elim (fun α => V.coeff α) (fun β => V₂.coeff β))
    with hc'
  obtain ⟨wOne, hDomain, hWOneBound⟩ : ∃ wOne : MvPolynomial
      ((γ ⊕ (V.support ⊕ V₂.support)) ⊕ (ι ⊕ Option (Fin s))) ℤ,
          WittBounds.MonicRelationTools.specializeParams2 c' wOne = V ∧
          Bounded2 (V.totalDegree + 1 + V.support.card) wOne :=
    ⟨WittBounds.MonicRelationTools.polynomialWithCoeffVariables V
        fun α => Sum.inr (Sum.inl α), WittBounds.MonicRelationTools.specialize_params_generic _ _ _
            fun _ => rfl,
        WittBounds.MonicRelationTools.bounded_generic _ _⟩
  obtain ⟨W₂, hWTwoMap, hWTwoBound⟩ : ∃ W₂ : Polynomial
      (MvPolynomial ((γ ⊕ (V.support ⊕ V₂.support)) ⊕ Fin s) ℤ), W₂.map
          (WittBounds.MonicRelationTools.specializeParams2 c').toRingHom =
        optionEquivLeft F (Fin s) V₂ ∧ UnivariateCoefficientBound (V₂.totalDegree + 1 + V₂.support.card) W₂ :=
    ⟨WittBounds.MonicRelationTools.asPolynomialInNone (WittBounds.MonicRelationTools.polynomialWithCoeffVariables V₂
        fun β => Sum.inr (Sum.inr β)), by
        rw [WittBounds.MonicRelationTools.map_as_univariate_specialize_params, WittBounds.MonicRelationTools.specialize_params_generic
            V₂ (fun β => Sum.inr (Sum.inr β)) c' fun _ => rfl],
      WittBounds.MonicRelationTools.univariate_bound_of_bounded (WittBounds.MonicRelationTools.bounded_generic _
          _)⟩
  have hℓ : WittBounds.MonicRelationTools.specializeParams2 c' (W₂.coeff (d + 1)) = (optionEquivLeft F (Fin
      s) V₂).leadingCoeff := by
    rw [Polynomial.leadingCoeff, hQ₂, ← hWTwoMap, Polynomial.coeff_map]; rfl
  have hMappedCoeffNeZero : WittBounds.MonicRelationTools.specializeParams2 c' (W₂.coeff (d + 1)) ≠ 0 := by
    rw [hℓ, Ne, Polynomial.leadingCoeff_eq_zero, EmbeddingLike.map_eq_zero_iff]
    rintro rfl
    simp at hd
  obtain ⟨auxValue, hMapSpec, hAuxBound⟩ : ∃ auxValue : Polynomial
      (MvPolynomial ((γ ⊕ (V.support ⊕ V₂.support)) ⊕ Fin s) ℤ), auxValue.map
          (WittBounds.MonicRelationTools.specializeParams2 c').toRingHom =
        optionEquivLeft F (Fin s) (WittBounds.MonicRelationTools.specializeNat μ (pderiv (Sum.inr none) V)) ∧
          UnivariateCoefficientBound (2 * (V.totalDegree + 1 + V.support.card) + 2 *
              (V.totalDegree + 1 + V.support.card) * G^[2] g) auxValue :=
    ⟨WittBounds.MonicRelationTools.asPolynomialInNone (WittBounds.MonicRelationTools.specializeNatWithParams μ (pderiv (Sum.inr
        (Sum.inr none)) wOne)),
      by rw [WittBounds.MonicRelationTools.map_as_univariate_specialize_params,
          WittBounds.MonicRelationTools.specialize_params_specialize_nat,
           ← WittBounds.MonicRelationTools.pderiv_specialize_params, hDomain],
      WittBounds.MonicRelationTools.univariate_bound_of_bounded (hSubstBound
          (DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_pderiv hWOneBound _))⟩
  have hA : ∀ l, ∃ polyLift : Polynomial (MvPolynomial ((γ ⊕ (V.support ⊕ V₂.support)) ⊕ Fin s) ℤ),
      polyLift.map (WittBounds.MonicRelationTools.specializeParams2 c').toRingHom =
        optionEquivLeft F (Fin s) (WittBounds.MonicRelationTools.specializeNat μ (-pderiv (Sum.inl l) V)) ∧
          UnivariateCoefficientBound (2 * (V.totalDegree + 1 + V.support.card) + 2 *
              (V.totalDegree + 1 + V.support.card) * G^[2] g) polyLift := fun l =>
    ⟨WittBounds.MonicRelationTools.asPolynomialInNone (WittBounds.MonicRelationTools.specializeNatWithParams μ (-pderiv (Sum.inr
        (Sum.inl l)) wOne)),
      by rw [WittBounds.MonicRelationTools.map_as_univariate_specialize_params,
          WittBounds.MonicRelationTools.specialize_params_specialize_nat,
           map_neg, ← WittBounds.MonicRelationTools.pderiv_specialize_params, hDomain],
      WittBounds.MonicRelationTools.univariate_bound_of_bounded (hSubstBound
          (DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_neg2
              (DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_pderiv hWOneBound _)))⟩
  choose polyLift hFieldMap hPolyBounds2 using hA
  have he := WittBounds.MonicRelationTools.eval_params_vars_eq_comp c' (x ∘ e)
  have hEvalMap : ∀ (q : Polynomial (MvPolynomial ((γ ⊕ (V.support ⊕ V₂.support)) ⊕ Fin s) ℤ)) (y : K),
      evalAtRoot (algebraMap F K ∘ c') (x ∘ e) y q =
        (q.map (WittBounds.MonicRelationTools.specializeParams2 c').toRingHom).eval₂ (aeval (x ∘
            e)).toRingHom y := by
    intro q y
    rw [evalAtRoot, Polynomial.eval₂_map, ← he]
  have hsum : ∀ (q : Polynomial (MvPolynomial ((γ ⊕ (V.support ⊕ V₂.support)) ⊕ Fin s) ℤ)) (y : K)
      (D : ℕ), (q.map (WittBounds.MonicRelationTools.specializeParams2 c').toRingHom).natDegree ≤ D →
        ∑ k ∈ Finset.range (D + 1), evalParamsAndVars (algebraMap F K ∘ c') (x ∘ e) (q.coeff k) * y ^ k
            =
          evalAtRoot (algebraMap F K ∘ c') (x ∘ e) y q := by
    intro q y D hD
    rw [hEvalMap, Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hD)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [he, Polynomial.coeff_map]
    rfl
  have hEvalCoeffNeZero : evalParamsAndVars (algebraMap F K ∘ c') (x ∘ e) (W₂.coeff (d + 1)) ≠ 0 := by
    rw [he]
    exact fun h => hMappedCoeffNeZero (hind (h.trans (map_zero _).symm))
  have hPolyEvalSpec : ∀ (q : Polynomial (MvPolynomial ((γ ⊕ (V.support ⊕ V₂.support)) ⊕ Fin s) ℤ))
      (D : ℕ), (q.map (WittBounds.MonicRelationTools.specializeParams2 c').toRingHom).natDegree ≤ D →
        evalAtRoot (algebraMap F K ∘ c') (x ∘ e)
            (evalParamsAndVars (algebraMap F K ∘ c') (x ∘ e) (W₂.coeff (d + 1)) * theta)
          (WittBounds.MonicRelationTools.scale_transfer_props (W₂.coeff (d + 1)) D q) =
        evalParamsAndVars (algebraMap F K ∘ c') (x ∘ e) (W₂.coeff (d + 1)) ^ D * evalAtRoot
            (algebraMap F K ∘ c')
            (x ∘ e) theta q := by
    intro q D hD
    rw [evalAtRoot, WittBounds.MonicRelationTools.eval_weight_scaling_mul, hsum q theta D hD]
  have hAuxEval : evalAtRoot (algebraMap F K ∘ c') (x ∘ e) theta auxValue =
      aeval (WittBounds.specializedPoint μ x (x ∘ e)) (pderiv (Sum.inr none) V) := by
    rw [hEvalMap, hMapSpec, WittBounds.MonicRelationTools.eval_option_equiv_left_eq_aeval, hEvalSubst]
  have hAv : ∀ l, evalAtRoot (algebraMap F K ∘ c') (x ∘ e) theta (polyLift l) =
      -aeval (WittBounds.specializedPoint μ x (x ∘ e)) (pderiv (Sum.inl l) V) := by
    intro l
    rw [hEvalMap, hFieldMap, WittBounds.MonicRelationTools.eval_option_equiv_left_eq_aeval, hEvalSubst, map_neg]
  have hWTwoEval : evalAtRoot (algebraMap F K ∘ c') (x ∘ e) theta W₂ = 0 := by
    rw [hEvalMap, hWTwoMap, WittBounds.MonicRelationTools.eval_option_equiv_left_eq_aeval]
    exact hVTwoHeight
  have hScaledDegreeLt : (WittBounds.MonicRelationTools.scale_transfer_props (W₂.coeff (d + 1)) d W₂).degree < ↑(d + 1) :=
    Polynomial.degree_le_natDegree.trans_lt
        (by exact_mod_cast Nat.lt_succ_of_le
              (WittBounds.MonicRelationTools.nat_degree_weight_scaling_le _ d W₂))
  have hMonicFormSpec : (Polynomial.X ^ (d + 1) + WittBounds.MonicRelationTools.scale_transfer_props (W₂.coeff (d + 1)) d
      W₂).degree = ↑(d + 1) := by
    rw [Polynomial.degree_add_eq_left_of_degree_lt (by rwa [Polynomial.degree_X_pow]),
        Polynomial.degree_X_pow]
  have hScaledThetaEval : evalAtRoot (algebraMap F K ∘ c') (x ∘ e)
      (evalParamsAndVars (algebraMap F K ∘ c') (x ∘ e) (W₂.coeff (d + 1)) * theta)
      (Polynomial.X ^ (d + 1) + WittBounds.MonicRelationTools.scale_transfer_props (W₂.coeff (d + 1)) d W₂) = 0 := by
    have h1 := hsum W₂ theta (d + 1) (by rw [hWTwoMap, hQ₂])
    rw [hWTwoEval, Finset.sum_range_succ] at h1
    rw [evalAtRoot, Polynomial.eval₂_add, Polynomial.eval₂_X_pow,
        WittBounds.MonicRelationTools.eval_weight_scaling_mul]
    linear_combination (evalParamsAndVars (algebraMap F K ∘ c') (x ∘ e) (W₂.coeff (d + 1))) ^ d * h1
  have hθ : evalParamsAndVars (algebraMap F K ∘ c') x (rename (Sum.map id e) (W₂.coeff (d + 1)) *
      ∑ l, C (μ l : ℤ) * X (Sum.inr l)) =
          evalParamsAndVars (algebraMap F K ∘ c') (x ∘ e) (W₂.coeff (d + 1)) * theta := by
    rw [map_mul, map_sum, hThetaEq7]
    congr 1
    · simp [evalParamsAndVars, eval₂_rename, Sum.elim_comp_map]
    · simp [evalParamsAndVars]
  have hBD : (auxValue.map (WittBounds.MonicRelationTools.specializeParams2 c').toRingHom).natDegree ≤
      2 * (V.totalDegree + 1 + V.support.card) + 2 *
          (V.totalDegree + 1 + V.support.card) * G^[2] g + (V₂.totalDegree + 1 + V₂.support.card) :=
    Polynomial.natDegree_map_le.trans (hAuxBound.1.trans (Nat.le_add_right _ _))
  have hAD : ∀ l, ((polyLift l).map (WittBounds.MonicRelationTools.specializeParams2 c').toRingHom).natDegree ≤
      2 * (V.totalDegree + 1 + V.support.card) + 2 *
          (V.totalDegree + 1 + V.support.card) * G^[2] g + (V₂.totalDegree + 1 + V₂.support.card) :=
    fun l => Polynomial.natDegree_map_le.trans ((hPolyBounds2 l).1.trans (Nat.le_add_right _ _))
  have hg : ∀ {i j u v : ℕ}, i + 1 = j → u ≤ G^[i] g → v ≤ G^[i] g → u * v + u + v + 1 ≤ G^[j] g :=
    fun hij hu hWitness => hij ▸ (hB _).symm ▸ WittBounds.BoundedMonicGenerator.prod_add_sum_add_one_le_growth hG hu hWitness
  have hfin : ∀ {i u : ℕ}, u ≤ G^[i] g → i ≤ 9 → u ≤ G' g :=
      fun hu hi => (hu.trans (hmono hi)).trans (hGrowth.2 g)
  have hVSupportCard : V.support.card ≤ G^[3] g := by
    refine (WittBounds.MonicRelationTools.support_card_le_degree_pow V).trans ?_
    rw [hB 2]
    refine le_trans ?_ (WittBounds.BoundedMonicGenerator.shifted_power_le_growth hG _)
    calc (V.totalDegree + 1) ^ card (ι ⊕ Option (Fin s)) ≤
          (G^[2] g + 2) ^ card (ι ⊕ Option (Fin s)) :=
          Nat.pow_le_pow_left (by omega) _
      _ ≤ (G^[2] g + 2) ^ (2 * a + 4) := Nat.pow_le_pow_right (by omega) (by omega)
  have hVTwoSupportCard : V₂.support.card ≤ G^[3] g := by
    refine (WittBounds.MonicRelationTools.support_card_le_degree_pow V₂).trans ?_
    rw [hB 2]
    refine le_trans ?_ (WittBounds.BoundedMonicGenerator.shifted_power_le_growth hG _)
    calc (V₂.totalDegree + 1) ^ card (Option (Fin s)) ≤ (G^[2] g + 2) ^ card (Option (Fin s)) :=
          Nat.pow_le_pow_left (by omega) _
      _ ≤ (G^[2] g + 2) ^ (2 * a + 4) := Nat.pow_le_pow_right (by omega) (by omega)
  have h23 : G^[2] g ≤ G^[3] g := hmono (by norm_num)
  have hSecondLeFourthIterate : G^[2] g ≤ G^[4] g := hmono (by norm_num)
  have hn₁ : V.totalDegree + 1 + V.support.card ≤ G^[4] g := by
    have := hg (by norm_num : 3 + 1 = 4) (hVDegree.trans h23) hVSupportCard
    omega
  have hn₂ : V₂.totalDegree + 1 + V₂.support.card ≤ G^[4] g := by
    have := hg (by norm_num : 3 + 1 = 4) (hVTwoTotalDegree.trans h23) hVTwoSupportCard
    omega
  set n₁ := V.totalDegree + 1 + V.support.card with hN1_2
  set n₂ := V₂.totalDegree + 1 + V₂.support.card with hN2_2
  have hm₁ : 2 * n₁ + 2 * n₁ * G^[2] g ≤ G^[6] g := by
    have h5 := hg (by norm_num : 4 + 1 = 5) hn₁ hn₁
    have hGrowthStep4 := hg (by norm_num : 5 + 1 = 6) (u := 2 * n₁) (v := G^[2] g) (by omega)
        (hmono (by norm_num))
    omega
  have hD : 2 * n₁ + 2 * n₁ * G^[2] g + n₂ ≤ G^[7] g := by
    have := hg (by norm_num : 6 + 1 = 7) hm₁ (hn₂.trans (hmono (by norm_num)))
    omega
  set D := 2 * n₁ + 2 * n₁ * G^[2] g + n₂ with hDDef
  have hQuadraticLeGNext : D + D + D * D ≤ G' g := hfin (i := 8)
      (by have := hg (by norm_num : 7 + 1 = 8) hD hD; omega)
    (by norm_num)
  have hWTwoCoeffBound : Bounded2 D (W₂.coeff (d + 1)) :=
      DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_mono5
      (by omega) (hWTwoBound.2 (d + 1))
  refine ⟨γ ⊕ (V.support ⊕ V₂.support), inferInstance, c', Sum.inl,
    rename (Sum.map id e) (W₂.coeff (d + 1)) * ∑ l, C (μ l : ℤ) * X (Sum.inr l),
    Polynomial.X ^ (d + 1) + WittBounds.MonicRelationTools.scale_transfer_props (W₂.coeff (d + 1)) d W₂,
    WittBounds.MonicRelationTools.scale_transfer_props (W₂.coeff (d + 1)) (2 * (V.totalDegree + 1 + V.support.card) +
      2 * (V.totalDegree + 1 + V.support.card) * G^[2] g +
      (V₂.totalDegree + 1 + V₂.support.card)) auxValue,
    fun l => WittBounds.MonicRelationTools.scale_transfer_props (W₂.coeff (d + 1))
        (2 * (V.totalDegree + 1 + V.support.card) +
      2 * (V.totalDegree + 1 + V.support.card) * G^[2] g +
      (V₂.totalDegree + 1 + V₂.support.card)) (polyLift l),
    ⟨rfl, ?_, ?_⟩, ?_, ?_, ?_, ?_, Polynomial.monic_X_pow_add hScaledDegreeLt, ?_⟩
  rotate_left 6
  · dsimp only
    rw [hθ]
    refine ⟨hScaledThetaEval, WittBounds.MonicRelationTools.minimal_at_scaled_root c' (x ∘ e) theta _ (d +
        1) _ hMonicFormSpec hMappedCoeffNeZero hVTwoEval,
        ?_, fun l => ?_⟩
    · rw [hPolyEvalSpec auxValue _ hBD, hAuxEval]
      exact mul_ne_zero (pow_ne_zero _ hEvalCoeffNeZero) hDerivativeSpec
    · rw [hPolyEvalSpec auxValue _ hBD, hPolyEvalSpec (polyLift l) _ (hAD l), hAuxEval, hAv l, ← hxl l]
      ring
  · rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
    have h4 := hg (by norm_num : 3 + 1 = 4) hVSupportCard hVTwoSupportCard
    have hGLeFourthIterate : g ≤ G^[4] g := hmono (i := 0) (by norm_num)
    have h5 := hg (by norm_num : 4 + 1 = 5) (hγ.trans hGLeFourthIterate) (v := V.support.card + V₂.support.card)
        (le_trans (by omega) h4)
    exact hfin (i := 5) (le_trans (by omega) h5) (by norm_num)
  · have hX : (1 : ℝ) ≤ 1 + S := by linarith
    have hcast : ∀ {i j : ℕ}, i ≤ j → ((G^[i] g : ℕ) : ℝ) * (1 + S) ≤
        ((G^[j] g : ℕ) : ℝ) * (1 + S) :=
      fun h => mul_le_mul_of_nonneg_right (by exact_mod_cast hmono h) (by linarith)
    have hV4 : ∀ α, ht (V.coeff α) ≤ (G^[4] g : ℝ) * (1 + S) := fun α =>
      (hVFactorBound α).trans ((WittBounds.BoundedMonicGenerator.mul_one_add_le_of_le_mul (u := G (G^[2] g)) (v := G (G^[2] g)) hX
          le_rfl).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hg (by norm_num : 3 + 1 = 4) (hB 2).ge
                                          (hB 2).ge)
          (by linarith)))
    have hVCoeffHeightSum : ∑ α : V.support, ht (V.coeff α) ≤
        ((V.support.card * G^[4] g : ℕ) : ℝ) * (1 + S) := by
      refine (Finset.sum_le_card_nsmul (Finset.univ : Finset V.support) (fun α => ht (V.coeff α)) _
        fun α _ => hV4 α).trans (le_of_eq ?_)
      rw [Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      push_cast
      ring
    have hVOneCoeffHeight : ∀ β, ht (V₁.coeff β) ≤ (G^[7] g : ℝ) * (1 + S) := by
      intro β
      refine (hVOneHeightAux β).trans ((WittBounds.BoundedMonicGenerator.mul_one_add_le_of_le_mul hX hVCoeffHeightSum).trans
          (mul_le_mul_of_nonneg_right ?_ (by linarith)))
      have hu : G (n₁ + n₁ * G^[2] g) ≤ G^[6] g := by
        rw [hB 5]
        refine hG.1 ?_
        have := hg (by norm_num : 4 + 1 = 5) hn₁ hSecondLeFourthIterate
        omega
      have hWitness : V.support.card * G^[4] g ≤ G^[6] g := by
        have := hg (by norm_num : 4 + 1 = 5) (hVSupportCard.trans (hmono (by norm_num))) (le_refl (G^[4] g))
        exact le_trans (by omega) (this.trans (hmono (by norm_num)))
      exact_mod_cast hg (by norm_num : 6 + 1 = 7) hu hWitness
    have hVTwoCoeffHeight : ∀ β, ht (V₂.coeff β) ≤ (G^[8] g : ℝ) * (1 + S) := by
      intro β
      refine (hFactorAux (G^[2] g) F (Option (Fin s)) V₁ V₂ _ hOptionCardBound hVOneNeZero hVOneTotalDegree
          hVOneCoeffHeight hVTwoDeg2 hVTwoRel
          β).trans
        ((WittBounds.BoundedMonicGenerator.mul_one_add_le_of_le_mul (u := G (G^[2] g)) (v := G^[7] g) hX le_rfl).trans
          (mul_le_mul_of_nonneg_right ?_ (by linarith)))
      exact_mod_cast hg (by norm_num : 7 + 1 = 8) ((hB 2).ge.trans (hmono (by norm_num))) le_rfl
    have hScaledIterateLe : ((G^[8] g : ℕ) : ℝ) * (1 + S) ≤ G' g * (1 + S) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (hmono (by norm_num : 8 ≤ 9)).trans (hGrowth.2 g))
          (by linarith)
    intro k
    rcases k with k | α | β
    · have h1 : ht (c k) ≤ S := Finset.single_le_sum (fun k _ => WittBounds.BoundedMonicGenerator.ht_nonneg (c k))
          (Finset.mem_univ k)
      have h2 : 1 ≤ G^[8] g := by
        rw [hB 7]
        exact le_trans (by omega) (WittBounds.BoundedMonicGenerator.le_growth_function hG (G^[7] g))
      have h2' : (1 : ℝ) ≤ G^[8] g := by exact_mod_cast h2
      refine le_trans ?_ hScaledIterateLe
      show ht (c k) ≤ _
      have := mul_le_mul_of_nonneg_right h2' (by linarith : (0 : ℝ) ≤ 1 + S)
      linarith
    · exact (hV4 α).trans ((hcast (by norm_num : 4 ≤ 8)).trans hScaledIterateLe)
    · exact (hVTwoCoeffHeight β).trans hScaledIterateLe
  · have hIndexedBound : ∀ l ∈ (Finset.univ : Finset ι), Bounded2 (G^[2] g + 1)
        (C (μ l : ℤ) * X (Sum.inr l) : MvPolynomial ((γ ⊕ (V.support ⊕ V₂.support)) ⊕ ι) ℤ) :=
            fun l _ =>
      DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_mul (DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_const_of_nat_abs_le
          (by simpa using (hμ l).trans (hSubstDegree.trans Nat.lt_two_pow_self.le)))
          (DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_variable _)
    refine DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_mono5 ?_
        (DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_mul
        (DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_rename (hWTwoBound.2 (d + 1)) (Sum.map id e))
      (DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_sum Finset.univ _ hIndexedBound))
    rw [Finset.card_univ]
    have ha4 : card ι ≤ G^[4] g := hι.trans ((WittBounds.BoundedMonicGenerator.parameter_le_growth hG g).trans (hmono (i := 1)
        (by norm_num)))
    have h5 := hg (by norm_num : 4 + 1 = 5) hSecondLeFourthIterate ha4
    have hGrowthStep4 := hg (by norm_num : 5 + 1 = 6) (v := G^[2] g + 1 + card ι)
        (hn₂.trans (hmono (by norm_num))) (le_trans (by omega) h5)
    exact hfin (i := 6) (le_trans (by omega) hGrowthStep4) (by norm_num)
  · have hDSuccLeIterate : d + 1 ≤ G^[2] g := hd ▸ (degreeOf_le_totalDegree V₂ none).trans hVTwoTotalDegree
    refine WittBounds.MonicRelationTools.univariate_coefficient_bound_mono
        (WittBounds.MonicRelationTools.univariate_bound_X_pow_add
      (WittBounds.MonicRelationTools.univariate_bound_weight_scaling (D := d) hWTwoBound (hWTwoBound.2 (d + 1))) (by omega)) ?_
    have h5 := hg (by norm_num : 4 + 1 = 5) (u := d) (by omega) hn₂
    exact hfin (i := 5) (by omega) (by norm_num)
  · exact WittBounds.MonicRelationTools.univariate_coefficient_bound_mono
      (WittBounds.MonicRelationTools.univariate_bound_weight_scaling
          (WittBounds.MonicRelationTools.univariate_coefficient_bound_mono hAuxBound (by omega)) hWTwoCoeffBound) hQuadraticLeGNext
  · exact fun l => WittBounds.MonicRelationTools.univariate_coefficient_bound_mono
        (WittBounds.MonicRelationTools.univariate_bound_weight_scaling
        (WittBounds.MonicRelationTools.univariate_coefficient_bound_mono (hPolyBounds2 l) (by omega)) hWTwoCoeffBound) hQuadraticLeGNext

end ArithBounds.ProjectiveEstimates.OrderedLevels
