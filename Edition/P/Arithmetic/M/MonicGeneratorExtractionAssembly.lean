/- Reading edition
Combines admissible growth monotonicity estimates with generic relation elimination,
derivative extraction, and minimal factor extraction to construct the bounded monic
generator step for relative height bounds.
-/

import P.Arithmetic.G.GenericCoefficientLiftAndScaling

section

noncomputable section
namespace ArithmeticCore.ExtendedVars.PrimeDefects.RelativeHeightBounds.EffectiveMonicGeneratorExists
open ArithmeticCore.V.FourPointHypotheses

theorem ht_nonneg {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ StatementData.ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem add_two_pow_linear_le_growth {a : ℕ} {G : ℕ → ℕ} (hG : IsGrowthFunction a G) (b : ℕ) : (b + 2) ^ (2 * a + 4) ≤
    G b := by
  refine le_trans ?_ (hG.2 b)
  unfold baseGrowth
  calc (b + 2) ^ (2 * a + 4) ≤ (a + b + 2) ^ (2 * a + 4) := Nat.pow_le_pow_left (by omega) _
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) (by nlinarith)

theorem le_growth_of_admissible {a : ℕ} {G : ℕ → ℕ} (hG : IsGrowthFunction a G) (b : ℕ) : b + 2 ≤ G b :=
  le_trans (Nat.le_self_pow (by omega) _) (add_two_pow_linear_le_growth hG b)

theorem tagCoordMap {a : ℕ} {G : ℕ → ℕ} (hG : IsGrowthFunction a G) {x y u : ℕ} (hx : x ≤ u) (hy : y ≤ u) :
    x * y + x + y + 1 ≤ G u := by
  refine le_trans ?_ (add_two_pow_linear_le_growth hG u)
  calc x * y + x + y + 1 = (x + 1) * (y + 1) := by ring
    _ ≤ (u + 2) * (u + 2) := Nat.mul_le_mul (by omega) (by omega)
    _ = (u + 2) ^ 2 := by ring
    _ ≤ (u + 2) ^ (2 * a + 4) := Nat.pow_le_pow_right (by omega) (by omega)

theorem iterate_growth_mono_index {a : ℕ} {G : ℕ → ℕ} (hG : IsGrowthFunction a G) (g : ℕ) {i j : ℕ} (h : i ≤ j) :
    G^[i] g ≤ G^[j] g := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [Function.iterate_succ_apply']; exact ih.trans
                   ((Nat.le_add_right _ 2).trans (le_growth_of_admissible hG _))

theorem parameter_le_growth2 {a : ℕ} {G : ℕ → ℕ} (hG : IsGrowthFunction a G) (b : ℕ) : a ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  unfold baseGrowth
  exact le_trans (by omega) (Nat.le_self_pow (by positivity) _)

theorem mul_one_add_le_of_le_mul2 {u v : ℕ} {A X : ℝ} (hX : 1 ≤ X) (hA : A ≤ v * X) :
    (u : ℝ) * (1 + A) ≤ ((u * v + u + v + 1 : ℕ) : ℝ) * X := by
  push_cast
  have hu : (0 : ℝ) ≤ u := Nat.cast_nonneg u
  have hWitness : (0 : ℝ) ≤ v := Nat.cast_nonneg v
  nlinarith [mul_le_mul_of_nonneg_left hA hu]

end ArithmeticCore.ExtendedVars.PrimeDefects.RelativeHeightBounds.EffectiveMonicGeneratorExists

namespace ArithmeticCore.V.FourPointHypotheses
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.FrameSpecialization ArithmeticCore.V.Vojta.PolynomialBoundProperties
  ArithmeticCore.ExtendedVars.PrimeDefects.RelativeHeightBounds ArithmeticCore.ExtendedVars.PrimeDefects.RelativeHeightBounds.EffectiveMonicGeneratorExists
  ArithmeticCore.ExtendedVars.PrimeDefects.RelativeHeightBounds.MonicRelationTools StatementData
open ArithmeticCore.V.HeightBounds3.SubstMap (subst)
open Fintype (card)

theorem effective_monic_relation2 (relation : LinearFormRelationFromSystemElimination) (derivative : LinearFormDerivativeRecovery)
    (factor : ExistsMinimalRelationDivisor) :
    EffectiveMonicRelation := by
  intro a G G' hGrowth hquot hRegular hFactorAux g s F K γ ι _ _ _ _ _ _ c e ρ x hι hγ hρ hx hind
  classical
  have hG := hGrowth.1
  have hB : ∀ i, G^[i + 1] g = G (G^[i] g) := fun i => Function.iterate_succ_apply' G i g
  have hIterateProductBound : ∀ i {u v : ℕ}, u ≤ G^[i] g → v ≤ G^[i] g → u * v + u + v + 1 ≤ G^[i + 1] g :=
    fun i _ _ hu hWitness => (hB i).symm ▸ tagCoordMap hG hu hWitness
  have hmono : ∀ {i j : ℕ}, i ≤ j → G^[i] g ≤ G^[j] g := fun h => iterate_growth_mono_index hG g h
  set S := ∑ k, ht (c k) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun k _ => ht_nonneg (c k)
  obtain ⟨P, hPb, hP0, hPx⟩ := relation a G hG hRegular g s F K γ ι c e ρ x hι hρ hx
  obtain ⟨V, μ, hVW, hV1, hμ, hVx, hDerivativeCond, hxl⟩ :=
      derivative s F K ι (subst c P) x (x ∘ e) hP0 hind hPx
  have hSubstDegreeLe : (subst c P).totalDegree ≤ G^[2] g := by
    refine le_trans ?_ hPb.1
    exact total_degree_aeval_le_of_degree_le_one7 _ (fun j => by
      rcases j with k | j
      · exact (totalDegree_C _).le.trans zero_le_one
      · exact (totalDegree_X j).le) P
  have hVDegreeLe : V.totalDegree ≤ G^[2] g := (total_degree_le_of_dvd hP0 hVW).trans hSubstDegreeLe
  have hs : s ≤ card ι := by simpa using Fintype.card_le_of_embedding e
  have hcard : card (ι ⊕ Option (Fin s)) ≤ 2 * a + 1 := by
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_fin]; omega
  have hSubstCoeffHeightLe : ∀ α, ht ((subst c P).coeff α) ≤ G (G^[2] g) * (1 + S) := by
    intro α
    rw [subst_eq_specialize_params, coeff_specialize_params]
    exact hquot _ F γ c _ ⟨_, 1, bounded_coeff_sum_alg_equiv7 (bounded_rename20 hPb Sum.swap) α,
        bounded_one _, by simp,
      by simp⟩
  have hVHeightBound := hFactorAux (G^[2] g) F (ι ⊕ Option (Fin s)) (subst c P) V _ hcard hP0 hSubstDegreeLe hSubstCoeffHeightLe hVW hV1
  set theta : K := ∑ l, (μ l : K) * x l with hTheta2
  have hEvalSubst : ∀ R : MvPolynomial (ι ⊕ Option (Fin s)) F,
      aeval (fun o : Option (Fin s) => o.elim theta (x ∘ e)) (specializeNat μ R) =
      aeval (linearFormSpecialization μ x (x ∘ e)) R := by
    intro R
    rw [specializeNat, ← AlgHom.comp_apply, comp_aeval]
    refine congrArg (fun f => aeval f R) (funext fun i => ?_)
    rcases i with l | (_ | i) <;> simp [linearFormSpecialization, hTheta2]
  set V₁ := specializeNat μ V with hV₁
  have hVOneEval : aeval (fun o : Option (Fin s) => o.elim theta (x ∘ e)) V₁ = 0 := by
    rw [hV₁, hEvalSubst]; exact hVx
  have hVOneNeZero : V₁ ≠ 0 := by
    intro h0
    apply hDerivativeCond
    rw [← hEvalSubst, ← pderiv_none_specialize_nat, ← hV₁, h0, map_zero, map_zero]
  obtain ⟨V₂, hVTwoDeg2, hVTwoRel, hVTwoHeight, hVTwoSpec, hVTwoEval⟩ := factor s F K V₁ theta (x ∘ e) hVOneNeZero hind hVOneEval
  have hVOneDegreeLe : V₁.totalDegree ≤ G^[2] g := (total_degree_specialize_nat_le μ V).trans hVDegreeLe
  have hVTwoDegreeLe : V₂.totalDegree ≤ G^[2] g := (total_degree_le_of_dvd hVOneNeZero hVTwoDeg2).trans hVOneDegreeLe
  have h2 : 2 ≤ G^[2] g := by rw [hB 1]; exact (Nat.le_add_left 2 _).trans (le_growth_of_admissible hG _)
  have hVariableBound : ∀ {τ : Type} (i : τ ⊕ (ι ⊕ Option (Fin s))), Bounded2 (G^[2] g)
      ((Sum.elim (fun k => X (Sum.inl k))
          (Sum.elim (fun l => C (μ l : ℤ)) (fun o => X (Sum.inr o)))) i :
        MvPolynomial (τ ⊕ Option (Fin s)) ℤ) := by
    intro τ i
    rcases i with k | l | o
    · exact polynomial_bound_mono (by omega) (bounded_X _)
    · refine bounded_c_of_nat_abs_le2 ?_
      simpa using (hμ l).trans (hSubstDegreeLe.trans Nat.lt_two_pow_self.le)
    · exact polynomial_bound_mono (by omega) (bounded_X _)
  have hSubstBound : ∀ {τ : Type} {m : ℕ} {R : MvPolynomial (τ ⊕ (ι ⊕ Option (Fin s))) ℤ}, Bounded2 m R →
      Bounded2 (m + m * G^[2] g) (specializeMiddleNat μ R) := fun hR => bounded_aeval hR _ hVariableBound
  have hVOneHeightAux : ∀ β, ht (V₁.coeff β) ≤ G ((V.totalDegree + 1 + V.support.card) +
      (V.totalDegree + 1 + V.support.card) * G^[2] g) * (1 + ∑ α : V.support, ht (V.coeff α)) := by
    intro β
    have hVOneExpansion : V₁ = specializeParams2 (fun α : V.support => V.coeff α) (specializeMiddleNat μ (generic2 V id)) := by
      rw [specialize_params_specialize_middle_nat, specialize_params_generic V id _ (fun _ => rfl)]
    rw [hVOneExpansion, coeff_specialize_params]
    exact hquot _ F V.support _ _ ⟨_, 1, bounded_coeff_sum_alg_equiv7
      (bounded_rename20 (hSubstBound (bounded_generic V id)) Sum.swap) β, bounded_one _, by simp, by simp⟩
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
      specializeParams2 c' wOne = V ∧ Bounded2 (V.totalDegree + 1 + V.support.card) wOne :=
    ⟨generic2 V fun α => Sum.inr (Sum.inl α), specialize_params_generic _ _ _ fun _ => rfl,
        bounded_generic _ _⟩
  obtain ⟨W₂, hWTwoSpec, hWTwoBound⟩ : ∃ W₂ : Polynomial
      (MvPolynomial ((γ ⊕ (V.support ⊕ V₂.support)) ⊕ Fin s) ℤ),
      W₂.map (specializeParams2 c').toRingHom = optionEquivLeft F (Fin s) V₂ ∧
        UnivariateCoefficientBound (V₂.totalDegree + 1 + V₂.support.card) W₂ :=
    ⟨toUnivariate3 (generic2 V₂ fun β => Sum.inr (Sum.inr β)), by
        rw [map_specialize_params_to_univariate, specialize_params_generic V₂ (fun β => Sum.inr (Sum.inr β)) c' fun _ => rfl],
      univariate_coefficient_bound_to_univariate (bounded_generic _ _)⟩
  have hℓ : specializeParams2 c' (W₂.coeff (d + 1)) = (optionEquivLeft F (Fin s) V₂).leadingCoeff := by
    rw [Polynomial.leadingCoeff, hQ₂, ← hWTwoSpec, Polynomial.coeff_map]; rfl
  have hMappedLeadCoeffNe : specializeParams2 c' (W₂.coeff (d + 1)) ≠ 0 := by
    rw [hℓ, Ne, Polynomial.leadingCoeff_eq_zero, EmbeddingLike.map_eq_zero_iff]
    rintro rfl
    simp at hd
  obtain ⟨auxValue, hMapSpec, hAuxBound⟩ : ∃ auxValue : Polynomial
      (MvPolynomial ((γ ⊕ (V.support ⊕ V₂.support)) ⊕ Fin s) ℤ),
      auxValue.map (specializeParams2 c').toRingHom =
          optionEquivLeft F (Fin s) (specializeNat μ (pderiv (Sum.inr none) V)) ∧
        UnivariateCoefficientBound (2 * (V.totalDegree + 1 + V.support.card) +
          2 * (V.totalDegree + 1 + V.support.card) * G^[2] g) auxValue :=
    ⟨toUnivariate3 (specializeMiddleNat μ (pderiv (Sum.inr (Sum.inr none)) wOne)),
      by rw [map_specialize_params_to_univariate, specialize_params_specialize_middle_nat, ← pderiv_specialize_params, hDomain],
      univariate_coefficient_bound_to_univariate (hSubstBound (bounded_pderiv hWOneBound _))⟩
  have hA : ∀ l, ∃ liftPoly5 : Polynomial (MvPolynomial ((γ ⊕ (V.support ⊕ V₂.support)) ⊕ Fin s) ℤ),
      liftPoly5.map (specializeParams2 c').toRingHom =
          optionEquivLeft F (Fin s) (specializeNat μ (-pderiv (Sum.inl l) V)) ∧
        UnivariateCoefficientBound (2 * (V.totalDegree + 1 + V.support.card) +
          2 * (V.totalDegree + 1 + V.support.card) * G^[2] g) liftPoly5 := fun l =>
    ⟨toUnivariate3 (specializeMiddleNat μ (-pderiv (Sum.inr (Sum.inl l)) wOne)),
      by rw [map_specialize_params_to_univariate, specialize_params_specialize_middle_nat, map_neg, ← pderiv_specialize_params, hDomain],
      univariate_coefficient_bound_to_univariate (hSubstBound (bounded_neg2 (bounded_pderiv hWOneBound _)))⟩
  choose liftPoly5 hFieldMap hAStep using hA
  have he := eval_params_vars_eq_aeval_comp_specialize c' (x ∘ e)
  have hEvalMap : ∀ (q : Polynomial (MvPolynomial ((γ ⊕ (V.support ⊕ V₂.support)) ⊕ Fin s) ℤ)) (y : K),
      evalCoeffPoly (algebraMap F K ∘ c') (x ∘ e) y q =
        (q.map (specializeParams2 c').toRingHom).eval₂ (aeval (x ∘ e)).toRingHom y := by
    intro q y
    rw [evalCoeffPoly, Polynomial.eval₂_map, ← he]
  have hsum : ∀ (q : Polynomial (MvPolynomial ((γ ⊕ (V.support ⊕ V₂.support)) ⊕ Fin s) ℤ)) (y : K)
      (D : ℕ),
      (q.map (specializeParams2 c').toRingHom).natDegree ≤ D →
        ∑ k ∈ Finset.range (D + 1), evalParamsVars (algebraMap F K ∘ c') (x ∘ e) (q.coeff k) * y ^ k =
          evalCoeffPoly (algebraMap F K ∘ c') (x ∘ e) y q := by
    intro q y D hD
    rw [hEvalMap, Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hD)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [he, Polynomial.coeff_map]
    rfl
  have hEvalLeadCoeffNe : evalParamsVars (algebraMap F K ∘ c') (x ∘ e) (W₂.coeff (d + 1)) ≠ 0 := by
    rw [he]
    exact fun h => hMappedLeadCoeffNe (hind (h.trans (map_zero _).symm))
  have hPolyEvalSpec : ∀ (q : Polynomial (MvPolynomial ((γ ⊕ (V.support ⊕ V₂.support)) ⊕ Fin s) ℤ))
      (D : ℕ),
      (q.map (specializeParams2 c').toRingHom).natDegree ≤ D →
        evalCoeffPoly (algebraMap F K ∘ c') (x ∘ e)
            (evalParamsVars (algebraMap F K ∘ c') (x ∘ e) (W₂.coeff (d + 1)) * theta)
          (scale_transfer_props (W₂.coeff (d + 1)) D q) =
        evalParamsVars (algebraMap F K ∘ c') (x ∘ e) (W₂.coeff (d + 1)) ^ D * evalCoeffPoly (algebraMap F K ∘ c')
            (x ∘ e) theta q := by
    intro q D hD
    rw [evalCoeffPoly, eval2_scaled_polynomial_mul, hsum q theta D hD]
  have hMatVec : evalCoeffPoly (algebraMap F K ∘ c') (x ∘ e) theta auxValue =
      aeval (linearFormSpecialization μ x (x ∘ e)) (pderiv (Sum.inr none) V) := by
    rw [hEvalMap, hMapSpec, eval2_option_equiv_left_eq_aeval6, hEvalSubst]
  have hAv : ∀ l, evalCoeffPoly (algebraMap F K ∘ c') (x ∘ e) theta (liftPoly5 l) =
      -aeval (linearFormSpecialization μ x (x ∘ e)) (pderiv (Sum.inl l) V) := by
    intro l
    rw [hEvalMap, hFieldMap, eval2_option_equiv_left_eq_aeval6, hEvalSubst, map_neg]
  have hWTwoEvalZero : evalCoeffPoly (algebraMap F K ∘ c') (x ∘ e) theta W₂ = 0 := by
    rw [hEvalMap, hWTwoSpec, eval2_option_equiv_left_eq_aeval6]
    exact hVTwoHeight
  have hRemainderDegreeLt : (scale_transfer_props (W₂.coeff (d + 1)) d W₂).degree < ↑(d + 1) :=
    Polynomial.degree_le_natDegree.trans_lt
        (by exact_mod_cast Nat.lt_succ_of_le (nat_degree_scaled_polynomial_le _ d W₂))
  have hMonicSumDegree : (Polynomial.X ^ (d + 1) + scale_transfer_props (W₂.coeff (d + 1)) d W₂).degree = ↑(d + 1) := by
    rw [Polynomial.degree_add_eq_left_of_degree_lt (by rwa [Polynomial.degree_X_pow]),
        Polynomial.degree_X_pow]
  have hScaledThetaEval : evalCoeffPoly (algebraMap F K ∘ c') (x ∘ e)
      (evalParamsVars (algebraMap F K ∘ c') (x ∘ e) (W₂.coeff (d + 1)) * theta)
      (Polynomial.X ^ (d + 1) + scale_transfer_props (W₂.coeff (d + 1)) d W₂) = 0 := by
    have h1 := hsum W₂ theta (d + 1) (by rw [hWTwoSpec, hQ₂])
    rw [hWTwoEvalZero, Finset.sum_range_succ] at h1
    rw [evalCoeffPoly, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, eval2_scaled_polynomial_mul]
    linear_combination (evalParamsVars (algebraMap F K ∘ c') (x ∘ e) (W₂.coeff (d + 1))) ^ d * h1
  have hθ : evalParamsVars (algebraMap F K ∘ c') x (rename (Sum.map id e) (W₂.coeff (d + 1)) *
      ∑ l, C (μ l : ℤ) * X (Sum.inr l)) =
          evalParamsVars (algebraMap F K ∘ c') (x ∘ e) (W₂.coeff (d + 1)) * theta := by
    rw [map_mul, map_sum, hTheta2]
    congr 1
    · simp [evalParamsVars, eval₂_rename, Sum.elim_comp_map]
    · simp [evalParamsVars]
  have hBD : (auxValue.map (specializeParams2 c').toRingHom).natDegree ≤
      2 * (V.totalDegree + 1 + V.support.card) +
      2 * (V.totalDegree + 1 + V.support.card) * G^[2] g + (V₂.totalDegree + 1 + V₂.support.card) :=
    Polynomial.natDegree_map_le.trans (hAuxBound.1.trans (Nat.le_add_right _ _))
  have hAD : ∀ l, ((liftPoly5 l).map (specializeParams2 c').toRingHom).natDegree ≤
      2 * (V.totalDegree + 1 + V.support.card) +
      2 * (V.totalDegree + 1 + V.support.card) * G^[2] g + (V₂.totalDegree + 1 + V₂.support.card) :=
    fun l => Polynomial.natDegree_map_le.trans ((hAStep l).1.trans (Nat.le_add_right _ _))
  have hg : ∀ {i j u v : ℕ}, i + 1 = j → u ≤ G^[i] g → v ≤ G^[i] g → u * v + u + v + 1 ≤ G^[j] g :=
    fun hij hu hWitness => hij ▸ (hB _).symm ▸ tagCoordMap hG hu hWitness
  have hfin : ∀ {i u : ℕ}, u ≤ G^[i] g → i ≤ 9 → u ≤ G' g :=
      fun hu hi => (hu.trans (hmono hi)).trans (hGrowth.2 g)
  have hVSupportCardLe : V.support.card ≤ G^[3] g := by
    refine (card_support_le_total_degree_add_one_pow V).trans ?_
    rw [hB 2]
    refine le_trans ?_ (add_two_pow_linear_le_growth hG _)
    calc (V.totalDegree + 1) ^ card (ι ⊕ Option (Fin s)) ≤
          (G^[2] g + 2) ^ card (ι ⊕ Option (Fin s)) :=
          Nat.pow_le_pow_left (by omega) _
      _ ≤ (G^[2] g + 2) ^ (2 * a + 4) := Nat.pow_le_pow_right (by omega) (by omega)
  have hVTwoSupportCardLe : V₂.support.card ≤ G^[3] g := by
    refine (card_support_le_total_degree_add_one_pow V₂).trans ?_
    rw [hB 2]
    refine le_trans ?_ (add_two_pow_linear_le_growth hG _)
    calc (V₂.totalDegree + 1) ^ card (Option (Fin s)) ≤ (G^[2] g + 2) ^ card (Option (Fin s)) :=
          Nat.pow_le_pow_left (by omega) _
      _ ≤ (G^[2] g + 2) ^ (2 * a + 4) := Nat.pow_le_pow_right (by omega) (by omega)
  have h23 : G^[2] g ≤ G^[3] g := hmono (by norm_num)
  have hSecondLeFourthIterate : G^[2] g ≤ G^[4] g := hmono (by norm_num)
  have hn₁ : V.totalDegree + 1 + V.support.card ≤ G^[4] g := by
    have := hg (by norm_num : 3 + 1 = 4) (hVDegreeLe.trans h23) hVSupportCardLe
    omega
  have hn₂ : V₂.totalDegree + 1 + V₂.support.card ≤ G^[4] g := by
    have := hg (by norm_num : 3 + 1 = 4) (hVTwoDegreeLe.trans h23) hVTwoSupportCardLe
    omega
  set n₁ := V.totalDegree + 1 + V.support.card with hN1_2
  set n₂ := V₂.totalDegree + 1 + V₂.support.card with hN2_2
  have hm₁ : 2 * n₁ + 2 * n₁ * G^[2] g ≤ G^[6] g := by
    have h5 := hg (by norm_num : 4 + 1 = 5) hn₁ hn₁
    have h6 := hg (by norm_num : 5 + 1 = 6) (u := 2 * n₁) (v := G^[2] g) (by omega)
        (hmono (by norm_num))
    omega
  have hD : 2 * n₁ + 2 * n₁ * G^[2] g + n₂ ≤ G^[7] g := by
    have := hg (by norm_num : 6 + 1 = 7) hm₁ (hn₂.trans (hmono (by norm_num)))
    omega
  set D := 2 * n₁ + 2 * n₁ * G^[2] g + n₂ with hDDef
  have hQuadraticLeGNext : D + D + D * D ≤ G' g := hfin (i := 8)
      (by have := hg (by norm_num : 7 + 1 = 8) hD hD; omega)
    (by norm_num)
  have hLeadCoeffBound : Bounded2 D (W₂.coeff (d + 1)) := polynomial_bound_mono (by omega) (hWTwoBound.2 (d + 1))
  refine ⟨γ ⊕ (V.support ⊕ V₂.support), inferInstance, c', Sum.inl,
    rename (Sum.map id e) (W₂.coeff (d + 1)) * ∑ l, C (μ l : ℤ) * X (Sum.inr l),
    Polynomial.X ^ (d + 1) + scale_transfer_props (W₂.coeff (d + 1)) d W₂,
    scale_transfer_props (W₂.coeff (d + 1)) (2 * (V.totalDegree + 1 + V.support.card) +
      2 * (V.totalDegree + 1 + V.support.card) * G^[2] g +
          (V₂.totalDegree + 1 + V₂.support.card)) auxValue,
    fun l => scale_transfer_props (W₂.coeff (d + 1)) (2 * (V.totalDegree + 1 + V.support.card) +
      2 * (V.totalDegree + 1 + V.support.card) * G^[2] g +
          (V₂.totalDegree + 1 + V₂.support.card)) (liftPoly5 l),
    ⟨rfl, ?_, ?_⟩, ?_, ?_, ?_, ?_, Polynomial.monic_X_pow_add hRemainderDegreeLt, ?_⟩
  rotate_left 6
  · dsimp only
    rw [hθ]
    refine ⟨hScaledThetaEval, is_minimal_at_root_of_scaled_minimality c' (x ∘ e) theta _ (d + 1) _ hMonicSumDegree hMappedLeadCoeffNe hVTwoEval, ?_, fun l => ?_⟩
    · rw [hPolyEvalSpec auxValue _ hBD, hMatVec]
      exact mul_ne_zero (pow_ne_zero _ hEvalLeadCoeffNe) hDerivativeCond
    · rw [hPolyEvalSpec auxValue _ hBD, hPolyEvalSpec (liftPoly5 l) _ (hAD l), hMatVec, hAv l, ← hxl l]
      ring
  · rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
    have h4 := hg (by norm_num : 3 + 1 = 4) hVSupportCardLe hVTwoSupportCardLe
    have hGLeFourthIterate : g ≤ G^[4] g := hmono (i := 0) (by norm_num)
    have h5 := hg (by norm_num : 4 + 1 = 5) (hγ.trans hGLeFourthIterate) (v := V.support.card + V₂.support.card)
        (le_trans (by omega) h4)
    exact hfin (i := 5) (le_trans (by omega) h5) (by norm_num)
  · have hX : (1 : ℝ) ≤ 1 + S := by linarith
    have hcast : ∀ {i j : ℕ}, i ≤ j → ((G^[i] g : ℕ) : ℝ) * (1 + S) ≤
        ((G^[j] g : ℕ) : ℝ) * (1 + S) :=
      fun h => mul_le_mul_of_nonneg_right (by exact_mod_cast hmono h) (by linarith)
    have hV4 : ∀ α, ht (V.coeff α) ≤ (G^[4] g : ℝ) * (1 + S) := fun α =>
      (hVHeightBound α).trans ((mul_one_add_le_of_le_mul2 (u := G (G^[2] g)) (v := G (G^[2] g)) hX le_rfl).trans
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
      refine (hVOneHeightAux β).trans ((mul_one_add_le_of_le_mul2 hX hVCoeffHeightSum).trans
          (mul_le_mul_of_nonneg_right ?_ (by linarith)))
      have hu : G (n₁ + n₁ * G^[2] g) ≤ G^[6] g := by
        rw [hB 5]
        refine hG.1 ?_
        have := hg (by norm_num : 4 + 1 = 5) hn₁ hSecondLeFourthIterate
        omega
      have hWitness : V.support.card * G^[4] g ≤ G^[6] g := by
        have := hg (by norm_num : 4 + 1 = 5) (hVSupportCardLe.trans (hmono (by norm_num))) (le_refl (G^[4] g))
        exact le_trans (by omega) (this.trans (hmono (by norm_num)))
      exact_mod_cast hg (by norm_num : 6 + 1 = 7) hu hWitness
    have hVTwoCoeffHeight : ∀ β, ht (V₂.coeff β) ≤ (G^[8] g : ℝ) * (1 + S) := by
      intro β
      refine (hFactorAux (G^[2] g) F (Option (Fin s)) V₁ V₂ _ hOptionCardBound hVOneNeZero hVOneDegreeLe hVOneCoeffHeight hVTwoDeg2 hVTwoRel
          β).trans
        ((mul_one_add_le_of_le_mul2 (u := G (G^[2] g)) (v := G^[7] g) hX le_rfl).trans
          (mul_le_mul_of_nonneg_right ?_ (by linarith)))
      exact_mod_cast hg (by norm_num : 7 + 1 = 8) ((hB 2).ge.trans (hmono (by norm_num))) le_rfl
    have hScaledIterateLe : ((G^[8] g : ℕ) : ℝ) * (1 + S) ≤ G' g * (1 + S) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (hmono (by norm_num : 8 ≤ 9)).trans (hGrowth.2 g))
          (by linarith)
    intro k
    rcases k with k | α | β
    · have h1 : ht (c k) ≤ S := Finset.single_le_sum (fun k _ => ht_nonneg (c k))
          (Finset.mem_univ k)
      have h2 : 1 ≤ G^[8] g := by
        rw [hB 7]
        exact le_trans (by omega) (le_growth_of_admissible hG (G^[7] g))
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
      bounded_mul35 (bounded_c_of_nat_abs_le2 (by simpa using (hμ l).trans (hSubstDegreeLe.trans Nat.lt_two_pow_self.le)))
          (bounded_X _)
    refine polynomial_bound_mono ?_ (bounded_mul35 (bounded_rename20 (hWTwoBound.2 (d + 1)) (Sum.map id e))
      (bounded_sum15 Finset.univ _ hIndexedBound))
    rw [Finset.card_univ]
    have ha4 : card ι ≤ G^[4] g := hι.trans ((parameter_le_growth2 hG g).trans (hmono (i := 1) (by norm_num)))
    have h5 := hg (by norm_num : 4 + 1 = 5) hSecondLeFourthIterate ha4
    have h6 := hg (by norm_num : 5 + 1 = 6) (v := G^[2] g + 1 + card ι)
        (hn₂.trans (hmono (by norm_num))) (le_trans (by omega) h5)
    exact hfin (i := 6) (le_trans (by omega) h6) (by norm_num)
  · have hDSuccLeIterate : d + 1 ≤ G^[2] g := hd ▸ (degreeOf_le_totalDegree V₂ none).trans hVTwoDegreeLe
    refine univariate_coefficient_bound_mono (univariate_coefficient_bound_X_pow_add
        (univariate_coefficient_bound_scaled_poly (D := d) hWTwoBound (hWTwoBound.2 (d + 1)))
      (by omega)) ?_
    have h5 := hg (by norm_num : 4 + 1 = 5) (u := d) (by omega) hn₂
    exact hfin (i := 5) (by omega) (by norm_num)
  · exact univariate_coefficient_bound_mono (univariate_coefficient_bound_scaled_poly (univariate_coefficient_bound_mono hAuxBound (by omega)) hLeadCoeffBound) hQuadraticLeGNext
  · exact fun l => univariate_coefficient_bound_mono (univariate_coefficient_bound_scaled_poly
        (univariate_coefficient_bound_mono (hAStep l) (by omega)) hLeadCoeffBound) hQuadraticLeGNext

end ArithmeticCore.V.FourPointHypotheses
