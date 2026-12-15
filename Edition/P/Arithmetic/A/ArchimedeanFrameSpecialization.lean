/- Reading edition
Combines specialization identities and transport of admissible data between equivalent
schemes to reduce archimedean frame bounds to the stated inputs.
-/

module
public import P.Arithmetic.L.LocalFrameReductionStatements

@[expose] public section

open scoped BigOperators

noncomputable section

namespace ArithmeticCore.UniformSelection.Loc

open Polynomial NumberField ArithmeticCore.UniformSelection.Core

theorem algebraMap_comp_parameterEval {γ ι L : Type} [Field L] [NumberField L] (c : γ → ℤ) (t : ι → ℚ) :
    (algebraMap ℚ L).comp (evalParameters c t) = evalParameters c fun l => (t l : L) := by
  refine MvPolynomial.ringHom_ext (fun r => by simp [evalParameters]) fun i => ?_
  cases i <;> simp [evalParameters, eq_ratCast]

theorem parameterEval_comp_rename_primary {γ σ ν ζ φ S : Type} [CommRing S] {δ : ℕ} (c : γ → ℤ)
    (x : σ ⊕ ExtendedVariableIndex ν ζ φ δ → S) :
    (evalParameters c x).comp (MvPolynomial.rename (R := ℤ) (Sum.map id (to_combined_input (ζ := ζ) (φ := φ) (δ := δ)))).toRingHom =
      evalParameters c (x ∘ to_combined_input) := by
  refine MvPolynomial.ringHom_ext (fun r => by simp [evalParameters]) fun i => ?_
  cases i <;> simp [evalParameters, to_combined_input]

theorem eval2_eq_sum_fin_of_degree_lt {R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S) {p : R[X]} {n : ℕ}
    (hp : p.degree < n) (x : S) : p.eval₂ f x = ∑ k : Fin n, f (p.coeff k) * x ^ (k : ℕ) := by
  by_cases h0 : p = 0
  · simp [h0]
  · rw [eval₂_eq_sum_range' f ((natDegree_lt_iff_degree_lt h0).2 hp) x,
      Fin.sum_univ_eq_sum_range (fun k => f (p.coeff k) * x ^ k) n]

def archimedeanFrameAssignment {ζ : Type} {δ : ℕ} (θ e' : ζ → ℚ[X]) (e : ℚ[X]) (vp β : ℚ) : AuxiliaryIndex ζ δ → ℚ
  | .inl (i, j, k) => if j = 0 then (θ i).coeff k else (e' i).coeff k
  | .inr (.inl k) => e.coeff k
  | .inr (.inr j) => if j = 0 then vp else β

structure SchemeEvalAgreement {B B' R η ζ : Type} [CommRing B] [CommRing B'] [CommRing R] (𝒞 : LocalPolynomialData B η ζ) (χ : B →+* R)
    (𝒞' : LocalPolynomialData B' η ζ) (χ' : B' →+* R) : Prop where
  D : χ 𝒞.D = χ' 𝒞'.D
  vp : χ 𝒞.vp = χ' 𝒞'.vp
  β : χ 𝒞.β = χ' 𝒞'.β
  W : 𝒞.W.map χ = 𝒞'.W.map χ'
  secondaryRate : ∀ i, (𝒞.secondaryRate i).map χ = (𝒞'.secondaryRate i).map χ'
  be : ∀ x, 𝒞.be.eval₂ χ x = 𝒞'.be.eval₂ χ' x
  e : ∀ x, 𝒞.e.eval₂ χ x = 𝒞'.e.eval₂ χ' x
  y : ∀ j x, (𝒞.y j).eval₂ χ x = (𝒞'.y j).eval₂ χ' x
  exceptionRateNNReal : ∀ i x, (𝒞.exceptionRateNNReal i).eval₂ χ x = (𝒞'.exceptionRateNNReal i).eval₂ χ' x
  extraSets : ∀ i x, (𝒞.extraSets i).eval₂ χ x = (𝒞'.extraSets i).eval₂ χ' x
  θ : ∀ i x, (𝒞.θ i).eval₂ χ x = (𝒞'.θ i).eval₂ χ' x
  e' : ∀ i x, (𝒞.e' i).eval₂ χ x = (𝒞'.e' i).eval₂ χ' x

section Agree

variable {B B' R η ζ A : Type} {E : ζ → Type} [CommRing B] [CommRing B'] [CommRing R] [Fintype A]
  [∀ i, Fintype (E i)] {𝒞 : LocalPolynomialData B η ζ} {χ : B →+* R} {𝒞' : LocalPolynomialData B' η ζ} {χ' : B' →+* R}

def SchemeEvalAgreement.exists_iterated_contraction (h : SchemeEvalAgreement 𝒞 χ 𝒞' χ') (S : 𝒞'.SplittingData χ' A E) : 𝒞.SplittingData χ A E where
  Θ := S.Θ
  ρ := S.ρ
  s := S.s
  inj := S.inj
  exists_iterated_contraction := ⟨h.W.trans S.exists_iterated_contraction.1, fun i => (h.secondaryRate i).trans (S.exists_iterated_contraction.2 i)⟩
  exceptionRateNNReal := fun i a => (h.exceptionRateNNReal i _).trans (S.exceptionRateNNReal i a)

theorem SchemeEvalAgreement.transport_admissibleScale_iff (h : SchemeEvalAgreement 𝒞 χ 𝒞' χ') (S : 𝒞'.SplittingData χ' A E) (T : LocalFrame R η ζ A E) :
    (h.exists_iterated_contraction S).AdmissibleScale T ↔ S.AdmissibleScale T := by
  simp only [LocalPolynomialData.SplittingData.AdmissibleScale, SchemeEvalAgreement.exists_iterated_contraction, h.D, h.vp, h.β, h.be, h.e, h.y, h.θ, h.e', h.extraSets]

theorem SchemeEvalAgreement.general_position_iff (h : SchemeEvalAgreement 𝒞 χ 𝒞' χ') (S : 𝒞'.SplittingData χ' A E) (k₂ : ℕ) :
    (h.exists_iterated_contraction S).GeneralPosition2 k₂ ↔ S.GeneralPosition2 k₂ := by
  simp only [LocalPolynomialData.SplittingData.GeneralPosition2, SchemeEvalAgreement.exists_iterated_contraction, h.D, h.vp, h.β, h.e, h.θ, h.e']

end Agree

theorem eval2_map_parameterEval {γ ι L : Type} [Field L] [NumberField L] (c : γ → ℤ) (t : ι → ℚ)
    (P : (MvPolynomial (γ ⊕ ι) ℤ)[X]) (x : L) :
    (P.map (evalParameters c t)).eval₂ (algebraMap ℚ L) x = P.eval₂ (evalParameters c fun l => (t l : L)) x := by
  rw [eval₂_map, algebraMap_comp_parameterEval]

theorem ratCast_parameterEval {γ ι L : Type} [Field L] [NumberField L] (c : γ → ℤ) (t : ι → ℚ)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : ((evalParameters c t P : ℚ) : L) = evalParameters c (fun l => (t l : L)) P := by
  rw [← algebraMap_comp_parameterEval c t, RingHom.comp_apply, eq_ratCast]

theorem universal_frame_eval_agreement {γ σ ν η ζ φ L : Type} [Field L] [NumberField L] (𝒜 : MonicPolynomialData γ (σ ⊕ ν) η ζ φ)
    (δ : ℕ) (c : γ → ℤ) (t : σ ⊕ ν → ℚ) (θ e' : ζ → ℚ[X]) (e : ℚ[X]) (vp β : ℚ)
    (hθ : ∀ i, (θ i).degree < δ) (hOneLeE4 : ∀ i, (e' i).degree < δ) (he : e.degree < δ)
    (t' : σ ⊕ ExtendedVariableIndex ν ζ φ δ → ℚ) (fiberSumTensor : t' ∘ to_combined_input = t) (hsFamily : ∀ v, t' (auxiliaryVariable none v) = archimedeanFrameAssignment θ e' e vp β v) :
    SchemeEvalAgreement (universalFrameScheme 𝒜 δ none) (evalParameters c fun l => (t' l : L)) ((specializeLocalPolynomialData 𝒜 𝒜.inf c t).fillSegmentVertices θ e' e vp β)
      (algebraMap ℚ L) := by
  have hχ : (evalParameters c fun l => (t' l : L)).comp
      (MvPolynomial.rename (R := ℤ) (Sum.map id (to_combined_input (ζ := ζ) (φ := φ) (δ := δ)))).toRingHom =
      (algebraMap ℚ L).comp (evalParameters c t) := by
    rw [parameterEval_comp_rename_primary, algebraMap_comp_parameterEval, ← fiberSumTensor]
    rfl
  have hV : ∀ v, (evalParameters c fun l => (t' l : L)) (MvPolynomial.X (Sum.inr (auxiliaryVariable none v))) =
      algebraMap ℚ L (archimedeanFrameAssignment θ e' e vp β v) := by
    intro v
    simp [evalParameters, hsFamily, eq_ratCast]
  have hsum : ∀ (p : ℚ[X]), p.degree < δ → ∀ (V : Fin δ → AuxiliaryIndex ζ δ),
      (∀ k, archimedeanFrameAssignment θ e' e vp β (V k) = p.coeff k) → ∀ x : L,
      (∑ k : Fin δ, C (MvPolynomial.X (R := ℤ) (Sum.inr (auxiliaryVariable (σ := σ) (ν := ν) none (V k)) : γ ⊕ _)) *
        X ^ (k : ℕ)).eval₂ (evalParameters c fun l => (t' l : L)) x = p.eval₂ (algebraMap ℚ L) x := by
    intro p hp V hVProp6 x
    rw [eval2_eq_sum_fin_of_degree_lt _ hp x, eval₂_finset_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [eval₂_mul, eval₂_C, eval₂_X_pow, hV, hVProp6]
  simp only [universalFrameScheme, specializeLocalPolynomialData, LocalPolynomialData.fillSegmentVertices, Option.getD_none]
  refine ⟨RingHom.congr_fun hχ 𝒜.D, by simpa [archimedeanFrameAssignment] using hV (.inr (.inr 0)),
    by simpa [archimedeanFrameAssignment] using hV (.inr (.inr 1)), ?_, fun i => ?_, fun x => ?_, fun x => ?_, fun j x => ?_,
    fun i x => ?_, fun i x => ?_, fun i x => ?_, fun i x => ?_⟩
  · rw [Polynomial.map_map, Polynomial.map_map, hχ]
  · rw [Polynomial.map_map, Polynomial.map_map, hχ]
  · rw [eval₂_map, eval₂_map, hχ]
  · exact hsum e he (fun k => .inr (.inl k)) (fun k => by simp [archimedeanFrameAssignment]) x
  · rw [eval₂_map, eval₂_map, hχ]
  · rw [eval₂_map, eval₂_map, hχ]
  · rw [eval₂_map, eval₂_map, hχ]
  · exact hsum (θ i) (hθ i) (fun k => .inl (i, 0, k)) (fun k => by simp [archimedeanFrameAssignment]) x
  · exact hsum (e' i) (hOneLeE4 i) (fun k => .inl (i, 1, k)) (fun k => by simp [archimedeanFrameAssignment]) x

theorem archimedean_frame_reduction : archimedeanFrameReduction := by
  intro hApproximation11 supportFiberLimit γ σ ν η ζ φ _ _ _ _ _ 𝒜 δ k k₁ k₂ M N D' b hk₂ hExistsHom
  obtain ⟨hNegS, exists_integer_log_deriv_relation⟩ := hApproximation11 γ σ ν η ζ φ 𝒜 δ k 𝒜.inf
  obtain ⟨cN, hLeading⟩ := supportFiberLimit δ k₁ k₂ (Fintype.card η + Fintype.card ζ) hk₂
  refine ⟨cN * (hNegS + 1), ?_⟩
  intro J c t L _ _ _ ϑ τ h hPoint4 hh hy hz
  obtain ⟨A, E, _, _, _, S, a₀, _, hΘ, hA, hE, -, -, -, hτ⟩ := exists_integer_log_deriv_relation J c t L ϑ hPoint4
  obtain ⟨hTauAux19, hTauRho, hTauSpec15⟩ := hτ τ
  have hIndexJ : 1 ≤ J := hPoint4.size.1
  have hD : (specializeLocalPolynomialData 𝒜 𝒜.inf c t).D ≠ 0 := hPoint4.published_result.2.1
  have hxi : ∀ i, S.ρ i (S.s i a₀) = 𝒜.evaluatedRoot c t ϑ 𝒜.inf i := by
    intro i
    rw [← S.exceptionRateNNReal i a₀, hΘ]
    exact eval2_map_parameterEval c t _ ϑ
  have hVal2 : ∀ (P : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]) (x : L),
      aeval x (P.map (evalParameters c t)) / (((specializeLocalPolynomialData 𝒜 𝒜.inf c t).D : ℚ) : L) =
        evalConstraintExpr c (MonicPolynomialData.point2 t L) x P / evalParameters c (MonicPolynomialData.point2 t L) 𝒜.D := fun P x =>
    congrArg₂ (· / ·) (by rw [aeval_def]; exact eval2_map_parameterEval c t P x) (ratCast_parameterEval c t 𝒜.D)
  have Y_eq_A : ∀ j, ‖τ (aeval (S.Θ a₀) ((specializeLocalPolynomialData 𝒜 𝒜.inf c t).y j) / (((specializeLocalPolynomialData 𝒜 𝒜.inf c t).D : ℚ) : L))‖ ≤
      Real.exp h := fun j => by
    rw [hΘ]; exact (congrArg (fun z => ‖τ z‖) (hVal2 _ ϑ)).le.trans (hy j)
  have weightedProjectiveTriple : ∀ i, ‖τ (aeval (S.ρ i (S.s i a₀)) ((specializeLocalPolynomialData 𝒜 𝒜.inf c t).extraSets i) /
      (((specializeLocalPolynomialData 𝒜 𝒜.inf c t).D : ℚ) : L))‖ ≤ Real.exp h := fun i => by
    rw [hxi i]; exact (congrArg (fun z => ‖τ z‖) (hVal2 _ _)).le.trans (hz i)
  have hbe : aeval (S.Θ a₀) (specializeLocalPolynomialData 𝒜 𝒜.inf c t).be / (((specializeLocalPolynomialData 𝒜 𝒜.inf c t).D : ℚ) : L) =
      𝒜.normalizedBe c t ϑ 𝒜.inf := by
    rw [hΘ]; exact hVal2 _ ϑ
  obtain ⟨θ, e', e, vp, β, hInvariant, hRepr2, hRatCase, hβ⟩ :=
    hLeading L η ζ A E (specializeLocalPolynomialData 𝒜 𝒜.inf c t) S a₀ τ (hNegS * J) h hA hE le_rfl hD
      (mul_nonneg (Nat.cast_nonneg _) (by linarith)) hh hTauAux19 hTauRho hTauSpec15 Y_eq_A weightedProjectiveTriple
  have hdeg : ∀ p ∈ Set.range θ ∪ Set.range e' ∪ {e}, p.degree < δ := fun p hp => (hInvariant.1 p hp).1
  have key : (cN : ℝ) * (hNegS * J + 1) ≤ ((cN * (hNegS + 1) : ℕ) : ℝ) * J := by
    push_cast
    nlinarith [(Nat.cast_nonneg cN : (0 : ℝ) ≤ cN), (Nat.cast_nonneg hNegS : (0 : ℝ) ≤ hNegS)]
  have hBeta : β ≠ 0 := fun h0 => hRepr2.2.2.1 (by
    change algebraMap ℚ L β = 0
    rw [h0, map_zero])
  refine ⟨archimedeanFrameAssignment θ e' e vp β, fun v => ?_, by simpa [archimedeanFrameAssignment] using hBeta, ?_, fun t' fiberSumTensor hsFamily => ?_⟩
  · rcases v with ⟨i, j, l⟩ | l | j
    · simp only [archimedeanFrameAssignment]
      split_ifs
      · exact ((hInvariant.1 (θ i) (by simp)).2 l).trans key
      · exact ((hInvariant.1 (e' i) (by simp)).2 l).trans key
    · exact ((hInvariant.1 e (by simp)).2 l).trans key
    · simp only [archimedeanFrameAssignment]
      split_ifs
      · exact hInvariant.2.1.trans key
      · exact hInvariant.2.2.trans key
  · have : |(β : ℝ)| ≤ 2 * ‖τ (𝒜.normalizedBe c t ϑ 𝒜.inf)‖ := by rw [← hbe]; exact hβ
    simpa [archimedeanFrameAssignment] using this
  · have haAux := universal_frame_eval_agreement (L := L) 𝒜 δ c t θ e' e vp β
      (fun i => hdeg _ (by simp)) (fun i => hdeg _ (by simp)) (hdeg _ (by simp)) t' fiberSumTensor hsFamily
    obtain ⟨-, hCS⟩ := hExistsHom L (evalParameters c fun l => (t' l : L))
    obtain ⟨hEvalNeZero25, hunit⟩ := hCS A E (haAux.exists_iterated_contraction (S.fillSegmentVertices θ e' e vp β))
    have hEvalDPrimeNeZero : evalParameters c (fun l => (t' l : L)) D' ≠ 0 := hEvalNeZero25 ((haAux.general_position_iff _ k₂).2 hRepr2)
    refine ⟨fun h0 => hEvalDPrimeNeZero (by rw [← ratCast_parameterEval, h0, Rat.cast_zero]), fun a => ?_⟩
    obtain ⟨T, r, hMemAll, hValid, hr, hrange⟩ := hunit (isUnit_iff_ne_zero.2 hEvalDPrimeNeZero)
    have hrScale : r a ∈ T.forms2 := hrange ▸ Set.mem_range_self a
    have hb := hRatCase T ((haAux.transport_admissibleScale_iff _ T).1 hMemAll) hValid (r a) hrScale
    have hra : ((evalParameters c t' (b a) / evalParameters c t' D' ^ N : ℚ) : L) = r a := by
      rw [Rat.cast_div, Rat.cast_pow, ratCast_parameterEval, ratCast_parameterEval, ← hr a]
      exact mul_div_cancel_left₀ _ (pow_ne_zero _ hEvalDPrimeNeZero)
    have hnorm : ∀ x : ℚ, ‖τ (x : L)‖ = |(x : ℝ)| := fun x => by
      rw [map_ratCast, ← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]
    rw [← hnorm, hra]
    refine hb.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ (by linarith)))
    push_cast
    nlinarith [(Nat.cast_nonneg cN : (0 : ℝ) ≤ cN), (Nat.cast_nonneg hNegS : (0 : ℝ) ≤ hNegS)]

end ArithmeticCore.UniformSelection.Loc
