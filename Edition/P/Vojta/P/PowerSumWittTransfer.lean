/- Reading edition
Combines power sum Witt membership with trivial chart descent to establish auxiliary Witt
transfer under a lifted growth bound.
-/

module
public import P.Vojta.T.TransferCertificateStepStatements
public import P.Vojta.G.GrowthIterationAndJumpClosure
public import P.Vojta.B.BoundedAuxiliaryChartRepresentations
public import P.Vojta.E.EvaluatedWittFiltrationLaws
public import P.Vojta.S.ScaledReciprocalRootHasseExpansions
public import P.Vojta.D.DistinctResidueWittPolynomialSplitting

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Vojta.TransferCertificate
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials Polynomial ArithmeticCore.V.PeriodRepresentation

private theorem auxiliary_transfer_of_power_sums (G : ℕ → ℕ) (trace : LossWeightPowerSumFiltrationBound G)
    (generic2 : CoordinateExistence) : PointwiseToCoordDualBound fun b => G (b + 1) + b + 1 := by
  have additionLawsExistIff := ArithmeticCore.V.PeriodRepresentation.weighted_span_laws
  have expansion := ArithmeticCore.V.PeriodRepresentation.periodRepresentation_holds
  have witt_splitting_of_separable_reduction := ArithmeticCore.V.PeriodRepresentation.witt_splitting_of_separable_reduction
  intro N M n k hn
  obtain ⟨E, k₁, hExpPow2, hE, tr⟩ := trace N M n (k + 1) hn
  refine ⟨E, max k (k₁ + 1), ?_, hE, le_max_left _ _, ?_⟩
  · have e : N + M + n + (k + 1) = N + M + n + k + 1 := by omega
    rw [e] at hExpPow2
    have hmax : max k (k₁ + 1) ≤ k + k₁ + 1 := max_le (by omega) (by omega)
    show E + max k (k₁ + 1) ≤ G (N + M + n + k + 1) + (N + M + n + k) + 1
    omega
  intro γ σ ν ζ φ 𝒜 I τ ℬ hN hM hIdeal hτ hℬ p _ c f Q₀ hc fibre
  subst hN
  refine generic2 γ σ (Option ν) (Base 𝒜.W.natDegree M ζ) φ ℬ p n c f Q₀ ((max k (k₁ + 1) : ℕ) : ℝ) hn
    hℬ.trivial ?_
  intro Ω _ _ _ x β coeffData c' hinj hD hFamilyAux hβ
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap (PrimeCoordinates.PrimeFieldClosure p) Ω).injective p
  have hunit : IsUnit (evaluationHom2 c' x ℬ.D) := WittVector.isUnit_of_coeff_zero_ne_zero _ hD
  obtain ⟨u, hu, hUSpec, hf⟩ := hℬ.values (WittVector p Ω) c' x hunit
  obtain ⟨hBetaU, hUnitSpec, hFSpec⟩ := hf f
  obtain ⟨lift, hDeg, hCoeffMem, hImage⟩ := hFSpec coeffData hFamilyAux
  set cc : WittVector p Ω →+* Ω := WittVector.constantCoeff with hcc
  set x' : CoordinateFamily p (σ ⊕ ν) Ω := x ∘ Sum.map id some with hx'
  set χ := evaluationHom2 c' x' with hχ
  set ϑ := x (.inr none) with hTheta13
  have hCompEval : cc.comp χ = evaluationHom2 (cc ∘ c') (cc ∘ x') := comp_evalParamsVars cc c' x'
  have hc0 : VanishesOnIdeal I (cc ∘ c') :=
    vanishesOnIdeal_comp (cc.comp (WittVector.map (algebraMap (PrimeCoordinates.PrimeFieldClosure p) Ω))) hc
  have hD0 : cc (χ 𝒜.D) ≠ 0 := (hUSpec.map cc).ne_zero
  have hsep : ((𝒜.W.map χ).map cc).Separable := by
    rw [Polynomial.map_map, hCompEval, Polynomial.separable_def]
    refine (isCoprime_iff_aeval_ne_zero_of_isAlgClosed Ω Ω _ _).2 fun a => ?_
    rw [Polynomial.coe_aeval_eq_eval, Polynomial.derivative_map, Polynomial.eval_map, Polynomial.eval_map]
    by_contra! h
    have hEvalNe : evaluationHom2 (cc ∘ c') (cc ∘ x') 𝒜.D ≠ 0 := by rw [← hCompEval]; exact hD0
    exact hIdeal Ω (cc ∘ c') (cc ∘ x') a hc0 hEvalNe h.1 h.2
  obtain ⟨thetaRoots, hRootsSpec, hThetaInj⟩ := witt_splitting_of_separable_reduction p Ω (𝒜.W.map χ) (𝒜.monic.map χ) hsep
  have hMappedWDegree : (𝒜.W.map χ).natDegree = 𝒜.W.natDegree := 𝒜.monic.natDegree_map χ
  set Θ : Fin 𝒜.W.natDegree → WittVector p Ω := fun i => thetaRoots (finCongr hMappedWDegree.symm i) with hΘ
  have hW : 𝒜.W.map χ = ∏ i, (X - C (Θ i)) :=
    hRootsSpec.trans (Fintype.prod_equiv (finCongr hMappedWDegree) _ _ fun i => rfl)
  have hCcThetaInj : Function.Injective fun i => cc (Θ i) := hThetaInj.comp (finCongr hMappedWDegree.symm).injective
  have hu0 : cc u ≠ 0 := fun h0 => by
    have := congrArg cc hu
    rw [map_mul, h0, zero_mul, map_one] at this
    exact zero_ne_one this
  have hEvalConstantNeZero : cc ((𝒜.W.map χ).eval ϑ) ≠ 0 := by
    rw [Polynomial.eval_map, Polynomial.hom_eval₂, hCompEval]
    have e1 : cc ∘ c' = algebraMap (PrimeCoordinates.PrimeFieldClosure p) Ω ∘ fun g => (c g).coeff 0 :=
      funext fun g => WittVector.map_coeff _ _ _
    rw [e1]
    exact eval_monic_ne_zero_of_injective p (PrimeCoordinates.PrimeFieldClosure p) hn x hinj (Sum.map id some) (.inr none)
      (by rintro (l | l) <;> simp) (fun g => (c g).coeff 0) 𝒜.W 𝒜.monic
  have hCcProductEvalNeZero : cc ((∏ i, (X - C (Θ i))).eval ϑ * u) ≠ 0 := by
    rw [← hW, map_mul]
    exact mul_ne_zero hEvalConstantNeZero hu0
  have hu' : u * (derivative (∏ i, (X - C (Θ i)))).eval ϑ = 1 := by rw [← hW]; exact hu
  obtain ⟨hε, hExpansionAux, hExpansionSpec⟩ := expansion (WittVector p Ω) 𝒜.W.natDegree Θ ϑ u hu'
    fun h0 => hCcProductEvalNeZero (by rw [h0, map_zero])
  set ε : Fin 𝒜.W.natDegree → WittVector p Ω := fun i => (∏ j ∈ Finset.univ.erase i, (ϑ - Θ j)) * u with hEpsEq3
  have hε0 : ∀ i, cc (ε i) ≠ 0 := fun i h0 => hCcProductEvalNeZero (by rw [← hε i, map_mul, h0, zero_mul])
  have hCcEpsilonInj : Function.Injective fun i => cc (ε i) := by
    intro i j hij
    have hi := congrArg cc (hε i)
    have hj := congrArg cc (hε j)
    rw [map_mul, map_sub] at hi hj
    dsimp only at hij
    have : cc ϑ - cc (Θ i) = cc ϑ - cc (Θ j) := mul_left_cancel₀ (hε0 i) (by rw [hi, hij, hj])
    exact hCcThetaInj (sub_right_inj.1 this)
  have hwt : ∀ i, (lossWeight ε i).coeff 0 ≠ 0 := lossWeight_coeff_zero_ne_zero p ε hε0 hCcEpsilonInj
  rw [hW] at lift hDeg hCoeffMem
  have hProductCoeff : ∀ j : Fin 𝒜.W.natDegree, (∏ i, (X - C (ε i))).coeff j = coeffData (.inl j) := fun j =>
    (hExpansionAux j j.2).trans (lift j).symm
  have hDConstNeZero : (evaluationHom2 c' x' 𝒜.D).coeff 0 ≠ 0 := hD0
  obtain ⟨R, hFibreProperty, hR⟩ := fibre Ω x' hDConstNeZero
  set dUnit := hUSpec.unit with hDStandard
  set otherUnit := hBetaU.unit with hValBeta
  have hDUnitEq : (dUnit : WittVector p Ω) = χ 𝒜.D := hUSpec.unit_spec
  have hEvalUnitEq : (otherUnit : WittVector p Ω) = ((𝒜.β f).map χ).eval ϑ := hBetaU.unit_spec
  set normalizedZ : Fin 𝒜.W.natDegree → CoordinateFamily p ζ Ω := fun i w => ↑dUnit⁻¹ * ((𝒜.z f w).map χ).eval (Θ i) with hEvalDef6
  set Z' : Fin 𝒜.W.natDegree → Option ζ → WittVector p Ω :=
    fun i o => o.elim (↑otherUnit⁻¹ * ((𝒜.β f).map χ).eval (Θ i)) (normalizedZ i) with hYDef2
  have hEvalW2 : ∀ i, evalCoeffPoly c' x' (Θ i) 𝒜.W = 0 := fun i => by
    rw [evalCoeffPoly, ← Polynomial.eval_map, hW, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have hDMulNormalizedZ : ∀ i w, χ 𝒜.D * normalizedZ i w = evalCoeffPoly c' x' (Θ i) (𝒜.z f w) := fun i w => by
    rw [← hDUnitEq, hEvalDef6]
    simp only [Units.mul_inv_cancel_left]
    rw [Polynomial.eval_map]
    rfl
  have hDMulNormalizedBeta : ∀ i, χ 𝒜.D * (↑dUnit⁻¹ * ((𝒜.β f).map χ).eval (Θ i)) = evalCoeffPoly c' x' (Θ i) (𝒜.β f) :=
    fun i => by
      rw [← hDUnitEq, Units.mul_inv_cancel_left, Polynomial.eval_map]
      rfl
  have hβ' : β = ↑dUnit⁻¹ * ↑otherUnit := by
    have := hUnitSpec β hβ
    rw [← hDUnitEq, ← hEvalUnitEq] at this
    rw [← this, Units.inv_mul_cancel_left]
  have hCcBetaNeZero : cc β ≠ 0 := by rw [hβ']; exact ((dUnit⁻¹ * otherUnit).isUnit.map cc).ne_zero
  have hCcScaledBetaEq : ∀ i, cc (↑dUnit⁻¹ * ((𝒜.β f).map χ).eval (Θ i)) = cc (Z' i none) * cc β := fun i => by
    have e : (↑dUnit⁻¹ * ((𝒜.β f).map χ).eval (Θ i) : WittVector p Ω) = Z' i none * β := by
      simp only [hβ', hYDef2, Option.elim]
      calc (↑dUnit⁻¹ * ((𝒜.β f).map χ).eval (Θ i) : WittVector p Ω)
          = ↑dUnit⁻¹ * ((𝒜.β f).map χ).eval (Θ i) * (↑otherUnit⁻¹ * ↑otherUnit) := by rw [Units.inv_mul, mul_one]
        _ = _ := by ring
    rw [e, map_mul]
  set R' : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Option ζ => n) :=
    MvPolynomial.rename (someIdx n) R * MvPolynomial.X ⟨(none, 0), hn⟩ ^ p ^ (n - 1) with hR'
  have hRWeight : R' ∈ weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) 1 ((k + 1 : ℕ) : ℝ) := by
    push_cast
    exact mul_mem_weightAtMost (rename_some_mem_weightAtMost p _ hFibreProperty) (X_pow_mem_weightAtMost_one2 p _ hn none)
  have hRealization : ∀ i, ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Option ζ => n) (Z' i) R' =
      ev (PrimeCoordinates.PrimeFieldClosure p) _ (normalizedZ i) R * cc (Z' i none) ^ p ^ (n - 1) := fun i => by
    rw [hR', map_mul, map_pow]
    congr 1
    · exact MvPolynomial.aeval_rename _ _ _
    · exact congrArg (· ^ p ^ (n - 1)) (MvPolynomial.aeval_X _ _)
  have hEvalQZero : ∀ i, ev (PrimeCoordinates.PrimeFieldClosure p) _ (fun l => x (.inl l)) Q₀ =
      cc (↑dUnit⁻¹ * ((𝒜.β f).map χ).eval (Θ i)) ^ p ^ (n - 1) * ev (PrimeCoordinates.PrimeFieldClosure p) _
          (normalizedZ i) R := fun i => by
    have h3 := hDMulNormalizedBeta i
    have h2 := hDMulNormalizedZ i
    have h1 := hEvalW2 i
    exact hR (Θ i) _ (normalizedZ i) h1 h2 h3
  have hy : ∀ i, ev (PrimeCoordinates.PrimeFieldClosure p) _ (fun l => x (.inl l)) Q₀ * (cc β ^ p ^ (n - 1))⁻¹ =
      ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Option ζ => n) (Z' i) R' := fun i => by
    rw [hRealization, hEvalQZero i, hCcScaledBetaEq i, mul_pow]
    calc cc (Z' i none) ^ p ^ (n - 1) * cc β ^ p ^ (n - 1) * ev (PrimeCoordinates.PrimeFieldClosure p) _ (normalizedZ i) R *
          (cc β ^ p ^ (n - 1))⁻¹
        = ev (PrimeCoordinates.PrimeFieldClosure p) _ (normalizedZ i) R * cc (Z' i none) ^ p ^ (n - 1) *
          (cc β ^ p ^ (n - 1) * (cc β ^ p ^ (n - 1))⁻¹) := by ring
      _ = _ := by rw [mul_inv_cancel₀ (pow_ne_zero _ hCcBetaNeZero), mul_one]
  have hEpsilonPowMulZ : ∀ i w, ε i ^ M * Z' i w = ∑ j, coeffData (.inr (.inl (w, j))) * ε i ^ (M - j) := by
    intro i w
    cases w with
    | none =>
      exact scaled_expansion_div_unit otherUnit (ε i) _ _ _
        (hExpansionSpec M ((𝒜.β f).map χ) i (Polynomial.natDegree_map_le.trans (hM f).1)) hCoeffMem
    | some w =>
      exact scaled_expansion_div_unit dUnit (ε i) _ _ _
        (hExpansionSpec M ((𝒜.z f w).map χ) i (Polynomial.natDegree_map_le.trans ((hM f).2 w))) (hDeg w)
  have key := tr p (PrimeCoordinates.PrimeFieldClosure p) (Base 𝒜.W.natDegree M ζ) (Option ζ) Ω coeffData ε Z' (fun w j =>
      .inr (.inl (w, j)))
    R' _ hwt (fun j hj => ⟨.inl ⟨j, hj⟩, hProductCoeff ⟨j, hj⟩⟩) hEpsilonPowMulZ hRWeight hy
  have hTU : cc (∑ i, lossWeight ε i ^ E) * cc (coeffData (.inr (.inr ()))) = 1 := by
    rw [← map_mul, ← hτ (WittVector p Ω) ε]
    have hProductCoeffFunEq : (fun j : Fin 𝒜.W.natDegree => (∏ i, (X - C (ε i))).coeff j) = fun j => coeffData (.inl j) :=
      funext hProductCoeff
    rw [hProductCoeffFunEq, hImage, map_one]
  obtain ⟨mono, -, hmul, hgen, -⟩ := additionLawsExistIff p (PrimeCoordinates.PrimeFieldClosure p) n (Base 𝒜.W.natDegree M ζ) Ω coeffData
  have hU : cc (coeffData (.inr (.inr ()))) ^ p ^ (n - 1) ∈ evalSpace p (PrimeCoordinates.PrimeFieldClosure p) n coeffData 1 := by
    have h0 := hgen (.inr (.inr ())) 0 hn
    have := pow_mem_evaluatedFiltration_of_laws additionLawsExistIff p (PrimeCoordinates.PrimeFieldClosure p) n coeffData h0 (p ^ (n - 1))
    rwa [one_mul, zero_add, pow_one, pow_pred_mul_div_pow p hn] at this
  refine ⟨cc (coeffData (.inr (.inr ()))) ^ p ^ (n - 1) * ((∑ i, lossWeight ε i ^ E).coeff 0 ^ p ^ (n - 1) *
    (ev (PrimeCoordinates.PrimeFieldClosure p) _ (fun l => x (.inl l)) Q₀ * (cc β ^ p ^ (n - 1))⁻¹)), ?_, ?_⟩
  · refine mono ?_ (hmul _ _ _ _ hU key)
    rw [Nat.cast_max]
    push_cast
    linarith [le_max_right (k : ℝ) (k₁ + 1)]
  · change _ = cc β ^ p ^ (n - 1) * (cc (coeffData (.inr (.inr ()))) ^ p ^ (n - 1) *
      (cc (∑ i, lossWeight ε i ^ E) ^ p ^ (n - 1) * _))
    symm
    calc cc β ^ p ^ (n - 1) * (cc (coeffData (.inr (.inr ()))) ^ p ^ (n - 1) *
          (cc (∑ i, lossWeight ε i ^ E) ^ p ^ (n - 1) *
            (ev (PrimeCoordinates.PrimeFieldClosure p) _ (fun l => x (.inl l)) Q₀ * (cc β ^ p ^ (n - 1))⁻¹)))
        = (cc (∑ i, lossWeight ε i ^ E) * cc (coeffData (.inr (.inr ())))) ^ p ^ (n - 1) *
          ev (PrimeCoordinates.PrimeFieldClosure p) _ (fun l => x (.inl l)) Q₀ * (cc β ^ p ^ (n - 1) * (cc β ^ p ^ (n - 1))⁻¹) := by
          ring
      _ = _ := by rw [hTU, one_pow, one_mul, mul_inv_cancel₀ (pow_ne_zero _ hCcBetaNeZero), mul_one]

theorem auxiliary_witt_transfer_step_holds : auxiliaryWittTransferStep := by
  intro generic2 G G' hG trace N M n k hn
  obtain ⟨E, k', hb, combined_hypotheses⟩ := auxiliary_transfer_of_power_sums G trace generic2 N M n k hn
  refine ⟨E, k', hb.trans (hG.le (i := 3) ?_ (by norm_num)), combined_hypotheses⟩
  set b := N + M + n + k
  have h1 : b + 1 ≤ G^[2] b := hG.1.up (i := 1) (by simpa using hG.1.lowerTail b) (by norm_num)
  have h2 : G (b + 1) ≤ G^[2] b := by simpa using hG.1.growth_le_step (i := 1) (by simpa using hG.1.lowerTail b)
  have := hG.1.val_add_le h2 h1
  simpa [Nat.add_assoc] using this

end ArithmeticCore.V.Vojta.TransferCertificate
