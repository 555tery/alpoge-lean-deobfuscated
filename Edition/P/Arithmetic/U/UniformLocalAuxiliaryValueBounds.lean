/- Reading edition
Combines uniform splitting estimates with finite-place and archimedean frame constructions
to derive explicit uniform bounds for auxiliary values in terms of the size parameter.
-/

module
public import P.Arithmetic.L.LocalSplittingAndAuxiliaryValueBounds
public import P.Arithmetic.F.FinitePlaceInterpolationEstimates
public import P.Arithmetic.A.ArchimedeanFrameInterpolationBounds
public import P.Arithmetic.F.FinitePlaceFrameSpecialization
public import P.Arithmetic.A.ArchimedeanFrameSpecialization

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.UniformSelection.Loc
open Polynomial NumberField ArithmeticCore.UniformSelection.Core

def FinitePlaceFrameBounds (δ k₁ k₂ cN : ℕ) : Prop :=
  ∀ (L η ζ A : Type) (E : ζ → Type) [Field L] [NumberField L] [IsGalois ℚ L]
    [Fintype η] [Fintype ζ] [Fintype A] [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] (𝒞 : LocalPolynomialData ℚ η ζ)
    (S : 𝒞.SplittingData (algebraMap ℚ L) A E) (a₀ : A) (isActive2 : Bool) (Ps : Finset ℕ) (w : ℕ → pairConsistencyIndicator L) (exponentOf : ℕ → ℕ),
    Nat.card (L ≃ₐ[ℚ] L) ≤ δ → Fintype.card A ≤ δ → (∀ i, Fintype.card (E i) ≤ δ) → 𝒞.D ≠ 0 →
    let v : ℚ[X] → L → L := fun a x => aeval x a / (𝒞.D : L)
    (∀ q ∈ Ps, Over (w q) q ∧ Bounded2 S.Θ (w q) q (exponentOf q) ∧ (∀ i, Bounded2 (S.ρ i) (w q) q (exponentOf q)) ∧
      (∀ a, ValuationAtMostPow (w q) q (-exponentOf q) (v 𝒞.be (S.Θ a)) ∧ ∀ j, ValuationAtMostPow (w q) q (-exponentOf q) (v (𝒞.y j) (S.Θ a))) ∧
      (∀ i σ, ValuationAtMostPow (w q) q (-exponentOf q) (v (𝒞.extraSets i) (S.ρ i σ))) ∧
      (∀ j, ValuationAtMostPow (w q) q 0 (v (𝒞.y j) (S.Θ a₀))) ∧ (∀ i, ValuationAtMostPow (w q) q 0 (v (𝒞.extraSets i) (S.ρ i (S.s i a₀)))) ∧
      (w q).valuation L ((q : L) ^ exponentOf q) ≤ (w q).valuation L (v 𝒞.be (S.Θ a₀)) ∧
      (isActive2 = false → δ < q ∧ ∀ i, IsFixedByInertia (w q) (S.ρ i (S.s i a₀)))) →
    ∃ θ e' e vp β, Small2 δ (cN * (1 + ∑ q ∈ Ps, (exponentOf q + 1) * Real.log q)) θ e' e vp β ∧
      (S.fillSegmentVertices θ e' e vp β).GeneralPosition2 k₂ ∧ ∀ q ∈ Ps,
        (∀ T, (S.fillSegmentVertices θ e' e vp β).AdmissibleScale T → T.withinBounds k₁ k₂ → ∀ t ∈ T.forms2, ValuationAtMostPow (w q) q 0 t) ∧
        normalizedValue2 (w q) q (v 𝒞.be (S.Θ a₀)) - 1 - conditionalDegreeBound δ isActive2 * (k₁ + 1) ≤ padicValRat q β

def ArchimedeanFrameBounds (δ k₁ k₂ c cN : ℕ) : Prop :=
  ∀ (L η ζ A : Type) (E : ζ → Type) [Field L] [NumberField L] [IsGalois ℚ L]
    [Fintype η] [Fintype ζ] [Fintype A] [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] (𝒞 : LocalPolynomialData ℚ η ζ)
    (S : 𝒞.SplittingData (algebraMap ℚ L) A E) (a₀ : A) (τ : L →+* ℂ) (B h : ℝ),
    Fintype.card A ≤ δ → (∀ i, Fintype.card (E i) ≤ δ) → Fintype.card η + Fintype.card ζ ≤ c → 𝒞.D ≠ 0 →
    0 ≤ B → 0 ≤ h →
    let v : ℚ[X] → L → ℝ := fun a x => ‖τ (aeval x a / (𝒞.D : L))‖
    (∀ a, ‖τ (S.Θ a)‖ ≤ Real.exp B ∧ v 𝒞.be (S.Θ a) ≤ Real.exp B ∧ (∀ j, v (𝒞.y j) (S.Θ a) ≤ Real.exp B) ∧
      ∀ a' ≠ a, Real.exp (-B) ≤ ‖τ (S.Θ a - S.Θ a')‖) →
    (∀ i σ, ‖τ (S.ρ i σ)‖ ≤ Real.exp B ∧ v (𝒞.extraSets i) (S.ρ i σ) ≤ Real.exp B ∧
      ∀ σ' ≠ σ, Real.exp (-B) ≤ ‖τ (S.ρ i σ - S.ρ i σ')‖) →
    Real.exp (-B) ≤ v 𝒞.be (S.Θ a₀) → (∀ j, v (𝒞.y j) (S.Θ a₀) ≤ Real.exp h) →
    (∀ i, v (𝒞.extraSets i) (S.ρ i (S.s i a₀)) ≤ Real.exp h) →
    ∃ θ e' e vp β, Small2 δ (cN * (B + 1)) θ e' e vp β ∧ (S.fillSegmentVertices θ e' e vp β).GeneralPosition2 k₂ ∧
      (∀ T, (S.fillSegmentVertices θ e' e vp β).AdmissibleScale T → T.withinBounds k₁ k₂ → ∀ t ∈ T.forms2, ‖τ t‖ ≤ Real.exp (cN * (h + 1))) ∧
      |(β : ℝ)| ≤ 2 * v 𝒞.be (S.Θ a₀)

open FinitePlaceInterpolation in
theorem finite_frame_bounds_of_local_inputs (hDirLatticeFormula : ForwardChain) (hPairs : separatingInterpolantExists) (hBase33 : orbitIndicatorInterpolant) (hLift20 : combinedLocalInterpolant) (δ k₁ : ℕ) {k₂ : ℕ}
    (hk₂ : 0 < k₂) : FinitePlaceFrameBounds δ k₁ k₂ (uniformInterpolationBound δ k₁) := by
  intro L η ζ A E _ _ _ _ _ _ _ _ 𝒞 S a₀ isActive2 Ps w B hn hA hE hD v h
  have hδ : 0 < δ := (Fintype.card_pos_iff.2 ⟨a₀⟩).trans_le hA
  have hs : ∀ q ∈ Ps, q.Prime := fun q hq => (h q hq).1.1
  have hDL : algebraMap ℚ L 𝒞.D ≠ 0 := (_root_.map_ne_zero _).2 hD
  obtain ⟨C₀, hC, hC₁, hC₂⟩ : ∃ C₀ : ℕ, (C₀ = (Nat.card (L ≃ₐ[ℚ] L) + 1) ^ 4 ∨ C₀ = 0 ∧ isActive2 = false) ∧
      C₀ ≤ (δ + 1) ^ 4 ∧ δ * C₀ ≤ conditionalDegreeBound δ isActive2 := by
    cases isActive2
    · exact ⟨0, Or.inr ⟨rfl, rfl⟩, Nat.zero_le _, Nat.zero_le _⟩
    · exact ⟨_, Or.inl rfl, by gcongr, by rw [conditionalDegreeBound, if_pos rfl]; gcongr⟩
  have ha : ∀ q ∈ Ps, δ ≤ conditionalDegreeBound δ isActive2 ∨ δ < q := fun q hq => by
    rcases Bool.eq_false_or_eq_true isActive2 with hc | hc
    · exact Or.inl (by rw [conditionalDegreeBound, if_pos hc]; exact Nat.le_mul_of_pos_right _ (by positivity))
    · exact Or.inr ((h q hq).2.2.2.2.2.2.2.2 hc).1
  have hsep : ∀ i q, C₀ + 1 + Fintype.card (E i) ^ 2 * (2 * B q + 1) ≤ separationExponent δ (B q) := fun i q => by
    have := hE i
    rw [separationExponent]
    gcongr
  choose θ hThetaDiff hHeightBound5 _ hIntegral16 hθ using fun i => exists_global_separating_polynomial hPairs hDirLatticeFormula hLift20 (S.coordinateFiber i (S.s i a₀)) Ps w B
    (fun _ => C₀) fun q hq => ⟨(h q hq).1, (h q hq).2.2.1 i, hC.imp_right fun hc =>
      ⟨hc.1, hn.trans_lt ((h q hq).2.2.2.2.2.2.2.2 hc.2).1, ((h q hq).2.2.2.2.2.2.2.2 hc.2).2 i⟩⟩
  choose e' hed hEstimate45 he0 hOneLeE4 using fun i => exists_global_orbit_valuation_poly hBase33 hLift20 (S.coordinateFiber i (S.s i a₀)) Ps w B
    fun q hq => ⟨(h q hq).1, (h q hq).2.2.1 i⟩
  have psum := fun (e : ℚ[X]) q hq => power_sum_valuation_lower_bound (h q hq).1 (fun a => aeval (S.Θ a) e)
    ((S.thetaFiber a₀).ControlledApprox (w q)) (a₀ := a₀) ⟨AlgEquiv.refl, fun _ => rfl, rfl⟩ (N := interpolationExponent2 δ (B q)) hA
    (by rw [interpolationExponent2]; omega) (ha q hq) hk₂
  obtain ⟨e, hd, hh, hNonzero, he⟩ : ∃ e : ℚ[X], e.degree < δ ∧
      (∀ k, Height.logHeight₁ (e.coeff k) ≤ uniformInterpolationBound δ k₁ * (1 + ∑ q ∈ Ps, (B q + 1) * Real.log q)) ∧
      ∑ a, aeval (S.Θ a) e ^ k₂ ≠ 0 ∧ ∀ q ∈ Ps, ∀ a, ValuationAtMostPow (w q) q 0 (aeval (S.Θ a) e) ∧
        ((S.thetaFiber a₀).ControlledApprox (w q) a → ValuationAtMostPow (w q) q (interpolationExponent2 δ (B q)) (aeval (S.Θ a) e - 1)) ∧
        (¬ (S.thetaFiber a₀).ControlledApprox (w q) a → ValuationAtMostPow (w q) q (interpolationExponent2 δ (B q)) (aeval (S.Θ a) e)) := by
    rcases Ps.eq_empty_or_nonempty with hP | ⟨q, hq⟩
    · refine ⟨1, by rw [degree_one]; exact_mod_cast hδ, fun k => ?_, ?_, by simp [hP]⟩
      · rw [coeff_one, hP]
        split_ifs <;> simp
      · simpa using (Fintype.card_pos_iff.2 ⟨a₀⟩).ne'
    · obtain ⟨e, hd, hh, he⟩ := exists_global_orbit_indicator hBase33 hLift20 (S.thetaFiber a₀) Ps w B (fun q => interpolationExponent2 δ (B q))
        fun q hq => ⟨(h q hq).1, (h q hq).2.1⟩
      exact ⟨e, hd.trans_le (by exact_mod_cast hA), log_height_coeff_le_prime_sum_bound k₁ hA (fun _ => le_rfl) hh,
        (psum e q hq (he q hq)).ne_zero_of_ne_zero (h q hq).1, he⟩
  let m : ℕ → ℤ := fun q => ⌊normalizedValue2 (w q) q (v 𝒞.be (S.Θ a₀))⌋
  have hm : ∀ q ∈ Ps, ValuationAtMostPow (w q) q (m q) (v 𝒞.be (S.Θ a₀)) ∧ -(B q : ℤ) ≤ m q ∧ m q ≤ B q := fun q hq => by
    have h1 : ValuationLowerBound (w q) q (B q) (v 𝒞.be (S.Θ a₀)) := by
      rw [ValuationLowerBound, zpow_natCast, ← map_pow]
      exact (h q hq).2.2.2.2.2.2.2.1
    have h2 := valuation_le_zpow_floor_order (h q hq).1 (h1.ne_zero_of_ne_zero (h q hq).1)
    refine ⟨valuation_at_most_pow_iff.2 h2, exponent_le_floor_order (h q hq).1 (h1.ne_zero_of_ne_zero (h q hq).1) ((h q hq).2.2.2.1 a₀).1, ?_⟩
    by_contra hlt
    exact (zpow_strict_antitone_of_lt_one (valuation_prime_ne_zero_of_over (h q hq).1) (valuation_lt_one_of_over (h q hq).1)
      (not_le.1 hlt)).not_ge (le_trans h1 h2)
  have hK : (conditionalDegreeBound δ isActive2 : ℤ) * (k₁ + 1) + 1 ≤ uniformInterpolationBound δ k₁ := by exact_mod_cast scaled_exponent_le_interp_bound δ k₁ isActive2
  have ha0 : (0 : ℤ) ≤ conditionalDegreeBound δ isActive2 := Int.natCast_nonneg _
  have hak : (0 : ℤ) ≤ conditionalDegreeBound δ isActive2 * k₁ := by positivity
  have hPreliminary : ∀ q, (B q : ℤ) ≤ uniformInterpolationBound δ k₁ * B q := fun q =>
    le_mul_of_one_le_left (Int.natCast_nonneg _) (by linarith)
  have hP0 := fun n => (_root_.map_ne_zero (algebraMap ℚ L)).2 (prime_power_product_ne_zero (fun q hq => (hs q hq).ne_zero) n)
  refine ⟨θ, e', e, prodRatZPow Ps fun _ => conditionalDegreeBound δ isActive2, prodRatZPow Ps fun q => m q - conditionalDegreeBound δ isActive2 * (k₁ + 1),
    ⟨?_, log_height_place_primary_part_le hs fun q _ => ?_, log_height_place_primary_part_le hs fun q hq => ?_⟩,
    ⟨hDL, hP0 _, hP0 _, hIntegral16, he0, hNonzero⟩, fun q hq => ⟨fun T hF hT => ?_, ?_⟩⟩
  · rintro a ((⟨i, rfl⟩ | ⟨i, rfl⟩) | rfl)
    · exact ⟨(hThetaDiff i).trans_le (by exact_mod_cast hE i), log_height_coeff_le_prime_sum_bound k₁ (hE i) (fun q => (hsep i q).trans (by
        have := Nat.le_mul_of_pos_left (separationExponent δ (B q)) hδ
        rw [interpolationExponent2]
        omega)) (hHeightBound5 i)⟩
    · exact ⟨(hed i).trans_le (by exact_mod_cast hE i), log_height_coeff_le_prime_sum_bound k₁ (hE i) (fun q => by
        rw [interpolationExponent2]
        omega) (hEstimate45 i)⟩
    · exact ⟨hd, hh⟩
  · rw [abs_of_nonneg ha0]
    linarith [hPreliminary q, Int.natCast_nonneg (B q)]
  · obtain ⟨-, h1, h2⟩ := hm q hq
    rw [abs_le]
    constructor <;> linarith [hPreliminary q]
  · obtain ⟨hq', -, -, hb, hzAux, hy₀, hz₀, -⟩ := h q hq
    obtain ⟨f₁, f₂, f₃, f₄, f₅⟩ := hF
    have div : ∀ {x y : L}, algebraMap ℚ L 𝒞.D * x = y → x = y / (𝒞.D : L) := fun hxy => by
      rw [← hxy, ← eq_ratCast (algebraMap ℚ L), mul_div_cancel_left₀ _ hDL]
    have hThetaEq12 : ∀ i σ, T.exceptionRateNNReal i σ = aeval (S.ρ i σ) (θ i) := fun i σ => (f₄ i σ).1
    have hEpPrimeEval : ∀ i σ, T.ep' i σ = aeval (S.ρ i σ) (e' i) := fun i σ => (f₄ i σ).2.1
    have hSplit5 : ∀ i σ, T.z i σ = v (𝒞.extraSets i) (S.ρ i σ) := fun i σ => div (f₄ i σ).2.2
    have hEvalE : ∀ a, T.f670928 a = aeval (S.Θ a) e := fun a => (f₅ a).1
    have hBeEval : ∀ a, T.be a = v 𝒞.be (S.Θ a) := fun a => div (f₅ a).2.1
    have hScale8 : ∀ j a, T.y j a = v (𝒞.y j) (S.Θ a) := fun j a => div ((f₅ a).2.2 j)
    have evalAlgHom2 : (w q).valuation L T.vp = (w q).valuation L (q : L) ^ (conditionalDegreeBound δ isActive2 : ℤ) :=
      f₂ ▸ valuation_place_primary_part hs _ hq' hq
    have eβ : (w q).valuation L T.β = (w q).valuation L (q : L) ^ (m q - conditionalDegreeBound δ isActive2 * (k₁ + 1)) :=
      f₃ ▸ valuation_place_primary_part hs _ hq' hq
    refine valuation_le_one_of_mem T hq' hT (a := conditionalDegreeBound δ isActive2) (B := B q) (G := δ * separationExponent δ (B q))
      (N := interpolationExponent2 δ (B q)) (m := m q) ((S.thetaFiber a₀).ControlledApprox (w q)) (fun i => (S.coordinateFiber i (S.s i a₀)).ControlledApprox (w q))
      (fun i a ha => by rw [f₁]; exact S.coordinate_map_preserves_orbit ha i) (by rw [interpolationExponent2]; omega) (hm q hq).2.2
      (fun i σ => hThetaEq12 i σ ▸ (hθ i q hq).1 σ) (fun i σ => hEpPrimeEval i σ ▸ hOneLeE4 i q hq σ)
      (fun i σ => hSplit5 i σ ▸ ⟨fun hn => transfer_eval_div_valuation_upper _ hn _ _ (hz₀ i), hzAux i σ⟩) (fun i σ => ⟨fun hn => ?_, ?_⟩)
      (fun a => hEvalE a ▸ ⟨(he q hq a).1, (he q hq a).2.2⟩)
      (fun j a => hScale8 j a ▸ ⟨fun hn => transfer_eval_div_valuation_upper _ hn _ _ (hy₀ j), (hb a).2 j⟩)
      (fun a => hBeEval a ▸ ⟨fun hn => transfer_eval_div_valuation_upper _ hn _ _ (hm q hq).1, (hb a).1⟩) (valuation_at_most_pow_iff.2 evalAlgHom2.le) ?_ ?_
    · refine prod_erase_valuation_lower_bound hq' _ σ (hE i) hC₂ fun j hj => ?_
      rw [hThetaEq12, hThetaEq12]
      exact transfer_eval_sub_valuation_lower _ hn hj _ (hθ i q hq).2.2
    · refine prod_erase_valuation_lower_bound hq' _ σ (hE i) (Nat.mul_le_mul_left δ (hsep i q)) fun j hj => ?_
      rw [hThetaEq12, hThetaEq12]
      exact (not_le.1 (mt valuation_at_most_pow_iff.2 ((hθ i q hq).2.1 σ j hj.symm))).le
    · rw [ValuationLowerBound, map_mul, map_pow, evalAlgHom2, eβ, ← zpow_natCast, ← zpow_mul,
        ← zpow_add₀ (valuation_prime_ne_zero_of_over hq')]
      exact valuation_prime_zpow_antitone hq' (by push_cast; omega)
    · simp only [hEvalE]
      exact psum e q hq (he q hq)
  · rw [padic_val_prime_power_product hs _ hq]
    push_cast
    linarith [Int.sub_one_lt_floor (normalizedValue2 (w q) q (v 𝒞.be (S.Θ a₀)))]

variable {γ σ ν η ζ φ : Type} [Fintype η] [Fintype ζ] {𝒜 : MonicPolynomialData γ (σ ⊕ ν) η ζ φ} {δ k k₁ k₂ M N : ℕ}
  {D' : MvPolynomial (γ ⊕ (σ ⊕ ExtendedVariableIndex ν ζ φ δ)) ℤ} {b : Fin M → MvPolynomial (γ ⊕ (σ ⊕ ExtendedVariableIndex ν ζ φ δ)) ℤ}

theorem archimedean_values_of_frame_bounds {hNegS cN : ℕ} (exists_integer_log_deriv_relation : splittingWithHeightBounds 𝒜 δ k 𝒜.inf hNegS) (hLeading : ArchimedeanFrameBounds δ k₁ k₂ (Fintype.card η + Fintype.card ζ) cN)
    (hExistsHom : LocalCertificate (universalFrameScheme 𝒜 δ none) k₁ k₂ D' N b) : archimedeanAuxiliaryValues 𝒜 δ k N D' b (cN * (hNegS + 1)) := by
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
  have hIndexWeightEq : ∀ p ∈ Set.range θ ∪ Set.range e' ∪ {e}, p.degree < δ := fun p hp => (hInvariant.1 p hp).1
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
      (fun i => hIndexWeightEq _ (by simp)) (fun i => hIndexWeightEq _ (by simp)) (hIndexWeightEq _ (by simp)) t' fiberSumTensor hsFamily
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

namespace Sized2

theorem algebraMap_comp_parameterEval {γ ι L : Type} [Field L] [NumberField L] (c : γ → ℤ) (t : ι → ℚ) :
    (algebraMap ℚ L).comp (evalParameters c t) = evalParameters c (fun l => (t l : L)) := by
  rw [comp_parameterEval]; congr 1

theorem eval2_map_parameterEval {γ ι L : Type} [Field L] [NumberField L] (c : γ → ℤ) (t : ι → ℚ)
    (P : (MvPolynomial (γ ⊕ ι) ℤ)[X]) (x : L) :
    (P.map (evalParameters c t)).eval₂ (algebraMap ℚ L) x = evalConstraintExpr c (fun l => (t l : L)) x P := by
  rw [eval₂_map, algebraMap_comp_parameterEval]; rfl

theorem parameterEval_comp_rename_primary {γ σ ν ζ φ L : Type} [Field L] [NumberField L] {δ : ℕ} (c : γ → ℤ)
    (t : σ ⊕ ν → ℚ) (t' : σ ⊕ ExtendedVariableIndex ν ζ φ δ → ℚ) (ht : t' ∘ to_combined_input = t) :
    (evalParameters c fun l => (t' l : L)).comp
        (MvPolynomial.rename (R := ℤ) (Sum.map id (to_combined_input (ζ := ζ) (φ := φ) (δ := δ)))).toRingHom =
      (algebraMap ℚ L).comp (evalParameters c t) := by
  subst ht
  rw [algebraMap_comp_parameterEval]
  refine MvPolynomial.ringHom_ext (fun n => ?_) (fun i => ?_)
  · simp [evalParameters]
  · rcases i with g | l <;> simp [evalParameters, to_combined_input]

theorem finite_values_of_frame_bounds (hConstruction8 : PrimeValuationLogSumBound) (hConstructionAux3 : valuationBoundIffPadicVal) {g : φ} {hEqS cN : ℕ} (hS : splittingWithHeightBounds 𝒜 δ k g hEqS)
    (hN : FinitePlaceFrameBounds δ k₁ k₂ cN) (hExistsHom : LocalCertificate (universalFrameScheme 𝒜 δ (some g)) k₁ k₂ D' N b) :
    finitePlaceAuxiliaryValues 𝒜 δ k k₁ N g D' b (cN * (1 + hEqS + k)) := by
  intro J c t L _ _ _ ϑ Ps w hPoint4 hProdEq hPs
  obtain ⟨A, E, _, _, _, S, a₀, V, hΘ, hA, hE, hV0, hVJBound, hfin, -⟩ := hS J c t L ϑ hPoint4
  obtain ⟨w', hw'⟩ : ∃ w' : ℕ → pairConsistencyIndicator L, ∀ p : Nat.Primes, w' p = w p :=
    ⟨fun n => if h : n.Prime then w ⟨n, h⟩ else w ⟨2, Nat.prime_two⟩, fun p => dite_eq_left p.2⟩
  have hx : ∀ i, S.ρ i (S.s i a₀) = 𝒜.evaluatedRoot c t ϑ g i := fun i => by
    rw [← S.exceptionRateNNReal i a₀, hΘ]; exact eval2_map_parameterEval c t (𝒜.exceptionRateNNReal g i) ϑ
  obtain ⟨θ, e', e, vp, β, hS3, hRepr2, hq⟩ := hN L η ζ A E (specializeLocalPolynomialData 𝒜 g c t) S a₀ (𝒜.isActive2 g)
    (Ps.image fun p : Nat.Primes => (p : ℕ)) w' (fun q => padicValNat q V) hPoint4.field.1 hA hE
    hPoint4.published_result.2.1 (by
      intro q hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨hValuationCriterion, hyv, hValNe, hUpper2⟩ := hPs p hp
      obtain ⟨h1, h2, h3, h4, h5⟩ := hfin (w p) p hValuationCriterion
      rw [hw' p]
      refine ⟨hValuationCriterion, h1, h2, h3, h4, fun j => ?_, fun i => ?_, h5, fun hc => ⟨(hUpper2 hc).1, fun i => ?_⟩⟩
      · show (w p).valuation L (aeval (S.Θ a₀) ((𝒜.y g j).map (evalParameters c t)) / ((evalParameters c t 𝒜.D : ℚ) : L)) ≤
          (w p).valuation L (((p : ℕ) : L) ^ (0 : ℤ))
        rw [hΘ, aeval_map_div_parameterEval, zpow_zero, map_one]; exact hyv j
      · show (w p).valuation L (aeval (S.ρ i (S.s i a₀)) ((𝒜.extraSets g i).map (evalParameters c t)) /
          ((evalParameters c t 𝒜.D : ℚ) : L)) ≤ (w p).valuation L (((p : ℕ) : L) ^ (0 : ℤ))
        rw [hx i, aeval_map_div_parameterEval, zpow_zero, map_one]; exact hValNe i
      · rw [hx i]; exact (hUpper2 hc).2 i)
  have hH : (cN : ℝ) * (1 + ∑ q ∈ Ps.image (fun p : Nat.Primes => (p : ℕ)),
      ((padicValNat q V : ℝ) + 1) * Real.log q) ≤ ((cN * (1 + hEqS + k) : ℕ) : ℝ) * J := by
    have hLogLeS := hConstruction8 V (Ps.image fun p : Nat.Primes => (p : ℕ)) hV0 fun q hq => by
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hq; exact p.2
    have hsum : ∑ q ∈ Ps.image (fun p : Nat.Primes => (p : ℕ)), Real.log q ≤ k * J := by
      rw [Finset.sum_image (g := fun p : Nat.Primes => (p : ℕ)) fun a _ b _ h => Subtype.ext h]; exact hProdEq
    rw [← sub_nonneg]
    have hIndexJ := hPoint4.size.1
    have hLeading : (0 : ℝ) ≤ cN := Nat.cast_nonneg _
    have hsplit : ∑ q ∈ Ps.image (fun p : Nat.Primes => (p : ℕ)), ((padicValNat q V : ℝ) + 1) * Real.log q =
        ∑ q ∈ Ps.image (fun p : Nat.Primes => (p : ℕ)), (padicValNat q V : ℝ) * Real.log q +
          ∑ q ∈ Ps.image (fun p : Nat.Primes => (p : ℕ)), Real.log q := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun q _ => by ring
    rw [hsplit]; push_cast
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add (hLogLeS.trans hVJBound) hsum) hLeading,
      mul_le_mul_of_nonneg_left hIndexJ hLeading]
  refine ⟨finitePlaceFrameAssignment δ θ e' e vp β, fun v => ?_,
    fun h0 => hRepr2.2.2.1 (by show algebraMap ℚ L β = 0; rw [show β = 0 from h0, map_zero]),
    fun p hp => ?_, fun t' ht hY => ?_⟩
  · rcases v with ⟨i, j, k⟩ | k | j
    · fin_cases j
      · exact ((hS3.1 (θ i) (by simp)).2 k).trans hH
      · exact ((hS3.1 (e' i) (by simp)).2 k).trans hH
    · exact ((hS3.1 e (by simp)).2 k).trans hH
    · fin_cases j
      · exact hS3.2.1.trans hH
      · exact hS3.2.2.trans hH
  · have hbv : aeval (S.Θ a₀) ((𝒜.be g).map (evalParameters c t)) / ((evalParameters c t 𝒜.D : ℚ) : L) = 𝒜.normalizedBe c t ϑ g := by
      rw [hΘ]; exact aeval_map_div_parameterEval c t (𝒜.be g) 𝒜.D ϑ
    have hOBound := (hq p (Finset.mem_image_of_mem _ hp)).2
    rw [hw' p] at hOBound
    rw [← hbv]; exact hOBound
  · have hIndexWeightEq : ∀ a ∈ Set.range θ ∪ Set.range e' ∪ {e}, a.degree < δ := fun a ha => (hS3.1 a ha).1
    have hSI : (universalFrameScheme 𝒜 δ (some g)).SchemeMapAgreement (evalParameters c fun l => (t' l : L))
        ((specializeLocalPolynomialData 𝒜 g c t).fillSegmentVertices θ e' e vp β) (algebraMap ℚ L) :=
      { D := RingHom.congr_fun (parameterEval_comp_rename_primary c t t' ht) 𝒜.D
        vp := (parameterEval_frame_variable c t' (some g) (.inr (.inr 0))).trans (by rw [hY]; rfl)
        β := (parameterEval_frame_variable c t' (some g) (.inr (.inr 1))).trans (by rw [hY]; rfl)
        W := map_rename_primary_parameterEval c t t' ht 𝒜.W
        be := map_rename_primary_parameterEval c t t' ht (𝒜.be g)
        e := map_sum_coeff_mul_pow_eq_map _ _ (fun k => MvPolynomial.X (Sum.inr (auxiliaryVariable (σ := σ) (some g) (.inr (.inl k)))))
          e (hIndexWeightEq e (by simp)) fun k => (parameterEval_frame_variable c t' (some g) (.inr (.inl k))).trans (by rw [hY]; rfl)
        y := fun j => map_rename_primary_parameterEval c t t' ht (𝒜.y g j)
        exceptionRateNNReal := fun i => map_rename_primary_parameterEval c t t' ht (𝒜.exceptionRateNNReal g i)
        secondaryRate := fun i => map_rename_primary_parameterEval c t t' ht (𝒜.secondaryRate g i)
        extraSets := fun i => map_rename_primary_parameterEval c t t' ht (𝒜.extraSets g i)
        θ := fun i => map_sum_coeff_mul_pow_eq_map _ _
          (fun k => MvPolynomial.X (Sum.inr (auxiliaryVariable (σ := σ) (some g) (.inl (i, 0, k))))) (θ i) (hIndexWeightEq _ (by simp))
          fun k => (parameterEval_frame_variable c t' (some g) (.inl (i, 0, k))).trans (by rw [hY]; rfl)
        e' := fun i => map_sum_coeff_mul_pow_eq_map _ _
          (fun k => MvPolynomial.X (Sum.inr (auxiliaryVariable (σ := σ) (some g) (.inl (i, 1, k))))) (e' i) (hIndexWeightEq _ (by simp))
          fun k => (parameterEval_frame_variable c t' (some g) (.inl (i, 1, k))).trans (by rw [hY]; rfl) }
    obtain ⟨-, hC⟩ := hExistsHom L (evalParameters c fun l => (t' l : L))
    obtain ⟨hgen, hunit⟩ := hC A E ((S.fillSegmentVertices θ e' e vp β).transportSplitting hSI)
    have hMapAux18 := hgen (LocalPolynomialData.SplittingData.generalPosition_transportSplitting hSI _ hRepr2)
    have hχ : ∀ P, evalParameters c (fun l => (t' l : L)) P = ((evalParameters c t' P : ℚ) : L) := fun P => by
      rw [← algebraMap_parameterEval, eq_ratCast]
    have hDAuxiliary : evalParameters c t' D' ≠ 0 := fun h => hMapAux18 (by rw [hχ, h, Rat.cast_zero])
    obtain ⟨T, r, hSizeP, hWithin2, hr, hrange⟩ := hunit (isUnit_iff_ne_zero.mpr hMapAux18)
    refine ⟨hDAuxiliary, fun p hp a => ?_⟩
    have hGDivE := (hq p (Finset.mem_image_of_mem _ hp)).1 T (LocalPolynomialData.SplittingData.admissible_of_transportSplitting hSI _ hSizeP) hWithin2 (r a)
      (by rw [← hrange]; exact Set.mem_range_self a)
    rw [hw' p] at hGDivE
    have hra : r a = ((evalParameters c t' (b a) / evalParameters c t' D' ^ N : ℚ) : L) := by
      have h1 := hr a
      rw [hχ, hχ] at h1
      rw [Rat.cast_div, Rat.cast_pow, eq_div_iff (pow_ne_zero _ (by exact_mod_cast hDAuxiliary)), mul_comm]
      exact h1
    rw [hra] at hGDivE
    by_cases hx0 : evalParameters c t' (b a) / evalParameters c t' D' ^ N = 0
    · simp [hx0]
    · exact (hConstructionAux3 L (w p) p 0 _ (hPs p hp).1 hx0).mp hGDivE

def finitePlaceValueExponent (e : ℕ → ℕ) (G : ℕ) : ℕ := uniformInterpolationBound G G * (1 + e G + G)
def archimedeanValueExponent (e : ℕ → ℕ) (G : ℕ) : ℕ := archimedeanFrameConstant G G G * (e G + 1)

theorem uniform_finite_place_values (hConstruction8 : PrimeValuationLogSumBound) (hConstructionAux3 : valuationBoundIffPadicVal) (hDirLatticeFormula : ForwardChain) (hPairs : separatingInterpolantExists) (hBase33 : orbitIndicatorInterpolant)
    (hLift20 : combinedLocalInterpolant) {e : ℕ → ℕ} (hS : uniformSplittingBounds e) : uniformFinitePlaceValues (finitePlaceValueExponent e) := by
  intro γ σ ν η ζ φ _ _ _ _ _ 𝒜 δ k k₁ k₂ M N G g D' b hA hG hk₂ hExistsHom J c t L _ _ _ ϑ Ps w hPoint4 hsum hPs
  obtain ⟨Y, h₁, h₂⟩ := finite_values_of_frame_bounds hConstruction8 hConstructionAux3 (hS γ σ ν η ζ φ 𝒜 δ k G g hA (by omega))
    (finite_frame_bounds_of_local_inputs hDirLatticeFormula hPairs hBase33 hLift20 δ k₁ hk₂) hExistsHom J c t L ϑ Ps w hPoint4 hsum hPs
  refine ⟨Y, fun v => (h₁ v).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) (zero_le_one.trans hPoint4.size.1)), h₂⟩
  unfold finitePlaceValueExponent uniformInterpolationBound
  gcongr <;> omega

theorem uniform_archimedean_values (hA4 : archimedeanApproxInterpolant) {e : ℕ → ℕ} (hS : uniformSplittingBounds e) : uniformArchimedeanValues (archimedeanValueExponent e) := by
  intro γ σ ν η ζ φ _ _ _ _ _ 𝒜 δ k k₁ k₂ M N G D' b hA hG hk₂ hExistsHom J c t L _ _ _ ϑ τ h hPoint4 hh hy hz
  obtain ⟨Y, h₁, h₂, h₃, h₄⟩ := archimedean_values_of_frame_bounds (hS γ σ ν η ζ φ 𝒜 δ k G _ hA (by omega)) (archimedean_frame_with_explicit_bound hA4 δ k₁ k₂ _ hk₂) hExistsHom
    J c t L ϑ τ h hPoint4 hh hy hz
  have le : ((archimedeanFrameConstant δ k₂ (Fintype.card η + Fintype.card ζ) * (e G + 1) : ℕ) : ℝ) ≤ archimedeanValueExponent e G := by
    refine Nat.cast_le.2 ?_
    unfold archimedeanValueExponent archimedeanFrameConstant
    gcongr <;> omega
  exact ⟨Y, fun v => (h₁ v).trans (mul_le_mul_of_nonneg_right le (zero_le_one.trans hPoint4.size.1)), h₂, h₃, fun t' a a' =>
    ⟨(h₄ t' a a').1, fun i => ((h₄ t' a a').2 i).trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right le (by positivity)))⟩⟩

end Sized2
end ArithmeticCore.UniformSelection.Loc
