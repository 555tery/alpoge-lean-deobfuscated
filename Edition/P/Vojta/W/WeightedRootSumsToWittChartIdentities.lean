/- Reading edition
Combines weighted root sum estimates with coordinate inclusions and homogeneous evaluation
formulas to transfer Witt identities between period representations with controlled weight
growth.
-/

import P.Vojta.W.WittIdentityAndHeightTransferHypotheses
import P.Vojta.U.UnramifiedPeriodReductionAssembly
import P.Arithmetic.G.GenericWittPointForLinearEquation

noncomputable section
namespace ArithmeticCore.V.FourPointHypotheses
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials Polynomial ArithmeticCore.V ArithmeticCore.V.PeriodRepresentation
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

private def inlInlWittCoordIdx {σ ι ψ : Type} (n : ℕ) (v : CoordIndex fun _ : σ => n) : CoordIndex fun _ : (σ ⊕ ι) ⊕ ψ => n :=
  ⟨(.inl (.inl v.1.1), v.1.2), v.2⟩

private def chartWittCoordIdx {ι φ ζ : Type} (n : ℕ) (f : φ) (v : CoordIndex fun _ : ζ => n) :
    CoordIndex fun _ : ι ⊕ (φ × ζ ⊕ φ) => n :=
  ⟨(.inr (.inl (f, v.1.1)), v.1.2), v.2⟩

private def homogeneousWittPoly {ι φ ζ : Type} (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 0 < n) (f : φ)
    (R : CoordPolynomial (PrimeFieldClosure p) fun _ : ζ => n) : CoordPolynomial (PrimeFieldClosure p) fun _ : ι ⊕ (φ × ζ ⊕ φ) => n :=
  MvPolynomial.X ⟨(.inr (.inr f), 0), hn⟩ ^ p ^ (n - 1) * MvPolynomial.rename (chartWittCoordIdx n f) R

private theorem ev_rename_eq_aeval {ι κ S : Type} {p : ℕ} [Fact p.Prime] [CommRing S] [Algebra (PrimeFieldClosure p) S]
    {n : ℕ} (z : CoordinateFamily p κ S) (g : CoordIndex (fun _ : ι => n) → CoordIndex fun _ : κ => n)
    (Q : CoordPolynomial (PrimeFieldClosure p) fun _ : ι => n) :
    ev (PrimeFieldClosure p) _ z (MvPolynomial.rename g Q) =
      MvPolynomial.aeval (fun v => (z (g v).1.1).coeff (g v).1.2) Q :=
  MvPolynomial.aeval_rename _ _ _

private theorem ev_homogeneous_witt_poly {ι φ ζ S : Type} {p : ℕ} [Fact p.Prime] [CommRing S] [Algebra (PrimeFieldClosure p) S]
    {n : ℕ} (hn : 0 < n) (x : CoordinateFamily p ι S) (Z : φ → CoordinateFamily p ζ S) (β : φ → WittVector p S) (f : φ)
    (R : CoordPolynomial (PrimeFieldClosure p) fun _ : ζ => n) :
    ev (PrimeFieldClosure p) _ (ArithmeticCore.GridBoundary.appendFamily2 x Z β) (homogeneousWittPoly p hn f R) = scaledWittEval (β f) R (Z f) := by
  rw [homogeneousWittPoly, map_mul, map_pow, ev_rename_eq_aeval]
  exact congrArg₂ (· * ·) (congrArg (· ^ p ^ (n - 1)) (MvPolynomial.aeval_X _ _)) rfl

private theorem ev_rename_inl_inl_combined_witt_point {σ ι φ ζ S : Type} {p : ℕ} [Fact p.Prime] [CommRing S] [Algebra (PrimeFieldClosure p) S]
    {n : ℕ} (x : CoordinateFamily p (σ ⊕ ι) S) (Z : φ → CoordinateFamily p ζ S) (β : φ → WittVector p S)
    (Q : CoordPolynomial (PrimeFieldClosure p) fun _ : σ => n) :
    ev (PrimeFieldClosure p) _ (ArithmeticCore.GridBoundary.appendFamily2 x Z β) (MvPolynomial.rename (inlInlWittCoordIdx n) Q) =
      ev (PrimeFieldClosure p) _ (fun l => x (.inl l)) Q :=
  ev_rename_eq_aeval _ _ _

private theorem chart_transfer_evaluation {γ σ ν ζ φ : Type} [Nonempty φ] {𝒜 : PeriodRepresentation γ (σ ⊕ ν) ζ φ}
    {I : Ideal (MvPolynomial γ ℤ)} {M E n k k' : ℕ} {τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ}
    {ℬ : PeriodRepresentation γ (σ ⊕ Option ν) (Base 𝒜.W.natDegree M ζ) φ} (hn : 0 < n)
    (hM : ∀ f, (𝒜.β f).natDegree ≤ M ∧ ∀ i, (𝒜.z f i).natDegree ≤ M) (intervalProjection2 : 𝒜.Unramified2 I)
    (hτ : RepresentsLossWeightPowerSum E τ) (hℬ : IsTrivialReduction 𝒜 M τ ℬ)
    (tr : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (η ζ Ω : Type) [Field Ω]
      [Algebra K Ω] (x : η → WittVector p Ω) (ε : Fin 𝒜.W.natDegree → WittVector p Ω)
      (Z : Fin 𝒜.W.natDegree → ζ → WittVector p Ω) (a : ζ → Fin (M + 1) → η)
      (R : CoordPolynomial K fun _ : ζ => n), (∀ i, (lossWeight ε i).coeff 0 ≠ 0) →
      (∀ j < 𝒜.W.natDegree, ∃ l, (∏ i, (X - C (ε i))).coeff j = x l) →
      (∀ i w, ε i ^ M * Z i w = ∑ j, x (a w j) * ε i ^ (M - j)) →
      R ∈ weightAtMost p _ K 1 ((k + 1 : ℕ) : ℝ) →
      ∑ i, (lossWeight ε i).coeff 0 ^ (E * p ^ (n - 1)) * ev K _ (Z i) R ∈ evalSpace p K n x k')
    {p : ℕ} [Fact p.Prime] {c : γ → WittVector p (PrimeFieldClosure p)} (hc : VanishesOnIdeal I c) {m : ℕ}
    (A : Fin m → CoordPolynomial (PrimeFieldClosure p) fun _ : σ => n) (R : Fin m → φ → CoordPolynomial (PrimeFieldClosure p) fun _ : ζ => n)
    (hR : ∀ i f, R i f ∈ weightAtMost p _ _ 1 k) (hh : MvPolynomial σ (PrimeFieldClosure p))
    (H : ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (PrimeFieldClosure p) S] (x : CoordinateFamily p (σ ⊕ ν) S)
      (Θ : WittVector p S) (β : φ → WittVector p S) (Z : φ → CoordinateFamily p ζ S),
      let c' := fun g => WittVector.map (algebraMap (PrimeFieldClosure p) S) (c g)
      (evaluationHom2 c' x 𝒜.D).coeff 0 ≠ 0 → evalCoeffPoly c' x Θ 𝒜.W = 0 →
      (∀ f i, evaluationHom2 c' x 𝒜.D * Z f i = evalCoeffPoly c' x Θ (𝒜.z f i)) →
      (∀ f, evaluationHom2 c' x 𝒜.D * β f = evalCoeffPoly c' x Θ (𝒜.β f)) →
      ∃ q : Fin m → S, (∀ i f, q i = scaledWittEval (β f) (R i f) (Z f)) ∧
        ev (PrimeFieldClosure p) _ (fun l => x (.inl l)) (wittFrobeniusSubstitution p (fun _ : σ => n) _ hh) =
          ∑ i, ev (PrimeFieldClosure p) _ (fun l => x (.inl l)) (A i) * q i)
    (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra (PrimeFieldClosure p) Ω] (x : CoordinateFamily p (σ ⊕ Option ν) Ω)
    (hinj : Function.Injective (ev (PrimeFieldClosure p) (fun _ : σ ⊕ Option ν => n) x))
    (hD : (evaluationHom2 (fun g => WittVector.map (algebraMap (PrimeFieldClosure p) Ω) (c g)) x ℬ.D).coeff 0 ≠ 0) :
    ∃ q : Fin m → Ω, (∀ i f (wittFam : CoordinateFamily p (Base 𝒜.W.natDegree M ζ) Ω) (β : WittVector p Ω),
      (∀ w, evaluationHom2 (fun g => WittVector.map (algebraMap (PrimeFieldClosure p) Ω) (c g)) x ℬ.D * wittFam w =
        evalCoeffPoly (fun g => WittVector.map (algebraMap (PrimeFieldClosure p) Ω) (c g)) x 0 (ℬ.z f w)) →
      evaluationHom2 (fun g => WittVector.map (algebraMap (PrimeFieldClosure p) Ω) (c g)) x ℬ.D * β =
        evalCoeffPoly (fun g => WittVector.map (algebraMap (PrimeFieldClosure p) Ω) (c g)) x 0 (ℬ.β f) →
      ∃ P ∈ weightAtMost p (fun _ : Base 𝒜.W.natDegree M ζ => n) (PrimeFieldClosure p) 1 ((k' + 1 : ℕ) : ℝ),
        q i = scaledWittEval β P wittFam) ∧
      ev (PrimeFieldClosure p) _ (fun l => x (.inl l)) (wittFrobeniusSubstitution p (fun _ : σ => n) _ hh) =
        ∑ i, ev (PrimeFieldClosure p) _ (fun l => x (.inl l)) (A i) * q i := by
  classical
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap (PrimeFieldClosure p) Ω).injective p
  set c' : γ → WittVector p Ω := fun g => WittVector.map (algebraMap (PrimeFieldClosure p) Ω) (c g) with hc'
  have hunit : IsUnit (evaluationHom2 c' x ℬ.D) := WittVector.isUnit_of_coeff_zero_ne_zero _ hD
  obtain ⟨u, hu, hUSpec, hf⟩ := hℬ.values (WittVector p Ω) c' x hunit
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
    rw [Polynomial.coe_aeval_eq_eval, Polynomial.derivative_map, Polynomial.eval_map,
      Polynomial.eval_map]
    by_contra! h
    have hEvalNe : evaluationHom2 (cc ∘ c') (cc ∘ x') 𝒜.D ≠ 0 := by rw [← hCompEval]; exact hD0
    exact intervalProjection2 Ω (cc ∘ c') (cc ∘ x') a hc0 hEvalNe h.1 h.2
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
  obtain ⟨hε, hLower30, hUpper34⟩ := periodRepresentation_holds (WittVector p Ω) 𝒜.W.natDegree Θ ϑ u hu'
    fun h0 => hCcProductEvalNeZero (by rw [h0, map_zero])
  set ε : Fin 𝒜.W.natDegree → WittVector p Ω :=
    fun i => (∏ j ∈ Finset.univ.erase i, (ϑ - Θ j)) * u with hEpsEq3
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
  have hCoeffNe : (evaluationHom2 c' x' 𝒜.D).coeff 0 ≠ 0 := hD0
  set dUnit := hUSpec.unit with hDStandard
  have hDUnitEq : (dUnit : WittVector p Ω) = χ 𝒜.D := hUSpec.unit_spec
  have hEvalW2 : ∀ i, evalCoeffPoly c' x' (Θ i) 𝒜.W = 0 := fun i => by
    rw [evalCoeffPoly, ← Polynomial.eval_map, hW, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have hEvalZ : ∀ j f w,
      χ 𝒜.D * (↑dUnit⁻¹ * ((𝒜.z f w).map χ).eval (Θ j)) = evalCoeffPoly c' x' (Θ j) (𝒜.z f w) :=
    fun j f w => by rw [← hDUnitEq, Units.mul_inv_cancel_left, Polynomial.eval_map]; rfl
  have hEvalBeta : ∀ j f, χ 𝒜.D * (↑dUnit⁻¹ * ((𝒜.β f).map χ).eval (Θ j)) = evalCoeffPoly c' x' (Θ j) (𝒜.β f) :=
    fun j f => by rw [← hDUnitEq, Units.mul_inv_cancel_left, Polynomial.eval_map]; rfl
  have H1 := fun j => H Ω x' (Θ j) (fun f => ↑dUnit⁻¹ * ((𝒜.β f).map χ).eval (Θ j))
    (fun f w => ↑dUnit⁻¹ * ((𝒜.z f w).map χ).eval (Θ j)) hCoeffNe (hEvalW2 j)
  have H2 : ∀ j, _ := fun j => H1 j (fun f w => hEvalZ j f w) (fun f => hEvalBeta j f)
  choose coeffVals hJZero hSumIdentity using H2
  have hScaleEq : ∀ (wittFam : CoordinateFamily p (Base 𝒜.W.natDegree M ζ) Ω) f, (∀ w, evaluationHom2 c' x ℬ.D * wittFam w =
      evalCoeffPoly c' x 0 (ℬ.z f w)) →
      ∀ j : Fin 𝒜.W.natDegree, (∏ i, (X - C (ε i))).coeff j = wittFam (.inl j) := by
    intro wittFam f hFamilyCondition3 j
    obtain ⟨-, -, hFamilySpec10⟩ := hf f
    obtain ⟨hWEval3, -, -, -⟩ := hFamilySpec10 wittFam hFamilyCondition3
    rw [hW] at hWEval3
    exact (hLower30 j j.2).trans (hWEval3 j).symm
  have hTU : ∀ (wittFam : CoordinateFamily p (Base 𝒜.W.natDegree M ζ) Ω) f, (∀ w, evaluationHom2 c' x ℬ.D * wittFam w =
      evalCoeffPoly c' x 0 (ℬ.z f w)) → cc (∑ i, lossWeight ε i ^ E) * cc (wittFam (.inr (.inr ()))) = 1 := by
    intro wittFam f hFamilyCondition3
    obtain ⟨-, -, hFamilySpec10⟩ := hf f
    obtain ⟨-, -, -, hEqOne⟩ := hFamilySpec10 wittFam hFamilyCondition3
    rw [← map_mul, ← hτ (WittVector p Ω) ε, funext (hScaleEq wittFam f hFamilyCondition3), hEqOne, map_one]
  obtain ⟨f₀⟩ := ‹Nonempty φ›
  obtain ⟨unitD, hUnitEq⟩ := hunit
  have hWittMulEq : ∀ w, evaluationHom2 c' x ℬ.D * ((↑unitD⁻¹ : WittVector p Ω) * evalCoeffPoly c' x 0 (ℬ.z f₀ w)) =
      evalCoeffPoly c' x 0 (ℬ.z f₀ w) := fun w => by rw [← hUnitEq, Units.mul_inv_cancel_left]
  have hSumNe : cc (∑ i, lossWeight ε i ^ E) ≠ 0 := fun h0 => by
    have := hTU _ f₀ hWittMulEq
    rw [h0, zero_mul] at this
    exact zero_ne_one this
  have hSumPow : cc (∑ i, lossWeight ε i ^ E) ^ p ^ (n - 1) =
      ∑ j, (lossWeight ε j).coeff 0 ^ (E * p ^ (n - 1)) := by
    rw [map_sum, sum_pow_char_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_pow, pow_mul]
    rfl
  refine ⟨fun i => (cc (∑ i, lossWeight ε i ^ E) ^ p ^ (n - 1))⁻¹ *
    ∑ j, (lossWeight ε j).coeff 0 ^ (E * p ^ (n - 1)) * coeffVals j i, ?_, ?_⟩
  · intro i f wittFam β hFamilyCondition3 hβ
    obtain ⟨hBetaUnit, hBetaSpec, hFamilySpec10⟩ := hf f
    obtain ⟨hWEval3, hDeg, hCoeffMem, -⟩ := hFamilySpec10 wittFam hFamilyCondition3
    rw [hW] at hWEval3 hDeg hCoeffMem
    set betaUnit := hBetaUnit.unit with hValBeta
    have hEvalUnitEq : (betaUnit : WittVector p Ω) = ((𝒜.β f).map χ).eval ϑ := hBetaUnit.unit_spec
    set Z' : Fin 𝒜.W.natDegree → Option ζ → WittVector p Ω := fun j o => o.elim
      (↑betaUnit⁻¹ * ((𝒜.β f).map χ).eval (Θ j)) fun w => ↑dUnit⁻¹ * ((𝒜.z f w).map χ).eval (Θ j) with hYDef2
    have hβ' : β = ↑dUnit⁻¹ * ↑betaUnit := by
      have := hBetaSpec β hβ
      rw [← hDUnitEq, ← hEvalUnitEq] at this
      rw [← this, Units.inv_mul_cancel_left]
    have hBetaCoeffZero : ∀ j, (↑dUnit⁻¹ * ((𝒜.β f).map χ).eval (Θ j) : WittVector p Ω).coeff 0 =
        (Z' j none).coeff 0 * β.coeff 0 := fun j => by
      have e : (↑dUnit⁻¹ * ((𝒜.β f).map χ).eval (Θ j) : WittVector p Ω) = Z' j none * β := by
        simp only [hβ', hYDef2, Option.elim]
        calc (↑dUnit⁻¹ * ((𝒜.β f).map χ).eval (Θ j) : WittVector p Ω)
            = ↑dUnit⁻¹ * ((𝒜.β f).map χ).eval (Θ j) * (↑betaUnit⁻¹ * ↑betaUnit) := by rw [Units.inv_mul, mul_one]
          _ = _ := by ring
      rw [e, WittVector.mul_coeff_zero]
    set R' : CoordPolynomial (PrimeFieldClosure p) (fun _ : Option ζ => n) :=
      MvPolynomial.rename (someIdx n) (R i f) * MvPolynomial.X ⟨(none, 0), hn⟩ ^ p ^ (n - 1)
      with hR'
    have hRWeight : R' ∈ weightAtMost p _ (PrimeFieldClosure p) 1 ((k + 1 : ℕ) : ℝ) := by
      push_cast
      exact mul_mem_weightAtMost (rename_some_mem_weightAtMost p _ (hR i f)) (X_pow_mem_weightAtMost_one2 p _ hn none)
    have hy : ∀ j, coeffVals j i = β.coeff 0 ^ p ^ (n - 1) * ev (PrimeFieldClosure p) (fun _ : Option ζ => n) (Z' j) R' :=
        fun j => by
      have e1 : ev (PrimeFieldClosure p) (fun _ : Option ζ => n) (Z' j) R' =
          ev (PrimeFieldClosure p) (fun _ : ζ => n) (fun w => (↑dUnit⁻¹ : WittVector p Ω) *
          ((𝒜.z f w).map χ).eval (Θ j)) (R i f) * (Z' j none).coeff 0 ^ p ^ (n - 1) := by
        rw [hR', map_mul, map_pow]
        congr 1
        · exact MvPolynomial.aeval_rename _ _ _
        · exact congrArg (· ^ p ^ (n - 1)) (MvPolynomial.aeval_X _ _)
      rw [hJZero j i f, scaledWittEval, hBetaCoeffZero j, e1, mul_pow]
      ring
    have hEpsilonMulZ : ∀ j w, ε j ^ M * Z' j w = ∑ l, wittFam (.inr (.inl (w, l))) * ε j ^ (M - l) := by
      intro j w
      cases w with
      | none =>
        exact scaled_expansion_div_unit betaUnit (ε j) _ _ _
          (hUpper34 M ((𝒜.β f).map χ) j (Polynomial.natDegree_map_le.trans (hM f).1)) hCoeffMem
      | some w =>
        exact scaled_expansion_div_unit dUnit (ε j) _ _ _
          (hUpper34 M ((𝒜.z f w).map χ) j (Polynomial.natDegree_map_le.trans ((hM f).2 w))) (hDeg w)
    have key := tr p (PrimeFieldClosure p) (Base 𝒜.W.natDegree M ζ) (Option ζ) Ω wittFam ε Z'
      (fun w j => .inr (.inl (w, j)))
      R' hwt (fun j hj => ⟨.inl ⟨j, hj⟩, hScaleEq wittFam f hFamilyCondition3 ⟨j, hj⟩⟩) hEpsilonMulZ hRWeight
    obtain ⟨P₁, hP₁, hMapEq⟩ := Submodule.mem_map.1 key
    refine ⟨MvPolynomial.X ⟨(.inr (.inr ()), 0), hn⟩ ^ p ^ (n - 1) * P₁, ?_, ?_⟩
    · have := mul_mem_weightAtMost (X_pow_mem_weightAtMost_one2 p (PrimeFieldClosure p) hn (.inr (.inr ()) : Base 𝒜.W.natDegree M ζ)) hP₁
      convert this using 2
      push_cast
      ring
    · have hX : ev (PrimeFieldClosure p) (fun _ : Base 𝒜.W.natDegree M ζ => n) wittFam
          (MvPolynomial.X ⟨(.inr (.inr ()), 0), hn⟩) = (wittFam (.inr (.inr ()))).coeff 0 :=
        MvPolynomial.aeval_X _ _
      have ht : (wittFam (.inr (.inr ()))).coeff 0 ^ p ^ (n - 1) =
          (cc (∑ i, lossWeight ε i ^ E) ^ p ^ (n - 1))⁻¹ := by
        rw [← inv_pow, ← eq_inv_of_mul_eq_one_right (hTU wittFam f hFamilyCondition3)]
        rfl
      rw [scaledWittEval, map_mul, map_pow, hX, ht]
      erw [hMapEq]
      simp only [hy, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
  · have e : ∀ j, ev (PrimeFieldClosure p) _ (fun l => x (.inl l)) (wittFrobeniusSubstitution p (fun _ : σ => n) _ hh) =
        ∑ i, ev (PrimeFieldClosure p) _ (fun l => x (.inl l)) (A i) * coeffVals j i := hSumIdentity
    symm
    calc ∑ i, ev (PrimeFieldClosure p) _ (fun l => x (.inl l)) (A i) *
          ((cc (∑ i, lossWeight ε i ^ E) ^ p ^ (n - 1))⁻¹ *
          ∑ j, (lossWeight ε j).coeff 0 ^ (E * p ^ (n - 1)) * coeffVals j i)
        = (cc (∑ i, lossWeight ε i ^ E) ^ p ^ (n - 1))⁻¹ *
          ∑ j, (lossWeight ε j).coeff 0 ^ (E * p ^ (n - 1)) *
          ∑ i, ev (PrimeFieldClosure p) _ (fun l => x (.inl l)) (A i) * coeffVals j i := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
      _ = (cc (∑ i, lossWeight ε i ^ E) ^ p ^ (n - 1))⁻¹ *
          ∑ j, (lossWeight ε j).coeff 0 ^ (E * p ^ (n - 1)) *
          ev (PrimeFieldClosure p) _ (fun l => x (.inl l)) (wittFrobeniusSubstitution p (fun _ : σ => n) _ hh) := by
          simp only [← e]
      _ = _ := by
          rw [← Finset.sum_mul, ← hSumPow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hSumNe), one_mul]

private theorem transfer_homogeneous_witt_identity {γ σ ν ζ φ : Type} [Nonempty φ] {𝒜 : PeriodRepresentation γ (σ ⊕ ν) ζ φ}
    {I : Ideal (MvPolynomial γ ℤ)} {M E n k k' kt e : ℕ} {τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ}
    {ℬ : PeriodRepresentation γ (σ ⊕ Option ν) (Base 𝒜.W.natDegree M ζ) φ} (hn : 0 < n) (hk : k ≤ kt)
    (hk' : k' + 1 ≤ kt)
    (hM : ∀ f, (𝒜.β f).natDegree ≤ M ∧ ∀ i, (𝒜.z f i).natDegree ≤ M) (intervalProjection2 : 𝒜.Unramified2 I)
    (hτ : RepresentsLossWeightPowerSum E τ) (hℬ : IsTrivialReduction 𝒜 M τ ℬ)
    (tr : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (η ζ Ω : Type) [Field Ω]
      [Algebra K Ω] (x : η → WittVector p Ω) (ε : Fin 𝒜.W.natDegree → WittVector p Ω)
      (Z : Fin 𝒜.W.natDegree → ζ → WittVector p Ω) (a : ζ → Fin (M + 1) → η)
      (R : CoordPolynomial K fun _ : ζ => n), (∀ i, (lossWeight ε i).coeff 0 ≠ 0) →
      (∀ j < 𝒜.W.natDegree, ∃ l, (∏ i, (X - C (ε i))).coeff j = x l) →
      (∀ i w, ε i ^ M * Z i w = ∑ j, x (a w j) * ε i ^ (M - j)) →
      R ∈ weightAtMost p _ K 1 ((k + 1 : ℕ) : ℝ) →
      ∑ i, (lossWeight ε i).coeff 0 ^ (E * p ^ (n - 1)) * ev K _ (Z i) R ∈ evalSpace p K n x k')
    {p : ℕ} [Fact p.Prime] {c : γ → WittVector p (PrimeFieldClosure p)} (hc : VanishesOnIdeal I c)
    (imp : HasWeightedPeriodRepresentation 𝒜 p n k e c) : HasWeightedPeriodRepresentation ℬ p n kt e c := by
  obtain ⟨m, A, R, hh, h0, he, hASpec, H⟩ := imp
  have hA : ∀ i, A i ∈ weightAtMost p _ (PrimeFieldClosure p) 1 ((kt : ℕ) : ℝ) := fun i =>
    mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 (hASpec i).1 a ha).trans (Nat.cast_le.2 hk)
  rcases ArithmeticCore.GridBoundary.truncated_solution_transfer ℬ hℬ.trivial p n hn c with
    hZeroTerm | ⟨Ω, _, _, _, x₀, Z₀, β₀, hinj, hDAux, hZZeroSpec, hβ₀, hG⟩
  · refine ⟨m, A, fun _ _ => 0, hh, h0, he, fun i => ⟨hA i, fun _ => Submodule.zero_mem _⟩, ?_⟩
    intro S _ _ _ x Θ β Z _ hD
    exact absurd (hZeroTerm S x) hD
  obtain ⟨q₀, hq₀, hQSpec⟩ :=
    chart_transfer_evaluation hn hM intervalProjection2 hτ hℬ tr hc A R (fun i f => (hASpec i).2 f) hh H Ω x₀ hinj hDAux
  choose P hP hPowLe23 using fun i f => hq₀ i f (Z₀ f) (β₀ f) (hZZeroSpec f) (hβ₀ f)
  obtain ⟨f₀⟩ := ‹Nonempty φ›
  refine ⟨m, A, P, hh, h0, he, fun i => ⟨hA i, fun f =>
    mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 (hP i f) a ha).trans (Nat.cast_le.2 hk')⟩, ?_⟩
  intro S _ _ _ x Θ β Z _ hD hΘ hZ hβ
  have key := fun G hG₀ => hG G hG₀ S x Θ Z β hD hΘ hZ hβ
  refine ⟨fun i => scaledWittEval (β f₀) (P i f₀) (Z f₀), fun i f => ?_, ?_⟩
  · have := key (homogeneousWittPoly p hn f₀ (P i f₀) - homogeneousWittPoly p hn f (P i f))
      (by rw [map_sub, ev_homogeneous_witt_poly, ev_homogeneous_witt_poly, ← hPowLe23, ← hPowLe23, sub_self])
    rwa [map_sub, ev_homogeneous_witt_poly, ev_homogeneous_witt_poly, sub_eq_zero] at this
  · have := key (MvPolynomial.rename (inlInlWittCoordIdx n) (wittFrobeniusSubstitution p _ _ hh) -
        ∑ i, MvPolynomial.rename (inlInlWittCoordIdx n) (A i) * homogeneousWittPoly p hn f₀ (P i f₀))
      (by simp only [map_sub, map_sum, map_mul, ev_rename_inl_inl_combined_witt_point, ev_homogeneous_witt_poly, ← hPowLe23]; rw [hQSpec, sub_self])
    simpa only [map_sub, map_sum, map_mul, ev_rename_inl_inl_combined_witt_point, ev_homogeneous_witt_poly, sub_eq_zero] using this

private theorem pow_coeff_zero {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] (w : WittVector p S)
    (m : ℕ) :
    (w ^ m).coeff 0 = w.coeff 0 ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, WittVector.mul_coeff_zero, ih, pow_succ]

private theorem IsGrowthFunction.add_two_le2 {a : ℕ} {G : ℕ → ℕ} (hG : IsGrowthFunction a G) (b : ℕ) : b + 2 ≤ G b := by
  have h1 : a + b + 2 ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.le_self_pow (by positivity) _
  have h2 := hG.2 b
  unfold baseGrowth at h2
  omega

private theorem IsGrowthFunction.two_mul_add_four_le2 {a : ℕ} {G : ℕ → ℕ} (hG : IsGrowthFunction a G) (b : ℕ) : 2 * b + 4 ≤ G b := by
  have h0 : 2 * b + 4 ≤ (b + 2) ^ 2 := by nlinarith
  have h1 : (b + 2) ^ 2 ≤ (a + b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have he : 2 ≤ (a + 10) ^ 2 :=
    le_trans (by norm_num) (Nat.pow_le_pow_left (show 10 ≤ a + 10 by omega) 2)
  have h2 : (a + b + 2) ^ 2 ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) he
  have h3 : (a + b + 2) ^ (a + 10) ^ 2 ≤ G b := hG.2 b
  exact h0.trans (h1.trans (h2.trans h3))

private theorem IsGrowthFunction.monotone_iterate_apply {a : ℕ} {G : ℕ → ℕ} (hG : IsGrowthFunction a G) (b : ℕ) :
    Monotone fun i => G^[i] b := by
  refine monotone_nat_of_le_succ fun i => ?_
  rw [Function.iterate_succ_apply']
  exact (Nat.le_add_right _ 2).trans (hG.add_two_le2 _)

private theorem ForwardStep.apply_succ_add_succ_le {a : ℕ} {G G' : ℕ → ℕ} (h : ForwardStep a G G') (b : ℕ) :
    G (b + 1) + b + 1 ≤ G' b := by
  have hG := h.1
  have hIterateThree : G^[3] b = G (G (G b)) := rfl
  have h3 : G^[3] b ≤ G^[9] b := hG.monotone_iterate_apply b (by norm_num)
  have hb1 : G (b + 1) ≤ G (G b) := hG.1 ((Nat.le_add_right _ 1).trans (hG.add_two_le2 b))
  have hy : G b + 2 ≤ G (G b) := hG.add_two_le2 _
  have hb : b + 2 ≤ G b := hG.add_two_le2 b
  have hd := hG.two_mul_add_four_le2 (G (G b))
  have := h.2 b
  omega

theorem weighted_root_sum_to_chart_transfer : LevelDescentFromWeightedSum := by
  intro a G G' hG2 hTranscendental N M n k hna hn
  obtain ⟨E, k₀, hExpPow, hE, tr⟩ := hTranscendental N M n (k + 1) hna hn
  refine ⟨E, k + k₀ + 1, ?_, hE, by omega, ?_⟩
  · have := hG2.apply_succ_add_succ_le (N + M + k)
    have e : N + M + (k + 1) = N + M + k + 1 := by omega
    rw [e] at hExpPow
    omega
  intro γ σ ν ζ φ _ _ 𝒜 I τ ℬ hN hM intervalProjection2 hτ hℬ p _ c e hc imp
  subst hN
  refine transfer_homogeneous_witt_identity (k' := k₀) (kt := k + k₀ + 1) hn (by omega) (by omega) hM intervalProjection2 hτ hℬ ?_
    hc imp
  intro p _ K _ _ η ζ' Ω _ _ x ε Z b R hw hLower30 hUpper34 hR
  have key := tr p K η ζ' Ω x ε Z b R hw hLower30 hUpper34 hR
  convert key using 2 with i
  rw [pow_coeff_zero, pow_mul]

end ArithmeticCore.V.FourPointHypotheses
