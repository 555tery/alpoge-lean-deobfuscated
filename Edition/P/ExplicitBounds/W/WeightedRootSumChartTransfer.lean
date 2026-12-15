/- Reading edition
Uses weighted sums over roots to transfer homogeneous Witt identities to reduced charts
while controlling the increased weight through a forward growth step.
-/

import P.ExplicitBounds.O.OrderedProjectiveEstimateStages
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.RingTheory.Polynomial.Vieta
import P.ExplicitBounds.G.GenericWittPointForLinearMonicEquation
import P.ExplicitBounds.B.BoundedRepresentationsOnReducedCharts
import P.ExplicitBounds.R.ReciprocalRootPolynomialCoefficients

noncomputable section
namespace ArithBounds.ProjectiveEstimates.OrderedLevels
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials Polynomial
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

private def baseCoordInclusion {σ ι ψ : Type} (n : ℕ) (v : CoordIndex fun _ : σ => n) : CoordIndex fun _ : (σ ⊕ ι) ⊕ ψ => n :=
  ⟨(.inl (.inl v.1.1), v.1.2), v.2⟩

private def chartCoordInclusion {ι φ ζ : Type} (n : ℕ) (f : φ) (v : CoordIndex fun _ : ζ => n) :
    CoordIndex fun _ : ι ⊕ (φ × ζ ⊕ φ) => n :=
  ⟨(.inr (.inl (f, v.1.1)), v.1.2), v.2⟩

private def homogeneousChartPolynomial {ι φ ζ : Type} (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 0 < n) (f : φ)
    (R : CoordPolynomial (PrimeFieldClosure p) fun _ : ζ => n) : CoordPolynomial (PrimeFieldClosure p) fun _ : ι ⊕ (φ × ζ ⊕ φ) => n :=
  MvPolynomial.X ⟨(.inr (.inr f), 0), hn⟩ ^ p ^ (n - 1) * MvPolynomial.rename (chartCoordInclusion n f) R

private theorem ev_rename {ι κ S : Type} {p : ℕ} [Fact p.Prime] [CommRing S] [Algebra (PrimeFieldClosure p) S]
    {n : ℕ} (z : CoordinateFamily p κ S) (g : CoordIndex (fun _ : ι => n) → CoordIndex fun _ : κ => n)
    (Q : CoordPolynomial (PrimeFieldClosure p) fun _ : ι => n) :
    ev (PrimeFieldClosure p) _ z (MvPolynomial.rename g Q) =
      MvPolynomial.aeval (fun v => (z (g v).1.1).coeff (g v).1.2) Q :=
  MvPolynomial.aeval_rename _ _ _

private theorem ev_homogeneous_chart_polynomial {ι φ ζ S : Type} {p : ℕ} [Fact p.Prime] [CommRing S] [Algebra (PrimeFieldClosure p) S]
    {n : ℕ} (hn : 0 < n) (x : CoordinateFamily p ι S) (Z : φ → CoordinateFamily p ζ S) (β : φ → WittVector p S) (f : φ)
    (R : CoordPolynomial (PrimeFieldClosure p) fun _ : ζ => n) :
    ev (PrimeFieldClosure p) _ (ProjectiveEstimates.MonicEquationEstimates.combinedWittPoint x Z β)
        (homogeneousChartPolynomial p hn f R) =
        leadingProduct (β f) R (Z f) := by
  rw [homogeneousChartPolynomial, map_mul, map_pow, ev_rename]
  exact congrArg₂ (· * ·) (congrArg (· ^ p ^ (n - 1)) (MvPolynomial.aeval_X _ _)) rfl

private theorem ev_base_coord_inclusion {σ ι φ ζ S : Type} {p : ℕ} [Fact p.Prime] [CommRing S] [Algebra (PrimeFieldClosure p) S]
    {n : ℕ} (x : CoordinateFamily p (σ ⊕ ι) S) (Z : φ → CoordinateFamily p ζ S) (β : φ → WittVector p S)
    (Q : CoordPolynomial (PrimeFieldClosure p) fun _ : σ => n) :
    ev (PrimeFieldClosure p) _ (ProjectiveEstimates.MonicEquationEstimates.combinedWittPoint x Z β)
        (MvPolynomial.rename (baseCoordInclusion n) Q) =
      ev (PrimeFieldClosure p) _ (fun l => x (.inl l)) Q :=
  ev_rename _ _ _

private theorem transfer_homogeneous_identity_data {γ σ ν ζ φ : Type} [Nonempty φ] {𝒜 : MonicEquationData γ (σ ⊕ ν) ζ φ}
    {I : Ideal (MvPolynomial γ ℤ)} {M E n k k' : ℕ} {τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ}
    {ℬ : MonicEquationData γ (σ ⊕ Option ν) (WittChartReduction.ReducedChartIndex 𝒜.W.natDegree M ζ) φ} (hn : 0 < n)
    (hM : ∀ f, (𝒜.β f).natDegree ≤ M ∧ ∀ i, (𝒜.z f i).natDegree ≤ M) (hInputValid : 𝒜.hasSimpleRootsOffDenominator I)
    (hτ : WittChartReduction.RepresentsRootDerivativePowerSum E τ) (hℬ : WittChartReduction.ChartReduction 𝒜 M τ ℬ)
    (tr : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (η ζ Ω : Type) [Field Ω]
      [Algebra K Ω] (x : η → WittVector p Ω) (ε : Fin 𝒜.W.natDegree → WittVector p Ω)
      (Z : Fin 𝒜.W.natDegree → ζ → WittVector p Ω) (a : ζ → Fin (M + 1) → η)
      (R : CoordPolynomial K fun _ : ζ => n), (∀ i, (WittChartReduction.rootDerivativeProduct ε i).coeff 0 ≠ 0) →
      (∀ j < 𝒜.W.natDegree, ∃ l, (∏ i, (X - C (ε i))).coeff j = x l) →
      (∀ i w, ε i ^ M * Z i w = ∑ j, x (a w j) * ε i ^ (M - j)) →
      R ∈ weightAtMost p _ K 1 ((k + 1 : ℕ) : ℝ) →
      ∑ i, (WittChartReduction.rootDerivativeProduct ε i).coeff 0 ^ (E * p ^ (n - 1)) * ev K _ (Z i) R ∈
          WittChartReduction.evaluatedFiltration p K n x k')
    {p : ℕ} [Fact p.Prime] {c : γ → WittVector p (PrimeFieldClosure p)} (hc : vanishesOnIdeal I c) {m : ℕ}
    (A : Fin m → CoordPolynomial (PrimeFieldClosure p) fun _ : σ => n) (R : Fin m → φ →
        CoordPolynomial (PrimeFieldClosure p) fun _ : ζ => n)
    (hR : ∀ i f, R i f ∈ weightAtMost p _ _ 1 k) (hh : MvPolynomial σ (PrimeFieldClosure p))
    (H : ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (PrimeFieldClosure p) S] (x : CoordinateFamily p (σ ⊕ ν) S)
      (Θ : WittVector p S) (β : φ → WittVector p S) (Z : φ → CoordinateFamily p ζ S),
      let c' := fun g => WittVector.map (algebraMap (PrimeFieldClosure p) S) (c g)
      (evalParamsAndVars c' x 𝒜.D).coeff 0 ≠ 0 → evalAtRoot c' x Θ 𝒜.W = 0 →
      (∀ f i, evalParamsAndVars c' x 𝒜.D * Z f i = evalAtRoot c' x Θ (𝒜.z f i)) →
      (∀ f, evalParamsAndVars c' x 𝒜.D * β f = evalAtRoot c' x Θ (𝒜.β f)) →
      ∃ q : Fin m → S, (∀ i f, q i = leadingProduct (β f) (R i f) (Z f)) ∧
        ev (PrimeFieldClosure p) _ (fun l => x (.inl l)) (wittFrobeniusSubstitution p (fun _ : σ => n) _ hh) =
          ∑ i, ev (PrimeFieldClosure p) _ (fun l => x (.inl l)) (A i) * q i)
    (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra (PrimeFieldClosure p) Ω] (x : CoordinateFamily p (σ ⊕ Option ν) Ω)
    (hinj : Function.Injective (ev (PrimeFieldClosure p) (fun _ : σ ⊕ Option ν => n) x))
    (hD : (evalParamsAndVars
        (fun g => WittVector.map (algebraMap (PrimeFieldClosure p) Ω) (c g)) x ℬ.D).coeff 0 ≠ 0) :
    ∃ q : Fin m → Ω, (∀ i f (wittFamily3 : CoordinateFamily p (WittChartReduction.ReducedChartIndex 𝒜.W.natDegree M ζ) Ω) (β : WittVector
        p Ω),
      (∀ w, evalParamsAndVars (fun g => WittVector.map (algebraMap (PrimeFieldClosure p) Ω) (c g)) x ℬ.D * wittFamily3 w =
        evalAtRoot (fun g => WittVector.map (algebraMap (PrimeFieldClosure p) Ω) (c g)) x 0 (ℬ.z f w)) →
      evalParamsAndVars (fun g => WittVector.map (algebraMap (PrimeFieldClosure p) Ω) (c g)) x ℬ.D * β =
        evalAtRoot (fun g => WittVector.map (algebraMap (PrimeFieldClosure p) Ω) (c g)) x 0 (ℬ.β f) →
      ∃ P ∈ weightAtMost p
          (fun _ : WittChartReduction.ReducedChartIndex 𝒜.W.natDegree M ζ => n) (PrimeFieldClosure p) 1 ((k' + 1 : ℕ) : ℝ),
        q i = leadingProduct β P wittFamily3) ∧
      ev (PrimeFieldClosure p) _ (fun l => x (.inl l)) (wittFrobeniusSubstitution p (fun _ : σ => n) _ hh) =
        ∑ i, ev (PrimeFieldClosure p) _ (fun l => x (.inl l)) (A i) * q i := by
  classical
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap (PrimeFieldClosure p) Ω).injective p
  set c' : γ → WittVector p Ω := fun g => WittVector.map (algebraMap (PrimeFieldClosure p) Ω) (c g) with hc'
  have hunit : IsUnit (evalParamsAndVars c' x ℬ.D) := WittVector.isUnit_of_coeff_zero_ne_zero _ hD
  obtain ⟨u, hu, hUSpec, hf⟩ := hℬ.values (WittVector p Ω) c' x hunit
  set cc : WittVector p Ω →+* Ω := WittVector.constantCoeff with hcc
  set x' : CoordinateFamily p (σ ⊕ ν) Ω := x ∘ Sum.map id some with hx'
  set χ := evalParamsAndVars c' x' with hχ
  set ϑ := x (.inr none) with hTheta13
  have hComp : cc.comp χ = evalParamsAndVars (cc ∘ c') (cc ∘ x') := WittChartReduction.map_comp_chart_eval cc c' x'
  have hc0 : vanishesOnIdeal I (cc ∘ c') :=
    WittChartReduction.ideal_vanishing_map (cc.comp (WittVector.map (algebraMap (PrimeCoordinates.PrimeFieldClosure p) Ω))) hc
  have hD0 : cc (χ 𝒜.D) ≠ 0 := (hUSpec.map cc).ne_zero
  have hsep : ((𝒜.W.map χ).map cc).Separable := by
    rw [Polynomial.map_map, hComp, Polynomial.separable_def]
    refine (isCoprime_iff_aeval_ne_zero_of_isAlgClosed Ω Ω _ _).2 fun a => ?_
    rw [Polynomial.coe_aeval_eq_eval, Polynomial.derivative_map, Polynomial.eval_map,
      Polynomial.eval_map]
    by_contra! h
    have hEvalDNeZero : evalParamsAndVars (cc ∘ c') (cc ∘ x') 𝒜.D ≠ 0 := by rw [← hComp]; exact hD0
    exact hInputValid Ω (cc ∘ c') (cc ∘ x') a hc0 hEvalDNeZero h.1 h.2
  obtain ⟨rootFamily, hRootsSpec, hThetaInj⟩ := WittChartReduction.distinct_residue_splitting p Ω (𝒜.W.map χ) (𝒜.monic.map χ) hsep
  have hMappedWDegree : (𝒜.W.map χ).natDegree = 𝒜.W.natDegree := 𝒜.monic.natDegree_map χ
  set Θ : Fin 𝒜.W.natDegree → WittVector p Ω := fun i => rootFamily (finCongr hMappedWDegree.symm i) with hΘ
  have hW : 𝒜.W.map χ = ∏ i, (X - C (Θ i)) :=
    hRootsSpec.trans (Fintype.prod_equiv (finCongr hMappedWDegree) _ _ fun i => rfl)
  have hCcThetaInj : Function.Injective fun i => cc (Θ i) := hThetaInj.comp (finCongr hMappedWDegree.symm).injective
  have hu0 : cc u ≠ 0 := fun h0 => by
    have := congrArg cc hu
    rw [map_mul, h0, zero_mul, map_one] at this
    exact zero_ne_one this
  have hEvalConstantNeZero : cc ((𝒜.W.map χ).eval ϑ) ≠ 0 := by
    rw [Polynomial.eval_map, Polynomial.hom_eval₂, hComp]
    have e1 : cc ∘ c' = algebraMap (PrimeCoordinates.PrimeFieldClosure p) Ω ∘ fun g => (c g).coeff 0 :=
      funext fun g => WittVector.map_coeff _ _ _
    rw [e1]
    exact WittChartReduction.monic_eval_ne_zero_of_injective_ev p (PrimeCoordinates.PrimeFieldClosure p) hn x hinj (Sum.map id some)
        (.inr none)
      (by rintro (l | l) <;> simp) (fun g => (c g).coeff 0) 𝒜.W 𝒜.monic
  have hCcProductEvalNeZero : cc ((∏ i, (X - C (Θ i))).eval ϑ * u) ≠ 0 := by
    rw [← hW, map_mul]
    exact mul_ne_zero hEvalConstantNeZero hu0
  have hu' : u * (derivative (∏ i, (X - C (Θ i)))).eval ϑ = 1 := by rw [← hW]; exact hu
  obtain ⟨hε, hZSpec10, hBSpec9⟩ := RootShiftPolynomials.transformed_roots_derivative_identity Θ ϑ u hu'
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
  have hwt : ∀ i, (WittChartReduction.rootDerivativeProduct ε i).coeff 0 ≠ 0 :=
      WittChartReduction.rootDerivativeProduct_coeff_ne_zero p ε hε0 hCcEpsilonInj
  have hDCoeffZeroNeZero : (evalParamsAndVars c' x' 𝒜.D).coeff 0 ≠ 0 := hD0
  set dUnit2 := hUSpec.unit with hDSpec
  have hDUnitEq : (dUnit2 : WittVector p Ω) = χ 𝒜.D := hUSpec.unit_spec
  have hThetaRoots : ∀ i, evalAtRoot c' x' (Θ i) 𝒜.W = 0 := fun i => by
    rw [evalAtRoot, ← Polynomial.eval_map, hW, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have hDMulZEval : ∀ j f w,
      χ 𝒜.D * (↑dUnit2⁻¹ * ((𝒜.z f w).map χ).eval (Θ j)) = evalAtRoot c' x' (Θ j) (𝒜.z f w) :=
    fun j f w => by rw [← hDUnitEq, Units.mul_inv_cancel_left, Polynomial.eval_map]; rfl
  have hDMulBetaEval : ∀ j f, χ 𝒜.D * (↑dUnit2⁻¹ * ((𝒜.β f).map χ).eval (Θ j)) = evalAtRoot c' x' (Θ j)
      (𝒜.β f) :=
    fun j f => by rw [← hDUnitEq, Units.mul_inv_cancel_left, Polynomial.eval_map]; rfl
  have H1 := fun j => H Ω x' (Θ j) (fun f => ↑dUnit2⁻¹ * ((𝒜.β f).map χ).eval (Θ j))
    (fun f w => ↑dUnit2⁻¹ * ((𝒜.z f w).map χ).eval (Θ j)) hDCoeffZeroNeZero (hThetaRoots j)
  have H2 : ∀ j, _ := fun j => H1 j (fun f w => hDMulZEval j f w) (fun f => hDMulBetaEval j f)
  choose coordValue2 hJZero hSumIdentity using H2
  have hFamilyEval : ∀ (wittFamily3 : CoordinateFamily p (WittChartReduction.ReducedChartIndex 𝒜.W.natDegree M ζ) Ω) f,
      (∀ w, evalParamsAndVars
      c' x ℬ.D * wittFamily3 w =
      evalAtRoot c' x 0 (ℬ.z f w)) →
      ∀ j : Fin 𝒜.W.natDegree, (∏ i, (X - C (ε i))).coeff j = wittFamily3 (.inl j) := by
    intro wittFamily3 f hFamilyCondition3 j
    obtain ⟨-, -, hFamilySpec10⟩ := hf f
    obtain ⟨hWEval3, -, -, -⟩ := hFamilySpec10 wittFamily3 hFamilyCondition3
    rw [hW] at hWEval3
    exact (hZSpec10 j j.2).trans (hWEval3 j).symm
  have hTU : ∀ (wittFamily3 : CoordinateFamily p (WittChartReduction.ReducedChartIndex 𝒜.W.natDegree M ζ) Ω) f,
      (∀ w, evalParamsAndVars c' x
      ℬ.D * wittFamily3 w =
      evalAtRoot c' x 0 (ℬ.z f w)) → cc (∑ i, WittChartReduction.rootDerivativeProduct ε i ^ E) * cc (wittFamily3
          (.inr (.inr ()))) = 1 := by
    intro wittFamily3 f hFamilyCondition3
    obtain ⟨-, -, hFamilySpec10⟩ := hf f
    obtain ⟨-, -, -, hEqOne⟩ := hFamilySpec10 wittFamily3 hFamilyCondition3
    rw [← map_mul, ← hτ (WittVector p Ω) ε, funext (hFamilyEval wittFamily3 f hFamilyCondition3), hEqOne, map_one]
  obtain ⟨f₀⟩ := ‹Nonempty φ›
  obtain ⟨dUnit, hDUnitEq2⟩ := hunit
  have hWittMulEq : ∀ w, evalParamsAndVars c' x ℬ.D * ((↑dUnit⁻¹ : WittVector p Ω) * evalAtRoot c' x 0
      (ℬ.z f₀ w)) =
      evalAtRoot c' x 0 (ℬ.z f₀ w) := fun w => by rw [← hDUnitEq2, Units.mul_inv_cancel_left]
  have hSumConstantNeZero : cc (∑ i, WittChartReduction.rootDerivativeProduct ε i ^ E) ≠ 0 := fun h0 => by
    have := hTU _ f₀ hWittMulEq
    rw [h0, zero_mul] at this
    exact zero_ne_one this
  have hSumConstantPow : cc (∑ i, WittChartReduction.rootDerivativeProduct ε i ^ E) ^ p ^ (n - 1) =
      ∑ j, (WittChartReduction.rootDerivativeProduct ε j).coeff 0 ^ (E * p ^ (n - 1)) := by
    rw [map_sum, sum_pow_char_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_pow, pow_mul]
    rfl
  refine ⟨fun i => (cc (∑ i, WittChartReduction.rootDerivativeProduct ε i ^ E) ^ p ^ (n - 1))⁻¹ *
    ∑ j, (WittChartReduction.rootDerivativeProduct ε j).coeff 0 ^ (E * p ^ (n - 1)) * coordValue2 j i, ?_, ?_⟩
  · intro i f wittFamily3 β hFamilyCondition3 hβ
    obtain ⟨hBetaUnit, hBetaSpec, hFamilySpec10⟩ := hf f
    obtain ⟨hWEval3, hDeg, hCoeffMem, -⟩ := hFamilySpec10 wittFamily3 hFamilyCondition3
    rw [hW] at hWEval3 hDeg hCoeffMem
    set betaUnit := hBetaUnit.unit with hValBeta
    have hEvalUnitEq : (betaUnit : WittVector p Ω) = ((𝒜.β f).map χ).eval ϑ := hBetaUnit.unit_spec
    set Z' : Fin 𝒜.W.natDegree → Option ζ → WittVector p Ω := fun j o => o.elim
      (↑betaUnit⁻¹ * ((𝒜.β f).map χ).eval (Θ j)) fun w => ↑dUnit2⁻¹ * ((𝒜.z f w).map χ).eval (Θ j) with hYDef2
    have hβ' : β = ↑dUnit2⁻¹ * ↑betaUnit := by
      have := hBetaSpec β hβ
      rw [← hDUnitEq, ← hEvalUnitEq] at this
      rw [← this, Units.inv_mul_cancel_left]
    have hBetaCoeffZero : ∀ j, (↑dUnit2⁻¹ * ((𝒜.β f).map χ).eval (Θ j) : WittVector p Ω).coeff 0 =
        (Z' j none).coeff 0 * β.coeff 0 := fun j => by
      have e : (↑dUnit2⁻¹ * ((𝒜.β f).map χ).eval (Θ j) : WittVector p Ω) = Z' j none * β := by
        simp only [hβ', hYDef2, Option.elim]
        calc (↑dUnit2⁻¹ * ((𝒜.β f).map χ).eval (Θ j) : WittVector p Ω)
            = ↑dUnit2⁻¹ * ((𝒜.β f).map χ).eval (Θ j) * (↑betaUnit⁻¹ * ↑betaUnit) := by rw [Units.inv_mul, mul_one]
          _ = _ := by ring
      rw [e, WittVector.mul_coeff_zero]
    set R' : CoordPolynomial (PrimeFieldClosure p) (fun _ : Option ζ => n) :=
      MvPolynomial.rename (WittChartReduction.someCoordIndex n) (R i f) * MvPolynomial.X ⟨(none, 0), hn⟩ ^ p ^ (n
          - 1)
      with hR'
    have hRWeight : R' ∈ weightAtMost p _ (PrimeFieldClosure p) 1 ((k + 1 : ℕ) : ℝ) := by
      push_cast
      exact mul_mem_weightAtMost (WittChartReduction.rename_some_mem_weightAtMost p _ (hR i f))
          (WittChartReduction.zeroth_coord_pow_mem_weight_one p _
          hn none)
    have hy : ∀ j, coordValue2 j i = β.coeff 0 ^ p ^ (n - 1) * ev (PrimeFieldClosure p) (fun _ : Option ζ => n) (Z' j) R' :=
        fun j => by
      have e1 : ev (PrimeFieldClosure p) (fun _ : Option ζ => n) (Z' j) R' =
          ev (PrimeFieldClosure p) (fun _ : ζ => n) (fun w => (↑dUnit2⁻¹ : WittVector p Ω) *
          ((𝒜.z f w).map χ).eval (Θ j)) (R i f) * (Z' j none).coeff 0 ^ p ^ (n - 1) := by
        rw [hR', map_mul, map_pow]
        congr 1
        · exact MvPolynomial.aeval_rename _ _ _
        · exact congrArg (· ^ p ^ (n - 1)) (MvPolynomial.aeval_X _ _)
      rw [hJZero j i f, leadingProduct, hBetaCoeffZero j, e1, mul_pow]
      ring
    have hEpsilonMulZ : ∀ j w, ε j ^ M * Z' j w = ∑ l, wittFamily3 (.inr (.inl (w, l))) * ε j ^ (M - l) := by
      intro j w
      cases w with
      | none =>
        exact RootShiftPolynomials.unit_inv_mul_power_expansion betaUnit (ε j) _ _ _
          (hBSpec9 M ((𝒜.β f).map χ) j (Polynomial.natDegree_map_le.trans (hM f).1)) hCoeffMem
      | some w =>
        exact RootShiftPolynomials.unit_inv_mul_power_expansion dUnit2 (ε j) _ _ _
          (hBSpec9 M ((𝒜.z f w).map χ) j (Polynomial.natDegree_map_le.trans ((hM f).2 w))) (hDeg w)
    have key := tr p (PrimeFieldClosure p) (WittChartReduction.ReducedChartIndex 𝒜.W.natDegree M ζ) (Option ζ) Ω wittFamily3 ε Z'
      (fun w j => .inr (.inl (w, j)))
      R' hwt (fun j hj => ⟨.inl ⟨j, hj⟩, hFamilyEval wittFamily3 f hFamilyCondition3 ⟨j, hj⟩⟩) hEpsilonMulZ hRWeight
    obtain ⟨P₁, hP₁, hMapEq⟩ := Submodule.mem_map.1 key
    refine ⟨MvPolynomial.X ⟨(.inr (.inr ()), 0), hn⟩ ^ p ^ (n - 1) * P₁, ?_, ?_⟩
    · have := mul_mem_weightAtMost (WittChartReduction.zeroth_coord_pow_mem_weight_one p (PrimeFieldClosure p) hn (.inr (.inr ()) :
        WittChartReduction.ReducedChartIndex 𝒜.W.natDegree M ζ)) hP₁
      convert this using 2
      push_cast
      ring
    · have hX : ev (PrimeFieldClosure p) (fun _ : WittChartReduction.ReducedChartIndex 𝒜.W.natDegree M ζ => n) wittFamily3
          (MvPolynomial.X ⟨(.inr (.inr ()), 0), hn⟩) = (wittFamily3 (.inr (.inr ()))).coeff 0 :=
        MvPolynomial.aeval_X _ _
      have ht : (wittFamily3 (.inr (.inr ()))).coeff 0 ^ p ^ (n - 1) =
          (cc (∑ i, WittChartReduction.rootDerivativeProduct ε i ^ E) ^ p ^ (n - 1))⁻¹ := by
        rw [← inv_pow, ← eq_inv_of_mul_eq_one_right (hTU wittFamily3 f hFamilyCondition3)]
        rfl
      rw [leadingProduct, map_mul, map_pow, hX, ht]
      erw [hMapEq]
      simp only [hy, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
  · have e : ∀ j, ev (PrimeFieldClosure p) _ (fun l => x (.inl l)) (wittFrobeniusSubstitution p (fun _ : σ => n) _ hh) =
        ∑ i, ev (PrimeFieldClosure p) _ (fun l => x (.inl l)) (A i) * coordValue2 j i := hSumIdentity
    symm
    calc ∑ i, ev (PrimeFieldClosure p) _ (fun l => x (.inl l)) (A i) *
          ((cc (∑ i, WittChartReduction.rootDerivativeProduct ε i ^ E) ^ p ^ (n - 1))⁻¹ *
          ∑ j, (WittChartReduction.rootDerivativeProduct ε j).coeff 0 ^ (E * p ^ (n - 1)) * coordValue2 j i)
        = (cc (∑ i, WittChartReduction.rootDerivativeProduct ε i ^ E) ^ p ^ (n - 1))⁻¹ *
          ∑ j, (WittChartReduction.rootDerivativeProduct ε j).coeff 0 ^ (E * p ^ (n - 1)) *
          ∑ i, ev (PrimeFieldClosure p) _ (fun l => x (.inl l)) (A i) * coordValue2 j i := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
      _ = (cc (∑ i, WittChartReduction.rootDerivativeProduct ε i ^ E) ^ p ^ (n - 1))⁻¹ *
          ∑ j, (WittChartReduction.rootDerivativeProduct ε j).coeff 0 ^ (E * p ^ (n - 1)) *
          ev (PrimeFieldClosure p) _ (fun l => x (.inl l)) (wittFrobeniusSubstitution p (fun _ : σ => n) _ hh) := by
          simp only [← e]
      _ = _ := by
          rw [← Finset.sum_mul, ← hSumConstantPow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hSumConstantNeZero), one_mul]

private theorem chart_identity_of_weighted_root_sum {γ σ ν ζ φ : Type} [Nonempty φ] {𝒜 : MonicEquationData γ (σ ⊕ ν) ζ
    φ}
    {I : Ideal (MvPolynomial γ ℤ)} {M E n k k' kt e : ℕ} {τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ}
    {ℬ : MonicEquationData γ (σ ⊕ Option ν) (WittChartReduction.ReducedChartIndex 𝒜.W.natDegree M ζ) φ} (hn : 0 < n)
        (hk : k ≤ kt)
    (hk' : k' + 1 ≤ kt)
    (hM : ∀ f, (𝒜.β f).natDegree ≤ M ∧ ∀ i, (𝒜.z f i).natDegree ≤ M) (hInputValid : 𝒜.hasSimpleRootsOffDenominator I)
    (hτ : WittChartReduction.RepresentsRootDerivativePowerSum E τ) (hℬ : WittChartReduction.ChartReduction 𝒜 M τ ℬ)
    (tr : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (η ζ Ω : Type) [Field Ω]
      [Algebra K Ω] (x : η → WittVector p Ω) (ε : Fin 𝒜.W.natDegree → WittVector p Ω)
      (Z : Fin 𝒜.W.natDegree → ζ → WittVector p Ω) (a : ζ → Fin (M + 1) → η)
      (R : CoordPolynomial K fun _ : ζ => n), (∀ i, (WittChartReduction.rootDerivativeProduct ε i).coeff 0 ≠ 0) →
      (∀ j < 𝒜.W.natDegree, ∃ l, (∏ i, (X - C (ε i))).coeff j = x l) →
      (∀ i w, ε i ^ M * Z i w = ∑ j, x (a w j) * ε i ^ (M - j)) →
      R ∈ weightAtMost p _ K 1 ((k + 1 : ℕ) : ℝ) →
      ∑ i, (WittChartReduction.rootDerivativeProduct ε i).coeff 0 ^ (E * p ^ (n - 1)) * ev K _ (Z i) R ∈
          WittChartReduction.evaluatedFiltration p K n x k')
    {p : ℕ} [Fact p.Prime] {c : γ → WittVector p (PrimeFieldClosure p)} (hc : vanishesOnIdeal I c)
    (imp : HasHomogeneousWittIdentity 𝒜 p n k e c) : HasHomogeneousWittIdentity ℬ p n kt e c := by
  obtain ⟨m, A, R, hh, h0, he, hASpec, H⟩ := imp
  have hA : ∀ i, A i ∈ weightAtMost p _ (PrimeFieldClosure p) 1 ((kt : ℕ) : ℝ) := fun i =>
    mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 (hASpec i).1 a ha).trans (Nat.cast_le.2 hk)
  rcases ProjectiveEstimates.MonicEquationEstimates.generic_witt_point_of_monic_eq_X ℬ hℬ.trivial p n hn c with
    hZeroTerm | ⟨Ω, _, _, _, x₀, Z₀, β₀, hinj, hDAux, hZZeroSpec, hβ₀, hG⟩
  · refine ⟨m, A, fun _ _ => 0, hh, h0, he, fun i => ⟨hA i, fun _ => Submodule.zero_mem _⟩, ?_⟩
    intro S _ _ _ x Θ β Z _ hD
    exact absurd (hZeroTerm S x) hD
  obtain ⟨q₀, hq₀, hQSpec⟩ :=
    transfer_homogeneous_identity_data hn hM hInputValid hτ hℬ tr hc A R (fun i f => (hASpec i).2 f) hh H Ω x₀ hinj hDAux
  choose P hP hPrimeBound using fun i f => hq₀ i f (Z₀ f) (β₀ f) (hZZeroSpec f) (hβ₀ f)
  obtain ⟨f₀⟩ := ‹Nonempty φ›
  refine ⟨m, A, P, hh, h0, he, fun i => ⟨hA i, fun f =>
    mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 (hP i f) a ha).trans (Nat.cast_le.2 hk')⟩, ?_⟩
  intro S _ _ _ x Θ β Z _ hD hΘ hZ hβ
  have key := fun G hG₀ => hG G hG₀ S x Θ Z β hD hΘ hZ hβ
  refine ⟨fun i => leadingProduct (β f₀) (P i f₀) (Z f₀), fun i f => ?_, ?_⟩
  · have := key (homogeneousChartPolynomial p hn f₀ (P i f₀) - homogeneousChartPolynomial p hn f (P i f))
      (by rw [map_sub, ev_homogeneous_chart_polynomial, ev_homogeneous_chart_polynomial, ← hPrimeBound, ← hPrimeBound, sub_self])
    rwa [map_sub, ev_homogeneous_chart_polynomial, ev_homogeneous_chart_polynomial, sub_eq_zero] at this
  · have := key (MvPolynomial.rename (baseCoordInclusion n) (wittFrobeniusSubstitution p _ _ hh) -
        ∑ i, MvPolynomial.rename (baseCoordInclusion n) (A i) * homogeneousChartPolynomial p hn f₀ (P i f₀))
      (by simp only [map_sub, map_sum, map_mul, ev_base_coord_inclusion, ev_homogeneous_chart_polynomial,
          ← hPrimeBound]; rw [hQSpec, sub_self])
    simpa only [map_sub, map_sum, map_mul, ev_base_coord_inclusion, ev_homogeneous_chart_polynomial, sub_eq_zero] using this

private theorem coeff_zero_pow2 {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] (w : WittVector p S)
    (m : ℕ) :
    (w ^ m).coeff 0 = w.coeff 0 ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, WittVector.mul_coeff_zero, ih, pow_succ]

private theorem AdmissibleGrowth.add_two_le {a : ℕ} {G : ℕ → ℕ} (hG : AdmissibleGrowth a G) (b : ℕ) : b + 2 ≤ G b := by
  have h1 : a + b + 2 ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.le_self_pow (by positivity) _
  have h2 := hG.2 b
  unfold baseGrowth at h2
  omega

private theorem AdmissibleGrowth.two_mul_add_four_le {a : ℕ} {G : ℕ → ℕ} (hG : AdmissibleGrowth a G) (b : ℕ) : 2 * b + 4 ≤ G b := by
  have h0 : 2 * b + 4 ≤ (b + 2) ^ 2 := by nlinarith
  have h1 : (b + 2) ^ 2 ≤ (a + b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have he : 2 ≤ (a + 10) ^ 2 :=
    le_trans (by norm_num) (Nat.pow_le_pow_left (show 10 ≤ a + 10 by omega) 2)
  have h2 : (a + b + 2) ^ 2 ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) he
  have h3 : (a + b + 2) ^ (a + 10) ^ 2 ≤ G b := hG.2 b
  exact h0.trans (h1.trans (h2.trans h3))

private theorem AdmissibleGrowth.monotone_iterate_index {a : ℕ} {G : ℕ → ℕ} (hG : AdmissibleGrowth a G) (b : ℕ) :
    Monotone fun i => G^[i] b := by
  refine monotone_nat_of_le_succ fun i => ?_
  rw [Function.iterate_succ_apply']
  exact (Nat.le_add_right _ 2).trans (hG.add_two_le _)

private theorem ForwardStep.succ_growth_add_succ_le {a : ℕ} {G G' : ℕ → ℕ} (h : ForwardStep a G G') (b : ℕ) :
    G (b + 1) + b + 1 ≤ G' b := by
  have hG := h.1
  have hIterateThree : G^[3] b = G (G (G b)) := rfl
  have h3 : G^[3] b ≤ G^[9] b := hG.monotone_iterate_index b (by norm_num)
  have hb1 : G (b + 1) ≤ G (G b) := hG.1 ((Nat.le_add_right _ 1).trans (hG.add_two_le b))
  have hy : G b + 2 ≤ G (G b) := hG.add_two_le _
  have hb : b + 2 ≤ G b := hG.add_two_le b
  have hd := hG.two_mul_add_four_le (G (G b))
  have := h.2 b
  omega

theorem weighted_root_sum_to_chart_transfer : weightedRootSumToChartTransfer := by
  intro a G G' hG2 hTranscendental N M n k hna hn
  obtain ⟨E, k₀, hExpPow, hE, tr⟩ := hTranscendental N M n (k + 1) hna hn
  refine ⟨E, k + k₀ + 1, ?_, hE, by omega, ?_⟩
  · have := hG2.succ_growth_add_succ_le (N + M + k)
    have e : N + M + (k + 1) = N + M + k + 1 := by omega
    rw [e] at hExpPow
    omega
  intro γ σ ν ζ φ _ _ 𝒜 I τ ℬ hN hM hInputValid hτ hℬ p _ c e hc imp
  subst hN
  refine chart_identity_of_weighted_root_sum (k' := k₀) (kt := k + k₀ + 1) hn (by omega) (by omega) hM hInputValid hτ hℬ ?_
    hc imp
  intro p _ K _ _ η ζ' Ω _ _ x ε Z b R hw hZSpec10 hBSpec9 hR
  have key := tr p K η ζ' Ω x ε Z b R hw hZSpec10 hBSpec9 hR
  convert key using 2 with i
  rw [coeff_zero_pow2, pow_mul]

end ArithBounds.ProjectiveEstimates.OrderedLevels
