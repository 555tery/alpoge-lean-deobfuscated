/- Reading edition
Combines nonvanishing at independent Witt coordinates with weight estimates to transfer
pointwise bounded representations to a uniform polynomial representation on a reduced
chart.
-/

import P.ExplicitBounds.W.WittFiltrationAndChartReductionStatements
import P.ExplicitBounds.E.EvaluatedWittFiltrationLaws
import P.ExplicitBounds.U.UniformWittRootEvaluationBound
import P.ExplicitBounds.T.TrivialChartWittDescent
import P.ExplicitBounds.R.ReciprocalRootPolynomialCoefficients
import P.ExplicitBounds.W.WittSimpleRootLiftingAndSplitting
import P.CoordinateModels.W.WeightSubmoduleMonotonicity
import P.ExplicitBounds.R.RecursiveSimpleWittRootBound
import P.ExplicitBounds.C.ClearingTeichmullerInverseDenominators
import P.ExplicitBounds.F.FilteredSumsOverPolynomialRoots
import P.ExplicitBounds.W.WittPolynomialCoefficientFormula

section

noncomputable section

namespace ArithBounds.WittChartReduction

open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials Polynomial

variable {γ ι : Type}

theorem map_comp_chart_eval {S T : Type} [CommRing S] [CommRing T] (f : S →+* T) (c : γ → S)
    (x : ι → S) : f.comp (evalParamsAndVars c x) = evalParamsAndVars (f ∘ c) (f ∘ x) :=
  MvPolynomial.ringHom_ext
      (fun _ => by simp [evalParamsAndVars]) fun i => by cases i <;> simp [evalParamsAndVars]

theorem ideal_vanishing_map {S T : Type} [CommRing S] [CommRing T] (f : S →+* T)
    {I : Ideal (MvPolynomial γ ℤ)} {c : γ → S} (h : vanishesOnIdeal I c) : vanishesOnIdeal I
        (f ∘ c) :=
  fun g hg => by
    simpa [MvPolynomial.comp_aeval_apply, Function.comp_def] using congrArg f.toIntAlgHom (h g hg)

theorem monic_eval_ne_zero_of_injective_ev (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {Ω : Type}
    [Field Ω] [Algebra K Ω] {n : ℕ} (hn : 0 < n) (x : CoordinateFamily p ι Ω)
    (hx : Function.Injective (ev K (fun _ : ι => n) x)) {κ : Type} (e : κ → ι) (θ : ι)
    (he : ∀ l, e l ≠ θ) (c : γ → K) (W : (MvPolynomial (γ ⊕ κ) ℤ)[X]) (hW : W.Monic) :
    W.eval₂ (evalParamsAndVars (algebraMap K Ω ∘ c)
        fun l => (x (e l)).coeff 0) ((x θ).coeff 0) ≠ 0 := by
  classical
  let v : ι → CoordPolynomial K fun _ : ι => n := fun l => MvPolynomial.X ⟨(l, 0), hn⟩
  let h : MvPolynomial (γ ⊕ κ) ℤ →+* CoordPolynomial K
      fun _ : ι => n := evalParamsAndVars (MvPolynomial.C ∘ c) (v ∘ e)
  let φ : CoordPolynomial K (fun _ : ι => n) →ₐ[K] (CoordPolynomial K fun _ : ι => n)[X] :=
    MvPolynomial.aeval fun w => if w = ⟨(θ, 0), hn⟩ then X else C (MvPolynomial.X w)
  have hφ : (φ : CoordPolynomial K (fun _ : ι => n) →+* (CoordPolynomial K fun _ : ι => n)[X]).comp h = C.comp h := by
    refine MvPolynomial.ringHom_ext (fun _ => by simp [h, evalParamsAndVars]) fun i => ?_
    rcases i with g | l
    · simp [h, evalParamsAndVars, φ]
    · have hNonzero : (⟨(e l, 0), hn⟩ : CoordIndex fun _ : ι => n) ≠ ⟨(θ, 0), hn⟩ := fun h' =>
        he l (congrArg (fun w : CoordIndex fun _ : ι => n => w.1.1) h')
      simp only [h, evalParamsAndVars, RingHom.coe_comp, Function.comp_apply,
          MvPolynomial.coe_eval₂Hom,
        MvPolynomial.eval₂_X, Sum.elim_inr, v]
      exact (MvPolynomial.aeval_X _ _).trans (ite_eq_right_iff.2 fun h' => (hNonzero h').elim)
  have hQ : (φ : CoordPolynomial K (fun _ : ι => n) →+* (CoordPolynomial K fun _ : ι => n)[X]) (W.eval₂ h (v θ)) =
      W.map h := by
    have hX : (φ : CoordPolynomial K (fun _ : ι => n) →+* (CoordPolynomial K fun _ : ι => n)[X]) (v θ) = X :=
      (MvPolynomial.aeval_X _ _).trans (ite_eq_left_iff.2 fun h' => (h' rfl).elim)
    rw [Polynomial.hom_eval₂, hφ, ← Polynomial.eval₂_map, hX, Polynomial.eval₂_C_X]
  have hNonzero : W.eval₂ h (v θ) ≠ 0 := fun h0 => (hW.map h).ne_zero (by rw [← hQ, h0, map_zero])
  have homogeneousEvaluation : (ev K (fun _ : ι => n) x : CoordPolynomial K (fun _ : ι => n) →+* Ω) (W.eval₂ h (v θ)) =
      W.eval₂ (evalParamsAndVars (algebraMap K Ω ∘ c) fun l => (x (e l)).coeff 0) ((x θ).coeff 0) := by
    rw [Polynomial.hom_eval₂]
    congr 1
    · refine MvPolynomial.ringHom_ext (fun _ => by simp [h, evalParamsAndVars]) fun i => ?_
      rcases i with g | l
      · simp [h, evalParamsAndVars, ev]
      · simp only [h, evalParamsAndVars, RingHom.coe_comp, Function.comp_apply,
          MvPolynomial.coe_eval₂Hom,
          MvPolynomial.eval₂_X, Sum.elim_inr, v]
        exact MvPolynomial.aeval_X _ _
    · exact MvPolynomial.aeval_X _ _
  rw [← homogeneousEvaluation]
  exact (map_ne_zero_iff _ hx).2 hNonzero

def someCoordIndex {ζ : Type} (n : ℕ) (v : CoordIndex fun _ : ζ => n) : CoordIndex fun _ : Option ζ => n :=
  ⟨(some v.1.1, v.1.2), v.2⟩

private theorem someCoordIndex_injective {ζ : Type} (n : ℕ) : Function.Injective (someCoordIndex (ζ := ζ) n) := by
  rintro ⟨⟨a, j⟩, ha⟩ ⟨⟨b, l⟩, hb⟩ h
  cases h
  rfl

theorem rename_some_mem_weightAtMost (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ζ : Type} {n : ℕ}
    {k : ℝ} {R : CoordPolynomial K fun _ : ζ => n} (hR : R ∈ weightAtMost p _ K 1 k) :
    MvPolynomial.rename (someCoordIndex n) R ∈ weightAtMost p _ K 1 k := by
  classical
  refine mem_weightAtMost_iff.2 fun b hb => ?_
  rw [MvPolynomial.support_rename_of_injective (someCoordIndex_injective n), Finset.mem_image] at hb
  obtain ⟨a, ha, rfl⟩ := hb
  refine le_of_eq_of_le ?_ (mem_weightAtMost_iff.1 hR a ha)
  rw [indexWeight, indexWeight, Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index_inj (someCoordIndex_injective n)]
  rfl

private theorem pow_mul_zeroth_weight_eq_one (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 0 < n) :
    ((p ^ (n - 1) : ℕ) : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) = 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [Nat.cast_pow, ← mul_div_assoc, ← pow_succ, Nat.sub_add_cancel hn, div_self (pow_ne_zero _ hp)]

theorem zeroth_coord_pow_mem_weight_one (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ζ : Type} {n : ℕ}
    (hn : 0 < n) (w : ζ) :
    (MvPolynomial.X ⟨(w, 0), hn⟩ : CoordPolynomial K fun _ : ζ => n) ^ p ^ (n - 1) ∈ weightAtMost p _ K 1 1 := by
  have h := pow_mem_weight_le (X_mem_weightAtMost3 p K (⟨(w, 0), hn⟩ : CoordIndex fun _ : ζ => n)) (p ^ (n - 1))
  simp only [coordWeight, zero_add, pow_one] at h
  rwa [pow_mul_zeroth_weight_eq_one p hn] at h

theorem rootDerivativeProduct_coeff_ne_zero (p : ℕ) [Fact p.Prime] {Ω : Type} [Field Ω] {N : ℕ}
    (ε : Fin N → WittVector p Ω) (h0 : ∀ i, (ε i).coeff 0 ≠ 0)
    (hinj : Function.Injective fun i => (ε i).coeff 0) (i : Fin N) :
    (rootDerivativeProduct ε i).coeff 0 ≠ 0 := by
  have e : (rootDerivativeProduct ε i).coeff 0 =
      (derivative (∏ j, (X - C ((ε j).coeff 0)))).eval ((ε i).coeff 0) * (ε i).coeff 0 := by
    change WittVector.constantCoeff (rootDerivativeProduct ε i) = _
    rw [rootDerivativeProduct, map_mul, ← Polynomial.eval₂_hom, ← Polynomial.eval_map,
      ← Polynomial.derivative_map]
    simp only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    rfl
  rw [e]
  refine mul_ne_zero ((Polynomial.separable_prod_X_sub_C_iff.2 hinj).eval₂_derivative_ne_zero
    (RingHom.id Ω) ?_) (h0 i)
  change (∏ j, (X - C ((ε j).coeff 0))).eval ((ε i).coeff 0) = 0
  rw [Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

theorem exists_bounded_reduced_representation (N M n k : ℕ) (hn : 0 < n) :
    ∃ E k' : ℕ, 0 < E ∧ k ≤ k' ∧ ∀ (γ σ ν ζ φ : Type) (𝒜 : MonicEquationData γ (σ ⊕ ν) ζ φ)
      (I : Ideal (MvPolynomial γ ℤ)) τ ℬ, 𝒜.W.natDegree = N →
      (∀ f, (𝒜.β f).natDegree ≤ M ∧ ∀ i, (𝒜.z f i).natDegree ≤ M) → 𝒜.hasSimpleRootsOffDenominator I →
          RepresentsRootDerivativePowerSum E τ →
      ChartReduction 𝒜 M τ ℬ → ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (PrimeCoordinates.PrimeFieldClosure p)) f Q₀,
      vanishesOnIdeal I c → pointwiseBoundedRepresentation 𝒜 p n k c f Q₀ →
      ∃ R' ∈ weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) 1 k', ℬ.wittEvaluationIdentity p n c f Q₀ R' := by
  obtain ⟨E, k₁, hE, trace⟩ := exists_uniform_root_filtration_bound N M n (k + 1) hn
  refine ⟨E, max k (k₁ + 1), hE, le_max_left _ _, ?_⟩
  intro γ σ ν ζ φ 𝒜 I τ ℬ hN hM hIdeal hτ hℬ p _ c f Q₀ hc fibre
  subst hN
  refine witt_coordinate_polynomial_construction γ σ (Option ν) _ φ ℬ p n c f Q₀ ((max k (k₁ + 1) : ℕ) : ℝ) hn hℬ.trivial ?_
  intro Ω _ _ _ x β coeffData c' hinj hD hFamilyAux hβ
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap (PrimeCoordinates.PrimeFieldClosure p) Ω).injective p
  obtain ⟨u, hu, hUSpec, hf⟩ :=
    hℬ.values (WittVector p Ω) c' x (WittVector.isUnit_of_coeff_zero_ne_zero _ hD)
  obtain ⟨hBetaU, hUnitSpec, hFSpec⟩ := hf f
  obtain ⟨lift, hDeg, hCoeffMem, hImage⟩ := hFSpec coeffData hFamilyAux
  let cc : WittVector p Ω →+* Ω := WittVector.constantCoeff
  let x' : CoordinateFamily p (σ ⊕ ν) Ω := x ∘ Sum.map id some
  let χ := evalParamsAndVars c' x'
  let ϑ := x (.inr none)
  have hCompChi : cc.comp χ = evalParamsAndVars (cc ∘ c') (cc ∘ x') := map_comp_chart_eval cc c' x'
  have hc0 : vanishesOnIdeal I (cc ∘ c') :=
    ideal_vanishing_map (cc.comp (WittVector.map (algebraMap (PrimeCoordinates.PrimeFieldClosure p) Ω))) hc
  have hD0 : cc (χ 𝒜.D) ≠ 0 := (hUSpec.map cc).ne_zero
  have hsep : ((𝒜.W.map χ).map cc).Separable := by
    rw [Polynomial.map_map, hCompChi, Polynomial.separable_def]
    refine (isCoprime_iff_aeval_ne_zero_of_isAlgClosed Ω Ω _ _).2 fun a => ?_
    rw [Polynomial.coe_aeval_eq_eval, Polynomial.derivative_map, Polynomial.eval_map,
      Polynomial.eval_map]
    by_contra! h
    exact hIdeal Ω (cc ∘ c') (cc ∘ x') a hc0 (by rwa [← hCompChi]) h.1 h.2
  obtain ⟨thetaRoots, hRootsSpec, hThetaInj⟩ := distinct_residue_splitting p Ω (𝒜.W.map χ) (𝒜.monic.map χ) hsep
  have hMappedWDegree : (𝒜.W.map χ).natDegree = 𝒜.W.natDegree := 𝒜.monic.natDegree_map χ
  set Θ : Fin 𝒜.W.natDegree → WittVector p Ω := fun i => thetaRoots (finCongr hMappedWDegree.symm i)
  have hW : 𝒜.W.map χ = ∏ i, (X - C (Θ i)) :=
    hRootsSpec.trans (Fintype.prod_equiv (finCongr hMappedWDegree) _ _ fun i => rfl)
  have hCcThetaInj : Function.Injective fun i => cc (Θ i) := hThetaInj.comp (finCongr hMappedWDegree.symm).injective
  have hu0 : cc u ≠ 0 := fun h0 => by simpa [h0] using congrArg cc hu
  have hCcWEvalNeZero : cc ((𝒜.W.map χ).eval ϑ) ≠ 0 := by
    rw [Polynomial.eval_map, Polynomial.hom_eval₂, hCompChi,
      show cc ∘ c' = algebraMap (PrimeCoordinates.PrimeFieldClosure p) Ω ∘ fun g => (c g).coeff 0 from
        funext fun g => WittVector.map_coeff _ _ _]
    exact monic_eval_ne_zero_of_injective_ev p (PrimeCoordinates.PrimeFieldClosure p) hn x hinj (Sum.map id some) (.inr none)
      (by rintro (l | l) <;> simp) (fun g => (c g).coeff 0) 𝒜.W 𝒜.monic
  have hCcProductEvalNeZero : cc ((∏ i, (X - C (Θ i))).eval ϑ * u) ≠ 0 := by
    rw [← hW, map_mul]
    exact mul_ne_zero hCcWEvalNeZero hu0
  obtain ⟨hε, hEpsilonSpec, hProductSpec⟩ := ArithBounds.RootShiftPolynomials.transformed_roots_derivative_identity Θ ϑ u (by rwa [← hW])
    fun h0 => hCcProductEvalNeZero (by rw [h0, map_zero])
  set ε : Fin 𝒜.W.natDegree → WittVector p Ω :=
    fun i => (∏ j ∈ Finset.univ.erase i, (ϑ - Θ j)) * u
  have hε0 : ∀ i, cc (ε i) ≠ 0 := fun i h0 => hCcProductEvalNeZero (by rw [← hε i, map_mul, h0, zero_mul])
  have hCcEpsilonInj : Function.Injective fun i => cc (ε i) := by
    intro i j hij
    have hi := congrArg cc (hε i)
    have hj := congrArg cc (hε j)
    rw [map_mul, map_sub] at hi hj
    dsimp only at hij
    exact hCcThetaInj (sub_right_inj.1 (mul_left_cancel₀ (hε0 i) (by rw [hi, hij, hj])))
  rw [hW] at lift hDeg hCoeffMem
  have hProductCoeffEq : ∀ j : Fin 𝒜.W.natDegree, (∏ i, (X - C (ε i))).coeff j = coeffData (.inl j) :=
    fun j => (hEpsilonSpec j j.2).trans (lift j).symm
  obtain ⟨R, hDIsUnit, hR⟩ := fibre Ω x' hD0
  set dUnit := hUSpec.unit
  set evalUnit := hBetaU.unit
  have hDUnitEq : (dUnit : WittVector p Ω) = χ 𝒜.D := hUSpec.unit_spec
  have hEvalUnitEq : (evalUnit : WittVector p Ω) = ((𝒜.β f).map χ).eval ϑ := hBetaU.unit_spec
  set scaledZ : Fin 𝒜.W.natDegree → CoordinateFamily p ζ Ω := fun i w => ↑dUnit⁻¹ * ((𝒜.z f w).map χ).eval (Θ i)
  set Z' : Fin 𝒜.W.natDegree → Option ζ → WittVector p Ω :=
    fun i o => o.elim (↑evalUnit⁻¹ * ((𝒜.β f).map χ).eval (Θ i)) (scaledZ i)
  have hThetaRoots : ∀ i, evalAtRoot c' x' (Θ i) 𝒜.W = 0 := fun i => by
    rw [evalAtRoot, ← Polynomial.eval_map, hW, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have hDMulScaledZ : ∀ i w, χ 𝒜.D * scaledZ i w = evalAtRoot c' x' (Θ i) (𝒜.z f w) := fun i w => by
    rw [← hDUnitEq, Units.mul_inv_cancel_left, Polynomial.eval_map]
    rfl
  have hDMulScaledBeta : ∀ i, χ 𝒜.D * (↑dUnit⁻¹ * ((𝒜.β f).map χ).eval (Θ i)) = evalAtRoot c' x' (Θ i) (𝒜.β
      f) :=
    fun i => by
      rw [← hDUnitEq, Units.mul_inv_cancel_left, Polynomial.eval_map]
      rfl
  have hβ' : β = ↑dUnit⁻¹ * ↑evalUnit := by
    have := hUnitSpec β hβ
    rw [← hDUnitEq, ← hEvalUnitEq] at this
    rw [← this, Units.inv_mul_cancel_left]
  have hCcBetaNeZero : cc β ≠ 0 := by rw [hβ']; exact ((dUnit⁻¹ * evalUnit).isUnit.map cc).ne_zero
  have hCcScaledBetaEq : ∀ i, cc (↑dUnit⁻¹ * ((𝒜.β f).map χ).eval (Θ i)) = cc (Z' i none) * cc β := fun i => by
    rw [← map_mul, hβ']
    refine congrArg cc ?_
    change _ = (↑evalUnit⁻¹ * ((𝒜.β f).map χ).eval (Θ i) : WittVector p Ω) * _
    rw [eq_comm, mul_comm, mul_assoc, Units.mul_inv_cancel_left]
  set R' : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Option ζ => n) :=
    MvPolynomial.rename (someCoordIndex n) R * MvPolynomial.X ⟨(none, 0), hn⟩ ^ p ^ (n - 1)
  have hRWeight : R' ∈ weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) 1 ((k + 1 : ℕ) : ℝ) := by
    push_cast
    exact mul_mem_weightAtMost (rename_some_mem_weightAtMost p _ hDIsUnit) (zeroth_coord_pow_mem_weight_one p _ hn none)
  have homogeneousEvaluation : ∀ i, ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Option ζ => n) (Z' i) R' =
      ev (PrimeCoordinates.PrimeFieldClosure p) _ (scaledZ i) R * cc (Z' i none) ^ p ^ (n - 1) := fun i => by
    rw [map_mul, map_pow]
    congr 1
    · exact MvPolynomial.aeval_rename _ _ _
    · exact congrArg (· ^ p ^ (n - 1)) (MvPolynomial.aeval_X _ _)
  have hy : ∀ i, ev (PrimeCoordinates.PrimeFieldClosure p) _ (fun l => x (.inl l)) Q₀ * (cc β ^ p ^ (n - 1))⁻¹ =
      ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Option ζ => n) (Z' i) R' := fun i => by
    have hQZeroEval : ev (PrimeCoordinates.PrimeFieldClosure p) _ (fun l => x (.inl l)) Q₀ =
        cc (↑dUnit⁻¹ * ((𝒜.β f).map χ).eval (Θ i)) ^ p ^ (n - 1) * ev (PrimeCoordinates.PrimeFieldClosure p) _ (scaledZ i) R :=
      hR (Θ i) _ (scaledZ i) (hThetaRoots i) (hDMulScaledZ i) (hDMulScaledBeta i)
    rw [homogeneousEvaluation, hQZeroEval, hCcScaledBetaEq i, mul_pow, mul_right_comm (_ ^ _) (cc β ^ _),
      mul_inv_cancel_right₀ (pow_ne_zero _ hCcBetaNeZero), mul_comm]
  have hEpsilonPowMulZ : ∀ i w, ε i ^ M * Z' i w = ∑ j, coeffData (.inr (.inl (w, j))) * ε i ^ (M - j) := by
    rintro i (_ | w)
    · exact ArithBounds.RootShiftPolynomials.unit_inv_mul_power_expansion evalUnit (ε i) _ _ _
        (hProductSpec M ((𝒜.β f).map χ) i (Polynomial.natDegree_map_le.trans (hM f).1)) hCoeffMem
    · exact ArithBounds.RootShiftPolynomials.unit_inv_mul_power_expansion dUnit (ε i) _ _ _
        (hProductSpec M ((𝒜.z f w).map χ) i (Polynomial.natDegree_map_le.trans ((hM f).2 w))) (hDeg w)
  have key := trace p (PrimeCoordinates.PrimeFieldClosure p) _ (Option ζ) Ω coeffData ε Z' (fun w j => .inr (.inl (w, j))) R' _
    (rootDerivativeProduct_coeff_ne_zero p ε hε0 hCcEpsilonInj) (fun j hj => ⟨.inl ⟨j, hj⟩, hProductCoeffEq ⟨j, hj⟩⟩)
    hEpsilonPowMulZ hRWeight hy
  have hTU : cc (∑ i, rootDerivativeProduct ε i ^ E) * cc (coeffData (.inr (.inr ()))) = 1 := by
    rw [← map_mul, ← hτ (WittVector p Ω) ε, funext hProductCoeffEq, hImage, map_one]
  have hU : cc (coeffData (.inr (.inr ()))) ^ p ^ (n - 1) ∈ evaluatedFiltration p
      (PrimeCoordinates.PrimeFieldClosure p) n coeffData 1 := by
    have := pow_mem2
      (witt_weight_at_most_one_generator (p := p) (PrimeCoordinates.PrimeFieldClosure p) n coeffData (.inr (.inr ())) 0 hn) (p ^ (n - 1))
    rwa [one_mul, zero_add, pow_one, pow_mul_zeroth_weight_eq_one p hn] at this
  refine ⟨_, monotone4 p (PrimeCoordinates.PrimeFieldClosure p) n coeffData ?_ (mul_mem3 hU key), ?_⟩
  · push_cast
    linarith [le_max_right (k : ℝ) (k₁ + 1)]
  · change _ = cc β ^ p ^ (n - 1) * (cc (coeffData (.inr (.inr ()))) ^ p ^ (n - 1) *
      (cc (∑ i, rootDerivativeProduct ε i ^ E) ^ p ^ (n - 1) * _))
    rw [← mul_assoc (cc (coeffData _) ^ _), ← mul_pow, mul_comm (cc (coeffData _)), hTU, one_pow, one_mul,
      mul_comm _ (cc β ^ p ^ (n - 1))⁻¹, mul_inv_cancel_left₀ (pow_ne_zero _ hCcBetaNeZero)]

end ArithBounds.WittChartReduction
