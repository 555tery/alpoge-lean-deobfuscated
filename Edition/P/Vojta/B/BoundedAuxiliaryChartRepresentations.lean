/- Reading edition
Combines filtration laws, weighted root traces, scaled expansions, distinct residue
splitting and generic descent to obtain uniformly bounded coordinate representations on
auxiliary charts.
-/

module
public import P.Vojta.U.UnramifiedPeriodReductionFramework
public import P.CoordinateModels.W.WeightSubmoduleMonotonicity

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.PeriodRepresentation
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials Polynomial

variable {γ ι : Type}

theorem comp_evalParamsVars {S T : Type} [CommRing S] [CommRing T] (f : S →+* T) (c : γ → S) (x : ι → S) :
    f.comp (evaluationHom2 c x) = evaluationHom2 (f ∘ c) (f ∘ x) :=
  MvPolynomial.ringHom_ext (fun _ => by simp [evaluationHom2]) fun i => by cases i <;> simp [evaluationHom2]

theorem vanishesOnIdeal_comp {S T : Type} [CommRing S] [CommRing T] (f : S →+* T) {I : Ideal (MvPolynomial γ ℤ)}
    {c : γ → S} (h : VanishesOnIdeal I c) : VanishesOnIdeal I (f ∘ c) := by
  have e : ∀ g : MvPolynomial γ ℤ, MvPolynomial.aeval (f ∘ c) g = f (MvPolynomial.aeval c g) := fun g => by
    induction g using MvPolynomial.induction_on with
    | C a => simp
    | add a b ha hb => simp [ha, hb]
    | mul_X a i ha => simp [ha]
  exact fun g hg => by rw [e, h g hg, map_zero]

theorem eval_monic_ne_zero_of_injective (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {Ω : Type} [Field Ω] [Algebra K Ω]
    {n : ℕ} (hn : 0 < n) (x : CoordinateFamily p ι Ω) (hx : Function.Injective (ev K (fun _ : ι => n) x)) {κ : Type}
    (e : κ → ι) (θ : ι) (he : ∀ l, e l ≠ θ) (c : γ → K) (W : Polynomial (MvPolynomial (γ ⊕ κ) ℤ))
    (hW : W.Monic) :
    W.eval₂ (evaluationHom2 (algebraMap K Ω ∘ c) fun l => (x (e l)).coeff 0) ((x θ).coeff 0) ≠ 0 := by
  classical
  let v : ι → CoordPolynomial K fun _ : ι => n := fun l => MvPolynomial.X ⟨(l, 0), hn⟩
  let h : MvPolynomial (γ ⊕ κ) ℤ →+* CoordPolynomial K fun _ : ι => n := evaluationHom2 (MvPolynomial.C ∘ c) (v ∘ e)
  let φ : CoordPolynomial K (fun _ : ι => n) →ₐ[K] Polynomial (CoordPolynomial K fun _ : ι => n) :=
    MvPolynomial.aeval fun w => if w = ⟨(θ, 0), hn⟩ then X else C (MvPolynomial.X w)
  have hφ : (φ : CoordPolynomial K (fun _ : ι => n) →+* Polynomial (CoordPolynomial K fun _ : ι => n)).comp h = C.comp h := by
    refine MvPolynomial.ringHom_ext (fun _ => by simp [h, evaluationHom2]) fun i => ?_
    rcases i with g | l
    · simp [h, evaluationHom2, φ]
    · have hNonzero : (⟨(e l, 0), hn⟩ : CoordIndex fun _ : ι => n) ≠ ⟨(θ, 0), hn⟩ := fun h' =>
        he l (congrArg (fun w : CoordIndex fun _ : ι => n => w.1.1) h')
      simp only [h, evaluationHom2, RingHom.coe_comp, Function.comp_apply, MvPolynomial.coe_eval₂Hom,
        MvPolynomial.eval₂_X, Sum.elim_inr, v]
      exact (MvPolynomial.aeval_X _ _).trans (if_neg hNonzero)
  have hQ : (φ : CoordPolynomial K (fun _ : ι => n) →+* Polynomial (CoordPolynomial K fun _ : ι => n)) (W.eval₂ h (v θ)) = W.map h := by
    rw [Polynomial.hom_eval₂, hφ, ← Polynomial.eval₂_map]
    have hX : (φ : CoordPolynomial K (fun _ : ι => n) →+* Polynomial (CoordPolynomial K fun _ : ι => n)) (v θ) = X :=
      (MvPolynomial.aeval_X _ _).trans (if_pos rfl)
    rw [hX, Polynomial.eval₂_C_X]
  have hNonzero : W.eval₂ h (v θ) ≠ 0 := fun h0 => (hW.map h).ne_zero (by rw [← hQ, h0, map_zero])
  have homogeneousEvaluation : (ev K (fun _ : ι => n) x : CoordPolynomial K (fun _ : ι => n) →+* Ω) (W.eval₂ h (v θ)) =
      W.eval₂ (evaluationHom2 (algebraMap K Ω ∘ c) fun l => (x (e l)).coeff 0) ((x θ).coeff 0) := by
    rw [Polynomial.hom_eval₂]
    congr 1
    · refine MvPolynomial.ringHom_ext (fun _ => by simp [h, evaluationHom2]) fun i => ?_
      rcases i with g | l
      · simp [h, evaluationHom2, ev]
      · simp only [h, evaluationHom2, RingHom.coe_comp, Function.comp_apply, MvPolynomial.coe_eval₂Hom,
          MvPolynomial.eval₂_X, Sum.elim_inr, v]
        exact MvPolynomial.aeval_X _ _
    · exact MvPolynomial.aeval_X _ _
  rw [← homogeneousEvaluation]
  exact (map_ne_zero_iff _ hx).2 hNonzero

def someIdx {ζ : Type} (n : ℕ) (v : CoordIndex fun _ : ζ => n) : CoordIndex fun _ : Option ζ => n :=
  ⟨(some v.1.1, v.1.2), v.2⟩

theorem someIdx_injective {ζ : Type} (n : ℕ) : Function.Injective (someIdx (ζ := ζ) n) := by
  rintro ⟨⟨a, j⟩, ha⟩ ⟨⟨b, l⟩, hb⟩ h
  simp only [someIdx, Subtype.mk.injEq, Prod.mk.injEq, Option.some.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

theorem rename_some_mem_weightAtMost (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ζ : Type} {n : ℕ} {k : ℝ}
    {R : CoordPolynomial K fun _ : ζ => n} (hR : R ∈ weightAtMost p _ K 1 k) : MvPolynomial.rename (someIdx n) R ∈
        weightAtMost p _ K 1 k := by
  classical
  refine mem_weightAtMost_iff.2 fun b hb => ?_
  rw [MvPolynomial.support_rename_of_injective (someIdx_injective n), Finset.mem_image] at hb
  obtain ⟨a, ha, rfl⟩ := hb
  refine le_of_eq_of_le ?_ (mem_weightAtMost_iff.1 hR a ha)
  rw [indexWeight, indexWeight, Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index_inj (someIdx_injective n)]
  rfl

theorem pow_pred_mul_div_pow (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 0 < n) :
    ((p ^ (n - 1) : ℕ) : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) = 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [Nat.cast_pow, ← mul_div_assoc, ← pow_succ, Nat.sub_add_cancel hn, div_self (pow_ne_zero _ hp)]

theorem X_pow_mem_weightAtMost_one2 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ζ : Type} {n : ℕ} (hn : 0 < n) (w : ζ) :
    (MvPolynomial.X ⟨(w, 0), hn⟩ : CoordPolynomial K fun _ : ζ => n) ^ p ^ (n - 1) ∈ weightAtMost p _ K 1 1 := by
  have h1 : (MvPolynomial.X ⟨(w, 0), hn⟩ : CoordPolynomial K fun _ : ζ => n) ∈ weightAtMost p _ K 1 ((p : ℝ) / (p : ℝ) ^ n) := by
    refine mem_weightAtMost_iff.2 fun a ha => le_of_eq ?_
    rw [mem_exactWeight_iff.1 (WeightBounds.X_mem_exactWeight (p := p) (K := K) 1 ⟨(w, 0), hn⟩) a ha]
    simp [coordWeight]
  have := pow_mem_weight_le h1 (p ^ (n - 1))
  rwa [pow_pred_mul_div_pow p hn] at this

theorem pow_mem_evaluatedFiltration_of_laws (additionLawsExistIff : weightedSpanLawsStatement) (p :
    ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    {η S : Type} [CommRing S] [Algebra K S] (x : η → WittVector p S) {a : ℝ} {s : S}
    (hs : s ∈ evalSpace p K n x a) (m : ℕ) : s ^ m ∈ evalSpace p K n x (m * a) := by
  obtain ⟨-, h1, hmul, -⟩ := additionLawsExistIff p K n η S x
  induction m with
  | zero => simpa using h1
  | succ m ih =>
    have := hmul _ _ _ _ ih hs
    rwa [pow_succ, show ((m + 1 : ℕ) : ℝ) * a = m * a + a by push_cast; ring]

theorem scaled_expansion_div_unit {S : Type} [CommRing S] {M : ℕ} (v : Sˣ) (ε A : S) (B Z : Fin (M + 1) → S)
    (hA : ε ^ M * A = ∑ j, B j * ε ^ (M - j)) (hDataZ : ∀ j, (v : S) * Z j = B j) :
    ε ^ M * (↑v⁻¹ * A) = ∑ j, Z j * ε ^ (M - j) := by
  have e : ∀ j, Z j = ↑v⁻¹ * B j := fun j => by rw [← hDataZ j, Units.inv_mul_cancel_left]
  simp_rw [e, mul_assoc, ← Finset.mul_sum, ← hA]
  ring

theorem lossWeight_coeff_zero_ne_zero (p : ℕ) [Fact p.Prime] {Ω : Type} [Field Ω] {N : ℕ} (ε : Fin N → WittVector p Ω)
    (h0 : ∀ i, (ε i).coeff 0 ≠ 0) (hinj : Function.Injective fun i => (ε i).coeff 0) (i : Fin N) :
    (lossWeight ε i).coeff 0 ≠ 0 := by
  have hm : (∏ j, (X - C (ε j))).map (WittVector.constantCoeff : WittVector p Ω →+* Ω) =
      ∏ j, (X - C ((ε j).coeff 0)) := by
    simp [Polynomial.map_prod]
  have e : (lossWeight ε i).coeff 0 =
      (derivative (∏ j, (X - C ((ε j).coeff 0)))).eval ((ε i).coeff 0) * (ε i).coeff 0 := by
    change WittVector.constantCoeff (lossWeight ε i) = _
    rw [lossWeight, map_mul, ← Polynomial.eval₂_hom, ← Polynomial.eval_map, ← Polynomial.derivative_map, hm]
    rfl
  rw [e]
  refine mul_ne_zero ?_ (h0 i)
  refine (Polynomial.separable_prod_X_sub_C_iff.2 hinj).eval₂_derivative_ne_zero (RingHom.id Ω) ?_
  change (∏ j, (X - C ((ε j).coeff 0))).eval ((ε i).coeff 0) = 0
  rw [Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

theorem auxiliary_chart_representation : auxiliaryChartRepresentationReduction := by
  intro additionLawsExistIff trace expansion distinct_residue_splitting hAux N M n k hn
  obtain ⟨E, k₁, hE, tr⟩ := trace N M n (k + 1) hn
  refine ⟨E, max k (k₁ + 1), hE, le_max_left _ _, ?_⟩
  intro γ σ ν ζ φ 𝒜 I τ ℬ hN hM hIdeal hτ hℬ p _ c f Q₀ hc fibre
  subst hN
  refine hAux γ σ (Option ν) (Base 𝒜.W.natDegree M ζ) φ ℬ p n c f Q₀ ((max k (k₁ + 1) : ℕ) : ℝ) hn
    hℬ.trivial ?_
  intro Ω _ _ _ x β coeffs c' hinj hD hCoeffCondition hβ
  haveI : CharP Ω p := charP_of_injective_algebraMap (algebraMap (PrimeCoordinates.PrimeFieldClosure p) Ω).injective p
  have hunit : IsUnit (evaluationHom2 c' x ℬ.D) := WittVector.isUnit_of_coeff_zero_ne_zero _ hD
  obtain ⟨u, hu, hUSpec, hf⟩ := hℬ.values (WittVector p Ω) c' x hunit
  obtain ⟨hBetaU, hUnitSpec, hFSpec⟩ := hf f
  obtain ⟨lift, hDeg, hCoeffMem, hImage⟩ := hFSpec coeffs hCoeffCondition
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
  obtain ⟨thetaRoots, hRootsSpec, hThetaInj⟩ := distinct_residue_splitting p Ω (𝒜.W.map χ) (𝒜.monic.map χ) hsep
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
  have hProductCoeff : ∀ j : Fin 𝒜.W.natDegree, (∏ i, (X - C (ε i))).coeff j = coeffs (.inl j) := fun j =>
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
  have homogeneousEvaluation : ∀ i, ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Option ζ => n) (Z' i) R' =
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
    rw [homogeneousEvaluation, hEvalQZero i, hCcScaledBetaEq i, mul_pow]
    calc cc (Z' i none) ^ p ^ (n - 1) * cc β ^ p ^ (n - 1) * ev (PrimeCoordinates.PrimeFieldClosure p) _ (normalizedZ i) R *
          (cc β ^ p ^ (n - 1))⁻¹
        = ev (PrimeCoordinates.PrimeFieldClosure p) _ (normalizedZ i) R * cc (Z' i none) ^ p ^ (n - 1) *
          (cc β ^ p ^ (n - 1) * (cc β ^ p ^ (n - 1))⁻¹) := by ring
      _ = _ := by rw [mul_inv_cancel₀ (pow_ne_zero _ hCcBetaNeZero), mul_one]
  have hEpsilonPowMulZ : ∀ i w, ε i ^ M * Z' i w = ∑ j, coeffs (.inr (.inl (w, j))) * ε i ^ (M - j) := by
    intro i w
    cases w with
    | none =>
      exact scaled_expansion_div_unit otherUnit (ε i) _ _ _
        (hExpansionSpec M ((𝒜.β f).map χ) i (Polynomial.natDegree_map_le.trans (hM f).1)) hCoeffMem
    | some w =>
      exact scaled_expansion_div_unit dUnit (ε i) _ _ _
        (hExpansionSpec M ((𝒜.z f w).map χ) i (Polynomial.natDegree_map_le.trans ((hM f).2 w))) (hDeg w)
  have key := tr p (PrimeCoordinates.PrimeFieldClosure p) (Base 𝒜.W.natDegree M ζ) (Option ζ) Ω coeffs ε Z' (fun w j =>
      .inr (.inl (w, j)))
    R' _ hwt (fun j hj => ⟨.inl ⟨j, hj⟩, hProductCoeff ⟨j, hj⟩⟩) hEpsilonPowMulZ hRWeight hy
  have hTU : cc (∑ i, lossWeight ε i ^ E) * cc (coeffs (.inr (.inr ()))) = 1 := by
    rw [← map_mul, ← hτ (WittVector p Ω) ε]
    have hProductCoeffFunEq : (fun j : Fin 𝒜.W.natDegree => (∏ i, (X - C (ε i))).coeff j) = fun j => coeffs (.inl j) :=
      funext hProductCoeff
    rw [hProductCoeffFunEq, hImage, map_one]
  obtain ⟨mono, -, hmul, hgen, -⟩ := additionLawsExistIff p (PrimeCoordinates.PrimeFieldClosure p) n (Base 𝒜.W.natDegree M ζ) Ω coeffs
  have hU : cc (coeffs (.inr (.inr ()))) ^ p ^ (n - 1) ∈ evalSpace p (PrimeCoordinates.PrimeFieldClosure p) n coeffs 1 := by
    have h0 := hgen (.inr (.inr ())) 0 hn
    have := pow_mem_evaluatedFiltration_of_laws additionLawsExistIff p (PrimeCoordinates.PrimeFieldClosure p) n coeffs h0 (p ^ (n - 1))
    rwa [one_mul, zero_add, pow_one, pow_pred_mul_div_pow p hn] at this
  refine ⟨cc (coeffs (.inr (.inr ()))) ^ p ^ (n - 1) * ((∑ i, lossWeight ε i ^ E).coeff 0 ^ p ^ (n - 1) *
    (ev (PrimeCoordinates.PrimeFieldClosure p) _ (fun l => x (.inl l)) Q₀ * (cc β ^ p ^ (n - 1))⁻¹)), ?_, ?_⟩
  · refine mono ?_ (hmul _ _ _ _ hU key)
    rw [Nat.cast_max]
    push_cast
    linarith [le_max_right (k : ℝ) (k₁ + 1)]
  · change _ = cc β ^ p ^ (n - 1) * (cc (coeffs (.inr (.inr ()))) ^ p ^ (n - 1) *
      (cc (∑ i, lossWeight ε i ^ E) ^ p ^ (n - 1) * _))
    symm
    calc cc β ^ p ^ (n - 1) * (cc (coeffs (.inr (.inr ()))) ^ p ^ (n - 1) *
          (cc (∑ i, lossWeight ε i ^ E) ^ p ^ (n - 1) *
            (ev (PrimeCoordinates.PrimeFieldClosure p) _ (fun l => x (.inl l)) Q₀ * (cc β ^ p ^ (n - 1))⁻¹)))
        = (cc (∑ i, lossWeight ε i ^ E) * cc (coeffs (.inr (.inr ())))) ^ p ^ (n - 1) *
          ev (PrimeCoordinates.PrimeFieldClosure p) _ (fun l => x (.inl l)) Q₀ * (cc β ^ p ^ (n - 1) * (cc β ^ p ^ (n - 1))⁻¹) := by
          ring
      _ = _ := by rw [hTU, one_pow, one_mul, mul_inv_cancel₀ (pow_ne_zero _ hCcBetaNeZero), mul_one]

end ArithmeticCore.V.PeriodRepresentation
