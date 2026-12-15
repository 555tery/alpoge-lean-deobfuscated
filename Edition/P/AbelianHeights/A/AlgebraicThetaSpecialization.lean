/- Reading edition
Proves that algebraic elements specialize to almost-everywhere constant analytic functions
of theta values, and builds complex points of chart subalgebras at maximal ideals
compatible with these constants.
-/

module
public import P.AbelianHeights.T.ThetaFunctionFieldRealization

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial MeasureTheory Filter ThetaFunctionField

private lemma mem_of_local_multipliers {L K : Type*} [Field L] [Field K] [Algebra L K]
    (R : Subalgebra L K) (r : K)
    (h : ∀ 𝔪 : Ideal R, 𝔪.IsMaximal → ∃ t : R, t ∉ 𝔪 ∧ r * (t : K) ∈ R) : r ∈ R := by
  let I : Ideal R :=
    { carrier := {t | r * (t : K) ∈ R}
      add_mem' := by
        intro a b ha hb
        simpa [mul_add] using R.add_mem ha hb
      zero_mem' := by simp
      smul_mem' := by
        intro c x hx
        simp only [Set.mem_ofPred_eq, smul_eq_mul, Subalgebra.coe_mul] at hx ⊢
        rw [mul_left_comm]
        exact R.mul_mem c.2 hx }
  by_contra hr
  have hI : I ≠ ⊤ := by
    intro htop
    have h1 : (1 : R) ∈ I := htop ▸ Submodule.mem_top
    exact hr (by simpa [I] using h1)
  obtain ⟨𝔪, hMaximal14, hle⟩ := Ideal.exists_le_maximal I hI
  obtain ⟨t, ht, hTMem17⟩ := h 𝔪 hMaximal14
  exact ht (hle hTMem17)

private lemma ae_const_unique {g : ℕ} {f : (Fin g → ℂ) → ℂ} {a b : ℂ}
    (ha : ∀ᵐ z, f z = a) (hb : ∀ᵐ z, f z = b) : a = b := by
  obtain ⟨z, h1, h2⟩ := (ha.and hb).exists
  exact h1.symm.trans h2

variable {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {L : Type} [Field L] {i : L →+* ℂ}
  {F : Type} [Field F] [Algebra L F] {ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F}
  {hM : 0 < M}

private lemma analytic_eval_theta_poly
    (hθ : ∀ c : ThetaCharacteristic g M, AnalyticOnNhd ℂ (fun z => thetaSeries M τ z c) Set.univ)
    (P : MvPolynomial (ThetaCharacteristic g M) L) : AnalyticOnNhd ℂ (thetaPolynomialEval2 i τ P) Set.univ := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have : thetaPolynomialEval2 i τ (MvPolynomial.C a : MvPolynomial (ThetaCharacteristic g M) L) =
        fun _ => i a :=
      funext fun z => by simp [evalThetaPolynomial]
    rw [this]
    exact analyticOnNhd_const
  | add p q hp hq =>
    have : thetaPolynomialEval2 i τ (p + q) = fun z => thetaPolynomialEval2 i τ p z + thetaPolynomialEval2 i τ q z :=
      funext fun z => thetaPolyFun_add p q z
    rw [this]
    exact hp.add hq
  | mul_X p c hp =>
    have : thetaPolynomialEval2 i τ (p * MvPolynomial.X c) =
        fun z => thetaPolynomialEval2 i τ p z * thetaSeries M τ z c := by
      funext z
      rw [thetaPolyFun_mul]
      simp [thetaPolynomialEval2, evalThetaPolynomial]
    rw [this]
    exact hp.mul (hθ c)

private lemma eventually_eval_aeval_poly (hS : AnalyticThetaCone i τ ρ) (a : thetaFunctionField hM ρ) (p : Polynomial L) :
    ∀ᶠ z in conullOpenFilter g,
      realizeSubfieldElement i τ (Polynomial.aeval a p) z = (p.map i).eval (realizeSubfieldElement i τ a z) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    filter_upwards [hp, hq, eventually_realize_add hS (Polynomial.aeval a p) (Polynomial.aeval a q)]
      with z h1 h2 h3
    rw [map_add, h3, h1, h2, Polynomial.map_add, Polynomial.eval_add]
  | monomial n c =>
    filter_upwards [eventually_realize_mul hS (algebraMap L _ c) (a ^ n),
      eventually_realize_algebraMap (hM := hM) hS c, eventually_realize_pow hS a n] with z h1 h2 h3
    rw [Polynomial.aeval_monomial, h1, h2, h3, Polynomial.map_monomial, Polynomial.eval_monomial]

private lemma ae_const_of_algebraic (hS : AnalyticThetaCone i τ ρ)
    (hθ : ∀ c : ThetaCharacteristic g M, AnalyticOnNhd ℂ (fun z => thetaSeries M τ z c) Set.univ)
    (hNull : analyticZeroSetNull) {k : thetaFunctionField hM ρ} (hk : IsAlgebraic L k) :
    ∃ w : ℂ, ∀ᵐ z, realizeSubfieldElement i τ k z = w := by
  classical
  obtain ⟨p, hp0, hpk⟩ := hk
  obtain ⟨P, Q, hQ, hPQ⟩ := exists_fraction_repr2 k
  have hRoot5 : ∀ᶠ z in conullOpenFilter g, realizeSubfieldElement i τ k z ∈ (p.map i).roots.toFinset := by
    filter_upwards [eventually_eval_aeval_poly hS k p, eventually_realize_algebraMap (hM := hM) hS 0] with z h1 h2
    rw [hpk] at h1
    rw [map_zero, map_zero] at h2
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (Polynomial.map_ne_zero hp0),
      Polynomial.IsRoot, ← h1, h2]
  let f : ℂ → (Fin g → ℂ) → ℂ := fun w z => thetaPolynomialEval2 i τ P z - w * thetaPolynomialEval2 i τ Q z
  have hf : ∀ w, AnalyticOnNhd ℂ (f w) Set.univ := fun w =>
    (analytic_eval_theta_poly hθ P).sub (analyticOnNhd_const.mul (analytic_eval_theta_poly hθ Q))
  have hDivEq2 := eventually_realize_eq_div hS hQ hPQ
  by_cases hex : ∃ w ∈ (p.map i).roots.toFinset, ∀ z, f w z = 0
  · obtain ⟨w, -, hw⟩ := hex
    refine ⟨w, ae_of_eventually_conullOpen ?_⟩
    filter_upwards [hDivEq2] with z hz
    have e : realizeSubfieldElement i τ k z = thetaPolynomialEval2 i τ P z / thetaPolynomialEval2 i τ Q z := hz.2
    rw [e, div_eq_iff hz.1]
    exact sub_eq_zero.1 (hw z)
  · push Not at hex
    have hae : ∀ w ∈ (p.map i).roots.toFinset, ∀ᵐ z, f w z ≠ 0 := fun w hw => by
      rw [ae_iff]
      simp only [ne_eq, not_not]
      exact hNull g (f w) (hf w) (hex w hw)
    have imported_bound_spec := (eventually_all_finset _).2 hae
    obtain ⟨z, hLt, hz2, hz3⟩ :=
      (imported_bound_spec.and ((ae_of_eventually_conullOpen hRoot5).and (ae_of_eventually_conullOpen hDivEq2))).exists
    refine absurd ?_ (hLt _ hz2)
    have e : realizeSubfieldElement i τ k z = thetaPolynomialEval2 i τ P z / thetaPolynomialEval2 i τ Q z := hz3.2
    simp only [f]
    rw [e, div_mul_cancel₀ _ hz3.1, sub_self]

private lemma finiteType_over_integralClosure (b : ThetaCharacteristic g M) :
    Algebra.FiniteType (integralClosure L (chartRing hM ρ b)) (chartRing hM ρ b) := by
  classical
  let gen : ThetaCharacteristic g M → chartRing hM ρ b := fun c =>
    ⟨thetaRatio2 hM ρ c / thetaRatio2 hM ρ b, Algebra.subset_adjoin (Or.inr ⟨c, rfl⟩)⟩
  have key : ∀ (x : thetaFunctionField hM ρ) (hx : x ∈ chartRing hM ρ b),
      (⟨x, hx⟩ : chartRing hM ρ b) ∈
        Algebra.adjoin (integralClosure L (chartRing hM ρ b)) (Set.range gen) := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x h =>
      rcases h with h | ⟨c, rfl⟩
      · exact Subalgebra.algebraMap_mem _
          (⟨⟨x, Algebra.subset_adjoin (Or.inl h)⟩, (isIntegral_algHom_iff
            (chartRing hM ρ b).val Subtype.val_injective).1 (isAlgebraic_iff_isIntegral.1 h)⟩ :
            integralClosure L (chartRing hM ρ b))
      · exact Algebra.subset_adjoin ⟨c, rfl⟩
    | algebraMap a =>
      exact Subalgebra.algebraMap_mem _
        (algebraMap L (integralClosure L (chartRing hM ρ b)) a)
    | add x y hx hy ihx ihy => exact Subalgebra.add_mem _ ihx ihy
    | mul x y hx hy ihx ihy => exact Subalgebra.mul_mem _ ihx ihy
  have htop : Algebra.adjoin (integralClosure L (chartRing hM ρ b)) (Set.range gen) = ⊤ :=
    eq_top_iff.2 fun x _ => key x.1 x.2
  exact ⟨⟨(Set.finite_range gen).toFinset, by rw [Set.Finite.coe_toFinset, htop]⟩⟩

private lemma exists_complex_extension_with_maximal_kernel {C R : Type} [CommRing C] [IsDomain C] [CommRing R]
    [Algebra C R] [IsJacobsonRing C] [Algebra.FiniteType C R]
    (hinv : ∀ c : C, c ≠ 0 → ∃ d : C, c * d = 1) (σ : C →+* ℂ) (𝔪 : Ideal R)
    (hMaximal14 : 𝔪.IsMaximal) :
    ∃ φ : R →+* ℂ, (∀ c, φ (algebraMap C R c) = σ c) ∧ ∀ t, φ t = 0 ↔ t ∈ 𝔪 := by
  have hSigmaInjective : Function.Injective σ := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    by_contra hc0
    obtain ⟨d, hd⟩ := hinv c hc0
    have h := congrArg σ hd
    rw [map_mul, hc, zero_mul, map_one] at h
    exact zero_ne_one h
  let : Field (R ⧸ 𝔪) := Ideal.Quotient.field 𝔪
  let : Algebra C ℂ := σ.toAlgebra
  let q : R →ₐ[C] R ⧸ 𝔪 := Ideal.Quotient.mkₐ C 𝔪
  have : Algebra.FiniteType C (R ⧸ 𝔪) :=
    Algebra.FiniteType.of_surjective q (Ideal.Quotient.mkₐ_surjective C 𝔪)
  have : Module.Finite C (R ⧸ 𝔪) := finite_of_finite_type_of_isJacobsonRing C (R ⧸ 𝔪)
  have : Algebra.IsAlgebraic C (R ⧸ 𝔪) := Algebra.IsIntegral.isAlgebraic
  have hq : ∀ c : C, algebraMap C (R ⧸ 𝔪) c = Ideal.Quotient.mk 𝔪 (algebraMap C R c) :=
    fun c => (q.commutes c).symm
  have hResInj : Function.Injective (algebraMap C (R ⧸ 𝔪)) := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    by_contra hc0
    obtain ⟨d, hd⟩ := hinv c hc0
    rw [hq, Ideal.Quotient.eq_zero_iff_mem] at hc
    apply hMaximal14.ne_top
    rw [Ideal.eq_top_iff_one]
    have h := 𝔪.mul_mem_right (algebraMap C R d) hc
    rwa [← map_mul, hd, map_one] at h
  have : Module.IsTorsionFree C (R ⧸ 𝔪) := Module.isTorsionFree_iff_algebraMap_injective.2 hResInj
  have : Module.IsTorsionFree C ℂ := Module.isTorsionFree_iff_algebraMap_injective.2 hSigmaInjective
  let ψ : (R ⧸ 𝔪) →ₐ[C] ℂ := IsAlgClosed.lift
  refine ⟨(ψ : (R ⧸ 𝔪) →+* ℂ).comp (Ideal.Quotient.mk 𝔪), fun c => ?_, fun t => ?_⟩
  · rw [RingHom.comp_apply, ← hq]
    exact ψ.commutes c
  · rw [RingHom.comp_apply, map_eq_zero_iff _ (ψ : (R ⧸ 𝔪) →+* ℂ).injective,
      Ideal.Quotient.eq_zero_iff_mem]

private lemma exists_maximal_complex_point (hS : AnalyticThetaCone i τ ρ)
    (hθ : ∀ c : ThetaCharacteristic g M, AnalyticOnNhd ℂ (fun z => thetaSeries M τ z c) Set.univ)
    (hNull : analyticZeroSetNull) (b : ThetaCharacteristic g M) (𝔪 : Ideal (chartRing hM ρ b))
    (hMaximal14 : 𝔪.IsMaximal) :
    ∃ φ : chartRing hM ρ b →+* ℂ, (∀ a : L, φ (algebraMap L (chartRing hM ρ b) a) = i a) ∧
      (∀ k : chartRing hM ρ b, IsAlgebraic L (k : thetaFunctionField hM ρ) →
        ∀ᵐ z, realizeSubfieldElement i τ (k : thetaFunctionField hM ρ) z = φ k) ∧
      ∀ t, φ t = 0 ↔ t ∈ 𝔪 := by
  classical
  have hConstMap : ∀ c : integralClosure L (chartRing hM ρ b),
      IsAlgebraic L ((c : chartRing hM ρ b) : thetaFunctionField hM ρ) := fun c =>
    (IsIntegral.map (chartRing hM ρ b).val c.2).isAlgebraic
  have hMem18 : ∀ k : chartRing hM ρ b, IsAlgebraic L (k : thetaFunctionField hM ρ) →
      IsIntegral L k :=
    fun k hk => (isIntegral_algHom_iff (chartRing hM ρ b).val Subtype.val_injective).1
      (isAlgebraic_iff_isIntegral.1 hk)
  have hinv : ∀ c : integralClosure L (chartRing hM ρ b), c ≠ 0 → ∃ d, c * d = 1 := by
    intro c hc
    have hc' : ((c : chartRing hM ρ b) : thetaFunctionField hM ρ) ≠ 0 := fun h =>
      hc (Subtype.ext (Subtype.ext h))
    have halg : IsAlgebraic L ((c : chartRing hM ρ b) : thetaFunctionField hM ρ)⁻¹ :=
      IsAlgebraic.inv_iff.2 (hConstMap c)
    let d₀ : chartRing hM ρ b := ⟨_, Algebra.subset_adjoin (Or.inl halg)⟩
    refine ⟨⟨d₀, hMem18 d₀ halg⟩, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    exact mul_inv_cancel₀ hc'
  have hconst : ∀ c : integralClosure L (chartRing hM ρ b), ∃ w : ℂ,
      ∀ᵐ z, realizeSubfieldElement i τ ((c : chartRing hM ρ b) : thetaFunctionField hM ρ) z = w :=
    fun c => ae_const_of_algebraic hS hθ hNull (hConstMap c)
  choose σf hAeEq3 using hconst
  have hLAux5 : ∀ a : L, σf (algebraMap L (integralClosure L (chartRing hM ρ b)) a) = i a :=
    fun a => ae_const_unique (hAeEq3 _) (ae_of_eventually_conullOpen (eventually_realize_algebraMap (hM := hM) hS a))
  let σ : integralClosure L (chartRing hM ρ b) →+* ℂ :=
    { toFun := σf
      map_one' := by simpa using hLAux5 1
      map_mul' := fun x y => ae_const_unique (hAeEq3 (x * y)) (by
        filter_upwards [hAeEq3 x, hAeEq3 y, ae_of_eventually_conullOpen (eventually_realize_mul hS
          ((x : chartRing hM ρ b) : thetaFunctionField hM ρ)
          ((y : chartRing hM ρ b) : thetaFunctionField hM ρ))] with z h1 h2 h3
        rw [← h1, ← h2, ← h3]
        rfl)
      map_zero' := by simpa using hLAux5 0
      map_add' := fun x y => ae_const_unique (hAeEq3 (x + y)) (by
        filter_upwards [hAeEq3 x, hAeEq3 y, ae_of_eventually_conullOpen (eventually_realize_add hS
          ((x : chartRing hM ρ b) : thetaFunctionField hM ρ)
          ((y : chartRing hM ρ b) : thetaFunctionField hM ρ))] with z h1 h2 h3
        rw [← h1, ← h2, ← h3]
        rfl) }
  have : IsJacobsonRing (integralClosure L (chartRing hM ρ b)) :=
    isJacobsonRing_of_isIntegral (R := L)
  have : Algebra.FiniteType (integralClosure L (chartRing hM ρ b)) (chartRing hM ρ b) :=
    finiteType_over_integralClosure b
  obtain ⟨φ, hPhiC, hKerEq12⟩ := exists_complex_extension_with_maximal_kernel hinv σ 𝔪 hMaximal14
  refine ⟨φ, fun a => ?_, fun k hk => ?_, hKerEq12⟩
  · rw [IsScalarTower.algebraMap_apply L (integralClosure L (chartRing hM ρ b))
      (chartRing hM ρ b) a]
    exact (hPhiC _).trans (hLAux5 a)
  · filter_upwards [hAeEq3 ⟨k, hMem18 k hk⟩] with z hz
    exact hz.trans (hPhiC ⟨k, hMem18 k hk⟩).symm

theorem algebraic_theta_specialization : analyticMemChart_of_inputs := by
  intro hAn hNull hIndep9 hPointBounds2 hLoc g
  obtain ⟨M₁, hM₁, hP⟩ := hPointBounds2 g
  obtain ⟨M₂, hM₂, hL⟩ := hLoc g
  refine ⟨M₁ * M₂, Nat.mul_pos hM₁ hM₂, ?_⟩
  intro M hM hdvd τ hτ L _ _ i y hy F _ _ ρ hρ b r ⟨H, hH, hHSpec7⟩
  have hd₁ : M₁ ∣ M := (Nat.dvd_mul_right M₁ M₂).trans hdvd
  have hd₂ : M₂ ∣ M := (Nat.dvd_mul_left M₂ M₁).trans hdvd
  have hθ : ∀ c : ThetaCharacteristic g M, AnalyticOnNhd ℂ (fun z => thetaSeries M τ z c) Set.univ :=
    hAn g M τ hτ
  have hS : AnalyticThetaCone i τ ρ :=
    ⟨hρ, fun c => differentiableOn_univ.1 (hθ c).differentiableOn, hIndep9 g M τ hτ L i⟩
  refine mem_of_local_multipliers (chartRing hM ρ b) (r : thetaFunctionField hM ρ) fun 𝔪 hMaximal14 => ?_
  obtain ⟨φ, hInjective5, hPhiBound9, hKerEq12⟩ := exists_maximal_complex_point hS hθ hNull b 𝔪 hMaximal14
  obtain ⟨z₀, hz₀, hMapCoeffZ⟩ := hP M hM hd₁ τ hτ L i y hy F ρ hρ b φ hInjective5 hPhiBound9
  have hU : IsOpen {z : Fin g → ℂ | thetaSeries M τ z b ≠ 0} :=
    isOpen_ne_fun (continuousOn_univ.1 (hθ b).continuousOn) continuous_const
  obtain ⟨s, t, hφt, hTMem17⟩ := hL M hM hd₂ τ hτ L i y hy F ρ hρ b φ z₀ hInjective5 hPhiBound9 hz₀ hMapCoeffZ r
    ⟨H, _, hU, hz₀, hH, ae_restrict_of_ae hHSpec7⟩
  refine ⟨t, fun ht => hφt ((hKerEq12 t).2 ht), ?_⟩
  rw [hTMem17]
  exact s.2

end ArithmeticCore.AbelianHeights2
