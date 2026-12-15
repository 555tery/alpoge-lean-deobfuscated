/- Reading edition
Extends power series embeddings to fraction fields and uses valuation estimates for
algebraic elements to show that the specified constant sums of differential evaluations
vanish.
-/

module
public import P.Consequences.E.EvaluationVanishingChainSpecifications
public import P.Consequences.H.HankelRigidityReductionProof

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2
open Polynomial KaehlerDifferential IntermediateField HankelRigidityReduction

section Valuation
variable {E M : Type} [Field E] [CharZero E] [Field M] [CharZero M] [IsAlgClosed M] [Algebra E M]

private theorem valuation_inv_mul_euler_deriv_lt_one (alg : ArithmeticCore.V.TensorValuationExtension.AlgebraicLogDerivativeControl) (auxHeight2 : Derivation ℚ M M)
    {O : ValuationSubring M} (hE : ∀ a : E, algebraMap E M a ∈ O) {τ : M} (hτ : τ ≠ 0)
    (hσ : O.valuation τ⁻¹ < 1) (hD0 : ∀ a : E, auxHeight2 (algebraMap E M a) = 0) (hDTau2 : auxHeight2 τ = τ) {m : M}
    (hm : m ∈ O) (halg : IsAlgebraic E⟮τ⟯ m) : O.valuation (τ⁻¹ * auxHeight2 m) < 1 := by
  obtain ⟨candidates, hXiSpec, himp⟩ := alg M O (fun q => by rw [← map_ratCast (algebraMap E M)]; exact hE q)
    (E⟮τ⟯.restrictScalars ℚ) m halg
  have hModelFalse : ArithmeticCore.V.TensorValuationExtension.LogDerivBounded O False auxHeight2 m := himp False auxHeight2 fun z hz =>
    ⟨(O.valuation_le_one_iff _).2
      (log_derivative_mem_of_mem_adjoin hE hσ hτ auxHeight2 hD0 hDTau2 ((mem_restrictScalars ℚ).1 (hXiSpec z hz))),
      False.elim⟩
  by_cases hm0 : m = 0
  · simp [hm0]
  have hd : τ⁻¹ * auxHeight2 m = τ⁻¹ * (auxHeight2 m / m * m) := by rw [div_mul_cancel₀ _ hm0]
  rw [hd, map_mul, map_mul]
  have h1 := hModelFalse.1
  have h2 := (O.valuation_le_one_iff _).2 hm
  calc _ ≤ O.valuation τ⁻¹ * (1 * 1) := by gcongr
    _ < 1 := by simpa using hσ

end Valuation

section Term
variable {F K : Type} [Field F] [Field K] [Algebra F K] (𝓑 : IntegralBasisData F K)
  {E : Type} [Field E] {M : Type} [Field M] [Algebra E M]

private def powerSeriesFieldEmbedding (ιM : PowerSeries E →ₐ[E] M) (hι : Function.Injective ιM)
    {Q : ValuationSubring K} (φ : Q →+* PowerSeries E) (hinj : Function.Injective φ) : K →+* M :=
  IsFractionRing.lift (g := (ιM : PowerSeries E →+* M).comp φ) fun _ _ h => hinj (hι h)

private theorem extend_endo_apply_subring (ιM : PowerSeries E →ₐ[E] M) (hι : Function.Injective ιM)
    {Q : ValuationSubring K} (φ : Q →+* PowerSeries E) (hinj : Function.Injective φ) (f : Q) :
    powerSeriesFieldEmbedding ιM hι φ hinj (f : K) = ιM (φ f) :=
  IsFractionRing.lift_algebraMap (g := (ιM : PowerSeries E →+* M).comp φ) _ f

private theorem extend_endo_algebra_map [Algebra F E] (ιM : PowerSeries E →ₐ[E] M)
    (hι : Function.Injective ιM) {Q : ValuationSubring K} (φ : Q →+* PowerSeries E)
    (hinj : Function.Injective φ)
    (hc : ∀ c (h : algebraMap F K c ∈ Q), φ ⟨_, h⟩ = PowerSeries.C (algebraMap F E c)) (c : F) :
    powerSeriesFieldEmbedding ιM hι φ hinj (algebraMap F K c) = algebraMap E M (algebraMap F E c) := by
  have key : ∀ c (h : algebraMap F K c ∈ Q),
      powerSeriesFieldEmbedding ιM hι φ hinj (algebraMap F K c) = algebraMap E M (algebraMap F E c) := fun c h => by
    have := extend_endo_apply_subring ιM hι φ hinj ⟨_, h⟩
    rw [hc] at this
    exact this.trans (ιM.commutes _)
  rcases Q.mem_or_inv_mem (algebraMap F K c) with h | h
  · exact key c h
  · rw [← map_inv₀] at h
    have := key _ h
    rw [map_inv₀, map_inv₀, map_inv₀, map_inv₀] at this
    exact inv_injective this

private theorem extend_endo_euler_derivation [CharZero E] [CharZero M] (ιM : PowerSeries E →ₐ[E] M)
    (hι : Function.Injective ιM)
    (auxHeight2 : Derivation ℚ M M) (hDAux6 : ∀ r, auxHeight2 (ιM r) = ιM (eulerDeriv2 E r)) {Q : ValuationSubring K}
    (φ : Q →+* PowerSeries E) (hinj : Function.Injective φ) (hLocalAux4 : 𝓑.t ∈ Q)
    (hDAux7 : ∀ f ∈ Q, 𝓑.D f ∈ Q) (hDerivative : ∀ f : Q, PowerSeries.derivative (R := E) (φ f) =
      φ ⟨_, hDAux7 f f.2⟩ * PowerSeries.derivative (R := E) (φ ⟨_, hLocalAux4⟩)) (u : K) :
    auxHeight2 (powerSeriesFieldEmbedding ιM hι φ hinj u) = ιM PowerSeries.X *
      (powerSeriesFieldEmbedding ιM hι φ hinj (𝓑.D u) * ιM (PowerSeries.derivative (R := E) (φ ⟨_, hLocalAux4⟩))) := by
  set Ψ := powerSeriesFieldEmbedding ιM hι φ hinj
  have hQ : ∀ f : Q, auxHeight2 (Ψ (algebraMap Q K f)) = ιM PowerSeries.X *
      (Ψ (𝓑.D (algebraMap Q K f)) * ιM (PowerSeries.derivative (R := E) (φ ⟨_, hLocalAux4⟩))) :=
      fun f => by
    change auxHeight2 (Ψ (f : K)) = ιM PowerSeries.X * (Ψ ((⟨_, hDAux7 f f.2⟩ : Q) : K) * _)
    rw [extend_endo_apply_subring, extend_endo_apply_subring, hDAux6, eulerDeriv_apply, hDerivative, map_mul, map_mul]
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := Q) u
  have hBNe : algebraMap Q K b ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  have hPsiBNe : Ψ (algebraMap Q K b) ≠ 0 := (map_ne_zero Ψ).2 hBNe
  rw [map_div₀ Ψ, Derivation.leibniz_div, 𝓑.D.leibniz_div]
  simp only [smul_eq_mul, map_mul, map_sub, map_pow, map_inv₀]
  rw [hQ a, hQ b]
  field_simp

private theorem extend_endo_is_algebraic [Algebra F E] (ιM : PowerSeries E →ₐ[E] M)
    (hι : Function.Injective ιM)
    {Q : ValuationSubring K} (φ : Q →+* PowerSeries E) (hinj : Function.Injective φ) (hLocalAux4 : 𝓑.t ∈ Q)
    (hc : ∀ c (h : algebraMap F K c ∈ Q), φ ⟨_, h⟩ = PowerSeries.C (algebraMap F E c))
    (halg : ∃ W : E[X][X], W ≠ 0 ∧ W.eval₂ Polynomial.coeToPowerSeries.ringHom (φ ⟨_, hLocalAux4⟩) = 0)
    (u : K) :
    IsAlgebraic E⟮ιM PowerSeries.X⟯ (powerSeriesFieldEmbedding ιM hι φ hinj u) := by
  set Ψ := powerSeriesFieldEmbedding ιM hι φ hinj
  set τ := ιM PowerSeries.X
  set A : IntermediateField E M := E⟮τ⟯
  have hτ := transcendental_map_power_series_x E ιM hι
  have hPsiTAlg : IsAlgebraic A (Ψ 𝓑.t) := by
    obtain ⟨W, hWNe, hW⟩ := halg
    let liftHom : E[X] →+* A := (aeval (AdjoinSimple.gen E τ)).toRingHom
    have hφA : ∀ p, algebraMap A M (liftHom p) = aeval τ p := fun p => by
      change algebraMap A M (aeval (AdjoinSimple.gen E τ) p) = _
      rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
    have hLiftInj : Function.Injective liftHom := fun p p' h => by
      apply transcendental_iff_injective.1 hτ
      have := congrArg (algebraMap A M) h
      rwa [hφA, hφA] at this
    have hcomp : (algebraMap A M).comp liftHom =
        (ιM : PowerSeries E →+* M).comp Polynomial.coeToPowerSeries.ringHom := by
      refine RingHom.ext fun p => ?_
      change algebraMap A M (liftHom p) = ιM (p : PowerSeries E)
      rw [hφA, map_coe_polynomial_eq_aeval E ιM p]
    refine ⟨W.map liftHom, (Polynomial.map_ne_zero_iff hLiftInj).2 hWNe, ?_⟩
    have h0 := congrArg (ιM : PowerSeries E →+* M) hW
    rw [Polynomial.hom_eval₂, map_zero, ← hcomp, ← eval₂_map] at h0
    rw [show Ψ 𝓑.t = ιM (φ ⟨_, hLocalAux4⟩) from extend_endo_apply_subring ιM hι φ hinj ⟨_, hLocalAux4⟩, aeval_def]
    exact h0
  let C : IntermediateField A M := algebraicClosure A M
  have hCE : ∀ e : E, algebraMap E M e ∈ C := fun e => C.algebraMap_mem ⟨_, A.algebraMap_mem e⟩
  have hPsiTMem : Ψ 𝓑.t ∈ C := mem_algebraicClosure_iff.2 hPsiTAlg
  have hPsiAevalMem : ∀ p : F[X], Ψ (aeval 𝓑.t p) ∈ C := fun p => by
    induction p using Polynomial.induction_on' with
    | add p p' hp hp' => rw [map_add, map_add]; exact C.add_mem hp hp'
    | monomial n a =>
      rw [aeval_monomial, map_mul, map_pow, extend_endo_algebra_map ιM hι φ hinj hc]
      exact C.mul_mem (hCE _) (pow_mem hPsiTMem n)
  have hCF : ∀ r : F⟮𝓑.t⟯, Ψ (algebraMap F⟮𝓑.t⟯ K r) ∈ C := fun r => by
    obtain ⟨p, p', hr⟩ := (IntermediateField.mem_adjoin_simple_iff (F := F) _).1 r.2
    change Ψ (r : K) ∈ C
    rw [hr, map_div₀]
    exact C.div_mem (hPsiAevalMem p) (hPsiAevalMem p')
  have : FiniteDimensional F⟮𝓑.t⟯ K := Module.Finite.of_basis 𝓑.ω
  obtain ⟨p, hp0, hpu⟩ := Algebra.IsAlgebraic.isAlgebraic (R := F⟮𝓑.t⟯) u
  let phiAux : F⟮𝓑.t⟯ →+* C := (Ψ.comp (algebraMap F⟮𝓑.t⟯ K)).codRestrict C hCF
  have hPsiUAlg : IsAlgebraic C (Ψ u) := by
    refine ⟨p.map phiAux, (Polynomial.map_ne_zero_iff phiAux.injective).2 hp0, ?_⟩
    rw [aeval_def, eval₂_map]
    have : (algebraMap C M).comp phiAux = Ψ.comp (algebraMap F⟮𝓑.t⟯ K) := rfl
    rw [this, ← Polynomial.hom_eval₂, ← aeval_def, hpu, map_zero]
  exact hPsiUAlg.restrictScalars A

private theorem valuation_bound_for_embedded_diff [CharZero E] [CharZero M] [IsAlgClosed M] [Algebra F E]
    (alg : ArithmeticCore.V.TensorValuationExtension.AlgebraicLogDerivativeControl) (ιM : PowerSeries E →ₐ[E] M) (hι : Function.Injective ιM)
    (auxHeight2 : Derivation ℚ M M) (hDAux6 : ∀ r, auxHeight2 (ιM r) = ιM (eulerDeriv2 E r)) {O : ValuationSubring M}
    (hEMaps : ∀ a : E, algebraMap E M a ∈ O) (hσ : O.valuation (ιM PowerSeries.X)⁻¹ < 1)
    {Q : ValuationSubring K} (φ : Q →+* PowerSeries E) (hinj : Function.Injective φ) (hLocalAux4 : 𝓑.t ∈ Q)
    (hDAux7 : ∀ f ∈ Q, 𝓑.D f ∈ Q)
    (hc : ∀ c (h : algebraMap F K c ∈ Q), φ ⟨_, h⟩ = PowerSeries.C (algebraMap F E c))
    (hDerivative : ∀ f : Q, PowerSeries.derivative (R := E) (φ f) =
      φ ⟨_, hDAux7 f f.2⟩ * PowerSeries.derivative (R := E) (φ ⟨_, hLocalAux4⟩))
    (halg : ∃ W : E[X][X], W ≠ 0 ∧ W.eval₂ Polynomial.coeToPowerSeries.ringHom (φ ⟨_, hLocalAux4⟩) = 0)
    {s : K} (hsAux4 : s ∈ Q) (hreg : IsRegularDifferentialCoeff F 𝓑.t s) :
    O.valuation (ιM (φ ⟨s, hsAux4⟩ * PowerSeries.derivative (R := E) (φ ⟨_, hLocalAux4⟩))) < 1 := by
  set Ψ := powerSeriesFieldEmbedding ιM hι φ hinj
  set τ := ιM PowerSeries.X
  set w := ιM (PowerSeries.derivative (R := E) (φ ⟨_, hLocalAux4⟩))
  have hTauNe : τ ≠ 0 := fun h => PowerSeries.X_ne_zero (hι (h.trans (map_zero ιM).symm))
  have hD : ∀ r, auxHeight2 (ιM r) = τ * ιM (PowerSeries.derivative (R := E) r) := fun r => by
    rw [hDAux6, eulerDeriv_apply, map_mul]
  have hD0 : ∀ a : E, auxHeight2 (algebraMap E M a) = 0 := fun a => by
    rw [← ιM.commutes, hD, Derivation.map_algebraMap, map_zero, mul_zero]
  have hDTau2 : auxHeight2 τ = τ := by rw [hD, PowerSeries.derivative_X, map_one, mul_one]
  have hValLtOne : ∀ u : K, Ψ u ∈ O → O.valuation (Ψ (𝓑.D u) * w) < 1 := fun u hu => by
    have h := valuation_inv_mul_euler_deriv_lt_one alg auxHeight2 hEMaps hTauNe hσ hD0 hDTau2 hu
      (extend_endo_is_algebraic 𝓑 ιM hι φ hinj hLocalAux4 hc halg u)
    rwa [extend_endo_euler_derivation 𝓑 ιM hι auxHeight2 hDAux6 φ hinj hLocalAux4 hDAux7 hDerivative u, ← mul_assoc,
      inv_mul_cancel₀ hTauNe, one_mul] at h
  have hk : ∀ c : F, algebraMap F K c ∈ O.comap Ψ := fun c => by
    rw [ValuationSubring.mem_comap, extend_endo_algebra_map ιM hι φ hinj hc]
    exact hEMaps _
  simp only [IsRegularDifferentialCoeff, regularDifferentials, Submodule.mem_iInf] at hreg
  have hRegComap := hreg (O.comap Ψ) hk
  let lam : Ω[K⁄F] →ₗ[K] K := 𝓑.D.liftKaehlerDifferential
  have hLamApply : lam (s • KaehlerDifferential.D F K 𝓑.t) = s := by simp [lam, 𝓑.hTrans4]
  have hPsiSEq : Ψ s = ιM (φ ⟨s, hsAux4⟩) := extend_endo_apply_subring ιM hι φ hinj ⟨s, hsAux4⟩
  suffices h : ∀ ω ∈ Submodule.span F
      {r | ∃ c ∈ O.comap Ψ, ∃ u ∈ O.comap Ψ, r = c • KaehlerDifferential.D F K u},
      O.valuation (Ψ (lam ω) * w) < 1 by
    have := h _ hRegComap
    rwa [hLamApply, hPsiSEq, ← map_mul] at this
  intro ω hω
  induction hω using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨c, hc', u, hu, rfl⟩ := hz
    have e1 : lam (c • KaehlerDifferential.D F K u) = c * 𝓑.D u := by simp [lam]
    rw [e1, map_mul Ψ, mul_assoc, map_mul]
    have h1 := (O.valuation_le_one_iff _).2 (ValuationSubring.mem_comap.1 hc')
    calc _ ≤ 1 * O.valuation (Ψ (𝓑.D u) * w) := by gcongr
      _ < 1 := by simpa using hValLtOne u (ValuationSubring.mem_comap.1 hu)
  | zero => simp
  | add z₁ z₂ _ _ h₁ h₂ =>
    rw [map_add, map_add, add_mul]
    exact Valuation.map_add_lt _ h₁ h₂
  | smul c z _ hz =>
    rw [LinearMap.map_smul_of_tower, Algebra.smul_def, map_mul Ψ, mul_assoc, map_mul]
    have h1 : O.valuation (Ψ (algebraMap F K c)) ≤ 1 :=
      (O.valuation_le_one_iff _).2 (ValuationSubring.mem_comap.1 (hk c))
    calc _ ≤ 1 * O.valuation (Ψ (lam z) * w) := by gcongr
      _ < 1 := by simpa using hz

end Term

theorem constant_differential_sums_eq_zero : AlgebraicDifferentialSumVanishing := by
  intro alg F K _ _ _ _ 𝓑 E _ _ _ _ q ψ v ht hs hD hPsiHyp hc hDerivative hinj halg hsum
  obtain ⟨M, _, _, _, _, ιM, auxHeight2, hι, hDAux6⟩ := exists_algClosed_embedding_with_deriv E
  obtain ⟨O, hEMaps, hσ⟩ := exists_valuation_subring_at_infinity (transcendental_map_power_series_x E ιM hι)
  funext b
  change v b = 0
  by_contra hb
  have key : ∀ j, O.valuation (ιM (ψ j ⟨_, hs j b⟩ *
      PowerSeries.derivative (R := E) (ψ j ⟨_, ht j⟩))) < 1 := by
    intro j
    by_cases hw : PowerSeries.derivative (R := E) (ψ j ⟨_, ht j⟩) = 0
    · simp [hw]
    · exact valuation_bound_for_embedded_diff 𝓑 alg ιM hι auxHeight2 hDAux6 hEMaps hσ (ψ j) (hinj j hw) (ht j) (hD j) (hc j)
        (hDerivative j) (halg j) (hs j b) (hPsiHyp b)
  have hlt : O.valuation (ιM (PowerSeries.C (v b))) < 1 := by
    rw [← hsum b, map_sum]
    exact Valuation.map_sum_lt _ one_ne_zero fun j _ => key j
  have hC : ιM (PowerSeries.C (v b)) = algebraMap E M (v b) := ιM.commutes (v b)
  rw [hC, valuation_algebra_map_eq_one7 hEMaps hb] at hlt
  exact lt_irrefl _ hlt

end ArithmeticResults.Curves2
