/- Reading edition
Uses valuation bounds for translated and embedded polynomials together with a squared
j-approximation hypothesis to bound the vanishing order of ρ below by NK0 times the
ramification index divided by six.
-/

module
public import P.Consequences.K.KroneckerFrickeLocalPolynomialBounds
public import P.Consequences.V.VanishingFromLocalModularGrowthPart2
public import P.Consequences.V.VanishingOrderLowerBoundForRootsPart2

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

private lemma vanishing_order_algebra_map2 {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 E))
    (h : w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E)) = v.asIdeal) (x : F) :
    projectiveVanishingOrder w (algebraMap F E x) = w.asIdeal.ramificationIdx (𝓞 F) * projectiveVanishingOrder v x := by
  have : w.asIdeal.LiesOver v.asIdeal := ⟨h.symm⟩
  rw [projectiveVanishingOrder, projectiveVanishingOrder, ← HeightOneSpectrum.valuation_liesOver E v w, WithZero.log_pow,
    Ideal.ramificationIdx'_eq_ramificationIdx v.asIdeal w.asIdeal v.ne_bot, nsmul_eq_mul, mul_neg]

private lemma valuation_eq_one_of_vanishing_order_eq_zero2 {F : Type} [Field F] [NumberField F]
    {v : HeightOneSpectrum (𝓞 F)} {x : F} (hx : x ≠ 0) (h : projectiveVanishingOrder v x = 0) : v.valuation F x = 1 := by
  unfold projectiveVanishingOrder at h
  have h0 : v.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  rw [← WithZero.exp_log h0, show WithZero.log (v.valuation F x) = 0 by omega, WithZero.exp_zero]

private lemma map_aeval_translate {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (a : Fin 2 → R)
    (P : MvPolynomial (Fin 2) R) :
    MvPolynomial.map f (MvPolynomial.aeval (fun k => MvPolynomial.X k + MvPolynomial.C (a k)) P) =
      MvPolynomial.aeval (fun k => MvPolynomial.X k + MvPolynomial.C (f (a k))) (MvPolynomial.map f P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p k hp => simp only [map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.map_X, map_add,
      MvPolynomial.map_C]

private lemma valuation_translate_coeff_le_one {M : Type} [Field M] [NumberField M]
    (w' : HeightOneSpectrum (𝓞 M)) (P : MvPolynomial (Fin 2) M)
    (hP : ∀ s, w'.valuation M (P.coeff s) ≤ 1) (a : Fin 2 → M) (ha : ∀ k, w'.valuation M (a k) ≤ 1)
    (s : Fin 2 →₀ ℕ) :
    w'.valuation M
      ((MvPolynomial.aeval (fun k => MvPolynomial.X k + MvPolynomial.C (a k)) P).coeff s) ≤ 1 := by
  obtain ⟨P', rfl⟩ : P ∈ Set.range (MvPolynomial.map (w'.valuation M).integer.subtype) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨n, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hc
    exact ⟨⟨_, hP n⟩, rfl⟩
  have h := map_aeval_translate (w'.valuation M).integer.subtype (fun k => ⟨a k, ha k⟩) P'
  rw [show (fun k => MvPolynomial.X k + MvPolynomial.C (a k)) = fun k =>
    MvPolynomial.X k + MvPolynomial.C ((w'.valuation M).integer.subtype ⟨a k, ha k⟩) from rfl, ← h,
    MvPolynomial.coeff_map]
  exact (((MvPolynomial.aeval fun k => MvPolynomial.X k +
    MvPolynomial.C (⟨a k, ha k⟩ : (w'.valuation M).integer)) P').coeff s).2

private lemma eval_two_aeval_coordinate {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (v : Fin 2 → S)
    (g : Fin 2) (c : Polynomial R) :
    MvPolynomial.eval₂ f v (Polynomial.aeval (MvPolynomial.X g : MvPolynomial (Fin 2) R) c) =
      (c.map f).eval (v g) := by
  induction c using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a => simp

private lemma valuation_aeval_X_coeff_le_one {M : Type} [Field M] [NumberField M]
    (w' : HeightOneSpectrum (𝓞 M)) (g : Fin 2) (c : Polynomial M)
    (hc : ∀ k, w'.valuation M (c.coeff k) ≤ 1) (s : Fin 2 →₀ ℕ) :
    w'.valuation M ((Polynomial.aeval (MvPolynomial.X g : MvPolynomial (Fin 2) M) c).coeff s) ≤ 1 := by
  rw [Polynomial.aeval_eq_sum_range, MvPolynomial.coeff_sum]
  refine Valuation.map_sum_le _ fun n _ => ?_
  rw [MvPolynomial.coeff_smul, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial, smul_eq_mul]
  split_ifs <;> simp [hc]

open Classical in
theorem vanishing_bound_of_j_approximation (hT : KroneckerFrickeInputs) {K L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L] (ι : L →+* ℂ) (p : ℕ) [Fact p.Prime]
    (hp : 1000 ≤ p) (W : Fin 2 → WeierstrassCurve K) (hΔ : ∀ i, (W i).Δ ≠ 0)
    (e : ∀ i, (Fin 2 → ZMod p) →+ ((W i).baseChange L).toAffine.Point)
    (he : ∀ i, Function.Injective (e i) ∧ ∀ T, p • T = 0 → T ∈ (e i).range) (τ : Fin 2 → ℍ)
    (hτ : ∀ i, ∃ Λ : PeriodPair, IsCompatiblePeriodPair ((W i).map (ι.comp (algebraMap K L))) Λ ∧
      (τ i : ℂ) = Λ.ω₁ / Λ.ω₂ ∧ ∀ v : Fin 2 → ZMod p, v ≠ 0 →
        ι ((e i v).xRep 0) = Λ.weierstrassP (((v 0).val * Λ.ω₂ - (v 1).val * Λ.ω₁) / p) -
          ι (algebraMap K L (W i).b₂) / 12)
    {t : ZMod p} {N A r : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → cyclotomicIntegers p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → cyclotomicIntegers p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : ModularExpansionData t N A r b β n m R)
    (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t)
    (ht : t ≠ 0) (ρ : L) (hρ : ι ρ = R ψ (τ 0) (τ 1)) (hBoundAux : ρ ≠ 0) (l : ℕ) (hl : l.Prime)
    (hLogBound10 : 5 ≤ l) (hLogHeight2 : l ≠ p)
    {M : Type} [Field M] [NumberField M] [Algebra L M] (ιM : M →+* ℂ)
    (hCardLt : ιM.comp (algebraMap L M) = ι)
    (hζ : ∃ z : M, ιM z = rootOfUnity p)
    (hExpFactor : ∀ (τ₀ : ℍ) (A : Matrix (Fin 2) (Fin 2) ℤ), A.det = l → IsMobiusTransform A τ₀ τ₀ →
      (∃ x : M, ιM x = modularJ τ₀) ∧ ∀ (k : Fin 3) (v : Fin 2 → ZMod p), v ≠ 0 →
        ∃ x : M, ιM x = frickeScale k p * frickeFunction k p v τ₀)
    (q : HeightOneSpectrum (𝓞 K)) (hq : Ideal.absNorm q.asIdeal = l)
    (w : HeightOneSpectrum (𝓞 L)) (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal)
    (w' : HeightOneSpectrum (𝓞 M)) (hw' : w'.asIdeal.comap (algebraMap (𝓞 L) (𝓞 M)) = w.asIdeal) (ϖ : K) (hϖ :
        projectiveVanishingOrder q ϖ = 1)
    (s g : Fin 2) (hsg : s ≠ g) (hjs : jInv2 (W s) = 0 ∨ jInv2 (W s) = 1728)
    (τ₀ : Fin 2 → ℍ) (hTauLe5 : τ₀ s = τ s) (A₀ : Matrix (Fin 2) (Fin 2) ℤ) (hA₀ : A₀.det = l)
    (hAffineCompat : IsMobiusTransform A₀ (τ₀ g) (τ₀ g)) (j₀ : M) (hjZero : ιM j₀ = modularJ (τ₀ g))
    (hMatch : ∀ (k : Fin 3) (v : Fin 2 → ZMod p), v ≠ 0 → ∃ x : M,
      ιM x = frickeScale k p * frickeFunction k p v (τ₀ g) ∧
      w'.valuation M (algebraMap L M (algebraicFrickeValue k p (W g) (e g v)) - x) < 1)
    (X₀ : Matrix (Fin 2) (Fin 2) ℤ) (hXZero2 : IsMobiusTransform X₀ (τ₀ 0) (τ₀ 1)) (K₀ : ℕ)
    (hSetProp : ∀ k : ℕ, 1 ≤ k → k ≤ K₀ → IsSmallModularWitness ψ ((k : ℤ) • X₀))
    (hgen : jInv2 (W g) ≠ 0 ∧ jInv2 (W g) ≠ 1728 ∧ projectiveVanishingOrder q (jInv2 (W g)) = 0 ∧
      projectiveVanishingOrder q (jInv2 (W g) - 1728) = 0)
    (hApprox2 : w'.valuation M ((algebraMap L M (algebraMap K L (jInv2 (W g))) - j₀) ^ 2) ≤
      w'.valuation M (algebraMap L M (algebraMap K L ϖ))) :
    (N * K₀ * (w.asIdeal.ramificationIdx (𝓞 K) : ℝ) / 6) ≤ projectiveVanishingOrder w ρ := by
  have hwq : w.asIdeal.LiesOver q.asIdeal := ⟨hw.symm⟩
  have hwPrimeSpec2 : w'.asIdeal.LiesOver w.asIdeal := ⟨hw'.symm⟩
  have hValEqComp : ∀ x : K, w'.valuation M (algebraMap L M (algebraMap K L x)) =
      (q.valuation K x ^ q.asIdeal.ramificationIdx' w.asIdeal) ^ w.asIdeal.ramificationIdx' w'.asIdeal := by
    intro x
    rw [← HeightOneSpectrum.valuation_liesOver M w w', ← HeightOneSpectrum.valuation_liesOver L q w]
  have hunit : ∀ x : K, x ≠ 0 → projectiveVanishingOrder q x = 0 →
      w'.valuation M (algebraMap L M (algebraMap K L x)) = 1 := by
    intro x hx h
    rw [hValEqComp, valuation_eq_one_of_vanishing_order_eq_zero2 hx h, one_pow, one_pow]
  set segmentProduct := algebraMap L M (algebraMap K L (jInv2 (W g))) with hxg
  have hxu : w'.valuation M segmentProduct = 1 := hunit _ hgen.1 hgen.2.2.1
  have hjMapSub1728Unit : w'.valuation M (segmentProduct - 1728) = 1 := by
    have h := hunit _ (sub_ne_zero.2 hgen.2.1) hgen.2.2.2
    rwa [map_sub, map_sub, map_ofNat, map_ofNat] at h
  have hVarpiPos : ϖ ≠ 0 := by
    rintro rfl
    simp [projectiveVanishingOrder] at hϖ
  have hUniformizer2 : q.valuation K ϖ = WithZero.exp (-1) := by
    have h0 : q.valuation K ϖ ≠ 0 := (Valuation.ne_zero_iff _).2 hVarpiPos
    rw [← WithZero.exp_log h0]
    unfold projectiveVanishingOrder at hϖ
    congr 1
    omega
  have hValPiLtOne : w'.valuation M (algebraMap L M (algebraMap K L ϖ)) < 1 := by
    rw [hValEqComp, hUniformizer2]
    have h1 : (WithZero.exp (-1 : ℤ)) < 1 := by
      rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
      norm_num
    exact pow_lt_one₀ zero_le (pow_lt_one₀ zero_le h1
      (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w.asIdeal q.ne_bot))
      (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w'.asIdeal w.ne_bot)
  have hdiff : w'.valuation M (segmentProduct - j₀) < 1 := by
    have h2 : w'.valuation M (segmentProduct - j₀) ^ 2 < 1 := by
      rw [← map_pow]
      exact hApprox2.trans_lt hValPiLtOne
    by_contra hControl4
    exact absurd h2 (not_lt.2 (one_le_pow₀ (not_lt.1 hControl4)))
  have hjUnit : w'.valuation M j₀ = 1 ∧ w'.valuation M (j₀ - 1728) = 1 := by
    have e₁ : j₀ = segmentProduct - (segmentProduct - j₀) := by ring
    have e₂ : j₀ - 1728 = (segmentProduct - 1728) - (segmentProduct - j₀) := by ring
    constructor
    · rw [e₁, Valuation.map_sub_eq_of_lt_left _ (by rw [hxu]; exact hdiff), hxu]
    · rw [e₂, Valuation.map_sub_eq_of_lt_left _ (by rw [hjMapSub1728Unit]; exact hdiff), hjMapSub1728Unit]
  obtain ⟨Q, eval_monomial_sum_zero_iff, hQ2, hIntegral8, htP, hRoot5, hbound⟩ :=
      exists_auxiliary_polynomial_small_near hT ι p hp W hΔ e he τ hτ
    hR ψ hψ ρ hρ l hl hLogBound10 hLogHeight2 ιM hCardLt hζ hExpFactor q hq w hw w' hw' s g hsg hjs τ₀ hTauLe5
        A₀ hA₀ hAffineCompat j₀ hjZero
    hMatch X₀ hXZero2 K₀ hSetProp hjUnit
  have hTauHalf : ∀ _ : Fin 2, modularJ (τ₀ g) ≠ 0 ∧ modularJ (τ₀ g) ≠ 1728 := by
    intro _
    rw [← hjZero]
    have a₀ : j₀ ≠ 0 := fun h => by
      have h' := hjUnit.1
      rw [h, map_zero] at h'
      exact zero_ne_one h'
    have a₁ : j₀ - 1728 ≠ 0 := fun h => by
      have h' := hjUnit.2
      rw [h, map_zero] at h'
      exact zero_ne_one h'
    refine ⟨(map_ne_zero ιM).2 a₀, fun h => a₁ (ιM.injective ?_)⟩
    rw [map_sub, h, map_ofNat, sub_self, map_zero]
  set φ : Polynomial M →+* MvPolynomial (Fin 2) M :=
    (Polynomial.aeval (MvPolynomial.X g : MvPolynomial (Fin 2) M)).toRingHom with hφ
  set Q' := Q.map φ with hQ'
  have hQPrimeMonic : Q'.Monic := hQ2.map φ
  have hdeg : Q'.natDegree = Q.natDegree := hQ2.natDegree_map φ
  have hcoeff : ∀ i, Q'.coeff i = Polynomial.aeval (MvPolynomial.X g : MvPolynomial (Fin 2) M) (Q.coeff i) :=
    fun i => Polynomial.coeff_map _ _
  set x : Fin 2 → M := fun k => if k = g then segmentProduct else j₀ with hx
  have hLow4 : ∀ i (t : Fin 2 →₀ ℕ), (MvPolynomial.aeval (fun k =>
      MvPolynomial.X k + MvPolynomial.C ((fun _ => j₀) k)) (Q'.coeff i)).coeff t ≠ 0 →
        (Q'.natDegree - i) * (N * K₀) ≤ t 0 + t 1 := by
    intro i t ht
    by_contra hlt
    apply ht
    apply ιM.injective
    rw [map_zero, ← MvPolynomial.coeff_map, map_aeval_translate]
    simp only [hjZero]
    refine translated_coeff_zero_of_j_growth hT _ (fun _ => τ₀ g) hTauHalf _ ?_ t (not_le.1 hlt)
    obtain ⟨C, δ, hδ, hb⟩ := hbound i
    refine ⟨C, δ, hδ, fun z₁ z₂ ε hε h₁ h₂ => ?_⟩
    rw [hcoeff, MvPolynomial.eval_map, eval_two_aeval_coordinate, hdeg]
    obtain rfl | rfl : g = 0 ∨ g = 1 := by fin_cases g <;> simp
    · exact hb z₁ ε hε h₁
    · exact hb z₂ ε hε h₂
  have hQPrimeEvalZero : (Q'.map (MvPolynomial.eval x)).eval (algebraMap L M ρ * eval_monomial_sum_zero_iff) = 0 := by
    rw [hQ', Polynomial.map_map]
    convert hRoot5 using 3
    ext c
    · simp [φ, MvPolynomial.eval]
    · simp only [φ, MvPolynomial.eval]
      simp
      rw [hx]
      exact (ite_eq_left_iff.2 fun h => absurd rfl h).trans hxg
  have hRhoAux18 : algebraMap L M ρ ≠ 0 := (map_ne_zero _).2 hBoundAux
  have hFactorNe4 : eval_monomial_sum_zero_iff ≠ 0 := by
    rintro rfl
    simp at htP
  have hPiAux11 : algebraMap L M (algebraMap K L ϖ) ≠ 0 := (map_ne_zero _).2 ((map_ne_zero _).2 hVarpiPos)
  have key := vanishing_order_root_lower_bound hT.puiseuxBound w' (N * K₀) (fun _ =>
      j₀) x Q' (algebraMap L M ρ * eval_monomial_sum_zero_iff) hQPrimeMonic
    (fun k => ⟨hjUnit.1.le, by simp only [hx]; split_ifs <;> simp [hxu, hjUnit.1]⟩)
    (fun i t => valuation_translate_coeff_le_one w' (Q'.coeff i)
      (fun t' => by rw [hcoeff]; exact valuation_aeval_X_coeff_le_one w' g _ (hIntegral8 i) t')
      (fun _ => j₀) (fun _ => hjUnit.1.le) t)
    hLow4 hQPrimeEvalZero _ hPiAux11
    (fun k => by
      simp only [hx]
      split_ifs
      · exact hApprox2
      · simp)
    (mul_ne_zero hRhoAux18 hFactorNe4)
  have hy : projectiveVanishingOrder w' (algebraMap L M ρ * eval_monomial_sum_zero_iff) =
      projectiveVanishingOrder w' (algebraMap L M ρ) := by
    simp only [projectiveVanishingOrder, Valuation.map_mul, htP, mul_one]
  rw [hy, vanishing_order_algebra_map2 w w' hw' (algebraMap K L ϖ), vanishing_order_algebra_map2 w w' hw' ρ,
    vanishing_order_algebra_map2 q w hw ϖ, hϖ] at key
  have he₂ : (0 : ℝ) < w'.asIdeal.ramificationIdx (𝓞 L) := by
    rw [← Ideal.ramificationIdx'_eq_ramificationIdx w.asIdeal w'.asIdeal w.ne_bot]
    exact_mod_cast Nat.pos_of_ne_zero
      (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w'.asIdeal w.ne_bot)
  push_cast at key
  have h₂ : (N : ℝ) * K₀ * (w.asIdeal.ramificationIdx (𝓞 K) : ℝ) ≤ 2 * projectiveVanishingOrder w ρ := by
    refine le_of_mul_le_mul_left ?_ he₂
    linarith
  have h₀ : 0 ≤ (N : ℝ) * K₀ * (w.asIdeal.ramificationIdx (𝓞 K) : ℝ) := by positivity
  linarith

end ArithmeticResults
