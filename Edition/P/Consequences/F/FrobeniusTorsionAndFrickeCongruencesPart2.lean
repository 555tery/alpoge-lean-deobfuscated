/- Reading edition
Develops valuation congruences and affine compatibility identities for studying Frobenius
matrices on elliptic curve torsion under Kronecker and Fricke hypotheses.
-/

module
public import P.Consequences.F.FrobeniusCongruencesForFrickeValuesPart2
public import P.Consequences.F.FrickeValuesFromScaledPeriodLatticesPart2
public import P.Consequences.F.FrickeDifferenceUnitDuplicate
public import P.Consequences.S.ScaledFrickeValueIntegralityPart2

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups



open Classical in
private lemma map_base_change_point {K L L' : Type} [Field K] [Field L] [Field L'] [Algebra K L] [Algebra K L']
    (W : WeierstrassCurve K) (f : L →ₐ[K] L') (P : (W.baseChange L).toAffine.Point) :
    (WeierstrassCurve.Affine.Point.map (W' := W) f P).xRep 0 = f (P.xRep 0) := by
  cases P
  exacts [(map_one f).symm, rfl]

private lemma exists_valuation_extension_power {L M : Type} [Field L] [NumberField L] [Field M]
    [NumberField M] [Algebra L M] {w : HeightOneSpectrum (𝓞 L)} {w' : HeightOneSpectrum (𝓞 M)}
    (hw' : w'.asIdeal.comap (algebraMap (𝓞 L) (𝓞 M)) = w.asIdeal) :
    ∃ n : ℕ, n ≠ 0 ∧ ∀ y : L, w'.valuation M (algebraMap L M y) = w.valuation L y ^ n := by
  have : w'.asIdeal.LiesOver w.asIdeal := ⟨hw'.symm⟩
  exact ⟨_, Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w'.asIdeal w.ne_bot,
    fun y => (HeightOneSpectrum.valuation_liesOver M w w' y).symm⟩

private lemma val_sub_lt_one_trans {M : Type} [Field M] (v : Valuation M (WithZero (Multiplicative ℤ))) {a b c : M}
    (hab : v (a - b) < 1) (hbc : v (b - c) < 1) : v (a - c) < 1 := by
  rw [show a - c = (a - b) + (b - c) by ring]
  exact v.map_add_lt hab hbc

private lemma valuation_pow_sub_pow_lt_one {M : Type} [Field M] (v : Valuation M (WithZero (Multiplicative ℤ))) {a b : M}
    (ha : v a ≤ 1) (hab : v (a - b) < 1) (n : ℕ) : v (a ^ n - b ^ n) < 1 := by
  have hb : v b ≤ 1 := by
    rw [show b = a - (a - b) by ring]
    exact (v.map_sub a (a - b)).trans (max_le ha hab.le)
  rw [← (Commute.all a b).geom_sum₂_mul, map_mul, mul_comm]
  refine mul_lt_one_of_lt_of_le hab ?_
  refine v.map_sum_le fun i _ => ?_
  rw [map_mul, map_pow, map_pow]
  exact mul_le_one' (pow_le_one' ha _) (pow_le_one' hb _)

private lemma mulVec_ne_zero_of_det_ne_zero {p : ℕ} [Fact p.Prime] {B : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hB : B.det ≠ 0) {v : Fin 2 → ZMod p} (hWitness : v ≠ 0) : B.mulVec v ≠ 0 := by
  intro h
  have := congrArg (Matrix.mulVec B.adjugate) h
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_zero] at this
  exact hWitness ((smul_eq_zero.1 this).resolve_left hB)

private lemma affine_compatible_neg {X : Matrix (Fin 2) (Fin 2) ℤ} {τ : ℍ} (h : IsMobiusTransform X τ τ) :
    IsMobiusTransform (-X) τ τ := by
  refine ⟨by simpa [Matrix.det_neg] using h.1, ?_⟩
  simp only [Matrix.neg_apply, Int.cast_neg]
  linear_combination -h.2

private lemma affineCompatible_adjugate {X : Matrix (Fin 2) (Fin 2) ℤ} {τ : ℍ} (h : IsMobiusTransform X τ τ) :
    IsMobiusTransform X.adjugate τ τ := by
  refine ⟨by simpa [Matrix.det_adjugate] using h.1, ?_⟩
  simp only [Matrix.adjugate_fin_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
    Int.cast_neg]
  linear_combination -h.2

private lemma valuation_eq_one_of_order_zero {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)}
    {x : F} (hx : x ≠ 0) (h : projectiveVanishingOrder v x = 0) : v.valuation F x = 1 := by
  have hNonzero : v.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  unfold projectiveVanishingOrder at h
  rw [← WithZero.exp_log hNonzero, neg_eq_zero.1 h, WithZero.exp_zero]

private lemma valuation_eq_one_of_close2 {M : Type} [Field M] (v : Valuation M (WithZero (Multiplicative ℤ)))
    {a b : M} (ha : v a = 1) (hab : v (a - b) < 1) : v b = 1 := by
  rw [show b = a - (a - b) by ring, Valuation.map_sub_eq_of_lt_left v (by rw [ha]; exact hab), ha]

open Classical in
private theorem frobenius_torsion_over_extension (hT : KroneckerFrickeInputs) {K L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] (p : ℕ) [Fact p.Prime] (hp : 7 ≤ p) (W : WeierstrassCurve K)
    (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point) (he : Function.Injective e)
    (l : ℕ) (hl : l.Prime) (hLogBound10 : 5 ≤ l) (hLogHeight2 : l ≠ p) {M : Type} [Field M] [NumberField M]
    [Algebra L M] (ιM : M →+* ℂ) (q : HeightOneSpectrum (𝓞 K)) (hq : Ideal.absNorm q.asIdeal = l)
    (w : HeightOneSpectrum (𝓞 L)) (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal)
    (w' : HeightOneSpectrum (𝓞 M)) (hw' : w'.asIdeal.comap (algebraMap (𝓞 L) (𝓞 M)) = w.asIdeal)
    (σ : L ≃ₐ[K] L) (hσ : IsFrobeniusAt2 l w σ) (conjMatrix2 : Matrix (Fin 2) (Fin 2) (ZMod p))
    (hLogSumNonneg7 : ∀ v, WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[K] L) (e v) = e (conjMatrix2.mulVec v))
    (τ₀ : ℍ) (A : Matrix (Fin 2) (Fin 2) ℤ) (hA : A.det = l) (hATau : IsMobiusTransform A τ₀ τ₀)
    (X : (Fin 2 → ZMod p) → M)
    (hXFricke : ∀ v, v ≠ 0 → ιM (X v) = frickeScale 0 p * frickeFunction 0 p v τ₀)
    (hXY : ∀ v, v ≠ 0 → w'.valuation M (algebraMap L M (algebraicFrickeValue 0 p W (e v)) - X v) < 1)
    (hint : ∀ v, v ≠ 0 → w'.valuation M (X v) ≤ 1)
    (hsep : ∀ a b, a ≠ 0 → b ≠ 0 → a ≠ b → a ≠ -b → w'.valuation M (X a - X b) = 1) :
    ∃ A' : Matrix (Fin 2) (Fin 2) ℤ, A'.det = l ∧ IsMobiusTransform A' τ₀ τ₀ ∧
      A'.map ((↑) : ℤ → ZMod p) = conjMatrix2 := by
  classical
  set Y : (Fin 2 → ZMod p) → L := fun v => algebraicFrickeValue 0 p W (e v) with hY
  set v' := w'.valuation M
  obtain ⟨n, hn, hVal2⟩ := exists_valuation_extension_power hw'
  have hlMemPrime : ((l : 𝓞 M)) ∈ w'.asIdeal := by
    have hlq : ((l : 𝓞 K)) ∈ q.asIdeal := by
      have h := Ideal.absNorm_mem q.asIdeal
      rw [hq] at h
      exact_mod_cast h
    rw [← hw, Ideal.mem_comap, map_natCast] at hlq
    rw [← hw', Ideal.mem_comap, map_natCast] at hlq
    exact hlq
  have hGalois2 : ∀ v, σ (Y v) = Y (conjMatrix2.mulVec v) := by
    intro v
    simp only [hY, ← hLogSumNonneg7 v, algebraicFrickeValue, map_base_change_point, map_mul, map_div₀, map_add, map_natCast,
      map_ofNat, AlgEquiv.commutes, AlgEquiv.coe_toAlgHom]
  have hNonzero : ∀ v, v ≠ 0 → conjMatrix2.mulVec v ≠ 0 := by
    intro v hWitness h
    have h1 := hLogSumNonneg7 v
    rw [h, map_zero] at h1
    have h2 : e v = 0 := WeierstrassCurve.Affine.Point.map_injective (W' := W) (f := (σ : L →ₐ[K] L))
      (by rw [h1, map_zero])
    exact hWitness (he (by rw [h2, map_zero]))
  have hFrob2 : ∀ v, v ≠ 0 → v' (X (conjMatrix2.mulVec v) - X v ^ l) < 1 := by
    intro v hWitness
    have hInside : v' (algebraMap L M (Y v)) ≤ 1 := by
      rw [show algebraMap L M (Y v) = (algebraMap L M (Y v) - X v) + X v by ring]
      exact (v'.map_add _ _).trans (max_le (hXY v hWitness).le (hint v hWitness))
    have hL : w.valuation L (Y (conjMatrix2.mulVec v) - Y v ^ l) < 1 := by
      rw [← hGalois2 v]
      refine hσ _ ?_
      have h0 := hInside
      rw [hVal2, pow_le_one_iff hn] at h0
      exact h0
    have hM : v' (algebraMap L M (Y (conjMatrix2.mulVec v)) - algebraMap L M (Y v) ^ l) < 1 := by
      rw [← map_pow, ← map_sub, hVal2, pow_lt_one_iff hn]
      exact hL
    have h1 : v' (X (conjMatrix2.mulVec v) - algebraMap L M (Y (conjMatrix2.mulVec v))) < 1 := by
      rw [Valuation.map_sub_swap]
      exact hXY _ (hNonzero v hWitness)
    exact val_sub_lt_one_trans v' (val_sub_lt_one_trans v' h1 hM)
      (valuation_pow_sub_pow_lt_one v' hInside (hXY v hWitness) l)
  have hXSep : ∀ a b, a ≠ 0 → b ≠ 0 → v' (X a - X b) < 1 → a = b ∨ a = -b := by
    intro a b ha hb hab
    by_contra hcon
    push Not at hcon
    exact absurd (hsep a b ha hb hcon.1 hcon.2) hab.ne
  set B : Matrix (Fin 2) (Fin 2) (ZMod p) := A.map ((↑) : ℤ → ZMod p) with hB
  have hLogNonneg10 : (l : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    exact hLogHeight2 ((Nat.prime_dvd_prime_iff_eq Fact.out hl).1 h).symm
  have hDetB2 : B.det = l := by
    rw [hB, show A.map ((↑) : ℤ → ZMod p) = (Int.castRingHom (ZMod p)).mapMatrix A from rfl,
      ← RingHom.map_det, hA]
    simp
  have hBNe2 : ∀ v, v ≠ 0 → B.mulVec v ≠ 0 := fun v hWitness =>
    mulVec_ne_zero_of_det_ne_zero (hDetB2 ▸ hLogNonneg10) hWitness
  have hμ : ({1, -1} : Finset (Matrix (Fin 2) (Fin 2) (ZMod p))).card ≤ 6 :=
    (Finset.card_le_two).trans (by norm_num)
  have hMapNeg : ∀ Z : Matrix (Fin 2) (Fin 2) ℤ,
      (-Z).map ((↑) : ℤ → ZMod p) = -Z.map ((↑) : ℤ → ZMod p) := fun Z =>
    (Int.castRingHom (ZMod p)).mapMatrix.map_neg Z
  rcases fricke_values_frobenius_congruence hT ιM p l hl hLogBound10 hLogHeight2 w' hlMemPrime τ₀ A hA hATau 0 X hXFricke with h1 | h2
  ·
    have hPoint4 : ∀ a, ∃ U ∈ ({1, -1} : Finset (Matrix (Fin 2) (Fin 2) (ZMod p))),
        conjMatrix2.mulVec a = U.mulVec (B.mulVec a) := by
      intro a
      by_cases ha : a = 0
      · exact ⟨1, by simp, by simp [ha]⟩
      have hc : v' (X (conjMatrix2.mulVec a) - X (B.mulVec a)) < 1 := by
        have h3 := h1 a ha
        rw [Valuation.map_sub_swap] at h3
        exact val_sub_lt_one_trans v' (hFrob2 a ha) h3
      rcases hXSep _ _ (hNonzero a ha) (hBNe2 a ha) hc with h | h
      · exact ⟨1, by simp, by simp [h]⟩
      · exact ⟨-1, by simp, by simp [h, Matrix.neg_mulVec]⟩
    obtain ⟨U, hU, hMU⟩ := hT.linear p _ conjMatrix2 B hp hμ hPoint4
    rcases Finset.mem_insert.1 hU with rfl | hU
    · exact ⟨A, hA, hATau, by rw [hMU, one_mul]⟩
    · rw [Finset.mem_singleton.1 hU] at hMU
      refine ⟨-A, by simp [Matrix.det_neg, hA], affine_compatible_neg hATau, ?_⟩
      rw [hMapNeg, hMU, neg_one_mul]
  ·
    have hPoint4 : ∀ a, ∃ U ∈ ({1, -1} : Finset (Matrix (Fin 2) (Fin 2) (ZMod p))),
        (conjMatrix2 * B).mulVec a = U.mulVec (((l : ZMod p) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p))).mulVec a) := by
      intro a
      by_cases ha : a = 0
      · exact ⟨1, by simp, by simp [ha]⟩
      have hla : (l : ZMod p) • a ≠ 0 := smul_ne_zero hLogNonneg10 ha
      have hc : v' (X (conjMatrix2.mulVec (B.mulVec a)) - X ((l : ZMod p) • a)) < 1 :=
        val_sub_lt_one_trans v' (hFrob2 _ (hBNe2 a ha)) (h2 a ha)
      rw [← Matrix.mulVec_mulVec]
      rcases hXSep _ _ (hNonzero _ (hBNe2 a ha)) hla hc with h | h
      · exact ⟨1, by simp, by rw [h, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]⟩
      · exact ⟨-1, by simp, by
          rw [h, Matrix.neg_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]⟩
    obtain ⟨U, hU, hMU⟩ := hT.linear p _ (conjMatrix2 * B) _ hp hμ hPoint4
    have hBoxEq : conjMatrix2 = U * B.adjugate := by
      have h3 : (l : ZMod p) • conjMatrix2 = (l : ZMod p) • (U * B.adjugate) := by
        have h4 := congrArg (· * B.adjugate) hMU
        simp only [Matrix.mul_assoc, Matrix.mul_adjugate, hDetB2, Matrix.mul_smul, Matrix.mul_one,
          Matrix.smul_mul] at h4
        exact h4
      exact smul_right_injective _ hLogNonneg10 h3
    have hadj : A.adjugate.map ((↑) : ℤ → ZMod p) = B.adjugate := by
      rw [hB, show ∀ Z : Matrix (Fin 2) (Fin 2) ℤ,
        Z.map ((↑) : ℤ → ZMod p) = (Int.castRingHom (ZMod p)).mapMatrix Z from fun _ => rfl,
        RingHom.map_adjugate]
      rfl
    have hDetAdjugate : A.adjugate.det = l := by
      rw [Matrix.det_adjugate, hA]
      simp
    rcases Finset.mem_insert.1 hU with rfl | hU
    · exact ⟨A.adjugate, hDetAdjugate, affineCompatible_adjugate hATau, by rw [hadj, hBoxEq, one_mul]⟩
    · rw [Finset.mem_singleton.1 hU] at hBoxEq
      refine ⟨-A.adjugate, by simp [Matrix.det_neg, hDetAdjugate], affine_compatible_neg (affineCompatible_adjugate hATau), ?_⟩
      rw [hMapNeg, hadj, hBoxEq, neg_one_mul]

open Classical in
theorem frobenius_torsion_of_period_pair (hT : KroneckerFrickeInputs) {K L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L]
    [IsGalois K L] (ι : L →+* ℂ) (p : ℕ) [Fact p.Prime] (hp : 1000 ≤ p) (W : WeierstrassCurve K) (e : (Fin 2 →
        ZMod p) →+ (W.baseChange L).toAffine.Point)
    (he : Function.Injective e ∧ ∀ T, p • T = 0 → T ∈ e.range) (τ : ℍ)
    (hτ : ∃ Λ : PeriodPair, IsCompatiblePeriodPair (W.map (ι.comp (algebraMap K L))) Λ ∧
      (τ : ℂ) = Λ.ω₁ / Λ.ω₂ ∧ ∀ v : Fin 2 → ZMod p, v ≠ 0 →
        ι ((e v).xRep 0) = Λ.weierstrassP (((v 0).val * Λ.ω₂ - (v 1).val * Λ.ω₁) / p) -
          ι (algebraMap K L W.b₂) / 12) (hΔ : W.Δ ≠ 0)
    (l : ℕ) (hl : l.Prime) (hLogBound10 : 5 ≤ l) (hLogHeight2 : l ≠ p) {M : Type} [Field M] [NumberField M] [Algebra L M] (ιM : M →+* ℂ)
    (hCardLt : ιM.comp (algebraMap L M) = ι) (q : HeightOneSpectrum (𝓞 K)) (hq : Ideal.absNorm q.asIdeal = l)
    (w : HeightOneSpectrum (𝓞 L)) (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal)
    (w' : HeightOneSpectrum (𝓞 M)) (hw' : w'.asIdeal.comap (algebraMap (𝓞 L) (𝓞 M)) = w.asIdeal)
    (hj : jInv2 W ≠ 0 ∧ jInv2 W ≠ 1728 ∧ projectiveVanishingOrder q (jInv2 W) = 0 ∧ projectiveVanishingOrder q (jInv2 W - 1728) = 0)
    (σ : L ≃ₐ[K] L) (hσ : IsFrobeniusAt2 l w σ) (conjMatrix2 : Matrix (Fin 2) (Fin 2) (ZMod p))
    (hLogSumNonneg7 : ∀ v, WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[K] L) (e v) = e (conjMatrix2.mulVec v))
    (τ₀ : ℍ) (A : Matrix (Fin 2) (Fin 2) ℤ) (hA : A.det = l) (hATau : IsMobiusTransform A τ₀ τ₀) (j₀ : M)
    (hjZero : ιM j₀ = modularJ τ₀) (hApprox2 : w'.valuation M (algebraMap L M (algebraMap K L (jInv2 W)) - j₀) < 1)
    (hMatch : ∀ (k : Fin 3) (v : Fin 2 → ZMod p), v ≠ 0 → ∃ x : M,
      ιM x = frickeScale k p * frickeFunction k p v τ₀ ∧
      w'.valuation M (algebraMap L M (algebraicFrickeValue k p W (e v)) - x) < 1) :
    ∃ A' : Matrix (Fin 2) (Fin 2) ℤ, A'.det = l ∧ IsMobiusTransform A' τ₀ τ₀ ∧
      A'.map ((↑) : ℤ → ZMod p) = conjMatrix2 := by
  have hSeventh : 7 ≤ p := by omega
  set X : (Fin 2 → ZMod p) → M := fun v =>
    if h : v = 0 then 0 else Classical.choose (hMatch 0 v h) with hX
  have hXFricke : ∀ v, v ≠ 0 → ιM (X v) = frickeScale 0 p * frickeFunction 0 p v τ₀ := fun v hWitness => by
    simp only [hX, hWitness, dite_false]
    exact (Classical.choose_spec (hMatch 0 v hWitness)).1
  have hXY : ∀ v, v ≠ 0 →
      w'.valuation M (algebraMap L M (algebraicFrickeValue 0 p W (e v)) - X v) < 1 := fun v hWitness => by
    simp only [hX, hWitness, dite_false]
    exact (Classical.choose_spec (hMatch 0 v hWitness)).2
  obtain ⟨n₁, hn₁, hval₁⟩ := exists_valuation_extension_power hw
  obtain ⟨n₂, hn₂, hval₂⟩ := exists_valuation_extension_power hw'
  have hunit : ∀ x : K, x ≠ 0 → projectiveVanishingOrder q x = 0 →
      w'.valuation M (algebraMap L M (algebraMap K L x)) = 1 := fun x hx h => by
    rw [hval₂, hval₁, valuation_eq_one_of_order_zero hx h, one_pow, one_pow]
  have hjUnit : w'.valuation M j₀ = 1 :=
    valuation_eq_one_of_close2 _ (hunit _ hj.1 hj.2.2.1) hApprox2
  have hjSub1728Unit : w'.valuation M (j₀ - 1728) = 1 := by
    refine valuation_eq_one_of_close2 _ (hunit _ (sub_ne_zero.2 hj.2.1) hj.2.2.2) ?_
    simpa [map_sub, map_ofNat, sub_sub_sub_cancel_right] using hApprox2
  have hlMemPrime : ((l : 𝓞 M)) ∈ w'.asIdeal := by
    have hlq : ((l : 𝓞 K)) ∈ q.asIdeal := by
      have h := Ideal.absNorm_mem q.asIdeal
      rw [hq] at h
      exact_mod_cast h
    rw [← hw, Ideal.mem_comap, map_natCast] at hlq
    rw [← hw', Ideal.mem_comap, map_natCast] at hlq
    exact hlq
  have hcop : Nat.gcd l (6 * p) = 1 := by
    refine Nat.Coprime.mul_right ?_ ((Nat.coprime_primes hl Fact.out).2 hLogHeight2)
    refine (Nat.Prime.coprime_iff_not_dvd hl).2 fun h => ?_
    have h6 := Nat.le_of_dvd (by norm_num) h
    interval_cases l
    all_goals first | omega | norm_num at hl
  have hSixP : ((6 * p : ℕ) : 𝓞 M) ∉ w'.asIdeal := by
    intro h6
    have h := Nat.gcd_eq_gcd_ab l (6 * p)
    rw [hcop] at h
    have h' := congrArg (Int.cast : ℤ → 𝓞 M) h
    push_cast at h' h6
    have h1 : (1 : 𝓞 M) ∈ w'.asIdeal := by
      rw [h']
      exact add_mem (Ideal.mul_mem_right _ _ hlMemPrime) (Ideal.mul_mem_right _ _ h6)
    exact w'.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)
  exact frobenius_torsion_over_extension hT p hSeventh W e he.1 l hl hLogBound10 hLogHeight2 ιM q hq w hw w'
      hw' σ hσ conjMatrix2 hLogSumNonneg7
    τ₀ A hA hATau X hXFricke hXY
    (fun v hWitness => scaled_fricke_valuation_le_one hT ιM p w' hl τ₀ A hA hATau 0 v hWitness (X v) (hXFricke v hWitness))
    (fun a b ha hb hab hab' =>
      valuation_fricke_sub_eq_one hT ιM p hSeventh w' hSixP τ₀ j₀ hjZero hjUnit hjSub1728Unit X hXFricke a b ha hb hab hab')

end ArithmeticResults
