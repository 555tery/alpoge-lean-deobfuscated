/- Reading edition
Transports formal-group points through ring maps and Frobenius expansion, tracks
reductions to points mod p, and combines these to show a Frobenius–trace combination of
the formal logarithm has p-integral scaled coefficients.
-/

module
public import P.Consequences.F.FormalWeierstrassLogsAndFrobeniusCriteria

public section

namespace ArithmeticResults

open StatementData PowerSeries WeierstrassCurve

section Maps

variable {A B : Type} [CommRing A] [CommRing B]

private lemma constantCoeff_map2 (f : A →+* B) (g : A⟦X⟧) :
    constantCoeff (g.map f) = f (constantCoeff g) := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply]

private lemma formalPoint_map (f : A →+* B) {W : WeierstrassCurve A} {P : A⟦X⟧ × A⟦X⟧}
    (h : IsFormalWeierstrassPoint W P) : IsFormalWeierstrassPoint (W.map f) (P.1.map f, P.2.map f) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by simp [constantCoeff_map2, h1], by simp [constantCoeff_map2, h2], ?_⟩
  simpa [map_ofNat] using congrArg (PowerSeries.map f) h3

private lemma collinear_map (f : A →+* B) {W : WeierstrassCurve A}
    {P Q S : A⟦X⟧ × A⟦X⟧} (h : IsFormalChordTriple W P Q S) :
    IsFormalChordTriple (W.map f) (P.1.map f, P.2.map f) (Q.1.map f, Q.2.map f)
      (S.1.map f, S.2.map f) := by
  obtain ⟨l, n, hl, h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨l.map f, n.map f, by simp [constantCoeff_map2, hl], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [map_ofNat] using congrArg (PowerSeries.map f) h1
  · simpa [map_ofNat] using congrArg (PowerSeries.map f) h2
  · simpa [map_ofNat] using congrArg (PowerSeries.map f) h3
  · simpa [map_ofNat] using congrArg (PowerSeries.map f) h4
  · simpa [map_ofNat] using congrArg (PowerSeries.map f) h5
  · simpa [map_ofNat] using congrArg (PowerSeries.map f) h6

private lemma formalPoint_expand (q : ℕ) (hq : q ≠ 0) {W : WeierstrassCurve A}
    {P : A⟦X⟧ × A⟦X⟧} (h : IsFormalWeierstrassPoint W P) :
    IsFormalWeierstrassPoint W (expand q hq P.1, expand q hq P.2) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by simp [h1], by simp [h2], ?_⟩
  simpa [expand_C, map_ofNat] using congrArg (expand q hq) h3

private lemma derivative_expand (q : ℕ) (hq : q ≠ 0) (f : A⟦X⟧) :
    PowerSeries.derivative (expand q hq f) =
      expand q hq (PowerSeries.derivative f) * PowerSeries.derivative (X ^ q : A⟦X⟧) := by
  rw [expand_apply, expand_apply, derivative_subst (HasSubst.X_pow hq)]

private lemma formalLog_expand (q : ℕ) (hq : q ≠ 0) {W : WeierstrassCurve A}
    {P : A⟦X⟧ × A⟦X⟧} {φ : A⟦X⟧} (h : IsFormalPointLog W P φ) :
    IsFormalPointLog W (expand q hq P.1, expand q hq P.2) (expand q hq φ) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨by simp [h1], ?_⟩
  have hu : formalDifferentialDenominator W (expand q hq P.1, expand q hq P.2) = expand q hq (formalDifferentialDenominator W P) := by
    simp [formalDifferentialDenominator, expand_C, map_ofNat]
  rw [hu, derivative_expand, derivative_expand, ← h2, map_mul]
  ring

end Maps

section Estimates26

open scoped Classical

variable (W : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime] {K : Type} [Field K]
  [Algebra (ZMod p) K] (ι : (ZMod p)⟦X⟧ →ₐ[ZMod p] K)

private def ReducesToPoint (φ : ℚ⟦X⟧)
    (R : ((W.map (Int.castRingHom (ZMod p))).baseChange K).toAffine.Point) : Prop :=
  ∃ P : ℤ⟦X⟧ × ℤ⟦X⟧, IsIntegralPointWithRationalLog W P φ ∧
    RepresentsAffinePoint (W.map (Int.castRingHom (ZMod p))) ι
      (P.1.map (Int.castRingHom (ZMod p)), P.2.map (Int.castRingHom (ZMod p))) R

private lemma reducesToPoint_zero : ReducesToPoint W p ι 0 0 :=
  ⟨(0, 0), ⟨⟨by simp, by simp, by simp⟩, by simp, by simp⟩, Or.inl ⟨by simp, rfl⟩⟩

variable {W p ι}

private lemma ReducesToPoint.hEps3 (hT : FormalThirdIntersectionExists) (hL : FormalChordLogRelation) (hE : FormalPointEvaluationAndTranscendence)
    (hC : EvaluatedChordTripleSumZero) (hι : Function.Injective ι) {φ ψ : ℚ⟦X⟧}
    {R S : ((W.map (Int.castRingHom (ZMod p))).baseChange K).toAffine.Point}
    (h₁ : ReducesToPoint W p ι φ R) (h₂ : ReducesToPoint W p ι ψ S) :
    ReducesToPoint W p ι (-φ - ψ) (-R - S) := by
  obtain ⟨P, ⟨hP, hφ⟩, hPR⟩ := h₁
  obtain ⟨Q, ⟨hQ, hψ⟩, hQProp⟩ := h₂
  obtain ⟨T, hT', hcol⟩ := hT ℤ W P Q hP hQ
  have hScaleLower6 := formalPoint_map (Int.castRingHom ℚ) hT'
  have hlog := hL ℚ _ _ _ _ φ ψ (formalPoint_map _ hP) (formalPoint_map _ hQ) hScaleLower6
    (collinear_map _ hcol) hφ hψ
  have hT2 := formalPoint_map (Int.castRingHom (ZMod p)) hT'
  obtain ⟨U, hU, -⟩ := (hE (ZMod p) K _ ι hι _ hT2).1
  have hsum := hC (ZMod p) K _ ι hι _ _ _ R S U (formalPoint_map _ hP) (formalPoint_map _ hQ)
    hT2 (collinear_map _ hcol) hPR hQProp hU
  have hU' : U = -R - S := by
    rw [← sub_eq_zero, ← hsum]
    abel
  exact ⟨T, ⟨hT', hlog⟩, hU' ▸ hU⟩

private lemma ReducesToPoint.neg2 (hT : FormalThirdIntersectionExists) (hL : FormalChordLogRelation) (hE : FormalPointEvaluationAndTranscendence)
    (hC : EvaluatedChordTripleSumZero) (hι : Function.Injective ι) {φ : ℚ⟦X⟧}
    {R : ((W.map (Int.castRingHom (ZMod p))).baseChange K).toAffine.Point}
    (h : ReducesToPoint W p ι φ R) : ReducesToPoint W p ι (-φ) (-R) := by
  simpa using h.hEps3 hT hL hE hC hι (reducesToPoint_zero W p ι)

private lemma ReducesToPoint.add (hT : FormalThirdIntersectionExists) (hL : FormalChordLogRelation) (hE : FormalPointEvaluationAndTranscendence)
    (hC : EvaluatedChordTripleSumZero) (hι : Function.Injective ι) {φ ψ : ℚ⟦X⟧}
    {R S : ((W.map (Int.castRingHom (ZMod p))).baseChange K).toAffine.Point}
    (h₁ : ReducesToPoint W p ι φ R) (h₂ : ReducesToPoint W p ι ψ S) :
    ReducesToPoint W p ι (φ + ψ) (R + S) := by
  simpa [neg_sub, sub_neg_eq_add, add_comm] using
    ((h₁.hEps3 hT hL hE hC hι h₂).neg2 hT hL hE hC hι)

private lemma ReducesToPoint.zsmul2 (hT : FormalThirdIntersectionExists) (hL : FormalChordLogRelation) (hE : FormalPointEvaluationAndTranscendence)
    (hC : EvaluatedChordTripleSumZero) (hι : Function.Injective ι) {φ : ℚ⟦X⟧}
    {R : ((W.map (Int.castRingHom (ZMod p))).baseChange K).toAffine.Point}
    (h : ReducesToPoint W p ι φ R) (m : ℤ) : ReducesToPoint W p ι (m • φ) (m • R) := by
  induction m using Int.induction_on with
  | zero => simpa using reducesToPoint_zero W p ι
  | succ m ih => simpa [add_smul] using ih.add hT hL hE hC hι h
  | pred m ih =>
    convert ih.add hT hL hE hC hι (h.neg2 hT hL hE hC hι) using 1 <;>
      rw [sub_smul, one_smul, sub_eq_add_neg]

private lemma ReducesToPoint.expand_frobenius (F : K →ₐ[ZMod p] K) (hF : ∀ z, F z = z ^ p) {φ : ℚ⟦X⟧}
    {R : ((W.map (Int.castRingHom (ZMod p))).baseChange K).toAffine.Point}
    (h : ReducesToPoint W p ι φ R) :
    ReducesToPoint W p ι (PowerSeries.expand p (Fact.out : p.Prime).ne_zero φ)
      (Affine.Point.map (W' := W.map (Int.castRingHom (ZMod p))) F R) := by
  have hp := (Fact.out : p.Prime).ne_zero
  have hι : ∀ f : (ZMod p)⟦X⟧, ι (PowerSeries.expand p hp f) = F (ι f) := by
    intro f
    rw [hF, ← map_pow, ← map_frobenius_expand p hp, ZMod.frobenius_zmod, PowerSeries.map_id]
    rfl
  obtain ⟨P, ⟨hP, hφ⟩, hPR⟩ := h
  refine ⟨(PowerSeries.expand p hp P.1, PowerSeries.expand p hp P.2),
    ⟨formalPoint_expand p hp hP, ?_⟩, ?_⟩
  · simpa using formalLog_expand p hp hφ
  · rcases hPR with ⟨h0, rfl⟩ | ⟨x, y, hxy, rfl, hx, hy⟩
    · dsimp only at h0
      exact Or.inl ⟨by dsimp only; rw [map_expand, h0, map_zero], rfl⟩
    · refine Or.inr ⟨F x, F y, _, Affine.Point.map_some F hxy, ?_, ?_⟩
      · simp only [map_expand, hι, ← map_mul, hx]
      · simp only [map_expand, hι, ← map_mul, hy, map_neg, map_one]

private lemma ReducesToPoint.deep (hD : FormalLogPrimeDivisibility) {ψ : ℚ⟦X⟧} (h : ReducesToPoint W p ι ψ 0)
    (n : ℕ) :
    ¬ p ∣ (coeff n ψ / p : ℚ).den := by
  obtain ⟨P, hP, hPR⟩ := h
  refine hD W P ψ p Fact.out hP (fun m ↦ ?_) n
  rcases hPR with ⟨h0, -⟩ | ⟨x, y, hxy, h0, -⟩
  · dsimp only at h0
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← eq_intCast (Int.castRingHom (ZMod p)),
      ← coeff_map, h0, map_zero]
  · exact absurd h0 (by simp)

private lemma frobenius_combination_den_coprime (hT : FormalThirdIntersectionExists) (hL : FormalChordLogRelation)
    (hE : FormalPointEvaluationAndTranscendence) (hC : EvaluatedChordTripleSumZero) (hG : GoodReductionTraceAndFrobenius) (hB : BadReductionTraceAndFrobenius)
    (hD : FormalLogPrimeDivisibility) (hι : Function.Injective ι) (F : K →ₐ[ZMod p] K) (hF : ∀ z, F z = z ^ p)
    {P : ℤ⟦X⟧ × ℤ⟦X⟧} {φ : ℚ⟦X⟧} (hP : IsIntegralPointWithRationalLog W P φ) (n : ℕ) :
    ¬ p ∣ (coeff n ((p : ℤ) • φ +
      (-primeTrace W p) • PowerSeries.expand p (Fact.out : p.Prime).ne_zero φ +
      goodReductionIndicator W p • PowerSeries.expand p (Fact.out : p.Prime).ne_zero
        (PowerSeries.expand p (Fact.out : p.Prime).ne_zero φ)) / p : ℚ).den := by
  have hPBound4 := formalPoint_map (Int.castRingHom (ZMod p)) hP.1
  obtain ⟨R, hR, -⟩ := (hE (ZMod p) K _ ι hι _ hPBound4).1
  have h0 : ReducesToPoint W p ι φ R := ⟨P, hP, hR⟩
  have h1 := h0.expand_frobenius F hF
  have h2 := h1.expand_frobenius F hF
  have hc : ReducesToPoint W p ι _ (frobeniusQuadraticAction (W.map (Int.castRingHom (ZMod p))) F p
      (-primeTrace W p) (goodReductionIndicator W p) R) :=
    ((h0.zsmul2 hT hL hE hC hι p).add hT hL hE hC hι
      (h1.zsmul2 hT hL hE hC hι (-primeTrace W p))).add hT hL hE hC hι
      (h2.zsmul2 hT hL hE hC hι (goodReductionIndicator W p))
  have hz : frobeniusQuadraticAction (W.map (Int.castRingHom (ZMod p))) F p (-primeTrace W p)
      (goodReductionIndicator W p) R = 0 := by
    by_cases hBadCard : (p : ℤ) ∣ W.Δ
    · simpa [goodReductionIndicator, hBadCard] using (hB W p hBadCard).2 K F hF R
    · have hε : goodReductionIndicator W p = 1 := by simp [goodReductionIndicator, hBadCard]
      rw [hε] at hc ⊢
      rcases hR with ⟨-, rfl⟩ | ⟨x, y, hxy, rfl, hx⟩
      · simp [frobeniusQuadraticAction]
      have hStepError := (hE (ZMod p) K _ ι hι _ hPBound4).2 x y hxy (Or.inr ⟨x, y, hxy, rfl, hx⟩)
      have halg := (hG W p hBadCard).2 K F hF x y hxy hStepError
      obtain ⟨Q, hQ, hQR⟩ := hc
      revert halg hQR
      generalize frobeniusQuadraticAction _ F p (-primeTrace W p) 1 (.some x y hxy) = S
      rintro halg hQR
      rcases S with _ | ⟨x', y', h'⟩
      · rfl
      · have := (hE (ZMod p) K _ ι hι _ (formalPoint_map _ hQ.1)).2 x' y' h' hQR
        exact absurd (by simpa using halg) this
  rw [hz] at hc
  exact hc.deep hD n

end Estimates26

private lemma coeff_frobenius_combination (W : WeierstrassCurve ℤ) (p : ℕ) (hp : p ≠ 0)
    (φ : ℚ⟦X⟧) (n : ℕ) :
    coeff n ((p : ℤ) • φ + (-primeTrace W p) • PowerSeries.expand p hp φ +
      goodReductionIndicator W p • PowerSeries.expand p hp (PowerSeries.expand p hp φ)) =
    p * coeff n φ - (if p ∣ n then primeTrace W p * coeff (n / p) φ else 0) +
      (if p ^ 2 ∣ n then goodReductionIndicator W p * coeff (n / p ^ 2) φ else 0) := by
  rw [← expand_mul, map_add, map_add, map_zsmul, map_zsmul, map_zsmul, coeff_expand,
    coeff_expand, ← sq]
  split_ifs <;> simp [zsmul_eq_mul] <;> ring

theorem formal_log_frobenius_congruence : FrobeniusImpliesLogCongruences := by
  intro hT hL hE hC hG hB hD W P φ hP p n hp
  have := Fact.mk hp
  let K := FractionRing (ZMod p)⟦X⟧
  let ι : (ZMod p)⟦X⟧ →ₐ[ZMod p] K := IsScalarTower.toAlgHom (ZMod p) (ZMod p)⟦X⟧ K
  have hι : Function.Injective ι := IsFractionRing.injective (ZMod p)⟦X⟧ K
  let F : K →ₐ[ZMod p] K := FiniteField.frobeniusAlgHom (ZMod p) K
  have hF : ∀ z, F z = z ^ p := fun z ↦ by simp [F, ZMod.card]
  have := frobenius_combination_den_coprime hT hL hE hC hG hB hD hι F hF hP n
  rwa [coeff_frobenius_combination] at this

end ArithmeticResults
