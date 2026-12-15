/- Reading edition
Homogenizes parameters and variables separately and constructs a bounded quotient
representation for period data whose defining polynomial has degree one.
-/

module
public import P.Vojta.E.EffectiveHeightTransferStatements
public import P.Vojta.G.GrowthIterationAndJumpClosure
public import P.Arithmetic.S.SmallPolynomialClosure
public import P.Vojta.L.LinearPeriodQuotientConstruction

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Vojta.TransferCertificate
open MvPolynomial ArithmeticCore.V.QuotientClosure
open ArithmeticCore.UniformSelection.PolyNorms (coeffNatAbsSum5 coeff_l1_norm_mul_le coeff_l1_norm_sum_le coeff_l1_norm_monomial coeff_l1_norm_add_le coeff_l1_norm_neg)
open Fintype (card)

namespace DegreeOneQuotientStep

def leftCoordinateMap (γ ι φ : Type) : γ ⊕ ι → Option γ ⊕ GridBoundary ι φ :=
  Sum.elim (fun g => .inl (some g)) fun l => .inr (.inl (some l))

def parameterDegree2 {γ ι : Type} (s : γ ⊕ ι →₀ ℕ) : ℕ := s.sum fun v n => Sum.elim (fun _ => n) (fun _ => 0) v

def variableDegree2 {γ ι : Type} (s : γ ⊕ ι →₀ ℕ) : ℕ := s.sum fun v n => Sum.elim (fun _ => 0) (fun _ => n) v

theorem parameter_add_variable_degree {γ ι : Type} (s : γ ⊕ ι →₀ ℕ) :
    parameterDegree2 s + variableDegree2 s = s.sum fun _ n => n := by
  unfold parameterDegree2 variableDegree2
  rw [← Finsupp.sum_add]
  congr 1
  funext v n
  cases v <;> simp

theorem monomial_eval_scale_blocks {γ ι R : Type} [CommRing R] (u w : R) (c : γ → R) (t : ι → R) (s : γ ⊕ ι →₀ ℕ) :
    (s.prod fun v n => Sum.elim (fun g => u * c g) (fun l => w * t l) v ^ n) =
      u ^ parameterDegree2 s * w ^ variableDegree2 s * s.prod fun v n => Sum.elim c t v ^ n := by
  unfold parameterDegree2 variableDegree2 Finsupp.prod Finsupp.sum
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  cases v <;> simp [mul_pow]

def bihomogenize2 {γ ι : Type} (φ : Type) (K : ℕ) (P : MvPolynomial (γ ⊕ ι) ℤ) : MvPolynomial (Option γ ⊕ GridBoundary ι φ) ℤ :=
  ∑ s ∈ P.support, C (P.coeff s) * rename (leftCoordinateMap γ ι φ) (monomial s 1) * X (.inl none) ^ (K - parameterDegree2 s) *
    X (.inr (.inl none)) ^ (K - variableDegree2 s)

theorem eval_homogenize_with {γ ι φ R : Type} [CommRing R] {K : ℕ} (P : MvPolynomial (γ ⊕ ι) ℤ)
    (hK : P.totalDegree ≤ K) (c' : Option γ → R) (x : GridBoundary ι φ → R) (c : γ → R) (t : ι → R)
    (hc : ∀ g, c' (some g) = c' none * c g) (hx : ∀ l, x (.inl (some l)) = x (.inl none) * t l) :
    evaluationHom2 c' x (bihomogenize2 φ K P) = (c' none * x (.inl none)) ^ K * evaluationHom2 c t P := by
  conv_rhs => rw [P.as_sum]
  simp only [bihomogenize2, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hd := parameter_add_variable_degree s
  have hs' := (le_totalDegree hs).trans hK
  have hFun : (Sum.elim c' x ∘ leftCoordinateMap γ ι φ) = Sum.elim (fun g => c' none * c g) fun l => x (.inl none) * t l := by
    funext v
    cases v <;> simp [leftCoordinateMap, hc, hx]
  have h1 : c' none ^ K = c' none ^ parameterDegree2 s * c' none ^ (K - parameterDegree2 s) := by rw [← pow_add]; congr 1; omega
  have h2 : x (.inl none) ^ K = x (.inl none) ^ variableDegree2 s * x (.inl none) ^ (K - variableDegree2 s) := by
    rw [← pow_add]; congr 1; omega
  simp only [evaluationHom2, map_mul, map_pow, coe_eval₂Hom, eval₂_C, eval₂_X, eval₂_rename, hFun, eval₂_monomial,
    monomial_eval_scale_blocks, Sum.elim_inl, Sum.elim_inr, mul_pow, h1, h2, map_one]
  ring

theorem bounded_mono102 {σ : Type} {a b : ℕ} {P : MvPolynomial σ ℤ} (h : a ≤ b) (hP : Bounded2 a P) : Bounded2 b P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem bounded_homogenize_with {γ ι : Type} (φ : Type) {b K : ℕ} {P : MvPolynomial (γ ⊕ ι) ℤ} (hP : Bounded2 b P)
    (hK : b ≤ K) : Bounded2 (2 * K) (bihomogenize2 φ K P) := by
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_), (coeff_l1_norm_sum_le _ _).trans ?_⟩
  · have hd := parameter_add_variable_degree s
    have hs' := (le_totalDegree hs).trans hP.1
    have h4 := totalDegree_mul (C (P.coeff s) * rename (leftCoordinateMap γ ι φ) (monomial s 1) * X (.inl none) ^
      (K - parameterDegree2 s)) (X (.inr (.inl none)) ^ (K - variableDegree2 s) : MvPolynomial (Option γ ⊕ GridBoundary ι φ) ℤ)
    have h3 := totalDegree_mul (C (P.coeff s) * rename (leftCoordinateMap γ ι φ) (monomial s 1))
      (X (.inl none) ^ (K - parameterDegree2 s) : MvPolynomial (Option γ ⊕ GridBoundary ι φ) ℤ)
    have h2 := totalDegree_mul (C (P.coeff s) : MvPolynomial (Option γ ⊕ GridBoundary ι φ) ℤ)
      (rename (leftCoordinateMap γ ι φ) (monomial s 1))
    have hr := totalDegree_rename_le (leftCoordinateMap γ ι φ) (monomial s (1 : ℤ))
    rw [totalDegree_C] at h2
    rw [totalDegree_X_pow] at h3 h4
    rw [totalDegree_monomial _ one_ne_zero] at hr
    omega
  · calc _ ≤ ∑ s ∈ P.support, (P.coeff s).natAbs := Finset.sum_le_sum fun s _ => by
          have hXsAux : ∀ (v : Option γ ⊕ GridBoundary ι φ) (k : ℕ), coeffNatAbsSum5 (X v ^ k : MvPolynomial _ ℤ) = 1 := by
            intro v k
            rw [X_pow_eq_monomial, coeff_l1_norm_monomial]
            rfl
          refine (coeff_l1_norm_mul_le _ _).trans ?_
          rw [hXsAux, mul_one]
          refine (coeff_l1_norm_mul_le _ _).trans ?_
          rw [hXsAux, mul_one]
          refine (coeff_l1_norm_mul_le _ _).trans ?_
          rw [C_apply, coeff_l1_norm_monomial, rename_monomial, coeff_l1_norm_monomial]
          simp
      _ ≤ 2 ^ b := hP.2
      _ ≤ 2 ^ (2 * K) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem bounded_X {σ : Type} (i : σ) : Bounded2 1 (X i : MvPolynomial σ ℤ) :=
  ⟨(totalDegree_X i).le, by rw [show (∑ a ∈ (X i : MvPolynomial σ ℤ).support, ((X i : MvPolynomial σ ℤ).coeff a).natAbs)
    = coeffNatAbsSum5 (X i : MvPolynomial σ ℤ) from rfl, X, coeff_l1_norm_monomial]; norm_num⟩

theorem bounded_mul30 {σ : Type} {a b : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded2 a P) (hQ : Bounded2 b Q) :
    Bounded2 (a + b) (P * Q) :=
  ⟨(totalDegree_mul P Q).trans (add_le_add hP.1 hQ.1),
    (coeff_l1_norm_mul_le P Q).trans (by rw [pow_add]; exact Nat.mul_le_mul hP.2 hQ.2)⟩

theorem bounded_pow {σ : Type} {a : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 a P) (k : ℕ) :
    Bounded2 (k * a) (P ^ k) := by
  induction k with
  | zero => exact ⟨by simp, by simp⟩
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact bounded_mul30 ih hP

theorem bounded_prod15 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) {k : ℕ} (hf : ∀ i ∈ s, Bounded2 k (f i)) :
    Bounded2 (s.card * k) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp⟩
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.succ_mul, add_comm]
    exact bounded_mul30 (hf a (by simp)) (ih fun i hi => hf i (by simp [hi]))

theorem bounded_sum13 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) {k : ℕ} (hf : ∀ i ∈ s, Bounded2 k (f i)) :
    Bounded2 (k + s.card) (∑ i ∈ s, f i) := by
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => (hf i hi).1.trans (by omega)),
    (coeff_l1_norm_sum_le _ _).trans ?_⟩
  calc ∑ i ∈ s, coeffNatAbsSum5 (f i) ≤ ∑ _i ∈ s, 2 ^ k := Finset.sum_le_sum fun i hi => (hf i hi).2
    _ = s.card * 2 ^ k := by simp
    _ ≤ 2 ^ s.card * 2 ^ k := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
    _ = 2 ^ (k + s.card) := by rw [pow_add, mul_comm]

theorem bounded_neg2 {σ : Type} {a : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 a P) : Bounded2 a (-P) :=
  ⟨(totalDegree_neg P).le.trans hP.1, (coeff_l1_norm_neg P).le.trans hP.2⟩

theorem bounded_sub {σ : Type} {a : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded2 a P) (hQ : Bounded2 a Q) :
    Bounded2 (a + 1) (P - Q) := by
  refine ⟨(totalDegree_sub P Q).trans (max_le (hP.1.trans (by omega)) (hQ.1.trans (by omega))), ?_⟩
  rw [sub_eq_add_neg]
  refine (coeff_l1_norm_add_le _ _).trans ?_
  rw [coeff_l1_norm_neg, pow_succ, mul_two]
  exact Nat.add_le_add hP.2 hQ.2

theorem bounded_eval_of_univariate_bound {σ : Type} {g : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} {y : MvPolynomial σ ℤ}
    (hq : UnivariateCoefficientBound g q) (hy : Bounded2 g y) : Bounded2 ((g + 1) ^ 2) (q.eval y) := by
  rw [Polynomial.eval_eq_sum_range]
  have h := bounded_sum13 (Finset.range (q.natDegree + 1)) (fun i => q.coeff i * y ^ i) (k := g + g * g)
    fun i hi => bounded_mono102 (Nat.add_le_add_left (Nat.mul_le_mul_right _
      ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hq.1)) _) (bounded_mul30 (hq.2 i) (bounded_pow hy i))
  rw [Finset.card_range] at h
  exact bounded_mono102 (by nlinarith [hq.1]) h

variable {γ ι ζ φ : Type} [Fintype φ]

def quotientDenominator (A K : ℕ) (denomPoly : MvPolynomial (Option γ ⊕ GridBoundary ι φ) ℤ) (auxValue hSmulMem : φ → MvPolynomial (Option γ ⊕ GridBoundary ι φ) ℤ) :
    MvPolynomial (Option γ ⊕ GridBoundary ι φ) ℤ :=
  (X (.inl none) * X (.inr (.inl none))) ^ (K + 1) *
    (X (.inr (.inl none)) ^ A * denomPoly * (∏ f, auxValue f) *
      (∏ f, (X (.inr (GridBoundary.exists_shift_large_norm_denominator f true)) * X (.inr (GridBoundary.exists_shift_large_norm_denominator f false)))) *
      X (.inr (.inr (.inr 0))) * X (.inr (.inr (.inr 1))) *
      ∑ f, X (.inr (.inr (.inl (f, 2)))) * X (.inr (GridBoundary.exists_shift_large_norm_denominator f true)) ^ A * hSmulMem f)

def quotientDistinguishedNumerator (e K : ℕ) (denomPoly IsLocallyRealPartHolomorphic : MvPolynomial (Option γ ⊕ GridBoundary ι φ) ℤ) (auxValue : φ → MvPolynomial (Option γ ⊕ GridBoundary ι φ) ℤ) :
    MvPolynomial (Option γ ⊕ GridBoundary ι φ) ℤ :=
  X (.inl none) * X (.inr (.inl none)) * IsLocallyRealPartHolomorphic * denomPoly * (∏ f, auxValue f) *
    (∏ f, (X (.inr (GridBoundary.exists_shift_large_norm_denominator f true)) * X (.inr (GridBoundary.exists_shift_large_norm_denominator f false)))) *
    X (.inr (.inr (.inr 0))) * (X (.inl none) * X (.inr (.inl none))) ^ K * X (.inr (.inl none)) ^ e

def quotientCoordinateNumerator (A K : ℕ) (denomPoly : MvPolynomial (Option γ ⊕ GridBoundary ι φ) ℤ) (auxValue hSmulMem : φ → MvPolynomial (Option γ ⊕ GridBoundary ι φ) ℤ)
    (pairPolys : φ × ζ → MvPolynomial (Option γ ⊕ GridBoundary ι φ) ℤ) : HasTranscendenceBound ζ φ → MvPolynomial (Option γ ⊕ GridBoundary ι φ) ℤ :=
  fun l => Option.elim l
    ((X (.inl none) * X (.inr (.inl none))) ^ (K + 1) *
      (X (.inr (.inl none)) ^ A * denomPoly * (∏ f, auxValue f) *
        (∏ f, (X (.inr (GridBoundary.exists_shift_large_norm_denominator f true)) * X (.inr (GridBoundary.exists_shift_large_norm_denominator f false)))) *
        X (.inr (.inr (.inr 1)))) *
      (X (.inr (.inr (.inr 1))) *
          ∑ f, X (.inr (.inr (.inl (f, 2)))) * X (.inr (GridBoundary.exists_shift_large_norm_denominator f true)) ^ A * hSmulMem f -
        X (.inr (.inr (.inr 0))) *
          ∑ f, X (.inr (.inr (.inl (f, 3)))) * X (.inr (GridBoundary.exists_shift_large_norm_denominator f false)) ^ A * hSmulMem f))
    fun rest => (X (.inl none) * X (.inr (.inl none))) ^ (K + 1) *
      (X (.inr (.inl none)) ^ A * (∏ f, auxValue f) *
        (∏ f, (X (.inr (GridBoundary.exists_shift_large_norm_denominator f true)) * X (.inr (GridBoundary.exists_shift_large_norm_denominator f false)))) *
        X (.inr (.inr (.inr 0))) * X (.inr (.inr (.inr 1))) *
        ∑ f, X (.inr (.inr (.inl (f, 2)))) * X (.inr (GridBoundary.exists_shift_large_norm_denominator f true)) ^ A * hSmulMem f) *
      (X (.inr (GridBoundary.exists_shift_large_norm_denominator rest.1 rest.2.1)) * pairPolys (rest.1, rest.2.2))

open ArithmeticCore.V.QuotientClosure.Auxiliary42 Classical in
theorem quotient_representation_of_degree_one (𝒜 : PeriodRepresentation γ ι ζ φ) (A e K : ℕ) (hW : 𝒜.W.natDegree = 1)
    (denomPoly IsLocallyRealPartHolomorphic : MvPolynomial (Option γ ⊕ GridBoundary ι φ) ℤ) (auxValue hSmulMem : φ → MvPolynomial (Option γ ⊕ GridBoundary ι φ) ℤ)
    (pairPolys : φ × ζ → MvPolynomial (Option γ ⊕ GridBoundary ι φ) ℤ)
    (hD : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : GridBoundary ι φ → R) (c : γ → R) (t : ι → R),
      (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        evaluationHom2 c' x denomPoly = (c' none * x (.inl none)) ^ K * evaluationHom2 c t 𝒜.D)
    (hP : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : GridBoundary ι φ → R) (c : γ → R) (t : ι → R),
      (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        evaluationHom2 c' x IsLocallyRealPartHolomorphic = (c' none * x (.inl none)) ^ K * evaluationHom2 c t (∏ f, (𝒜.β f).eval (-𝒜.W.coeff 0)))
    (hB : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : GridBoundary ι φ → R) (c : γ → R) (t : ι → R),
      (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        ∀ f, evaluationHom2 c' x (auxValue f) = (c' none * x (.inl none)) ^ K * evaluationHom2 c t ((𝒜.β f).eval (-𝒜.W.coeff 0)))
    (hDataZ : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : GridBoundary ι φ → R) (c : γ → R) (t : ι → R),
      (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        ∀ bounds_pull : φ × ζ, evaluationHom2 c' x (pairPolys bounds_pull) =
          (c' none * x (.inl none)) ^ K * evaluationHom2 c t ((𝒜.z bounds_pull.1 bounds_pull.2).eval (-𝒜.W.coeff 0)))
    (hE : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : GridBoundary ι φ → R) (c : γ → R) (t : ι → R),
      (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        ∀ f, evaluationHom2 c' x (hSmulMem f) = (c' none * x (.inl none)) ^ K *
          evaluationHom2 c t (𝒜.D * ∏ f' ∈ Finset.univ.erase f, (𝒜.β f').eval (-𝒜.W.coeff 0))) :
    QuotientRepresentation 𝒜 A e (quotientDenominator A K denomPoly auxValue hSmulMem) (quotientDistinguishedNumerator e K denomPoly IsLocallyRealPartHolomorphic auxValue) (quotientCoordinateNumerator A K denomPoly auxValue hSmulMem pairPolys) := by
  unfold quotientDenominator quotientDistinguishedNumerator quotientCoordinateNumerator
  refine fun R _ c' x => ⟨fun hu => ?_, fun c t Θ hc hx hΘ => ?_⟩
  · simp only [map_mul, map_pow, eval_params_vars_X, Sum.elim_inl, Sum.elim_inr] at hu
    have h := (IsUnit.mul_iff.mp hu).1
    rw [isUnit_pow_succ_iff, IsUnit.mul_iff] at h
    exact h
  · have hThetaInput := eval_coeff_poly_of_linear_root 𝒜 hW c t Θ hΘ
    have hSumEval : ∀ j s, evaluationHom2 c' x (∑ f, X (.inr (.inr (.inl (f, j)))) * X (.inr (GridBoundary.exists_shift_large_norm_denominator f s)) ^ A * hSmulMem f) =
        (c' none * x (.inl none)) ^ K *
          gridCofactorSum A x (evaluationHom2 c t 𝒜.D) (fun f => evaluationHom2 c t ((𝒜.β f).eval (-𝒜.W.coeff 0))) j s := by
      intro j s
      simp only [map_sum, map_mul, map_pow, eval_params_vars_X, Sum.elim_inr, hE R c' x c t hc hx, map_prod, gridCofactorSum,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      ring
    simp only [hThetaInput, map_mul, map_pow, map_prod, eval_params_vars_X, Sum.elim_inl, Sum.elim_inr,
      hD R c' x c t hc hx, hP R c' x c t hc hx, hB R c' x c t hc hx, hSumEval]
    have hN := fun (h₁ : IsUnit (c' none)) (h₂ : IsUnit (x (.inl none))) => (h₁.mul h₂).pow K
    refine ⟨?_, by ring, ?_⟩
    · rw [IsUnit.mul_iff, isUnit_pow_succ_iff, IsUnit.mul_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        simp only [IsUnit.mul_iff, IsUnit.prod_iff, Finset.mem_univ, true_implies, hN h1 h2, h2.pow A,
          true_and] at h3
        obtain ⟨⟨⟨⟨⟨hD', hB'⟩, hn'⟩, hU'⟩, hM'⟩, hW'⟩ := h3
        refine ⟨h1, h2, hD', hB', fun f s => ?_, fun j => ?_, hW'⟩
        · cases s
          exacts [(hn' f).2, (hn' f).1]
        · fin_cases j
          exacts [hU', hM']
      · rintro ⟨h1, h2, hD', hB', hn', hU', hW'⟩
        refine ⟨⟨h1, h2⟩, ?_⟩
        simp only [IsUnit.mul_iff, IsUnit.prod_iff, Finset.mem_univ, true_implies, hN h1 h2, h2.pow A, true_and]
        exact ⟨⟨⟨⟨⟨hD', hB'⟩, fun f => ⟨hn' f true, hn' f false⟩⟩, hU' 0⟩, hU' 1⟩, hW'⟩
    · intro hu w
      have h := hu
      rw [IsUnit.mul_iff, isUnit_pow_succ_iff, IsUnit.mul_iff] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      simp only [IsUnit.mul_iff, IsUnit.prod_iff, Finset.mem_univ, true_implies, hN h1 h2, h2.pow A,
        true_and] at h3
      obtain ⟨⟨⟨⟨⟨hD', -⟩, -⟩, hU'⟩, -⟩, hW'⟩ := h3
      constructor
      · intro h
        refine ⟨fun f s i => ?_, ?_⟩
        · have h' := h (some (f, s, i))
          dsimp only [Option.elim] at h'
          simp only [map_mul, map_pow, map_prod, eval_params_vars_X, Sum.elim_inl, Sum.elim_inr, hB R c' x c t hc hx,
            hDataZ R c' x c t hc hx, hSumEval] at h'
          exact (mul_eq_iff_of_unit_cross_mul hu hD' (by ring)).mp h'
        · have h' := h none
          dsimp only [Option.elim] at h'
          simp only [map_mul, map_pow, map_prod, map_sub, eval_params_vars_X, Sum.elim_inl, Sum.elim_inr,
            hD R c' x c t hc hx, hB R c' x c t hc hx, hSumEval] at h'
          exact (mul_eq_iff_of_unit_cross_sub hu (hU'.mul hW') (by ring)).mp h'
      · rintro ⟨hs, hn⟩ l
        rcases l with _ | ⟨f, s, i⟩
        · dsimp only [Option.elim]
          simp only [map_mul, map_pow, map_prod, map_sub, eval_params_vars_X, Sum.elim_inl, Sum.elim_inr,
            hD R c' x c t hc hx, hB R c' x c t hc hx, hSumEval]
          exact (mul_eq_iff_of_unit_cross_sub hu (hU'.mul hW') (by ring)).mpr hn
        · dsimp only [Option.elim]
          simp only [map_mul, map_pow, map_prod, eval_params_vars_X, Sum.elim_inl, Sum.elim_inr, hB R c' x c t hc hx,
            hDataZ R c' x c t hc hx, hSumEval]
          exact (mul_eq_iff_of_unit_cross_mul hu hD' (by ring)).mpr (hs f s i)


theorem twenty_mul_cubic_sq_le_lift {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) :
    20 * ((2 * (g + 1) ^ 3 + 2) * (2 * (g + 1) ^ 3 + 2)) ≤ G' g := by
  have hThousand : 1000 ≤ G^[2] g := hG.1.thousand_le_iterate g
  have a1 : g + 1 ≤ G^[1] g := hG.1.lowerTail g
  have a2 : g + 1 ≤ G^[2] g := hG.1.up a1 (by norm_num)
  have a3 : (g + 1) ^ 3 ≤ G^[3] g := hG.1.twice_pow_le a2 ((by norm_num : 3 ≤ 1000).trans hThousand)
  have first_index_card_le_two_pow_T : 2 ≤ G^[3] g := hG.1.up ((by norm_num : 2 ≤ 1000).trans hThousand) (by norm_num)
  have hMulLeftLe : 2 * (g + 1) ^ 3 ≤ G^[4] g := hG.1.val_prod_le_add first_index_card_le_two_pow_T a3
  have hMulRightLe : 2 * (g + 1) ^ 3 + 2 ≤ G^[5] g := hG.1.val_add_le hMulLeftLe (hG.1.up first_index_card_le_two_pow_T (by norm_num))
  have hGrowth10 := hG.1.val_prod_le_add hMulRightLe hMulRightLe
  have a7 : 20 * ((2 * (g + 1) ^ 3 + 2) * (2 * (g + 1) ^ 3 + 2)) ≤ G^[7] g :=
    hG.1.val_prod_le_add (hG.1.up ((by norm_num : 20 ≤ 1000).trans hThousand) (by norm_num)) hGrowth10
  exact hG.le a7 (by norm_num)

end DegreeOneQuotientStep

open DegreeOneQuotientStep in
theorem bounded_quotient_of_degree_one : DegreeOneQuotientStep := by
  intro G G' hG γ ι ζ φ _ _ 𝒜 A e g hW hg hS
  classical
  obtain ⟨hDBound6, hFrame, hzb, hBetaBound⟩ := hS
  have hw := bounded_neg2 (hFrame.2 0)
  have hφ : card φ ≤ g := by omega
  have h2 : (g + 1) ^ 2 ≤ (g + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  have hKAux6 : g ≤ (g + 1) ^ 3 := by nlinarith
  have hProdBound : ∀ s : Finset φ, s.card ≤ g → g + s.card * (g + 1) ^ 2 ≤ (g + 1) ^ 3 := fun s hs => by
    have := Nat.mul_le_mul_right ((g + 1) ^ 2) hs
    nlinarith
  have hβ' := fun f => bounded_eval_of_univariate_bound (hBetaBound f) hw
  have totalDepth : Bounded2 ((g + 1) ^ 3) 𝒜.D := bounded_mono102 hKAux6 hDBound6
  have hBIndepPair : ∀ f, Bounded2 ((g + 1) ^ 3) ((𝒜.β f).eval (-𝒜.W.coeff 0)) := fun f => bounded_mono102 h2 (hβ' f)
  have iZ : ∀ bounds_pull : φ × ζ, Bounded2 ((g + 1) ^ 3) ((𝒜.z bounds_pull.1 bounds_pull.2).eval (-𝒜.W.coeff 0)) := fun bounds_pull =>
    bounded_mono102 h2 (bounded_eval_of_univariate_bound (hzb bounds_pull.1 bounds_pull.2) hw)
  have hLocal2 : Bounded2 ((g + 1) ^ 3) (∏ f, (𝒜.β f).eval (-𝒜.W.coeff 0)) :=
    bounded_mono102 ((Nat.le_add_left _ g).trans (hProdBound _ (by simpa using hφ))) (bounded_prod15 _ _ fun f _ => hβ' f)
  have algE : ∀ f, Bounded2 ((g + 1) ^ 3) (𝒜.D * ∏ f' ∈ Finset.univ.erase f, (𝒜.β f').eval (-𝒜.W.coeff 0)) := fun f =>
    bounded_mono102 (hProdBound _ (Finset.card_erase_le.trans (by simpa using hφ)))
      (bounded_mul30 hDBound6 (bounded_prod15 _ _ fun f _ => hβ' f))
  set K := (g + 1) ^ 3 with hK
  set M := 2 * K + 2 with hM
  have hX : ∀ v : Option γ ⊕ GridBoundary ι φ, Bounded2 M (X v) := fun v => bounded_mono102 (by omega) (bounded_X v)
  have hH : ∀ {P : MvPolynomial (γ ⊕ ι) ℤ}, Bounded2 K P → Bounded2 M (bihomogenize2 φ K P) := fun hP =>
    bounded_mono102 (by omega) (bounded_homogenize_with φ hP le_rfl)
  have hfin := twenty_mul_cubic_sq_le_lift hG g
  rw [← hK, ← hM] at hfin
  have hc : (Finset.univ : Finset φ).card ≤ M := by rw [Finset.card_univ]; omega
  have hA : A ≤ M := by omega
  have he : e ≤ M := by omega
  have hK1 : K + 1 ≤ M := by omega
  have h1 : 1 ≤ M := by omega
  refine ⟨quotientDenominator A K (bihomogenize2 φ K 𝒜.D) (fun f => bihomogenize2 φ K ((𝒜.β f).eval (-𝒜.W.coeff 0)))
      (fun f => bihomogenize2 φ K (𝒜.D * ∏ f' ∈ Finset.univ.erase f, (𝒜.β f').eval (-𝒜.W.coeff 0))),
    quotientDistinguishedNumerator e K (bihomogenize2 φ K 𝒜.D) (bihomogenize2 φ K (∏ f, (𝒜.β f).eval (-𝒜.W.coeff 0)))
      (fun f => bihomogenize2 φ K ((𝒜.β f).eval (-𝒜.W.coeff 0))),
    quotientCoordinateNumerator A K (bihomogenize2 φ K 𝒜.D) (fun f => bihomogenize2 φ K ((𝒜.β f).eval (-𝒜.W.coeff 0)))
      (fun f => bihomogenize2 φ K (𝒜.D * ∏ f' ∈ Finset.univ.erase f, (𝒜.β f').eval (-𝒜.W.coeff 0)))
      (fun bounds_pull => bihomogenize2 φ K ((𝒜.z bounds_pull.1 bounds_pull.2).eval (-𝒜.W.coeff 0))), ?_, ?_, ?_,
    quotient_representation_of_degree_one 𝒜 A e K hW _ _ _ _ _
      (fun R _ c' x c t hc hx => eval_homogenize_with _ totalDepth.1 c' x c t hc hx)
      (fun R _ c' x c t hc hx => eval_homogenize_with _ hLocal2.1 c' x c t hc hx)
      (fun R _ c' x c t hc hx f => eval_homogenize_with _ (hBIndepPair f).1 c' x c t hc hx)
      (fun R _ c' x c t hc hx bounds_pull => eval_homogenize_with _ (iZ bounds_pull).1 c' x c t hc hx)
      (fun R _ c' x c t hc hx f => eval_homogenize_with _ (algE f).1 c' x c t hc hx)⟩
  · unfold quotientDenominator
    refine bounded_mono102 (le_trans ?_ hfin) (bounded_mul30 (bounded_pow (bounded_mul30 (hX _) (hX _)) _)
      (bounded_mul30 (bounded_mul30 (bounded_mul30 (bounded_mul30 (bounded_mul30 (bounded_mul30 (bounded_pow (hX _) _) (hH totalDepth))
        (bounded_prod15 _ _ fun f _ => hH (hBIndepPair f))) (bounded_prod15 _ _ fun f _ => bounded_mul30 (hX _) (hX _))) (hX _)) (hX _))
        (bounded_sum13 _ _ fun f _ => bounded_mul30 (bounded_mul30 (hX _) (bounded_pow (hX _) _)) (hH (algE f)))))
    nlinarith [Nat.mul_le_mul_right M hK1, Nat.mul_le_mul_right M hA, Nat.mul_le_mul_right M hc]
  · unfold quotientDistinguishedNumerator
    refine bounded_mono102 (le_trans ?_ hfin) (bounded_mul30 (bounded_mul30 (bounded_mul30 (bounded_mul30 (bounded_mul30
      (bounded_mul30 (bounded_mul30 (bounded_mul30 (hX _) (hX _)) (hH hLocal2)) (hH totalDepth)) (bounded_prod15 _ _ fun f _ => hH (hBIndepPair f)))
      (bounded_prod15 _ _ fun f _ => bounded_mul30 (hX _) (hX _))) (hX _)) (bounded_pow (bounded_mul30 (hX _) (hX _)) _))
      (bounded_pow (hX _) _))
    nlinarith [Nat.mul_le_mul_right M hK1, Nat.mul_le_mul_right M he, Nat.mul_le_mul_right M hc]
  · rintro (_ | rest)
    · refine bounded_mono102 (le_trans ?_ hfin) (bounded_mul30 (bounded_mul30 (bounded_pow (bounded_mul30 (hX _) (hX _)) _)
        (bounded_mul30 (bounded_mul30 (bounded_mul30 (bounded_mul30 (bounded_pow (hX _) _) (hH totalDepth))
          (bounded_prod15 _ _ fun f _ => hH (hBIndepPair f))) (bounded_prod15 _ _ fun f _ => bounded_mul30 (hX _) (hX _))) (hX _)))
        (bounded_sub (bounded_mul30 (hX _) (bounded_sum13 _ _ fun f _ =>
            bounded_mul30 (bounded_mul30 (hX _) (bounded_pow (hX _) _)) (hH (algE f))))
          (bounded_mul30 (hX _) (bounded_sum13 _ _ fun f _ =>
            bounded_mul30 (bounded_mul30 (hX _) (bounded_pow (hX _) _)) (hH (algE f))))))
      nlinarith [Nat.mul_le_mul_right M hK1, Nat.mul_le_mul_right M hA, Nat.mul_le_mul_right M hc]
    · refine bounded_mono102 (le_trans ?_ hfin) (bounded_mul30 (bounded_mul30 (bounded_pow (bounded_mul30 (hX _) (hX _)) _)
        (bounded_mul30 (bounded_mul30 (bounded_mul30 (bounded_mul30 (bounded_mul30 (bounded_pow (hX _) _)
          (bounded_prod15 _ _ fun f _ => hH (hBIndepPair f))) (bounded_prod15 _ _ fun f _ => bounded_mul30 (hX _) (hX _))) (hX _))
          (hX _)) (bounded_sum13 _ _ fun f _ => bounded_mul30 (bounded_mul30 (hX _) (bounded_pow (hX _) _)) (hH (algE f)))))
        (bounded_mul30 (hX _) (hH (iZ _))))
      nlinarith [Nat.mul_le_mul_right M hK1, Nat.mul_le_mul_right M hA, Nat.mul_le_mul_right M hc]
end ArithmeticCore.V.Vojta.TransferCertificate
