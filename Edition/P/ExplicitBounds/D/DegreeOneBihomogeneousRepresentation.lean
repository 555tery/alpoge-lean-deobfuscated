/- Reading edition
Constructs bounded denominator, cofactor and numerator polynomials for monic equations of
degree one by evaluating at the root and homogenizing two variable blocks separately.
-/

import P.ExplicitBounds.O.OrderedProjectiveEstimateStages
import P.ExplicitBounds.B.BoundedIntegerPolynomialClosure
import P.ExplicitBounds.L.LinearChartPolynomialConstruction

section

noncomputable section
namespace ArithBounds.ProjectiveEstimates.OrderedLevels
open ArithmeticCore ArithmeticCore.V MvPolynomial ArithmeticCore.V.Vojta
open Fintype (card)

section BoundedPolynomials
variable {γ ι φ : Type}

private def coeffNorm3 {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem coeff_norm_eq_sum_of_support_subset2 {σ : Type} {P : MvPolynomial σ ℤ} {S : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ S) : coeffNorm3 P = ∑ m ∈ S, (P.coeff m).natAbs := by
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [mem_support_iff, not_not] at hm
  rw [hm, Int.natAbs_zero]

private theorem coeff_norm_add_le3 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    coeffNorm3 (P + Q) ≤ coeffNorm3 P + coeffNorm3 Q := by
  classical
  rw [coeff_norm_eq_sum_of_support_subset2 (support_add (p := P) (q := Q)),
    coeff_norm_eq_sum_of_support_subset2 (Finset.subset_union_left (s₂ := Q.support)),
    coeff_norm_eq_sum_of_support_subset2 (Finset.subset_union_right (s₁ := P.support)),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using Int.natAbs_add_le (P.coeff m) (Q.coeff m)

private theorem coeff_norm_monomial2 {σ : Type} (m : σ →₀ ℕ) (c : ℤ) :
    coeffNorm3 (monomial m c) = c.natAbs := by
  classical
  unfold coeffNorm3
  rw [support_monomial]
  split_ifs with h
  · simp [h]
  · simp [coeff_monomial]

private theorem coeff_norm_sum_le3 {σ κ : Type} (s : Finset κ) (f : κ → MvPolynomial σ ℤ) :
    coeffNorm3 (∑ j ∈ s, f j) ≤ ∑ j ∈ s, coeffNorm3 (f j) := by
  classical
  refine Finset.induction_on s (by simp [coeffNorm3]) fun a s ha ih => ?_
  rw [Finset.sum_insert ha, Finset.sum_insert ha]
  exact (coeff_norm_add_le3 _ _).trans (Nat.add_le_add_left ih _)

private def bihomogeneousVariableEmbedding : γ ⊕ ι → Option γ ⊕ PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryVariable ι φ :=
  Sum.elim (fun g => .inl (some g)) fun l => .inr (.inl (some l))

private def parameterDegree (s : γ ⊕ ι →₀ ℕ) : ℕ := s.sum fun v e => Sum.elim (fun _ => e) (fun _ => 0) v

private def variableDegree (s : γ ⊕ ι →₀ ℕ) : ℕ := s.sum fun v e => Sum.elim (fun _ => 0) (fun _ => e) v

private theorem block_degrees_add_eq_total (s : γ ⊕ ι →₀ ℕ) :
    parameterDegree s + variableDegree s = s.sum fun _ e => e := by
  unfold parameterDegree variableDegree
  rw [← Finsupp.sum_add]
  refine Finset.sum_congr rfl fun v _ => ?_
  cases v <;> simp

private def bihomogenizedExponent (K : ℕ) (s : γ ⊕ ι →₀ ℕ) :
    Option γ ⊕ PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryVariable ι φ →₀ ℕ :=
  s.mapDomain bihomogeneousVariableEmbedding + Finsupp.single (.inl none) (K - parameterDegree s) +
    Finsupp.single (.inr (.inl none)) (K - variableDegree s)

private def liftMonomials (φ : Type) (K : ℕ) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    MvPolynomial (Option γ ⊕ PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryVariable ι φ) ℤ :=
  ∑ s ∈ P.support, monomial (bihomogenizedExponent K s) (P.coeff s)

private theorem eval_params_and_vars_monomial {κ μ R : Type} [CommRing R] (c : κ → R) (x : μ → R)
    (m : κ ⊕ μ →₀ ℕ) (a : ℤ) :
    evalParamsAndVars c x (monomial m a) = a * m.prod fun v e => Sum.elim c x v ^ e := by
  simp [evalParamsAndVars, eval₂_monomial]

private theorem block_scale_prod_eq_powers {R : Type} [CommRing R] (N M : R) (s : γ ⊕ ι →₀ ℕ) :
    (s.prod fun v e => Sum.elim (fun _ => N) (fun _ => M) v ^ e) =
      N ^ parameterDegree s * M ^ variableDegree s := by
  unfold parameterDegree variableDegree Finsupp.sum Finsupp.prod
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  cases v <;> simp

private theorem eval_bihomogenization (K : ℕ) (P : MvPolynomial (γ ⊕ ι) ℤ) (hK : P.totalDegree ≤ K)
    {R : Type} [CommRing R] (c' : Option γ → R) (x : PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryVariable ι φ →
        R) (c : γ → R) (t
        : ι → R)
    (hc : ∀ g, c' (some g) = c' none * c g) (hx : ∀ l, x (.inl (some l)) = x (.inl none) * t l) :
    evalParamsAndVars c' x (liftMonomials φ K P) = (c' none * x (.inl none)) ^ K * evalParamsAndVars c t P := by
  have hElimEq : ∀ v, Sum.elim c' x (bihomogeneousVariableEmbedding (φ := φ) v) =
      Sum.elim (fun _ => c' none) (fun _ => x (.inl none)) v * Sum.elim c t v := by
    rintro (g | l) <;> simp [bihomogeneousVariableEmbedding, hc, hx]
  have hEvalMonomial : ∀ s ∈ P.support, evalParamsAndVars c' x (monomial (bihomogenizedExponent K s) (P.coeff s)) =
      (c' none * x (.inl none)) ^ K * evalParamsAndVars c t (monomial s (P.coeff s)) := by
    intro s hs
    have hd := (le_totalDegree hs).trans hK
    have hlr := block_degrees_add_eq_total s
    have e1 : c' none ^ parameterDegree s * c' none ^ (K - parameterDegree s) = c' none ^ K := by
      rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    have e2 :
        x (.inl none) ^ variableDegree s * x (.inl none) ^ (K - variableDegree s) = x (.inl none) ^ K := by
      rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    rw [eval_params_and_vars_monomial, eval_params_and_vars_monomial, bihomogenizedExponent,
      Finsupp.prod_add_index' (by simp) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_add_index' (by simp) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp),
      Finsupp.prod_mapDomain_index (by simp) (fun _ _ _ => pow_add _ _ _)]
    simp only [hElimEq, mul_pow, Finsupp.prod_mul, block_scale_prod_eq_powers, Sum.elim_inl, Sum.elim_inr]
    rw [← e1, ← e2]
    ring
  simp only [liftMonomials, map_sum]
  conv_rhs => rw [P.as_sum]
  rw [map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl hEvalMonomial

private theorem bounded_bihomogenization (K : ℕ) {P : MvPolynomial (γ ⊕ ι) ℤ} (hP : Bounded2 K P) :
    Bounded2 (2 * K) (liftMonomials φ K P) := by
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_), ?_⟩
  · refine (totalDegree_monomial_le _ _).trans ?_
    have hd := (le_totalDegree hs).trans hP.1
    have hlr := block_degrees_add_eq_total s
    rw [bihomogenizedExponent, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl,
      Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
    change (s.sum fun _ e => e) + _ + _ ≤ _
    simp only [id_eq]
    omega
  · have h : coeffNorm3 (liftMonomials φ K P) ≤ coeffNorm3 P :=
      (coeff_norm_sum_le3 _ _).trans_eq (by simp only [coeff_norm_monomial2]; rfl)
    exact h.trans (hP.2.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))

end BoundedPolynomials

section Laws
variable {σ κ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}

private theorem bounded_mono14 (h : g ≤ g') (hP : Bounded2 g P) : Bounded2 g' P :=
  (EffectiveChain.polynomial_bound_properties_hold2 σ σ g g' P 0).1 h hP

private theorem bounded_X2 (i : σ) : Bounded2 1 (X i : MvPolynomial σ ℤ) :=
  (EffectiveChain.polynomial_bound_properties_hold2 σ σ 0 0 0 0).2.2.1 i

private theorem bounded_neg3 (hP : Bounded2 g P) : Bounded2 g (-P) :=
  (EffectiveChain.polynomial_bound_properties_hold2 σ σ g 0 P 0).2.2.2.2.1 hP

private theorem bounded_add3 (hP : Bounded2 g P) (hQ : Bounded2 g Q) : Bounded2 (g + 1) (P + Q) :=
  (EffectiveChain.polynomial_bound_properties_hold2 σ σ g 0 P Q).2.2.2.2.2.1 hP hQ

private theorem bounded_mul5 (hP : Bounded2 g P) (hQ : Bounded2 g' Q) : Bounded2 (g + g') (P * Q) :=
  (EffectiveChain.polynomial_bound_properties_hold2 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem bounded_pow2 (hP : Bounded2 g P) (k : ℕ) : Bounded2 (k * g) (P ^ k) :=
  (EffectiveChain.polynomial_bound_properties_hold2 σ σ g 0 P 0).2.2.2.2.2.2.2.1 hP k

private theorem bounded_sum3 (s : Finset κ) (f : κ → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, Bounded2 g (f i)) :
    Bounded2 (g + s.card) (∑ i ∈ s, f i) :=
  ((EffectiveChain.polynomial_bound_properties_hold2 σ κ g 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f hf).1

private theorem bounded_finset_prod_uniform (s : Finset κ) (f : κ → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, Bounded2 g (f i)) :
    Bounded2 (s.card * g) (∏ i ∈ s, f i) :=
  ((EffectiveChain.polynomial_bound_properties_hold2 σ κ g 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f hf).2

private theorem bounded_polynomial_eval {q : Polynomial (MvPolynomial σ ℤ)} {r : MvPolynomial σ ℤ}
    (hq : UnivariateCoefficientBound g q) (hr : Bounded2 g r) : Bounded2 ((g + 1) ^ 2) (q.eval r) := by
  rw [Polynomial.eval_eq_sum_range]
  have hCoeffBounded : ∀ i ∈ Finset.range (q.natDegree + 1), Bounded2 (g + g * g) (q.coeff i * r ^ i) :=
    fun i hi => bounded_mono14 (Nat.add_le_add_left (Nat.mul_le_mul_right g
      (by have := Finset.mem_range.mp hi; have := hq.1; omega)) g)
      (bounded_mul5 (hq.2 i) (bounded_pow2 hr i))
  refine bounded_mono14 ?_ (bounded_sum3 _ _ hCoeffBounded)
  rw [Finset.card_range]
  have := hq.1
  nlinarith

end Laws

section System
variable {γ ι ζ φ : Type} [Fintype φ]

private def degreeOneDenominator (K A : ℕ) (leftPoly2 :
    MvPolynomial (Option γ ⊕ PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryVariable ι φ) ℤ)
    (factors2 denominators : φ → MvPolynomial (Option γ ⊕ PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryVariable
        ι φ) ℤ) : MvPolynomial (Option γ ⊕
             PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryVariable ι φ) ℤ :=
  (X (.inl none) * X (.inr (.inl none))) ^ (K + 1) *
    (X (.inr (.inl none)) ^ A * leftPoly2 * (∏ f, factors2 f) *
      (∏ f, (X (.inr (PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryVariable.sideVariable f true)) * X (.inr
          (PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryVariable.sideVariable f false)))) *
      X (.inr (.inr (.inr 0))) * X (.inr (.inr (.inr 1))) *
      ∑ f, X (.inr (.inr (.inl (f, 2)))) * X (.inr (PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryVariable.sideVariable f true)) ^ A
          * denominators f)

private def degreeOneCofactor (K e : ℕ) (leftPoly2 rightPoly2 :
    MvPolynomial (Option γ ⊕ PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryVariable ι φ) ℤ)
    (factors2 : φ → MvPolynomial (Option γ ⊕ PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryVariable ι φ) ℤ) :
        MvPolynomial (Option γ ⊕
             PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryVariable ι φ) ℤ :=
  X (.inl none) * X (.inr (.inl none)) * rightPoly2 * leftPoly2 * (∏ f, factors2 f) *
    (∏ f, (X (.inr (PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryVariable.sideVariable f true)) * X (.inr
        (PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryVariable.sideVariable f false)))) *
    X (.inr (.inr (.inr 0))) * (X (.inl none) * X (.inr (.inl none))) ^ K * X (.inr (.inl none)) ^ e

private def degreeOneNumerator (K A : ℕ) (leftPoly2 :
    MvPolynomial (Option γ ⊕ PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryVariable ι φ) ℤ)
    (factors2 denominators : φ → MvPolynomial (Option γ ⊕ PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryVariable ι φ) ℤ)
    (evalFamily3 : φ × ζ → MvPolynomial (Option γ ⊕ PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryVariable ι φ) ℤ) :
    PeriodBounds.QuotientAndDeterminantSizeBounds.ChartOutputIndex ζ φ →
        MvPolynomial (Option γ ⊕ PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryVariable ι φ) ℤ :=
  fun l => Option.elim l
    ((X (.inl none) * X (.inr (.inl none))) ^ (K + 1) *
      (X (.inr (.inl none)) ^ A * leftPoly2 * (∏ f, factors2 f) *
        (∏ f, (X (.inr (PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryVariable.sideVariable f true)) * X (.inr
            (PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryVariable.sideVariable f false)))) *
        X (.inr (.inr (.inr 1)))) *
      (X (.inr (.inr (.inr 1))) *
          ∑ f, X (.inr (.inr (.inl (f, 2)))) * X (.inr
              (PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryVariable.sideVariable f true))
              ^ A * denominators f -
        X (.inr (.inr (.inr 0))) *
          ∑ f, X (.inr (.inr (.inl (f, 3)))) * X (.inr
              (PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryVariable.sideVariable f false))
              ^ A * denominators f))
    fun idx => (X (.inl none) * X (.inr (.inl none))) ^ (K + 1) *
      (X (.inr (.inl none)) ^ A * (∏ f, factors2 f) *
        (∏ f, (X (.inr (PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryVariable.sideVariable f true)) * X (.inr
            (PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryVariable.sideVariable f false)))) *
        X (.inr (.inr (.inr 0))) * X (.inr (.inr (.inr 1))) *
        ∑ f, X (.inr (.inr (.inl (f, 2)))) * X (.inr
            (PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryVariable.sideVariable f true)) ^
            A * denominators f) *
      (X (.inr (PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryVariable.sideVariable idx.1 idx.2.1)) *
          evalFamily3 (idx.1, idx.2.2))

open Classical in
private theorem degree_one_representation_identities (𝒜 : MonicEquationData γ ι ζ φ) (hW : 𝒜.W.natDegree = 1) (K A e : ℕ)
    (leftPoly2 rightPoly2 : MvPolynomial (Option γ ⊕ PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryVariable ι φ) ℤ)
    (factors2 denominators : φ → MvPolynomial (Option γ ⊕ PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryVariable ι φ) ℤ)
    (evalFamily3 : φ × ζ → MvPolynomial (Option γ ⊕ PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryVariable ι φ) ℤ)
    (hD : ∀ (R : Type) [CommRing R] (c' : Option γ →
        R) (x : PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryVariable ι φ → R) (c : γ
        → R) (t : ι → R),
      (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        evalParamsAndVars c' x leftPoly2 = (c' none * x (.inl none)) ^ K * evalParamsAndVars c t 𝒜.D)
    (hP : ∀ (R : Type) [CommRing R] (c' : Option γ →
        R) (x : PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryVariable ι φ → R) (c : γ
        → R) (t : ι → R),
      (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        evalParamsAndVars c' x rightPoly2 =
          (c' none * x (.inl none)) ^ K * evalParamsAndVars c t (∏ f, (𝒜.β f).eval (-𝒜.W.coeff 0)))
    (hB : ∀ (R : Type) [CommRing R] (c' : Option γ →
        R) (x : PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryVariable ι φ → R) (c : γ
        → R) (t : ι → R),
      (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        ∀ f, evalParamsAndVars c' x (factors2 f) =
          (c' none * x (.inl none)) ^ K * evalParamsAndVars c t ((𝒜.β f).eval (-𝒜.W.coeff 0)))
    (hDataZ : ∀ (R : Type) [CommRing R] (c' : Option γ →
        R) (x : PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryVariable ι φ → R) (c : γ
             → R) (t : ι → R),
      (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        ∀ index6 : φ × ζ, evalParamsAndVars c' x (evalFamily3 index6) =
          (c' none * x (.inl none)) ^ K * evalParamsAndVars c t ((𝒜.z index6.1 index6.2).eval (-𝒜.W.coeff 0)))
    (hE : ∀ (R : Type) [CommRing R] (c' : Option γ →
        R) (x : PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryVariable ι φ → R) (c : γ
        → R) (t : ι → R),
      (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        ∀ f, evalParamsAndVars c' x (denominators f) = (c' none * x (.inl none)) ^ K *
          evalParamsAndVars c t (𝒜.D * ∏ f' ∈ Finset.univ.erase f, (𝒜.β f').eval (-𝒜.W.coeff 0))) :
    PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryPresentationCondition 𝒜 A e (degreeOneDenominator
        K A leftPoly2 factors2 denominators) (degreeOneCofactor K e leftPoly2 rightPoly2 factors2)
        (degreeOneNumerator K A leftPoly2 factors2 denominators
        evalFamily3) := by
  intro R _ c' x
  refine ⟨fun hu => ?_, fun c t Θ hc hx hΘ => ?_⟩
  · simp only [degreeOneDenominator, map_mul, map_pow, PeriodBounds.QuotientAndDeterminantSizeBounds.chart_eval_X,
      Sum.elim_inl, Sum.elim_inr] at hu
    have h := (IsUnit.mul_iff.mp hu).1
    rw [isUnit_pow_succ_iff, IsUnit.mul_iff] at h
    exact h
  · have hRecover := PeriodBounds.QuotientAndDeterminantSizeBounds.eval_at_root_of_linear_eq_substitute 𝒜 hW c t Θ hΘ
    have hEvalSum : ∀ j s, evalParamsAndVars c' x
          (∑ f, X (.inr (.inr (.inl (f, j)))) * X (.inr
              (PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryVariable.sideVariable f s)) ^
              A * denominators f) =
        (c' none * x (.inl none)) ^ K *
          PeriodBounds.QuotientAndDeterminantSizeBounds.clearedWeightedSum A x (evalParamsAndVars c t 𝒜.D)
            (fun f => evalParamsAndVars c t ((𝒜.β f).eval (-𝒜.W.coeff 0))) j s := by
      intro j s
      simp only [map_sum, map_mul, map_pow, PeriodBounds.QuotientAndDeterminantSizeBounds.chart_eval_X, Sum.elim_inr, hE R c' x c t hc
          hx, map_prod,
        PeriodBounds.QuotientAndDeterminantSizeBounds.clearedWeightedSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      ring
    simp only [degreeOneDenominator, degreeOneCofactor, hRecover, map_mul, map_pow, map_prod,
        PeriodBounds.QuotientAndDeterminantSizeBounds.chart_eval_X,
        Sum.elim_inl,
      Sum.elim_inr,
      hD R c' x c t hc hx, hP R c' x c t hc hx, hB R c' x c t hc hx, hEvalSum]
    have hN := fun (h₁ : IsUnit (c' none)) (h₂ : IsUnit (x (.inl none))) => (h₁.mul h₂).pow K
    refine ⟨?_, by ring, ?_⟩
    · rw [IsUnit.mul_iff, isUnit_pow_succ_iff, IsUnit.mul_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        simp only [IsUnit.mul_iff, IsUnit.prod_iff, Finset.mem_univ, true_implies, hN h1 h2,
          h2.pow A, true_and] at h3
        obtain ⟨⟨⟨⟨⟨hD', hB'⟩, hn'⟩, hU'⟩, hM'⟩, hW'⟩ := h3
        refine ⟨h1, h2, hD', hB', fun f s => ?_, fun j => ?_, hW'⟩
        · cases s
          exacts [(hn' f).2, (hn' f).1]
        · fin_cases j
          exacts [hU', hM']
      · rintro ⟨h1, h2, hD', hB', hn', hU', hW'⟩
        refine ⟨⟨h1, h2⟩, ?_⟩
        simp only [IsUnit.mul_iff, IsUnit.prod_iff, Finset.mem_univ, true_implies, hN h1 h2,
          h2.pow A, true_and]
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
          dsimp only [degreeOneNumerator, Option.elim] at h'
          simp only [map_mul, map_pow, map_prod, PeriodBounds.QuotientAndDeterminantSizeBounds.chart_eval_X, Sum.elim_inl,
              Sum.elim_inr,
            hB R c' x c t hc hx,
            hDataZ R c' x c t hc hx, hEvalSum] at h'
          exact (PeriodBounds.QuotientAndDeterminantSizeBounds.unit_equations_iff_of_cross_mul hu hD' (by ring)).mp h'
        · have h' := h none
          dsimp only [degreeOneNumerator, Option.elim] at h'
          simp only [map_mul, map_pow, map_prod, map_sub, PeriodBounds.QuotientAndDeterminantSizeBounds.chart_eval_X, Sum.elim_inl,
              Sum.elim_inr,
            hD R c' x c t hc hx, hB R c' x c t hc hx, hEvalSum] at h'
          exact (PeriodBounds.QuotientAndDeterminantSizeBounds.unit_equation_iff_scaled_sum hu (hU'.mul hW') (by ring)).mp h'
      · rintro ⟨hs, hn⟩ l
        rcases l with _ | ⟨f, s, i⟩
        · dsimp only [degreeOneNumerator, Option.elim]
          simp only [map_mul, map_pow, map_prod, map_sub, PeriodBounds.QuotientAndDeterminantSizeBounds.chart_eval_X, Sum.elim_inl,
              Sum.elim_inr,
            hD R c' x c t hc hx, hB R c' x c t hc hx, hEvalSum]
          exact (PeriodBounds.QuotientAndDeterminantSizeBounds.unit_equation_iff_scaled_sum hu (hU'.mul hW') (by ring)).mpr hn
        · dsimp only [degreeOneNumerator, Option.elim]
          simp only [map_mul, map_pow, map_prod, PeriodBounds.QuotientAndDeterminantSizeBounds.chart_eval_X, Sum.elim_inl,
              Sum.elim_inr,
            hB R c' x c t hc hx,
            hDataZ R c' x c t hc hx, hEvalSum]
          exact (PeriodBounds.QuotientAndDeterminantSizeBounds.unit_equations_iff_of_cross_mul hu hD' (by ring)).mpr (hs f s i)

end System

section Bounds
variable {γ ι ζ φ : Type} [Fintype φ]

private theorem degree_one_polynomial_bounds {g H K A e : ℕ} (hφ : card φ ≤ g) (hA : A ≤ g) (he : e ≤ g) (hK : K ≤ H)
    {leftPoly2 rightPoly2 : MvPolynomial (Option γ ⊕ PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryVariable ι φ) ℤ}
    {factors2 denominators : φ → MvPolynomial (Option γ ⊕ PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryVariable ι φ) ℤ}
    {evalFamily3 : φ × ζ → MvPolynomial (Option γ ⊕ PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryVariable ι φ) ℤ}
        (hD : Bounded2 H leftPoly2) (hP :
             Bounded2 H rightPoly2)
    (hB : ∀ f, Bounded2 H (factors2 f)) (hE : ∀ f, Bounded2 H (denominators f)) (hDataZ : ∀ index6, Bounded2 H (evalFamily3 index6)) :
    Bounded2 (4 * (g + 2) * (H + 2)) (degreeOneDenominator K A leftPoly2 factors2 denominators) ∧
      Bounded2 (4 * (g + 2) * (H + 2)) (degreeOneCofactor K e leftPoly2 rightPoly2 factors2) ∧
      ∀ l, Bounded2 (4 * (g + 2) * (H + 2)) (degreeOneNumerator K A leftPoly2 factors2 denominators evalFamily3 l) := by
  have hCardMul : card φ * H ≤ g * H := Nat.mul_le_mul_right H hφ
  have hProdBound : ∀ u v : Option γ ⊕ PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryVariable ι φ, Bounded2 (1 + 1) (X u * X v :
      MvPolynomial _ ℤ) :=
    fun u v => bounded_mul5 (bounded_X2 u) (bounded_X2 v)
  have hProdBounded : Bounded2 (card φ * H) (∏ f, factors2 f) := by
    simpa using bounded_finset_prod_uniform Finset.univ factors2 fun f _ => hB f
  have hProdPairs : Bounded2 (card φ * (1 + 1))
      (∏ f, (X (.inr (PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryVariable.sideVariable f true)) * X (.inr
          (PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryVariable.sideVariable f false)) :
        MvPolynomial (Option γ ⊕ PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryVariable ι φ) ℤ)) := by
    simpa using bounded_finset_prod_uniform Finset.univ _ fun f _ => hProdBound _ _
  have hTermBounded : ∀ (j : Fin 4) (s : Bool), Bounded2 (1 + A * 1 + H + card φ)
      (∑ f, X (.inr (.inr (.inl (f, j)))) * X (.inr (PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryVariable.sideVariable f s)) ^ A *
          denominators f :
        MvPolynomial (Option γ ⊕ PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryVariable ι φ) ℤ) := by
    intro j s
    simpa using bounded_sum3 Finset.univ _ fun f _ =>
      bounded_mul5 (bounded_mul5 (bounded_X2 _) (bounded_pow2 (bounded_X2 _) A)) (hE f)
  have hTotalBounded : Bounded2 (A * 1 + H + card φ * H + card φ * (1 + 1) + 1 + 1)
      (X (.inr (.inl none)) ^ A * leftPoly2 * (∏ f, factors2 f) *
        (∏ f, (X (.inr (PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryVariable.sideVariable f true)) * X (.inr
            (PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryVariable.sideVariable f false)))) *
        X (.inr (.inr (.inr 0))) * X (.inr (.inr (.inr 1)))) :=
    bounded_mul5 (bounded_mul5 (bounded_mul5 (bounded_mul5 (bounded_mul5 (bounded_pow2 (bounded_X2 _) A) hD) hProdBounded) hProdPairs)
      (bounded_X2 _)) (bounded_X2 _)
  refine ⟨bounded_mono14 ?_ (bounded_mul5 (bounded_pow2 (hProdBound _ _) (K + 1)) (bounded_mul5 hTotalBounded (hTermBounded 2 true))),
    bounded_mono14 ?_ (bounded_mul5 (bounded_mul5 (bounded_mul5 (bounded_mul5 (bounded_mul5 (bounded_mul5 (bounded_mul5
      (hProdBound _ _) hP) hD) hProdBounded) hProdPairs) (bounded_X2 _)) (bounded_pow2 (hProdBound _ _) K))
      (bounded_pow2 (bounded_X2 _) e)),
    ?_⟩
  · nlinarith
  · nlinarith
  rintro (_ | ⟨f, s, i⟩)
  · have hsub := bounded_add3 (bounded_mono14 (le_max_left _ (1 + (1 + A * 1 + H + card φ)))
      (bounded_mul5 (bounded_X2 (.inr (.inr (.inr 1)))) (hTermBounded 2 true)))
      (bounded_mono14 (le_max_right (1 + (1 + A * 1 + H + card φ)) _)
        (bounded_neg3 (bounded_mul5 (bounded_X2 (.inr (.inr (.inr 0)))) (hTermBounded 3 false))))
    rw [← sub_eq_add_neg, max_self] at hsub
    have hBoundedProd2 := bounded_mul5 (bounded_mul5 (bounded_mul5 (bounded_mul5
      (bounded_pow2 (bounded_X2 (.inr (.inl none))) A) hD) hProdBounded) hProdPairs) (bounded_X2 (.inr (.inr (.inr 1))))
    refine bounded_mono14 ?_ (bounded_mul5 (bounded_mul5 (bounded_pow2 (hProdBound _ _) (K + 1)) hBoundedProd2) hsub)
    nlinarith
  · have hBoundedProd2 := bounded_mul5 (bounded_mul5 (bounded_mul5 (bounded_mul5
      (bounded_pow2 (bounded_X2 (.inr (.inl none))) A) hProdBounded) hProdPairs)
      (bounded_X2 (.inr (.inr (.inr 0))))) (bounded_X2 (.inr (.inr (.inr 1))))
    refine bounded_mono14 ?_ (bounded_mul5 (bounded_mul5 (bounded_pow2 (hProdBound _ _) (K + 1))
      (bounded_mul5 hBoundedProd2 (hTermBounded 2 true))) (bounded_mul5 (bounded_X2 _) (hDataZ _)))
    nlinarith

private theorem base_growth_le_next {a : ℕ} {G G' : ℕ → ℕ} (h : ForwardStep a G G') (b : ℕ) :
    baseGrowth a b ≤ G' b := by
  obtain ⟨⟨hmono, hInflate⟩, hG'⟩ := h
  have hLeG : ∀ y, y ≤ G y := fun y =>
    (Nat.lt_of_lt_of_le (by omega : y < a + y + 2)
      (Nat.le_self_pow (by positivity) (a + y + 2))).le.trans (hInflate y)
  have hLeIter : ∀ n y, y ≤ G^[n] y := by
    intro n
    induction n with
    | zero => intro y; rfl
    | succ n ih => intro y; rw [Function.iterate_succ_apply']; exact (ih y).trans (hLeG _)
  calc baseGrowth a b ≤ G b := hInflate b
    _ ≤ G (G^[8] b) := hmono (hLeIter 8 b)
    _ = G^[9] b := (Function.iterate_succ_apply' G 8 b).symm
    _ ≤ G' b := hG' b

private theorem degree_one_bound_le_base_growth (a g : ℕ) : 4 * (g + 2) * (2 * (g + 1) ^ 3 + 2) ≤ baseGrowth a g := by
  have h1 : (g + 1) ^ 3 ≤ (g + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h2 : 8 ≤ (g + 2) ^ 3 := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ (g + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h3 : 16 ≤ (g + 2) ^ 4 := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ (g + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  calc 4 * (g + 2) * (2 * (g + 1) ^ 3 + 2) ≤ 16 * (g + 2) ^ 4 := by nlinarith
    _ ≤ (g + 2) ^ 4 * (g + 2) ^ 4 := Nat.mul_le_mul_right _ h3
    _ = (g + 2) ^ 8 := by ring
    _ ≤ (a + g + 2) ^ 8 := Nat.pow_le_pow_left (by omega) 8
    _ ≤ (a + g + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega)
        (le_trans (by norm_num : 8 ≤ 10 ^ 2) (Nat.pow_le_pow_left (by omega) 2))

end Bounds

open Classical in
private theorem exists_bounded_den_cof_num_of_degree_one {γ ι ζ φ : Type} [Fintype φ] (𝒜 : MonicEquationData γ ι ζ φ)
    (hW : 𝒜.W.natDegree = 1) (K A e g : ℕ) (hφ : card φ ≤ g) (hA : A ≤ g) (he : e ≤ g)
    (hDBounded3 : Bounded2 K 𝒜.D) (hPK : Bounded2 K (∏ f, (𝒜.β f).eval (-𝒜.W.coeff 0)))
    (hBK : ∀ f, Bounded2 K ((𝒜.β f).eval (-𝒜.W.coeff 0)))
    (hEvalBounded : ∀ index6 : φ × ζ, Bounded2 K ((𝒜.z index6.1 index6.2).eval (-𝒜.W.coeff 0)))
    (hCofactorBounded : ∀ f, Bounded2 K (𝒜.D * ∏ f' ∈ Finset.univ.erase f, (𝒜.β f').eval (-𝒜.W.coeff 0))) :
    ∃ den cof num, Bounded2 (4 * (g + 2) * (2 * K + 2)) den ∧
      Bounded2 (4 * (g + 2) * (2 * K + 2)) cof ∧
      (∀ l, Bounded2 (4 * (g + 2) * (2 * K + 2)) (num l)) ∧
          PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryPresentationCondition 𝒜 A e den cof
          num := by
  have hb := degree_one_polynomial_bounds (ζ := ζ) (H := 2 * K) (K := K) hφ hA he (by omega)
    (bounded_bihomogenization (φ := φ) K hDBounded3) (bounded_bihomogenization (φ := φ) K hPK)
    (fun f => bounded_bihomogenization (φ := φ) K (hBK f)) (fun f => bounded_bihomogenization (φ := φ) K (hCofactorBounded f))
    (fun index6 => bounded_bihomogenization (φ := φ) K (hEvalBounded index6))
  refine ⟨_, _, _, hb.1, hb.2.1, hb.2.2, degree_one_representation_identities 𝒜 hW K A e (liftMonomials φ K 𝒜.D)
    (liftMonomials φ K (∏ f, (𝒜.β f).eval (-𝒜.W.coeff 0)))
    (fun f => liftMonomials φ K ((𝒜.β f).eval (-𝒜.W.coeff 0)))
    (fun f => liftMonomials φ K (𝒜.D * ∏ f' ∈ Finset.univ.erase f, (𝒜.β f').eval (-𝒜.W.coeff 0)))
    (fun index6 => liftMonomials φ K ((𝒜.z index6.1 index6.2).eval (-𝒜.W.coeff 0))) ?_ ?_ ?_ ?_ ?_⟩
  · exact fun R _ c' x c t hc hx => eval_bihomogenization K _ hDBounded3.1 c' x c t hc hx
  · exact fun R _ c' x c t hc hx => eval_bihomogenization K _ hPK.1 c' x c t hc hx
  · exact fun R _ c' x c t hc hx f => eval_bihomogenization K _ (hBK f).1 c' x c t hc hx
  · exact fun R _ c' x c t hc hx index6 => eval_bihomogenization K _ (hEvalBounded index6).1 c' x c t hc hx
  · exact fun R _ c' x c t hc hx f => eval_bihomogenization K _ (hCofactorBounded f).1 c' x c t hc hx

theorem ForwardStepInputs.degree_one_representation_holds : holdsAfterForwardStep EffectiveChain.degreeOneRepresentation := by
  intro a G G' hG2 γ ι ζ φ _ _ 𝒜 A e g hW hsize hcov
  classical
  obtain ⟨hKey, hNatDeg, hGoodAll, hBetaAux⟩ := hcov
  have hφ : card φ ≤ g := by omega
  have hr : Bounded2 g (-𝒜.W.coeff 0) := bounded_neg3 (hNatDeg.2 0)
  have hβ : ∀ f, Bounded2 ((g + 1) ^ 2) ((𝒜.β f).eval (-𝒜.W.coeff 0)) :=
    fun f => bounded_polynomial_eval (hBetaAux f) hr
  have hgb : g ≤ (g + 1) ^ 2 := by nlinarith
  have hPowLe : (g + 1) ^ 2 ≤ (g + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  have hPK : Bounded2 ((g + 1) ^ 3) (∏ f, (𝒜.β f).eval (-𝒜.W.coeff 0)) := by
    refine bounded_mono14 ?_ (bounded_finset_prod_uniform Finset.univ _ fun f _ => hβ f)
    rw [Finset.card_univ]
    calc card φ * (g + 1) ^ 2 ≤ (g + 1) * (g + 1) ^ 2 := Nat.mul_le_mul_right _ (by omega)
      _ = (g + 1) ^ 3 := by ring
  have hCofactorBounded : ∀ f, Bounded2 ((g + 1) ^ 3)
      (𝒜.D * ∏ f' ∈ Finset.univ.erase f, (𝒜.β f').eval (-𝒜.W.coeff 0)) := by
    intro f
    refine bounded_mono14 ?_ (bounded_mul5 hKey (bounded_finset_prod_uniform _ _ fun f' _ => hβ f'))
    have hc : (Finset.univ.erase f).card ≤ g := (Finset.card_le_univ _).trans hφ
    calc g + (Finset.univ.erase f).card * (g + 1) ^ 2 ≤ (g + 1) ^ 2 + g * (g + 1) ^ 2 :=
          Nat.add_le_add hgb (Nat.mul_le_mul_right _ hc)
      _ = (g + 1) ^ 3 := by ring
  obtain ⟨den, cof, num, h1, h2, h3, hp⟩ :=
    exists_bounded_den_cof_num_of_degree_one 𝒜 hW ((g + 1) ^ 3) A e g hφ (by omega) (by omega)
    (bounded_mono14 (hgb.trans hPowLe) hKey) hPK (fun f => bounded_mono14 hPowLe (hβ f))
    (fun index6 => bounded_mono14 hPowLe (bounded_polynomial_eval (hGoodAll index6.1 index6.2) hr)) hCofactorBounded
  have hT := (degree_one_bound_le_base_growth a g).trans (base_growth_le_next hG2 g)
  exact ⟨den, cof, num, bounded_mono14 hT h1, bounded_mono14 hT h2,
    fun l => bounded_mono14 hT (h3 l), hp⟩

end ArithBounds.ProjectiveEstimates.OrderedLevels
