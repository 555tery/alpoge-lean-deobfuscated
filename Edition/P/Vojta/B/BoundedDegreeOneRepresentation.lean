/- Reading edition
Uses bihomogenization and polynomial size estimates to construct bounded denominators,
cofactors and numerators for representations whose defining polynomial has degree one.
-/

module
public import P.Vojta.W.WittIdentityAndHeightTransferHypotheses
public import P.Vojta.L.LinearPeriodQuotientConstruction
import P.Vojta.B.BoundedIntegerPolynomialClosure

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.FourPointHypotheses
open MvPolynomial ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.TransferCertificate ArithmeticCore.V.QuotientClosure ArithmeticCore.V.QuotientClosure.Auxiliary42
open Fintype (card)

section BoundedPolynomials
variable {γ ι φ : Type}

private def coeffAbsSum {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem coeff_abs_sum_eq_of_support_subset3 {σ : Type} {P : MvPolynomial σ ℤ} {S : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ S) : coeffAbsSum P = ∑ m ∈ S, (P.coeff m).natAbs := by
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [mem_support_iff, not_not] at hm
  rw [hm, Int.natAbs_zero]

private theorem coeff_l1_norm_add_le8 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    coeffAbsSum (P + Q) ≤ coeffAbsSum P + coeffAbsSum Q := by
  classical
  rw [coeff_abs_sum_eq_of_support_subset3 (support_add (p := P) (q := Q)),
    coeff_abs_sum_eq_of_support_subset3 (Finset.subset_union_left (s₂ := Q.support)),
    coeff_abs_sum_eq_of_support_subset3 (Finset.subset_union_right (s₁ := P.support)),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using Int.natAbs_add_le (P.coeff m) (Q.coeff m)

private theorem coeff_l1_norm_monomial_le4 {σ : Type} (m : σ →₀ ℕ) (c : ℤ) :
    coeffAbsSum (monomial m c) = c.natAbs := by
  classical
  unfold coeffAbsSum
  rw [support_monomial]
  split_ifs with h
  · simp [h]
  · simp [coeff_monomial]

private theorem coeff_l1_norm_sum_le8 {σ κ : Type} (s : Finset κ) (f : κ → MvPolynomial σ ℤ) :
    coeffAbsSum (∑ j ∈ s, f j) ≤ ∑ j ∈ s, coeffAbsSum (f j) := by
  classical
  refine Finset.induction_on s (by simp [coeffAbsSum]) fun a s ha ih => ?_
  rw [Finset.sum_insert ha, Finset.sum_insert ha]
  exact (coeff_l1_norm_add_le8 _ _).trans (Nat.add_le_add_left ih _)

private def homogenizingEmbedding : γ ⊕ ι → Option γ ⊕ GridBoundary ι φ :=
  Sum.elim (fun g => .inl (some g)) fun l => .inr (.inl (some l))

private def leftDegree (s : γ ⊕ ι →₀ ℕ) : ℕ := s.sum fun v e => Sum.elim (fun _ => e) (fun _ => 0) v

private def rightDegree (s : γ ⊕ ι →₀ ℕ) : ℕ := s.sum fun v e => Sum.elim (fun _ => 0) (fun _ => e) v

private theorem leftDegree_add_rightDegree (s : γ ⊕ ι →₀ ℕ) :
    leftDegree s + rightDegree s = s.sum fun _ e => e := by
  unfold leftDegree rightDegree
  rw [← Finsupp.sum_add]
  refine Finset.sum_congr rfl fun v _ => ?_
  cases v <;> simp

private def homogenizedExponent3 (K : ℕ) (s : γ ⊕ ι →₀ ℕ) : Option γ ⊕ GridBoundary ι φ →₀ ℕ :=
  s.mapDomain homogenizingEmbedding + Finsupp.single (.inl none) (K - leftDegree s) +
    Finsupp.single (.inr (.inl none)) (K - rightDegree s)

private def bihomogenize (φ : Type) (K : ℕ) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    MvPolynomial (Option γ ⊕ GridBoundary ι φ) ℤ :=
  ∑ s ∈ P.support, monomial (homogenizedExponent3 K s) (P.coeff s)

private theorem evalParamsVars_monomial {κ μ R : Type} [CommRing R] (c : κ → R) (x : μ → R)
    (m : κ ⊕ μ →₀ ℕ) (a : ℤ) :
    evaluationHom2 c x (monomial m a) = a * m.prod fun v e => Sum.elim c x v ^ e := by
  simp [evaluationHom2, eval₂_monomial]

private theorem prod_sum_elim_pow_eq {R : Type} [CommRing R] (N M : R) (s : γ ⊕ ι →₀ ℕ) :
    (s.prod fun v e => Sum.elim (fun _ => N) (fun _ => M) v ^ e) =
      N ^ leftDegree s * M ^ rightDegree s := by
  unfold leftDegree rightDegree Finsupp.sum Finsupp.prod
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  cases v <;> simp

private theorem evalParamsVars_bihomogenize (K : ℕ) (P : MvPolynomial (γ ⊕ ι) ℤ) (hK : P.totalDegree ≤ K)
    {R : Type} [CommRing R] (c' : Option γ → R) (x : GridBoundary ι φ → R) (c : γ → R) (t : ι → R)
    (hc : ∀ g, c' (some g) = c' none * c g) (hx : ∀ l, x (.inl (some l)) = x (.inl none) * t l) :
    evaluationHom2 c' x (bihomogenize φ K P) = (c' none * x (.inl none)) ^ K * evaluationHom2 c t P := by
  have hElimEq : ∀ v, Sum.elim c' x (homogenizingEmbedding (φ := φ) v) =
      Sum.elim (fun _ => c' none) (fun _ => x (.inl none)) v * Sum.elim c t v := by
    rintro (g | l) <;> simp [homogenizingEmbedding, hc, hx]
  have hMonomial : ∀ s ∈ P.support, evaluationHom2 c' x (monomial (homogenizedExponent3 K s) (P.coeff s)) =
      (c' none * x (.inl none)) ^ K * evaluationHom2 c t (monomial s (P.coeff s)) := by
    intro s hs
    have hd := (le_totalDegree hs).trans hK
    have hlr := leftDegree_add_rightDegree s
    have e1 : c' none ^ leftDegree s * c' none ^ (K - leftDegree s) = c' none ^ K := by
      rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    have e2 :
        x (.inl none) ^ rightDegree s * x (.inl none) ^ (K - rightDegree s) = x (.inl none) ^ K := by
      rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    rw [evalParamsVars_monomial, evalParamsVars_monomial, homogenizedExponent3,
      Finsupp.prod_add_index' (by simp) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_add_index' (by simp) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp),
      Finsupp.prod_mapDomain_index (by simp) (fun _ _ _ => pow_add _ _ _)]
    simp only [hElimEq, mul_pow, Finsupp.prod_mul, prod_sum_elim_pow_eq, Sum.elim_inl, Sum.elim_inr]
    rw [← e1, ← e2]
    ring
  simp only [bihomogenize, map_sum]
  conv_rhs => rw [P.as_sum]
  rw [map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl hMonomial

private theorem bounded_bihomogenize (K : ℕ) {P : MvPolynomial (γ ⊕ ι) ℤ} (hP : Bounded2 K P) :
    Bounded2 (2 * K) (bihomogenize φ K P) := by
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_), ?_⟩
  · refine (totalDegree_monomial_le _ _).trans ?_
    have hd := (le_totalDegree hs).trans hP.1
    have hlr := leftDegree_add_rightDegree s
    rw [homogenizedExponent3, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl,
      Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
    change (s.sum fun _ e => e) + _ + _ ≤ _
    simp only [id_eq]
    omega
  · have h : coeffAbsSum (bihomogenize φ K P) ≤ coeffAbsSum P :=
      (coeff_l1_norm_sum_le8 _ _).trans_eq (by simp only [coeff_l1_norm_monomial_le4]; rfl)
    exact h.trans (hP.2.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))

end BoundedPolynomials


section Laws
variable {σ κ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}

private theorem bounded_mono14 (h : g ≤ g') (hP : Bounded2 g P) : Bounded2 g' P :=
  (polynomial_bound_properties2 σ σ g g' P 0).1 h hP

private theorem bounded_X2 (i : σ) : Bounded2 1 (X i : MvPolynomial σ ℤ) :=
  (polynomial_bound_properties2 σ σ 0 0 0 0).2.2.1 i

private theorem bounded_neg3 (hP : Bounded2 g P) : Bounded2 g (-P) :=
  (polynomial_bound_properties2 σ σ g 0 P 0).2.2.2.2.1 hP

private theorem bounded_add3 (hP : Bounded2 g P) (hQ : Bounded2 g Q) : Bounded2 (g + 1) (P + Q) :=
  (polynomial_bound_properties2 σ σ g 0 P Q).2.2.2.2.2.1 hP hQ

private theorem bounded_mul5 (hP : Bounded2 g P) (hQ : Bounded2 g' Q) : Bounded2 (g + g') (P * Q) :=
  (polynomial_bound_properties2 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem bounded_pow2 (hP : Bounded2 g P) (k : ℕ) : Bounded2 (k * g) (P ^ k) :=
  (polynomial_bound_properties2 σ σ g 0 P 0).2.2.2.2.2.2.2.1 hP k

private theorem bounded_sum_add_card (s : Finset κ) (f : κ → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, Bounded2 g (f i)) :
    Bounded2 (g + s.card) (∑ i ∈ s, f i) :=
  ((polynomial_bound_properties2 σ κ g 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f hf).1

private theorem bounded_prod_card_mul (s : Finset κ) (f : κ → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, Bounded2 g (f i)) :
    Bounded2 (s.card * g) (∏ i ∈ s, f i) :=
  ((polynomial_bound_properties2 σ κ g 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f hf).2

private theorem bounded_eval {q : Polynomial (MvPolynomial σ ℤ)} {r : MvPolynomial σ ℤ}
    (hq : UnivariateCoefficientBound g q) (hr : Bounded2 g r) : Bounded2 ((g + 1) ^ 2) (q.eval r) := by
  rw [Polynomial.eval_eq_sum_range]
  have hCoeffBounded : ∀ i ∈ Finset.range (q.natDegree + 1), Bounded2 (g + g * g) (q.coeff i * r ^ i) :=
    fun i hi => bounded_mono14 (Nat.add_le_add_left (Nat.mul_le_mul_right g
      (by have := Finset.mem_range.mp hi; have := hq.1; omega)) g)
      (bounded_mul5 (hq.2 i) (bounded_pow2 hr i))
  refine bounded_mono14 ?_ (bounded_sum_add_card _ _ hCoeffBounded)
  rw [Finset.card_range]
  have := hq.1
  nlinarith

end Laws

section System
variable {γ ι ζ φ : Type} [Fintype φ]

private def quotientDenominator2 (K A : ℕ) (basePoly : MvPolynomial (Option γ ⊕ GridBoundary ι φ) ℤ)
    (factorPolys auxPolys : φ → MvPolynomial (Option γ ⊕ GridBoundary ι φ) ℤ) : MvPolynomial (Option γ ⊕ GridBoundary ι φ) ℤ :=
  (X (.inl none) * X (.inr (.inl none))) ^ (K + 1) *
    (X (.inr (.inl none)) ^ A * basePoly * (∏ f, factorPolys f) *
      (∏ f, (X (.inr (GridBoundary.exists_shift_large_norm_denominator f true)) * X (.inr (GridBoundary.exists_shift_large_norm_denominator f false)))) *
      X (.inr (.inr (.inr 0))) * X (.inr (.inr (.inr 1))) *
      ∑ f, X (.inr (.inr (.inl (f, 2)))) * X (.inr (GridBoundary.exists_shift_large_norm_denominator f true)) ^ A * auxPolys f)

private def quotientCofactor (K e : ℕ) (basePoly rhsPoly : MvPolynomial (Option γ ⊕ GridBoundary ι φ) ℤ)
    (factorPolys : φ → MvPolynomial (Option γ ⊕ GridBoundary ι φ) ℤ) : MvPolynomial (Option γ ⊕ GridBoundary ι φ) ℤ :=
  X (.inl none) * X (.inr (.inl none)) * rhsPoly * basePoly * (∏ f, factorPolys f) *
    (∏ f, (X (.inr (GridBoundary.exists_shift_large_norm_denominator f true)) * X (.inr (GridBoundary.exists_shift_large_norm_denominator f false)))) *
    X (.inr (.inr (.inr 0))) * (X (.inl none) * X (.inr (.inl none))) ^ K * X (.inr (.inl none)) ^ e

private def quotientNumerators (K A : ℕ) (basePoly : MvPolynomial (Option γ ⊕ GridBoundary ι φ) ℤ)
    (factorPolys auxPolys : φ → MvPolynomial (Option γ ⊕ GridBoundary ι φ) ℤ)
    (pairPolys : φ × ζ → MvPolynomial (Option γ ⊕ GridBoundary ι φ) ℤ) :
    HasTranscendenceBound ζ φ → MvPolynomial (Option γ ⊕ GridBoundary ι φ) ℤ :=
  fun l => Option.elim l
    ((X (.inl none) * X (.inr (.inl none))) ^ (K + 1) *
      (X (.inr (.inl none)) ^ A * basePoly * (∏ f, factorPolys f) *
        (∏ f, (X (.inr (GridBoundary.exists_shift_large_norm_denominator f true)) * X (.inr (GridBoundary.exists_shift_large_norm_denominator f false)))) *
        X (.inr (.inr (.inr 1)))) *
      (X (.inr (.inr (.inr 1))) *
          ∑ f, X (.inr (.inr (.inl (f, 2)))) * X (.inr (GridBoundary.exists_shift_large_norm_denominator f true)) ^ A * auxPolys f -
        X (.inr (.inr (.inr 0))) *
          ∑ f, X (.inr (.inr (.inl (f, 3)))) * X (.inr (GridBoundary.exists_shift_large_norm_denominator f false)) ^ A * auxPolys f))
    fun idx => (X (.inl none) * X (.inr (.inl none))) ^ (K + 1) *
      (X (.inr (.inl none)) ^ A * (∏ f, factorPolys f) *
        (∏ f, (X (.inr (GridBoundary.exists_shift_large_norm_denominator f true)) * X (.inr (GridBoundary.exists_shift_large_norm_denominator f false)))) *
        X (.inr (.inr (.inr 0))) * X (.inr (.inr (.inr 1))) *
        ∑ f, X (.inr (.inr (.inl (f, 2)))) * X (.inr (GridBoundary.exists_shift_large_norm_denominator f true)) ^ A * auxPolys f) *
      (X (.inr (GridBoundary.exists_shift_large_norm_denominator idx.1 idx.2.1)) * pairPolys (idx.1, idx.2.2))

open Classical in
private theorem quotient_representation_of_degree_one2 (𝒜 : PeriodRepresentation γ ι ζ φ) (hW : 𝒜.W.natDegree = 1) (K A e : ℕ)
    (basePoly rhsPoly : MvPolynomial (Option γ ⊕ GridBoundary ι φ) ℤ)
    (factorPolys auxPolys : φ → MvPolynomial (Option γ ⊕ GridBoundary ι φ) ℤ)
    (pairPolys : φ × ζ → MvPolynomial (Option γ ⊕ GridBoundary ι φ) ℤ)
    (hD : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : GridBoundary ι φ → R) (c : γ → R) (t : ι → R),
      (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        evaluationHom2 c' x basePoly = (c' none * x (.inl none)) ^ K * evaluationHom2 c t 𝒜.D)
    (hP : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : GridBoundary ι φ → R) (c : γ → R) (t : ι → R),
      (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        evaluationHom2 c' x rhsPoly =
          (c' none * x (.inl none)) ^ K * evaluationHom2 c t (∏ f, (𝒜.β f).eval (-𝒜.W.coeff 0)))
    (hB : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : GridBoundary ι φ → R) (c : γ → R) (t : ι → R),
      (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        ∀ f, evaluationHom2 c' x (factorPolys f) =
          (c' none * x (.inl none)) ^ K * evaluationHom2 c t ((𝒜.β f).eval (-𝒜.W.coeff 0)))
    (hDataZ : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : GridBoundary ι φ → R) (c : γ → R) (t : ι → R),
      (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        ∀ bounds_pull : φ × ζ, evaluationHom2 c' x (pairPolys bounds_pull) =
          (c' none * x (.inl none)) ^ K * evaluationHom2 c t ((𝒜.z bounds_pull.1 bounds_pull.2).eval (-𝒜.W.coeff 0)))
    (hE : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : GridBoundary ι φ → R) (c : γ → R) (t : ι → R),
      (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        ∀ f, evaluationHom2 c' x (auxPolys f) = (c' none * x (.inl none)) ^ K *
          evaluationHom2 c t (𝒜.D * ∏ f' ∈ Finset.univ.erase f, (𝒜.β f').eval (-𝒜.W.coeff 0))) :
    QuotientRepresentation 𝒜 A e (quotientDenominator2 K A basePoly factorPolys auxPolys) (quotientCofactor K e basePoly rhsPoly factorPolys) (quotientNumerators K A basePoly factorPolys auxPolys pairPolys) := by
  intro R _ c' x
  refine ⟨fun hu => ?_, fun c t Θ hc hx hΘ => ?_⟩
  · simp only [quotientDenominator2, map_mul, map_pow, eval_params_vars_X, Sum.elim_inl, Sum.elim_inr] at hu
    have h := (IsUnit.mul_iff.mp hu).1
    rw [isUnit_pow_succ_iff, IsUnit.mul_iff] at h
    exact h
  · have hSpec := eval_coeff_poly_of_linear_root 𝒜 hW c t Θ hΘ
    have hSumEval : ∀ j s, evaluationHom2 c' x
          (∑ f, X (.inr (.inr (.inl (f, j)))) * X (.inr (GridBoundary.exists_shift_large_norm_denominator f s)) ^ A * auxPolys f) =
        (c' none * x (.inl none)) ^ K *
          gridCofactorSum A x (evaluationHom2 c t 𝒜.D)
            (fun f => evaluationHom2 c t ((𝒜.β f).eval (-𝒜.W.coeff 0))) j s := by
      intro j s
      simp only [map_sum, map_mul, map_pow, eval_params_vars_X, Sum.elim_inr, hE R c' x c t hc hx, map_prod,
        gridCofactorSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      ring
    simp only [quotientDenominator2, quotientCofactor, hSpec, map_mul, map_pow, map_prod, eval_params_vars_X, Sum.elim_inl,
      Sum.elim_inr,
      hD R c' x c t hc hx, hP R c' x c t hc hx, hB R c' x c t hc hx, hSumEval]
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
          dsimp only [quotientNumerators, Option.elim] at h'
          simp only [map_mul, map_pow, map_prod, eval_params_vars_X, Sum.elim_inl, Sum.elim_inr,
            hB R c' x c t hc hx,
            hDataZ R c' x c t hc hx, hSumEval] at h'
          exact (mul_eq_iff_of_unit_cross_mul hu hD' (by ring)).mp h'
        · have h' := h none
          dsimp only [quotientNumerators, Option.elim] at h'
          simp only [map_mul, map_pow, map_prod, map_sub, eval_params_vars_X, Sum.elim_inl, Sum.elim_inr,
            hD R c' x c t hc hx, hB R c' x c t hc hx, hSumEval] at h'
          exact (mul_eq_iff_of_unit_cross_sub hu (hU'.mul hW') (by ring)).mp h'
      · rintro ⟨hs, hn⟩ l
        rcases l with _ | ⟨f, s, i⟩
        · dsimp only [quotientNumerators, Option.elim]
          simp only [map_mul, map_pow, map_prod, map_sub, eval_params_vars_X, Sum.elim_inl, Sum.elim_inr,
            hD R c' x c t hc hx, hB R c' x c t hc hx, hSumEval]
          exact (mul_eq_iff_of_unit_cross_sub hu (hU'.mul hW') (by ring)).mpr hn
        · dsimp only [quotientNumerators, Option.elim]
          simp only [map_mul, map_pow, map_prod, eval_params_vars_X, Sum.elim_inl, Sum.elim_inr,
            hB R c' x c t hc hx,
            hDataZ R c' x c t hc hx, hSumEval]
          exact (mul_eq_iff_of_unit_cross_mul hu hD' (by ring)).mpr (hs f s i)

end System


section Bounds
variable {γ ι ζ φ : Type} [Fintype φ]

private theorem bounded_quotient_components {g H K A e : ℕ} (hφ : card φ ≤ g) (hA : A ≤ g) (he : e ≤ g) (hK : K ≤ H)
    {basePoly rhsPoly : MvPolynomial (Option γ ⊕ GridBoundary ι φ) ℤ}
    {factorPolys auxPolys : φ → MvPolynomial (Option γ ⊕ GridBoundary ι φ) ℤ}
    {pairPolys : φ × ζ → MvPolynomial (Option γ ⊕ GridBoundary ι φ) ℤ} (hD : Bounded2 H basePoly) (hP : Bounded2 H rhsPoly)
    (hB : ∀ f, Bounded2 H (factorPolys f)) (hE : ∀ f, Bounded2 H (auxPolys f)) (hDataZ : ∀ bounds_pull, Bounded2 H (pairPolys bounds_pull)) :
    Bounded2 (4 * (g + 2) * (H + 2)) (quotientDenominator2 K A basePoly factorPolys auxPolys) ∧
      Bounded2 (4 * (g + 2) * (H + 2)) (quotientCofactor K e basePoly rhsPoly factorPolys) ∧
      ∀ l, Bounded2 (4 * (g + 2) * (H + 2)) (quotientNumerators K A basePoly factorPolys auxPolys pairPolys l) := by
  have hCardMul : card φ * H ≤ g * H := Nat.mul_le_mul_right H hφ
  have hDegQuad : ∀ u v : Option γ ⊕ GridBoundary ι φ, Bounded2 (1 + 1) (X u * X v : MvPolynomial _ ℤ) :=
    fun u v => bounded_mul5 (bounded_X2 u) (bounded_X2 v)
  have hProdBounded : Bounded2 (card φ * H) (∏ f, factorPolys f) := by
    simpa using bounded_prod_card_mul Finset.univ factorPolys fun f _ => hB f
  have hDegProd : Bounded2 (card φ * (1 + 1))
      (∏ f, (X (.inr (GridBoundary.exists_shift_large_norm_denominator f true)) * X (.inr (GridBoundary.exists_shift_large_norm_denominator f false)) :
        MvPolynomial (Option γ ⊕ GridBoundary ι φ) ℤ)) := by
    simpa using bounded_prod_card_mul Finset.univ _ fun f _ => hDegQuad _ _
  have hTermBounded : ∀ (j : Fin 4) (s : Bool), Bounded2 (1 + A * 1 + H + card φ)
      (∑ f, X (.inr (.inr (.inl (f, j)))) * X (.inr (GridBoundary.exists_shift_large_norm_denominator f s)) ^ A * auxPolys f :
        MvPolynomial (Option γ ⊕ GridBoundary ι φ) ℤ) := by
    intro j s
    simpa using bounded_sum_add_card Finset.univ _ fun f _ =>
      bounded_mul5 (bounded_mul5 (bounded_X2 _) (bounded_pow2 (bounded_X2 _) A)) (hE f)
  have hTotalBounded : Bounded2 (A * 1 + H + card φ * H + card φ * (1 + 1) + 1 + 1)
      (X (.inr (.inl none)) ^ A * basePoly * (∏ f, factorPolys f) *
        (∏ f, (X (.inr (GridBoundary.exists_shift_large_norm_denominator f true)) * X (.inr (GridBoundary.exists_shift_large_norm_denominator f false)))) *
        X (.inr (.inr (.inr 0))) * X (.inr (.inr (.inr 1)))) :=
    bounded_mul5 (bounded_mul5 (bounded_mul5 (bounded_mul5 (bounded_mul5 (bounded_pow2 (bounded_X2 _) A) hD) hProdBounded) hDegProd)
      (bounded_X2 _)) (bounded_X2 _)
  refine ⟨bounded_mono14 ?_ (bounded_mul5 (bounded_pow2 (hDegQuad _ _) (K + 1)) (bounded_mul5 hTotalBounded (hTermBounded 2 true))),
    bounded_mono14 ?_ (bounded_mul5 (bounded_mul5 (bounded_mul5 (bounded_mul5 (bounded_mul5 (bounded_mul5 (bounded_mul5
      (hDegQuad _ _) hP) hD) hProdBounded) hDegProd) (bounded_X2 _)) (bounded_pow2 (hDegQuad _ _) K))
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
      (bounded_pow2 (bounded_X2 (.inr (.inl none))) A) hD) hProdBounded) hDegProd) (bounded_X2 (.inr (.inr (.inr 1))))
    refine bounded_mono14 ?_ (bounded_mul5 (bounded_mul5 (bounded_pow2 (hDegQuad _ _) (K + 1)) hBoundedProd2) hsub)
    nlinarith
  · have hBoundedProd2 := bounded_mul5 (bounded_mul5 (bounded_mul5 (bounded_mul5
      (bounded_pow2 (bounded_X2 (.inr (.inl none))) A) hProdBounded) hDegProd)
      (bounded_X2 (.inr (.inr (.inr 0))))) (bounded_X2 (.inr (.inr (.inr 1))))
    refine bounded_mono14 ?_ (bounded_mul5 (bounded_mul5 (bounded_pow2 (hDegQuad _ _) (K + 1))
      (bounded_mul5 hBoundedProd2 (hTermBounded 2 true))) (bounded_mul5 (bounded_X2 _) (hDataZ _)))
    nlinarith

private theorem base_growth_le {a : ℕ} {G G' : ℕ → ℕ} (h : ForwardStep a G G') (b : ℕ) :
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

private theorem quotient_bound_le_baseGrowth (a g : ℕ) : 4 * (g + 2) * (2 * (g + 1) ^ 3 + 2) ≤ baseGrowth a g := by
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
private theorem exists_bounded_quotient_representation {γ ι ζ φ : Type} [Fintype φ] (𝒜 : PeriodRepresentation γ ι ζ φ)
    (hW : 𝒜.W.natDegree = 1) (K A e g : ℕ) (hφ : card φ ≤ g) (hA : A ≤ g) (he : e ≤ g)
    (hDBounded3 : Bounded2 K 𝒜.D) (hPK : Bounded2 K (∏ f, (𝒜.β f).eval (-𝒜.W.coeff 0)))
    (hBK : ∀ f, Bounded2 K ((𝒜.β f).eval (-𝒜.W.coeff 0)))
    (hEvalBounded : ∀ bounds_pull : φ × ζ, Bounded2 K ((𝒜.z bounds_pull.1 bounds_pull.2).eval (-𝒜.W.coeff 0)))
    (hCofactorBounded : ∀ f, Bounded2 K (𝒜.D * ∏ f' ∈ Finset.univ.erase f, (𝒜.β f').eval (-𝒜.W.coeff 0))) :
    ∃ den cof num, Bounded2 (4 * (g + 2) * (2 * K + 2)) den ∧
      Bounded2 (4 * (g + 2) * (2 * K + 2)) cof ∧
      (∀ l, Bounded2 (4 * (g + 2) * (2 * K + 2)) (num l)) ∧ QuotientRepresentation 𝒜 A e den cof num := by
  have hb := bounded_quotient_components (ζ := ζ) (H := 2 * K) (K := K) hφ hA he (by omega)
    (bounded_bihomogenize (φ := φ) K hDBounded3) (bounded_bihomogenize (φ := φ) K hPK)
    (fun f => bounded_bihomogenize (φ := φ) K (hBK f)) (fun f => bounded_bihomogenize (φ := φ) K (hCofactorBounded f))
    (fun bounds_pull => bounded_bihomogenize (φ := φ) K (hEvalBounded bounds_pull))
  refine ⟨_, _, _, hb.1, hb.2.1, hb.2.2, quotient_representation_of_degree_one2 𝒜 hW K A e (bihomogenize φ K 𝒜.D)
    (bihomogenize φ K (∏ f, (𝒜.β f).eval (-𝒜.W.coeff 0)))
    (fun f => bihomogenize φ K ((𝒜.β f).eval (-𝒜.W.coeff 0)))
    (fun f => bihomogenize φ K (𝒜.D * ∏ f' ∈ Finset.univ.erase f, (𝒜.β f').eval (-𝒜.W.coeff 0)))
    (fun bounds_pull => bihomogenize φ K ((𝒜.z bounds_pull.1 bounds_pull.2).eval (-𝒜.W.coeff 0))) ?_ ?_ ?_ ?_ ?_⟩
  · exact fun R _ c' x c t hc hx => evalParamsVars_bihomogenize K _ hDBounded3.1 c' x c t hc hx
  · exact fun R _ c' x c t hc hx => evalParamsVars_bihomogenize K _ hPK.1 c' x c t hc hx
  · exact fun R _ c' x c t hc hx f => evalParamsVars_bihomogenize K _ (hBK f).1 c' x c t hc hx
  · exact fun R _ c' x c t hc hx bounds_pull => evalParamsVars_bihomogenize K _ (hEvalBounded bounds_pull).1 c' x c t hc hx
  · exact fun R _ c' x c t hc hx f => evalParamsVars_bihomogenize K _ (hCofactorBounded f).1 c' x c t hc hx

public theorem ArithmeticBoundInputs.degree_one_representation_step : holdsAfterForwardStep LinearPeriodPolynomialEncodingBound := by
  intro a G G' hG2 γ ι ζ φ _ _ 𝒜 A e g hW hsize hcov
  classical
  obtain ⟨hKey, hNatDeg, hGoodAll, hBetaAux⟩ := hcov
  have hφ : card φ ≤ g := by omega
  have hr : Bounded2 g (-𝒜.W.coeff 0) := bounded_neg3 (hNatDeg.2 0)
  have hβ : ∀ f, Bounded2 ((g + 1) ^ 2) ((𝒜.β f).eval (-𝒜.W.coeff 0)) :=
    fun f => bounded_eval (hBetaAux f) hr
  have hgb : g ≤ (g + 1) ^ 2 := by nlinarith
  have hPowLe : (g + 1) ^ 2 ≤ (g + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  have hPK : Bounded2 ((g + 1) ^ 3) (∏ f, (𝒜.β f).eval (-𝒜.W.coeff 0)) := by
    refine bounded_mono14 ?_ (bounded_prod_card_mul Finset.univ _ fun f _ => hβ f)
    rw [Finset.card_univ]
    calc card φ * (g + 1) ^ 2 ≤ (g + 1) * (g + 1) ^ 2 := Nat.mul_le_mul_right _ (by omega)
      _ = (g + 1) ^ 3 := by ring
  have hCofactorBounded : ∀ f, Bounded2 ((g + 1) ^ 3)
      (𝒜.D * ∏ f' ∈ Finset.univ.erase f, (𝒜.β f').eval (-𝒜.W.coeff 0)) := by
    intro f
    refine bounded_mono14 ?_ (bounded_mul5 hKey (bounded_prod_card_mul _ _ fun f' _ => hβ f'))
    have hc : (Finset.univ.erase f).card ≤ g := (Finset.card_le_univ _).trans hφ
    calc g + (Finset.univ.erase f).card * (g + 1) ^ 2 ≤ (g + 1) ^ 2 + g * (g + 1) ^ 2 :=
          Nat.add_le_add hgb (Nat.mul_le_mul_right _ hc)
      _ = (g + 1) ^ 3 := by ring
  obtain ⟨den, cof, num, h1, h2, h3, hp⟩ :=
    exists_bounded_quotient_representation 𝒜 hW ((g + 1) ^ 3) A e g hφ (by omega) (by omega)
    (bounded_mono14 (hgb.trans hPowLe) hKey) hPK (fun f => bounded_mono14 hPowLe (hβ f))
    (fun bounds_pull => bounded_mono14 hPowLe (bounded_eval (hGoodAll bounds_pull.1 bounds_pull.2) hr)) hCofactorBounded
  have hT := (quotient_bound_le_baseGrowth a g).trans (base_growth_le hG2 g)
  exact ⟨den, cof, num, bounded_mono14 hT h1, bounded_mono14 hT h2,
    fun l => bounded_mono14 hT (h3 l), hp⟩

end ArithmeticCore.V.FourPointHypotheses
