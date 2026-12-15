/- Reading edition
Proves that a suitable power of h divides the twisted Wronskian determinant when Q has a
divisible expansion, using coprime cancellation and padding of linear expansions.
-/

module
public import P.Roth.B.BoundedAnnihilatorProofSpecifications

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.MonicPolynomialData

theorem pow_dvd_of_isRelPrime_mul {R : Type*} [CommRing R] [DecompositionMonoid R] {x h y : R} (m : ℕ)
    (hx : IsRelPrime x h) (hd : h ^ m ∣ x * y) : h ^ m ∣ y := by
  have hp : IsRelPrime (h ^ m) x := by
    first
      | exact hx.symm.pow_left
      | exact IsRelPrime.pow_left hx.symm
      | (induction m with
          | zero => simpa using isRelPrime_one_left
          | succ n ih => rw [pow_succ]; exact ih.mul_left hx.symm)
  first
    | exact hp.dvd_of_dvd_mul_left hd
    | exact hp.dvd_of_dvd_mul_right hd
    | exact hp.dvd_of_dvd_mul_left (by rwa [mul_comm] at hd)
    | exact hp.dvd_of_dvd_mul_right (by rwa [mul_comm] at hd)

theorem pow_dvd_of_isRelPrime_prod_mul {R ι : Type*} [CommRing R] [DecompositionMonoid R] {h y : R}
    (m : ℕ) (x : ι → R) (t : Finset ι) (hx : ∀ k ∈ t, IsRelPrime (x k) h)
    (hd : h ^ m ∣ (∏ k ∈ t, x k) * y) : h ^ m ∣ y := by
  classical
  revert hx hd
  refine Finset.induction_on t ?_ ?_
  · intro _ hd
    simpa using hd
  · intro a t ha ih hx hd
    rw [Finset.prod_insert ha, mul_assoc] at hd
    exact ih (fun k hk => hx k (Finset.mem_insert_of_mem hk))
      (pow_dvd_of_isRelPrime_mul m (hx a (Finset.mem_insert_self a t)) hd)

theorem linear_expansion_pad {R : Type*} [CommRing R] [IsDomain R] (u v : R) (hu : u ≠ 0)
    (c : ℕ → R) (n T : ℕ)
    (hIndexWeightEq : (∑ j ∈ Finset.range (n + 1),
      Polynomial.C (c j) * (Polynomial.C u * Polynomial.X + Polynomial.C v) ^ j).natDegree ≤ T) :
    ∑ j ∈ Finset.range (n + 1), Polynomial.C (c j) * (Polynomial.C u * Polynomial.X + Polynomial.C v) ^ j =
      ∑ j ∈ Finset.range (T + 1),
        Polynomial.C (if j ≤ n then c j else 0) * (Polynomial.C u * Polynomial.X + Polynomial.C v) ^ j := by
  classical
  set om : Polynomial R := Polynomial.C u * Polynomial.X + Polynomial.C v with hom
  have hDegreeOne : om.natDegree ≤ 1 := by
    first
      | exact Polynomial.natDegree_linear_le
      | (rw [hom]; compute_degree)
  have hCoeff12 : om.coeff 1 = u := by simp [hom]
  have hLow4 : ∀ j l : ℕ, j < l → (om ^ j).coeff l = 0 := by
    intro j l hjl
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    have h1 : (om ^ j).natDegree ≤ j * om.natDegree := Polynomial.natDegree_pow_le
    have h2 : j * om.natDegree ≤ j := by simpa using Nat.mul_le_mul_left j hDegreeOne
    omega
  have hdiag : ∀ j : ℕ, (om ^ j).coeff j = u ^ j := by
    intro j
    have := Polynomial.coeff_pow_of_natDegree_le (m := j) hDegreeOne
    simpa [hCoeff12] using this
  have hZeroTerm : ∀ j, T < j → j ≤ n → c j = 0 := by
    by_contra hNonzero
    push_neg at hNonzero
    let S := (Finset.range (n + 1)).filter (fun j => T < j ∧ c j ≠ 0)
    have hS : S.Nonempty := by
      obtain ⟨j, h1, h2, h3⟩ := hNonzero
      exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), h1, h3⟩⟩
    have hIndexJ := Finset.mem_filter.1 (S.max'_mem hS)
    have hmax : ∀ j ∈ S, j ≤ S.max' hS := fun j hj => S.le_max' j hj
    have hc0 : (∑ j ∈ Finset.range (n + 1), Polynomial.C (c j) * om ^ j).coeff (S.max' hS) =
        c (S.max' hS) * u ^ (S.max' hS) := by
      rw [Polynomial.finset_sum_coeff, Finset.sum_eq_single (S.max' hS)]
      · rw [Polynomial.coeff_C_mul, hdiag]
      · intro j hj hjMemJ
        rw [Polynomial.coeff_C_mul]
        rcases lt_or_gt_of_ne hjMemJ with hlt | hgt
        · rw [hLow4 j _ hlt, mul_zero]
        · have hcj : c j = 0 := by
            by_contra hcj
            have hjS : j ∈ S := Finset.mem_filter.2 ⟨hj, by omega, hcj⟩
            have := hmax j hjS
            omega
          rw [hcj, zero_mul]
      · intro hNotConstant
        exact absurd hIndexJ.1 hNotConstant
    have hc1 : (∑ j ∈ Finset.range (n + 1), Polynomial.C (c j) * om ^ j).coeff (S.max' hS) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hIndexWeightEq hIndexJ.2.1)
    rw [hc0] at hc1
    exact mul_ne_zero hIndexJ.2.2 (pow_ne_zero _ hu) hc1
  have e1 : ∑ j ∈ Finset.range (n + 1), Polynomial.C (c j) * om ^ j =
      ∑ j ∈ Finset.range (n + 1), Polynomial.C (if j ≤ n then c j else 0) * om ^ j := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    simp [this]
  have e2 : ∀ N, n ≤ N → ∑ j ∈ Finset.range (n + 1), Polynomial.C (if j ≤ n then c j else 0) * om ^ j =
      ∑ j ∈ Finset.range (N + 1), Polynomial.C (if j ≤ n then c j else 0) * om ^ j := by
    intro N hN
    refine Finset.sum_subset (fun x hx => by simp only [Finset.mem_range] at hx ⊢; omega) ?_
    intro j _ hj'
    simp only [Finset.mem_range] at hj'
    have : ¬ j ≤ n := by omega
    simp [this]
  have e3 : ∀ N, T ≤ N → ∑ j ∈ Finset.range (T + 1), Polynomial.C (if j ≤ n then c j else 0) * om ^ j =
      ∑ j ∈ Finset.range (N + 1), Polynomial.C (if j ≤ n then c j else 0) * om ^ j := by
    intro N hN
    refine Finset.sum_subset (fun x hx => by simp only [Finset.mem_range] at hx ⊢; omega) ?_
    intro j _ hj'
    simp only [Finset.mem_range] at hj'
    by_cases hjn : j ≤ n
    · simp [hjn, hZeroTerm j (by omega) hjn]
    · simp [hjn]
  rw [e1, e2 (max n T) (le_max_left _ _), e3 (max n T) (le_max_right _ _)]

theorem wronskian_divisible_by_power (hInput16 : DivisibleExpansionDerivativeStep) (hReduction29 :
    TwistedDerivativeLaws) : TwistedDeterminantDivisibility := by
  classical
  intro p _ a b T r m h om Q hom hQ hind hm
  haveI : DecompositionMonoid (BivariatePolynomial p) := by
    first
      | exact inferInstance
      | (letI := UniqueFactorizationMonoid.toGCDMonoid (BivariatePolynomial p); exact inferInstance)
      | (letI := UniqueFactorizationMonoid.toNormalizedGCDMonoid (BivariatePolynomial p); exact inferInstance)
  obtain ⟨u, v, g, w, rfl, -, hu, -⟩ := id hom
  by_cases hu0 : u = 0
  · have hh : IsUnit h := hu (hu0 ▸ dvd_zero h) dvd_rfl
    exact (hh.pow m).dvd
  have hAction4 : ∀ k : ℕ, HasDivisibleExpansion p a b h (Polynomial.C u * Polynomial.X + Polynomial.C v)
      (r - k) ((twistedDerivative p b)^[k] Q) ∧
      ((twistedDerivative p b)^[k] Q).natDegree ≤ T := by
    intro k
    induction k with
    | zero => exact ⟨by simpa using hind, by simpa using hQ⟩
    | succ k ih =>
      rw [show (twistedDerivative p b)^[k + 1] Q = twistedDerivative p b ((twistedDerivative p b)^[k]
          Q) from Function.iterate_succ_apply' _ _ _,
        show r - (k + 1) = r - k - 1 by omega]
      exact ⟨hInput16 p a b (r - k) h _ _ hom ih.1, ((hReduction29 p a b 0 ((twistedDerivative p b)^[k] Q) 0).2.1).trans ih.2⟩
  have hrep : ∀ k : Fin (T + 1), ∃ (s : BivariatePolynomial p) (c : ℕ → BivariatePolynomial p), IsRelPrime s h ∧
      (∀ j, h ^ (r - (k : ℕ) - p * j) ∣ c j) ∧
      Polynomial.C s * (twistedDerivative p b)^[(k : ℕ)] Q = ∑ j ∈ Finset.range (T + 1),
        Polynomial.C (c j) * (Polynomial.C u * Polynomial.X + Polynomial.C v) ^ j := by
    intro k
    obtain ⟨hI, hd⟩ := hAction4 k
    obtain ⟨s, w', n, c, -, hs, hc, heq⟩ := hI
    refine ⟨s, fun j => if j ≤ n then c j else 0, hs, fun j => ?_, ?_⟩
    · by_cases hjn : j ≤ n
      · simpa [hjn] using hc j
      · simp [hjn]
    · rw [heq]
      exact linear_expansion_pad u v hu0 c n T
        (by rw [← heq]; exact (Polynomial.natDegree_C_mul_le _ _).trans hd)
  choose s c hs hc heq using hrep
  have hMapEq2 : Matrix.diagonal s * twistedDerivativeCoeffMatrix p b T Q =
      (Matrix.of fun k j : Fin (T + 1) => c k j) *
        (Matrix.of fun j l : Fin (T + 1) =>
          ((Polynomial.C u * Polynomial.X + Polynomial.C v) ^ (j : ℕ)).coeff l) := by
    refine Matrix.ext fun k l => ?_
    rw [Matrix.diagonal_mul, Matrix.mul_apply]
    show s k * ((twistedDerivative p b)^[(k : ℕ)] Q).coeff l = ∑ j : Fin (T + 1),
      c k j * ((Polynomial.C u * Polynomial.X + Polynomial.C v) ^ (j : ℕ)).coeff l
    rw [← Polynomial.coeff_C_mul, heq k, Polynomial.finset_sum_coeff]
    have hF := Fin.sum_univ_eq_sum_range
      (fun j => (Polynomial.C (c k j) * (Polynomial.C u * Polynomial.X + Polynomial.C v) ^ j).coeff (l : ℕ)) (T + 1)
    try simp only at hF
    rw [← hF]
    simp only [Polynomial.coeff_C_mul]
  have hDetAux4 : (∏ k, s k) * (twistedDerivativeCoeffMatrix p b T Q).det =
      (Matrix.of fun k j : Fin (T + 1) => c k j).det *
        (Matrix.of fun j l : Fin (T + 1) =>
          ((Polynomial.C u * Polynomial.X + Polynomial.C v) ^ (j : ℕ)).coeff l).det := by
    rw [← Matrix.det_diagonal, ← Matrix.det_mul, hMapEq2, Matrix.det_mul]
  have hSumFin : ∑ i : Fin (T + 1), (i : ℕ) = T * (T + 1) / 2 := by
    have hF := Fin.sum_univ_eq_sum_range (fun i => i) (T + 1)
    try simp only at hF
    rw [hF, Finset.sum_range_id, Nat.add_sub_cancel, Nat.mul_comm]
  have hSumEq24 : ∑ i : Fin (T + 1), (r - p * (i : ℕ)) = ∑ j ∈ Finset.range (T + 1), (r - p * j) := by
    have hF := Fin.sum_univ_eq_sum_range (fun j => r - p * j) (T + 1)
    try simp only at hF
    exact hF
  have hle : ∀ σ : Equiv.Perm (Fin (T + 1)), m ≤ ∑ i, (r - ((σ i : Fin (T + 1)) : ℕ) - p * (i : ℕ)) := by
    intro σ
    have e1 : ∑ i : Fin (T + 1), ((σ i : Fin (T + 1)) : ℕ) = ∑ i : Fin (T + 1), (i : ℕ) :=
      Equiv.sum_comp σ (fun i => (i : ℕ))
    have hEstimate12 : ∑ i : Fin (T + 1), (r - p * (i : ℕ)) ≤
        ∑ i, (r - ((σ i : Fin (T + 1)) : ℕ) - p * (i : ℕ)) + ∑ i : Fin (T + 1), ((σ i : Fin (T + 1)) : ℕ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      generalize p * (i : ℕ) = q
      omega
    generalize T * (T + 1) / 2 = K at hm hSumFin
    omega
  have hC : h ^ m ∣ (Matrix.of fun k j : Fin (T + 1) => c k j).det := by
    rw [Matrix.det_apply']
    refine Finset.dvd_sum fun σ _ => ?_
    refine Dvd.dvd.mul_left ?_ _
    refine (pow_dvd_pow h (hle σ)).trans ?_
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ => by simpa using hc (σ i) i
  have h1 : h ^ m ∣ (∏ k, s k) * (twistedDerivativeCoeffMatrix p b T Q).det := by
    rw [hDetAux4]
    exact hC.mul_right _
  exact pow_dvd_of_isRelPrime_prod_mul m s Finset.univ (fun k _ => hs k) h1

end ArithmeticCore.Roth2.MonicPolynomialData
