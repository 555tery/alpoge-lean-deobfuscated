/- Reading edition
Shows that stability under a derivation extends from generators to their ideal and from an
ideal to its radical, then applies these facts to valuation derivative witnesses.
-/

module
public import P.Consequences.R.ReducedDivisorDerivativeDimensionBound
public import P.Consequences.P.ProjectiveSpecialisationAndTranscendence

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open MvPolynomial

namespace EmptyBoundaryWitnessReduction
variable {k : Type} [Field k] [CharZero k]

theorem mul_deriv_pow_mem_of_pow_mem {S : Type} [CommRing S] [Algebra k S] (δ : Derivation k S S) {I : Ideal S}
    (hI : ∀ y ∈ I, δ y ∈ I) {y : S} {n : ℕ} (hy : y ^ n ∈ I) : ∀ j ≤ n, y ^ (n - j) * δ y ^ (2 * j) ∈ I := by
  intro j
  induction j with
  | zero => intro _; simpa using hy
  | succ j ih =>
    intro hj
    have hmem := ih (by omega)
    have hd := hI _ hmem
    rw [Derivation.leibniz, Derivation.leibniz_pow, Derivation.leibniz_pow] at hd
    have h1 : δ y * (y ^ (n - j) • (2 * j) • δ y ^ (2 * j - 1) • δ (δ y)) ∈ I := by
      cases j with
      | zero => simp
      | succ m =>
        have e : δ y * (y ^ (n - (m + 1)) • (2 * (m + 1)) • δ y ^ (2 * (m + 1) - 1) • δ (δ y)) =
            (y ^ (n - (m + 1)) * δ y ^ (2 * (m + 1))) * ((2 * (m + 1) : ℕ) * δ (δ y)) := by
          rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
          simp only [smul_eq_mul, nsmul_eq_mul]
          ring
        rw [e]
        exact Ideal.mul_mem_right _ _ hmem
    have h2 := sub_mem (Ideal.mul_mem_left I (δ y) hd) h1
    rw [mul_add, add_sub_cancel_left] at h2
    have e : δ y * (δ y ^ (2 * j) • (n - j) • y ^ (n - j - 1) • δ y) =
        ((n - j : ℕ) : S) * (y ^ (n - (j + 1)) * δ y ^ (2 * (j + 1))) := by
      rw [show n - j - 1 = n - (j + 1) by omega]
      simp only [smul_eq_mul, nsmul_eq_mul]
      ring
    rw [e] at h2
    have hu : IsUnit ((n - j : ℕ) : S) := by
      have e' : ((n - j : ℕ) : S) = algebraMap k S ((n - j : ℕ) : k) := by simp
      rw [e']
      exact (IsUnit.mk0 _ (by exact_mod_cast (show n - j ≠ 0 by omega))).map _
    exact (Ideal.unit_mul_mem_iff_mem I hu).1 h2

theorem deriv_mem_radical_of_stable {S : Type} [CommRing S] [Algebra k S] (δ : Derivation k S S) {I : Ideal S}
    (hI : ∀ y ∈ I, δ y ∈ I) : ∀ y ∈ I.radical, δ y ∈ I.radical := by
  rintro y ⟨n, hn⟩
  exact ⟨2 * n, by simpa using mul_deriv_pow_mem_of_pow_mem δ hI hn n le_rfl⟩

theorem deriv_mem_span_of_generators {S : Type} [CommRing S] [Algebra k S] (δ : Derivation k S S) {G : Set S}
    (hG : ∀ g ∈ G, δ g ∈ Ideal.span G) : ∀ y ∈ Ideal.span G, δ y ∈ Ideal.span G := by
  intro y hy
  induction hy using Submodule.span_induction with
  | mem g hg => exact hG g hg
  | zero => simp
  | add a c _ _ ha hc => rw [map_add]; exact add_mem ha hc
  | smul a c hc ih =>
    rw [smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (Ideal.mul_mem_left _ _ ih) (Ideal.mul_mem_right _ _ hc)

end EmptyBoundaryWitnessReduction

open EmptyBoundaryWitnessReduction LocalReducedDivisorReduction in
theorem valuation_witness_of_deriv_stability : EmptyBoundaryWitnessReduction := by
  classical
  intro hReductionInput6 k _ _ r ι _ ρ hρ ω G homogeneous_eq_span_variable_pow hClosed4 K _ _ o ξ hgen hΛ ι' σ hσ ⟨i₀, hi₀⟩ O b hk hXiAux2 hXIntegral
  obtain ⟨Φ⟩ := hReductionInput6 k r ι ρ hρ ω G homogeneous_eq_span_variable_pow hClosed4 K o ξ hgen
  obtain ⟨h, hh⟩ := nonempty_lift_int Φ (hΛ b)
  set x : Fin (r + 1) → K := fun l => ξ l / ξ b
  have hδ : ∀ i y, aeval x (polynomialVectorField (h i) y) = Φ.D i (aeval x y) :=
    fun i y => aeval_polynomial_vector_field (Φ.D i) (hh i) y
  let word : List (Fin Φ.n) → MvPolynomial (Fin (r + 1)) k → MvPolynomial (Fin (r + 1)) k :=
    fun l y => l.foldr (fun j y => polynomialVectorField (h j) y) y
  have hGenerated2 : ∀ l y, aeval x (word l y) = (l.map Φ.D).foldr (fun D f => D f) (aeval x y) := by
    intro l y
    induction l with
    | nil => rfl
    | cons j l ih =>
      simp only [word, List.foldr_cons, List.map_cons] at ih ⊢
      rw [hδ, ih]
  by_contra hno
  push_neg at hno
  have hlt : ∀ i l, O.valuation (aeval x (word l (σ i))) < 1 := by
    intro i l
    rw [hGenerated2]
    refine hno i (l.map Φ.D) fun D hD a => ?_
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hD
    exact ⟨Φ.e j a, (Φ.coeffEq j a).symm⟩
  have hx0 : aeval x (σ i₀) ≠ 0 := by
    obtain ⟨e, he⟩ := hσ i₀
    have hxs : x = (ξ b)⁻¹ • ξ := funext fun l => by simp [x, div_eq_inv_mul]
    rw [hxs, SpecialisationsClosedUnderSubAdd.aeval_smul_of_is_homogeneous4 he]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hXiAux2)) hi₀
  let φ : MvPolynomial (Fin (r + 1)) k →+* O :=
    eval₂Hom ((algebraMap k K).codRestrict O.toSubring hk) fun l => ⟨x l, hXIntegral l⟩
  have hφ : ∀ y, (φ y : K) = aeval x y := by
    intro y
    rw [aeval_def]
    exact eval₂_comp_left O.toSubring.subtype _ _ y
  set P0 := RingHom.ker (aeval x : MvPolynomial (Fin (r + 1)) k →ₐ[k] K) with hP0
  set I : Ideal (MvPolynomial (Fin (r + 1)) k) :=
    P0 ⊔ Ideal.span (Set.range fun q : ι' × List (Fin Φ.n) => word q.2 (σ q.1))
  have hStablePZero : ∀ i, ∀ y ∈ P0, polynomialVectorField (h i) y ∈ P0 := by
    intro i y hy
    rw [hP0, RingHom.mem_ker] at hy ⊢
    rw [hδ, hy, map_zero]
  have hIdealStable : ∀ i, ∀ y ∈ I, polynomialVectorField (h i) y ∈ I := by
    intro i y hy
    obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.1 hy
    rw [map_add]
    refine add_mem (Ideal.mem_sup_left (hStablePZero i a ha)) (Ideal.mem_sup_right ?_)
    refine deriv_mem_span_of_generators (polynomialVectorField (h i)) ?_ c hc
    rintro _ ⟨q, rfl⟩
    exact Ideal.subset_span ⟨(q.1, i :: q.2), rfl⟩
  set Q := Ideal.comap φ (IsLocalRing.maximalIdeal O) with hQ
  haveI : Q.IsPrime := Ideal.comap_isPrime _ _
  have hIQ : I ≤ Q := by
    refine sup_le (fun y hy => ?_) (Ideal.span_le.2 ?_)
    · have h0 : φ y = 0 := Subtype.ext (by rw [hφ]; exact RingHom.mem_ker.1 hy)
      rw [hQ, Ideal.mem_comap, h0]
      exact zero_mem _
    · rintro _ ⟨q, rfl⟩
      rw [SetLike.mem_coe, hQ, Ideal.mem_comap, ValuationSubring.valuation_lt_one_iff, hφ]
      exact hlt q.1 q.2
  obtain ⟨p, hp, -⟩ := Ideal.exists_minimalPrimes_le ((Ideal.IsPrime.radical_le_iff ‹Q.IsPrime›).2 hIQ)
  haveI : p.IsPrime := hp.1.1
  have hPDerivStable : ∀ i, ∀ y ∈ p, ∑ l, h i l * pderiv l y ∈ p := fun i y hy => by
    rw [← polynomial_vector_field_apply]
    exact derivation_preserves_minimal_prime (polynomialVectorField (h i)) (deriv_mem_radical_of_stable _ (hIdealStable i))
      (Ideal.radical_isRadical I) hp y hy
  have hKerLe4 : P0 ≤ p := fun y hy => hp.1.2 (Ideal.le_radical (Ideal.mem_sup_left hy))
  have hle := GenericFrameRigidity.stable_prime_le_chart_kernel hρ Φ (hΛ b) hXiAux2 (fun i l => (hh i l).symm) p hKerLe4 hPDerivStable
  have hSigmaMem : σ i₀ ∈ p :=
    hp.1.2 (Ideal.le_radical (Ideal.mem_sup_right (Ideal.subset_span ⟨(i₀, []), rfl⟩)))
  exact hx0 (RingHom.mem_ker.1 (hle hSigmaMem))

end ArithmeticResults.LogCotangent2
