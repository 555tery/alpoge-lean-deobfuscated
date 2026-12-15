/- Reading edition
Lifts frame derivations to polynomial vector fields and uses stability of minimal primes
to bound transcendence degree where a reduced divisor and all frame derivatives vanish.
-/

module
public import P.Consequences.G.GenericFramesAndHeightReductions
public import P.Consequences.R.RigidityOfFrameStablePrimeIdeals

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.LocalReducedDivisorReduction
open MvPolynomial

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
  {ω : importedLogForms ρ} {K : Type} [Field K] [Algebra k K] {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}

def polynomialVectorField (h : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k) :
    Derivation k (MvPolynomial (Fin (r + 1)) k) (MvPolynomial (Fin (r + 1)) k) :=
  ∑ l, h l • pderiv l

theorem polynomial_vector_field_apply (h : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k) (y : MvPolynomial (Fin (r + 1)) k) :
    polynomialVectorField h y = ∑ l, h l * pderiv l y := by
  rw [polynomialVectorField, ← Derivation.coeFn_coe, Derivation.coe_sum_linearMap, LinearMap.sum_apply]
  simp [Derivation.coeFn_coe, Derivation.smul_apply]

theorem aeval_polynomial_vector_field (D : Derivation k K K) {x : Fin (r + 1) → K}
    {h : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k} (hh : ∀ l, aeval x (h l) = D (x l))
    (y : MvPolynomial (Fin (r + 1)) k) : aeval x (polynomialVectorField h y) = D (aeval x y) := by
  rw [polynomial_vector_field_apply, FieldDerivations.map_aeval_of_intertwining, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_mul, hh, smul_eq_mul, mul_comm]

theorem nonempty_lift_int (Φ : ω.GenericFrame o ξ) {b : Fin (r + 1)} (hb : ω.Λ b = ∅) :
    ∃ h : Fin Φ.n → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k, ∀ i l,
      aeval (fun j => ξ j / ξ b) (h i l) = Φ.D i (ξ l / ξ b) := by
  have := fun i l => Φ.regular b hb i l
  simp only [Algebra.adjoin_range_eq_range_aeval, AlgHom.mem_range] at this
  choose h hh using this
  exact ⟨h, hh⟩

theorem adjoin_chart_ratios_eq_top (Φ : ω.GenericFrame o ξ) {b : Fin (r + 1)} (hXiAux2 : ξ b ≠ 0) :
    IntermediateField.adjoin k (Set.range fun l => ξ l / ξ b) = ⊤ := by
  refine eq_top_iff.2 (Φ.adjoin ▸ IntermediateField.adjoin_le_iff.2 ?_)
  rintro _ ⟨l, rfl⟩
  have hl : ξ l = (ξ l / ξ b) / (ξ o / ξ b) := by
    rw [Φ.inChart.2.1]
    field_simp
  rw [hl]
  exact div_mem (IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩) (IntermediateField.subset_adjoin _ _ ⟨o, rfl⟩)

theorem exists_multiplier_of_minimal_prime {S : Type} [CommRing S] [IsNoetherianRing S] {J p : Ideal S}
    (hMemRadical : J.IsRadical) (hp : p ∈ J.minimalPrimes) : ∃ c, c ∉ p ∧ ∀ y ∈ p, c * y ∈ J := by
  classical
  haveI : p.IsPrime := hp.1.1
  have hfin := Ideal.finite_minimalPrimes_of_isNoetherianRing S J
  have hc : ∃ c, c ∉ p ∧ ∀ q ∈ J.minimalPrimes, q ≠ p → c ∈ q := by
    by_contra hno
    push_neg at hno
    have hle : (hfin.toFinset.erase p).inf id ≤ p := fun c hExpFactor => by
      by_contra hcp
      obtain ⟨q, hq, hqp, hcAux⟩ := hno c hcp
      exact hcAux ((Finset.inf_le (Finset.mem_erase.2 ⟨hqp, hfin.mem_toFinset.2 hq⟩) : _ ≤ id q) hExpFactor)
    obtain ⟨q, hq, hqp⟩ := (Ideal.IsPrime.inf_le' ‹p.IsPrime›).1 hle
    obtain ⟨hqNe2, hqm⟩ := Finset.mem_erase.1 hq
    have hqMem8 := hfin.mem_toFinset.1 hqm
    exact hqNe2 (le_antisymm hqp (hp.2 hqMem8.1 hqp))
  obtain ⟨c, hcp, hcAux⟩ := hc
  refine ⟨c, hcp, fun y hy => ?_⟩
  have e : J = sInf J.minimalPrimes := by rw [Ideal.sInf_minimalPrimes, hMemRadical.radical]
  rw [e, Submodule.mem_sInf]
  intro q hq
  by_cases hqp : q = p
  · subst hqp
    exact Ideal.mul_mem_left _ _ hy
  · exact Ideal.mul_mem_right _ _ (hcAux q hq hqp)

private theorem derivation_mem_prime_of_mul_mem {S : Type} [CommRing S] [Algebra k S] (δ : Derivation k S S) {p : Ideal S}
    [p.IsPrime] {c y : S} (hc : c ∉ p) (hy : y ∈ p) (h : δ (c * y) ∈ p) : δ y ∈ p := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h
  have h3 := sub_mem h (Ideal.mul_mem_right (δ c) _ hy)
  rw [add_sub_cancel_right] at h3
  exact (‹p.IsPrime›.mem_or_mem h3).resolve_left hc

theorem derivation_preserves_minimal_prime {S : Type} [CommRing S] [IsNoetherianRing S] [Algebra k S]
    (δ : Derivation k S S) {J p : Ideal S} (hIndexJ : ∀ y ∈ J, δ y ∈ J) (hMemRadical : J.IsRadical)
    (hp : p ∈ J.minimalPrimes) : ∀ y ∈ p, δ y ∈ p := by
  haveI : p.IsPrime := hp.1.1
  obtain ⟨c, hcp, hc⟩ := exists_multiplier_of_minimal_prime hMemRadical hp
  exact fun y hy => derivation_mem_prime_of_mul_mem δ hcp hy (hp.1.2 (hIndexJ _ (hc y hy)))

theorem preserves_minimal_prime_of_deriv_mem {S : Type} [CommRing S] [IsNoetherianRing S] [Algebra k S]
    (δ : Derivation k S S) {P p : Ideal S} {s : S} (hP : ∀ y ∈ P, δ y ∈ P) (hMemRadical : (P ⊔ Ideal.span {s}).IsRadical)
    (hp : p ∈ (P ⊔ Ideal.span {s}).minimalPrimes) (hs : δ s ∈ p) : ∀ y ∈ p, δ y ∈ p := by
  haveI : p.IsPrime := hp.1.1
  have hJPrime : P ⊔ Ideal.span {s} ≤ p := hp.1.2
  obtain ⟨c, hcp, hc⟩ := exists_multiplier_of_minimal_prime hMemRadical hp
  intro y hy
  obtain ⟨a, ha, t', ht', hat⟩ := Submodule.mem_sup.1 (hc y hy)
  obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.1 ht'
  have homogeneous_eq_span_variable_pow : s ∈ p := hJPrime (Ideal.mem_sup_right (Ideal.mem_span_singleton_self s))
  refine derivation_mem_prime_of_mul_mem δ hcp hy ?_
  rw [← hat, map_add, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  exact add_mem (hJPrime (Ideal.mem_sup_left (hP a ha)))
    (add_mem (Ideal.mul_mem_left _ _ hs) (Ideal.mul_mem_right _ _ homogeneous_eq_span_variable_pow))

theorem trdeg_add_two_le_of_derivatives_vanish [CharZero k] (hρ : Homogeneous2 ρ) (Φ : ω.GenericFrame o ξ) {b : Fin (r + 1)}
    (hb : ω.Λ b = ∅) (hXiAux2 : ξ b ≠ 0) {h : Fin Φ.n → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k}
    (hh : ∀ i l, aeval (fun j => ξ j / ξ b) (h i l) = Φ.D i (ξ l / ξ b))
    {s : MvPolynomial (Fin (r + 1)) k} (hs : aeval (fun l => ξ l / ξ b) s ≠ 0)
    (hMemRadical : (RingHom.ker (aeval fun l => ξ l / ξ b : _ →ₐ[k] K) ⊔ Ideal.span {s}).IsRadical)
    (L : Type) [Field L] [Algebra k L] (x : Fin (r + 1) → L) (hx : SpecializesPolynomialRelations k (fun l => ξ l / ξ b) x)
    (hs0 : aeval x s = 0) (hDeltaNonneg : ∀ i, aeval x (polynomialVectorField (h i) s) = 0) :
    Algebra.trdeg k (IntermediateField.adjoin k (Set.range x)) + 2 ≤ Φ.n := by
  classical
  have hδ : ∀ i y, aeval (fun l => ξ l / ξ b) (polynomialVectorField (h i) y) =
      Φ.D i (aeval (fun l => ξ l / ξ b) y) := fun i y => aeval_polynomial_vector_field (Φ.D i) (hh i) y
  have hKerRelations : ∀ i, ∀ y ∈ RingHom.ker (aeval fun l => ξ l / ξ b : _ →ₐ[k] K),
      polynomialVectorField (h i) y ∈ RingHom.ker (aeval fun l => ξ l / ξ b : _ →ₐ[k] K) := by
    intro i y hy
    rw [RingHom.mem_ker] at hy ⊢
    rw [hδ, hy, map_zero]
  haveI : (RingHom.ker (aeval x : MvPolynomial (Fin (r + 1)) k →ₐ[k] L)).IsPrime := RingHom.ker_isPrime _
  have hJQ : RingHom.ker (aeval fun l => ξ l / ξ b : _ →ₐ[k] K) ⊔ Ideal.span {s} ≤
      RingHom.ker (aeval x : MvPolynomial (Fin (r + 1)) k →ₐ[k] L) :=
    sup_le (fun y hy => RingHom.mem_ker.2 (hx y (RingHom.mem_ker.1 hy)))
      ((Ideal.span_singleton_le_iff_mem _).2 (RingHom.mem_ker.2 hs0))
  obtain ⟨p, hp, hpQ⟩ := Ideal.exists_minimalPrimes_le hJQ
  haveI : p.IsPrime := hp.1.1
  have hKerLe4 : RingHom.ker (aeval fun l => ξ l / ξ b : _ →ₐ[k] K) ≤ p := le_sup_left.trans hp.1.2
  have homogeneous_eq_span_variable_pow : s ∈ p := hp.1.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self s))
  have hsNotKer : s ∉ RingHom.ker (aeval fun l => ξ l / ξ b : _ →ₐ[k] K) := fun h' => hs (RingHom.mem_ker.1 h')
  have hnot : ¬ ∀ i, polynomialVectorField (h i) s ∈ p := by
    intro imported_bound_spec
    have hst : ∀ i, ∀ y ∈ p, ∑ l, h i l * pderiv l y ∈ p := fun i y hy => by
      rw [← polynomial_vector_field_apply]
      exact preserves_minimal_prime_of_deriv_mem (polynomialVectorField (h i)) (hKerRelations i) hMemRadical hp (imported_bound_spec i) y hy
    exact hsNotKer (GenericFrameRigidity.stable_prime_le_chart_kernel hρ Φ hb hXiAux2 (fun i l => (hh i l).symm) p hKerLe4 hst homogeneous_eq_span_variable_pow)
  have h1 : Algebra.trdeg k (IntermediateField.adjoin k (Set.range x)) <
      Algebra.trdeg k (IntermediateField.adjoin k (Set.range (GenericFrameRigidity.genericCoords p))) := by
    by_contra hle
    push_neg at hle
    apply hnot
    intro i
    have e := SpecialisationsClosedUnderSubAdd.aeval_eq_zero_of_transfer_of_trdeg_le (GenericFrameRigidity.genericCoords p) x
      (fun q hq => RingHom.mem_ker.1 (hpQ ((GenericFrameRigidity.aeval_generic_point_zero_iff_mem p q).1 hq))) hle _ (hDeltaNonneg i)
    exact (GenericFrameRigidity.aeval_generic_point_zero_iff_mem p _).1 e
  have h2 : Algebra.trdeg k (IntermediateField.adjoin k (Set.range (GenericFrameRigidity.genericCoords p))) <
      Algebra.trdeg k (IntermediateField.adjoin k (Set.range fun l => ξ l / ξ b)) := by
    by_contra hle
    push_neg at hle
    exact hsNotKer (RingHom.mem_ker.2 (SpecialisationsClosedUnderSubAdd.aeval_eq_zero_of_transfer_of_trdeg_le (fun l => ξ l / ξ b)
      (GenericFrameRigidity.genericCoords p)
      (fun q hq => (GenericFrameRigidity.aeval_generic_point_zero_iff_mem p q).2 (hKerLe4 (RingHom.mem_ker.2 hq))) hle s
      ((GenericFrameRigidity.aeval_generic_point_zero_iff_mem p s).2 homogeneous_eq_span_variable_pow)))
  have h3 : Algebra.trdeg k (IntermediateField.adjoin k (Set.range fun l => ξ l / ξ b)) = Φ.n := by
    obtain ⟨t, y', hy'⟩ := FieldDerivations.exists_finite_transcendence_basis (C := K) Φ.adjoin
    obtain ⟨b', -⟩ := FieldDerivations.exists_dual_derivation_basis2 (K := K) hy'
    have htBound6 : t = Φ.n := by
      have := (Module.finrank_eq_card_basis b').symm.trans (Module.finrank_eq_card_basis Φ.D)
      simpa using this
    rw [adjoin_chart_ratios_eq_top Φ hXiAux2, IntermediateField.topEquiv.trdeg_eq, ← hy'.cardinalMk_eq_trdeg, Cardinal.mk_fin,
      htBound6]
  rw [h3] at h2
  obtain ⟨B, hB⟩ := Cardinal.lt_aleph0.1 (h2.trans Cardinal.natCast_lt_aleph0)
  obtain ⟨A, hA⟩ := Cardinal.lt_aleph0.1 (h1.trans (h2.trans Cardinal.natCast_lt_aleph0))
  rw [hB] at h1 h2
  rw [hA] at h1 ⊢
  have hFirst : A < B := by exact_mod_cast h1
  have h2' : B < Φ.n := by exact_mod_cast h2
  exact_mod_cast (show A + 2 ≤ Φ.n by omega)

end ArithmeticResults.LogCotangent2.LocalReducedDivisorReduction
