/- Reading edition
Uses truncated weight ideals and multiplicativity of leading monomials to determine
coefficients of substituted representative products below the degree cutoff outside the
strict weight relation.
-/

import P.NumberFields.A.ArithmeticPresentationAndJetLiftingInputs

noncomputable section
namespace ArithmeticCore.NumberFields
open MvPolynomial

variable {R : Type} [CommRing R] {r : ℕ}

private def truncatedWeightIdeal (f : (Fin r →₀ ℕ) →+ ℕ) (m t : ℕ) : Ideal (MvPolynomial (Fin r) R) where
  carrier := {p | ∀ ν ∈ p.support, ν.degree < m → t ≤ f ν}
  add_mem' {p q} hp hq ν hν hDegSum2 := by
    classical
    rcases Finset.mem_union.1 (support_add hν) with h | h
    exacts [hp ν h hDegSum2, hq ν h hDegSum2]
  zero_mem' ν hν := by simp at hν
  smul_mem' c p hp ν hν hDegSum2 := by
    classical
    rw [smul_eq_mul] at hν
    obtain ⟨a, -, b, hb, rfl⟩ := Finset.mem_add.1 (support_mul c p hν)
    rw [map_add] at hDegSum2 ⊢
    exact le_add_left (hp b hb (by omega))

private theorem truncatedWeightIdeal_mul_le (f : (Fin r →₀ ℕ) →+ ℕ) (m s t : ℕ) :
    truncatedWeightIdeal (R := R) f m s * truncatedWeightIdeal f m t ≤ truncatedWeightIdeal f m (s + t) := by
  classical
  refine Ideal.mul_le.2 fun p hp q hq ν hν hDegSum2 => ?_
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (support_mul p q hν)
  rw [map_add] at hDegSum2 ⊢
  exact add_le_add (hp a ha (by omega)) (hq b hb (by omega))

private theorem truncatedWeightIdeal_antitone (f : (Fin r →₀ ℕ) →+ ℕ) (m : ℕ) {s t : ℕ} (h : s ≤ t) :
    truncatedWeightIdeal (R := R) f m t ≤ truncatedWeightIdeal f m s :=
  fun _ hp ν hν hDegSum2 => h.trans (hp ν hν hDegSum2)

private theorem truncatedWeightIdeal_pow_le (f : (Fin r →₀ ℕ) →+ ℕ) (m s : ℕ) :
    ∀ n : ℕ, truncatedWeightIdeal (R := R) f m s ^ n ≤ truncatedWeightIdeal f m (n * s)
  | 0 => fun _ _ _ _ _ => by simp
  | n + 1 => by
    rw [pow_succ, Nat.succ_mul]
    exact (Ideal.mul_mono_left (truncatedWeightIdeal_pow_le f m s n)).trans (truncatedWeightIdeal_mul_le f m _ _)

private theorem degreeIdeal_le_truncatedWeightIdeal (f : (Fin r →₀ ℕ) →+ ℕ) (m t : ℕ) :
    truncatedWeightIdeal (R := R) Finsupp.degree m m ≤ truncatedWeightIdeal f m t :=
  fun _ hp ν hν hDegSum2 => absurd (hp ν hν hDegSum2) (by omega)

private theorem monomial_mem_truncatedWeightIdeal (f : (Fin r →₀ ℕ) →+ ℕ) (m : ℕ) (α : Fin r →₀ ℕ) :
    monomial α (1 : R) ∈ truncatedWeightIdeal f m (f α) := fun ν hν _ => by
  rw [Finset.mem_singleton.1 (support_monomial_subset hν)]

private theorem sub_mem_degreeIdeal_of_congr {m : ℕ} {a b : MvPolynomial (Fin r) R} (h : congrBelowDegree m a b) :
    a - b ∈ truncatedWeightIdeal Finsupp.degree m m :=
  fun ν hν hDegSum2 => absurd (by rw [coeff_sub, h ν hDegSum2, sub_self]) (mem_support_iff.1 hν)

private theorem mem_degreeIdeal_of_constantCoeff_zero {m : ℕ} {p : MvPolynomial (Fin r) R} (h : constantCoeff p = 0) :
    p ∈ truncatedWeightIdeal Finsupp.degree m 1 := fun ν hν _ => by
  by_contra h0
  have hNuEqZero : ν = 0 := (Finsupp.degree_eq_zero_iff ν).1 (by omega)
  subst hNuEqZero
  exact mem_support_iff.1 hν h

private theorem low_le_comap_degreeIdeal {m : ℕ} {Φ : Fin r → MvPolynomial (Fin r) R}
    (hΦ : ∀ i, constantCoeff (Φ i) = 0) :
    low R r m ≤ Ideal.comap (aeval Φ) (truncatedWeightIdeal Finsupp.degree m m) := by
  have h1 : Ideal.span (Set.range (X : Fin r → MvPolynomial (Fin r) R)) ≤
      Ideal.comap (aeval Φ) (truncatedWeightIdeal (R := R) Finsupp.degree m 1) := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    refine Ideal.mem_comap.2 ?_
    rw [aeval_X]
    exact mem_degreeIdeal_of_constantCoeff_zero (hΦ i)
  refine (Ideal.pow_right_mono h1 m).trans ((Ideal.le_comap_pow _ m).trans (Ideal.comap_mono ?_))
  simpa using truncatedWeightIdeal_pow_le (R := R) Finsupp.degree m 1 m

private def HasLeadingMonomial2 (f : (Fin r →₀ ℕ) →+ ℕ) (m : ℕ) (α : Fin r →₀ ℕ)
    (a : MvPolynomial (Fin r) R) : Prop :=
  a - monomial α 1 ∈ truncatedWeightIdeal f m (f α + 1)

private theorem HasLeadingMonomial2.mem_truncated_weight_ideal {f : (Fin r →₀ ℕ) →+ ℕ} {m : ℕ} {α : Fin r →₀ ℕ}
    {a : MvPolynomial (Fin r) R} (h : HasLeadingMonomial2 f m α a) : a ∈ truncatedWeightIdeal f m (f α) := by
  have := add_mem (truncatedWeightIdeal_antitone f m (Nat.le_succ _) h) (monomial_mem_truncatedWeightIdeal f m α)
  rwa [sub_add_cancel] at this

private theorem HasLeadingMonomial2.mul {f : (Fin r →₀ ℕ) →+ ℕ} {m : ℕ} {α β : Fin r →₀ ℕ}
    {a b : MvPolynomial (Fin r) R} (ha : HasLeadingMonomial2 f m α a) (hb : HasLeadingMonomial2 f m β b) :
    HasLeadingMonomial2 f m (α + β) (a * b) := by
  have e : a * b - monomial (α + β) (1 : R) =
      (a - monomial α 1) * b + monomial α 1 * (b - monomial β 1) := by
    rw [show monomial (α + β) (1 : R) = monomial α 1 * monomial β 1 by
      rw [monomial_mul_monomial, one_mul]]
    ring
  unfold HasLeadingMonomial2
  rw [e, map_add]
  exact add_mem
    (truncatedWeightIdeal_antitone f m (by omega) (truncatedWeightIdeal_mul_le f m _ _ (Ideal.mul_mem_mul ha hb.mem_truncated_weight_ideal)))
    (truncatedWeightIdeal_antitone f m (by omega)
      (truncatedWeightIdeal_mul_le f m _ _ (Ideal.mul_mem_mul (monomial_mem_truncatedWeightIdeal f m α) hb)))

private theorem one_has_leading_monomial (f : (Fin r →₀ ℕ) →+ ℕ) (m : ℕ) :
    HasLeadingMonomial2 (R := R) f m 0 1 := by
  unfold HasLeadingMonomial2
  rw [← C_apply, C_1, sub_self]
  exact zero_mem _

private theorem prod_has_leading_monomial {ι : Type} (f : (Fin r →₀ ℕ) →+ ℕ) (m : ℕ) (s : Finset ι)
    (α : ι → Fin r →₀ ℕ) (a : ι → MvPolynomial (Fin r) R) (h : ∀ i ∈ s, HasLeadingMonomial2 f m (α i) (a i)) :
    HasLeadingMonomial2 f m (∑ i ∈ s, α i) (∏ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_has_leading_monomial f m
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.prod_insert hj]
    exact (h j (Finset.mem_insert_self j s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem HasLeadingMonomial2.pow {f : (Fin r →₀ ℕ) →+ ℕ} {m : ℕ} {α : Fin r →₀ ℕ}
    {a : MvPolynomial (Fin r) R} (h : HasLeadingMonomial2 f m α a) (n : ℕ) :
    HasLeadingMonomial2 f m (n • α) (a ^ n) := by
  simpa [Finset.sum_const, Finset.prod_const] using
    prod_has_leading_monomial f m (Finset.range n) (fun _ => α) (fun _ => a) fun _ _ => h

private def degreeAwayFrom (i₁ : Fin r) : (Fin r →₀ ℕ) →+ ℕ :=
  Finsupp.weight fun i => if i = i₁ then 0 else 1

private theorem weight_except_add_eq_degree (i₁ : Fin r) (ν : Fin r →₀ ℕ) :
    degreeAwayFrom i₁ ν + ν i₁ = ν.degree := by
  classical
  rw [degreeAwayFrom, Finsupp.weight_eq_sum, Finsupp.degree_eq_sum,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i₁),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i₁),
    Finset.sum_congr rfl (g := fun i => ν i) fun i hi => by
      simp [Finset.ne_of_mem_erase hi]]
  simp [add_comm]

private def refinedWeight (K : ℕ) (i₁ i₂ : Fin r) : (Fin r →₀ ℕ) →+ ℕ :=
  K • degreeAwayFrom i₁ + Finsupp.applyAddHom i₂

private theorem refinedWeight_apply (K : ℕ) (i₁ i₂ : Fin r) (ν : Fin r →₀ ℕ) :
    refinedWeight K i₁ i₂ ν = K * degreeAwayFrom i₁ ν + ν i₂ := by
  simp [refinedWeight]

private theorem refinedWeight_single (K : ℕ) (i₁ i₂ i : Fin r) :
    refinedWeight K i₁ i₂ (Finsupp.single i 1) =
      K * (if i = i₁ then 0 else 1) + if i = i₂ then 1 else 0 := by
  classical
  rw [refinedWeight_apply, degreeAwayFrom, Finsupp.weight_single, one_smul, Finsupp.single_apply]

private theorem refinedWeight_le_of_not_related {m : ℕ} {i₁ i₂ : Fin r} {ν μ : Fin r →₀ ℕ} (hν : ν.degree < m)
    (h : ¬ hasGreaterWeightPair i₁ i₂ ν μ) : refinedWeight (m + 2) i₁ i₂ ν ≤ refinedWeight (m + 2) i₁ i₂ μ := by
  rw [refinedWeight_apply, refinedWeight_apply]
  have hν' := weight_except_add_eq_degree i₁ ν
  have hμ' := weight_except_add_eq_degree i₁ μ
  have h2 := Finsupp.le_degree i₂ ν
  unfold hasGreaterWeightPair at h
  rcases Nat.lt_or_ge (degreeAwayFrom i₁ ν) (degreeAwayFrom i₁ μ) with hlt | hControl4
  · have := Nat.mul_le_mul_left (m + 2) (Nat.succ_le_of_lt hlt)
    rw [Nat.mul_succ] at this
    omega
  · have he : degreeAwayFrom i₁ ν = degreeAwayFrom i₁ μ := by omega
    rw [he]
    omega

private theorem aeval_representative_has_leading {m : ℕ} {i₁ i₂ : Fin r}
    {Φ G Γ : Fin r → MvPolynomial (Fin r) R}
    (h12 : i₁ ≠ i₂) (hinv : areTruncatedInverses m Φ G) (hrep : TriangularCongruence m i₁ i₂ G Γ) (i : Fin r) :
    HasLeadingMonomial2 (refinedWeight (m + 2) i₁ i₂) m (Finsupp.single i 1) (aeval Φ (Γ i)) := by
  set f := refinedWeight (m + 2) i₁ i₂ with hf
  have hX : ∀ j, X j ∈ truncatedWeightIdeal (R := R) f m (f (Finsupp.single j 1)) := fun j =>
    monomial_mem_truncatedWeightIdeal f m _
  have hG : ∀ j, aeval Φ (G j) - X j ∈ truncatedWeightIdeal (R := R) Finsupp.degree m m := fun j => by
    have := (hinv.2 (X j)).1
    rw [aeval_X] at this
    exact sub_mem_degreeIdeal_of_congr this
  have hEvalGMem : ∀ j t, f (Finsupp.single j 1) ≥ t → aeval Φ (G j) ∈ truncatedWeightIdeal (R := R) f m t :=
    fun j t ht => by
      have := add_mem (degreeIdeal_le_truncatedWeightIdeal f m t (hG j)) (truncatedWeightIdeal_antitone f m ht (hX j))
      rwa [sub_add_cancel] at this
  have hS : Ideal.span (G '' {i₁}ᶜ) ≤ Ideal.comap (aeval Φ) (truncatedWeightIdeal f m (m + 2)) := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨j, hj, rfl⟩
    refine hEvalGMem j _ ?_
    have hj' : j ≠ i₁ := hj
    rw [hf, refinedWeight_single]
    split_ifs <;> omega
  have hS2 : Ideal.span (G '' {i₁}ᶜ) ^ 2 ≤
      Ideal.comap (aeval Φ) (truncatedWeightIdeal f m (2 * (m + 2))) :=
    (Ideal.pow_right_mono hS 2).trans ((Ideal.le_comap_pow _ 2).trans
      (Ideal.comap_mono (truncatedWeightIdeal_pow_le f m _ 2)))
  have hT : Ideal.span {G i₂} ≤ Ideal.comap (aeval Φ) (truncatedWeightIdeal f m (m + 3)) := by
    refine Ideal.span_le.2 ?_
    rintro _ rfl
    refine hEvalGMem i₂ _ ?_
    rw [hf, refinedWeight_single]
    split_ifs <;> omega
  have hL : ∀ t, low R r m ≤ Ideal.comap (aeval Φ) (truncatedWeightIdeal f m t) := fun t =>
    (low_le_comap_degreeIdeal fun j => (hinv.1 j).1).trans (Ideal.comap_mono (degreeIdeal_le_truncatedWeightIdeal f m t))
  have hDiffComapMem : Γ i - G i ∈
      Ideal.comap (aeval Φ) (truncatedWeightIdeal f m (f (Finsupp.single i 1) + 1)) := by
    by_cases h1 : i = i₁
    · subst h1
      have hw : f (Finsupp.single i 1) + 1 = 1 := by
        rw [hf, refinedWeight_single]
        split_ifs <;> omega
      rw [hw]
      refine (sup_le (hS.trans (Ideal.comap_mono (truncatedWeightIdeal_antitone f m (by omega)))) (hL _))
        hrep.1
    · by_cases h2 : i = i₂
      · subst h2
        have hw : f (Finsupp.single i 1) + 1 = m + 4 := by
          rw [hf, refinedWeight_single]
          split_ifs <;> omega
        rw [hw]
        refine (sup_le (hS2.trans (Ideal.comap_mono (truncatedWeightIdeal_antitone f m (by omega)))) (hL _))
          hrep.2.1
      · have hw : f (Finsupp.single i 1) + 1 = m + 3 := by
          rw [hf, refinedWeight_single]
          split_ifs
          omega
        rw [hw]
        refine (sup_le (sup_le (hS2.trans (Ideal.comap_mono (truncatedWeightIdeal_antitone f m (by omega))))
          (hT.trans (Ideal.comap_mono (truncatedWeightIdeal_antitone f m (by omega))))) (hL _)) (hrep.2.2 i h1)
  have e : aeval Φ (Γ i) - monomial (Finsupp.single i 1) 1 =
      aeval Φ (Γ i - G i) + (aeval Φ (G i) - X i) := by
    rw [map_sub, X]
    ring
  unfold HasLeadingMonomial2
  rw [e]
  exact add_mem hDiffComapMem (degreeIdeal_le_truncatedWeightIdeal f m _ (hG i))

theorem coeff_aeval_prod_of_not_related : representativeCoefficientsStatement := by
  intro R _ r m i₁ i₂ Φ G Γ h12 hinv hrep μ ν hν hCond
  classical
  set f := refinedWeight (m + 2) i₁ i₂
  have hlead : HasLeadingMonomial2 f m μ (aeval Φ (∏ i, Γ i ^ μ i)) := by
    rw [map_prod]
    have := prod_has_leading_monomial f m Finset.univ (fun i => μ i • Finsupp.single i 1)
      (fun i => aeval Φ (Γ i ^ μ i)) fun i _ => by
        rw [map_pow]
        exact (aeval_representative_has_leading h12 hinv hrep i).pow (μ i)
    simpa [Finsupp.smul_single_one] using this
  have hw : f ν ≤ f μ := refinedWeight_le_of_not_related hν hCond
  have hc : (aeval Φ (∏ i, Γ i ^ μ i) - monomial μ 1).coeff ν = 0 := by
    by_contra h
    have := hlead ν (mem_support_iff.2 h) hν
    omega
  rw [coeff_sub, sub_eq_zero, coeff_monomial] at hc
  rw [hc]
  by_cases h : ν = μ
  · simp [h]
  · simp [h, Ne.symm h]

end ArithmeticCore.NumberFields
