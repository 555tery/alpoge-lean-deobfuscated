/- Reading edition
Assuming surjective polynomial evaluation and first-order lifts of scaled variables,
constructs integer polynomials matching arbitrary Taylor data below degree m after scaling
by δ^(m³).
-/

import P.NumberFields.I.IntegralPresentationsAndPolynomialJets

noncomputable section
namespace ArithmeticCore.NumberFields
open NumberField MvPolynomial

section Substitution2
variable {R : Type} [CommRing R] {r : ℕ}

private def degreeIdeal3 (R : Type) [CommRing R] (r m : ℕ) : Ideal (MvPolynomial (Fin r) R) where
  carrier := {η | ∀ μ : Fin r →₀ ℕ, μ.degree < m → η.coeff μ = 0}
  add_mem' := by
    intro a b ha hb μ hμ
    simp [ha μ hμ, hb μ hμ]
  zero_mem' := by
    intro μ _
    simp
  smul_mem' := by
    classical
    intro c η hη μ hμ
    rw [smul_eq_mul, coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    have h := congrArg Finsupp.degree hp
    rw [map_add] at h
    have h2 : p.2.degree < m := by omega
    simp [hη _ h2]

private theorem mem_degree_ideal_iff {m : ℕ} {η : MvPolynomial (Fin r) R} :
    η ∈ degreeIdeal3 R r m ↔ ∀ μ : Fin r →₀ ℕ, μ.degree < m → η.coeff μ = 0 :=
  Iff.rfl

private theorem mem_order_ideal_zero (η : MvPolynomial (Fin r) R) : η ∈ degreeIdeal3 R r 0 :=
  mem_degree_ideal_iff.2 fun _ h => absurd h (Nat.not_lt_zero _)

private theorem degree_ideal_antitone {a b : ℕ} (h : a ≤ b) : degreeIdeal3 R r b ≤ degreeIdeal3 R r a :=
  fun _ hη => mem_degree_ideal_iff.2 fun μ hμ => mem_degree_ideal_iff.1 hη μ (lt_of_lt_of_le hμ h)

private theorem mul_mem_degree_ideal {a b : ℕ} {x y : MvPolynomial (Fin r) R}
    (hx : x ∈ degreeIdeal3 R r a) (hy : y ∈ degreeIdeal3 R r b) : x * y ∈ degreeIdeal3 R r (a + b) := by
  classical
  refine mem_degree_ideal_iff.2 fun μ hμ => ?_
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  have h := congrArg Finsupp.degree hp
  rw [map_add] at h
  rcases lt_or_ge p.1.degree a with h1 | h1
  · simp [mem_degree_ideal_iff.1 hx _ h1]
  · have h2 : p.2.degree < b := by omega
    simp [mem_degree_ideal_iff.1 hy _ h2]

private theorem variable_mem_order_ideal_one (i : Fin r) :
    (X i : MvPolynomial (Fin r) R) ∈ degreeIdeal3 R r 1 := by
  refine mem_degree_ideal_iff.2 fun μ hμ => ?_
  obtain rfl : μ = 0 := (Finsupp.degree_eq_zero_iff μ).1 (by omega)
  simp

private theorem monomial_mem_order_ideal_degree (ν : Fin r →₀ ℕ) (c : R) :
    monomial ν c ∈ degreeIdeal3 R r ν.degree := by
  classical
  refine mem_degree_ideal_iff.2 fun μ hμ => ?_
  rw [coeff_monomial]
  split_ifs with h
  · subst h
    exact absurd hμ (lt_irrefl _)
  · rfl

private theorem sub_constant_mem_order_ideal_one {η : MvPolynomial (Fin r) R} {a : R} (h : η.coeff 0 = a) :
    η - C a ∈ degreeIdeal3 R r 1 := by
  refine mem_degree_ideal_iff.2 fun μ hμ => ?_
  obtain rfl : μ = 0 := (Finsupp.degree_eq_zero_iff μ).1 (by omega)
  simp [h]

private theorem congruent_iff_sub_mem_degree_ideal {m : ℕ} {η η' : MvPolynomial (Fin r) R} :
    congrBelowDegree m η η' ↔ η - η' ∈ degreeIdeal3 R r m := by
  simp only [congrBelowDegree, mem_degree_ideal_iff, coeff_sub, sub_eq_zero]

private theorem prod_mem_and_sub_prod_mem_degree_ideal {ι : Type} (S : Finset ι) (a : ι → ℕ)
    (x y : ι → MvPolynomial (Fin r) R) (hx : ∀ k ∈ S, x k ∈ degreeIdeal3 R r (a k))
    (hxy : ∀ k ∈ S, x k - y k ∈ degreeIdeal3 R r (a k + 1)) :
    ∏ k ∈ S, x k ∈ degreeIdeal3 R r (∑ k ∈ S, a k) ∧
      ∏ k ∈ S, x k - ∏ k ∈ S, y k ∈ degreeIdeal3 R r (∑ k ∈ S, a k + 1) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨mem_order_ideal_zero _, by simp⟩
  | insert k S hk ih =>
    obtain ⟨h1, h2⟩ := ih (fun j hj => hx j (Finset.mem_insert_of_mem hj))
      (fun j hj => hxy j (Finset.mem_insert_of_mem hj))
    have hXAtK := hx k (Finset.mem_insert_self k S)
    have hSqLe25 := hxy k (Finset.mem_insert_self k S)
    rw [Finset.prod_insert hk, Finset.prod_insert hk, Finset.sum_insert hk]
    refine ⟨mul_mem_degree_ideal hXAtK h1, ?_⟩
    have e : x k * ∏ j ∈ S, x j - y k * ∏ j ∈ S, y j =
        (x k - y k) * ∏ j ∈ S, x j + y k * (∏ j ∈ S, x j - ∏ j ∈ S, y j) := by ring
    rw [e]
    refine Ideal.add_mem _ ?_ ?_
    · have h3 := mul_mem_degree_ideal hSqLe25 h1
      rwa [show a k + 1 + ∑ j ∈ S, a j = a k + ∑ j ∈ S, a j + 1 by ring] at h3
    · have hyk : y k ∈ degreeIdeal3 R r (a k) := by
        have h4 := Ideal.sub_mem _ hXAtK (degree_ideal_antitone (Nat.le_succ _) hSqLe25)
        simpa using h4
      have h5 := mul_mem_degree_ideal hyk h2
      rwa [← add_assoc] at h5

private theorem pow_mem_and_sub_pow_mem_degree_ideal {a : ℕ} {x y : MvPolynomial (Fin r) R}
    (hx : x ∈ degreeIdeal3 R r a) (hxy : x - y ∈ degreeIdeal3 R r (a + 1)) (n : ℕ) :
    x ^ n ∈ degreeIdeal3 R r (n * a) ∧ x ^ n - y ^ n ∈ degreeIdeal3 R r (n * a + 1) := by
  have h := prod_mem_and_sub_prod_mem_degree_ideal (Finset.range n) (fun _ => a) (fun _ => x) (fun _ => y)
    (fun _ _ => hx) (fun _ _ => hxy)
  simpa [Finset.prod_const, Finset.sum_const, Finset.card_range] using h

end Substitution2

section Taylor
variable {F : Type} [Field F] {r : ℕ}

private theorem subst_taylor_add (s : Fin r → 𝓞 F) (P Q : MvPolynomial (Fin r) ℤ) :
    taylorExpansion s (P + Q) = taylorExpansion s P + taylorExpansion s Q :=
  map_add (aeval fun i => C (s i) + X i) P Q

private theorem subst_taylor_mul (s : Fin r → 𝓞 F) (P Q : MvPolynomial (Fin r) ℤ) :
    taylorExpansion s (P * Q) = taylorExpansion s P * taylorExpansion s Q :=
  map_mul (aeval fun i => C (s i) + X i) P Q

private theorem subst_taylor_pow (s : Fin r → 𝓞 F) (P : MvPolynomial (Fin r) ℤ) (n : ℕ) :
    taylorExpansion s (P ^ n) = taylorExpansion s P ^ n :=
  map_pow (aeval fun i => C (s i) + X i) P n

private theorem subst_taylor_prod {ι : Type} (s : Fin r → 𝓞 F) (S : Finset ι)
    (P : ι → MvPolynomial (Fin r) ℤ) : taylorExpansion s (∏ k ∈ S, P k) = ∏ k ∈ S, taylorExpansion s (P k) :=
  map_prod (aeval fun i => C (s i) + X i) P S

private theorem subst_taylor_zero (s : Fin r → 𝓞 F) : taylorExpansion s 0 = 0 :=
  map_zero (aeval fun i => C (s i) + X i)

private theorem taylor_coeff_zero2 (s : Fin r → 𝓞 F) (P : MvPolynomial (Fin r) ℤ) :
    (taylorExpansion s P).coeff 0 = aeval s P := by
  have h : (constantCoeff : MvPolynomial (Fin r) (𝓞 F) →+* 𝓞 F).toIntAlgHom.comp
      (aeval fun i => C (s i) + X i) = aeval s :=
    MvPolynomial.algHom_ext fun i => by simp
  exact DFunLike.congr_fun h P

private theorem exists_aeval_eq_of_surjective (s : Fin r → 𝓞 F) (hs : Function.Surjective (fun P : MvPolynomial (Fin r) ℤ => aeval s P)) (a : 𝓞 F) :
    ∃ P : MvPolynomial (Fin r) ℤ, aeval s P = a :=
  hs a

private def TaylorRepresentable (s : Fin r → 𝓞 F) (m : ℕ) (η : MvPolynomial (Fin r) (𝓞 F)) : Prop :=
  ∃ P, η - taylorExpansion s P ∈ degreeIdeal3 (𝓞 F) r m

private theorem taylor_representable_of_mem_order (s : Fin r → 𝓞 F) {m : ℕ} {η : MvPolynomial (Fin r) (𝓞 F)}
    (h : η ∈ degreeIdeal3 (𝓞 F) r m) : TaylorRepresentable s m η :=
  ⟨0, by rwa [subst_taylor_zero, sub_zero]⟩

private theorem TaylorRepresentable.add {s : Fin r → 𝓞 F} {m : ℕ} {η η' : MvPolynomial (Fin r) (𝓞 F)}
    (h : TaylorRepresentable s m η) (h' : TaylorRepresentable s m η') : TaylorRepresentable s m (η + η') := by
  obtain ⟨P, hP⟩ := h
  obtain ⟨P', hP'⟩ := h'
  refine ⟨P + P', ?_⟩
  rw [subst_taylor_add, show η + η' - (taylorExpansion s P + taylorExpansion s P') =
    (η - taylorExpansion s P) + (η' - taylorExpansion s P') by ring]
  exact Ideal.add_mem _ hP hP'

private theorem taylor_representable_sum {ι : Type} {s : Fin r → 𝓞 F} {m : ℕ} (S : Finset ι)
    (η : ι → MvPolynomial (Fin r) (𝓞 F)) (h : ∀ k ∈ S, TaylorRepresentable s m (η k)) :
    TaylorRepresentable s m (∑ k ∈ S, η k) :=
  Finset.sum_induction η (TaylorRepresentable s m) (fun _ _ => TaylorRepresentable.add)
    (taylor_representable_of_mem_order s (Submodule.zero_mem _)) h

private theorem TaylorRepresentable.subst_taylor_mul {s : Fin r → 𝓞 F} {m : ℕ} {η : MvPolynomial (Fin r) (𝓞 F)}
    (h : TaylorRepresentable s m η) (Q : MvPolynomial (Fin r) ℤ) : TaylorRepresentable s m (taylorExpansion s Q * η) := by
  obtain ⟨P, hP⟩ := h
  refine ⟨Q * P, ?_⟩
  rw [ArithmeticCore.NumberFields.subst_taylor_mul, ← mul_sub]
  exact Ideal.mul_mem_left _ _ hP

private theorem taylor_lift_pow_degree_mul_monomial {s : Fin r → 𝓞 F} (hs : Function.Surjective (fun P : MvPolynomial (Fin r) ℤ => aeval s P))
    {d : MvPolynomial (Fin r) (𝓞 F)} {Q : Fin r → MvPolynomial (Fin r) ℤ}
    (hQ : ∀ i, d * X i - taylorExpansion s (Q i) ∈ degreeIdeal3 (𝓞 F) r 2) (μ : Fin r →₀ ℕ) (a : 𝓞 F) :
    TaylorRepresentable s (μ.degree + 1) (d ^ μ.degree * monomial μ a) := by
  obtain ⟨polyA, hPa⟩ := exists_aeval_eq_of_surjective s hs a
  have hScaledVarMem : ∀ i, d * X i ∈ degreeIdeal3 (𝓞 F) r 1 := fun i =>
    Ideal.mul_mem_left _ _ (variable_mem_order_ideal_one i)
  have hScaledVarPowMem : ∀ i, (d * X i) ^ μ i ∈ degreeIdeal3 (𝓞 F) r (μ i) ∧
      (d * X i) ^ μ i - taylorExpansion s (Q i) ^ μ i ∈ degreeIdeal3 (𝓞 F) r (μ i + 1) := fun i => by
    simpa using pow_mem_and_sub_pow_mem_degree_ideal (hScaledVarMem i) (hQ i) (μ i)
  have hSupportProd := prod_mem_and_sub_prod_mem_degree_ideal μ.support μ (fun i => (d * X i) ^ μ i)
    (fun i => taylorExpansion s (Q i) ^ μ i) (fun i _ => (hScaledVarPowMem i).1) (fun i _ => (hScaledVarPowMem i).2)
  rw [← Finsupp.degree_apply] at hSupportProd
  have hConstSubMemOrderOne : C a - taylorExpansion s polyA ∈ degreeIdeal3 (𝓞 F) r 1 := by
    have h := sub_constant_mem_order_ideal_one (R := 𝓞 F) (r := r) (a := a) (η := C a) (by simp)
    have h' := sub_constant_mem_order_ideal_one (R := 𝓞 F) (η := taylorExpansion s polyA)
      ((taylor_coeff_zero2 s polyA).trans hPa)
    simpa using Ideal.sub_mem _ h h'
  refine ⟨polyA * ∏ i ∈ μ.support, Q i ^ μ i, ?_⟩
  have e1 : d ^ μ.degree * monomial μ a = C a * ∏ i ∈ μ.support, (d * X i) ^ μ i := by
    rw [monomial_eq, Finsupp.prod, Finsupp.degree_apply, ← Finset.prod_pow_eq_pow_sum]
    simp only [mul_pow, Finset.prod_mul_distrib]
    ring
  rw [e1, ArithmeticCore.NumberFields.subst_taylor_mul, subst_taylor_prod]
  simp only [subst_taylor_pow]
  rw [show C a * ∏ i ∈ μ.support, (d * X i) ^ μ i -
      taylorExpansion s polyA * ∏ i ∈ μ.support, taylorExpansion s (Q i) ^ μ i =
      (C a - taylorExpansion s polyA) * ∏ i ∈ μ.support, (d * X i) ^ μ i +
        taylorExpansion s polyA * (∏ i ∈ μ.support, (d * X i) ^ μ i -
          ∏ i ∈ μ.support, taylorExpansion s (Q i) ^ μ i) by ring]
  refine Ideal.add_mem _ ?_ (Ideal.mul_mem_left _ _ hSupportProd.2)
  have h := mul_mem_degree_ideal hConstSubMemOrderOne hSupportProd.1
  rwa [add_comm 1] at h

private theorem taylor_lift_pow_mul_of_mem_order_ideal {s : Fin r → 𝓞 F} (hs : Function.Surjective (fun P : MvPolynomial (Fin r) ℤ => aeval s P))
    {d : MvPolynomial (Fin r) (𝓞 F)} {Q : Fin r → MvPolynomial (Fin r) ℤ}
    (hQ : ∀ i, d * X i - taylorExpansion s (Q i) ∈ degreeIdeal3 (𝓞 F) r 2) (j : ℕ)
    {η : MvPolynomial (Fin r) (𝓞 F)} (hη : η ∈ degreeIdeal3 (𝓞 F) r j) :
    TaylorRepresentable s (j + 1) (d ^ j * η) := by
  rw [η.as_sum, Finset.mul_sum]
  refine taylor_representable_sum _ _ fun ν _ => ?_
  rcases lt_trichotomy ν.degree j with h | h | h
  · rw [mem_degree_ideal_iff.1 hη ν h, monomial_zero, mul_zero]
    exact taylor_representable_of_mem_order s (Submodule.zero_mem _)
  · subst h
    exact taylor_lift_pow_degree_mul_monomial hs hQ ν _
  · exact taylor_representable_of_mem_order s (Ideal.mul_mem_left _ _
      (degree_ideal_antitone (by omega) (monomial_mem_order_ideal_degree ν _)))

private theorem taylor_lift_pow_sq_mul {s : Fin r → 𝓞 F} (hs : Function.Surjective (fun P : MvPolynomial (Fin r) ℤ => aeval s P))
    {denom3 : MvPolynomial (Fin r) ℤ} {Q : Fin r → MvPolynomial (Fin r) ℤ}
    (hQ : ∀ i, taylorExpansion s denom3 * X i - taylorExpansion s (Q i) ∈ degreeIdeal3 (𝓞 F) r 2) (k : ℕ)
    (η : MvPolynomial (Fin r) (𝓞 F)) : TaylorRepresentable s k (taylorExpansion s denom3 ^ (k ^ 2) * η) := by
  induction k with
  | zero => exact taylor_representable_of_mem_order s (mem_order_ideal_zero _)
  | succ k ih =>
    obtain ⟨P, hP⟩ := ih
    obtain ⟨Q', hQ'⟩ := taylor_lift_pow_mul_of_mem_order_ideal hs hQ k hP
    refine ⟨denom3 ^ (2 * k + 1) * P + denom3 ^ (k + 1) * Q', ?_⟩
    rw [subst_taylor_add, ArithmeticCore.NumberFields.subst_taylor_mul, ArithmeticCore.NumberFields.subst_taylor_mul, subst_taylor_pow,
      subst_taylor_pow]
    rw [show taylorExpansion s denom3 ^ ((k + 1) ^ 2) * η -
        (taylorExpansion s denom3 ^ (2 * k + 1) * taylorExpansion s P + taylorExpansion s denom3 ^ (k + 1) * taylorExpansion s Q') =
        taylorExpansion s denom3 ^ (k + 1) * (taylorExpansion s denom3 ^ k * (taylorExpansion s denom3 ^ (k ^ 2) * η -
          taylorExpansion s P) - taylorExpansion s Q') by ring]
    exact Ideal.mul_mem_left _ _ hQ'

private theorem square_le_of_cube_lt_add {m k : ℕ} (hm : 1 ≤ m) (h : m ^ 3 < k + m) : m ^ 2 ≤ k := by
  rcases Nat.lt_or_ge m 2 with h1 | h1
  · obtain rfl : m = 1 := by omega
    omega
  · have h2 : m ^ 2 * 2 ≤ m ^ 3 := by
      rw [show m ^ 3 = m ^ 2 * m by ring]
      exact Nat.mul_le_mul_left _ h1
    have h3 : 2 * m ≤ m ^ 2 := by
      rw [pow_two]
      exact Nat.mul_le_mul_right _ h1
    omega

end Taylor

theorem taylor_generation_cubic_scaling : TaylorLiftingOfLinearLifts := by
  intro F _ _ r m s δ hs hδ η
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨0, fun μ hμ => absurd hμ (Nat.not_lt_zero _)⟩
  choose Q hQ using hδ
  obtain ⟨denom3, hPolyDelta⟩ := exists_aeval_eq_of_surjective s hs δ
  set d := taylorExpansion s denom3 with hd
  have hε : C δ - d ∈ degreeIdeal3 (𝓞 F) r 1 := by
    have h := sub_constant_mem_order_ideal_one (R := 𝓞 F) (r := r) (a := δ) (η := C δ) (by simp)
    have h' := sub_constant_mem_order_ideal_one (R := 𝓞 F) (η := d) ((taylor_coeff_zero2 s denom3).trans hPolyDelta)
    simpa using Ideal.sub_mem _ h h'
  have hScaledVarSubMemOrderTwo : ∀ i, d * X i - taylorExpansion s (Q i) ∈ degreeIdeal3 (𝓞 F) r 2 := fun i => by
    have h1 := mul_mem_degree_ideal hε (variable_mem_order_ideal_one (R := 𝓞 F) i)
    have h2 := (congruent_iff_sub_mem_degree_ideal (R := 𝓞 F)).1 (hQ i)
    rw [show d * X i - taylorExpansion s (Q i) =
      -((C δ - d) * X i) - (taylorExpansion s (Q i) - C δ * X i) by ring]
    exact Ideal.sub_mem _ ((Ideal.neg_mem_iff _).2 h1) h2
  have hScaledEta : TaylorRepresentable s m (C (δ ^ m ^ 3) * η) := by
    rw [map_pow, show C δ = d + (C δ - d) by ring, add_pow, Finset.sum_mul]
    refine taylor_representable_sum _ _ fun k hk => ?_
    rw [Finset.mem_range] at hk
    by_cases hLe52 : m ≤ m ^ 3 - k
    · refine taylor_representable_of_mem_order s ?_
      have h := (pow_mem_and_sub_pow_mem_degree_ideal (y := C δ - d) hε
        (by rw [sub_self]; exact Submodule.zero_mem _) (m ^ 3 - k)).1
      rw [mul_one] at h
      set c : MvPolynomial (Fin r) (𝓞 F) := ((m ^ 3).choose k : MvPolynomial (Fin r) (𝓞 F))
      rw [show d ^ k * (C δ - d) ^ (m ^ 3 - k) * c * η =
        (C δ - d) ^ (m ^ 3 - k) * (d ^ k * c * η) by ring]
      exact Ideal.mul_mem_right _ _ (degree_ideal_antitone hLe52 h)
    · have hSqLe25 : m ^ 2 ≤ k := square_le_of_cube_lt_add hm (by omega)
      set c : MvPolynomial (Fin r) (𝓞 F) := ((m ^ 3).choose k : MvPolynomial (Fin r) (𝓞 F))
      have h := (taylor_lift_pow_sq_mul hs hScaledVarSubMemOrderTwo m ((C δ - d) ^ (m ^ 3 - k) * c * η)).subst_taylor_mul
        (denom3 ^ (k - m ^ 2))
      rw [subst_taylor_pow, ← hd] at h
      convert h using 1
      rw [← Nat.sub_add_cancel hSqLe25, pow_add, Nat.add_sub_cancel]
      ring
  obtain ⟨P, hP⟩ := hScaledEta
  exact ⟨P, (congruent_iff_sub_mem_degree_ideal (R := 𝓞 F)).2 (by rw [← neg_sub]; exact (Ideal.neg_mem_iff _).2 hP)⟩

end ArithmeticCore.NumberFields
