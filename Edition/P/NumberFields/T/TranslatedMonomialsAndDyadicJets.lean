/- Reading edition
Expands translated monomials in a triangular order, proves constant term preservation
under suitable substitutions, and bounds weighted houses of dyadic jet expressions.
-/

import P.NumberFields.A.ArithmeticPresentationAndJetLiftingInputs
import P.NumberFields.P.PolynomialCongruencesAndWeightedEvaluation

noncomputable section
namespace ArithmeticCore.NumberFields
open NumberField Module MvPolynomial Finset PolynomialCongruences

section BoundsSection

private lemma jet_substitution_first_eq_X {R : Type} [CommRing R] {r : ℕ} (i₁ : Fin r) (a : Fin r → R)
    (h : Fin r → MvPolynomial (Fin r) R) (ha : a i₁ = 0) (hh : h i₁ = 0) :
    shearedCoordinate2 i₁ a h i₁ = X i₁ := by
  simp [shearedCoordinate2, ha, hh]

private lemma constant_coeff_subst_taylor_hom {F : Type} [Field F] {r : ℕ}
    (s : Fin r → 𝓞 F) (P : MvPolynomial (Fin r) ℤ) : constantCoeff (taylorExpansion s P) = aeval s P := by
  unfold taylorExpansion
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p n hp => rw [map_mul, map_mul, map_mul, hp]; simp

private lemma prod_X_pow_eq_monomial5 {R : Type} [CommRing R] {r : ℕ} (s : Finset (Fin r)) (e : Fin r → ℕ) :
    ∏ i ∈ s, (X i : MvPolynomial (Fin r) R) ^ e i =
      monomial (∑ i ∈ s, Finsupp.single i (e i)) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha, ih, X_pow_eq_monomial, monomial_mul_monomial, one_mul]

private lemma constant_add_X_pow_eq_sum {R : Type} [CommRing R] {r : ℕ} (i₁ : Fin r) (c : R) (a : ℕ) :
    (C c + X i₁ : MvPolynomial (Fin r) R) ^ a =
      ∑ k ∈ range (a + 1), C (c ^ (a - k) * (a.choose k : R)) * X i₁ ^ k := by
  rw [add_comm, add_pow]
  refine sum_congr rfl fun k _ => ?_
  rw [map_mul, map_pow, map_natCast]; ring

private lemma exponent_split_at_coordinate {r : ℕ} (i₁ : Fin r) (μ : Fin r →₀ ℕ) :
    let b := ∑ i ∈ univ.erase i₁, Finsupp.single i (μ i)
    b i₁ = 0 ∧ (∀ j, j ≠ i₁ → b j = μ j) ∧ μ = Finsupp.single i₁ (μ i₁) + b := by
  classical
  intro b
  have hb : ∀ j, b j = if j = i₁ then 0 else μ j := by
    intro j
    simp only [b, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply]
    rw [sum_ite_eq']
    by_cases hj : j = i₁ <;> simp [hj]
  refine ⟨by rw [hb, ite_eq_left rfl], fun j hj => by rw [hb, ite_eq_right hj], ?_⟩
  ext j
  rw [Finsupp.add_apply, hb, Finsupp.single_apply]
  by_cases hj : j = i₁
  · subst hj; simp
  · simp [hj, Ne.symm hj]

private lemma shifted_monomial_coeff_triangular {R : Type} [CommRing R] {r : ℕ} (i₁ i₂ : Fin r) (hNonzero : i₁ ≠ i₂)
    (c : R) (μ ν : Fin r →₀ ℕ) :
    (ν = μ → ((C c + X i₁) ^ μ i₁ * ∏ i ∈ univ.erase i₁, X i ^ μ i :
        MvPolynomial (Fin r) R).coeff ν = 1) ∧
    (ν ≠ μ → ¬ RefinedMonomialOrder i₁ i₂ ν μ → ((C c + X i₁) ^ μ i₁ * ∏ i ∈ univ.erase i₁, X i ^ μ i :
        MvPolynomial (Fin r) R).coeff ν = 0) := by
  classical
  obtain ⟨hb1, hbj, hμ⟩ := exponent_split_at_coordinate i₁ μ
  set b := ∑ i ∈ univ.erase i₁, Finsupp.single i (μ i) with hbDef
  set a := μ i₁ with hA6
  have hcoeff : ((C c + X i₁) ^ a * ∏ i ∈ univ.erase i₁, X i ^ μ i :
      MvPolynomial (Fin r) R).coeff ν = if b ≤ ν then ∑ k ∈ range (a + 1),
        c ^ (a - k) * (a.choose k : R) * (if Finsupp.single i₁ k = ν - b then 1 else 0) else 0 := by
    rw [prod_X_pow_eq_monomial5, ← hbDef, constant_add_X_pow_eq_sum, coeff_mul_monomial']
    split_ifs with h
    · rw [mul_one, coeff_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [coeff_C_mul, coeff_X_pow]
    · rfl
  have hAddComm : ∀ k, b + Finsupp.single i₁ k = Finsupp.single i₁ k + b := fun k => add_comm _ _
  refine ⟨fun hνμ => ?_, fun hνμ hE => ?_⟩
  · rw [hcoeff, hνμ, ite_eq_left (by rw [hμ]; exact le_add_self)]
    have hsub : μ - b = Finsupp.single i₁ a := by
      conv_lhs => rw [hμ]
      rw [add_tsub_cancel_right]
    rw [hsub, sum_eq_single a]
    · simp
    · intro k _ hk
      rw [ite_eq_right fun h => hk (Finsupp.single_injective i₁ h), mul_zero]
    · intro h; exact absurd (mem_range.2 (Nat.lt_succ_self a)) h
  · rw [hcoeff]
    split_ifs with hLe32
    · refine sum_eq_zero fun k hk => ?_
      rw [ite_eq_right, mul_zero]
      intro hk'
      have hν : ν = Finsupp.single i₁ k + b := by rw [hk', tsub_add_cancel_of_le hLe32]
      have hka : k ≤ a := Nat.lt_succ_iff.1 (mem_range.1 hk)
      rcases lt_or_eq_of_le hka with hlt | heq
      · apply hE
        right
        have e1 : ν i₁ = k := by rw [hν]; simp [hb1]
        have e2 : ν i₂ = μ i₂ := by
          rw [hν, hμ]; simp [hNonzero]
        have hDegEq13 : ν.degree = k + b.degree := by rw [hν, map_add, Finsupp.degree_single]
        have hDegEq12 : μ.degree = a + b.degree := by
          conv_lhs => rw [hμ]
          rw [map_add, Finsupp.degree_single]
        refine ⟨?_, e2, ?_⟩
        · rw [e1, hDegEq13, hDegEq12]; omega
        · rw [e1]; omega
      · exact hνμ (by rw [hν, heq, ← hμ])
    · rfl

end BoundsSection

section Bounds

private lemma mem_positive_degree_indices_below_iff {r m : ℕ} (μ : Fin r →₀ ℕ) :
    μ ∈ positiveDegreeIndicesBelow r m ↔ 1 ≤ μ.degree ∧ μ.degree < m := by
  simp only [positiveDegreeIndicesBelow, mem_biUnion, mem_Ico, mem_finsuppAntidiag, subset_univ, and_true,
    Finsupp.degree_eq_sum]
  constructor
  · rintro ⟨k, hk, rfl⟩; exact hk
  · intro h; exact ⟨_, h, rfl⟩

private lemma exponent_order_irrefl {r : ℕ} (i₁ i₂ : Fin r) (μ : Fin r →₀ ℕ) : ¬ RefinedMonomialOrder i₁ i₂ μ μ := by
  unfold RefinedMonomialOrder hasGreaterWeightPair; omega

private lemma not_strict_weight_order_zero_left {r : ℕ} (i₁ i₂ : Fin r) (μ : Fin r →₀ ℕ) : ¬ hasGreaterWeightPair i₁ i₂ 0 μ := by
  unfold hasGreaterWeightPair; simp

private lemma degree_eq_first_of_zero_precedes {r : ℕ} {i₁ i₂ : Fin r} {μ : Fin r →₀ ℕ}
    (h : RefinedMonomialOrder i₁ i₂ 0 μ) : μ.degree = μ i₁ := by
  have hle := Finsupp.le_degree i₁ μ
  unfold RefinedMonomialOrder hasGreaterWeightPair at h; simp at h; omega

private lemma jet_composition_bound_le_exp {m r : ℕ} {ℓ β A : ℝ} (hm : 2 ≤ m) (hℓ : 0 ≤ ℓ) (hβ : 0 ≤ β)
    (hA : ℓ + 3 * β + 3 * m * (r + 3) ≤ A) :
    (m : ℝ) ^ r * Real.exp β * ((1 + (m : ℝ) ^ r * Real.exp β) * (4 * Real.exp (ℓ + A)) ^ m) ^ m ≤
      Real.exp (6 * m ^ 2 * A) := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hPowLeExp : (m : ℝ) ^ r ≤ Real.exp (r * m) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith [Real.add_one_le_exp (m : ℝ)]) r
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have ha : (m : ℝ) ^ r * Real.exp β ≤ Real.exp (r * m + β) := by
    rw [Real.exp_add]; exact mul_le_mul_of_nonneg_right hPowLeExp (Real.exp_pos _).le
  have hOnePlusLeExp : 1 + (m : ℝ) ^ r * Real.exp β ≤ Real.exp (r * m + β + 1) := by
    have h1 : 1 ≤ Real.exp (r * m + β) := Real.one_le_exp (by positivity)
    rw [Real.exp_add (r * m + β) 1]
    nlinarith [mul_le_mul_of_nonneg_left he1 (Real.exp_pos (r * m + β)).le]
  have hY : 4 * Real.exp (ℓ + A) ≤ Real.exp (ℓ + A + 2) := by
    have h4 : (4 : ℝ) ≤ Real.exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [mul_le_mul he1 he1 (by norm_num) (Real.exp_pos 1).le]
    calc 4 * Real.exp (ℓ + A) ≤ Real.exp 2 * Real.exp (ℓ + A) :=
          mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
      _ = Real.exp (ℓ + A + 2) := by rw [← Real.exp_add]; ring_nf
  have hPowLe58 : (4 * Real.exp (ℓ + A)) ^ m ≤ Real.exp (m * (ℓ + A + 2)) := by
    rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (by positivity) hY m
  have hK : (1 + (m : ℝ) ^ r * Real.exp β) * (4 * Real.exp (ℓ + A)) ^ m ≤
      Real.exp (r * m + β + 1 + m * (ℓ + A + 2)) := by
    calc _ ≤ Real.exp (r * m + β + 1) * Real.exp (m * (ℓ + A + 2)) :=
          mul_le_mul hOnePlusLeExp hPowLe58 (by positivity) (Real.exp_pos _).le
      _ = _ := (Real.exp_add _ _).symm
  have hPowLe : ((1 + (m : ℝ) ^ r * Real.exp β) * (4 * Real.exp (ℓ + A)) ^ m) ^ m ≤
      Real.exp (m * (r * m + β + 1 + m * (ℓ + A + 2))) := by
    rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (by positivity) hK m
  have hMulPowLe : (m : ℝ) ^ r * Real.exp β *
      ((1 + (m : ℝ) ^ r * Real.exp β) * (4 * Real.exp (ℓ + A)) ^ m) ^ m ≤
      Real.exp (r * m + β + m * (r * m + β + 1 + m * (ℓ + A + 2))) := by
    calc _ ≤ Real.exp (r * m + β) * Real.exp (m * (r * m + β + 1 + m * (ℓ + A + 2))) :=
          mul_le_mul ha hPowLe (by positivity) (Real.exp_pos _).le
      _ = _ := (Real.exp_add _ _).symm
  refine hMulPowLe.trans (Real.exp_le_exp.2 ?_)
  have hTwoLe23 : (0 : ℝ) ≤ (m : ℝ) ^ 2 := sq_nonneg _
  have hMulLe := mul_le_mul_of_nonneg_left hA hTwoLe23
  have e1 : (r : ℝ) * m ≤ m ^ 3 * r := by nlinarith [mul_nonneg hr0 (by linarith : (0:ℝ) ≤ m - 1)]
  have e2 : (m : ℝ) * (r * m) ≤ m ^ 3 * r := by
    nlinarith [mul_nonneg hr0 (by linarith : (0:ℝ) ≤ m - 1)]
  have hDegEq13 : β ≤ m ^ 2 * β := by nlinarith [mul_nonneg hβ (by nlinarith : (0:ℝ) ≤ (m:ℝ) ^ 2 - 1)]
  have hDegEq12 : (m : ℝ) * β ≤ m ^ 2 * β := by
    nlinarith [mul_nonneg hβ (by nlinarith : (0:ℝ) ≤ (m:ℝ) ^ 2 - m)]
  have hMLeCube : (m : ℝ) ≤ m ^ 3 := by nlinarith
  have hSqLeCube : (m : ℝ) ^ 2 ≤ m ^ 3 := by nlinarith
  nlinarith

private lemma weightedHouse_prod_pow_le {F : Type} [Field F] [NumberField F] {r : ℕ} (ℓ A : ℝ)
    {i₁ i₂ : Fin r} (hNonzero : i₁ ≠ i₂) (μ : Fin r →₀ ℕ) (Γ : Fin r → MvPolynomial (Fin r) F)
    (h1 : weightedHouseSum ℓ (Γ i₁) ≤ 8 * Real.exp (ℓ - A)) (h2 : weightedHouseSum ℓ (Γ i₂) ≤ 8 * Real.exp (ℓ + A))
    (h3 : ∀ i, i ≠ i₂ → weightedHouseSum ℓ (Γ i) ≤ 8 * Real.exp ℓ) :
    weightedHouseSum ℓ (∏ i, Γ i ^ μ i) ≤
      8 ^ μ.degree * Real.exp (ℓ * μ.degree - ((μ i₁ : ℝ) - μ i₂) * A) := by
  classical
  set w : Fin r → ℝ := fun i => if i = i₁ then -A else if i = i₂ then A else 0 with hw
  have hΓ : ∀ i, weightedHouseSum ℓ (Γ i) ≤ 8 * Real.exp (ℓ + w i) := by
    intro i
    by_cases hi1 : i = i₁
    · subst hi1; simpa [hw, sub_eq_add_neg] using h1
    · by_cases hEq55 : i = i₂
      · subst hEq55; simpa [hw, hi1] using h2
      · simpa [hw, hi1, hEq55] using h3 i hEq55
  have hMuExpand : ∀ i, (μ i : ℝ) * (ℓ + w i) = ℓ * μ i + ((if i = i₁ then -((μ i₁ : ℝ) * A) else 0) +
      (if i = i₂ then (μ i₂ : ℝ) * A else 0)) := by
    intro i
    by_cases hi1 : i = i₁
    · subst hi1; simp [hw, hNonzero]; ring
    · by_cases hEq55 : i = i₂
      · subst hEq55; simp [hw, hi1]; ring
      · simp [hw, hi1, hEq55]; ring
  have hsum : ∑ i, (μ i : ℝ) * (ℓ + w i) = ℓ * μ.degree - ((μ i₁ : ℝ) - μ i₂) * A := by
    rw [sum_congr rfl fun i _ => hMuExpand i, sum_add_distrib, sum_add_distrib, ← mul_sum]
    simp only [sum_ite_eq', mem_univ, ite_true, Finsupp.degree_eq_sum, Nat.cast_sum]
    ring
  calc weightedHouseSum ℓ (∏ i, Γ i ^ μ i) ≤ ∏ i, weightedHouseSum ℓ (Γ i ^ μ i) := weighted_norm_prod_le2 _ _ _
    _ ≤ ∏ i, (8 * Real.exp (ℓ + w i)) ^ μ i :=
        prod_le_prod₀ (fun i _ => weighted_norm_nonneg3 _ _) fun i _ =>
          (weighted_norm_pow_le3 _ _ _).trans (pow_le_pow_left₀ (weighted_norm_nonneg3 _ _) (hΓ i) _)
    _ = 8 ^ μ.degree * Real.exp (∑ i, (μ i : ℝ) * (ℓ + w i)) := by
      rw [Real.exp_sum, Finsupp.degree_eq_sum, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
      refine prod_congr rfl fun i _ => ?_
      rw [mul_pow, Real.exp_nat_mul]
    _ = _ := by rw [hsum]

private lemma weighted_norm_taylor_relation_le {F : Type} [Field F] [NumberField F] {r m : ℕ} {s : Fin r → 𝓞 F}
    {i₁ i₂ : Fin r} {β A : ℝ} (N : BoundedTaylorRelations s m i₁ i₂ β A) (ℓ : ℝ) (hℓ : 0 ≤ ℓ) (hA : 0 ≤ A)
    (hLeA3 : β ≤ A) (hm : 1 ≤ m) (i : Fin r) :
    weightedHouseSum ℓ (N.jets i) ≤ (1 + (m : ℝ) ^ r * Real.exp β) * (4 * Real.exp (ℓ + A)) ^ m := by
  set ι := algebraMap (𝓞 F) F
  set y : Fin r → MvPolynomial (Fin r) F := fun j => map ι (X j - C (N.a j) * X i₁) with hy
  have hNEq : N.jets i = y i + aeval y (map ι (N.h i)) := by
    simp only [BoundedTaylorRelations.jets, shearedCoordinate2, map_aeval9, map_add, aeval_X, y, ι]
  set Y := 4 * Real.exp (ℓ + A) with hYDef
  have hOneLeY : 1 ≤ Y := by
    have := Real.one_le_exp (by linarith : 0 ≤ ℓ + A); rw [hYDef]; linarith
  have hX : ∀ j, weightedHouseSum ℓ (X j : MvPolynomial (Fin r) F) ≤ Real.exp ℓ := by
    intro j
    have h := weighted_norm_monomial_le (F := F) ℓ (Finsupp.single j 1) 1
    rw [← X, Finsupp.degree_single, Nat.cast_one, mul_one] at h
    exact h.trans (by have := house_one_le2 (F := F); nlinarith [Real.exp_pos ℓ])
  have ha : ∀ j, house (ι (N.a j)) ≤ 3 * Real.exp A := by
    intro j
    by_cases hj : j = i₂
    · subst hj; exact house_le_of_infinite_place_bounds _ fun w => (N.placeBounds w).2
    · have := N.houseBound4 j hj
      have h2 : Real.exp β ≤ Real.exp A := Real.exp_le_exp.2 hLeA3
      have h3 := Real.exp_pos A
      exact this.trans (by linarith)
  have hSizeLeY : ∀ j, weightedHouseSum ℓ (y j) ≤ Y := by
    intro j
    have e : y j = X j - C (ι (N.a j)) * X i₁ := by simp [y]
    rw [e]
    refine (weighted_norm_sub_le3 _ _ _).trans ?_
    have h1 := (weighted_norm_mul_le3 ℓ (C (ι (N.a j))) (X i₁)).trans
      (mul_le_mul ((weighted_norm_const_le_house _ _).trans (ha j)) (hX i₁) (weighted_norm_nonneg3 _ _) (by positivity))
    have h2 := hX j
    have hExpAdd : Real.exp (ℓ + A) = Real.exp ℓ * Real.exp A := Real.exp_add ℓ A
    have hA1 : 1 ≤ Real.exp A := Real.one_le_exp hA
    rw [hYDef, hExpAdd]
    nlinarith [Real.exp_pos ℓ]
  have hh : weightedHouseSum ℓ (aeval y (map ι (N.h i))) ≤ (m : ℝ) ^ r * Real.exp β * Y ^ m := by
    refine weighted_norm_aeval_le_of_degree_lt ℓ y _ (fun κ hκ => ?_) (fun κ => ?_) hSizeLeY hOneLeY
    · have hκ' := support_map_subset _ _ hκ
      have := le_totalDegree hκ'
      have h2 := (N.hVanishDeg i).2
      have h3 : κ.degree = κ.sum fun _ e => e := Finsupp.degree_apply κ
      omega
    · rw [coeff_map]; exact N.h_le i κ
  rw [hNEq]
  refine (weighted_norm_add_le3 _ _ _).trans ?_
  have hPowLe58 : Y ≤ Y ^ m := by
    calc Y = Y ^ 1 := (pow_one Y).symm
      _ ≤ Y ^ m := pow_le_pow_right₀ hOneLeY hm
  have := hSizeLeY i
  nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ Y) m]

end Bounds

private lemma constantCoeff_aeval_of_zero_constants {R : Type} [CommRing R] {r r' : ℕ}
    {Φ : Fin r' → MvPolynomial (Fin r) R} (hΦ : ∀ i, constantCoeff (Φ i) = 0)
    (f : MvPolynomial (Fin r') R) : constantCoeff (aeval Φ f) = constantCoeff f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p n hp => rw [map_mul, map_mul, map_mul, hp, aeval_X, hΦ n]; simp

theorem dyadic_jet_substitution_of_bounds : boundedTaylorShiftReduction := by
  intro hSR hStep F _ _ r m s i₁ i₂ ℓ β A N Φ γ hNonzero hℓ hβ hA hinv hAuxCond hγ hcov μ hμ M
  classical
  set ι : 𝓞 F →+* F := algebraMap (𝓞 F) F with hι
  set G := shearedCoordinate2 i₁ N.a N.h with hG
  set G' : Fin r → MvPolynomial (Fin r) F := fun i => map ι (G i) with hG'
  set Φ' : Fin r → MvPolynomial (Fin r) F := fun i => map ι (Φ i) with hPhiAux
  have hInvSpec : areTruncatedInverses m Φ' G' := inverse_mod_degree_map ι hinv
  have hPhiConstZero : ∀ i, constantCoeff (Φ' i) = 0 := fun i => (hInvSpec.1 i).1
  have hGConstZero : ∀ i, constantCoeff (G' i) = 0 := fun i => (hInvSpec.1 i).2
  have hIotaInj : Function.Injective ι := RingOfIntegers.coe_injective
  obtain ⟨hμ1, hμm⟩ := (mem_positive_degree_indices_below_iff μ).1 hμ
  have hTwoLe23 : 2 ≤ m := by omega
  have hANonneg : 0 ≤ A := by nlinarith
  have hLeA3 : β ≤ A := by nlinarith
  obtain ⟨Γ, hComparison, hShiftBound, hGammaLower, hCubeLeGamma⟩ := hSR F r m s i₁ i₂ ℓ β A N hNonzero hℓ hβ hA
  have hCoeffCond : ∀ ν : Fin r →₀ ℕ, ν.degree < m → ¬ hasGreaterWeightPair i₁ i₂ ν μ →
      (aeval Φ' (∏ i, Γ i ^ μ i)).coeff ν = if ν = μ then 1 else 0 :=
    fun ν hν hD => hStep F r m i₁ i₂ Φ' G' Γ hNonzero hInvSpec hComparison μ ν hν hD
  have hrel : ∀ i, ∃ P : MvPolynomial (Fin r) ℤ, i ≠ i₁ → congrBelowDegree m (taylorExpansion s P) (G i) := by
    intro i
    by_cases hi : i = i₁
    · exact ⟨0, fun h => absurd hi h⟩
    · obtain ⟨P, hP⟩ := N.rel i hi; exact ⟨P, fun _ => hP⟩
  choose pairConsistencyIndicator hPBound using hrel
  have hGX : G' i₁ = X i₁ := by
    simp only [G', G, jet_substitution_first_eq_X i₁ N.a N.h N.first.1 N.first.2, map_X]
  have hCompInv : ∀ i, congrBelowDegree m (aeval Φ' (G' i)) (X i) := by
    intro i; have := (hInvSpec.2 (X i)).1; rwa [aeval_X] at this
  set pure : Prop := μ.degree = μ i₁ with hpure
  set Q : MvPolynomial (Fin r) ℤ :=
    if pure then 0 else X i₁ ^ μ i₁ * ∏ i ∈ univ.erase i₁, pairConsistencyIndicator i ^ μ i with hQ
  set substPoly := aeval Φ' (map ι (taylorExpansion s Q)) with hLe
  have hPureZero : pure → substPoly = 0 := by
    intro h; simp [substPoly, Q, h, taylorExpansion]
  have hNotPureCoeff : ¬ pure → ∀ ν : Fin r →₀ ℕ, ν.degree < m →
      (ν = μ → substPoly.coeff ν = 1) ∧ (ν ≠ μ → ¬ RefinedMonomialOrder i₁ i₂ ν μ → substPoly.coeff ν = 0) := by
    intro hp ν hν
    set Ψ : MvPolynomial (Fin r) ℤ →+* MvPolynomial (Fin r) F :=
      (aeval Φ').toRingHom.comp ((map ι).comp (aeval fun i => C (s i) + X i).toRingHom) with hΨ
    have hSubstProd : substPoly = Ψ (X i₁) ^ μ i₁ * ∏ i ∈ univ.erase i₁, Ψ (pairConsistencyIndicator i) ^ μ i := by
      rw [hLe, hQ, ite_eq_right hp]
      change Ψ (X i₁ ^ μ i₁ * ∏ i ∈ univ.erase i₁, pairConsistencyIndicator i ^ μ i) = _
      rw [map_mul, map_pow, map_prod]
      simp_rw [map_pow]
    have hPsiXi : congrBelowDegree m (Ψ (X i₁)) (C (ι (s i₁)) + X i₁) := by
      have e : Ψ (X i₁) = C (ι (s i₁)) + aeval Φ' (G' i₁) := by
        rw [hGX]; simp [Ψ]
      rw [e]; exact congr_add (congr_refl m _) (hCompInv i₁)
    have hPsiPow : ∀ i ∈ univ.erase i₁, congrBelowDegree m (Ψ (pairConsistencyIndicator i) ^ μ i) (X i ^ μ i) := by
      intro i hi
      have hi' : i ≠ i₁ := ne_of_mem_erase hi
      refine congr_pow (congr_trans ?_ (hCompInv i)) _
      exact aeval_congr_of_constant_coeff_eq_zero hPhiConstZero (congr_map ι (hPBound i hi'))
    have hSubstApprox : congrBelowDegree m substPoly ((C (ι (s i₁)) + X i₁) ^ μ i₁ * ∏ i ∈ univ.erase i₁, X i ^ μ i) := by
      rw [hSubstProd]; exact congr_mul (congr_pow hPsiXi _) (congr_prod _ hPsiPow)
    obtain ⟨h1, h2⟩ := shifted_monomial_coeff_triangular i₁ i₂ hNonzero (ι (s i₁)) μ ν
    exact ⟨fun e => (hSubstApprox ν hν).trans (h1 e), fun e hE => (hSubstApprox ν hν).trans (h2 e hE)⟩
  set lead : 𝓞 F := if pure then γ else 1 with hlead
  set W : MvPolynomial (Fin r) F := C (ι ((M : 𝓞 F) * lead)) * ∏ i, Γ i ^ μ i with hW
  set substW := aeval Φ' W with hCoeff4
  have hCoeffCond2 : ∀ ν : Fin r →₀ ℕ, ν.degree < m → ¬ hasGreaterWeightPair i₁ i₂ ν μ →
      substW.coeff ν = if ν = μ then ι ((M : 𝓞 F) * lead) else 0 := by
    intro ν hν hD
    rw [hCoeff4, hW, map_mul, aeval_C, algebraMap_eq, coeff_C_mul, hCoeffCond ν hν hD]
    split_ifs <;> simp
  choose coeffShift hzr using fun ν : Fin r →₀ ℕ =>
    exists_integral_multiple_house_bound γ hAuxCond (substW.coeff ν - (M : F) * substPoly.coeff ν)
  set S := (positiveDegreeIndicesBelow r m).filter fun ν => RefinedMonomialOrder i₁ i₂ ν μ with hS
  have hMuNotMem : μ ∉ S := fun h => exponent_order_irrefl i₁ i₂ μ (mem_filter.1 h).2
  obtain ⟨z, hz⟩ : ∃ z : MvPolynomial (Fin r) (𝓞 F),
      z = ∑ ν ∈ S, monomial ν (coeffShift ν) + (if pure then monomial μ (M : 𝓞 F) else 0) := ⟨_, rfl⟩
  have hZCoeffS : ∀ ν ∈ S, z.coeff ν = coeffShift ν := by
    intro ν hν
    have hne' : μ ≠ ν := fun h => hMuNotMem (h ▸ hν)
    rw [hz, coeff_add', coeff_sum]
    split_ifs <;> simp [coeff_monomial, hν, hne']
  have hZCoeffMu : z.coeff μ = if pure then (M : 𝓞 F) else 0 := by
    rw [hz, coeff_add', coeff_sum]
    split_ifs <;> simp [coeff_monomial, hMuNotMem]
  have hZCoeffZero : ∀ ν, ν ∉ S → ν ≠ μ → z.coeff ν = 0 := by
    intro ν hν hne'
    rw [hz, coeff_add', coeff_sum]
    split_ifs <;> simp [coeff_monomial, hν, Ne.symm hne']
  obtain ⟨P', hP'⟩ := hγ (aeval G z)
  set P : MvPolynomial (Fin r) ℤ := C M * Q + P' with hP
  set T := map ι (taylorExpansion s P) with hT
  have hTEq : T = C (M : F) * map ι (taylorExpansion s Q) + map ι (taylorExpansion s P') := by
    simp [T, P, taylorExpansion]
  have hCoeffT : ∀ ν : Fin r →₀ ℕ, ν.degree < m →
      (aeval Φ' T).coeff ν = (M : F) * substPoly.coeff ν + ι γ * ι (z.coeff ν) := by
    have h1 : congrBelowDegree m (map ι (taylorExpansion s P')) (C (ι γ) * aeval G' (map ι z)) := by
      have := congr_map ι hP'
      rwa [map_mul, map_C, map_aeval9] at this
    have h2 : congrBelowDegree m (aeval Φ' (map ι (taylorExpansion s P'))) (C (ι γ) * map ι z) := by
      refine congr_trans (aeval_congr_of_constant_coeff_eq_zero hPhiConstZero h1) ?_
      rw [map_mul, aeval_C, algebraMap_eq]
      exact congr_mul (congr_refl m _) (hInvSpec.2 _).1
    intro ν hν
    rw [hTEq, map_add, map_mul, aeval_C, algebraMap_eq, coeff_add', coeff_C_mul, h2 ν hν,
      coeff_C_mul, coeff_map]
  obtain ⟨e, he⟩ : ∃ e : (Fin r →₀ ℕ) → F,
      e = fun ν => ι γ * ι (coeffShift ν) + (M : F) * substPoly.coeff ν - substW.coeff ν := ⟨_, rfl⟩
  have hHouseLe : ∀ ν, house (e ν) ≤ Real.exp β := by
    intro ν
    have h : e ν = -((substW.coeff ν - (M : F) * substPoly.coeff ν) - (γ : F) * (coeffShift ν : F)) := by
      rw [he]; ring
    rw [h, house_neg4]; exact (hzr ν).trans hcov
  obtain ⟨E, hE⟩ : ∃ E : MvPolynomial (Fin r) F, E = ∑ ν ∈ S, monomial ν (e ν) := ⟨_, rfl⟩
  have hECoeff : ∀ κ, E.coeff κ = if κ ∈ S then e κ else 0 := by
    intro κ; rw [hE]; simp [coeff_monomial]
  have hNotRel : ∀ κ : Fin r →₀ ℕ, κ.degree < m → κ ∉ S → ¬ hasGreaterWeightPair i₁ i₂ κ μ := by
    intro κ hκ hS' hD
    by_cases h0 : κ.degree = 0
    · rw [(Finsupp.degree_eq_zero_iff κ).1 h0] at hD; exact not_strict_weight_order_zero_left i₁ i₂ μ hD
    · exact hS' (mem_filter.2 ⟨(mem_positive_degree_indices_below_iff κ).2 ⟨by omega, hκ⟩, Or.inl hD⟩)
  have hNotPureRel : ∀ κ : Fin r →₀ ℕ, κ.degree < m → κ ∉ S → ¬ pure → ¬ RefinedMonomialOrder i₁ i₂ κ μ := by
    intro κ hκ hS' hp hNotMem44
    by_cases h0 : κ.degree = 0
    · rw [(Finsupp.degree_eq_zero_iff κ).1 h0] at hNotMem44; exact hp (degree_eq_first_of_zero_precedes hNotMem44)
    · exact hS' (mem_filter.2 ⟨(mem_positive_degree_indices_below_iff κ).2 ⟨by omega, hκ⟩, hNotMem44⟩)
  have hSubstCoeffZero : ∀ κ : Fin r →₀ ℕ, κ.degree < m → κ ∉ S → κ ≠ μ → substPoly.coeff κ = 0 := by
    intro κ hκ hS' hne'
    by_cases hp : pure
    · rw [hPureZero hp, coeff_zero2]
    · exact (hNotPureCoeff hp κ hκ).2 hne' (hNotPureRel κ hκ hS' hp)
  have hJ2 : congrBelowDegree m (aeval Φ' T) (substW + E) := by
    intro κ hκ
    rw [hCoeffT κ hκ, coeff_add', hECoeff]
    by_cases hMemS7 : κ ∈ S
    · rw [ite_eq_left hMemS7, hZCoeffS κ hMemS7, he]; ring
    · rw [ite_eq_right hMemS7, add_zero, hCoeffCond2 κ hκ (hNotRel κ hκ hMemS7)]
      by_cases hEq56 : κ = μ
      · rw [ite_eq_left hEq56, hEq56, hZCoeffMu]
        by_cases hp : pure
        · rw [hPureZero hp, coeff_zero2]; simp [lead, hp]; ring
        · rw [(hNotPureCoeff hp μ hμm).1 rfl]; simp [lead, hp]
      · rw [ite_eq_right hEq56, hSubstCoeffZero κ hκ hMemS7 hEq56, hZCoeffZero κ hMemS7 hEq56]; simp
  have hTApprox : congrBelowDegree m T (W + aeval G' E) := by
    have h1 : congrBelowDegree m T (aeval G' (aeval Φ' T)) := congr_symm (hInvSpec.2 T).2
    have h2 : congrBelowDegree m (aeval G' (aeval Φ' T)) (aeval G' (substW + E)) := aeval_congr_of_constant_coeff_eq_zero hGConstZero hJ2
    have h3 : congrBelowDegree m (aeval G' (substW + E)) (W + aeval G' E) := by
      rw [map_add]; exact congr_add (hInvSpec.2 W).2 (congr_refl m _)
    exact congr_trans h1 (congr_trans h2 h3)
  have hCoeffIota : ∀ ν, ι ((aeval Φ (taylorExpansion s P)).coeff ν) = (aeval Φ' T).coeff ν := by
    intro ν; rw [← coeff_map, map_aeval9]
  have hZeroDegLt : (0 : Fin r →₀ ℕ).degree < m := by rw [map_zero]; omega
  have hZeroNotMem : (0 : Fin r →₀ ℕ) ∉ S := fun h => by
    have := (mem_positive_degree_indices_below_iff _).1 (mem_filter.1 h).1; rw [map_zero] at this; omega
  have hZeroNeMu : (0 : Fin r →₀ ℕ) ≠ μ := fun h => by rw [← h, map_zero] at hμ1; omega
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  ·
    rw [evaluationIdeal, RingHom.mem_ker]
    apply hIotaInj
    rw [map_zero]
    have h : ι (aeval s P) = (aeval Φ' T).coeff 0 := by
      rw [← constant_coeff_subst_taylor_hom, ← constantCoeff_map, ← hT, ← constantCoeff_aeval_of_zero_constants hPhiConstZero,
        constantCoeff_eq]
    rw [h, hCoeffT 0 hZeroDegLt, hSubstCoeffZero 0 hZeroDegLt hZeroNotMem hZeroNeMu, hZCoeffZero 0 hZeroNotMem hZeroNeMu]
    simp
  ·
    apply hIotaInj
    rw [hCoeffIota, hCoeffT μ hμm, hZCoeffMu]
    by_cases hp : pure
    · rw [hPureZero hp, coeff_zero2, ite_eq_left hp, hlead, ite_eq_left hp, map_mul, map_intCast]
      ring
    · rw [(hNotPureCoeff hp μ hμm).1 rfl, ite_eq_right hp, hlead, ite_eq_right hp]
      simp
  ·
    intro ν hν hne' hNotMem44
    have hNuNotMem : ν ∉ S := fun h => hNotMem44 (mem_filter.1 h).2
    have hNuProp := ((mem_positive_degree_indices_below_iff ν).1 hν).2
    apply hIotaInj
    rw [hCoeffIota, hCoeffT ν hNuProp, hSubstCoeffZero ν hNuProp hNuNotMem hne', hZCoeffZero ν hNuNotMem hne']
    simp
  ·
    intro κ hκ
    have hc : (((taylorExpansion s P).coeff κ : 𝓞 F) : F) = W.coeff κ + (aeval G' E).coeff κ := by
      rw [← coeff_add', ← hTApprox κ hκ, hT, coeff_map]
    have hK1 : 1 ≤ (1 + (m : ℝ) ^ r * Real.exp β) * (4 * Real.exp (ℓ + A)) ^ m := by
      have h1 : 1 ≤ 1 + (m : ℝ) ^ r * Real.exp β := by
        have := Real.exp_pos β; have := pow_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m) r; nlinarith
      have h2 : 1 ≤ (4 * Real.exp (ℓ + A)) ^ m := by
        apply one_le_pow₀
        have := Real.one_le_exp (by linarith : 0 ≤ ℓ + A); linarith
      nlinarith
    have hSizeLeExp : weightedHouseSum ℓ (aeval G' E) ≤ Real.exp (6 * m ^ 2 * A) := by
      refine (weighted_norm_aeval_le_of_degree_lt ℓ G' E (fun ν hν => ?_) (fun ν => ?_)
        (fun i => weighted_norm_taylor_relation_le N ℓ hℓ hANonneg hLeA3 (by omega) i) hK1).trans
        (jet_composition_bound_le_exp hTwoLe23 hℓ hβ hA)
      · have hν' := mem_support_iff.1 hν
        rw [hECoeff] at hν'
        split_ifs at hν' with hNuNotMem
        · exact ((mem_positive_degree_indices_below_iff ν).1 (mem_filter.1 hNuNotMem).1).2
        · exact absurd rfl hν'
      · rw [hECoeff]; split_ifs
        · exact hHouseLe ν
        · rw [house_zero]; exact (Real.exp_pos β).le
    have hHouseLead : house (ι ((M : 𝓞 F) * lead)) ≤
        |(M : ℝ)| * (if μ.degree = μ i₁ then house (γ : F) else 1) := by
      rw [map_mul, map_intCast]
      refine (house_mul_le _ _).trans (mul_le_mul (house_intCast_le M) ?_ (house_nonneg _)
        (abs_nonneg _))
      rw [hlead]
      split_ifs
      · exact le_rfl
      · rw [map_one]; exact house_one_le2
    have hGammaBound := weightedHouse_prod_pow_le ℓ A hNonzero μ Γ hShiftBound hGammaLower hCubeLeGamma
    have hEightPowLe : (8 : ℝ) ^ μ.degree ≤ 8 ^ m := pow_le_pow_right₀ (by norm_num) hμm.le
    have hSizeW : weightedHouseSum ℓ W ≤ |(M : ℝ)| * ((if μ.degree = μ i₁ then house (γ : F) else 1) *
        8 ^ m * Real.exp (ℓ * μ.degree - ((μ i₁ : ℝ) - μ i₂) * A)) := by
      rw [hW]
      refine (weighted_norm_mul_le3 _ _ _).trans ?_
      have hIteNonneg : 0 ≤ (if μ.degree = μ i₁ then house (γ : F) else 1) := by
        split_ifs
        · exact house_nonneg _
        · exact zero_le_one
      calc weightedHouseSum ℓ (C (ι ((M : 𝓞 F) * lead))) * weightedHouseSum ℓ (∏ i, Γ i ^ μ i)
          ≤ (|(M : ℝ)| * (if μ.degree = μ i₁ then house (γ : F) else 1)) *
            (8 ^ m * Real.exp (ℓ * μ.degree - ((μ i₁ : ℝ) - μ i₂) * A)) := by
            refine mul_le_mul ((weighted_norm_const_le_house _ _).trans hHouseLead) (hGammaBound.trans ?_)
              (weighted_norm_nonneg3 _ _) (by positivity)
            exact mul_le_mul_of_nonneg_right hEightPowLe (Real.exp_pos _).le
        _ = _ := by ring
    rw [hc]
    calc house (W.coeff κ + (aeval G' E).coeff κ) * Real.exp (ℓ * κ.degree)
        ≤ (house (W.coeff κ) + house ((aeval G' E).coeff κ)) * Real.exp (ℓ * κ.degree) :=
          mul_le_mul_of_nonneg_right (house_add_le _ _) (Real.exp_pos _).le
      _ = house (W.coeff κ) * Real.exp (ℓ * κ.degree) +
          house ((aeval G' E).coeff κ) * Real.exp (ℓ * κ.degree) := by ring
      _ ≤ weightedHouseSum ℓ W + weightedHouseSum ℓ (aeval G' E) :=
          add_le_add (house_coeff_mul_exp_le_weighted_norm _ _ _) (house_coeff_mul_exp_le_weighted_norm _ _ _)
      _ ≤ _ := add_le_add hSizeW hSizeLeExp

theorem dyadic_jet_substitution_assembly : boundedTaylorShiftReduction := dyadic_jet_substitution_of_bounds

end ArithmeticCore.NumberFields
