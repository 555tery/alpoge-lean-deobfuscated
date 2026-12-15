/- Reading edition
Develops the integer log height max(1,|a|) with negation and additive bounds, analyses
homogenization of integer polynomials by a pivot variable, and proves the homogenized
relation polynomials have bounded height and vanish at the rescaled point.
-/

import P.Arithmetic.E.ExtendedSetupSpecifications

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.PositivelyHomogeneous
open AuxiliaryTheory MvPolynomial

section Height

theorem integerLogHeight_nonneg (a : ℤ) : 0 ≤ integerLogHeight a := Real.log_nonneg (le_max_left _ _)

theorem integer_log_height_eq_zero_of_abs_le_one2 {a : ℤ} (h : |(a : ℝ)| ≤ 1) : integerLogHeight a = 0 := by
  unfold integerLogHeight
  rw [max_eq_left h, Real.log_one]

theorem integerLogHeight_neg (a : ℤ) : integerLogHeight (-a) = integerLogHeight a := by
  unfold integerLogHeight
  rw [Int.cast_neg, abs_neg]

theorem integer_log_height_add_le (a b : ℤ) : integerLogHeight (a + b) ≤ integerLogHeight a + integerLogHeight b + Real.log 2 := by
  unfold integerLogHeight
  have ha : (1 : ℝ) ≤ max 1 |(a : ℝ)| := le_max_left _ _
  have hb : (1 : ℝ) ≤ max 1 |(b : ℝ)| := le_max_left _ _
  have ha' : |(a : ℝ)| ≤ max 1 |(a : ℝ)| := le_max_right _ _
  have hb' : |(b : ℝ)| ≤ max 1 |(b : ℝ)| := le_max_right _ _
  have key : max 1 |((a + b : ℤ) : ℝ)| ≤ max 1 |(a : ℝ)| * max 1 |(b : ℝ)| * 2 := by
    rw [Int.cast_add]
    refine max_le (by nlinarith) ?_
    calc |(a : ℝ) + b| ≤ |(a : ℝ)| + |(b : ℝ)| := abs_add_le _ _
      _ ≤ _ := by nlinarith
  have hpa : (0 : ℝ) < max 1 |(a : ℝ)| := lt_of_lt_of_le one_pos ha
  have hpb : (0 : ℝ) < max 1 |(b : ℝ)| := lt_of_lt_of_le one_pos hb
  calc Real.log (max 1 |((a + b : ℤ) : ℝ)|) ≤ Real.log (max 1 |(a : ℝ)| * max 1 |(b : ℝ)| * 2) :=
        Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) key
    _ = _ := by
        rw [Real.log_mul (mul_pos hpa hpb).ne' (by norm_num), Real.log_mul hpa.ne' hpb.ne']

theorem integer_log_height_sub_le (a b : ℤ) : integerLogHeight (a - b) ≤ integerLogHeight a + integerLogHeight b + Real.log 2 := by
  rw [sub_eq_add_neg, ← integerLogHeight_neg b]
  exact integer_log_height_add_le a (-b)

theorem integer_log_height_coeff_X_mul_X {σ : Type} (i j : σ) (m : σ →₀ ℕ) : integerLogHeight ((X i * X j : MvPolynomial σ ℤ).coeff m) = 0 := by
  classical
  apply integer_log_height_eq_zero_of_abs_le_one2
  rw [coeff_mul_X', coeff_X']
  split_ifs <;> simp

theorem integer_log_height_coeff_one {σ : Type} (m : σ →₀ ℕ) : integerLogHeight ((1 : MvPolynomial σ ℤ).coeff m) = 0 := by
  classical
  apply integer_log_height_eq_zero_of_abs_le_one2
  rw [coeff_one]
  split_ifs <;> simp

theorem integer_log_height_coeff_sub_X_mul_X_le {σ : Type} (F : MvPolynomial σ ℤ) (i j : σ) (m : σ →₀ ℕ) :
    integerLogHeight ((F - X i * X j).coeff m) ≤ integerLogHeight (F.coeff m) + Real.log 2 := by
  rw [coeff_sub]
  have h := integer_log_height_sub_le (F.coeff m) ((X i * X j : MvPolynomial σ ℤ).coeff m)
  rw [integer_log_height_coeff_X_mul_X] at h
  linarith

theorem log_height_coeff_sum_products_sub_one_le {σ : Type} (a b c d : σ) (m : σ →₀ ℕ) :
    integerLogHeight ((X a * X b + X c * X d - 1 : MvPolynomial σ ℤ).coeff m) ≤ 2 * Real.log 2 := by
  rw [coeff_sub, MvPolynomial.coeff_add]
  have h1 := integer_log_height_sub_le ((X a * X b : MvPolynomial σ ℤ).coeff m + (X c * X d : MvPolynomial σ ℤ).coeff m)
    ((1 : MvPolynomial σ ℤ).coeff m)
  have h2 := integer_log_height_add_le ((X a * X b : MvPolynomial σ ℤ).coeff m) ((X c * X d : MvPolynomial σ ℤ).coeff m)
  rw [integer_log_height_coeff_X_mul_X, integer_log_height_coeff_X_mul_X] at h2
  rw [integer_log_height_coeff_one] at h1
  linarith

theorem total_degree_X_mul_X_le_two {σ : Type} (i j : σ) : (X i * X j : MvPolynomial σ ℤ).totalDegree ≤ 2 :=
  (totalDegree_mul _ _).trans (by rw [totalDegree_X, totalDegree_X])

end Height

section Hom
variable {ι φ : Type} {s : ℕ}

theorem hom_eq_sum_monomials (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι ℤ) :
    hom (φ := φ) (s := s) w E U = ∑ a ∈ U.support,
      rename Sum.inl (monomial a (U.coeff a)) * X (pairGradingTwist : ExtendedIndex2 ι φ s) ^ (E - Finsupp.weight w a) := by
  unfold hom
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [rename_monomial, X_pow_eq_monomial, monomial_mul, mul_one]

theorem hom_exponent_injective (w : ι → ℕ) (E : ℕ) {a b : ι →₀ ℕ}
    (h : Finsupp.mapDomain Sum.inl a + Finsupp.single (pairGradingTwist : ExtendedIndex2 ι φ s) (E - Finsupp.weight w a) =
      Finsupp.mapDomain Sum.inl b + Finsupp.single (pairGradingTwist : ExtendedIndex2 ι φ s) (E - Finsupp.weight w b)) : a = b := by
  ext i
  have := congrArg (fun m => m (Sum.inl i)) h
  simpa [Finsupp.mapDomain_apply, Sum.inl_injective, pairGradingTwist, Finsupp.single_apply] using this

theorem hom_coeff_eq_zero_or_coeff (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι ℤ) (m : ExtendedIndex2 ι φ s →₀ ℕ) :
    (hom (φ := φ) (s := s) w E U).coeff m = 0 ∨ ∃ a, (hom (φ := φ) (s := s) w E U).coeff m = U.coeff a := by
  classical
  unfold hom
  rw [coeff_sum]
  simp only [coeff_monomial]
  by_cases hm : ∃ a ∈ U.support,
      Finsupp.mapDomain Sum.inl a + Finsupp.single (pairGradingTwist : ExtendedIndex2 ι φ s) (E - Finsupp.weight w a) = m
  · obtain ⟨a, ha, rfl⟩ := hm
    refine Or.inr ⟨a, ?_⟩
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hba
      rw [if_neg]
      intro h
      exact hba (hom_exponent_injective w E h)
    · intro h
      exact absurd ha h
  · refine Or.inl (Finset.sum_eq_zero fun a ha => ?_)
    rw [if_neg]
    intro h
    exact hm ⟨a, ha, h⟩

theorem hom_coeff_logHeight_le {Q : ℕ} {J : ℝ} (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι ℤ) (hIndexJ : 0 ≤ J)
    (hU : ∀ a, (Q : ℝ) * integerLogHeight (U.coeff a) ≤ J) (m : ExtendedIndex2 ι φ s →₀ ℕ) :
    (Q : ℝ) * integerLogHeight ((hom (φ := φ) (s := s) w E U).coeff m) ≤ J := by
  rcases hom_coeff_eq_zero_or_coeff w E U m with h | ⟨a, h⟩
  · rw [h, integer_log_height_eq_zero_of_abs_le_one2 (by simp), mul_zero]
    exact hIndexJ
  · rw [h]
    exact hU a

theorem hom_totalDegree_le {d : ℕ} (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι ℤ) (hU : U.totalDegree ≤ d) :
    (hom (φ := φ) (s := s) w E U).totalDegree ≤ d + E := by
  rw [hom_eq_sum_monomials]
  refine (totalDegree_finset_sum _ _).trans (Finset.sup_le fun a ha => ?_)
  refine (totalDegree_mul _ _).trans (add_le_add ?_ ?_)
  · refine (totalDegree_rename_le _ _).trans ?_
    rw [totalDegree_monomial _ (mem_support_iff.mp ha)]
    exact (le_totalDegree ha).trans hU
  · rw [totalDegree_X_pow]
    exact Nat.sub_le _ _

theorem weight_le_mul_sum_of_forall_le {B : ℕ} (w : ι → ℕ) (hw : ∀ i, w i ≤ B) (a : ι →₀ ℕ) :
    Finsupp.weight w a ≤ B * a.sum (fun _ e => e) := by
  rw [Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [smul_eq_mul, mul_comm]
  exact Nat.mul_le_mul (hw i) le_rfl

theorem weight_le_weightedDegree_of_mem (w : ι → ℕ) (U : MvPolynomial ι ℤ) {a : ι →₀ ℕ} (ha : a ∈ U.support) :
    Finsupp.weight w a ≤ weightedDegree2 w U :=
  Finset.le_sup (f := fun a => Finsupp.weight w a) ha

theorem weightedDegree_le_mul_totalDegree {B d : ℕ} (w : ι → ℕ) (hw : ∀ i, w i ≤ B) (U : MvPolynomial ι ℤ) (hU : U.totalDegree ≤ d) :
    weightedDegree2 w U ≤ B * d := by
  unfold weightedDegree2
  refine Finset.sup_le fun a ha => (weight_le_mul_sum_of_forall_le w hw a).trans ?_
  exact Nat.mul_le_mul le_rfl ((le_totalDegree ha).trans hU)

theorem aeval_monomial_mul_pow_weight {R : Type} [CommRing R] (x : ι → R) (T : R) (w : ι → ℕ) (a : ι →₀ ℕ) (c : ℤ) :
    aeval (fun i => x i * T ^ w i) (monomial a c) = aeval x (monomial a c) * T ^ Finsupp.weight w a := by
  rw [aeval_monomial, aeval_monomial, Finsupp.prod, Finsupp.prod, Finsupp.weight_apply, Finsupp.sum]
  simp only [mul_pow, Finset.prod_mul_distrib, ← pow_mul, smul_eq_mul]
  rw [Finset.prod_pow_eq_pow_sum]
  have hs : ∑ i ∈ a.support, w i * a i = ∑ i ∈ a.support, a i * w i :=
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [hs]
  ring

theorem aeval_hom_of_scaled_point {R : Type} [CommRing R] (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι ℤ) (x : ExtendedIndex2 ι φ s → R)
    (y : ι → R) (hx : ∀ i, x (Sum.inl i) = y i * x pairGradingTwist ^ w i) (hE : ∀ a ∈ U.support, Finsupp.weight w a ≤ E) :
    aeval x (hom (φ := φ) (s := s) w E U) = x pairGradingTwist ^ E * aeval y U := by
  have hxl : x ∘ Sum.inl = fun i => y i * x pairGradingTwist ^ w i := funext hx
  conv_rhs => rw [U.as_sum]
  rw [hom_eq_sum_monomials, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [map_mul, map_pow, aeval_X, aeval_rename, hxl, aeval_monomial_mul_pow_weight, mul_assoc, ← pow_add,
    Nat.add_sub_cancel' (hE a ha), mul_comm]

end Hom

theorem aeval_rat_cast_eq_cast_eval {ι : Type} (z : ι → ℤ) (U : MvPolynomial ι ℤ) :
    aeval (fun i => (z i : ℚ)) U = ((eval z U : ℤ) : ℚ) := by
  induction U using MvPolynomial.induction_on
  · simp
  · simp [*]
  · simp [*]

section BoundLemmas

theorem coord_weight_le_of_le_quarter {ι : Type} (n k : ℕ) (τ : ι → ℝ) (hτ : ∀ l, τ l ≤ 1 / 4) (l : ι) :
    ackermannBound2 n k τ l ≤ (n + 1) * k ^ 2 := by
  unfold ackermannBound2
  rw [Nat.ceil_le]
  unfold stageCount
  push_cast
  have h := hτ l
  have h0 : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by positivity
  nlinarith

theorem k_add_cube_le_degreeConst {n k : ℕ} (hk : 1 ≤ k) (hnk : n ≤ k) : k + (n + 1) * k ^ 2 * k ≤ hSecondCoord k := by
  unfold hSecondCoord
  have h1 : k ≤ k ^ 8 := by
    calc k = k ^ 1 := (pow_one k).symm
      _ ≤ k ^ 8 := Nat.pow_le_pow_right hk (by norm_num)
  have h4 : k ^ 4 ≤ k ^ 8 := Nat.pow_le_pow_right hk (by norm_num)
  have h3 : (n + 1) * k ^ 2 * k ≤ 2 * k ^ 4 := by
    calc (n + 1) * k ^ 2 * k ≤ (2 * k) * k ^ 2 * k := by gcongr; omega
      _ = 2 * k ^ 4 := by ring
  linarith

theorem two_le_degreeConst {k : ℕ} (hk : 1 ≤ k) : 2 ≤ hSecondCoord k := by
  unfold hSecondCoord
  have : 1 ≤ k ^ 8 := Nat.one_le_pow _ _ hk
  linarith

end BoundLemmas

section Values

theorem scaled_unit_cancel_identity (q a b E : ℕ) (hq : (q : ℚ) ≠ 0) (intCoeff3 : ℤ) :
    (((1 : ℤ) : ℚ) / (q : ℚ) ^ a) ^ E * (intCoeff3 : ℚ) -
      (intCoeff3 : ℚ) / (q : ℚ) ^ b * ((((q : ℤ) ^ b : ℤ) : ℚ) / (q : ℚ) ^ (a * E)) = 0 := by
  have hb : (q : ℚ) ^ b ≠ 0 := pow_ne_zero _ hq
  rw [Int.cast_one, Int.cast_pow, Int.cast_natCast, div_mul_div_comm, mul_comm (intCoeff3 : ℚ) ((q : ℚ) ^ b),
    mul_div_mul_left _ _ hb, div_pow, one_pow, ← pow_mul]
  ring

theorem div_mod_scaled_identity (q a b : ℕ) (hq : (q : ℚ) ≠ 0) (intCoeff3 : ℤ) (hu : intCoeff3 ≠ 0) :
    ((((q : ℤ) ^ a * (q : ℤ) ^ (b + 1)) % intCoeff3 : ℤ) : ℚ) / (q : ℚ) ^ (b + 1) * (((1 : ℤ) : ℚ) / (q : ℚ) ^ a) +
      (((((q : ℤ) ^ a * (q : ℤ) ^ (b + 1)) - ((q : ℤ) ^ a * (q : ℤ) ^ (b + 1)) % intCoeff3) / intCoeff3 : ℤ) : ℚ) /
        (q : ℚ) ^ (a + 1) * ((intCoeff3 : ℚ) / (q : ℚ) ^ b) - 1 = 0 := by
  generalize hA : (q : ℤ) ^ a * (q : ℤ) ^ (b + 1) = A
  have hAEqQPowMul : (A : ℚ) = (q : ℚ) ^ a * (q : ℚ) ^ (b + 1) := by
    rw [← hA]
    push_cast
    ring
  rw [Int.emod_def, sub_sub_cancel, Int.mul_ediv_cancel_left _ hu]
  generalize A / intCoeff3 = B
  push_cast
  rw [hAEqQPowMul]
  field_simp
  try ring

end Values

section Main
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ]

theorem relationPolys_polynomial_bound {n s k count6 Q' : ℕ} {J : ℝ} {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ}
    {u : ℕ → φ → MvPolynomial ι ℤ} {g : ℕ → φ → ℕ} {τ : ι → ℝ} {γ : ℕ → ℝ}
    (hk : 1 ≤ k) (hnk : n ≤ k) (hQLeJ2 : (Q' : ℝ) ≤ J) (hQ : Q' ≤ count6)
    (hC : ConstantTuple2.arithmeticHypotheses s k count6 J z ρ u g τ γ) (i : RelationIndex κ φ s) :
    SmallHeight (hSecondCoord k) Q' (weightDenominator k * J) (relationPolys n k τ ρ u i) := by
  have hQNonneg : (0 : ℝ) ≤ Q' := Nat.cast_nonneg _
  have hJNonneg : 0 ≤ J := hQNonneg.trans hQLeJ2
  have hLogTwoLeOne : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hLogTwoNonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hThreeJ : 3 * J ≤ (weightDenominator k : ℝ) * J := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    unfold weightDenominator
    push_cast
    nlinarith
  have hQLogTwoLeJ : (Q' : ℝ) * Real.log 2 ≤ J := (mul_le_mul_of_nonneg_left hLogTwoLeOne hQNonneg).trans (by linarith)
  have hTBound : ∀ l, ackermannBound2 n k τ l ≤ (n + 1) * k ^ 2 := coord_weight_le_of_le_quarter n k τ (fun l => (hC.1 l).2)
  have hNK := k_add_cube_le_degreeConst hk hnk
  have h2 := two_le_degreeConst hk
  have hCoeffBound : ∀ P : MvPolynomial ι ℤ, SmallHeight k count6 J P → ∀ a, (Q' : ℝ) * integerLogHeight (P.coeff a) ≤ J := fun P hP a =>
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hQ) (integerLogHeight_nonneg _)).trans (hP.2 a)
  have hhom : ∀ P : MvPolynomial ι ℤ, SmallHeight k count6 J P →
      (hom (φ := φ) (s := s) (ackermannBound2 n k τ) (weightedDegree2 (ackermannBound2 n k τ) P) P).totalDegree ≤ hSecondCoord k ∧
      ∀ m, (Q' : ℝ) * integerLogHeight ((hom (φ := φ) (s := s) (ackermannBound2 n k τ) (weightedDegree2 (ackermannBound2 n k τ) P) P).coeff m) ≤ J :=
    fun P hP => ⟨(hom_totalDegree_le _ _ _ hP.1).trans ((Nat.add_le_add_left (weightedDegree_le_mul_totalDegree _ hTBound _ hP.1) k).trans hNK),
      hom_coeff_logHeight_le _ _ _ hJNonneg (hCoeffBound P hP)⟩
  rcases i with i | ⟨⟨j, f⟩, a⟩
  · obtain ⟨hd, hc⟩ := hhom _ (hC.2.1 i).1
    exact ⟨hd, fun m => (hc m).trans (by linarith)⟩
  · obtain ⟨hd, hc⟩ := hhom _ ((hC.2.2 j j.isLt).1 f).1
    fin_cases a
    · show SmallHeight (hSecondCoord k) Q' (weightDenominator k * J)
        (hom (ackermannBound2 n k τ) (weightedDegree2 (ackermannBound2 n k τ) (u j f)) (u j f) - X (hQBound8 j f 0) * X (hQBound8 j f 1))
      refine ⟨(totalDegree_sub _ _).trans (max_le hd ((total_degree_X_mul_X_le_two _ _).trans h2)), fun m => ?_⟩
      have h1 := mul_le_mul_of_nonneg_left (integer_log_height_coeff_sub_X_mul_X_le
        (hom (φ := φ) (s := s) (ackermannBound2 n k τ) (weightedDegree2 (ackermannBound2 n k τ) (u j f)) (u j f)) (hQBound8 j f 0) (hQBound8 j f 1) m) hQNonneg
      have h4 := hc m
      nlinarith
    · show SmallHeight (hSecondCoord k) Q' (weightDenominator k * J) (X (hQBound8 j f 2) * X pairGradingTwist + X (hQBound8 j f 3) * X (hQBound8 j f 0) - 1)
      refine ⟨(totalDegree_sub _ _).trans (max_le ((totalDegree_add _ _).trans
        (max_le ((total_degree_X_mul_X_le_two _ _).trans h2) ((total_degree_X_mul_X_le_two _ _).trans h2))) ?_), fun m => ?_⟩
      · rw [totalDegree_one]
        exact Nat.zero_le _
      · have h1 := mul_le_mul_of_nonneg_left (log_height_coeff_sum_products_sub_one_le
          (hQBound8 j f 2 : ExtendedIndex2 ι φ s) pairGradingTwist (hQBound8 j f 3) (hQBound8 j f 0) m) hQNonneg
        nlinarith

theorem aeval_relationPolys_eq_zero {n s k count6 : ℕ} {J : ℝ} {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ}
    {u : ℕ → φ → MvPolynomial ι ℤ} {g : ℕ → φ → ℕ} {τ : ι → ℝ} {γ : ℕ → ℝ} (q : ℕ) (hq : q.Prime)
    (hC : ConstantTuple2.arithmeticHypotheses s k count6 J z ρ u g τ γ) (i : RelationIndex κ φ s) :
    aeval (fun l => (y' n k q J z u l : ℚ) / (q : ℚ) ^ e' n k q J τ z u l) (relationPolys n k τ ρ u i) = 0 := by
  have hqNe : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne_zero
  set x : ExtendedIndex2 ι φ s → ℚ := fun l => (y' n k q J z u l : ℚ) / (q : ℚ) ^ e' n k q J τ z u l
  have hx : ∀ i, x (Sum.inl i) = (z i : ℚ) * x pairGradingTwist ^ ackermannBound2 n k τ i := by
    intro i
    show (z i : ℚ) / (q : ℚ) ^ (hQIndep n k q J * ackermannBound2 n k τ i) =
      (z i : ℚ) * (((1 : ℤ) : ℚ) / (q : ℚ) ^ hQIndep n k q J) ^ ackermannBound2 n k τ i
    rw [pow_mul, Int.cast_one, div_pow, one_pow, mul_one_div]
  rcases i with i | ⟨⟨j, f⟩, a⟩
  · show aeval x (hom (ackermannBound2 n k τ) (weightedDegree2 (ackermannBound2 n k τ) (ρ i)) (ρ i)) = 0
    rw [aeval_hom_of_scaled_point _ _ _ x (fun i => (z i : ℚ)) hx (fun a ha => weight_le_weightedDegree_of_mem _ _ ha), aeval_rat_cast_eq_cast_eval,
      (hC.2.1 i).2, Int.cast_zero, mul_zero]
  · have hu := ((hC.2.2 j j.isLt).1 f).2.2.1
    fin_cases a
    · show aeval x (hom (ackermannBound2 n k τ) (weightedDegree2 (ackermannBound2 n k τ) (u j f)) (u j f) - X (hQBound8 j f 0) * X (hQBound8 j f 1)) = 0
      rw [map_sub, map_mul, aeval_X, aeval_X,
        aeval_hom_of_scaled_point _ _ _ x (fun i => (z i : ℚ)) hx (fun a ha => weight_le_weightedDegree_of_mem _ _ ha), aeval_rat_cast_eq_cast_eval]
      exact scaled_unit_cancel_identity q (hQIndep n k q J) (evalNatLog2 q z u j f) (weightedDegree2 (ackermannBound2 n k τ) (u j f)) hqNe _
    · show aeval x (X (hQBound8 j f 2) * X pairGradingTwist + X (hQBound8 j f 3) * X (hQBound8 j f 0) - 1) = 0
      rw [map_sub, map_add, map_mul, map_mul, aeval_X, aeval_X, aeval_X, aeval_X, map_one]
      exact div_mod_scaled_identity q (hQIndep n k q J) (evalNatLog2 q z u j f) hqNe _ hu.ne'

theorem yPrime_at_slot_eq_eval {n k q : ℕ} {J : ℝ} {s : ℕ} (z : ι → ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) {j : ℕ} (hj : j < s)
    (f : φ) : y' (s := s) n k q J z u (stageChoice s j f) = eval z (u j f) := by
  rw [stageChoice, dif_pos hj]
  rfl

end Main

theorem relation_polys_bound_and_vanishing : relationPolysSpec := by
  intro ι κ φ _ _ _ n s k _ _ _ hn hnk _ count6 Q' J z ρ u g τ γ q hIndexJ hDef hC hq _
  have hk : 1 ≤ k := by omega
  have hN : Q' ≤ (10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2 := by
    have h1 : Q' + 1 ≤ 10 ^ 4 * k ^ 8 * (Q' + 1) := Nat.le_mul_of_pos_left _ (by positivity)
    exact (Nat.le_succ _).trans (h1.trans (Nat.le_self_pow two_ne_zero _))
  have hQLeJ2 : (Q' : ℝ) ≤ J := le_trans (by exact_mod_cast hN) hIndexJ
  exact ⟨fun i => ⟨relationPolys_polynomial_bound hk hnk hQLeJ2 (by omega) hC i, aeval_relationPolys_eq_zero q hq hC i⟩,
    fun j hj f => yPrime_at_slot_eq_eval z u hj f⟩

end ArithmeticCore.E.PositivelyHomogeneous
