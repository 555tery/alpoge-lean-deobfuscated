/- Reading edition
Expands partial integer specialization into monomials and bounds the resulting total
degree and coefficient heights in terms of the original polynomial and substituted
integers.
-/

module
public import P.Arithmetic.S.SchemeClassParameterChoices

@[expose] public section

noncomputable section
namespace ArithmeticCore.UniformSelection.Loc
open MvPolynomial ArithmeticCore.UniformSelection.Core

variable {γ ι : Type}

def remainingExponents (m : γ ⊕ ι →₀ ℕ) : ι →₀ ℕ :=
  Finsupp.comapDomain Sum.inr m (Set.injOn_of_injective Sum.inr_injective)

def specializedMonomialFactor [Fintype γ] (c : γ → ℤ) (m : γ ⊕ ι →₀ ℕ) : ℤ := ∏ g, c g ^ m (Sum.inl g)

def coeffL1Norm15 {σ : Type} (F : MvPolynomial σ ℤ) : ℕ := ∑ m ∈ F.support, (F.coeff m).natAbs

def specializationHeightThreshold {σ : Type} (F : MvPolynomial σ ℤ) (Q : ℕ) : ℕ := 2 * Q * (coeffL1Norm15 F + 1)

def specializationHeightMultiplier (γ : Type) [Fintype γ] {σ : Type} (F : MvPolynomial σ ℤ) (Q : ℕ) : ℕ :=
  2 * Q * F.totalDegree * Fintype.card γ + 1

@[simp] theorem remaining_exponents_apply (m : γ ⊕ ι →₀ ℕ) (i : ι) : remainingExponents m i = m (Sum.inr i) := rfl

theorem remaining_exponents_add (m m' : γ ⊕ ι →₀ ℕ) : remainingExponents (m + m') = remainingExponents m + remainingExponents m' := by
  ext i; simp

theorem specialize_monomial [Fintype γ] (c : γ → ℤ) (m : γ ⊕ ι →₀ ℕ) (r : ℤ) :
    evalParameters c (X : ι → MvPolynomial ι ℤ) (monomial m r) = monomial (remainingExponents m) (r * specializedMonomialFactor c m) := by
  classical
  induction m using Finsupp.induction generalizing r with
  | zero =>
    have h0 : remainingExponents (0 : γ ⊕ ι →₀ ℕ) = 0 := by ext i; simp
    simp [evalParameters, specializedMonomialFactor, h0]
  | single_add a b f _ _ ih =>
    rw [show monomial (Finsupp.single a b + f) r = X a ^ b * monomial f r by
      rw [X_pow_eq_monomial, monomial_mul, one_mul], map_mul, ih, map_pow, remaining_exponents_add]
    have hw : specializedMonomialFactor c (Finsupp.single a b + f) = specializedMonomialFactor c (Finsupp.single a b) *
        specializedMonomialFactor c f := by
      simp only [specializedMonomialFactor, Finsupp.add_apply, pow_add, Finset.prod_mul_distrib]
    rw [hw]
    rcases a with g | i
    · have h1 : remainingExponents (Finsupp.single (Sum.inl g : γ ⊕ ι) b) = 0 := by ext i; simp
      have h2 : specializedMonomialFactor c (Finsupp.single (Sum.inl g : γ ⊕ ι) b) = c      g ^ b := by
        simp only [specializedMonomialFactor, Finsupp.single_apply, Sum.inl.injEq]
        rw [Finset.prod_eq_single g (fun g' _ h => by simp [Ne.symm h]) (by simp)]
        simp
      rw [h1, h2, zero_add]
      simp only [evalParameters, coe_eval₂Hom, eval₂_X, Sum.elim_inl]
      rw [show ((c g : MvPolynomial ι ℤ)) ^ b = C (c g ^ b) by simp, C_mul_monomial]
      congr 1; ring
    · have h1 : remainingExponents (Finsupp.single (Sum.inr i : γ ⊕ ι) b) = Finsupp.single i b := by
        ext j; simp [Finsupp.single_apply]
      have h2 : specializedMonomialFactor c (Finsupp.single (Sum.inr i : γ ⊕ ι) b) = 1 := by
        simp [specializedMonomialFactor, Finsupp.single_apply]
      rw [h1, h2]
      simp only [evalParameters, coe_eval₂Hom, eval₂_X, Sum.elim_inr]
      rw [X_pow_eq_monomial, monomial_mul]
      congr 1; ring

theorem specialize_eq_sum_monomials [Fintype γ] (c : γ → ℤ) (F : MvPolynomial (γ ⊕ ι) ℤ) :
    evalParameters c (X : ι → MvPolynomial ι ℤ) F =
      ∑ m ∈ F.support, monomial (remainingExponents m) (F.coeff m * specializedMonomialFactor c m) := by
  conv_lhs => rw [F.as_sum]
  rw [map_sum]
  exact Finset.sum_congr rfl fun m _ => specialize_monomial c m _

theorem remaining_exponents_sum_le (m : γ ⊕ ι →₀ ℕ) : ((remainingExponents m).sum fun _ e => e) ≤ m.sum fun _ e => e := by
  classical
  change ∑ i ∈ m.support.preimage Sum.inr (Set.injOn_of_injective Sum.inr_injective), m (Sum.inr i) ≤
    ∑ x ∈ m.support, m x
  rw [Finset.sum_preimage']
  exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

theorem finsupp_apply_le_sum5 {σ : Type} (m : σ →₀ ℕ) (v : σ) : m v ≤ m.sum fun _ e => e := by
  by_cases h : m v = 0
  · rw [h]; exact Nat.zero_le _
  · exact Finset.single_le_sum (f := fun v => m v) (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.2 h)

theorem total_degree_specialize_le3 [Fintype γ] (c : γ → ℤ) (F : MvPolynomial (γ ⊕ ι) ℤ) :
    (evalParameters c (X : ι → MvPolynomial ι ℤ) F).totalDegree ≤ F.totalDegree := by
  rw [specialize_eq_sum_monomials]
  refine (totalDegree_finset_sum _ _).trans (Finset.sup_le fun m hm => ?_)
  exact (totalDegree_monomial_le _ _).trans ((remaining_exponents_sum_le m).trans (le_totalDegree hm))

theorem abs_specialized_monomial_factor_le [Fintype γ] (c : γ → ℤ) {F : MvPolynomial (γ ⊕ ι) ℤ} {m : γ ⊕ ι →₀ ℕ}
    (hm : m ∈ F.support) :
    |(specializedMonomialFactor c m : ℝ)| ≤ ∏ g, max 1 |(c g : ℝ)| ^ F.totalDegree := by
  rw [specializedMonomialFactor, Int.cast_prod, Finset.abs_prod]
  gcongr with g
  rw [Int.cast_pow, abs_pow]
  calc |(c g : ℝ)| ^ m (Sum.inl g) ≤ max 1 |(c g : ℝ)| ^ m (Sum.inl g) :=
        pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) _
    _ ≤ max 1 |(c g : ℝ)| ^ F.totalDegree :=
        pow_le_pow_right₀ (le_max_left _ _) ((finsupp_apply_le_sum5 m _).trans (le_totalDegree hm))

theorem abs_coeff_specialize_le [Fintype γ] (c : γ → ℤ) (F : MvPolynomial (γ ⊕ ι) ℤ) (a : ι →₀ ℕ) :
    |((evalParameters c (X : ι → MvPolynomial ι ℤ) F).coeff a : ℝ)| ≤
      (coeffL1Norm15 F : ℝ) * ∏ g, max 1 |(c g : ℝ)| ^ F.totalDegree := by
  classical
  rw [specialize_eq_sum_monomials, coeff_sum, Int.cast_sum, coeffL1Norm15, Nat.cast_sum, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm => ?_)
  rw [coeff_monomial]
  split_ifs
  · rw [Int.cast_mul, abs_mul, Nat.cast_natAbs, Int.cast_abs]
    exact mul_le_mul_of_nonneg_left (abs_specialized_monomial_factor_le c hm) (abs_nonneg _)
  · simp only [Int.cast_zero, abs_zero]
    positivity

theorem log_height_coeff_specialize_le [Fintype γ] (c : γ → ℤ) (F : MvPolynomial (γ ⊕ ι) ℤ) (a : ι →₀ ℕ) :
    integerLogHeight ((evalParameters c (X : ι → MvPolynomial ι ℤ) F).coeff a) ≤
      (coeffL1Norm15 F : ℝ) + F.totalDegree * ∑ g, integerLogHeight (c g) := by
  set P := ∏ g, max 1 |(c g : ℝ)| ^ F.totalDegree with hP
  have hP1 : 1 ≤ P := Finset.prod_induction _ (fun t : ℝ => 1 ≤ t)
    (fun _ _ ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl fun g _ => one_le_pow₀ (le_max_left _ _)
  have hL : (0 : ℝ) ≤ coeffL1Norm15 F := Nat.cast_nonneg _
  have hmax : max 1 |((evalParameters c (X : ι → MvPolynomial ι ℤ) F).coeff a : ℝ)| ≤ (coeffL1Norm15 F + 1) * P := by
    refine max_le (by nlinarith) ((abs_coeff_specialize_le c F a).trans ?_)
    nlinarith
  have hpos : (0 : ℝ) < coeffL1Norm15 F + 1 := by linarith
  calc integerLogHeight ((evalParameters c (X : ι → MvPolynomial ι ℤ) F).coeff a)
      ≤ Real.log ((coeffL1Norm15 F + 1) * P) :=
        Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hmax
    _ = Real.log (coeffL1Norm15 F + 1) + F.totalDegree * ∑ g, integerLogHeight (c g) := by
        rw [Real.log_mul hpos.ne' (by linarith), hP, Real.log_prod (fun g _ =>
          (pow_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) _).ne'), Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [Real.log_pow, integerLogHeight]
    _ ≤ (coeffL1Norm15 F : ℝ) + F.totalDegree * ∑ g, integerLogHeight (c g) := by
        have := Real.log_le_sub_one_of_pos hpos
        linarith

private theorem integer_log_height_nonneg9 (z : ℤ) : 0 ≤ integerLogHeight z := Real.log_nonneg (le_max_left _ _)

theorem polynomial_bound_specialize [Fintype γ] (F : MvPolynomial (γ ⊕ ι) ℤ) (Q : ℕ) (J : ℝ) (c : γ → ℤ)
    (hIndexJ : (specializationHeightThreshold F Q : ℝ) ≤ J) (hc : ∀ g, (specializationHeightMultiplier γ F Q :
        ℝ) * integerLogHeight (c g) ≤ J) :
    SmallHeight F.totalDegree Q J (evalParameters c MvPolynomial.X F) := by
  refine ⟨total_degree_specialize_le3 c F, fun a => ?_⟩
  have hQ : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hd : (0 : ℝ) ≤ F.totalDegree := Nat.cast_nonneg _
  have hS : (0 : ℝ) ≤ ∑ g, integerLogHeight (c g) := Finset.sum_nonneg fun g _ => integer_log_height_nonneg9 _
  have hstart : 2 * Q * ((coeffL1Norm15 F : ℝ) + 1) ≤ J := by
    simpa [specializationHeightThreshold] using hIndexJ
  have growthLabelVertex : 2 * Q * F.totalDegree * ∑ g, integerLogHeight (c g) ≤ J := by
    rcases Nat.eq_zero_or_pos (Fintype.card γ) with hn | hn
    · rw [Fintype.card_eq_zero_iff] at hn
      simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero]
      nlinarith
    · have hn' : (0 : ℝ) < Fintype.card γ := Nat.cast_pos.2 hn
      have hsum : ∑ g, (2 * Q * F.totalDegree * Fintype.card γ : ℝ) * integerLogHeight (c g) ≤ ∑ _g : γ, J := by
        refine Finset.sum_le_sum fun g _ => ?_
        have h1 := hc g
        simp only [specializationHeightMultiplier, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at h1
        nlinarith [integer_log_height_nonneg9 (c g)]
      rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
      nlinarith
  have h := log_height_coeff_specialize_le c F a
  calc (Q : ℝ) * integerLogHeight ((evalParameters c MvPolynomial.X F).coeff a)
      ≤ Q * ((coeffL1Norm15 F : ℝ) + F.totalDegree * ∑ g, integerLogHeight (c g)) :=
        mul_le_mul_of_nonneg_left h hQ
    _ ≤ J := by nlinarith

end ArithmeticCore.UniformSelection.Loc

theorem ArithmeticCore.UniformSelection.Loc.exists_uniform_specialization_bound :
    ArithmeticCore.UniformSelection.Loc.specializedHeightBound := fun γ _ _ F =>
  ⟨F.totalDegree, fun Q => ⟨ArithmeticCore.UniformSelection.Loc.specializationHeightThreshold F Q,
      ArithmeticCore.UniformSelection.Loc.specializationHeightMultiplier γ F Q,
    fun J c hIndexJ hc => ArithmeticCore.UniformSelection.Loc.polynomial_bound_specialize F Q J c hIndexJ hc⟩⟩
