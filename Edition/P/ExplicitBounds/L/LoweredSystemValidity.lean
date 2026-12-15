/- Reading edition
Proves coefficient height and degree bounds for homogenized polynomials and auxiliary
relations, then shows the lowered system is bounded and vanishes at the explicit rational
point built from q-adic division data.
-/

import P.ExplicitBounds.L.LoweredSystemConstruction

noncomputable section
namespace ArithBounds.WeightedHomogenization
open AuxiliaryTheory MvPolynomial

section Height

private theorem logHeight_eq_zero_of_abs_le_one {a : ℤ} (h : |(a : ℝ)| ≤ 1) : ArithmeticCore.integerLogHeight a = 0 := by
  rw [ArithmeticCore.integerLogHeight, max_eq_left h, Real.log_one]

private theorem logHeight_add_le (a b : ℤ) : ArithmeticCore.integerLogHeight (a + b) ≤ ArithmeticCore.integerLogHeight a +
    ArithmeticCore.integerLogHeight b + Real.log 2 := by
  have ha : (1 : ℝ) ≤ max 1 |(a : ℝ)| := le_max_left _ _
  have hb : (1 : ℝ) ≤ max 1 |(b : ℝ)| := le_max_left _ _
  have ha' := le_max_right 1 |(a : ℝ)|
  have hb' := le_max_right 1 |(b : ℝ)|
  unfold ArithmeticCore.integerLogHeight
  rw [← Real.log_mul (by positivity) (by positivity), ← Real.log_mul (by positivity) two_ne_zero]
  refine Real.log_le_log (by positivity) (max_le (by nlinarith) ?_)
  push_cast
  calc |(a : ℝ) + b| ≤ |(a : ℝ)| + |(b : ℝ)| := abs_add_le _ _
    _ ≤ _ := by nlinarith

private theorem logHeight_sub_le (a b : ℤ) : ArithmeticCore.integerLogHeight (a - b) ≤ ArithmeticCore.integerLogHeight a +
    ArithmeticCore.integerLogHeight b + Real.log 2 := by
  have h : ArithmeticCore.integerLogHeight (-b) = ArithmeticCore.integerLogHeight b := by rw [ArithmeticCore.integerLogHeight,
      ArithmeticCore.integerLogHeight, Int.cast_neg, abs_neg]
  rw [sub_eq_add_neg, ← h]
  exact logHeight_add_le a (-b)

variable {σ : Type}

private theorem logHeight_coeff_X_mul_X (i j : σ) (m : σ →₀ ℕ) :
    ArithmeticCore.integerLogHeight ((X i * X j : MvPolynomial σ ℤ).coeff m) = 0 := by
  classical
  apply logHeight_eq_zero_of_abs_le_one
  rw [coeff_mul_X', coeff_X]
  split_ifs <;> simp

private theorem logHeight_coeff_one (m : σ →₀ ℕ) : ArithmeticCore.integerLogHeight ((1 : MvPolynomial σ ℤ).coeff m) = 0 := by
  classical
  apply logHeight_eq_zero_of_abs_le_one
  rw [coeff_one]
  split_ifs <;> simp

private theorem logHeight_coeff_sub_X_mul_X (F : MvPolynomial σ ℤ) (i j : σ) (m : σ →₀ ℕ) :
    ArithmeticCore.integerLogHeight ((F - X i * X j).coeff m) ≤ ArithmeticCore.integerLogHeight (F.coeff m) + Real.log 2 := by
  have h := logHeight_sub_le (F.coeff m) ((X i * X j : MvPolynomial σ ℤ).coeff m)
  rw [logHeight_coeff_X_mul_X, add_zero] at h
  rwa [coeff_sub]

private theorem logHeight_coeff_aux_relation (a b c d : σ) (m : σ →₀ ℕ) :
    ArithmeticCore.integerLogHeight ((X a * X b + X c * X d - 1 : MvPolynomial σ ℤ).coeff m) ≤ 2 * Real.log 2 := by
  have h1 := logHeight_sub_le ((X a * X b + X c * X d : MvPolynomial σ ℤ).coeff m)
    ((1 : MvPolynomial σ ℤ).coeff m)
  have h2 := logHeight_add_le ((X a * X b : MvPolynomial σ ℤ).coeff m) ((X c * X d).coeff m)
  rw [logHeight_coeff_X_mul_X, logHeight_coeff_X_mul_X] at h2
  rw [logHeight_coeff_one] at h1
  rw [coeff_sub]
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply] at h1 ⊢
  linarith

private theorem totalDegree_X_mul_X_le (i j : σ) :
    (X i * X j : MvPolynomial σ ℤ).totalDegree ≤ 2 :=
  (totalDegree_mul _ _).trans (by rw [totalDegree_X, totalDegree_X])

end Height

section Homogenize
variable {ι φ : Type} {s : ℕ}

private theorem homogenize_eq_sum (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι ℤ) :
    homogenizeWith (φ := φ) (s := s) w E U = ∑ a ∈ U.support,
      rename Sum.inl (monomial a (U.coeff a)) * X homogVar ^ (E - Finsupp.weight w a) := by
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [rename_monomial, X_pow_eq_monomial, monomial_mul_monomial, mul_one]

private theorem homogenize_coeff_cases (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι ℤ)
    (m : LiftedVar ι φ s →₀ ℕ) :
    (homogenizeWith w E U).coeff m = 0 ∨ ∃ a, (homogenizeWith w E U).coeff m = U.coeff a := by
  classical
  unfold homogenizeWith
  rw [coeff_sum]
  simp only [coeff_monomial]
  by_cases hm : ∃ a ∈ U.support, Finsupp.mapDomain Sum.inl a +
      Finsupp.single (homogVar : LiftedVar ι φ s) (E - Finsupp.weight w a) = m
  · obtain ⟨a, ha, rfl⟩ := hm
    refine Or.inr ⟨a, (Finset.sum_eq_single a (fun b _ hba => ite_eq_right fun h => hba ?_)
      (fun h => absurd ha h)).trans (ite_eq_left rfl)⟩
    ext i
    simpa [Finsupp.mapDomain_apply, Sum.inl_injective, homogVar, Finsupp.single_apply] using
      congrArg (fun m => m (Sum.inl i)) h
  · exact Or.inl (Finset.sum_eq_zero fun a ha => ite_eq_right fun h => hm ⟨a, ha, h⟩)

private theorem homogenize_totalDegree_le {d : ℕ} (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι ℤ)
    (hU : U.totalDegree ≤ d) : (homogenizeWith (φ := φ) (s := s) w E U).totalDegree ≤ d + E := by
  rw [homogenize_eq_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
  refine (totalDegree_mul _ _).trans (add_le_add ?_ ?_)
  · refine (totalDegree_rename_le _ _).trans ?_
    rw [totalDegree_monomial _ (mem_support_iff.mp ha)]
    exact (le_totalDegree ha).trans hU
  · rw [totalDegree_X_pow]
    exact Nat.sub_le _ _

private theorem weightedDegree_le2 {B d : ℕ} (w : ι → ℕ) (hw : ∀ i, w i ≤ B) (U : MvPolynomial ι ℤ)
    (hU : U.totalDegree ≤ d) : weightedDegree w U ≤ B * d := by
  refine Finset.sup_le fun a ha =>
    le_trans ?_ (Nat.mul_le_mul le_rfl ((le_totalDegree ha).trans hU))
  rw [Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [smul_eq_mul, mul_comm]
  exact Nat.mul_le_mul (hw i) le_rfl

private theorem aeval_monomial_scaled {R : Type} [CommRing R] (x : ι → R) (T : R) (w : ι → ℕ)
    (a : ι →₀ ℕ) (c : ℤ) :
    aeval (fun i => x i * T ^ w i) (monomial a c) =
      aeval x (monomial a c) * T ^ Finsupp.weight w a := by
  rw [aeval_monomial, aeval_monomial, Finsupp.prod, Finsupp.prod, Finsupp.weight_apply,
    Finsupp.sum]
  simp only [mul_pow, Finset.prod_mul_distrib, ← pow_mul, smul_eq_mul, Finset.prod_pow_eq_pow_sum,
    mul_comm (w _)]
  ring

private theorem aeval_homogenize {R : Type} [CommRing R] (w : ι → ℕ) (E : ℕ)
    (U : MvPolynomial ι ℤ) (x : LiftedVar ι φ s → R) (y : ι → R)
    (hx : ∀ i, x (Sum.inl i) = y i * x homogVar ^ w i)
    (hE : ∀ a ∈ U.support, Finsupp.weight w a ≤ E) :
    aeval x (homogenizeWith (φ := φ) (s := s) w E U) = x homogVar ^ E * aeval y U := by
  have hxl : x ∘ Sum.inl = fun i => y i * x homogVar ^ w i := funext hx
  conv_rhs => rw [U.as_sum]
  rw [homogenize_eq_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [map_mul, map_pow, aeval_X, aeval_rename, hxl, aeval_monomial_scaled, mul_assoc, ← pow_add,
    Nat.add_sub_cancel' (hE a ha), mul_comm]

end Homogenize

private theorem aeval_intCast_eq_eval {ι : Type} (z : ι → ℤ) (U : MvPolynomial ι ℤ) :
    aeval (fun i => (z i : ℚ)) U = ((eval z U : ℤ) : ℚ) := by
  induction U using MvPolynomial.induction_on <;> simp [*]

private theorem bound_le3 {ι : Type} {n k : ℕ} {τ : ι → ℝ} (hτ : ∀ l, τ l ≤ 1 / 4)
    (l : ι) :
    scaledWeight n k τ l ≤ (n + 1) * k ^ 2 := by
  rw [scaledWeight, Nat.ceil_le, scaleFactor2]
  push_cast
  have h0 : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by positivity
  nlinarith [hτ l]

section Values

private theorem power_cancel_identity (q a b E : ℕ) (hq : (q : ℚ) ≠ 0) (numerator2 : ℤ) :
    (((1 : ℤ) : ℚ) / (q : ℚ) ^ a) ^ E * (numerator2 : ℚ) -
      (numerator2 : ℚ) / (q : ℚ) ^ b * ((((q : ℤ) ^ b : ℤ) : ℚ) / (q : ℚ) ^ (a * E)) = 0 := by
  have hb : (q : ℚ) ^ b ≠ 0 := pow_ne_zero _ hq
  rw [Int.cast_one, Int.cast_pow, Int.cast_natCast, div_mul_div_comm,
    mul_comm (numerator2 : ℚ) ((q : ℚ) ^ b), mul_div_mul_left _ _ hb, div_pow, one_pow, ← pow_mul]
  ring

private theorem division_identity (q a b : ℕ) (hq : (q : ℚ) ≠ 0) (numerator2 : ℤ) (hu : numerator2 ≠ 0) :
    ((((q : ℤ) ^ a * (q : ℤ) ^ (b + 1)) % numerator2 : ℤ) : ℚ) / (q : ℚ) ^ (b + 1) *
        (((1 : ℤ) : ℚ) / (q : ℚ) ^ a) +
      ((((q : ℤ) ^ a * (q : ℤ) ^ (b + 1) - (q : ℤ) ^ a * (q : ℤ) ^ (b + 1) % numerator2) / numerator2 : ℤ) : ℚ) /
        (q : ℚ) ^ (a + 1) * ((numerator2 : ℚ) / (q : ℚ) ^ b) - 1 = 0 := by
  generalize hA : (q : ℤ) ^ a * (q : ℤ) ^ (b + 1) = A
  have hAEqQPowMul : (A : ℚ) = (q : ℚ) ^ a * (q : ℚ) ^ (b + 1) := by
    rw [← hA]
    push_cast
    ring
  rw [Int.emod_def, sub_sub_cancel, Int.mul_ediv_cancel_left _ hu]
  generalize A / numerator2 = B
  push_cast
  rw [hAEqQPowMul]
  field_simp
  ring

end Values

variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

omit [Fintype ι] [Fintype κ] in
private theorem loweredSystem_bounded {degreeBound7 Q' : ℕ} {J : ℝ} {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ}
    {u : ℕ → φ → MvPolynomial ι ℤ} {g : ℕ → φ → ℕ} {τ : ι → ℝ} {γ : ℕ → ℝ}
    (hk : 1 ≤ k) (hnk : n ≤ k) (hQLeJ : (Q' : ℝ) ≤ J) (hQ : Q' ≤ degreeBound7)
    (hC : ArithmeticCore.ConstantTuple2.arithmeticHypotheses s k degreeBound7 J z ρ u g τ γ) (i : LiftedEqIdx κ φ s) :
    ArithmeticCore.PolynomialBound (sizeBound k) Q' (fourK k * J) (loweredSystem n k τ ρ u i) := by
  have hCastQNonneg : (0 : ℝ) ≤ Q' := Nat.cast_nonneg _
  have hLogTwoLeOne : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hThreeJLeProduct : 3 * J ≤ (fourK k : ℝ) * J := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    rw [fourK]
    push_cast
    nlinarith
  have hQLogTwoLeJ : (Q' : ℝ) * Real.log 2 ≤ J := (mul_le_mul_of_nonneg_left hLogTwoLeOne hCastQNonneg).trans (by linarith)
  have hKLeEighth : k ≤ k ^ 8 := Nat.le_self_pow (by norm_num) k
  have h4 : k ^ 4 ≤ k ^ 8 := Nat.pow_le_pow_right hk (by norm_num)
  have hKSumBound : k + (n + 1) * k ^ 2 * k ≤ sizeBound k := by
    have : (n + 1) * k ^ 2 * k ≤ 2 * k ^ 4 := by
      calc (n + 1) * k ^ 2 * k ≤ (2 * k) * k ^ 2 * k := by gcongr; omega
        _ = 2 * k ^ 4 := by ring
    rw [sizeBound]
    omega
  have h2 : 2 ≤ sizeBound k := by
    rw [sizeBound]
    have := Nat.one_le_pow 8 k hk
    omega
  have hhom : ∀ P : MvPolynomial ι ℤ, ArithmeticCore.PolynomialBound k degreeBound7 J P →
      ArithmeticCore.PolynomialBound (sizeBound k) Q' J (homogenizeWith (φ := φ) (s := s) (scaledWeight n k τ)
        (weightedDegree (scaledWeight n k τ) P) P) := fun P hP =>
    ⟨(homogenize_totalDegree_le _ _ _ hP.1).trans <| (Nat.add_le_add_left
      (weightedDegree_le2 _ (bound_le3 fun l => (hC.1 l).2) _ hP.1) k).trans hKSumBound,
      fun m => by
        rcases homogenize_coeff_cases (scaledWeight n k τ) (weightedDegree (scaledWeight n k τ) P) P m
          with h | ⟨a, h⟩
        · rw [h, logHeight_eq_zero_of_abs_le_one (by simp), mul_zero]
          exact hCastQNonneg.trans hQLeJ
        · rw [h]
          exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hQ) (Real.log_nonneg
            (le_max_left _ _))).trans (hP.2 a)⟩
  rcases i with i | ⟨⟨j, f⟩, a⟩
  · obtain ⟨hd, hc⟩ := hhom _ (hC.2.1 i).1
    exact ⟨hd, fun m => (hc m).trans (by linarith)⟩
  · obtain ⟨hd, hc⟩ := hhom _ ((hC.2.2 j j.isLt).1 f).1
    fin_cases a
    · change ArithmeticCore.PolynomialBound _ _ _ (homogenizeWith _ _ (u j f) - X (auxVar j f 0) * X (auxVar
        j f 1))
      refine ⟨(totalDegree_sub _ _).trans (max_le hd ((totalDegree_X_mul_X_le _ _).trans h2)),
        fun m => ?_⟩
      have h1 := mul_le_mul_of_nonneg_left (logHeight_coeff_sub_X_mul_X (homogenizeWith (φ := φ) (s := s)
        (scaledWeight n k τ) (weightedDegree (scaledWeight n k τ) (u j f)) (u j f))
        (auxVar j f 0) (auxVar j f 1) m) hCastQNonneg
      have := hc m
      nlinarith
    · change ArithmeticCore.PolynomialBound _ _ _ (X (auxVar j f 2) * X homogVar +
        X (auxVar j f 3) * X (auxVar j f 0) - 1)
      refine ⟨(totalDegree_sub _ _).trans (max_le ((totalDegree_add _ _).trans
        (max_le ((totalDegree_X_mul_X_le _ _).trans h2) ((totalDegree_X_mul_X_le _ _).trans h2)))
        (by rw [totalDegree_one]; exact Nat.zero_le _)), fun m => ?_⟩
      have h1 := mul_le_mul_of_nonneg_left (logHeight_coeff_aux_relation
        (auxVar j f 2 : LiftedVar ι φ s) homogVar (auxVar j f 3) (auxVar j f 0) m)
        hCastQNonneg
      nlinarith

omit [Fintype ι] [Fintype κ] in
private theorem loweredSystem_vanishes {degreeBound7 : ℕ} {J : ℝ} {z : ι → ℤ}
    {ρ : κ → MvPolynomial ι ℤ} {u : ℕ → φ → MvPolynomial ι ℤ} {g : ℕ → φ → ℕ} {τ : ι → ℝ}
    {γ : ℕ → ℝ} {q : ℕ} (hq : q ≠ 0) (hC : ArithmeticCore.ConstantTuple2.arithmeticHypotheses s k degreeBound7 J z ρ u g τ γ)
    (i : LiftedEqIdx κ φ s) :
    aeval (fun l => (numeratorValue n k q J z u l : ℚ) / (q : ℚ) ^ exponentValue n k q J τ z u l)
      (loweredSystem n k τ ρ u i) = 0 := by
  have hCastQNeZero : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  set x : LiftedVar ι φ s → ℚ :=
    fun l => (numeratorValue n k q J z u l : ℚ) / (q : ℚ) ^ exponentValue n k q J τ z u l
  have hx : ∀ i, x (Sum.inl i) = (z i : ℚ) * x homogVar ^ scaledWeight n k τ i := fun i => by
    change (z i : ℚ) / (q : ℚ) ^ (denomExponent n k q J * scaledWeight n k τ i) =
      (z i : ℚ) * (((1 : ℤ) : ℚ) / (q : ℚ) ^ denomExponent n k q J) ^ scaledWeight n k τ i
    rw [pow_mul, Int.cast_one, div_pow, one_pow, mul_one_div]
  have hU := fun U => aeval_homogenize (φ := φ) (s := s) (scaledWeight n k τ)
    (weightedDegree (scaledWeight n k τ) U) U x (fun i => (z i : ℚ)) hx
    (fun a ha => Finset.le_sup (f := fun a => Finsupp.weight _ a) ha)
  rcases i with i | ⟨⟨j, f⟩, a⟩
  · change aeval x (homogenizeWith _ _ (ρ i)) = 0
    rw [hU, aeval_intCast_eq_eval, (hC.2.1 i).2, Int.cast_zero, mul_zero]
  · fin_cases a
    · change aeval x (homogenizeWith _ _ (u j f) - X (auxVar j f 0) * X (auxVar j f 1)) = 0
      rw [map_sub, map_mul, aeval_X, aeval_X, hU, aeval_intCast_eq_eval]
      exact power_cancel_identity q _ _ _ hCastQNeZero _
    · change aeval x (X (auxVar j f 2) * X homogVar +
        X (auxVar j f 3) * X (auxVar j f 0) - 1) = 0
      rw [map_sub, map_add, map_mul, map_mul, aeval_X, aeval_X, aeval_X, aeval_X, map_one]
      exact division_identity q _ _ hCastQNeZero _ ((hC.2.2 j j.isLt).1 f).2.2.1.ne'

theorem loweredSystem_valid (hι : Fintype.card ι ≤ k) (hκ : Fintype.card κ ≤ k)
    (hφ : Fintype.card φ ≤ k) (hn : 0 < n) (hnk : n ≤ k) (hs : s ≤ k) {degreeBound7 Q' : ℕ} {J : ℝ}
    {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ} {u : ℕ → φ → MvPolynomial ι ℤ} {g : ℕ → φ → ℕ}
    {τ : ι → ℝ} {γ : ℕ → ℝ} {q : ℕ} (hIndexJ : ((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2 : ℕ) ≤ J)
    (hQ : Q' + 1 ≤ degreeBound7) (hC : ArithmeticCore.ConstantTuple2.arithmeticHypotheses s k degreeBound7 J z ρ u g τ γ) (hq : q.Prime)
    (hqLe : (q : ℝ) ≤ 2 * (fourK k * J) ^ 10) (i : LiftedEqIdx κ φ s) :
    ArithmeticCore.PolynomialBound (sizeBound k) Q' (fourK k * J) (loweredSystem n k τ ρ u i) ∧
      aeval (fun l => (numeratorValue n k q J z u l : ℚ) / (q : ℚ) ^ exponentValue n k q J τ z u l)
        (loweredSystem n k τ ρ u i) = 0 := by
  have hk : 0 < k := by omega
  have hN : Q' ≤ (10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2 :=
    (Nat.le_succ _).trans ((Nat.le_mul_of_pos_left _ (by positivity)).trans
      (Nat.le_self_pow two_ne_zero _))
  exact ⟨loweredSystem_bounded hk hnk (le_trans (by exact_mod_cast hN) hIndexJ) (by omega) hC i,
    loweredSystem_vanishes hq.ne_zero hC i⟩

omit [Fintype ι] [Fintype κ] [Fintype φ] in
theorem numerator_at_factorVar {q : ℕ} {J : ℝ} (z : ι → ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    {j : ℕ} (hj : j < s) (f : φ) :
    numeratorValue n k q J z u (factorVar s j f) = eval z (u j f) := by
  simp only [factorVar, hj, ↓reduceDIte]
  rfl

end ArithBounds.WeightedHomogenization
