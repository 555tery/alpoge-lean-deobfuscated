/- Reading edition
Establishes height monotonicity, grouped exponent positivity and leading divisor
factorizations, then shows factor system points satisfy relations, obey height bounds and
give positive pairwise coprime constraint values.
-/

module
public import P.Roth.F.FactorAuxiliaryAndCountingReductions

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2
open MvPolynomial

theorem integerLogHeight_mono_abs {a b : ℤ} (h : |a| ≤ |b|) : integerLogHeight a ≤ integerLogHeight b := by
  unfold integerLogHeight
  apply Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _))
  apply max_le_max le_rfl
  rw [← Int.cast_abs, ← Int.cast_abs]
  exact_mod_cast h

theorem integerLogHeight_le_of_dvd {c : ℕ} {y : ℤ} (hy : y ≠ 0) (h : c ∣ y.natAbs) : integerLogHeight (c : ℤ) ≤ integerLogHeight y := by
  apply integerLogHeight_mono_abs
  rw [Nat.abs_cast, ← Int.natCast_natAbs]
  exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.2 hy) h

theorem one_le_groupedExponent {r v : ℕ} (hr : 1 ≤ r) (hWitness : 1 ≤ v) : 1 ≤ groupedExponent r v := by
  unfold groupedExponent groupedExponent2
  split_ifs with h
  · simpa using hWitness
  · push_neg at h
    have hrv : r ≤ v := le_trans (Nat.le_self_pow two_ne_zero r) h.le
    have hk : 0 < v / r := by
      rw [Nat.pos_iff_ne_zero, Ne, Nat.div_eq_zero_iff]; omega
    rw [Nat.le_div_iff_mul_le hk, one_mul]
    exact Nat.div_le_self v r

theorem primePowerGroup_pos (r e : ℕ) (a₀ y m : ℤ) : 0 < primePowerGroup r e a₀ y m :=
  Finset.prod_pos fun l hl =>
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hl).1).pos _

theorem leading_divisor_factorization_props (hM : commonPrimePowerDividesLeading) (hS : factorSplittingProperties)
    {d : ℕ} {F : MvPolynomial (Fin 2) ℤ}
    (hF : F.IsHomogeneous d) (hTop3 : evalBinary F 1 0 ≠ 0) {x y : ℤ} (hy : y ≠ 0) (hxy : IsCoprime x y)
    (hm : evalBinary F x y ≠ 0) :
    leadingCofactorOfY (evalBinary F 1 0) y (evalBinary F x y) * leadingDivisorOfY (evalBinary F 1 0) y (evalBinary F x y) = y.natAbs ∧
      leadingDivisorOfY (evalBinary F 1 0) y (evalBinary F x y) ∣ (evalBinary F 1 0).natAbs ∧
      coprimePartOfValue (evalBinary F 1 0) y (evalBinary F x y) ∣ (evalBinary F x y).natAbs ∧
      (evalBinary F x y).natAbs / coprimePartOfValue (evalBinary F 1 0) y (evalBinary F x y) ∣ (evalBinary F 1 0).natAbs ∧
      Nat.Coprime (coprimePartOfValue (evalBinary F 1 0) y (evalBinary F x y)) (leadingCofactorOfY
          (evalBinary F 1 0) y (evalBinary F x y)) :=
  hS _ _ _ hTop3 hy hm fun l k hl h1 h2 => hM d F x y l k hF hxy hl h1 h2

theorem primePowerGroup_zero_eq_one (hM : commonPrimePowerDividesLeading) (hS : factorSplittingProperties) {d r :
    ℕ} {F : MvPolynomial (Fin 2) ℤ}
    (hF : F.IsHomogeneous d) (hTop3 : evalBinary F 1 0 ≠ 0) {x y : ℤ} (hy : y ≠ 0) (hxy : IsCoprime x y)
    (hm : evalBinary F x y ≠ 0) (hr : 1 ≤ r) : primePowerGroup r 0 (evalBinary F 1 0) y (evalBinary F x y) = 1 := by
  have hPowLeS := (leading_divisor_factorization_props hM hS hF hTop3 hy hxy hm).2.2.1
  unfold primePowerGroup
  apply Finset.prod_eq_one
  intro l hl
  exfalso
  obtain ⟨hLamBound2, hLogTwo3⟩ := Finset.mem_filter.1 hl
  have hLogHeight2 := Nat.prime_of_mem_primeFactors hLamBound2
  have hLogD : l ∣ (evalBinary F x y).natAbs := (Nat.dvd_of_mem_primeFactors hLamBound2).trans hPowLeS
  have hWitness : 1 ≤ (evalBinary F x y).natAbs.factorization l :=
    (hLogHeight2.dvd_iff_one_le_factorization (Int.natAbs_ne_zero.2 hm)).1 hLogD
  have := one_le_groupedExponent hr hWitness
  omega

theorem eval_factor_relation_eq_zero (hM : commonPrimePowerDividesLeading) (hS : factorSplittingProperties) (hT :
    groupedExponentBounds) (hE : primePowerGroupProperties) {d r : ℕ}
    {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous d) (hTop3 : evalBinary F 1 0 ≠ 0) {x y : ℤ} (hy : 0 < y)
    (hxy : IsCoprime x y) (hm : evalBinary F x y ≠ 0) (hr : 2 ≤ r) (j : FactorRelationIdx (r ^ 2 + 1)) :
    eval (factorSystemPoint r F x y) (factorRelations F (r ^ 2 + 1) j) = 0 := by
  obtain ⟨hProdBound, -⟩ := leading_divisor_factorization_props hM hS hF hTop3 hy.ne' hxy hm
  obtain ⟨hdvd, -⟩ := hE hT r (evalBinary F 1 0) y (evalBinary F x y) hr hm
  have h2 : factorSystemPoint r F x y (Sum.inl 2) = evalBinary F x y := rfl
  rcases j with j | e
  · fin_cases j
    · show eval (factorSystemPoint r F x y) (X (Sum.inl 2) - rename (binaryVarEmbedding (r ^ 2 + 1)) F) = 0
      have hc : factorSystemPoint r F x y ∘ binaryVarEmbedding (r ^ 2 + 1) = ![x, y] := by
        funext i; fin_cases i <;> rfl
      rw [map_sub, eval_X, eval_rename, h2, hc, sub_eq_zero]
      rfl
    · show eval (factorSystemPoint r F x y) (X (Sum.inl 1) - X (Sum.inl 3) * X (Sum.inl 4)) = 0
      have h : y = (leadingCofactorOfY (evalBinary F 1 0) y (evalBinary F x y) : ℤ) * (leadingDivisorOfY
          (evalBinary F 1 0) y (evalBinary F x y) : ℤ) := by
        rw [← Nat.cast_mul, hProdBound, Int.natAbs_of_nonneg hy.le]
      rw [map_sub, map_mul, eval_X, eval_X, eval_X, sub_eq_zero]
      exact h
  · have hd : (primePowerGroup r e (evalBinary F 1 0) y (evalBinary F x y) : ℤ) ^ (e : ℕ) ∣ evalBinary F x y := by
      rw [← Int.natAbs_dvd_natAbs]
      simpa [Int.natAbs_pow] using hdvd e
    have h0 : factorSystemPoint r F x y (Sum.inr (e, 0)) = (primePowerGroup r e (evalBinary F 1 0) y (evalBinary F x y) : ℤ) := by
      simp [factorSystemPoint]
    have h1 : factorSystemPoint r F x y (Sum.inr (e, 1)) =
        evalBinary F x y / (primePowerGroup r e (evalBinary F 1 0) y (evalBinary F x y) : ℤ) ^ (e : ℕ) := by
      simp [factorSystemPoint]
    show eval (factorSystemPoint r F x y) (X (Sum.inl 2) - X (Sum.inr (e, 0)) ^ (e : ℕ) * X (Sum.inr (e, 1))) = 0
    rw [map_sub, map_mul, map_pow, eval_X, eval_X, eval_X, h0, h1, h2, Int.mul_ediv_cancel' hd, sub_self]

theorem factorSystemPoint_height_le (hM : commonPrimePowerDividesLeading) (hS : factorSplittingProperties) (hT :
    groupedExponentBounds) (hE : primePowerGroupProperties) {d r : ℕ}
    {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous d) (hTop3 : evalBinary F 1 0 ≠ 0) {x y : ℤ} (hy : 0 < y)
    (hxy : IsCoprime x y) (hm : evalBinary F x y ≠ 0) (hr : 2 ≤ r) {B : ℝ} (hxB : integerLogHeight x ≤ B) (hyMem : integerLogHeight y ≤ B)
    (hBLe3 : integerLogHeight (evalBinary F x y) ≤ B) (l : FactorSystemVar (r ^ 2 + 1)) : integerLogHeight
        (factorSystemPoint r F x y l) ≤ B := by
  obtain ⟨hProdBound, -⟩ := leading_divisor_factorization_props hM hS hF hTop3 hy.ne' hxy hm
  obtain ⟨hdvd, -⟩ := hE hT r (evalBinary F 1 0) y (evalBinary F x y) hr hm
  have hB0 : 0 ≤ B := le_trans (Real.log_nonneg (le_max_left _ _)) hxB
  rcases l with i | ⟨e, b⟩
  · fin_cases i
    · exact hxB
    · exact hyMem
    · exact hBLe3
    · exact (integerLogHeight_le_of_dvd hy.ne' (Dvd.intro _ hProdBound)).trans hyMem
    · exact (integerLogHeight_le_of_dvd hy.ne' (Dvd.intro_left _ hProdBound)).trans hyMem
  · obtain rfl | rfl : b = 0 ∨ b = 1 := by fin_cases b <;> simp
    · have h0 : factorSystemPoint r F x y (Sum.inr (e, 0)) = (primePowerGroup r e (evalBinary F 1 0) y (evalBinary F x y) : ℤ) := by
        simp [factorSystemPoint]
      rw [h0]
      rcases Nat.eq_zero_or_pos (e : ℕ) with he | he
      · rw [he, primePowerGroup_zero_eq_one hM hS hF hTop3    hy.ne' hxy hm (by omega)]
        simpa [integerLogHeight] using hB0
      · exact (integerLogHeight_le_of_dvd hm ((dvd_pow_self    _ he.ne').trans (hdvd e))).trans hBLe3
    · have h1 : factorSystemPoint r F x y (Sum.inr (e, 1)) =
          evalBinary F x y / (primePowerGroup r e (evalBinary F 1 0) y (evalBinary F x y) : ℤ) ^ (e : ℕ) := by
        simp [factorSystemPoint]
      rw [h1]
      exact (integerLogHeight_mono_abs (Int.abs_ediv_le_abs   _ _)).trans hBLe3

theorem factor_constraint_eval_pos (hM : commonPrimePowerDividesLeading) (hS : factorSplittingProperties) {d r :
    ℕ} {F : MvPolynomial (Fin 2) ℤ}
    (hF : F.IsHomogeneous d) (hTop3 : evalBinary F 1 0 ≠ 0) {x y : ℤ} (hx : 0 < x) (hy : 0 < y) (hxy : IsCoprime x y)
    (hm : evalBinary F x y ≠ 0) (j : ℕ) (f : FactorConstraintIdx (r ^ 2 + 1)) :
    0 < eval (factorSystemPoint r F x y) (factorConstraintPolynomials (r ^ 2 + 1) j f) := by
  obtain ⟨hProdBound, -⟩ := leading_divisor_factorization_props hM hS hF hTop3 hy.ne' hxy hm
  have hu0 : 0 < leadingCofactorOfY (evalBinary F 1 0) y (evalBinary F x y) := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, zero_mul] at hProdBound
    exact (Int.natAbs_pos.2 hy.ne').ne hProdBound
  rcases j with _ | j <;> rcases f with i | e
  · fin_cases i <;> simp [factorConstraintPolynomials, factorSystemPoint, hu0]
  · simp [factorConstraintPolynomials, factorSystemPoint, primePowerGroup_pos]
  · fin_cases i <;> simp [factorConstraintPolynomials, factorSystemPoint, hx, hy]
  · simp [factorConstraintPolynomials]

theorem factor_constraint_evals_coprime (hS : factorSplittingProperties) (hT : groupedExponentBounds) (hE :
    primePowerGroupProperties) {r : ℕ}
    {F : MvPolynomial (Fin 2) ℤ} {x y : ℤ} (hxy : IsCoprime x y) (hm : evalBinary F x y ≠ 0) (hr : 2 ≤ r) (j : ℕ) :
    Pairwise fun f f' : FactorConstraintIdx (r ^ 2 + 1) =>
      IsCoprime (eval (factorSystemPoint r F x y) (factorConstraintPolynomials (r ^ 2 + 1) j f))
        (eval (factorSystemPoint r F x y) (factorConstraintPolynomials (r ^ 2 + 1) j f')) := by
  obtain ⟨-, hExpMul, hENonneg⟩ := hE hT r (evalBinary F 1 0) y (evalBinary F x y) hr hm
  intro f f' hff
  rcases j with _ | j <;> rcases f with i | e <;> rcases f' with i' | e'
  · fin_cases i <;> fin_cases i' <;> simp [factorConstraintPolynomials, factorSystemPoint, isCoprime_one_left,
      isCoprime_one_right] at hff ⊢
  · fin_cases i <;> simp [factorConstraintPolynomials, factorSystemPoint, isCoprime_one_left]
    exact (hENonneg e').symm
  · fin_cases i' <;> simp [factorConstraintPolynomials, factorSystemPoint, isCoprime_one_right]
    exact hENonneg e
  · simp [factorConstraintPolynomials, factorSystemPoint]
    exact hExpMul _ _ fun h => hff (congrArg Sum.inr (Fin.ext h))
  · fin_cases i <;> fin_cases i' <;> simp [factorConstraintPolynomials, factorSystemPoint] at hff ⊢
    · exact hxy
    · exact hxy.symm
  · simp [factorConstraintPolynomials, isCoprime_one_right]
  · simp [factorConstraintPolynomials, isCoprime_one_left]
  · simp [factorConstraintPolynomials, isCoprime_one_left]

end ArithmeticCore.Roth2
