/- Reading edition
Bounds iterated partial derivatives of integer polynomials and restricts them to lines,
finding for each variable a bounded polynomial whose value has valuation controlled by its
derivative times a difference.
-/

module
public import P.Arithmetic.E.EffectiveValuationAndModelConditions

@[expose] public section

noncomputable section
namespace ArithmeticCore.EffectiveTranscendence
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.ProofSteps

namespace ValuationPivot

section Norm
variable {σ τ : Type}

private def coeffL1Norm14 (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem coeff_l1_norm_eq_sum_of_support_subset13 {P : MvPolynomial σ ℤ} {S : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ S) : coeffL1Norm14 P = ∑ m ∈ S, (P.coeff m).natAbs := by
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [mem_support_iff, not_not] at hm
  rw [hm, Int.natAbs_zero]

private theorem coeff_l1_norm_add_le17 (P Q : MvPolynomial σ ℤ) :
    coeffL1Norm14 (P + Q) ≤ coeffL1Norm14 P + coeffL1Norm14 Q := by
  classical
  rw [coeff_l1_norm_eq_sum_of_support_subset13 (support_add (p := P) (q := Q)),
    coeff_l1_norm_eq_sum_of_support_subset13 (Finset.subset_union_left (s₂ := Q.support)),
    coeff_l1_norm_eq_sum_of_support_subset13 (Finset.subset_union_right (s₁ := P.support)),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using Int.natAbs_add_le (P.coeff m) (Q.coeff m)

private theorem coeff_l1_norm_monomial8 (m : σ →₀ ℕ) (c : ℤ) :
    coeffL1Norm14 (monomial m c) = c.natAbs := by
  classical
  unfold coeffL1Norm14
  rw [support_monomial]
  split_ifs with h
  · simp [h]
  · simp [coeff_monomial]

private theorem coeff_l1_norm_sum_le17 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    coeffL1Norm14 (∑ j ∈ s, f j) ≤ ∑ j ∈ s, coeffL1Norm14 (f j) := by
  classical
  refine Finset.induction_on s (by simp [coeffL1Norm14]) fun a s ha ih => ?_
  rw [Finset.sum_insert ha, Finset.sum_insert ha]
  exact (coeff_l1_norm_add_le17 _ _).trans (Nat.add_le_add_left ih _)

private theorem finsupp_apply_le_sum4 (m : σ →₀ ℕ) (i : σ) : m i ≤ m.sum fun _ e => e := by
  have hg : m = Finsupp.single i (m i) + (m - Finsupp.single i (m i)) :=
    (add_tsub_cancel_of_le (Finsupp.single_le_iff.mpr le_rfl)).symm
  conv_rhs => rw [hg]
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
  exact Nat.le_add_right _ _

private theorem total_degree_monomial_le_sum3 (m : σ →₀ ℕ) (c : ℤ) :
    (monomial m c).totalDegree ≤ m.sum fun _ e => e := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [totalDegree_monomial _ hc]

private theorem bounded_rename57 (f : σ → τ) {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) :
    Bounded2 g (rename f P) := by
  refine ⟨(totalDegree_rename_le f P).trans hP.1, le_trans ?_ hP.2⟩
  change coeffL1Norm14 (rename f P) ≤ coeffL1Norm14 P
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (coeff_l1_norm_sum_le17 _ _).trans (le_of_eq (Finset.sum_congr rfl fun m _ => ?_))
  rw [rename_monomial, coeff_l1_norm_monomial8]

private theorem pderiv_degree_and_coeff_l1_norm_le (P : MvPolynomial σ ℤ) (i : σ) :
    (pderiv i P).totalDegree ≤ P.totalDegree - 1 ∧ coeffL1Norm14 (pderiv i P) ≤ P.totalDegree * coeffL1Norm14 P := by
  have hsum : pderiv i P =
      ∑ m ∈ P.support, monomial (m - Finsupp.single i 1) (P.coeff m * (m i : ℤ)) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
    exact Finset.sum_congr rfl fun m _ => pderiv_monomial
  rw [hsum]
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
    by_cases h0 : m i = 0
    · simp [h0]
    · refine (total_degree_monomial_le_sum3 _ _).trans ?_
      have hle : Finsupp.single i 1 ≤ m := Finsupp.single_le_iff.mpr (by omega)
      have hdeg : ((m - Finsupp.single i 1).sum fun _ e => e) + 1 = m.sum fun _ e => e := by
        conv_rhs => rw [← tsub_add_cancel_of_le hle]
        rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
      have := le_totalDegree hm
      omega
  · refine (coeff_l1_norm_sum_le17 _ _).trans ?_
    calc ∑ m ∈ P.support, coeffL1Norm14 (monomial (m - Finsupp.single i 1) (P.coeff m * (m i : ℤ)))
        ≤ ∑ m ∈ P.support, (P.coeff m).natAbs * P.totalDegree := by
          refine Finset.sum_le_sum fun m hm => ?_
          rw [coeff_l1_norm_monomial8, Int.natAbs_mul, Int.natAbs_natCast]
          exact Nat.mul_le_mul_left _ ((finsupp_apply_le_sum4 m i).trans (le_totalDegree hm))
      _ = P.totalDegree * coeffL1Norm14 P := by rw [coeffL1Norm14, ← Finset.sum_mul, mul_comm]

private theorem iterate_pderiv_degree_coeff_bound (P : MvPolynomial σ ℤ) (i : σ) {d c : ℕ} (hd : P.totalDegree ≤ d)
    (hc : coeffL1Norm14 P ≤ c) (l : ℕ) :
    ((fun Q => pderiv i Q)^[l] P).totalDegree ≤ d - l ∧
      coeffL1Norm14 ((fun Q => pderiv i Q)^[l] P) ≤ d.descFactorial l * c := by
  induction l with
  | zero => simpa using ⟨hd, hc⟩
  | succ l ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨h₁, h₂⟩ := pderiv_degree_and_coeff_l1_norm_le ((fun Q => pderiv i Q)^[l] P) i
    refine ⟨h₁.trans (by omega), h₂.trans ?_⟩
    rw [Nat.descFactorial_succ, mul_assoc]
    exact Nat.mul_le_mul (by omega) ih.2

private theorem bounded_iterate_pderiv2 {s : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 s P) (i : σ) (l : ℕ) :
    Bounded2 (s * s + s) ((fun Q => pderiv i Q)^[l] P) := by
  obtain ⟨h₁, h₂⟩ := iterate_pderiv_degree_coeff_bound P i (c := 2 ^ s) hP.1 hP.2 l
  refine ⟨h₁.trans (by omega), h₂.trans ?_⟩
  rw [pow_add]
  refine Nat.mul_le_mul_right _ ?_
  rcases lt_or_ge s l with h | h
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr h]
    exact Nat.zero_le _
  · calc s.descFactorial l ≤ s ^ l := Nat.descFactorial_le_pow s l
      _ ≤ (2 ^ s) ^ l := Nat.pow_le_pow_left Nat.lt_two_pow_self.le l
      _ ≤ (2 ^ s) ^ s := Nat.pow_le_pow_right (Nat.two_pow_pos s) h
      _ = 2 ^ (s * s) := (pow_mul 2 s s).symm

end Norm

section DerivationExtension2
variable {M : Type} [Field M] [CharZero M]

private theorem derivation_aeval_eq_sum_pderiv38 {ι : Type} [Fintype ι] (D : Derivation ℚ M M) (f : ι → M) (P : MvPolynomial ι ℤ) :
    D (aeval f P) = ∑ k, aeval f (pderiv k P) * D (f k) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    have hs : ∑ k, aeval f (p * pderiv k (X j)) * D (f k) = aeval f p * D (f j) := by
      rw [Finset.sum_eq_single j (fun k _ hk => by rw [pderiv_X_of_ne (Ne.symm hk)]; simp)
        (fun h => absurd (Finset.mem_univ j) h)]
      simp
    calc D (aeval f (p * X j)) = aeval f p * D (f j) + f j * D (aeval f p) := by
          rw [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      _ = _ := by
          rw [hp, ← hs, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [pderiv_mul]
          simp only [map_add, map_mul, aeval_X]
          ring

private theorem dual_derivation_aeval_eq_pderiv {n : ℕ} {D : Fin n → Derivation ℚ M M} {t : Fin n → M} (hD : isDualDerivationBasis D t)
    (j : Fin n) (P : MvPolynomial (Fin n) ℤ) : D j (aeval t P) = aeval t (pderiv j P) := by
  rw [derivation_aeval_eq_sum_pderiv38, Finset.sum_eq_single j (fun k _ hk => by rw [hD j k, if_neg (Ne.symm hk), mul_zero])
    (fun h => absurd (Finset.mem_univ j) h), hD j j, if_pos rfl, mul_one]

private theorem derivation_eq_zero_of_is_algebraic7 (D : Derivation ℚ M M) (A : Subalgebra ℚ M)
    (hA : ∀ a ∈ A, D a = 0) {x : M} (hx : IsAlgebraic A x) : D x = 0 := by
  classical
  have key : ∀ q : Polynomial A,
      D (Polynomial.aeval x q) = Polynomial.aeval x (Polynomial.derivative q) * D x := by
    intro q
    induction q using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq, add_mul]
    | monomial k c =>
      have hc : D (algebraMap A M c) = 0 := hA _ c.2
      rw [Polynomial.aeval_monomial, Polynomial.derivative_monomial, Polynomial.aeval_monomial,
        Derivation.leibniz, Derivation.leibniz_pow, hc, smul_zero, add_zero]
      simp only [smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast]
      ring
  obtain ⟨q, hqPos2, hq⟩ := hx
  by_contra hCoeff2
  have ex : ∃ d, ∃ q : Polynomial A, q ≠ 0 ∧ Polynomial.aeval x q = 0 ∧ q.natDegree = d :=
    ⟨_, q, hqPos2, hq, rfl⟩
  obtain ⟨r, hr0, hr, hrd⟩ := Nat.find_spec ex
  have hDerivative : Polynomial.aeval x (Polynomial.derivative r) = 0 := by
    have h := key r
    rw [hr, map_zero] at h
    exact (mul_eq_zero.1 h.symm).resolve_right hCoeff2
  by_cases h0 : r.natDegree = 0
  · rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.aeval_C] at hr
    have hc : r.coeff 0 = 0 := Subtype.ext hr
    exact hr0 (by rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hc, map_zero])
  · have hNonzero : Polynomial.derivative r ≠ 0 := fun h => h0 (Polynomial.natDegree_eq_zero_of_derivative_eq_zero h)
    exact Nat.find_min ex (by rw [← hrd]; exact Polynomial.natDegree_derivative_lt h0) ⟨_, hNonzero, hDerivative, rfl⟩

private theorem is_algebraic_of_alg_of_size {ι : Type} {g : ℕ} {y : ι → M}
    (hy : AlgebraicIndependent ℚ y) {a : M} (ha : AlgOfSize2 g y a) :
    IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) a := by
  obtain ⟨H, hHNonneg, -, hH⟩ := ha
  by_contra hna
  have hind : AlgebraicIndependent ℚ fun o : Option ι => o.elim a y :=
    AlgebraicIndependent.option_iff.2 ⟨hy, hna⟩
  have hMapEq12 : MvPolynomial.map (algebraMap ℤ ℚ) H = 0 :=
    (algebraicIndependent_iff.1 hind) _ (by rw [MvPolynomial.aeval_map_algebraMap]; exact hH)
  exact hHNonneg (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (by simpa using hMapEq12))

private theorem aeval_ne_zero_of_algebraic_independent7 {ι : Type} {x : ι → M} (hx : AlgebraicIndependent ℚ x) {Q : MvPolynomial ι ℤ}
    (hQ : Q ≠ 0) : aeval x Q ≠ 0 := by
  intro h
  have hMapEq12 : MvPolynomial.map (algebraMap ℤ ℚ) Q = 0 :=
    (algebraicIndependent_iff.1 hx) _ (by rw [MvPolynomial.aeval_map_algebraMap]; exact h)
  exact hQ (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (by simpa using hMapEq12))

private theorem derivation_vanishes_earlier_vars {n : ℕ} {D : Fin n → Derivation ℚ M M} {t : Fin n → M}
    (ht : AlgebraicIndependent ℚ t) (hD : isDualDerivationBasis D t) {i j : Fin n} (hij : i ≤ j) {s : ℕ} {x : M}
    (hx : AlgOfSize2 s (fun l : Set.Iio i => t l) x) : D j x = 0 := by
  let C : Subalgebra ℚ M :=
    { carrier := {y | D j y = 0}
      mul_mem' := fun {a b} (ha : D j a = 0) (hb : D j b = 0) => by
        show D j (a * b) = 0
        rw [Derivation.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
      one_mem' := (D j).map_one_eq_zero
      add_mem' := fun {a b} (ha : D j a = 0) (hb : D j b = 0) => by
        show D j (a + b) = 0
        rw [map_add, ha, hb, add_zero]
      zero_mem' := map_zero (D j)
      algebraMap_mem' := fun r => (D j).map_algebraMap r }
  have hle : Algebra.adjoin ℚ (Set.range fun l : Set.Iio i => t l) ≤ C := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨l, rfl⟩
    show D j (t l) = 0
    rw [hD j l, if_neg (lt_of_lt_of_le (Set.mem_Iio.1 l.2) hij).ne']
  exact derivation_eq_zero_of_is_algebraic7 (D j) _ (fun a ha => hle ha)
    (is_algebraic_of_alg_of_size (ht.comp _ Subtype.val_injective) hx)

end DerivationExtension2

section Taylor
variable {M : Type} [Field M] [CharZero M]

private theorem mul_lt_mul_right_of_ne_zero5 {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {a b c : Γ} (h : a < b)
    (hc : c ≠ 0) : a * c < b * c := by
  refine lt_of_not_ge fun hle => ?_
  have h' := mul_le_mul_left hle c⁻¹
  rw [mul_assoc, mul_assoc, mul_inv_cancel₀ hc, mul_one, mul_one] at h'
  exact absurd h (not_lt.2 h')

private theorem valuation_nat_cast_eq_one2 (O : ValuationSubring M) (hq : ∀ q : ℚ, (q : M) ∈ O) {k : ℕ}
    (hk : (k : M) ≠ 0) : O.valuation (k : M) = 1 := by
  have h₁ : O.valuation (k : M) ≤ 1 := (O.valuation_le_one_iff _).2 (by simpa using hq k)
  have h₂ : O.valuation ((k : M)⁻¹) ≤ 1 := (O.valuation_le_one_iff _).2 (by simpa using hq (k : ℚ)⁻¹)
  have h₃ : O.valuation (k : M) * O.valuation ((k : M)⁻¹) = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hk, map_one]
  refine le_antisymm h₁ ?_
  rw [← h₃]
  exact mul_le_of_le_one_right' h₂

private theorem exists_derivative_valuation_le_next_mul (O : ValuationSubring M) (hq : ∀ q : ℚ, (q : M) ∈ O) (F : Polynomial M) (r ξ : M)
    (w : ℕ → M) (hw : ∀ l, ((⇑Polynomial.derivative)^[l] F).eval r = w l) (hξ : ξ ≠ 0)
    (hRoot5 : F.eval (r - ξ) = 0) (h0 : w 0 ≠ 0) (hchain : ∀ l, w l = 0 → w (l + 1) = 0) :
    ∃ l, w l ≠ 0 ∧ O.valuation (w l) ≤ O.valuation (w (l + 1) * ξ) := by
  by_contra hcon
  have hlt : ∀ l, w l ≠ 0 → O.valuation (w (l + 1) * ξ) < O.valuation (w l) :=
    fun l hl => lt_of_not_ge fun h => hcon ⟨l, hl, h⟩
  have hNz2 : O.valuation (w 0) ≠ 0 := (Valuation.ne_zero_iff _).2 h0
  have small : ∀ k, O.valuation (w (k + 1) * ξ ^ (k + 1)) < O.valuation (w 0) := by
    intro k
    induction k with
    | zero => simpa using hlt 0 h0
    | succ k ih =>
      by_cases hk : w (k + 1) = 0
      · rw [hchain _ hk, zero_mul, map_zero]
        exact zero_lt_iff.2 hNz2
      · calc O.valuation (w (k + 1 + 1) * ξ ^ (k + 1 + 1))
            = O.valuation (w (k + 1 + 1) * ξ) * O.valuation (ξ ^ (k + 1)) := by
              rw [← map_mul, pow_succ' ξ (k + 1), mul_assoc]
          _ < O.valuation (w (k + 1)) * O.valuation (ξ ^ (k + 1)) :=
              mul_lt_mul_right_of_ne_zero5 (hlt _ hk) ((Valuation.ne_zero_iff _).2 (pow_ne_zero _ hξ))
          _ = O.valuation (w (k + 1) * ξ ^ (k + 1)) := (map_mul _ _ _).symm
          _ < O.valuation (w 0) := ih
  have hPointwise : ∀ k, O.valuation ((Polynomial.taylor r F).coeff k * (-ξ) ^ k) = O.valuation (w k * ξ ^ k) := by
    intro k
    have hk : (k.factorial : M) * (Polynomial.taylor r F).coeff k = w k := by
      rw [Polynomial.taylor_coeff, ← hw, ← Polynomial.factorial_smul_hasseDeriv, LinearMap.smul_apply,
        Polynomial.eval_smul, nsmul_eq_mul]
    rw [← hk, map_mul, map_mul, map_mul,
      valuation_nat_cast_eq_one2 O hq (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)), one_mul, map_pow, map_pow,
      Valuation.map_neg]
  have hsum := hRoot5
  have hw0 : F.eval r = w 0 := hw 0
  rw [show r - ξ = -ξ + r by ring, ← Polynomial.taylor_eval, Polynomial.eval_eq_sum_range,
    Finset.sum_range_succ', pow_zero, mul_one, Polynomial.taylor_coeff_zero, hw0] at hsum
  have hlt' : O.valuation (∑ k ∈ Finset.range (Polynomial.taylor r F).natDegree,
      (Polynomial.taylor r F).coeff (k + 1) * (-ξ) ^ (k + 1)) < O.valuation (w 0) :=
    O.valuation.map_sum_lt hNz2 fun k _ => (hPointwise (k + 1)).trans_lt (small k)
  have hS := congrArg O.valuation (add_eq_zero_iff_eq_neg.1 hsum)
  rw [Valuation.map_neg] at hS
  rw [hS] at hlt'
  exact lt_irrefl _ hlt'

end Taylor

section Line
variable {M : Type} [Field M] {n : ℕ}

private def specializeExcept (t : Fin n → M) (i : Fin n) : MvPolynomial (Fin n) ℤ →ₐ[ℤ] Polynomial M :=
  aeval (Function.update (fun k => Polynomial.C (t k)) i Polynomial.X)

private theorem eval_specialize_except_eq_aeval_update (t : Fin n → M) (i : Fin n) (x : M) (P : MvPolynomial (Fin n) ℤ) :
    (specializeExcept t i P).eval x = aeval (Function.update t i x) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [specializeExcept]
  | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p k hp =>
    rw [map_mul, Polynomial.eval_mul, hp, map_mul, aeval_X]
    congr 1
    simp only [specializeExcept, aeval_X]
    rcases eq_or_ne k i with rfl | hk
    · simp
    · simp [Function.update_of_ne hk]

private theorem derivative_restrictLine (t : Fin n → M) (i : Fin n) (P : MvPolynomial (Fin n) ℤ) :
    Polynomial.derivative (specializeExcept t i P) = specializeExcept t i (pderiv i P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [specializeExcept]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p k hp =>
    rw [map_mul, Polynomial.derivative_mul, hp, pderiv_mul, map_add, map_mul, map_mul]
    simp only [specializeExcept, aeval_X]
    rcases eq_or_ne k i with rfl | hk
    · simp
    · simp [Function.update_of_ne hk, pderiv_X_of_ne hk]

private theorem iterate_derivative_restrictLine (t : Fin n → M) (i : Fin n) (P : MvPolynomial (Fin n) ℤ) (l : ℕ) :
    (⇑Polynomial.derivative)^[l] (specializeExcept t i P) = specializeExcept t i ((fun Q => pderiv i Q)^[l] P) := by
  induction l with
  | zero => rfl
  | succ l ih => rw [Function.iterate_succ_apply', ih, derivative_restrictLine, Function.iterate_succ_apply']

end Line

private theorem iterate_pderiv_rename {σ τ : Type} {f : σ → τ} (hf : Function.Injective f) (x : σ)
    (P : MvPolynomial σ ℤ) (l : ℕ) :
    (fun Q => pderiv (f x) Q)^[l] (rename f P) = rename f ((fun Q => pderiv x Q)^[l] P) := by
  induction l with
  | zero => rfl
  | succ l ih => rw [Function.iterate_succ_apply', ih, pderiv_rename hf, Function.iterate_succ_apply']

private theorem pderiv_rename_eq_zero_of_not_mem_range8 {σ τ : Type} (f : σ → τ) {j : τ} (hj : ∀ x, f x ≠ j)
    (P : MvPolynomial σ ℤ) : pderiv j (rename f P) = 0 := by
  classical
  refine pderiv_eq_zero_of_notMem_vars fun h => ?_
  obtain ⟨x, -, hx⟩ := Finset.mem_image.1 (vars_rename f P h)
  exact hj x hx

private theorem exists_bounded_pderiv_valuation_estimate {M : Type} [Field M] [CharZero M] (O : ValuationSubring M)
    (hq : ∀ q : ℚ, (q : M) ∈ O)
    {n s : ℕ} {t : Fin n → M} {D : Fin n → Derivation ℚ M M} (ht : AlgebraicIndependent ℚ t) (hD : isDualDerivationBasis D t)
    (i : Fin n) {x : M} (hx : AlgOfSize2 s (fun j : Set.Iio i => t j) x) :
    ∃ p : MvPolynomial (Fin n) ℤ, Bounded2 (s * s + s) p ∧ (∀ j, i < j → pderiv j p = 0) ∧ aeval t p ≠ 0 ∧
      t i - x ≠ 0 ∧ O.valuation (aeval t p) ≤ O.valuation (aeval t (pderiv i p) * (t i - x)) := by
  classical
  obtain ⟨H, hHNonneg, hErrorBound, hH⟩ := hx
  let f : Option (Set.Iio i) → Fin n := fun o => o.elim i Subtype.val
  have hrange : ∀ o, f o ≤ i := by
    rintro (_ | a)
    exacts [le_rfl, (Set.mem_Iio.1 a.2).le]
  have hf : Function.Injective f := by
    rintro (_ | a) (_ | b) h
    · rfl
    · have h' : i = (b : Fin n) := h
      exact absurd (Set.mem_Iio.1 b.2) (by rw [← h']; exact lt_irrefl _)
    · have h' : (a : Fin n) = i := h
      exact absurd (Set.mem_Iio.1 a.2) (by rw [h']; exact lt_irrefl _)
    · exact congrArg some (Subtype.ext h)
  have hQLe2 : aeval t (rename f H) ≠ 0 := by
    rw [aeval_rename]
    exact aeval_ne_zero_of_algebraic_independent7 (ht.comp f hf) hHNonneg
  have hQx : aeval (Function.update t i x) (rename f H) = 0 := by
    have heq : Function.update t i x ∘ f = fun o => o.elim x fun j : Set.Iio i => t j := by
      funext o
      rcases o with _ | a
      · simp [f]
      · simp [f, Function.update_of_ne (ne_of_lt (Set.mem_Iio.1 a.2))]
    rw [aeval_rename, heq]
    exact hH
  have hξ : t i - x ≠ 0 := by
    intro h
    have h' := hQx
    rw [← sub_eq_zero.1 h, Function.update_eq_self] at h'
    exact hQLe2 h'
  obtain ⟨l, hLowerBound, hl⟩ := exists_derivative_valuation_le_next_mul O hq (specializeExcept t i (rename f H)) (t i) (t i - x)
    (fun l => aeval t ((fun P => pderiv i P)^[l] (rename f H)))
    (fun l => by rw [iterate_derivative_restrictLine, eval_specialize_except_eq_aeval_update, Function.update_eq_self]) hξ
    (by rw [sub_sub_cancel, eval_specialize_except_eq_aeval_update]; exact hQx) hQLe2
    (fun l hl => by
      beta_reduce at hl ⊢
      rw [Function.iterate_succ_apply', ← dual_derivation_aeval_eq_pderiv hD, hl, map_zero])
  have hIterate : (fun P => pderiv i P)^[l] (rename f H) = rename f ((fun P => pderiv none P)^[l] H) :=
    iterate_pderiv_rename hf none H l
  refine ⟨(fun P => pderiv i P)^[l] (rename f H), bounded_iterate_pderiv2 (bounded_rename57 f hErrorBound) i l,
    fun j hij => ?_, hLowerBound, hξ, ?_⟩
  · rw [hIterate]
    exact pderiv_rename_eq_zero_of_not_mem_range8 f (fun o => (lt_of_le_of_lt (hrange o) hij).ne) _
  · beta_reduce at hl
    rwa [Function.iterate_succ_apply'] at hl

end ValuationPivot

open ValuationPivot in
theorem valuation_pivot_exists : EffectiveTranscendence.ValuationPivot := by
  intro M _ _ O n s t α D hq ht hD hTriangle
  classical
  choose p hpb hpz hPoint4 hξ hvAux6 using fun i => exists_bounded_pderiv_valuation_estimate O hq ht hD i (hTriangle i)
  have hα : ∀ i j, i ≤ j → D j (α i) = 0 := fun i j hij => derivation_vanishes_earlier_vars ht hD hij (hTriangle i)
  have hCoordEq3 : LogJacobianBounds.logJacobian2 D (t - α) = ∏ i, (t i - α i)⁻¹ := by
    unfold LogJacobianBounds.logJacobian2
    rw [Matrix.det_of_isLowerTriangular]
    · refine Finset.prod_congr rfl fun i _ => ?_
      simp [hD i i, hα i i le_rfl]
    · intro i j hij
      have hij' : i < j := OrderDual.toDual_lt_toDual.1 hij
      simp [hD j i, hα i j hij'.le, hij'.ne']
  have hJPow : LogJacobianBounds.logJacobian2 D (fun i => aeval t (p i)) =
      ∏ i, aeval t (pderiv i (p i)) / aeval t (p i) := by
    unfold LogJacobianBounds.logJacobian2
    rw [Matrix.det_of_isLowerTriangular]
    · refine Finset.prod_congr rfl fun i _ => ?_
      simp [dual_derivation_aeval_eq_pderiv hD]
    · intro i j hij
      have hij' : i < j := OrderDual.toDual_lt_toDual.1 hij
      simp [dual_derivation_aeval_eq_pderiv hD, hpz i j hij']
  refine ⟨?_, p, hpb, ?_⟩
  · rw [hCoordEq3]
    exact Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero (hξ i)
  · have hsplit : ∏ i, aeval t (pderiv i (p i)) / aeval t (p i) =
        (∏ i, (t i - α i)⁻¹) * ∏ i, aeval t (pderiv i (p i)) * (t i - α i) / aeval t (p i) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      field_simp [hξ i, hPoint4 i]
    rw [hCoordEq3, hJPow, hsplit, map_mul]
    refine le_mul_of_one_le_right' ?_
    rw [map_prod]
    refine Finset.one_le_prod' fun i _ => ?_
    have hb : O.valuation (aeval t (p i)) ≠ 0 := (Valuation.ne_zero_iff _).2 (hPoint4 i)
    calc (1 : _) = O.valuation (aeval t (p i)) * (O.valuation (aeval t (p i)))⁻¹ := (mul_inv_cancel₀ hb).symm
      _ ≤ O.valuation (aeval t (pderiv i (p i)) * (t i - α i)) * (O.valuation (aeval t (p i)))⁻¹ :=
          mul_le_mul_left (hvAux6 i) _
      _ = _ := by rw [map_div₀, div_eq_mul_inv]

end ArithmeticCore.EffectiveTranscendence
