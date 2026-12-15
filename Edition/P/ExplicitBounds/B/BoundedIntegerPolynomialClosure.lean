/- Reading edition
Develops the absolute coefficient sum of integer multivariate polynomials and proves that
bounded degree-and-coefficient polynomials are closed under sums, products, powers,
derivatives, renaming, substitution, determinants, and variable splitting.
-/

import P.Vojta.E.EffectiveAlgebraicSizeReductions

namespace ArithBounds.EffectiveChain

open MvPolynomial ArithmeticCore.V.Vojta

variable {σ τ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}

private def coeffAbsSum (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem coeffAbsSum_eq_sum_of_support_subset {S : Finset (σ →₀ ℕ)} (h : P.support ⊆ S) :
    coeffAbsSum P = ∑ m ∈ S, (P.coeff m).natAbs :=
  Finset.sum_subset h fun m _ hm => by rw [notMem_support_iff.mp hm, Int.natAbs_zero]

private theorem coeffAbsSum_add_le (P Q : MvPolynomial σ ℤ) :
    coeffAbsSum (P + Q) ≤ coeffAbsSum P + coeffAbsSum Q := by
  classical
  rw [coeffAbsSum_eq_sum_of_support_subset support_add,
    coeffAbsSum_eq_sum_of_support_subset (Finset.subset_union_left (s₂ := Q.support)),
    coeffAbsSum_eq_sum_of_support_subset (Finset.subset_union_right (s₁ := P.support)),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using Int.natAbs_add_le (P.coeff m) (Q.coeff m)

private theorem coeffAbsSum_neg (P : MvPolynomial σ ℤ) : coeffAbsSum (-P) = coeffAbsSum P := by
  simp [coeffAbsSum]

private theorem coeffAbsSum_monomial (m : σ →₀ ℕ) (c : ℤ) :
    coeffAbsSum (monomial m c) = c.natAbs := by
  classical
  rw [coeffAbsSum, support_monomial]
  split_ifs with h <;> simp [h]

private theorem coeffAbsSum_one : coeffAbsSum (1 : MvPolynomial σ ℤ) = 1 := by
  rw [← C_1, C_apply, coeffAbsSum_monomial, Int.natAbs_one]

private theorem coeffAbsSum_sum_le {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    coeffAbsSum (∑ j ∈ s, f j) ≤ ∑ j ∈ s, coeffAbsSum (f j) :=
  Finset.le_sum_of_subadditive coeffAbsSum (by simp [coeffAbsSum]) coeffAbsSum_add_le s f

private theorem coeffAbsSum_mul_le (P Q : MvPolynomial σ ℤ) :
    coeffAbsSum (P * Q) ≤ coeffAbsSum P * coeffAbsSum Q := by
  calc coeffAbsSum (P * Q)
      = coeffAbsSum (∑ a ∈ P.support, ∑ b ∈ Q.support,
          monomial (a + b) (P.coeff a * Q.coeff b)) := by
        conv_lhs => rw [P.as_sum, Q.as_sum]
        simp_rw [Finset.sum_mul, Finset.mul_sum, monomial_mul_monomial]
    _ ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support, (P.coeff a * Q.coeff b).natAbs :=
        (coeffAbsSum_sum_le _ _).trans <| Finset.sum_le_sum fun a _ =>
          (coeffAbsSum_sum_le _ _).trans_eq (Finset.sum_congr rfl fun b _ => coeffAbsSum_monomial _ _)
    _ = coeffAbsSum P * coeffAbsSum Q := by
        simp only [coeffAbsSum, Int.natAbs_mul, Finset.sum_mul_sum]

private theorem coeffAbsSum_prod_le {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    coeffAbsSum (∏ j ∈ s, f j) ≤ ∏ j ∈ s, coeffAbsSum (f j) :=
  Finset.le_prod_of_submultiplicative coeffAbsSum coeffAbsSum_one.le coeffAbsSum_mul_le s f

private theorem coeffAbsSum_pow_le (P : MvPolynomial σ ℤ) (k : ℕ) :
    coeffAbsSum (P ^ k) ≤ coeffAbsSum P ^ k := by
  simpa using coeffAbsSum_prod_le (Finset.range k) fun _ => P

private theorem coeffAbsSum_le_of_injective {P : MvPolynomial τ ℤ} {R : MvPolynomial σ ℤ}
    {e : (τ →₀ ℕ) → σ →₀ ℕ} (he : Function.Injective e) (h : ∀ d, P.coeff d = R.coeff (e d)) :
    coeffAbsSum P ≤ coeffAbsSum R := by
  classical
  calc coeffAbsSum P = ∑ m ∈ P.support.image e, (R.coeff m).natAbs := by
        rw [Finset.sum_image fun a _ b _ hab => he hab]
        exact Finset.sum_congr rfl fun d _ => by rw [h]
    _ ≤ coeffAbsSum R := Finset.sum_le_sum_of_subset fun m hm => by
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hm
        rw [mem_support_iff, ← h]
        exact mem_support_iff.mp hd

private theorem card_support_le_coeffAbsSum (P : MvPolynomial σ ℤ) :
    P.support.card ≤ coeffAbsSum P := by
  rw [Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun m hm => Int.natAbs_pos.mpr (mem_support_iff.mp hm)

private theorem aeval_monomial_degree_coeff_bound {b : ℕ} (f : σ → MvPolynomial τ ℤ)
    (hf : ∀ i, Bounded2 b (f i)) (m : σ →₀ ℕ) (c : ℤ) :
    (aeval f (monomial m c)).totalDegree ≤ b * m.sum (fun _ e => e) ∧
      coeffAbsSum (aeval f (monomial m c)) ≤ c.natAbs * 2 ^ (b * m.sum fun _ e => e) := by
  have hSumSupport : (m.sum fun _ e => e) = ∑ i ∈ m.support, m i := rfl
  rw [aeval_monomial, algebraMap_eq, Finsupp.prod, hSumSupport, Finset.mul_sum]
  constructor
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    refine (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    exact (totalDegree_pow _ _).trans (by rw [mul_comm b]; exact Nat.mul_le_mul_left _ (hf i).1)
  · refine (coeffAbsSum_mul_le _ _).trans ?_
    rw [C_apply, coeffAbsSum_monomial, ← Finset.prod_pow_eq_pow_sum]
    refine Nat.mul_le_mul_left _ ((coeffAbsSum_prod_le _ _).trans ?_)
    refine Finset.prod_le_prod fun i _ => (coeffAbsSum_pow_le _ _).trans ?_
    rw [pow_mul]
    exact Nat.pow_le_pow_left (hf i).2 _

private theorem sumAlgEquiv_monomial (m : σ ⊕ τ →₀ ℕ) (c : ℤ) :
    sumAlgEquiv ℤ σ τ (monomial m c) =
      monomial (m.comapDomain Sum.inl Sum.inl_injective.injOn)
        (monomial (m.comapDomain Sum.inr Sum.inr_injective.injOn) c) := by
  simp only [sumAlgEquiv, AlgEquiv.trans_apply, ← single_eq_monomial]
  rw [AddMonoidAlgebra.domCongr_single, AddMonoidAlgebra.curryAlgEquiv_single]
  rfl

private theorem coeff_coeff_sumAlgEquiv (R : MvPolynomial (σ ⊕ τ) ℤ) (a : σ →₀ ℕ)
    (b : τ →₀ ℕ) : ((sumAlgEquiv ℤ σ τ R).coeff a).coeff b = R.coeff (a.sumElim b) := by
  classical
  induction R using MvPolynomial.induction_on' with
  | monomial m c =>
    have key : m = a.sumElim b ↔ m.comapDomain Sum.inl Sum.inl_injective.injOn = a ∧
        m.comapDomain Sum.inr Sum.inr_injective.injOn = b := by
      constructor
      · rintro rfl
        constructor <;> ext <;> simp
      · rintro ⟨rfl, rfl⟩
        ext (i | i) <;> simp
    rw [sumAlgEquiv_monomial, coeff_monomial]
    by_cases h1 : m.comapDomain Sum.inl Sum.inl_injective.injOn = a <;>
      by_cases h2 : m.comapDomain Sum.inr Sum.inr_injective.injOn = b <;>
      simp [key, h1, h2, coeff_monomial]
  | add p q hp hq => simp [hp, hq]

private theorem optionEquivLeft_rename_some (p : MvPolynomial σ ℤ) :
    optionEquivLeft ℤ σ (rename some p) = Polynomial.C p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, optionEquivLeft_X_some]

private theorem eq_sum_rename_mul_pow (R : MvPolynomial (Option σ) ℤ) {n : ℕ}
    (hn : (optionEquivLeft ℤ σ R).natDegree < n) :
    R = ∑ k ∈ Finset.range n, rename some ((optionEquivLeft ℤ σ R).coeff k) * X none ^ k := by
  apply (optionEquivLeft ℤ σ).injective
  simp only [map_sum, map_mul, map_pow, optionEquivLeft_rename_some, optionEquivLeft_X_none]
  exact Polynomial.as_sum_range_C_mul_X_pow' _ hn

theorem _root_.ArithmeticCore.V.Vojta.Bounded2.mono (hP : Bounded2 g P) (h : g ≤ g') : Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

theorem _root_.ArithmeticCore.V.Vojta.Bounded2.monomial2 (m : σ →₀ ℕ) (c : ℤ) (hm : (m.sum fun _ e => e) ≤ g)
    (hc : c.natAbs ≤ 2 ^ g) : Bounded2 g (MvPolynomial.monomial m c) :=
  ⟨(totalDegree_monomial_le m c).trans hm, (coeffAbsSum_monomial m c).trans_le hc⟩

theorem _root_.ArithmeticCore.V.Vojta.Bounded2.zero6 (g : ℕ) : Bounded2 g (0 : MvPolynomial σ ℤ) := by
  simp [Bounded2]

theorem _root_.ArithmeticCore.V.Vojta.Bounded2.one2 (g : ℕ) : Bounded2 g (1 : MvPolynomial σ ℤ) :=
  ⟨by simp, coeffAbsSum_one.trans_le Nat.one_le_two_pow⟩

theorem _root_.ArithmeticCore.V.Vojta.Bounded2.X (i : σ) : Bounded2 1 (MvPolynomial.X i : MvPolynomial σ ℤ) :=
  Bounded2.monomial2 _ _ (by simp) (by simp)

theorem _root_.ArithmeticCore.V.Vojta.Bounded2.C {m : ℤ} (hm : m.natAbs ≤ 2 ^ g) :
    Bounded2 g (MvPolynomial.C m : MvPolynomial σ ℤ) :=
  Bounded2.monomial2 _ _ (by simp) hm

theorem _root_.ArithmeticCore.V.Vojta.Bounded2.neg2 (hP : Bounded2 g P) : Bounded2 g (-P) :=
  ⟨(totalDegree_neg P).trans_le hP.1, (coeffAbsSum_neg P).trans_le hP.2⟩

theorem _root_.ArithmeticCore.V.Vojta.Bounded2.add (hP : Bounded2 g P) (hQ : Bounded2 g Q) :
    Bounded2 (g + 1) (P + Q) := by
  refine ⟨(totalDegree_add _ _).trans (max_le (hP.1.trans g.le_succ) (hQ.1.trans g.le_succ)),
    (coeffAbsSum_add_le P Q).trans ?_⟩
  have := hP.2
  have := hQ.2
  rw [pow_succ]
  unfold coeffAbsSum
  omega

theorem _root_.ArithmeticCore.V.Vojta.Bounded2.mul (hP : Bounded2 g P) (hQ : Bounded2 g' Q) :
    Bounded2 (g + g') (P * Q) :=
  ⟨(totalDegree_mul _ _).trans (Nat.add_le_add hP.1 hQ.1),
    (coeffAbsSum_mul_le _ _).trans ((Nat.mul_le_mul hP.2 hQ.2).trans_eq (pow_add _ _ _).symm)⟩

theorem _root_.ArithmeticCore.V.Vojta.Bounded2.pow (hP : Bounded2 g P) (k : ℕ) : Bounded2 (k * g) (P ^ k) := by
  refine ⟨(totalDegree_pow P k).trans (Nat.mul_le_mul_left k hP.1),
    (coeffAbsSum_pow_le P k).trans ((Nat.pow_le_pow_left hP.2 k).trans_eq ?_)⟩
  rw [← pow_mul, mul_comm]

theorem _root_.ArithmeticCore.V.Vojta.Bounded2.pderiv2 (hP : Bounded2 g P) (i : σ) :
    Bounded2 (2 * g) (MvPolynomial.pderiv i P) := by
  have hsum : MvPolynomial.pderiv i P =
      ∑ m ∈ P.support, MvPolynomial.monomial (m - Finsupp.single i 1) (P.coeff m * (m i : ℤ)) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
    exact Finset.sum_congr rfl fun m _ => pderiv_monomial
  rw [hsum]
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
    refine (totalDegree_monomial_le _ _).trans ((Finsupp.degree_mono tsub_le_self).trans ?_)
    exact (le_totalDegree hm).trans (hP.1.trans (by omega))
  · refine (coeffAbsSum_sum_le _ _).trans ?_
    calc ∑ m ∈ P.support,
          coeffAbsSum (MvPolynomial.monomial (m - Finsupp.single i 1) (P.coeff m * (m i : ℤ)))
        ≤ ∑ m ∈ P.support, (P.coeff m).natAbs * g := Finset.sum_le_sum fun m hm => by
          rw [coeffAbsSum_monomial, Int.natAbs_mul, Int.natAbs_natCast]
          exact Nat.mul_le_mul_left _
            ((monomial_le_degreeOf i hm).trans ((degreeOf_le_totalDegree P i).trans hP.1))
      _ = coeffAbsSum P * g := Finset.sum_mul .. |>.symm
      _ ≤ 2 ^ g * 2 ^ g := Nat.mul_le_mul hP.2 Nat.lt_two_pow_self.le
      _ = 2 ^ (2 * g) := by rw [two_mul, pow_add]

theorem _root_.ArithmeticCore.V.Vojta.Bounded2.rename (f : σ → τ) (hP : Bounded2 g P) :
    Bounded2 g (MvPolynomial.rename f P) := by
  refine ⟨(totalDegree_rename_le f P).trans hP.1, le_trans ?_ hP.2⟩
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (coeffAbsSum_sum_le _ _).trans_eq (Finset.sum_congr rfl fun m _ => ?_)
  rw [rename_monomial, coeffAbsSum_monomial]

theorem _root_.ArithmeticCore.V.Vojta.Bounded2.card_support_le (hP : Bounded2 g P) : P.support.card ≤ 2 ^ g :=
  (card_support_le_coeffAbsSum P).trans hP.2

theorem _root_.ArithmeticCore.V.Vojta.Bounded2.aeval (hP : Bounded2 g P) (f : σ → MvPolynomial τ ℤ)
    (hf : ∀ i, Bounded2 g' (f i)) : Bounded2 (g + g * g') (MvPolynomial.aeval f P) := by
  have hsum : MvPolynomial.aeval f P =
      ∑ m ∈ P.support, MvPolynomial.aeval f (MvPolynomial.monomial m (P.coeff m)) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
  have hm : ∀ m ∈ P.support, g' * (m.sum fun _ e => e) ≤ g * g' := fun m hm => by
    rw [mul_comm g]
    exact Nat.mul_le_mul_left _ ((le_totalDegree hm).trans hP.1)
  rw [hsum]
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hmem => ?_)
    exact ((aeval_monomial_degree_coeff_bound f hf m _).1.trans (hm m hmem)).trans (Nat.le_add_left _ _)
  · refine (coeffAbsSum_sum_le _ _).trans ?_
    calc ∑ m ∈ P.support, coeffAbsSum (MvPolynomial.aeval f (MvPolynomial.monomial m (P.coeff m)))
        ≤ ∑ m ∈ P.support, (P.coeff m).natAbs * 2 ^ (g * g') :=
          Finset.sum_le_sum fun m hmem => (aeval_monomial_degree_coeff_bound f hf m _).2.trans
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos (hm m hmem)))
      _ = coeffAbsSum P * 2 ^ (g * g') := Finset.sum_mul .. |>.symm
      _ ≤ 2 ^ (g + g * g') := (Nat.mul_le_mul_right _ hP.2).trans_eq (pow_add _ _ _).symm

theorem _root_.ArithmeticCore.V.Vojta.Bounded2.sum2 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, Bounded2 g (f i)) : Bounded2 (g + s.card) (∑ i ∈ s, f i) := by
  refine ⟨(totalDegree_finsetSum _ _).trans
    (Finset.sup_le fun i hi => (hf i hi).1.trans (Nat.le_add_right _ _)),
    (coeffAbsSum_sum_le _ _).trans ?_⟩
  calc ∑ i ∈ s, coeffAbsSum (f i) ≤ s.card * 2 ^ g := Finset.sum_le_card_nsmul _ _ _ fun i hi =>
        (hf i hi).2
    _ ≤ 2 ^ s.card * 2 ^ g := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
    _ = 2 ^ (g + s.card) := by rw [pow_add, mul_comm]

theorem _root_.ArithmeticCore.V.Vojta.Bounded2.prod4 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, Bounded2 g (f i)) : Bounded2 (s.card * g) (∏ i ∈ s, f i) := by
  refine ⟨(totalDegree_finsetProd _ _).trans ?_, (coeffAbsSum_prod_le _ _).trans ?_⟩
  · exact Finset.sum_le_card_nsmul _ _ _ fun i hi => (hf i hi).1
  · calc ∏ i ∈ s, coeffAbsSum (f i) ≤ ∏ _i ∈ s, 2 ^ g := Finset.prod_le_prod fun i hi => (hf i hi).2
      _ = 2 ^ (s.card * g) := by rw [Finset.prod_const, ← pow_mul, mul_comm]

theorem _root_.ArithmeticCore.V.Vojta.Bounded2.det [Fintype τ] [DecidableEq τ]
    (M : Matrix τ τ (MvPolynomial σ ℤ)) (hM : ∀ i j, Bounded2 g (M i j)) :
    Bounded2 (Fintype.card τ * (g + Fintype.card τ)) M.det := by
  set n := Fintype.card τ
  have hSignedProductBound (p : Equiv.Perm τ) : Bounded2 (n * g) (Equiv.Perm.sign p • ∏ i, M (p i) i) := by
    have hProductBound := Bounded2.prod4 Finset.univ (fun i => M (p i) i) fun i _ => hM _ _
    rcases Int.units_eq_one_or (Equiv.Perm.sign p) with h | h
    · simpa [h] using hProductBound
    · simpa [h] using hProductBound.neg2
  rw [Matrix.det_apply]
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun p _ =>
    (hSignedProductBound p).1.trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))),
    (coeffAbsSum_sum_le _ _).trans ?_⟩
  calc ∑ p : Equiv.Perm τ, coeffAbsSum (Equiv.Perm.sign p • ∏ i, M (p i) i)
      ≤ n.factorial * 2 ^ (n * g) :=
        (Finset.sum_le_card_nsmul _ _ _ fun p _ => (hSignedProductBound p).2).trans_eq
          (by rw [Finset.card_univ, Fintype.card_perm, smul_eq_mul])
    _ ≤ 2 ^ (n * n) * 2 ^ (n * g) := by
        refine Nat.mul_le_mul_right _ ((Nat.factorial_le_pow n).trans ?_)
        rw [pow_mul]
        exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le n
    _ = 2 ^ (n * (g + n)) := by rw [← pow_add, mul_add, add_comm]

theorem _root_.ArithmeticCore.V.Vojta.Bounded2.coeff_sumAlgEquiv (R : MvPolynomial (σ ⊕ τ) ℤ)
    (hR : Bounded2 g R) (a : σ →₀ ℕ) : Bounded2 g ((sumAlgEquiv ℤ σ τ R).coeff a) := by
  refine ⟨Finset.sup_le fun b hb => ?_,
    (coeffAbsSum_le_of_injective (e := a.sumElim) ?_ (coeff_coeff_sumAlgEquiv R a)).trans hR.2⟩
  · have hmem : a.sumElim b ∈ R.support := by
      rw [mem_support_iff, ← coeff_coeff_sumAlgEquiv]
      exact mem_support_iff.mp hb
    refine le_trans ?_ ((le_totalDegree hmem).trans hR.1)
    rw [Finsupp.sum_sumElim]
    exact Nat.le_add_left _ _
  · intro b b' h
    ext i
    simpa using DFunLike.congr_fun h (Sum.inr i)

theorem _root_.ArithmeticCore.V.Vojta.Bounded2.optionEquivLeft2 (R : MvPolynomial (Option σ) ℤ)
    (hR : Bounded2 g R) : UnivariateCoefficientBound g (optionEquivLeft ℤ σ R) := by
  refine ⟨?_, fun k => ⟨(totalDegree_coeff_optionEquivLeft_le (p := R) (i := k)).trans hR.1,
    (coeffAbsSum_le_of_injective (e := fun d => d.optionElim k) ?_
      fun d => optionEquivLeft_coeff_coeff (p := R) (m := k) (d := d)).trans hR.2⟩⟩
  · rw [natDegree_optionEquivLeft]
    exact (degreeOf_le_totalDegree R none).trans hR.1
  · intro d d' h
    ext i
    simpa using DFunLike.congr_fun h (some i)

theorem _root_.ArithmeticCore.V.Vojta.Bounded2.of_optionEquivLeft (R : MvPolynomial (Option σ) ℤ)
    (hR : UnivariateCoefficientBound g (optionEquivLeft ℤ σ R)) : Bounded2 (2 * g + 1) R := by
  rw [eq_sum_rename_mul_pow R (n := g + 1) (Nat.lt_succ_of_le hR.1)]
  have hX (k : ℕ) : coeffAbsSum (MvPolynomial.X none ^ k : MvPolynomial (Option σ) ℤ) = 1 := by
    rw [X_pow_eq_monomial, coeffAbsSum_monomial, Int.natAbs_one]
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun k hk => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X_pow]
    have := (totalDegree_rename_le some _).trans (hR.2 k).1
    have := Finset.mem_range.mp hk
    omega
  · refine (coeffAbsSum_sum_le _ _).trans ?_
    calc ∑ k ∈ Finset.range (g + 1), coeffAbsSum
          (MvPolynomial.rename some ((optionEquivLeft ℤ σ R).coeff k) * MvPolynomial.X none ^ k)
        ≤ ∑ _k ∈ Finset.range (g + 1), 2 ^ g := Finset.sum_le_sum fun k _ =>
          (coeffAbsSum_mul_le _ _).trans (by rw [hX, mul_one]; exact ((hR.2 k).rename some).2)
      _ = (g + 1) * 2 ^ g := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      _ ≤ 2 ^ (g + 1) * 2 ^ g := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
      _ = 2 ^ (2 * g + 1) := by rw [← pow_add]; ring_nf

theorem polynomial_bound_properties_hold2 : PolynomialBoundProperties := fun _ _ _ _ _ _ =>
  ⟨fun h hP => hP.mono h, .zero6 _, .X, fun _ => .C, .neg2, .add, .mul, .pow, .pderiv2,
    fun hP f => hP.rename f, Bounded2.card_support_le, Bounded2.aeval,
    fun s f hf => ⟨.sum2 s f hf, .prod4 s f hf⟩, fun M hM => .det M hM,
    Bounded2.coeff_sumAlgEquiv, Bounded2.optionEquivLeft2,
    Bounded2.of_optionEquivLeft⟩

theorem _root_.ArithmeticCore.V.Vojta.UnivariateCoefficientBound.mono {q : Polynomial (MvPolynomial σ ℤ)}
    (hq : UnivariateCoefficientBound g q) (h : g ≤ g') : UnivariateCoefficientBound g' q :=
  ⟨hq.1.trans h, fun k => (hq.2 k).mono h⟩

theorem _root_.ArithmeticCore.V.Vojta.HasSmallPolynomialRelation.mono {F : Type} [CommRing F] {t : σ → F} {e e' : ℕ}
    (ht : HasSmallPolynomialRelation e t) (h : e ≤ e') : HasSmallPolynomialRelation e' t :=
  let ⟨H, hH, hb, hz⟩ := ht; ⟨H, hH, hb.mono h, hz⟩

theorem _root_.ArithmeticCore.V.Vojta.AlgOfSize2.mono {K : Type} [CommRing K] {y : τ → K} {x : K}
    (hx : AlgOfSize2 g y x) (h : g ≤ g') : AlgOfSize2 g' y x :=
  HasSmallPolynomialRelation.mono hx h

theorem _root_.ArithmeticCore.V.Vojta.QuotOfSize2.mono {K : Type} [CommRing K] {w : τ → K} {x : K}
    (hx : QuotOfSize2 g w x) (h : g ≤ g') : QuotOfSize2 g' w x :=
  let ⟨a, b, ha, hb, hNonzero, he⟩ := hx; ⟨a, b, ha.mono h, hb.mono h, hNonzero, he⟩

theorem _root_.ArithmeticCore.V.Vojta.IndependentParameterField.StructuralData.mono (E : IndependentParameterField)
    {ι : Type} [Fintype ι] {w : ι → E.K}
    (hw : E.StructuralData g w) (h : g ≤ g') : E.StructuralData g' w :=
  ⟨hw.1.trans h, hw.2.1.trans h, fun l => (hw.2.2 l).mono h⟩

end ArithBounds.EffectiveChain
