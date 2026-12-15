/- Reading edition
Defines simultaneous bounds on univariate degree and multivariate coefficients and proves
explicit estimates for arithmetic operations, differentiation, and remainders modulo monic
polynomials.
-/

module
public import P.Vojta.M.MonicRemainderCoefficientBounds
public import P.Arithmetic.C.CoeffAbsSumSubmultiplicative
public import P.Arithmetic.C.CoeffAbsSumSubadditive
public import P.Arithmetic.B.BoundedPolynomialProducts

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated.PolynomialSizeArithmetic
open Polynomial ArithmeticCore.V.Vojta
open ArithmeticCore.Heights6.ExplicitInequalities2.Sized2 (coeffAbsSum coeffAbsSum_mul_le3 coeffAbsSum_add_subadditive)

variable {σ : Type}

def Sized2 (d b : ℕ) (F : (MvPolynomial σ ℤ)[X]) : Prop := F.natDegree ≤ d ∧ ∀ k, Bounded2 b (F.coeff k)

theorem bounded_mono133 {b b' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded2 b P) (hb : b ≤ b') : Bounded2 b' P :=
  ⟨h.1.trans hb, h.2.trans (Nat.pow_le_pow_right (by norm_num) hb)⟩

theorem bounded_zero5 (b : ℕ) : Bounded2 b (0 : MvPolynomial σ ℤ) := ⟨by simp, by simp⟩

theorem bounded_add5 {b : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded2 b P) (hQ : Bounded2 b Q) :
    Bounded2 (b + 1) (P + Q) := by
  refine ⟨(MvPolynomial.totalDegree_add P Q).trans (max_le (hP.1.trans (Nat.le_succ _)) (hQ.1.trans (Nat.le_succ _))),
    ?_⟩
  have h := coeffAbsSum_add_subadditive P Q
  have hP2 : coeffAbsSum P ≤ 2 ^ b := hP.2
  have hQCoeff : coeffAbsSum Q ≤ 2 ^ b := hQ.2
  show coeffAbsSum (P + Q) ≤ 2 ^ (b + 1)
  rw [pow_succ]
  omega

theorem bounded_neg4 {b : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 b P) : Bounded2 b (-P) := by
  refine ⟨by rw [MvPolynomial.totalDegree_neg]; exact hP.1, ?_⟩
  simpa [MvPolynomial.support_neg] using hP.2

theorem bounded_sub5 {b : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded2 b P) (hQ : Bounded2 b Q) :
    Bounded2 (b + 1) (P - Q) := by
  rw [sub_eq_add_neg]
  exact bounded_add5 hP (bounded_neg4 hQ)

theorem bounded_mul7 {b b' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded2 b P) (hQ : Bounded2 b' Q) :
    Bounded2 (b + b') (P * Q) :=
  ArithmeticCore.Heights6.ExplicitInequalities2.Sized2.ProductBoundFromSubmultiplicativity.bounded_mul44 coeffAbsSum_mul_le3 hP hQ

theorem bounded_sum7 {ι : Type} (s : Finset ι) {b : ℕ} (f : ι → MvPolynomial σ ℤ) (hf : ∀ i ∈ s, Bounded2 b (f i)) :
    Bounded2 (b + s.card) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using bounded_zero5 b
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, ← add_assoc]
    have h1 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have h2 := bounded_mono133 (hf a (Finset.mem_insert_self a s)) (Nat.le_add_right b s.card)
    exact bounded_add5 h2 h1

theorem sized_mono {d d' b b' : ℕ} {F : (MvPolynomial σ ℤ)[X]} (h : Sized2 d b F) (hd : d ≤ d') (hb : b ≤ b') :
    Sized2 d' b' F := ⟨h.1.trans hd, fun k => bounded_mono133 (h.2 k) hb⟩

theorem sized_C {b : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 b P) : Sized2 0 b (C P) := by
  refine ⟨by simp, fun k => ?_⟩
  rw [coeff_C]
  split_ifs
  · exact hP
  · exact bounded_zero5 b

theorem sized_X (b : ℕ) : Sized2 1 b (X : (MvPolynomial σ ℤ)[X]) := by
  refine ⟨natDegree_X_le, fun k => ?_⟩
  rw [coeff_X]
  split_ifs
  · exact ⟨by simp, by simpa using Nat.one_le_two_pow⟩
  · exact bounded_zero5 b

theorem sized_add {d b : ℕ} {F G : (MvPolynomial σ ℤ)[X]} (hF : Sized2 d b F) (hG : Sized2 d b G) :
    Sized2 d (b + 1) (F + G) :=
  ⟨(natDegree_add_le F G).trans (max_le hF.1 hG.1), fun k => by rw [coeff_add]; exact bounded_add5 (hF.2 k) (hG.2 k)⟩

theorem sized_neg {d b : ℕ} {F : (MvPolynomial σ ℤ)[X]} (hF : Sized2 d b F) : Sized2 d b (-F) :=
  ⟨by rw [natDegree_neg]; exact hF.1, fun k => by rw [coeff_neg]; exact bounded_neg4 (hF.2 k)⟩

theorem sized_sub {d b : ℕ} {F G : (MvPolynomial σ ℤ)[X]} (hF : Sized2 d b F) (hG : Sized2 d b G) :
    Sized2 d (b + 1) (F - G) := by
  rw [sub_eq_add_neg]
  exact sized_add hF (sized_neg hG)

theorem sized_sum {ι : Type} (s : Finset ι) {d b : ℕ} (f : ι → (MvPolynomial σ ℤ)[X])
    (hf : ∀ i ∈ s, Sized2 d b (f i)) : Sized2 d (b + s.card) (∑ i ∈ s, f i) := by
  refine ⟨natDegree_sum_le_of_forall_le s f fun i hi => (hf i hi).1, fun k => ?_⟩
  rw [finsetSum_coeff]
  exact bounded_sum7 s _ fun i hi => (hf i hi).2 k

theorem sized_mul {d d' b b' : ℕ} {F G : (MvPolynomial σ ℤ)[X]} (hF : Sized2 d b F) (hG : Sized2 d' b' G) :
    Sized2 (d + d') (b + b' + (d + 1)) (F * G) := by
  refine ⟨natDegree_mul_le.trans (Nat.add_le_add hF.1 hG.1), fun k => ?_⟩
  rw [coeff_mul]
  have h : Bounded2 (b + b' + ((Finset.HasAntidiagonal.antidiagonal k).filter (fun x : ℕ × ℕ => x.1 ≤ d)).card)
      (∑ x ∈ (Finset.HasAntidiagonal.antidiagonal k).filter (fun x : ℕ × ℕ => x.1 ≤ d), F.coeff x.1 * G.coeff x.2) :=
    bounded_sum7 _ _ fun x _ => bounded_mul7 (hF.2 _) (hG.2 _)
  have hsum : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal k, F.coeff x.1 * G.coeff x.2 =
      ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal k).filter (fun x : ℕ × ℕ => x.1 ≤ d), F.coeff x.1 * G.coeff x.2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs with hx
    · rfl
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hF.1 (not_le.mp hx)), zero_mul]
  rw [hsum]
  refine bounded_mono133 h (Nat.add_le_add_left ?_ _)
  calc ((Finset.HasAntidiagonal.antidiagonal k).filter (fun x : ℕ × ℕ => x.1 ≤ d)).card
      ≤ (Finset.range (d + 1)).card := by
        refine Finset.card_le_card_of_injOn Prod.fst (fun x hx => ?_) (fun x hx y hy hxy => ?_)
        · simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx
          simp [Nat.lt_succ_of_le hx.2]
        · simp only [Finset.coe_filter, Finset.HasAntidiagonal.mem_antidiagonal, Set.mem_ofPred_eq] at hx hy
          ext
          · exact hxy
          · omega
    _ = d + 1 := Finset.card_range _

theorem sized_pow {d b : ℕ} {F : (MvPolynomial σ ℤ)[X]} (hF : Sized2 d b F) (k : ℕ) :
    Sized2 (k * d) (k * (b + (k + 1) * (d + 1))) (F ^ k) := by
  induction k with
  | zero =>
    simp only [zero_mul]
    refine ⟨by simp, fun j => ?_⟩
    rw [pow_zero, coeff_one]
    split_ifs
    · exact ArithmeticCore.Heights6.ExplicitInequalities2.Sized2.ProductBoundFromSubmultiplicativity.bounded_one
    · exact bounded_zero5 0
  | succ k ih =>
    rw [pow_succ]
    refine sized_mono (sized_mul ih hF) (by ring_nf; omega) ?_
    nlinarith

theorem sized_derivative {d b : ℕ} {F : (MvPolynomial σ ℤ)[X]} (hF : Sized2 d b F) :
    Sized2 d (b + d) (derivative F) := by
  refine ⟨(natDegree_derivative_le F).trans ((Nat.sub_le _ _).trans hF.1), fun k => ?_⟩
  rw [coeff_derivative]
  by_cases hk : k + 1 ≤ d
  · have h := hF.2 (k + 1)
    refine ⟨?_, ?_⟩
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [show ((k : MvPolynomial σ ℤ) + 1) = MvPolynomial.C ((k : ℤ) + 1) by simp,
        MvPolynomial.totalDegree_C]
      have := h.1
      omega
    · rw [show F.coeff (k + 1) * ((k : MvPolynomial σ ℤ) + 1) = ((k : ℤ) + 1) • F.coeff (k + 1) by
        rw [zsmul_eq_mul]; push_cast; ring]
      have h2 : coeffAbsSum (F.coeff (k + 1)) ≤ 2 ^ b := h.2
      show coeffAbsSum (((k : ℤ) + 1) • F.coeff (k + 1)) ≤ 2 ^ (b + d)
      have hs : coeffAbsSum (((k : ℤ) + 1) • F.coeff (k + 1)) ≤ (k + 1) * coeffAbsSum (F.coeff (k + 1)) := by
        unfold coeffAbsSum
        rw [Finset.mul_sum]
        refine (Finset.sum_le_sum_of_subset_of_nonneg (MvPolynomial.support_smul) (fun _ _ _ => Nat.zero_le _)).trans
          (Finset.sum_le_sum fun a _ => ?_)
        rw [MvPolynomial.coeff_smul, smul_eq_mul, Int.natAbs_mul]
        exact Nat.mul_le_mul_right _ (by omega)
      have hKSuccLe : k + 1 ≤ 2 ^ d := hk.trans (Nat.lt_two_pow_self).le
      calc _ ≤ (k + 1) * coeffAbsSum (F.coeff (k + 1)) := hs
        _ ≤ 2 ^ d * 2 ^ b := Nat.mul_le_mul hKSuccLe h2
        _ = 2 ^ (b + d) := by rw [pow_add, mul_comm]
  · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hF.1 (by omega)), zero_mul]
    exact bounded_zero5 _

theorem sized_mod_by_monic {g d D b : ℕ} {W F : (MvPolynomial σ ℤ)[X]} (hW : W.Monic) (hWs : Sized2 d g W)
    (hF : Sized2 D b F) : Sized2 d (b + (g + 1) * D + (D + 2)) (F %ₘ W) := by
  classical
  have hsplit : F %ₘ W = ∑ k ∈ Finset.range (D + 1), C (F.coeff k) * (X ^ k %ₘ W) := by
    conv_lhs => rw [F.as_sum_range' (D + 1) (Nat.lt_succ_of_le hF.1)]
    rw [← modByMonicHom_apply, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [modByMonicHom_apply, ← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, smul_modByMonic, smul_eq_C_mul]
  rw [hsplit]
  have hTermsBounded : ∀ k ∈ Finset.range (D + 1), Sized2 d (b + (g + 1) * D + 1) (C (F.coeff k) * (X ^ k %ₘ W)) := by
    intro k hk
    have hk' : k ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    refine ⟨?_, fun j => ?_⟩
    · refine natDegree_C_mul_le _ _ |>.trans ?_
      by_cases hOneLeW4 : W = 1
      · subst hOneLeW4; simp
      · exact (natDegree_modByMonic_le _ hW).trans hWs.1
    · rw [coeff_C_mul]
      have h1 := ArithmeticCore.V.Vojta.Size2.bounded_coeff_pow_mod_by_monic σ g k W hW (fun i => hWs.2 i) j
      refine bounded_mono133 (bounded_mul7 (hF.2 k) h1) ?_
      have : (g + 1) * k ≤ (g + 1) * D := Nat.mul_le_mul_left _ hk'
      omega
  have := sized_sum _ _ hTermsBounded
  rw [Finset.card_range] at this
  exact sized_mono this le_rfl (by omega)

end ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated.PolynomialSizeArithmetic
