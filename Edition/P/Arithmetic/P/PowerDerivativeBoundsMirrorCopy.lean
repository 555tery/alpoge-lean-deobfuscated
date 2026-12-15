/- Reading edition
Duplicates the power derivative bound development, deriving that derivatives of high
powers of a weight-bounded jet polynomial with large-weight derivatives stay inside
span-times-weight submodules, from Frobenius coefficient divisibility.
-/

import P.Arithmetic.A.ArithmeticModelsAndWittPolynomialInputs
import P.CoordinateModels.W.WittTaylorOperatorsAndTranslation
import P.CoordinateModels.W.WittAdditionPullbackVariables

section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.UniformSelection.IsSplitGadget.PowerDerivativeBounds
open AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.UniformSelection.WittPolynomialInputs

theorem exists_smul_of_pow_coeff_ne_zero {p : ℕ} [Fact p.Prime] {R σ : Type} [CommRing R]
    [CharP R p] (k : ℕ)
    (Y : MvPolynomial σ R) {J : σ →₀ ℕ} (h : (Y ^ p ^ k).coeff J ≠ 0) : ∃ m, J = p ^ k • m := by
  classical
  rw [Y.as_sum, sum_pow_char_pow] at h
  simp only [monomial_pow, coeff_sum, coeff_monomial] at h
  obtain ⟨m, -, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  by_cases e : p ^ k • m = J
  · exact ⟨m, e.symm⟩
  · exact absurd (if_neg e) hm

theorem submodule_mul_le_mul2 {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    {M N P Q : Submodule R A}
    (h₁ : M ≤ P) (h₂ : N ≤ Q) : M * N ≤ P * Q :=
  Submodule.mul_le.2 fun _ hm _ hn => Submodule.mul_mem_mul (h₁ hm) (h₂ hn)

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ι : Type}

theorem unit_index_weight_nonneg (a : WittMultiIndex fun _ : ι => n) : 0 ≤ indexWeight p 1 a :=
  indexWeight_nonneg (fun _ => zero_le_one) a

theorem pow_mul_scaled_weight_eq (hn : 0 < n) (j : ℕ) :
    (p : ℝ) ^ (n - 1) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) = (p : ℝ) ^ j := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have e : (p : ℝ) ^ n = (p : ℝ) ^ (n - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel hn]
  rw [e, pow_succ, mul_div_assoc', div_eq_iff (mul_ne_zero (pow_ne_zero _ hp0) hp0)]
  ring

theorem weight_pos_of_ne_zero3 (hn : 0 < n) {m : WittMultiIndex fun _ : ι => n} (hm : m ≠ 0) :
    1 ≤ (p : ℝ) ^ (n - 1) * indexWeight p 1 m := by
  obtain ⟨v, hmv⟩ : ∃ v, m v ≠ 0 := by
    by_contra h
    push_neg at h
    exact hm (Finsupp.ext h)
  have hle : Finsupp.single v 1 ≤ m := Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hmv)
  have hs : indexWeight p 1 (Finsupp.single v 1 : WittMultiIndex fun _ : ι => n) =
      (p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ n := by
    simp [indexWeight, Finsupp.weight_single, coordWeight]
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  rw [← add_tsub_cancel_of_le hle, multiIndexWeight_add, hs, mul_add, pow_mul_scaled_weight_eq hn]
  have h1 : (1 : ℝ) ≤ (p : ℝ) ^ v.1.2 := one_le_pow₀ hp1
  have h2 : 0 ≤ (p : ℝ) ^ (n - 1) * indexWeight p 1 (m - Finsupp.single v 1) :=
    mul_nonneg (pow_nonneg (by linarith) _) (unit_index_weight_nonneg _)
  linarith

theorem weight_of_frobenius_deriv_ne_zero [CharP K p] (hn : 0 < n) (Z : CoordPolynomial K fun _ : ι => n)
    {J : WittMultiIndex fun _ : ι => n}
    (hIndexJ : J ≠ 0) (h : D p K J (Z ^ p ^ (n - 1)) ≠ 0) : 1 ≤ indexWeight p 1 J := by
  rw [diff_eq_coeff_addition_pullback, map_pow] at h
  obtain ⟨m, rfl⟩ := exists_smul_of_pow_coeff_ne_zero (n - 1) _ h
  have hm : m ≠ 0 := by
    rintro rfl
    exact hIndexJ (smul_zero _)
  have e : indexWeight p 1 (p ^ (n - 1) • m) = (p : ℝ) ^ (n - 1) * indexWeight p 1 m := by
    rw [indexWeight, map_nsmul, nsmul_eq_mul]
    push_cast
    rfl
  rw [e]
  exact weight_pos_of_ne_zero3 hn hm

theorem weight_at_most_mono32 {γ γ' : ℝ} (h : γ ≤ γ') :
    weightAtMost p (fun _ : ι => n) K 1 γ ≤ weightAtMost p (fun _ : ι => n) K 1 γ' :=
  fun _ hQ => mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 hQ a ha).trans h

theorem eval_map_weight_bound {σ : Type} (φ : WittVector p K →+* CoordPolynomial K fun _ : ι => n)
    (hφ : ∀ a, φ a ∈ weightAtMost p (fun _ : ι => n) K 1 0) (x : σ → CoordPolynomial K fun _ : ι => n) {δ : ℝ} (hδ : 0 ≤ δ)
    (hx : ∀ l, x l ∈ weightAtMost p (fun _ : ι => n) K 1 δ) (F : MvPolynomial σ (WittVector p K)) :
    eval₂Hom φ x F ∈ weightAtMost p (fun _ : ι => n) K 1 (F.totalDegree * δ) := by
  classical
  have hsum : eval₂Hom φ x F = ∑ s ∈ F.support, eval₂Hom φ x (monomial s (F.coeff s)) := by
    conv_lhs => rw [F.as_sum]
    rw [map_sum]
  rw [hsum]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [eval₂Hom_monomial]
  have hProdBound : ∀ t : Finset σ, (∏ i ∈ t, x i ^ s i) ∈ weightAtMost p (fun _ : ι => n) K 1
      (((∑ i ∈ t, s i : ℕ) : ℝ) * δ) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty, Finset.sum_empty, Nat.cast_zero, zero_mul]
      simpa using hφ 1
    | insert i t hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, Nat.cast_add, add_mul]
      exact mul_mem_weightAtMost (pow_mem_weight_le (hx i) (s i)) ih
  refine weight_at_most_mono32 ?_ (mul_mem_weightAtMost (hφ (F.coeff s)) (hProdBound s.support))
  rw [zero_add]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (le_totalDegree hs)) hδ

theorem eval_witt_coeff_zero_pow_mem_weight_at_most2 [CharP K p] (hn : 0 < n)
    (F : MvPolynomial ι (WittVector p K)) {c : ℕ}
    (hF : F.totalDegree ≤ c) :
    (evalWittPolynomial p K (wittVariables p (fun _ : ι => n) K) F).coeff 0 ^ p ^ (n - 1) ∈ weightAtMost p
        (fun _ : ι => n) K 1 c := by
  classical
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hx : ∀ l, WittVector.constantCoeff (wittVariables p (fun _ : ι => n) K l) ∈
      weightAtMost p (fun _ : ι => n) K 1 ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n) := fun l => by
    refine mem_weightAtMost_iff.2 fun a ha => ?_
    rw [show WittVector.constantCoeff (wittVariables p (fun _ : ι => n) K l) =
        (wittVariables p (fun _ : ι => n) K l).coeff 0 from rfl,
      AdditionPullback.wittVariables_coeff (h := hn), support_X, Finset.mem_singleton] at ha
    subst ha
    rw [indexWeight, Finsupp.weight_single]
    simp [coordWeight, AdditionPullback.mkCoord]
  have hφ : ∀ a, (WittVector.constantCoeff.comp
      (WittVector.map (algebraMap K (CoordPolynomial K fun _ : ι => n)))) a ∈
      weightAtMost p (fun _ : ι => n) K 1 0 := fun a => by
    refine mem_weightAtMost_iff.2 fun m hm => ?_
    rw [RingHom.comp_apply, show ∀ y : WittVector p (CoordPolynomial K fun _ : ι => n),
        WittVector.constantCoeff y = y.coeff 0
      from fun _ => rfl, WittVector.map_coeff, MvPolynomial.algebraMap_eq, mem_support_iff,
          coeff_C] at hm
    split_ifs at hm with h0
    · subst h0
      simp [indexWeight]
    · exact absurd rfl hm
  have hF' := eval_map_weight_bound _ hφ _ (by positivity) hx F
  rw [← comp_eval₂Hom] at hF'
  refine weight_at_most_mono32 ?_ (pow_mem_weight_le hF' (p ^ (n - 1)))
  rw [Nat.cast_pow, mul_left_comm, pow_mul_scaled_weight_eq hn 0, pow_zero, mul_one]
  exact_mod_cast hF

variable [Fintype ι] [DecidableEq ι]

theorem mul_mem_submodule_mul_weight_at_most6 {N : Submodule K (CoordPolynomial K fun _ : ι =>
    n)} {x y : CoordPolynomial K fun _ : ι => n} {γ δ : ℝ}
    (hx : x ∈ N * weightAtMost p (fun _ : ι => n) K 1 γ) (hy : y ∈ weightAtMost p (fun _ : ι => n) K 1 δ) :
    x * y ∈ N * weightAtMost p (fun _ : ι => n) K 1 (γ + δ) := by
  have h := Submodule.mul_mem_mul hx hy
  rw [mul_assoc] at h
  exact submodule_mul_le_mul2 le_rfl (Submodule.mul_le.2 fun a ha b hb => mul_mem_weightAtMost ha hb) h

theorem mul_mem_span_mul {s t x : CoordPolynomial K fun _ : ι => n}
    {M : Submodule K (CoordPolynomial K fun _ : ι => n)}
    (hx : x ∈ Submodule.span K {s} * M) : t * x ∈ Submodule.span K {t * s} * M := by
  have h := Submodule.mul_mem_mul (Submodule.mem_span_singleton_self t) hx
  rwa [← mul_assoc, Submodule.span_mul_span, Set.singleton_mul_singleton] at h

theorem mem_weightAtMost_one {y : CoordPolynomial K fun _ : ι => n} {γ : ℝ} (hy : y ∈ weightAtMost p (fun _ : ι => n) K 1 γ) :
    y ∈ Submodule.span K {(1 : CoordPolynomial K fun _ : ι => n)} * weightAtMost p (fun _ : ι => n) K 1 γ := by
  have h := Submodule.mul_mem_mul (Submodule.mem_span_singleton_self (1 : CoordPolynomial K fun _ : ι => n)) hy
  rwa [one_mul] at h

theorem mem_mul_weight_le {s t : CoordPolynomial K fun _ : ι => n} {γ δ : ℝ}
    (ht : t ∈ weightAtMost p (fun _ : ι => n) K 1 δ) :
    Submodule.span K {s * t} * weightAtMost p (fun _ : ι => n) K 1 γ ≤
      Submodule.span K {s} * weightAtMost p (fun _ : ι => n) K 1 (δ + γ) := by
  rw [← Set.singleton_mul_singleton, ← Submodule.span_mul_span, mul_assoc]
  exact submodule_mul_le_mul2 le_rfl (Submodule.mul_le.2 fun a ha b hb =>
    mul_mem_weightAtMost ((Submodule.span_le.2 (Set.singleton_subset_iff.2 ht)) ha) hb)

variable {g : CoordPolynomial K fun _ : ι => n} {c : ℕ}

theorem deriv_pow_mem_span_scaled (hg : g ∈ weightAtMost p (fun _ : ι => n) K 1 c)
    (hD : ∀ J : WittMultiIndex fun _ : ι => n, J ≠ 0 → D p K J g ≠ 0 → 1 ≤ indexWeight p 1 J) :
    ∀ (N k : ℕ) (I : WittMultiIndex fun _ : ι => n), k ≤ N → indexWeight p 1 I < k + 1 →
      D p K I (g ^ N) ∈ Submodule.span K {g ^ (N - k)} * weightAtMost p (fun _ : ι => n) K 1 (c * k) := by
  intro N
  induction N with
  | zero =>
    intro k I hk _
    obtain rfl : k = 0 := by omega
    rw [pow_zero, Nat.cast_zero, mul_zero]
    have h1 : (1 : CoordPolynomial K fun _ : ι => n) ∈ weightAtMost p (fun _ : ι => n) K 1 0 := by simpa using pow_mem_weight_le hg 0
    exact mem_weightAtMost_one (weight_at_most_mono32 (sub_le_self _ (unit_index_weight_nonneg I)) (deriv_mem_weightedDegLe I h1))
  | succ N ih =>
    intro k I hk hI
    rw [pow_succ', diff_mul]
    refine Submodule.sum_mem _ fun q hq => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
    have hIndexWeightEq : indexWeight p 1 I = indexWeight p 1 q.1 + indexWeight p 1 q.2 := by rw [← hq, multiIndexWeight_add]
    by_cases h0 : q.1 = 0
    · have h2 : q.2 = I := by rw [← hq, h0, zero_add]
      rw [h0, h2, D_zero, Module.End.one_apply]
      rcases Nat.lt_or_ge k (N + 1) with hk' | hk'
      · have h3 := mul_mem_span_mul     (t := g) (ih k I (by omega) hI)
        rwa [← pow_succ', show N - k + 1 = N + 1 - k by omega] at h3
      · obtain rfl : k = N + 1 := by omega
        rw [Nat.sub_self, pow_zero]
        refine mem_weightAtMost_one         (weight_at_most_mono32 ?_ (mul_mem_weightAtMost hg (deriv_mem_weightedDegLe I
            (pow_mem_weight_le hg N))))
        have := unit_index_weight_nonneg        (p := p) I
        push_cast
        nlinarith
    · by_cases hz : D p K q.1 g = 0
      · rw [hz, zero_mul]
        exact Submodule.zero_mem _
      · have h1 := hD q.1 h0 hz
        have h2 := unit_index_weight_nonneg (p := p) q.2
        have hOneLeK : 1 ≤ k := by
          have : (0 : ℝ) < k := by linarith
          have : 0 < k := by exact_mod_cast this
          omega
        have hI2 : indexWeight p 1 q.2 < ((k - 1 : ℕ) : ℝ) + 1 := by
          rw [Nat.cast_sub hOneLeK, Nat.cast_one]
          linarith
        have h4 := ih (k - 1) q.2 (by omega) hI2
        rw [show N - (k - 1) = N + 1 - k by omega] at h4
        have h5 := mul_mem_submodule_mul_weight_at_most6 h4 (deriv_mem_weightedDegLe q.1 hg)
        have hle : (c : ℝ) * ((k - 1 : ℕ) : ℝ) + ((c : ℝ) - indexWeight p 1 q.1) ≤ c * k := by
          rw [Nat.cast_sub hOneLeK, Nat.cast_one]
          linarith [show (c : ℝ) * ((k : ℝ) - 1) = c * k - c by ring]
        rw [mul_comm (D p K q.1 g)]
        exact submodule_mul_le_mul2 le_rfl (weight_at_most_mono32 hle) h5

theorem derivative_weight_bound_aux (hg : g ∈ weightAtMost p (fun _ : ι => n) K 1 c)
    (hD : ∀ J : WittMultiIndex fun _ : ι => n, J ≠ 0 → D p K J g ≠ 0 → 1 ≤ indexWeight p 1 J) (a e : ℕ) (b : ℝ)
    {A : CoordPolynomial K fun _ : ι => n} (hA : A ∈ weightAtMost p (fun _ : ι => n) K 1 b) (I : WittMultiIndex fun _ : ι => n)
    (hI : indexWeight p 1 I < e) :
    D p K I (g ^ (a + e) * A) ∈ Submodule.span K {g ^ a} * weightAtMost p (fun _ : ι => n) K 1
        (b + c * e) := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := by
    have h0 : (0 : ℝ) < e := lt_of_le_of_lt (unit_index_weight_nonneg I) hI
    have : 0 < e := by exact_mod_cast h0
    exact ⟨e - 1, by omega⟩
  rw [diff_mul]
  refine Submodule.sum_mem _ fun q hq => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
  have hIndexWeightEq : indexWeight p 1 I = indexWeight p 1 q.1 + indexWeight p 1 q.2 := by rw [← hq, multiIndexWeight_add]
  have h0 := unit_index_weight_nonneg (p := p) q.2
  have hNormLt : indexWeight p 1 q.1 < k + 1 := by push_cast at hI; linarith
  have h1 := deriv_pow_mem_span_scaled hg hD (a + (k + 1)) k q.1 (by omega) hNormLt
  rw [show a + (k + 1) - k = a + 1 by omega, pow_succ] at h1
  have h3 := mul_mem_submodule_mul_weight_at_most6 (mem_mul_weight_le hg h1) (deriv_mem_weightedDegLe q.2 hA)
  refine submodule_mul_le_mul2 le_rfl (weight_at_most_mono32 ?_) h3
  push_cast
  linarith [show (c : ℝ) * ((k : ℝ) + 1) = c * k + c by ring]

theorem derivative_weight_lower_bound (hg : g ∈ weightAtMost p (fun _ : ι => n) K 1 c)
    (hD : ∀ J : WittMultiIndex fun _ : ι => n, J ≠ 0 → D p K J g ≠ 0 → 1 ≤ indexWeight p 1 J)
    (A : CoordPolynomial K fun _ : ι => n) :
    ∀ (e : ℕ) (I : WittMultiIndex fun _ : ι => n), indexWeight p 1 I < e →
      g ^ e * D p K I A ∈ Submodule.span K
          {x | ∃ I', indexWeight p 1 I' ≤ indexWeight p 1 I ∧ x = D p K I' (g * A)} *
        weightAtMost p (fun _ : ι => n) K 1 (c * e) := by
  intro e
  induction e with
  | zero =>
    intro I hI
    exact absurd hI (not_lt.2 (by rw [Nat.cast_zero]; exact unit_index_weight_nonneg (p := p) I))
  | succ e ih =>
    intro I hI
    have key := diff_mul (p := p) I g A
    have hmem : ((0 : WittMultiIndex fun _ : ι => n), I) ∈ Finset.HasAntidiagonal.antidiagonal I :=
      Finset.HasAntidiagonal.mem_antidiagonal.2 (zero_add I)
    rw [← Finset.add_sum_erase _ _ hmem] at key
    dsimp only at key
    rw [D_zero, Module.End.one_apply] at key
    have hEq := eq_sub_of_add_eq key.symm
    rw [pow_succ, mul_assoc, hEq, mul_sub, Finset.mul_sum]
    refine Submodule.sub_mem _ ?_ (Submodule.sum_mem _ fun q hq => ?_)
    · rw [mul_comm (g ^ e)]
      refine Submodule.mul_mem_mul (Submodule.subset_span (show D p K I (g * A) ∈
        {x | ∃ I', indexWeight p 1 I' ≤ indexWeight p 1 I ∧ x = D p K I' (g * A)} from ⟨I, le_rfl, rfl⟩))
            (weight_at_most_mono32 ?_ (pow_mem_weight_le hg e))
      push_cast
      nlinarith
    · obtain ⟨hqNe, hq⟩ := Finset.mem_erase.1 hq
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
      have hIndexWeightEq : indexWeight p 1 I = indexWeight p 1 q.1 + indexWeight p 1 q.2 := by rw [← hq, multiIndexWeight_add]
      have h0 : q.1 ≠ 0 := by
        intro h
        apply hqNe
        have h2 : q.2 = I := by rw [← hq, h, zero_add]
        exact Prod.ext h h2
      by_cases hz : D p K q.1 g = 0
      · rw [hz, zero_mul, mul_zero]
        exact Submodule.zero_mem _
      · have h1 := hD q.1 h0 hz
        have h4 := ih q.2 (by push_cast at hI; linarith)
        have h5 : Submodule.span K {x | ∃ I', indexWeight p 1 I' ≤ indexWeight p 1 q.2 ∧ x = D p K I' (g * A)} ≤
            Submodule.span K {x | ∃ I', indexWeight p 1 I' ≤ indexWeight p 1 I ∧ x = D p K I' (g * A)} :=
          Submodule.span_mono fun x ⟨I', hI', hx⟩ => ⟨I', by linarith, hx⟩
        rw [show g ^ e * (D p K q.1 g * D p K q.2 A) = (g ^ e * D p K q.2 A) * D p K q.1 g by ring]
        refine submodule_mul_le_mul2 le_rfl (weight_at_most_mono32 ?_)
          (mul_mem_submodule_mul_weight_at_most6 (submodule_mul_le_mul2 h5 le_rfl h4) (deriv_mem_weightedDegLe q.1 hg))
        push_cast
        linarith [show (c : ℝ) * ((e : ℝ) + 1) = c * e + c by ring]

end
end ArithmeticCore.UniformSelection.IsSplitGadget.PowerDerivativeBounds

open ArithmeticCore.UniformSelection.IsSplitGadget.PowerDerivativeBounds AuxiliaryTheory.CoordinateModels.WittPolynomials in
theorem ArithmeticCore.UniformSelection.IsSplitGadget.wittLift_degree : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ),
    ArithmeticCore.UniformSelection.WittPolynomialInputs.HasPowerDerivativeBounds p K n := by
  intro p _ K _ _ n ι _ F c e A I hn hF hI g
  classical
  have hg : g ∈ weightAtMost p (fun _ : ι => n) K 1 c := eval_witt_coeff_zero_pow_mem_weight_at_most2 hn F hF
  have hD : ∀ J : WittMultiIndex fun _ : ι => n, J ≠ 0 → D p K J g ≠ 0 → 1 ≤ indexWeight p 1 J :=
    fun J hIndexJ h => weight_of_frobenius_deriv_ne_zero hn _ hIndexJ h
  refine ⟨?_, fun a b hA => derivative_weight_bound_aux hg hD a e b hA I hI⟩
  have h := derivative_weight_lower_bound hg hD A e I hI
  rwa [← Nat.cast_mul] at h
