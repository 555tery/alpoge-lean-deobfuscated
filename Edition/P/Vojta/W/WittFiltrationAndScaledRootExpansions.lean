/- Reading edition
Establishes weighted Witt filtration laws, derives a coordinate formula for polynomial
evaluation and proves scaled root expansion identities using Hasse derivatives.
-/

import P.Vojta.T.TeichmullerClearingAndRootSummation
import Q.AdditionalResults.T.TeichmullerScalingAndFilteredWitt
import Mathlib

section

noncomputable section
namespace ArithmeticCore.V.PeriodRepresentation
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

section additionLawsExistIff
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {η S : Type} [CommRing S] [Algebra K S]
  (x : η → WittVector p S)

theorem eval_space_monotone : Monotone (evalSpace p K n x) := fun _ _ hab =>
  Submodule.map_mono fun _ hQ => mem_weightAtMost_iff.2 fun d hd => (mem_weightAtMost_iff.1 hQ d hd).trans hab

theorem algebraMap_mem_filtration (c : K) : algebraMap K S c ∈ evalSpace p K n x 0 := by
  classical
  refine ⟨C c, mem_weightAtMost_iff.2 fun d hd => ?_, ?_⟩
  · rw [mem_support_iff, coeff_C] at hd
    split_ifs at hd with h
    · subst h
      simp [indexWeight]
    · exact absurd rfl hd
  · simp

theorem one_mem_degree_zero : (1 : S) ∈ evalSpace p K n x 0 := by
  simpa using algebraMap_mem_filtration p K n x 1

theorem mul_mem_filtration {a b : ℝ} {y z : S} (hy : y ∈ evalSpace p K n x a)
    (hz : z ∈ evalSpace p K n x b) :
    y * z ∈ evalSpace p K n x (a + b) := by
  obtain ⟨Q, hQ, rfl⟩ := hy
  obtain ⟨R, hR, rfl⟩ := hz
  exact ⟨Q * R, mul_mem_weightAtMost hQ hR, by simp⟩

theorem pow_mem_evaluated_filtration {a : ℝ} {y : S} (hy : y ∈ evalSpace p K n x a) (e : ℕ) :
    y ^ e ∈ evalSpace p K n x (e * a) := by
  induction e with
  | zero => simpa using one_mem_degree_zero p K n x
  | succ e ih =>
    have h := mul_mem_filtration p K n x ih hy
    rw [pow_succ]
    convert h using 2
    push_cast
    ring

theorem sum_mem_filtration {σ : Type} (g : σ → S) (u : σ → ℝ) (hg : ∀ v, g v ∈ evalSpace p K n x (u v))
    (P : MvPolynomial σ K) {k : ℝ} (hP : ∀ d ∈ P.support, Finsupp.weight u d ≤ k) :
    aeval g P ∈ evalSpace p K n x k := by
  classical
  rw [aeval_def, eval₂_eq]
  refine Submodule.sum_mem _ fun d hd => ?_
  rw [← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (eval_space_monotone p K n x (hP d hd) ?_)
  have ht : ∀ t : Finset σ, ∏ i ∈ t, g i ^ d i ∈ evalSpace p K n x (∑ i ∈ t, (d i : ℝ) * u i) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using one_mem_degree_zero p K n x
    | insert i t hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      exact mul_mem_filtration p K n x (pow_mem_evaluated_filtration p K n x (hg i) _) ih
  simpa [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul] using ht d.support

omit [Algebra K S] in
theorem variable_mem_weight_at_most_coord_weight (v : CoordIndex fun _ : η => n) :
    (X v : CoordPolynomial K fun _ : η => n) ∈ weightAtMost p (fun _ : η => n) K 1 (coordWeight p v) :=
  mem_weightAtMost_iff.2 fun d hd => by
    rw [support_X, Finset.mem_singleton] at hd
    subst hd
    simp [indexWeight, Finsupp.weight_single]

theorem weightedSpanBound_generator (l : η) : WittWeightBound p K n x 1 (x l) := fun j hj => by
  rw [one_mul]
  exact ⟨X ⟨(l, j), hj⟩, variable_mem_weight_at_most_coord_weight p K n ⟨(l, j), hj⟩, aeval_X _ _⟩

theorem weightedSpanBound_intCast (m : ℤ) : WittWeightBound p K n x 0 (m : WittVector p S) := fun j _ => by
  rw [← map_intCast (WittVector.map (p := p) (algebraMap K S)) m, WittVector.map_coeff, zero_mul,
      zero_div]
  exact algebraMap_mem_filtration p K n x _

def rescaledEvaluatedFiltration : WittAuxiliary.Filtration2 S where
  F z := (evalSpace p K n x ((z : ℝ) / (p : ℝ) ^ (n - 1))).toAddSubgroup
  one := by simpa using one_mem_degree_zero p K n x
  mul := fun ha hb => by
    have h := mul_mem_filtration p K n x ha hb
    rwa [← add_div, ← Int.cast_add] at h

theorem weightedSpanBound_iff_wittDegreeBound {c : ℕ} {a : WittVector p S} (hn : 0 < n) :
    WittWeightBound p K n x c a ↔ WittAuxiliary.HasWittDegreeBound (rescaledEvaluatedFiltration p K n x) (c : ℤ) (n - 1) a := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have key : ∀ j : ℕ, (c : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n =
      (((c : ℤ) * (p : ℤ) ^ j : ℤ) : ℝ) / (p : ℝ) ^ (n - 1) := by
    intro j
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    push_cast
    rw [div_eq_div_iff (pow_ne_zero _ hp) (pow_ne_zero _ hp)]
    ring
  constructor
  · intro h j hj
    have h' := h j (by omega)
    rw [key] at h'
    exact h'
  · intro h j hj
    rw [key]
    exact h j (by omega)

end additionLawsExistIff

theorem weighted_span_laws : weightedSpanLawsStatement := by
  intro p _ K _ _ n η S _ _ x
  refine ⟨eval_space_monotone p K n x, one_mem_degree_zero p K n x, fun a b y z => mul_mem_filtration p K n x,
    weightedSpanBound_generator p K n x, weightedSpanBound_intCast p K n x, fun c a b ha hb => ?_,
        fun c c' a b ha hb => ?_,
    fun η' y c k hy => ?_⟩
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨fun j hj => absurd hj (Nat.not_lt_zero _), fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    · have ha' := (weightedSpanBound_iff_wittDegreeBound p K n x hn).1 ha
      have hb' := (weightedSpanBound_iff_wittDegreeBound p K n x hn).1 hb
      exact ⟨(weightedSpanBound_iff_wittDegreeBound p K n x hn).2 (ha'.add hb'),
          (weightedSpanBound_iff_wittDegreeBound p K n x hn).2 ha'.neg2⟩
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact fun j hj => absurd hj (Nat.not_lt_zero _)
    · have ha' := (weightedSpanBound_iff_wittDegreeBound p K n x hn).1 ha
      have hb' := (weightedSpanBound_iff_wittDegreeBound p K n x hn).1 hb
      exact (weightedSpanBound_iff_wittDegreeBound p K n x hn).2 ((ha'.mul hb').of_eq2 (Nat.cast_add c c').symm)
  · rintro _ ⟨Q, hQ, rfl⟩
    rw [AlgHom.toLinearMap_apply]
    refine sum_mem_filtration p K n x (fun v : CoordIndex fun _ : η' => n => (y v.1.1).coeff v.1.2)
      (fun v => c * coordWeight p v) (fun v => ?_) Q fun d hd => ?_
    · have h := hy v.1.1 v.1.2 v.2
      rw [mul_div_assoc] at h
      exact h
    · have hw : Finsupp.weight (fun v : CoordIndex fun _ : η' => n => (c : ℝ) * coordWeight p v) d =
          c * indexWeight p 1 d := by
        rw [indexWeight, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum,
            Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        simp only [nsmul_eq_mul, Pi.one_apply, one_mul]
        ring
      rw [hw]
      exact mul_le_mul_of_nonneg_left (mem_weightAtMost_iff.1 hQ d hd) (Nat.cast_nonneg c)

end ArithmeticCore.V.PeriodRepresentation

end

end

section

namespace ArithmeticCore.V.PeriodRepresentation
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials Polynomial

section Witt
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

theorem coeff_iterate_verschiebung_of_lt (z : WittVector p S) {i j : ℕ} (h : i < j) :
    ((⇑WittVector.verschiebung)^[j] z).coeff i = 0 := by
  induction j generalizing i with
  | zero => omega
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    cases i with
    | zero => exact WittVector.verschiebung_coeff_zero _
    | succ i => rw [WittVector.verschiebung_coeff_succ]; exact ih (by omega)

theorem coeff_iterate_verschiebung_self (z : WittVector p S) (j : ℕ) :
    ((⇑WittVector.verschiebung)^[j] z).coeff j = z.coeff 0 := by
  simpa using WittVector.iterate_verschiebung_coeff z j 0

theorem mul_iterate_verschiebung (y d : WittVector p S) (j : ℕ) :
    y * (⇑WittVector.verschiebung)^[j] d =
      (⇑WittVector.verschiebung)^[j] ((⇑WittVector.frobenius)^[j] y * d) := by
  induction j generalizing y d with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply (⇑WittVector.verschiebung) j d, ih,
      Function.iterate_succ_apply' (⇑WittVector.frobenius),
          Function.iterate_succ_apply (⇑WittVector.verschiebung)]
    congr 1
    rw [mul_comm _ d, WittVector.verschiebung_mul_frobenius, mul_comm]

theorem coeff_zero_iterate_frobenius4 [CharP S p] (y : WittVector p S) (j : ℕ) :
    ((⇑WittVector.frobenius)^[j] y).coeff 0 = y.coeff 0 ^ p ^ j := by
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply', WittVector.coeff_frobenius_charP, ih, ← pow_mul,
                   pow_succ]

def wittPrefix (a : WittVector p S) (j : ℕ) : WittVector p S :=
  WittVector.mk p fun i => if i < j then a.coeff i else 0

def wittTail2 (a : WittVector p S) (j : ℕ) : WittVector p S :=
  WittVector.mk p fun i => if i < j then 0 else a.coeff i

theorem witt_prefix_add_tail (a : WittVector p S) (j : ℕ) : wittPrefix a j + wittTail2 a j = a := by
  ext i
  rw [WittVector.coeff_add_of_disjoint]
  · simp only [wittPrefix, wittTail2, WittVector.coeff_mk]; split_ifs <;> simp
  · intro k; simp only [wittPrefix, wittTail2, WittVector.coeff_mk]; split_ifs <;> simp

theorem tail_eq_iterate_verschiebung_shift (a : WittVector p S) (j : ℕ) :
    wittTail2 a j = (⇑WittVector.verschiebung)^[j] ((wittTail2 a j).shift j) :=
  WittVector.eq_iterate_verschiebung fun i hi => by simp [wittTail2, WittVector.coeff_mk, hi]

theorem coeff_add_iterate_verschiebung3 (y e : WittVector p S) (j : ℕ) :
    (y + (⇑WittVector.verschiebung)^[j] e).coeff j = y.coeff j + e.coeff 0 := by
  have hsum : y + (⇑WittVector.verschiebung)^[j] e =
      wittPrefix y j + (⇑WittVector.verschiebung)^[j] ((wittTail2 y j).shift j + e) := by
    rw [iterate_map_add, ← tail_eq_iterate_verschiebung_shift, ← add_assoc, witt_prefix_add_tail]
  rw [hsum, WittVector.coeff_add_of_disjoint, coeff_iterate_verschiebung_self,
      WittVector.add_coeff_zero,
    WittVector.shift_coeff]
  · simp [wittPrefix, wittTail2, WittVector.coeff_mk]
  · intro i
    by_cases hi : i < j
    · exact Or.inr (coeff_iterate_verschiebung_of_lt _ hi)
    · exact Or.inl (by simp [wittPrefix, WittVector.coeff_mk, hi])

theorem eval_coeff_zero_congr (f : (WittVector p S)[X]) {a b : WittVector p S}
    (h : a.coeff 0 = b.coeff 0) :
    (f.eval a).coeff 0 = (f.eval b).coeff 0 := by
  have hp : ∀ m : ℕ, (a ^ m).coeff 0 = (b ^ m).coeff 0 := by
    intro m
    induction m with
    | zero => rw [pow_zero, pow_zero]
    | succ m ih => rw [pow_succ, pow_succ, WittVector.mul_coeff_zero,
                     WittVector.mul_coeff_zero, ih, h]
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [eval_add, eval_add, WittVector.add_coeff_zero,
                       WittVector.add_coeff_zero, hf, hg]
  | monomial m r => rw [eval_monomial, eval_monomial, WittVector.mul_coeff_zero,
                      WittVector.mul_coeff_zero, hp]

theorem eval_coeff_eq_prefix_add_derivative2 [CharP S p] (g : (WittVector p S)[X]) (θ : WittVector p S) {j : ℕ}
    (hj : 0 < j) :
    (g.eval θ).coeff j =
      (g.eval (wittPrefix θ j)).coeff j + ((derivative g).eval θ).coeff 0 ^ p ^ j * θ.coeff j := by
  have hRemainingCoeffZero : (wittTail2 θ j).coeff 0 = 0 := by simp [wittTail2, WittVector.coeff_mk, hj]
  have hd : ((wittTail2 θ j).shift j).coeff 0 = θ.coeff j := by
    simp [WittVector.shift_coeff, wittTail2, WittVector.coeff_mk]
  obtain ⟨k, hk⟩ := binomExpansion g (wittPrefix θ j) (wittTail2 θ j)
  have key : g.eval θ = g.eval (wittPrefix θ j) + (⇑WittVector.verschiebung)^[j]
      ((⇑WittVector.frobenius)^[j] ((derivative g).eval (wittPrefix θ j) + k * wittTail2 θ j) *
        (wittTail2 θ j).shift j) := by
    rw [← mul_iterate_verschiebung, ← tail_eq_iterate_verschiebung_shift]
    conv_lhs => rw [← witt_prefix_add_tail θ j]
    rw [hk]; ring
  have hw : ((derivative g).eval (wittPrefix θ j) + k * wittTail2 θ j).coeff 0 =
      ((derivative g).eval θ).coeff 0 := by
    rw [WittVector.add_coeff_zero, WittVector.mul_coeff_zero, hRemainingCoeffZero, mul_zero, add_zero]
    exact eval_coeff_zero_congr _ (by simp [wittPrefix, WittVector.coeff_mk, hj])
  rw [key, coeff_add_iterate_verschiebung3, WittVector.mul_coeff_zero,
      coeff_zero_iterate_frobenius4, hd, hw]

end Witt

def coefficientBound4 (G c : ℕ) : ℕ → ℕ
  | 0 => c
  | j + 1 => 2 * c + (G + 1) * coefficientBound4 G c j

theorem coefficient_bound_monotone (G c : ℕ) : Monotone (coefficientBound4 G c) :=
  monotone_nat_of_le_succ fun j => by
    show coefficientBound4 G c j ≤ 2 * c + (G + 1) * coefficientBound4 G c j
    nlinarith [Nat.zero_le (coefficientBound4 G c j), Nat.zero_le G]

end ArithmeticCore.V.PeriodRepresentation

end

section

noncomputable section
namespace ArithmeticCore.V.PeriodRepresentation
open Polynomial

variable {S : Type} [CommRing S]

theorem prod_erase_mul_sub {N : ℕ} (Θ : Fin N → S) (ϑ u : S) (i : Fin N) :
    (∏ j ∈ Finset.univ.erase i, (ϑ - Θ j)) * u * (ϑ - Θ i) = (∏ j, (X - C (Θ j))).eval ϑ * u := by
  rw [eval_prod, ← Finset.mul_prod_erase Finset.univ (fun j => eval ϑ (X - C (Θ j)))
      (Finset.mem_univ i)]
  simp only [eval_sub, eval_X, eval_C]
  ring

theorem prod_X_sub_C_comp_X_add_C {ι : Type} (s : Finset ι) (Θ : ι → S) (ϑ : S) :
    (∏ i ∈ s, (X - C (Θ i))).comp (X + C ϑ) = ∏ i ∈ s, (C (ϑ - Θ i) + X) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.prod_cons, mul_comp, ih, sub_comp, X_comp, C_comp, C_sub]
    ring

theorem taylor_eval_scaled (a : S[X]) (M : ℕ) (ha : a.natDegree ≤ M) (ϑ θ e η : S)
    (he : e * (ϑ - θ) = η) :
    e ^ M * a.eval θ = ∑ j : Fin (M + 1),
        (hasseDeriv j a).eval ϑ * (-η) ^ (j : ℕ) * e ^ (M - j) := by
  have h1 : a.eval θ = (taylor ϑ a).eval (θ - ϑ) := by rw [taylor_eval, sub_add_cancel]
  rw [h1, eval_eq_sum_range' (show (taylor ϑ a).natDegree < M + 1 by rw [natDegree_taylor]; omega),
    Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : (j : ℕ) ≤ M := Nat.lt_succ_iff.1 j.2
  rw [taylor_coeff, ← he, show -(e * (ϑ - θ)) = e * (θ - ϑ) by ring, mul_pow,
    show e ^ M = e ^ (M - j) * e ^ (j : ℕ) by rw [← pow_add, Nat.sub_add_cancel hj]]
  ring

theorem coeff_prod_reciprocal_roots {N : ℕ} [IsDomain S] (Θ : Fin N → S) (ϑ u η : S)
    (ε : Fin N → S)
    (hη : (∏ i, (X - C (Θ i))).eval ϑ * u = η) (hε : ∀ i, ε i * (ϑ - Θ i) = η) (h0 : η ≠ 0) (j : ℕ)
    (hj : j < N) :
    (∏ i, (X - C (ε i))).coeff j =
      (-1) ^ (N - j) * (hasseDeriv (N - j) (∏ i, (X - C (Θ i)))).eval ϑ * η ^ (N - j - 1) * u := by
  have hEvalProd : (∏ i, (X - C (Θ i))).eval ϑ = ∏ i, (ϑ - Θ i) := by simp [eval_prod]
  rw [hEvalProd] at hη
  have hDiffProdNeZero : (∏ i, (ϑ - Θ i)) ≠ 0 := by
    rintro h
    exact h0 (by rw [← hη, h, zero_mul])
  have hScaledProdEq : C (∏ i, (ϑ - Θ i)) * ∏ i, (X - C (ε i)) = ∏ i, (C (ϑ - Θ i) * X + C (-η)) := by
    rw [map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← hε i, C_neg, C_mul]
    ring
  have hProdMulCoeff : (∏ i, (ϑ - Θ i)) * (∏ i, (X - C (ε i))).coeff j =
      (∑ A ∈ (Finset.univ : Finset (Fin N)).powerset, if j = A.card then ∏ i ∈ A,
          (ϑ - Θ i) else 0) *
        (-η) ^ (N - j) := by
    rw [← coeff_C_mul, hScaledProdEq, Finset.prod_add, finsetSum_coeff, Finset.sum_mul]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
      ← map_prod C (fun i => ϑ - Θ i) A, ← C_pow, mul_right_comm, ← C_mul, coeff_C_mul_X_pow,
      ← Finset.compl_eq_univ_sdiff, Finset.card_compl, Fintype.card_fin]
    split_ifs with h <;> simp [h]
  have hHasseEval : (hasseDeriv (N - j) (∏ i, (X - C (Θ i)))).eval ϑ =
      ∑ A ∈ (Finset.univ : Finset (Fin N)).powerset, if j = A.card then ∏ i ∈ A,
          (ϑ - Θ i) else 0 := by
    rw [← taylor_coeff, taylor_apply, prod_X_sub_C_comp_X_add_C, Finset.prod_add, finsetSum_coeff]
    refine Finset.sum_congr rfl fun A _ => ?_
    have hA : A.card ≤ N := by simpa using A.card_le_univ
    rw [Finset.prod_const, ← map_prod C (fun i => ϑ - Θ i) A, coeff_C_mul_X_pow,
      ← Finset.compl_eq_univ_sdiff, Finset.card_compl, Fintype.card_fin]
    exact if_congr (by constructor <;> intro h <;> omega) rfl rfl
  obtain ⟨s, h1, h2⟩ : ∃ s : S, (∏ i, (ϑ - Θ i)) * (∏ i, (X - C (ε i))).coeff j =
      s * (-η) ^ (N - j) ∧
      (hasseDeriv (N - j) (∏ i, (X - C (Θ i)))).eval ϑ = s := ⟨_, hProdMulCoeff, hHasseEval⟩
  apply mul_left_cancel₀ hDiffProdNeZero
  obtain ⟨m, hm⟩ : ∃ m, N - j = m + 1 := ⟨N - j - 1, by omega⟩
  rw [h1, h2, show N - j - 1 = m by omega, hm, neg_pow η]
  linear_combination (-(-1 : S) ^ (m + 1) * s * η ^ m) * hη

theorem periodRepresentation_holds : scaledRootExpansionStatement := by
  intro S _ _ N Θ ϑ u W η ε _ h0
  have h1 : ∀ i, ε i * (ϑ - Θ i) = η := fun i => prod_erase_mul_sub Θ ϑ u i
  exact ⟨h1, fun j hj => coeff_prod_reciprocal_roots Θ ϑ u η ε rfl h1 h0 j hj,
    fun M a i ha => taylor_eval_scaled a M ha ϑ (Θ i) (ε i) η (h1 i)⟩

end ArithmeticCore.V.PeriodRepresentation

end

end
