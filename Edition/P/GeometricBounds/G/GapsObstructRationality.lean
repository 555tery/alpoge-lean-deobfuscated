/- Reading edition
Shows a Laurent subalgebra with exactly g pole-order gaps cannot have elements of pole
orders 2g and 2g+1 both rational in a single polar element.
-/

import Mathlib

noncomputable section

open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.Genus2.Scheme2.GapsObstructRationality

variable {k : Type} [Field k]

theorem aeval_ne_zero_and_order_of_order_neg (z : k⸨X⸩) (hz : z.order < 0) (P : Polynomial k) (hP : P ≠ 0) :
    Polynomial.aeval z P ≠ 0 ∧ (Polynomial.aeval z P).order = P.natDegree * z.order := by
  have hZero : z ≠ 0 := fun h => by simp [h] at hz
  have hzt : z.orderTop = (z.order : WithTop ℤ) := (HahnSeries.order_eq_orderTop_of_ne_zero hZero).symm
  have hPowBound8 : ∀ n : ℕ, (z ^ n).orderTop = ((n * z.order : ℤ) : WithTop ℤ) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, HahnSeries.orderTop_mul, ih, hzt, ← WithTop.coe_add]
      congr 1; push_cast; ring
  have hmono : ∀ (n : ℕ) (c : k), c ≠ 0 →
      (Polynomial.aeval z (Polynomial.monomial n c)).orderTop = ((n * z.order : ℤ) : WithTop ℤ) := by
    intro n c hc
    rw [Polynomial.aeval_monomial, HahnSeries.orderTop_mul, hPowBound8]
    have : (algebraMap k k⸨X⸩ c).orderTop = 0 := by
      have e : algebraMap k k⸨X⸩ c = HahnSeries.single (0 : ℤ) c := by
        rw [HahnSeries.algebraMap_apply']
        simp [HahnSeries.ofPowerSeries_C, HahnSeries.C_apply]
      rw [e, HahnSeries.orderTop_single hc]
      rfl
    rw [this, zero_add]
  have key : ∀ (d : ℕ) (P : Polynomial k), P.natDegree = d → P ≠ 0 →
      (Polynomial.aeval z P).orderTop = ((P.natDegree * z.order : ℤ) : WithTop ℤ) := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro P hd hP
      have hsplit : Polynomial.aeval z P = Polynomial.aeval z P.eraseLead +
          Polynomial.aeval z (Polynomial.monomial P.natDegree P.leadingCoeff) := by
        rw [← map_add, Polynomial.eraseLead_add_monomial_natDegree_leadingCoeff]
      have hlc : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
      rcases Polynomial.eraseLead_natDegree_lt_or_eraseLead_eq_zero P with hlt | h0
      · by_cases he : P.eraseLead = 0
        · rw [hsplit, he, map_zero, zero_add, hmono _ _ hlc]
        · have hEraseLead := ih _ (hd ▸ hlt) P.eraseLead rfl he
          rw [hsplit, HahnSeries.orderTop_add_eq_right, hmono _ _ hlc]
          rw [hEraseLead, hmono _ _ hlc, WithTop.coe_lt_coe]
          have : (P.eraseLead.natDegree : ℤ) < P.natDegree := by exact_mod_cast hlt
          nlinarith
      · rw [hsplit, h0, map_zero, zero_add, hmono _ _ hlc]
  have h := key _ P rfl hP
  have hNonzero : Polynomial.aeval z P ≠ 0 := by
    intro h0; rw [h0, HahnSeries.orderTop_zero] at h; exact WithTop.top_ne_coe h
  refine ⟨hNonzero, ?_⟩
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero hNonzero] at h
  exact_mod_cast h

theorem false_of_rational_in_pole {g : ℕ} (hg : 0 < g) (A : Subalgebra k k⸨X⸩)
    (hGapCount : {n : ℕ | ∀ f ∈ A, f.order ≠ -(n : ℤ)}.encard = g) (z : k⸨X⸩) (hzMem21 : z ∈ A) (hz : z.order < 0)
    (x y : k⸨X⸩) (hx : x ≠ 0) (hy : y ≠ 0) (hxo : x.order = -(2 * g : ℕ)) (hyo : y.order = -(2 * g + 1 : ℕ))
    (hxr : ∃ P Q : Polynomial k, Q ≠ 0 ∧ x * Polynomial.aeval z Q = Polynomial.aeval z P)
    (hyr : ∃ P Q : Polynomial k, Q ≠ 0 ∧ y * Polynomial.aeval z Q = Polynomial.aeval z P) : False := by
  have hdvd : ∀ w : k⸨X⸩, w ≠ 0 → (∃ P Q : Polynomial k, Q ≠ 0 ∧ w * Polynomial.aeval z Q = Polynomial.aeval z P) →
      z.order ∣ w.order := by
    rintro w hw ⟨P, Q, hQ, h⟩
    obtain ⟨hQNonneg, hOpenAux3⟩ := aeval_ne_zero_and_order_of_order_neg z hz Q hQ
    have hP : P ≠ 0 := by
      rintro rfl
      rw [map_zero] at h
      exact mul_ne_zero hw hQNonneg h
    obtain ⟨_, hPderivDegree⟩ := aeval_ne_zero_and_order_of_order_neg z hz P hP
    have e := congrArg HahnSeries.order h
    rw [HahnSeries.order_mul hw hQNonneg, hOpenAux3, hPderivDegree] at e
    exact ⟨(P.natDegree : ℤ) - Q.natDegree, by linear_combination e⟩
  have h1 := hdvd x hx hxr
  have h2 := hdvd y hy hyr
  rw [hxo] at h1
  rw [hyo] at h2
  have h3 : z.order ∣ 1 := by
    have := dvd_sub h1 h2
    push_cast at this
    have e : (-(2 * (g : ℤ)) - -(2 * g + 1)) = 1 := by ring
    rwa [e] at this
  have ho : z.order = -1 := by
    rcases Int.isUnit_iff.mp (isUnit_of_dvd_one h3) with h | h
    · omega
    · exact h
  have hempty : {n : ℕ | ∀ f ∈ A, f.order ≠ -(n : ℤ)} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro n hn
    exact hn (z ^ n) (A.pow_mem hzMem21 n) (by rw [HahnSeries.order_pow, ho]; simp)
  rw [hempty, Set.encard_empty] at hGapCount
  have : (g : ℕ∞) ≠ 0 := by exact_mod_cast hg.ne'
  exact this hGapCount.symm

end ArithmeticCore.MilnorWood2.Genus2.Scheme2.GapsObstructRationality
