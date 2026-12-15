/- Reading edition
Proves multiplicativity and constant lemmas for order conditions at a place, and shows a
derivation normalized on a uniformizer lowers the order of any nonzero function by at most
one.
-/

import P.Vojta.P.PoleDegreeOfPrincipalDivisors

noncomputable section
namespace ArithmeticCore.Vojta.DivisorSpaces
open ValuedFunctionFields PoleDegree
open scoped Classical

variable {k K : Type} [Field k] [Field K] [Algebra k K] [IsCurveFunctionField k K] (L : FunctionFieldInputs)
include L

theorem upper_tail_of_le3 {P : Place5 k K} {a b : ℤ} {f : K} (h : P.OrderAtLeast3 a f) (hb : b ≤ a) : P.OrderAtLeast3 b f :=
  h.imp id (le_trans hb)

theorem upper_tail_add2 {P : Place5 k K} {a : ℤ} {f g : K} (h1 : P.OrderAtLeast3 a f) (h2 : P.OrderAtLeast3 a g) :
    P.OrderAtLeast3 a (f + g) := L.dualSpan k K P a f g h1 h2

theorem bounded_mul67 {P : Place5 k K} {a b : ℤ} {f g : K} (h1 : P.OrderAtLeast3 a f) (h2 : P.OrderAtLeast3 b g) :
    P.OrderAtLeast3 (a + b) (f * g) := by
  by_cases hf : f = 0
  · left; simp [hf]
  by_cases hg : g = 0
  · left; simp [hg]
  rcases h1 with h1 | h1
  · exact absurd h1 hf
  rcases h2 with h2 | h2
  · exact absurd h2 hg
  right; rw [L.existence3 k K P f g hf hg]; omega

theorem upper_tail_zero_algebra_map (P : Place5 k K) (c : k) : P.OrderAtLeast3 0 (algebraMap k K c) := by
  by_cases hc : c = 0
  · left; simp [hc]
  · right; rw [L.valZero k K P c hc]

theorem bounded_natCast3 (P : Place5 k K) (m : ℕ) : P.OrderAtLeast3 0 (m : K) := by
  rw [← map_natCast (algebraMap k K) m]; exact upper_tail_zero_algebra_map L P _

theorem upper_tail_neg2 {P : Place5 k K} {a : ℤ} {f : K} (h : P.OrderAtLeast3 a f) : P.OrderAtLeast3 a (-f) := by
  have h1 : P.OrderAtLeast3 0 (algebraMap k K (-1)) := upper_tail_zero_algebra_map L P (-1)
  have := bounded_mul67 L h1 h
  rw [map_neg, map_one, neg_one_mul, zero_add] at this
  exact this

theorem upper_tail_sub3 {P : Place5 k K} {a : ℤ} {f g : K} (h1 : P.OrderAtLeast3 a f) (h2 : P.OrderAtLeast3 a g) :
    P.OrderAtLeast3 a (f - g) := by
  rw [sub_eq_add_neg]; exact upper_tail_add2 L h1 (upper_tail_neg2 L h2)

theorem ord_div2 {P : Place5 k K} {f g : K} (hf : f ≠ 0) (hg : g ≠ 0) :
    P.order3 (f / g) = P.order3 f - P.order3 g := by
  rw [div_eq_mul_inv, L.existence3 k K P f g⁻¹ hf (inv_ne_zero hg), ord_inv2 L hg]; ring

theorem ord_pow3 {P : Place5 k K} {f : K} (hf : f ≠ 0) (m : ℕ) : P.order3 (f ^ m) = m * P.order3 f := by
  induction m with
  | zero =>
    have := L.valZero k K P 1 one_ne_zero
    rw [map_one] at this; simp [this]
  | succ m ih =>
    rw [pow_succ, L.existence3 k K P _ _ (pow_ne_zero _ hf) hf, ih]; push_cast; ring

theorem ge_iff_le_order {P : Place5 k K} {a : ℤ} {f : K} (hf : f ≠ 0) : P.OrderAtLeast3 a f ↔ a ≤ P.order3 f := by
  constructor
  · rintro (h | h)
    · exact absurd h hf
    · exact h
  · exact Or.inr

theorem ne_zero_of_order_one2 {P : Place5 k K} {z : K} (hz : P.order3 z = 1) : z ≠ 0 := by
  rintro rfl; rw [ord_zero] at hz; exact absurd hz (by norm_num)

theorem ne_const_of_order_one {P : Place5 k K} {z : K} (hz : P.order3 z = 1) :
    ∀ c : k, z ≠ algebraMap k K c := by
  rintro c rfl
  by_cases hc : c = 0
  · rw [hc, map_zero, ord_zero] at hz; exact absurd hz (by norm_num)
  · rw [L.valZero k K P c hc] at hz; exact absurd hz (by norm_num)

theorem upper_tail_zero_deriv_of_uniformizer {P : Place5 k K} {z : K} (hz : P.order3 z = 1) (D : Derivation k K K) (hD : D z = 1)
    {f : K} (hf : P.OrderAtLeast3 0 f) : P.OrderAtLeast3 0 (D f) := by
  let a : Derivation ℤ K K := D.restrictScalars ℤ
  have hc : ∀ c : k, a (algebraMap k K c) = algebraMap k K ((0 : Derivation ℤ k k) c) := by
    intro c; simp [a]
  have h := (L.latticeFrame k K P z a 0 hz hc).1
  have hLt : a z ∈ P.R := by
    show D z ∈ P.R
    rw [hD]; exact P.R.one_mem
  have := h.mpr hLt f ((L.hMemIff k K P f).mpr hf)
  exact (L.hMemIff k K P _).mp this

theorem deriv_ge_order_sub_one {P : Place5 k K} {z : K} (hz : P.order3 z = 1) (D : Derivation k K K) (hD : D z = 1)
    {f : K} (hf : f ≠ 0) : P.OrderAtLeast3 (P.order3 f - 1) (D f) := by
  have hZero := ne_zero_of_order_one2 L hz
  rcases le_or_gt 0 (P.order3 f) with hn | hn
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, P.order3 f = m := ⟨(P.order3 f).toNat, by omega⟩
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0
      exact upper_tail_of_le3 L (upper_tail_zero_deriv_of_uniformizer L hz D hD (Or.inr (by omega))) (by omega)
    have hu : P.OrderAtLeast3 0 (f / z ^ m) := by
      right; rw [ord_div2 L hf (pow_ne_zero _ hZero), ord_pow3 L hZero, hz, hm]; simp
    have hfu : f = f / z ^ m * z ^ m := by field_simp
    have hDf : D f = f / z ^ m * (m * z ^ (m - 1)) + z ^ m * D (f / z ^ m) := by
      conv_lhs => rw [hfu]
      rw [Derivation.leibniz, Derivation.leibniz_pow]
      simp only [smul_eq_mul, nsmul_eq_mul, hD, mul_one]
    rw [hDf]
    apply upper_tail_add2 L
    · have h1 := bounded_mul67 L hu (bounded_mul67 L (bounded_natCast3 L P m) (Or.inr (by
        rw [ord_pow3 L hZero, hz, mul_one]) : P.OrderAtLeast3 ((m - 1 : ℕ) : ℤ) (z ^ (m - 1))))
      exact upper_tail_of_le3 L h1 (by omega)
    · have h2 := bounded_mul67 L (Or.inr (by rw [ord_pow3 L hZero, hz, mul_one]) : P.OrderAtLeast3 (m : ℤ) (z ^ m))
        (upper_tail_zero_deriv_of_uniformizer L hz D hD hu)
      exact upper_tail_of_le3 L h2 (by omega)
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, P.order3 f = -m := ⟨(-P.order3 f).toNat, by omega⟩
    have hm1 : 1 ≤ m := by omega
    have hu : P.OrderAtLeast3 0 (f * z ^ m) := by
      right; rw [L.existence3 k K P _ _ hf (pow_ne_zero _ hZero), ord_pow3 L hZero, hz, hm]; simp
    have hlb := D.leibniz f (z ^ m)
    rw [Derivation.leibniz_pow] at hlb
    simp only [smul_eq_mul, nsmul_eq_mul, hD, mul_one] at hlb
    have hDV : z ^ m * D f = D (f * z ^ m) - f * (m * z ^ (m - 1)) := by rw [hlb]; ring
    have h1 : P.OrderAtLeast3 (-1) (z ^ m * D f) := by
      rw [hDV]
      apply upper_tail_sub3 L (upper_tail_of_le3 L (upper_tail_zero_deriv_of_uniformizer L hz D hD hu) (by norm_num))
      have := bounded_mul67 L (Or.inr (le_of_eq hm.symm) : P.OrderAtLeast3 (-(m : ℤ)) f)
        (bounded_mul67 L (bounded_natCast3 L P m) (Or.inr (by
        rw [ord_pow3 L hZero, hz, mul_one]) : P.OrderAtLeast3 ((m - 1 : ℕ) : ℤ) (z ^ (m - 1))))
      exact upper_tail_of_le3 L this (by omega)
    have h2 : P.OrderAtLeast3 (-(m : ℤ)) (z ^ m)⁻¹ := by
      right; rw [ord_inv2 L (pow_ne_zero _ hZero), ord_pow3 L hZero, hz]; simp
    have := bounded_mul67 L h1 h2
    rw [mul_comm (z ^ m) (D f), mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hZero), mul_one] at this
    exact upper_tail_of_le3 L this (by omega)

end ArithmeticCore.Vojta.DivisorSpaces
