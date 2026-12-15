/- Reading edition
Builds the local residue at a place by repeatedly peeling off constant terms and dividing
by a uniformizer, then proves additivity, k-linearity, vanishing on integral forms, and
residue one exactly for u⁻¹du.
-/

module
public import P.AdditionalResults.R.ResidueOfDifferentialAtPlace
public import P.AdditionalResults.D.DifferentialDivisorsAndLocalOrders

@[expose] public section

noncomputable section

open coordinateData.V IntermediateField
open scoped WithZero

namespace FunctionFields

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [hasGraphSizeBound k F]

omit [IsAlgClosed k] [hasGraphSizeBound k F] in
private theorem valuation_uniformizer_le_one (P : Place2 k F) : P.1 P.u ≤ 1 := by
  rw [P.uniformizer_spec.1]
  exact WithZero.exp_le_one_iff.2 (by norm_num)

omit [IsAlgClosed k] [hasGraphSizeBound k F] in
private theorem ev_algebraMap2 (P : Place2 k F) (a : k) : P.ev (algebraMap k F a) = a :=
  P.ev_eq_of_residue (by simp)

omit [IsAlgClosed k] [hasGraphSizeBound k F] in
private theorem valuation_div_uniformizer_le_one (P : Place2 k F) {y : F} (hy : P.1 y < 1) :
    P.1 (y / P.u) ≤ 1 := by
  rcases eq_or_ne y 0 with rfl | hy0
  · simp
  have hu := P.uniformizer_spec
  have hpos := (P.order_pos_iff_valuation_lt_one hy0).2 hy
  rw [← P.order_nonneg_iff_valuation_le_one2, div_eq_mul_inv, ← zpow_neg_one,
    P.order_mul3 hy0 (zpow_ne_zero _ hu.2.2), P.order_zpow2, hu.2.1]
  omega

private theorem valuation_uniformizerTail_le_one (P : Place2 k F) {r : F} (hr : P.1 r ≤ 1) (n : ℕ) :
    P.1 (laurentDigitSeq P r n) ≤ 1 := by
  induction n with
  | zero => exact hr
  | succ n ih => exact valuation_div_uniformizer_le_one P (P.valuation_sub_ev_lt_one ih)

omit [IsAlgClosed k] [hasGraphSizeBound k F] in
private theorem uniformizerTail_add (P : Place2 k F) (g : F) (a b : ℕ) :
    laurentDigitSeq P g (a + b) = laurentDigitSeq P (laurentDigitSeq P g a) b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [← Nat.add_assoc]
    simp only [laurentDigitSeq, ih]

omit [IsAlgClosed k] [hasGraphSizeBound k F] in
private theorem uniformizerTail_zero (P : Place2 k F) (n : ℕ) : laurentDigitSeq P 0 n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (laurentDigitSeq P 0 n - _) / P.u = 0
    rw [ih, show (0 : F) = algebraMap k F 0 from (map_zero _).symm, ev_algebraMap2]
    simp

private theorem uniformizerTail_mul_uniformizer_succ (P : Place2 k F) {r : F} (hr : P.1 r ≤ 1) (n : ℕ) :
    laurentDigitSeq P (r * P.u) (n + 1) = laurentDigitSeq P r n := by
  have hu := P.uniformizer_spec
  have hlt : P.1 (r * P.u) < 1 := by
    rw [map_mul, hu.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' hr) (WithZero.exp_lt_one_iff.2 (by norm_num))
  have h1 : laurentDigitSeq P (r * P.u) 1 = r := by
    change (r * P.u - algebraMap k F (P.ev (r * P.u))) / P.u = r
    rw [(P.ev_eq_zero_iff_lt_one hlt.le).2 hlt, map_zero, sub_zero, mul_div_cancel_right₀ _ hu.2.2]
  rw [add_comm, uniformizerTail_add, h1]

private theorem laurentDigitSeq_add (P : Place2 k F) {a b : F} (ha : P.1 a ≤ 1) (hb : P.1 b ≤ 1)
    (n : ℕ) : laurentDigitSeq P (a + b) n = laurentDigitSeq P a n + laurentDigitSeq P b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (laurentDigitSeq P (a + b) n - _) / P.u =
      (laurentDigitSeq P a n - _) / P.u + (laurentDigitSeq P b n - _) / P.u
    rw [ih, P.ev_add (valuation_uniformizerTail_le_one P ha n) (valuation_uniformizerTail_le_one P hb n),
      map_add]
    ring

private theorem uniformizerTail_algebraMap_mul (P : Place2 k F) (c : k) {a : F} (ha : P.1 a ≤ 1) (n : ℕ) :
    laurentDigitSeq P (algebraMap k F c * a) n = algebraMap k F c * laurentDigitSeq P a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (laurentDigitSeq P (algebraMap k F c * a) n - _) / P.u =
      algebraMap k F c * ((laurentDigitSeq P a n - _) / P.u)
    rw [ih, P.ev_mul (valuation_constant_le_one P c) (valuation_uniformizerTail_le_one P ha n), ev_algebraMap2,
      map_mul]
    ring

private theorem uniformizerTail_mul_pow_stable (P : Place2 k F) {g : F} {N : ℕ}
    (hg : P.1 (g * P.u ^ (N + 1)) ≤ 1) (j : ℕ) :
    laurentDigitSeq P (g * P.u ^ (N + j + 1)) (N + j) = laurentDigitSeq P (g * P.u ^ (N + 1)) N := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hreg : P.1 (g * P.u ^ (N + j + 1)) ≤ 1 := by
      rw [show N + j + 1 = N + 1 + j by omega, pow_add, ← mul_assoc, map_mul, map_pow]
      exact mul_le_one' hg (pow_le_one' (valuation_uniformizer_le_one P) j)
    rw [show g * P.u ^ (N + (j + 1) + 1) = g * P.u ^ (N + j + 1) * P.u by ring,
      show N + (j + 1) = N + j + 1 by omega, uniformizerTail_mul_uniformizer_succ P hreg, ih]

omit [IsAlgClosed k] [hasGraphSizeBound k F] in
private theorem valuation_shifted_le_one (P : Place2 k F) (g : F) :
    P.1 (g * P.u ^ ((-P.ord2 g).toNat + 1)) ≤ 1 := by
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  have hu := P.uniformizer_spec
  rw [← P.order_nonneg_iff_valuation_le_one2, P.order_mul3 hg (pow_ne_zero _ hu.2.2), ← zpow_natCast, P.order_zpow2,
    hu.2.1]
  omega

private theorem laurentResidue_eq_ev_uniformizerTail (P : Place2 k F) {g : F} {M : ℕ}
    (hM : P.1 (g * P.u ^ (M + 1)) ≤ 1) :
    localResidue P g = P.ev (laurentDigitSeq P (g * P.u ^ (M + 1)) M) := by
  have h0 := valuation_shifted_le_one P g
  change P.ev (laurentDigitSeq P (g * P.u ^ ((-P.ord2 g).toNat + 1)) ((-P.ord2 g).toNat + 1 - 1)) = _
  rw [Nat.add_sub_cancel]
  rcases le_total M (-P.ord2 g).toNat with h | h
  · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le h
    rw [hj, uniformizerTail_mul_pow_stable P hM j]
  · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le h
    rw [hj, uniformizerTail_mul_pow_stable P h0 j]

private theorem localResidue_eq_zero_of_le_one (P : Place2 k F) {g : F} (hg : P.1 g ≤ 1) :
    localResidue P g = 0 := by
  have hu := P.uniformizer_spec
  have hlt : P.1 (g * P.u ^ (0 + 1)) < 1 := by
    rw [zero_add, pow_one, map_mul, hu.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' hg) (WithZero.exp_lt_one_iff.2 (by norm_num))
  rw [laurentResidue_eq_ev_uniformizerTail P hlt.le]
  exact (P.ev_eq_zero_iff_lt_one hlt.le).2 hlt

theorem residue_add6 {x : F} (hx : IsSeparatingElement k x) (P : Place2 k F) (h h' : F) :
    residueMap8 k x P (h + h') = residueMap8 k x P h + residueMap8 k x P h' := by
  set D := derivativeWrt k P.u x
  set M := max (-P.ord2 (h * D)).toNat (-P.ord2 (h' * D)).toNat
  have h1 : P.1 (h * D * P.u ^ (M + 1)) ≤ 1 := by
    have := valuation_shifted_le_one P (h * D)
    rw [show M + 1 = (-P.ord2 (h * D)).toNat + 1 + (M - (-P.ord2 (h * D)).toNat) by omega,
      pow_add, ← mul_assoc, map_mul, map_pow]
    exact mul_le_one' this (pow_le_one' (valuation_uniformizer_le_one P) _)
  have h2 : P.1 (h' * D * P.u ^ (M + 1)) ≤ 1 := by
    have := valuation_shifted_le_one P (h' * D)
    rw [show M + 1 = (-P.ord2 (h' * D)).toNat + 1 + (M - (-P.ord2 (h' * D)).toNat) by omega,
      pow_add, ← mul_assoc, map_mul, map_pow]
    exact mul_le_one' this (pow_le_one' (valuation_uniformizer_le_one P) _)
  have e : (h + h') * D * P.u ^ (M + 1) = h * D * P.u ^ (M + 1) + h' * D * P.u ^ (M + 1) := by
    ring
  have h3 : P.1 ((h + h') * D * P.u ^ (M + 1)) ≤ 1 := by
    rw [e]
    exact P.1.map_add_le h1 h2
  change localResidue P ((h + h') * D) = localResidue P (h * D) + localResidue P (h' * D)
  rw [laurentResidue_eq_ev_uniformizerTail P h1, laurentResidue_eq_ev_uniformizerTail P h2, laurentResidue_eq_ev_uniformizerTail P h3, e,
    laurentDigitSeq_add P h1 h2, P.ev_add (valuation_uniformizerTail_le_one P h1 M)
      (valuation_uniformizerTail_le_one P h2 M)]


theorem residue_algebraMap_mul {x : F} (hx : IsSeparatingElement k x) (P : Place2 k F) (a : k) (h : F) :
    residueMap8 k x P (algebraMap k F a * h) = a * residueMap8 k x P h := by
  set D := derivativeWrt k P.u x
  set M := (-P.ord2 (h * D)).toNat
  have h1 : P.1 (h * D * P.u ^ (M + 1)) ≤ 1 := valuation_shifted_le_one P (h * D)
  have e : algebraMap k F a * h * D * P.u ^ (M + 1) =
      algebraMap k F a * (h * D * P.u ^ (M + 1)) := by ring
  have h2 : P.1 (algebraMap k F a * h * D * P.u ^ (M + 1)) ≤ 1 := by
    rw [e, map_mul]
    exact mul_le_one' (valuation_constant_le_one P a) h1
  change localResidue P (algebraMap k F a * h * D) = a * localResidue P (h * D)
  rw [laurentResidue_eq_ev_uniformizerTail P h1, laurentResidue_eq_ev_uniformizerTail P h2, e, uniformizerTail_algebraMap_mul P a h1,
    P.ev_mul (valuation_constant_le_one P a) (valuation_uniformizerTail_le_one P h1 M), ev_algebraMap2]


theorem residue_eq_zero_of_valuation_le_one {x : F} (hx : IsSeparatingElement k x) (P : Place2 k F) {h : F}
    (hh : P.1 (h * derivativeWrt k P.u x) ≤ 1) : residueMap8 k x P h = 0 := by
  exact localResidue_eq_zero_of_le_one P hh


theorem residue_uniformizer_zpow (P : Place2 k F) (n : ℤ) :
    residueMap8 k P.u P (P.u ^ n) = if n = -1 then 1 else 0 := by
  have hu := P.uniformizer_spec
  change localResidue P (P.u ^ n * derivativeWrt k P.u P.u) = _
  rw [derivative_self (uniformizer_isSeparating P), mul_one]
  rcases le_or_gt 0 n with hn | hn
  · have hNonzero : n ≠ -1 := by omega
    simp only [hNonzero, ↓reduceIte]
    apply localResidue_eq_zero_of_le_one
    rw [← P.order_nonneg_iff_valuation_le_one2, P.order_zpow2,  hu.2.1]
    omega
  rcases eq_or_lt_of_le (show n ≤ -1 by omega) with rfl | hn'
  · have e : P.u ^ (-1 : ℤ) * P.u ^ (0 + 1) = 1 := by
      rw [zero_add, pow_one, zpow_neg_one, inv_mul_cancel₀ hu.2.2]
    simp only [↓reduceIte]
    rw [laurentResidue_eq_ev_uniformizerTail (M := 0) P (by rw [e, map_one]), e]
    change P.ev 1 = 1
    rw [← map_one (algebraMap k F), ev_algebraMap2]
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -((m : ℤ) + 2) := ⟨(-n - 2).toNat, by omega⟩
  have e : P.u ^ (-((m : ℤ) + 2)) * P.u ^ (m + 1 + 1) = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ hu.2.2]
    push_cast
    rw [show -((m : ℤ) + 2) + (m + 1 + 1) = 0 by ring, zpow_zero]
  have hNonzero : -((m : ℤ) + 2) ≠ -1 := by omega
  simp only [hNonzero, ↓reduceIte]
  rw [laurentResidue_eq_ev_uniformizerTail (M := m + 1) P (by rw [e, map_one]), e, add_comm m 1,
    uniformizerTail_add]
  have h1 : laurentDigitSeq P (1 : F) 1 = 0 := by
    change ((1 : F) - algebraMap k F (P.ev 1)) / P.u = 0
    rw [← map_one (algebraMap k F), ev_algebraMap2, sub_self, zero_div]
  rw [h1, uniformizerTail_zero, ← map_zero (algebraMap k F), ev_algebraMap2]

end FunctionFields
