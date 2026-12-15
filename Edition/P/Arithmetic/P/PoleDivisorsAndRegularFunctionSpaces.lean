/- Reading edition
Characterizes functions regular away from parameter poles through Riemann–Roch spaces and
constructs sections with a prescribed simple zero and exact orders at other selected
places.
-/

module
public import P.AdditionalResults.D.DifferentialDivisorAndSpaces
public import P.Arithmetic.R.RiemannRochGenerationByTwoSections

@[expose] public section

noncomputable section

namespace ArithmeticCore.FrobeniusProjectiveFiltration

open coordinateData.V FunctionFields IntermediateField Module Polynomial

variable {k L : Type} [Field k] [Field L] [Algebra k L]

variable (k) in
def affineRegularRing (t : L) : Subalgebra k L where
  carrier := {f | ∀ P : Place2 k L, P.1 t ≤ 1 → P.1 f ≤ 1}
  add_mem' hf hg P hP := Valuation.map_add_le _ (hf P hP) (hg P hP)
  mul_mem' hf hg P hP := by rw [map_mul]; exact mul_le_one' (hf P hP) (hg P hP)
  algebraMap_mem' a P _ := by
    rcases eq_or_ne a 0 with rfl | h
    · simp
    · exact (P.2.2 a h).le

theorem mem_affine_regular_ring {t f : L} : f ∈ affineRegularRing k t ↔ ∀ P : Place2 k L, P.1 t ≤ 1 → P.1 f ≤ 1 := Iff.rfl

variable [IsAlgClosed k] [hasGraphSizeBound k L]

theorem pole_divisor_apply (t : L) (P : Place2 k L) : (principalDivisorOfFunction k t)⁻ P = max (-P.ord2 t) 0 := by
  rw [negPart_def, Finsupp.sup_apply, Finsupp.neg_apply, principal_divisor_apply]
  rfl

omit [IsAlgClosed k] [hasGraphSizeBound k L] in
private theorem order_inv7 {t : L} (P : Place2 k L) : P.ord2 t⁻¹ = -P.ord2 t := by
  rw [← zpow_neg_one, P.order_zpow2]
  ring

private theorem neg_mul_max_iff (m : ℕ) (a b : ℤ) :
    -(m * max (-a) 0) ≤ b ↔ (0 ≤ a → 0 ≤ b) ∧ (0 ≤ -a → 0 ≤ b - m * a) := by
  have hm : (0 : ℤ) ≤ m := Nat.cast_nonneg m
  rcases le_or_gt 0 a with h | h
  · rw [max_eq_right (by omega)]
    constructor
    · intro H
      refine ⟨fun _ => by linarith, fun h' => ?_⟩
      obtain rfl : a = 0 := by omega
      linarith
    · intro H
      have := H.1 h
      linarith
  · rw [max_eq_left (by omega)]
    constructor
    · intro H
      exact ⟨fun h' => absurd h' (by omega), fun _ => by linarith⟩
    · intro H
      have := H.2 (by omega)
      linarith

theorem exists_section_attaining_orders {D : Divisor3 k L} (hD : 2 * (genus2 k L : ℤ) ≤ D.degree) (S : Finset (Place2 k L)) :
    ∃ f ∈ combinedStageValue D, f ≠ 0 ∧ ∀ P ∈ S, P.ord2 f = -D P := by
  classical
  obtain ⟨P₀⟩ := (inferInstance : Nonempty (Place2 k L))
  have hDrop (P : Place2 k L) : ¬combinedStageValue D ≤ combinedStageValue (D - point2 P) := fun hle => by
    have e := riemann_roch_eq_of_degree_ge (D := D) (by omega)
    have e' := riemann_roch_eq_of_degree_ge (D := D - point2 P) (by rw [map_sub, Finsupp.degree_single]; omega)
    have hm : divisorSpaceDimension D ≤ divisorSpaceDimension (D - point2 P) := Submodule.finrank_mono hle
    rw [map_sub, Finsupp.degree_single] at e'
    omega
  obtain ⟨f, hf, hS⟩ := exists_simultaneous_valuation_eq le_rfl (insert P₀ S) fun P _ => hDrop P
  refine ⟨f, hf, fun h => ?_, fun P hP => ord_eq_neg_of_valuation_eq_exp (hS P (Finset.mem_insert_of_mem hP))⟩
  have := hS P₀ (Finset.mem_insert_self _ _)
  rw [h, map_zero] at this
  exact WithZero.exp_ne_zero this.symm

theorem pole_divisor_degree_pos {t : L} (ht : Transcendental k t) : 0 < (principalDivisorOfFunction k t)⁻.degree := by
  have := finite_dimensional_over_parameter ht
  rw [degree_pole_divisor_eq_finrank ht]
  exact_mod_cast Module.finrank_pos

theorem pole_divisor_eq_zero_iff {t : L} {P : Place2 k L} : (principalDivisorOfFunction k t)⁻ P = 0 ↔ P.1 t ≤ 1 := by
  rw [pole_divisor_apply, max_eq_right_iff, neg_nonpos, P.order_nonneg_iff_valuation_le_one2]

theorem mem_riemannRoch_pole_divisor (t : L) : t ∈ combinedStageValue (principalDivisorOfFunction k t)⁻ := by
  rcases eq_or_ne t 0 with rfl | t0
  · exact zero_mem _
  refine (mem_riemann_roch_iff_effective t0).2 ?_
  rw [← eq_add_of_sub_eq (posPart_sub_negPart (principalDivisorOfFunction k t))]
  exact posPart_nonneg _

theorem regular_iff_eventually_mem_pole_space {t f : L} :
    f ∈ affineRegularRing k t ↔ ∃ m₀ : ℕ, ∀ m ≥ m₀, f ∈ combinedStageValue (m • (principalDivisorOfFunction k t)⁻) := by
  constructor
  · intro hf
    rcases eq_or_ne f 0 with rfl | hfNeZero3
    · exact ⟨0, fun _ _ => zero_mem _⟩
    refine ⟨∑ P ∈ (principalDivisorOfFunction k t)⁻.support, (-P.ord2 f).toNat, fun m hm =>
        (mem_riemann_roch_iff_neg_le_order hfNeZero3).2 fun P => ?_⟩
    rw [Finsupp.smul_apply, nsmul_eq_mul, pole_divisor_apply]
    by_cases hP : P.1 t ≤ 1
    · have h1 := (P.order_nonneg_iff_valuation_le_one2 f).2 (hf P hP)
      have h2 := (P.order_nonneg_iff_valuation_le_one2 t).2 hP
      rw [max_eq_right (by omega), mul_zero, neg_zero]
      exact h1
    · have hs : P ∈ (principalDivisorOfFunction k t)⁻.support := by
        rw [Finsupp.mem_support_iff, Ne, pole_divisor_eq_zero_iff]
        exact hP
      have h1 := Finset.single_le_sum (f := fun P : Place2 k L => (-P.ord2 f).toNat)
        (fun _ _ => Nat.zero_le _) hs
      have h2 : P.ord2 t < 0 := not_le.1 fun h => hP ((P.order_nonneg_iff_valuation_le_one2 t).1 h)
      have h3 : ((-P.ord2 f).toNat : ℤ) ≤ m := by exact_mod_cast h1.trans hm
      have h4 := Int.self_le_toNat (-P.ord2 f)
      rw [max_eq_left (by omega)]
      nlinarith
  · rintro ⟨m₀, h⟩ P hP
    have := mem_riemann_roch_iff_valuation_le.1 (h m₀ le_rfl) P
    rwa [Finsupp.smul_apply, pole_divisor_eq_zero_iff.2 hP, smul_zero, WithZero.exp_zero] at this

theorem mem_pole_space_iff_regular_both {t f : L} (ht : t ≠ 0) (m : ℕ) :
    f ∈ combinedStageValue (m • (principalDivisorOfFunction k t)⁻) ↔ f ∈ affineRegularRing k t ∧
        f * t⁻¹ ^ m ∈ affineRegularRing k t⁻¹ := by
  rcases eq_or_ne f 0 with rfl | hfNeZero3
  · simp only [zero_mem, zero_mul, and_self]
  have hu : t⁻¹ ^ m ≠ 0 := pow_ne_zero _ (inv_ne_zero ht)
  have hValEq (P : Place2 k L) : P.ord2 (f * t⁻¹ ^ m) = P.ord2 f - m * P.ord2 t := by
    rw [P.order_mul3 hfNeZero3 hu, inv_pow, ← zpow_natCast, ← zpow_neg, P.order_zpow2]
    ring
  simp only [mem_riemann_roch_iff_neg_le_order hfNeZero3, mem_affine_regular_ring,
      ← Place2.order_nonneg_iff_valuation_le_one2, order_inv7, hValEq, Finsupp.smul_apply,
    nsmul_eq_mul, pole_divisor_apply, ← forall_and]
  exact forall_congr' fun P => neg_mul_max_iff m _ _

theorem eventually_exists_simple_zero_section {t : L} (ht : Transcendental k t) {Q : Place2 k L} (hQ : Q.1 t ≤ 1) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ S : Finset (Place2 k L), ∃ b ∈ combinedStageValue (m • (principalDivisorOfFunction k t)⁻),
        b ≠ 0 ∧ Q.ord2 b = 1 ∧
      ∀ Q' ∈ S, Q' ≠ Q → Q'.ord2 b = -(m • (principalDivisorOfFunction k t)⁻) Q' := by
  classical
  refine ⟨2 * genus2 k L + 1, fun m hm S => ?_⟩
  have hH : 0 < (principalDivisorOfFunction k t)⁻.degree := pole_divisor_degree_pos ht
  have hQNonneg : (principalDivisorOfFunction k t)⁻ Q = 0 := pole_divisor_eq_zero_iff.2 hQ
  have hm' : 2 * (genus2 k L : ℤ) + 1 ≤ m := by exact_mod_cast hm
  obtain ⟨f, hf, hfNeZero3, hS⟩ := exists_section_attaining_orders (D := m • (principalDivisorOfFunction k t)⁻ - point2 Q)
    (by rw [map_sub, map_nsmul, Finsupp.degree_single, nsmul_eq_mul]; nlinarith) (insert Q S)
  refine ⟨f, divisor_space_mono (sub_le_self _ (Finsupp.single_nonneg.2 zero_le_one)) hf, hfNeZero3, ?_,
    fun Q' hQ' hNonzero => ?_⟩
  · rw [hS Q (Finset.mem_insert_self _ _), Finsupp.sub_apply, Finsupp.smul_apply, hQNonneg, smul_zero,
      Finsupp.single_eq_same]
    norm_num
  · rw [hS Q' (Finset.mem_insert_of_mem hQ'), Finsupp.sub_apply, Finsupp.single_eq_of_ne hNonzero,
      sub_zero]

end ArithmeticCore.FrobeniusProjectiveFiltration
