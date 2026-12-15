/- Reading edition
Shows that SL2 over a field is presented by upper and lower unipotent families satisfying
Weyl-element relations, constructing a homomorphism via an explicit Bruhat map proved
multiplicative.
-/

module

public import Mathlib

@[expose] public section


open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open Matrix
section
variable {A : Type} [CommRing A]
def lowerUnipotent (α : A) : SpecialLinearGroup (Fin 2) A := ⟨!![1, 0; α, 1], by simp [det_fin_two]⟩
def upperUnipotent (β : A) : SpecialLinearGroup (Fin 2) A := ⟨!![1, β; 0, 1], by simp [det_fin_two]⟩
def diagonalTorus (t : Aˣ) : SpecialLinearGroup (Fin 2) A :=
  ⟨!![(t⁻¹ : Aˣ), 0; 0, t], by simp [det_fin_two]⟩
private theorem det_entries_eq_one (g : SpecialLinearGroup (Fin 2) A) :
    g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
  rw [← det_fin_two]; exact g.2
private theorem ext_entries {g k : SpecialLinearGroup (Fin 2) A} (hTopLeftEq2 : g 0 0 = k 0 0)
    (hPairZeroOne : g 0 1 = k 0 1) (hPowerLowerBound : g 1 0 = k 1 0) (hTopLeftEqOne : g 1 1 = k 1 1) : g = k :=
  Subtype.ext (Matrix.ext fun i j => by fin_cases i <;> fin_cases j <;> assumption)
private theorem mul_entry (g k : SpecialLinearGroup (Fin 2) A) (i j : Fin 2) :
    (g * k) i j = g i 0 * k 0 j + g i 1 * k 1 j := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]
@[simp] private theorem lower_unipotent_zero_zero (α : A) : lowerUnipotent α 0 0 = 1 := rfl
@[simp] private theorem lower_unipotent_zero_one (α : A) : lowerUnipotent α 0 1 = 0 := rfl
@[simp] private theorem lower_unipotent_one_zero (α : A) : lowerUnipotent α 1 0 = α := rfl
@[simp] private theorem lower_unipotent_one_one (α : A) : lowerUnipotent α 1 1 = 1 := rfl
@[simp] private theorem upper_unipotent_zero_zero (β : A) : upperUnipotent β 0 0 = 1 := rfl
@[simp] private theorem upper_unipotent_zero_one (β : A) : upperUnipotent β 0 1 = β := rfl
@[simp] private theorem upper_unipotent_one_zero (β : A) : upperUnipotent β 1 0 = 0 := rfl
@[simp] private theorem upper_unipotent_one_one (β : A) : upperUnipotent β 1 1 = 1 := rfl
@[simp] private theorem diagonal_torus_zero_zero (t : Aˣ) : diagonalTorus t 0 0 = (t⁻¹ : Aˣ) := rfl
@[simp] private theorem diagonal_torus_zero_one (t : Aˣ) : diagonalTorus t 0 1 = 0 := rfl
@[simp] private theorem diagonal_torus_one_zero (t : Aˣ) : diagonalTorus t 1 0 = 0 := rfl
@[simp] private theorem diagonal_torus_one_one (t : Aˣ) : diagonalTorus t 1 1 = t := rfl
private theorem factor_of_lower_left_mul_eq_one (g : SpecialLinearGroup (Fin 2) A) (c' : A)
    (hc : g 1 0 * c' = 1) :
    g = upperUnipotent ((g 0 0 - 1) * c') * lowerUnipotent (g 1 0) * upperUnipotent ((g 1 1 - 1) * c') := by
  have hd := det_entries_eq_one g
  apply ext_entries <;> simp [mul_entry]
  · linear_combination (1 - g 0 0) * hc
  · linear_combination (-g 0 1 + c' * (g 0 0 + g 1 1 - g 0 0 * g 1 1 - 1)) * hc - c' * hd
  · linear_combination (1 - g 1 1) * hc
theorem closure_unipotents_eq_top [IsLocalRing A] :
    Subgroup.closure (Set.range (lowerUnipotent (A := A)) ∪ Set.range upperUnipotent) = ⊤ := by
  set S := Set.range (lowerUnipotent (A := A)) ∪ Set.range upperUnipotent
  have hL (a : A) : lowerUnipotent a ∈ Subgroup.closure S := Subgroup.subset_closure (.inl ⟨a, rfl⟩)
  have hU (b : A) : upperUnipotent b ∈ Subgroup.closure S := Subgroup.subset_closure (.inr ⟨b, rfl⟩)
  have key (k : SpecialLinearGroup (Fin 2) A) (hk : IsUnit (k 1 0)) : k ∈ Subgroup.closure S := by
    obtain ⟨c, hc⟩ := hk
    rw [factor_of_lower_left_mul_eq_one k ↑c⁻¹ (by rw [← hc, Units.mul_inv])]
    exact mul_mem (mul_mem (hU _) (hL _)) (hU _)
  refine eq_top_iff.2 fun g _ => ?_
  by_cases hc : IsUnit (g 1 0)
  · exact key g hc
  rw [show g = lowerUnipotent (-1) * (lowerUnipotent 1 * g) by apply ext_entries <;> simp [mul_entry]]
  refine mul_mem (hL _) (key _ ?_)
  have m (x : A) : x ∈ IsLocalRing.maximalIdeal A ↔ ¬IsUnit x := IsLocalRing.mem_maximalIdeal x
  simp only [mul_entry, lower_unipotent_one_zero, lower_unipotent_one_one, one_mul]
  by_contra h
  have h0 : g 0 0 ∈ IsLocalRing.maximalIdeal A := by
    simpa using Ideal.sub_mem _ ((m _).2 h) ((m _).2 hc)
  refine (m 1).1 ?_ isUnit_one
  rw [← det_entries_eq_one g]
  exact Ideal.sub_mem _ (Ideal.mul_mem_right _ _ h0) (Ideal.mul_mem_left _ _ ((m _).2 hc))
theorem factor_of_lower_left_eq_zero (g : SpecialLinearGroup (Fin 2) A) (h : g 1 0 = 0) :
    ∃ (t : Aˣ) (β : A), g = diagonalTorus t * upperUnipotent β := by
  have hd : g 1 1 * g 0 0 = 1 := by simpa [h, mul_comm] using det_entries_eq_one g
  have hi : (↑(Units.mkOfMulEqOne _ _ hd)⁻¹ : A) = g 0 0 := rfl
  refine ⟨Units.mkOfMulEqOne _ _ hd, g 1 1 * g 0 1, ext_entries ?_ ?_ ?_ ?_⟩ <;>
    simp [mul_entry, h, hi]
  all_goals first | rfl | linear_combination -g 0 1 * hd

end
def weylElement {F G : Type} [Field F] [Group G] (u v : F → G) (t : F) : G := u t * v (-t⁻¹) * u t

section
variable {F : Type} [Field F]
private theorem weyl_element_entries {t : F} (ht : t ≠ 0) :
    weylElement (lowerUnipotent (A := F)) upperUnipotent t 0 0 = 0 ∧ weylElement (lowerUnipotent (A := F)) upperUnipotent t 0 1 = -t⁻¹ ∧
      weylElement (lowerUnipotent (A := F)) upperUnipotent t 1 0 = t ∧ weylElement (lowerUnipotent (A := F)) upperUnipotent t 1 1 = 0 := by
  simp [weylElement, mul_entry, ht]
theorem weyl_mul_inv_weyl_one (t : Fˣ) :
    weylElement (lowerUnipotent (A := F)) upperUnipotent t * (weylElement (lowerUnipotent (A := F)) upperUnipotent 1)⁻¹ = diagonalTorus t := by
  obtain ⟨a0, a1, a2, a3⟩ := weyl_element_entries t.ne_zero
  obtain ⟨base_specialization, b1, b2, first_index_card_le_two_pow_T⟩ := weyl_element_entries (F := F) one_ne_zero
  rw [mul_inv_eq_iff_eq_mul]
  apply ext_entries <;> simp [mul_entry, *]
private theorem weyl_one_mul_upper_neg (a : F) :
    weylElement (lowerUnipotent (A := F)) upperUnipotent 1 * upperUnipotent (-a) = lowerUnipotent a * weylElement (lowerUnipotent (A := F)) upperUnipotent 1 := by
  obtain ⟨base_specialization, b1, b2, first_index_card_le_two_pow_T⟩ := weyl_element_entries (F := F) one_ne_zero
  apply ext_entries <;> simp [mul_entry, *]

end

private structure UnipotentRelations {F G : Type} [Field F] [Group G] (u v : F → G) : Prop where
  u_add : ∀ a b, u (a + b) = u a * u b
  v_add : ∀ a b, v (a + b) = v a * v b
  weyl_mul_u2 : ∀ t ≠ 0, ∀ a, weylElement u v t * u a = v (-a / t ^ 2) * weylElement u v t
  weyl_mul_v2 : ∀ t ≠ 0, ∀ b, weylElement u v t * v b = u (-(t ^ 2 * b)) * weylElement u v t
  normalized_weyl_mul : ∀ s ≠ 0, ∀ t ≠ 0, weylElement u v s * (weylElement u v 1)⁻¹ * (weylElement u v t * (weylElement u v 1)⁻¹) =
    weylElement u v (s * t) * (weylElement u v 1)⁻¹
private def torusElement {F G : Type} [Field F] [Group G] (u v : F → G) (t : F) : G :=
  weylElement u v t * (weylElement u v 1)⁻¹
private def bruhatMap {F G : Type} [Field F] [Group G] (u v : F → G)
    (g : SpecialLinearGroup (Fin 2) F) : G :=
  open Classical in
  if g 1 0 = 0 then torusElement u v (g 1 1) * v (g 0 1 * g 1 1)
  else v (g 0 0 / g 1 0) * weylElement u v (g 1 0) * v (g 1 1 / g 1 0)

namespace UnipotentRelations
variable {F G : Type} [Field F] [Group G] {u v : F → G}
private theorem first_eq_one (R : UnipotentRelations u v) : u 0 = 1 := by simpa using R.u_add 0 0
private theorem v_zero (R : UnipotentRelations u v) : v 0 = 1 := by simpa using R.v_add 0 0
private theorem u_neg (R : UnipotentRelations u v) (a : F) : u (-a) = (u a)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← R.u_add, neg_add_cancel, R.first_eq_one])
private theorem v_neg (R : UnipotentRelations u v) (a : F) : v (-a) = (v a)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← R.v_add, neg_add_cancel, R.v_zero])
private theorem weyl_neg (R : UnipotentRelations u v) (t : F) : weylElement u v (-t) = (weylElement u v t)⁻¹ := by
  simp only [weylElement, inv_neg, neg_neg, R.u_neg, R.v_neg]
  group
private theorem weyl_eq_v_mul_u_mul_v (R : UnipotentRelations u v) {t : F} (ht : t ≠ 0) :
    weylElement u v t = v (-t⁻¹) * u t * v (-t⁻¹) := by
  have h := R.weyl_mul_u2 t ht t
  rw [show -t / t ^ 2 = -t⁻¹ by field_simp] at h
  rw [eq_mul_inv_of_mul_eq h, weylElement]
  group
private theorem u_eq_v_mul_weyl_mul_v (R : UnipotentRelations u v) {t : F} (ht : t ≠ 0) :
    u t = v t⁻¹ * weylElement u v t * v t⁻¹ := by
  rw [R.weyl_eq_v_mul_u_mul_v ht, R.v_neg]
  group
private theorem weyl_one_mul_u (R : UnipotentRelations u v) (a : F) :
    weylElement u v 1 * u a = v (-a) * weylElement u v 1 := by
  simpa using R.weyl_mul_u2 1 one_ne_zero a
private theorem weyl_one_mul_v (R : UnipotentRelations u v) (b : F) :
    weylElement u v 1 * v b = u (-b) * weylElement u v 1 := by
  simpa using R.weyl_mul_v2 1 one_ne_zero b
private theorem v_mul_torus (R : UnipotentRelations u v) {t : F} (ht : t ≠ 0) (β : F) :
    v β * torusElement u v t = torusElement u v t * v (β * t ^ 2) := by
  have h1 := R.weyl_one_mul_u (-(β * t ^ 2))
  have h2 := R.weyl_mul_u2 t ht (-(β * t ^ 2))
  rw [neg_neg] at h1 h2
  rw [show β * t ^ 2 / t ^ 2 = β by field_simp] at h2
  rw [torusElement, eq_mul_inv_of_mul_eq h1.symm, eq_mul_inv_of_mul_eq h2.symm]
  group
private theorem weyl_one_mul_torus (R : UnipotentRelations u v) {t : F} (ht : t ≠ 0) :
    weylElement u v 1 * torusElement u v t = weylElement u v t⁻¹ := by
  have hWeylConjU (a : F) : weylElement u v 1 * u a * (weylElement u v 1)⁻¹ = v (-a) := by
    rw [R.weyl_one_mul_u, mul_inv_cancel_right]
  have hWeylConjVNeg (b : F) : weylElement u v 1 * v (-b) * (weylElement u v 1)⁻¹ = u b := by
    rw [R.weyl_one_mul_v, neg_neg, mul_inv_cancel_right]
  have hn : weylElement u v t = u t * v (-t⁻¹) * u t := rfl
  rw [R.weyl_eq_v_mul_u_mul_v (inv_ne_zero ht), inv_inv, ← hWeylConjVNeg t⁻¹, ← hWeylConjU t, torusElement, hn]
  group
private theorem weyl_mul_torus (R : UnipotentRelations u v) {s t : F} (hs : s ≠ 0) (ht : t ≠ 0) :
    weylElement u v s * torusElement u v t = weylElement u v (s * t⁻¹) := by
  have e := R.normalized_weyl_mul s hs t⁻¹ (inv_ne_zero ht)
  rw [← mul_assoc] at e
  calc weylElement u v s * torusElement u v t
      = weylElement u v s * (weylElement u v 1)⁻¹ * (weylElement u v 1 * torusElement u v t) := by group
    _ = _ := by rw [R.weyl_one_mul_torus ht]; exact mul_right_cancel e
private theorem weyl_one_mul_weyl (R : UnipotentRelations u v) {t : F} (ht : t ≠ 0) :
    weylElement u v 1 * weylElement u v t = torusElement u v (-t⁻¹) := by
  have h4 := R.normalized_weyl_mul (-1) (by simp) (-1) (by simp)
  simp only [mul_neg, mul_one, neg_neg, R.weyl_neg, mul_inv_cancel] at h4
  have e := R.weyl_mul_torus (inv_ne_zero ht) (neg_ne_zero.2 (one_ne_zero (α := F)))
  simp only [torusElement, R.weyl_neg, inv_neg, inv_one, mul_neg, mul_one] at e
  have o := R.weyl_one_mul_torus ht
  simp only [torusElement] at o
  rw [torusElement, R.weyl_neg, ← e, ← o, ← mul_one (weylElement u v 1 * weylElement u v t), ← h4]
  group

private theorem bruhat_map_of_lower_left_eq_zero {g : SpecialLinearGroup (Fin 2) F} (h : g 1 0 = 0) :
    bruhatMap u v g = torusElement u v (g 1 1) * v (g 0 1 * g 1 1) := by
  simp [bruhatMap, h]
private theorem bruhat_map_of_lower_left_ne_zero {g : SpecialLinearGroup (Fin 2) F} (h : g 1 0 ≠ 0) :
    bruhatMap u v g = v (g 0 0 / g 1 0) * weylElement u v (g 1 0) * v (g 1 1 / g 1 0) := by
  simp [bruhatMap, h]
private theorem bruhat_map_upper_unipotent (b : F) : bruhatMap u v (upperUnipotent b) = v b := by
  rw [bruhat_map_of_lower_left_eq_zero rfl]; simp [torusElement]
private theorem bruhat_map_one (R : UnipotentRelations u v) : bruhatMap u v 1 = 1 := by
  rw [bruhat_map_of_lower_left_eq_zero (by simp)]; simp [torusElement, R.v_zero]
private theorem bruhat_map_weyl_one (R : UnipotentRelations u v) :
    bruhatMap u v (weylElement lowerUnipotent upperUnipotent 1) = weylElement u v 1 := by
  obtain ⟨h0, -, h1, h2⟩ := weyl_element_entries (F := F) one_ne_zero
  rw [bruhat_map_of_lower_left_ne_zero (by rw [h1]; exact one_ne_zero), h0, h1, h2]
  simp [R.v_zero]
private theorem bruhat_map_upper_mul (R : UnipotentRelations u v) (β : F) (g : SpecialLinearGroup (Fin 2) F) :
    bruhatMap u v (upperUnipotent β * g) = v β * bruhatMap u v g := by
  rcases eq_or_ne (g 1 0) 0 with h | h
  · have hd := det_entries_eq_one g
    rw [h, mul_zero, sub_zero] at hd
    rw [bruhat_map_of_lower_left_eq_zero (by simp [mul_entry, h]), bruhat_map_of_lower_left_eq_zero h, ← mul_assoc,
      R.v_mul_torus (right_ne_zero_of_mul_eq_one hd), mul_assoc, ← R.v_add]
    congr 2 <;> simp [mul_entry]; ring
  · rw [bruhat_map_of_lower_left_ne_zero (by simpa [mul_entry] using h), bruhat_map_of_lower_left_ne_zero h, ← mul_assoc, ← mul_assoc,
      ← R.v_add]
    congr 3
    all_goals simp [mul_entry]
    field_simp
    ring
private theorem bruhat_map_weyl_one_mul (R : UnipotentRelations u v) (g : SpecialLinearGroup (Fin 2) F) :
    bruhatMap u v (weylElement lowerUnipotent upperUnipotent 1 * g) = weylElement u v 1 * bruhatMap u v g := by
  obtain ⟨hWeylTopLeft, hWeylTopRight, hWeylBottomLeft, hWeylBottomRight⟩ := weyl_element_entries (F := F) one_ne_zero
  have e0 (j) : (weylElement (lowerUnipotent (A := F)) upperUnipotent 1 * g) 0 j = -g 1 j := by simp [mul_entry, hWeylTopLeft, hWeylTopRight]
  have e1 (j) : (weylElement (lowerUnipotent (A := F)) upperUnipotent 1 * g) 1 j = g 0 j := by simp [mul_entry, hWeylBottomLeft, hWeylBottomRight]
  have hGProperty := det_entries_eq_one g
  rcases eq_or_ne (g 1 0) 0 with hc | hc
  · rw [hc, mul_zero, sub_zero] at hGProperty
    have hd := right_ne_zero_of_mul_eq_one hGProperty
    have ha : g 0 0 = (g 1 1)⁻¹ := eq_inv_of_mul_eq_one_left hGProperty
    rw [bruhat_map_of_lower_left_ne_zero (by rw [e1, ha]; exact inv_ne_zero hd), bruhat_map_of_lower_left_eq_zero hc, ← mul_assoc,
      R.weyl_one_mul_torus hd, e0, e1, e1, ha, hc]
    simp [R.v_zero]
  rcases eq_or_ne (g 0 0) 0 with ha | ha
  · have hb : g 0 1 = -(g 1 0)⁻¹ := by
      rw [ha, zero_mul, zero_sub] at hGProperty
      field_simp
      linear_combination -hGProperty
    rw [bruhat_map_of_lower_left_eq_zero (by rw [e1, ha]), bruhat_map_of_lower_left_ne_zero hc, ha, zero_div, R.v_zero, one_mul,
      ← mul_assoc, R.weyl_one_mul_weyl hc, e0, e1, hb]
    simp [div_eq_mul_inv]
  have hx : -(g 0 0 / g 1 0) ≠ 0 := by simp [ha, hc]
  have hc' : -(g 1 0)⁻¹ ≠ 0 := by simp [hc]
  rw [bruhat_map_of_lower_left_ne_zero (by rwa [e1]), bruhat_map_of_lower_left_ne_zero hc, ← mul_assoc, ← mul_assoc, R.weyl_one_mul_v,
    R.u_eq_v_mul_weyl_mul_v hx, mul_assoc _ (weylElement u v 1), R.weyl_one_mul_weyl hc, mul_assoc (_ * _) (v _),
    R.v_mul_torus hc', ← mul_assoc, mul_assoc (v _) (weylElement u v (-(g 0 0 / g 1 0))),
    R.weyl_mul_torus hx hc', mul_assoc _ (v _), ← R.v_add, e0, e1, e1]
  congr 3 <;> field_simp
  all_goals linear_combination -hGProperty
private def multipliers2 (R : UnipotentRelations u v) : Subgroup (SpecialLinearGroup (Fin 2) F) where
  carrier := {x | ∀ g, bruhatMap u v (x * g) = bruhatMap u v x * bruhatMap u v g}
  one_mem' g := by rw [one_mul, R.bruhat_map_one, one_mul]
  mul_mem' {x y} hx hy g := by rw [mul_assoc, hx, hy, hx, mul_assoc]
  inv_mem' {x} hx g := by
    have h₁ := hx (x⁻¹ * g)
    have h₂ := hx x⁻¹
    rw [mul_inv_cancel_left] at h₁
    rw [mul_inv_cancel, R.bruhat_map_one] at h₂
    rw [h₁, ← mul_assoc, eq_inv_of_mul_eq_one_right h₂.symm, inv_mul_cancel, one_mul]
private theorem bruhat_map_mul (R : UnipotentRelations u v) (x g : SpecialLinearGroup (Fin 2) F) :
    bruhatMap u v (x * g) = bruhatMap u v x * bruhatMap u v g := by
  have hU (b : F) : upperUnipotent b ∈ R.multipliers2 := fun g => by
    rw [R.bruhat_map_upper_mul, bruhat_map_upper_unipotent]
  have hW : weylElement lowerUnipotent upperUnipotent 1 ∈ R.multipliers2 := fun g => by
    rw [R.bruhat_map_weyl_one_mul, R.bruhat_map_weyl_one]
  have : ⊤ ≤ R.multipliers2 := by
    rw [← closure_unipotents_eq_top (A := F), Subgroup.closure_le]
    rintro _ (⟨a, rfl⟩ | ⟨b, rfl⟩)
    · rw [eq_mul_inv_of_mul_eq (weyl_one_mul_upper_neg a).symm]
      exact mul_mem (mul_mem hW (hU _)) (inv_mem hW)
    · exact hU b
  exact this (Subgroup.mem_top x) g
private theorem bruhat_map_lower_unipotent (R : UnipotentRelations u v) (a : F) : bruhatMap u v (lowerUnipotent a) = u a := by
  have h := R.bruhat_map_mul (lowerUnipotent a) (weylElement lowerUnipotent upperUnipotent 1)
  rw [← weyl_one_mul_upper_neg, R.bruhat_map_mul, R.bruhat_map_weyl_one, bruhat_map_upper_unipotent, R.weyl_one_mul_v,
    neg_neg] at h
  exact (mul_right_cancel h).symm

end UnipotentRelations
theorem exists_hom_of_unipotent_relations {F G : Type} [Field F] [Group G] (u v : F → G) (hu : ∀ a b, u (a + b) = u a * u b)
    (hWitness : ∀ a b, v (a + b) = v a * v b)
    (h₁ : ∀ t ≠ 0, ∀ a, weylElement u v t * u a = v (-a / t ^ 2) * weylElement u v t)
    (h₂ : ∀ t ≠ 0, ∀ b, weylElement u v t * v b = u (-(t ^ 2 * b)) * weylElement u v t)
    (h₃ : ∀ s ≠ 0, ∀ t ≠ 0, weylElement u v s * (weylElement u v 1)⁻¹ * (weylElement u v t * (weylElement u v 1)⁻¹) =
      weylElement u v (s * t) * (weylElement u v 1)⁻¹) :
    ∃ ρ : SpecialLinearGroup (Fin 2) F →* G,
      (∀ a, ρ (lowerUnipotent a) = u a) ∧ ∀ b, ρ (upperUnipotent b) = v b := by
  have R : UnipotentRelations u v := ⟨hu, hWitness, h₁, h₂, h₃⟩
  exact ⟨⟨⟨bruhatMap u v, R.bruhat_map_one⟩, R.bruhat_map_mul⟩, R.bruhat_map_lower_unipotent,
    fun b => UnipotentRelations.bruhat_map_upper_unipotent b⟩

end AuxiliaryTheory.PrimeCoordinates
