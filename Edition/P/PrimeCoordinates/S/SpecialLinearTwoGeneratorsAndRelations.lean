/- Reading edition
Proves that elementary unipotents generate SL2 over local rings and constructs group
homomorphisms over fields from unipotent, Weyl and torus relations.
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
def diagonalTorus (t : Aˣ) : SpecialLinearGroup (Fin 2) A := ⟨!![(t⁻¹ : Aˣ), 0; 0, t], by simp [det_fin_two]⟩

private theorem det_entries_eq_one (g : SpecialLinearGroup (Fin 2) A) : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
  have h := g.det_coe
  rwa [det_fin_two] at h

private theorem ext_entries {g k : SpecialLinearGroup (Fin 2) A} (hTopLeftEq : g 0 0 = k 0 0) (hPairZeroOne : g 0 1 = k 0 1)
    (hPowerLowerBound : g 1 0 = k 1 0) (hTopLeftEqOne : g 1 1 = k 1 1) : g = k := by
  ext i j
  fin_cases i <;> fin_cases j <;> assumption

private theorem mul_entry (g k : SpecialLinearGroup (Fin 2) A) (i j : Fin 2) :
    (g * k) i j = g i 0 * k 0 j + g i 1 * k 1 j := by
  change (g.1 * k.1) i j = _
  rw [Matrix.mul_apply, Fin.sum_univ_two]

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

private theorem factor_of_lower_left_mul_eq_one (g : SpecialLinearGroup (Fin 2) A) (c' : A) (hc : g 1 0 * c' = 1) :
    g = upperUnipotent ((g 0 0 - 1) * c') * lowerUnipotent (g 1 0) * upperUnipotent ((g 1 1 - 1) * c') := by
  have hd := det_entries_eq_one g
  apply ext_entries <;> simp only [mul_entry, lower_unipotent_zero_zero, lower_unipotent_zero_one,
      lower_unipotent_one_zero, lower_unipotent_one_one, upper_unipotent_zero_zero, upper_unipotent_zero_one,
    upper_unipotent_one_zero, upper_unipotent_one_one]
  · linear_combination (1 - g 0 0) * hc
  · linear_combination (-c') * hd - (g 0 1 + (g 0 0 - 1) * (g 1 1 - 1) * c') * hc
  · ring
  · linear_combination (1 - g 1 1) * hc

theorem closure_unipotents_eq_top [IsLocalRing A] :
    Subgroup.closure (Set.range (lowerUnipotent (A := A)) ∪ Set.range upperUnipotent) = ⊤ := by
  set H := Subgroup.closure (Set.range (lowerUnipotent (A := A)) ∪ Set.range upperUnipotent)
  have hl : ∀ α : A, lowerUnipotent α ∈ H := fun α => Subgroup.subset_closure (Or.inl ⟨α, rfl⟩)
  have hu : ∀ β : A, upperUnipotent β ∈ H := fun β => Subgroup.subset_closure (Or.inr ⟨β, rfl⟩)
  have hunit : ∀ g : SpecialLinearGroup (Fin 2) A, IsUnit (g 1 0) → g ∈ H := by
    intro g hg
    obtain ⟨c', hc⟩ := hg.exists_right_inv
    rw [factor_of_lower_left_mul_eq_one g c' hc]
    exact H.mul_mem (H.mul_mem (hu _) (hl _)) (hu _)
  rw [eq_top_iff]
  intro g _
  have hsum : IsUnit (g 0 0 * g 1 1 + g 1 0 * -g 0 1) := by
    rw [show g 0 0 * g 1 1 + g 1 0 * -g 0 1 = 1 by linear_combination det_entries_eq_one g]
    exact isUnit_one
  rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add hsum with ha | hc
  · obtain ⟨a', ha'⟩ := (isUnit_of_mul_isUnit_left ha).exists_right_inv
    have hmem : lowerUnipotent ((1 - g 1 0) * a') * g ∈ H := by
      apply hunit
      rw [show (lowerUnipotent ((1 - g 1 0) * a') * g) 1 0 = 1 by
        rw [mul_entry, lower_unipotent_one_zero, lower_unipotent_one_one]
        linear_combination (1 - g 1 0) * ha']
      exact isUnit_one
    exact (H.mul_mem_cancel_left (hl _)).1 hmem
  · exact hunit g (isUnit_of_mul_isUnit_left hc)

theorem factor_of_lower_left_eq_zero (g : SpecialLinearGroup (Fin 2) A) (h : g 1 0 = 0) :
    ∃ (t : Aˣ) (β : A), g = diagonalTorus t * upperUnipotent β := by
  have hd : g 0 0 * g 1 1 = 1 := by linear_combination det_entries_eq_one g + g 0 1 * h
  refine ⟨⟨g 1 1, g 0 0, by rw [mul_comm, hd], hd⟩, g 0 1 * g 1 1, ?_⟩
  apply ext_entries <;> simp only [mul_entry, diagonal_torus_zero_zero, diagonal_torus_zero_one,
      diagonal_torus_one_zero, diagonal_torus_one_one, upper_unipotent_zero_zero, upper_unipotent_zero_one,
    upper_unipotent_one_zero, upper_unipotent_one_one, Units.inv_mk]
  · ring
  · linear_combination (-g 0 1) * hd
  · rw [h]; ring
  · ring
end
def weylElement {F G : Type} [Field F] [Group G] (u v : F → G) (t : F) : G := u t * v (-t⁻¹) * u t

section
variable {F : Type} [Field F]

private theorem weyl_element_entries {t : F} (ht : t ≠ 0) :
    weylElement (lowerUnipotent (A := F)) upperUnipotent t 0 0 = 0 ∧ weylElement (lowerUnipotent (A := F)) upperUnipotent t 0 1 = -t⁻¹ ∧
      weylElement (lowerUnipotent (A := F)) upperUnipotent t 1 0 = t ∧ weylElement (lowerUnipotent (A :=
          F)) upperUnipotent t 1 1 = 0 := by
  simp only [weylElement, mul_entry, lower_unipotent_zero_zero, lower_unipotent_zero_one, lower_unipotent_one_zero,
      lower_unipotent_one_one, upper_unipotent_zero_zero, upper_unipotent_zero_one,
    upper_unipotent_one_zero, upper_unipotent_one_one]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

theorem weyl_mul_inv_weyl_one (t : Fˣ) :
    weylElement (lowerUnipotent (A := F)) upperUnipotent t * (weylElement (lowerUnipotent (A :=
        F)) upperUnipotent 1)⁻¹ = diagonalTorus t := by
  obtain ⟨hTZeroZero, hTZeroOne, t10, t11⟩ := weyl_element_entries t.ne_zero
  obtain ⟨hPart1, hValZeroOne, hValOneZero, hRest4⟩ := weyl_element_entries (one_ne_zero (α := F))
  rw [mul_inv_eq_iff_eq_mul]
  apply ext_entries <;> simp [mul_entry, hTZeroZero, hTZeroOne, t10, t11, hPart1, hValZeroOne, hValOneZero, hRest4]

private theorem weyl_one_mul_upper_neg (a : F) :
    weylElement (lowerUnipotent (A := F)) upperUnipotent 1 * upperUnipotent (-a) = lowerUnipotent a *
        weylElement (lowerUnipotent (A := F)) upperUnipotent 1 := by
  obtain ⟨hPart1, hValZeroOne, hValOneZero, hRest4⟩ := weyl_element_entries (one_ne_zero (α := F))
  apply ext_entries <;> simp [mul_entry, hPart1, hValZeroOne, hValOneZero, hRest4]
end

private structure UnipotentRelations {F G : Type} [Field F] [Group G] (u v : F → G) : Prop where
  u_add : ∀ a b, u (a + b) = u a * u b
  v_add : ∀ a b, v (a + b) = v a * v b
  weyl_mul_u : ∀ t ≠ 0, ∀ a, weylElement u v t * u a = v (-a / t ^ 2) * weylElement u v t
  weyl_mul_v : ∀ t ≠ 0, ∀ b, weylElement u v t * v b = u (-(t ^ 2 * b)) * weylElement u v t
  torus_mul : ∀ s ≠ 0, ∀ t ≠ 0, weylElement u v s * (weylElement u v 1)⁻¹ * (weylElement u v t * (weylElement u v 1)⁻¹) =
    weylElement u v (s * t) * (weylElement u v 1)⁻¹

private def torusElement {F G : Type} [Field F] [Group G] (u v : F → G) (t : F) : G := weylElement u v t * (weylElement u v 1)⁻¹

private def bruhatMap {F G : Type} [Field F] [Group G] (u v : F → G) (g : SpecialLinearGroup (Fin 2) F) : G :=
  open Classical in
  if g 1 0 = 0 then torusElement u v (g 1 1) * v (g 0 1 * g 1 1)
  else v (g 0 0 / g 1 0) * weylElement u v (g 1 0) * v (g 1 1 / g 1 0)

namespace UnipotentRelations
variable {F G : Type} [Field F] [Group G] {u v : F → G}

private theorem first_eq_one (R : UnipotentRelations u v) : u 0 = 1 := by
  have h := R.u_add 0 0
  rwa [add_zero, left_eq_mul] at h

private theorem v_zero (R : UnipotentRelations u v) : v 0 = 1 := by
  have h := R.v_add 0 0
  rwa [add_zero, left_eq_mul] at h

private theorem u_neg (R : UnipotentRelations u v) (a : F) : u (-a) = (u a)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← R.u_add, neg_add_cancel, R.first_eq_one]

private theorem v_neg (R : UnipotentRelations u v) (a : F) : v (-a) = (v a)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← R.v_add, neg_add_cancel, R.v_zero]

private theorem weyl_neg (R : UnipotentRelations u v) (t : F) : weylElement u v (-t) = (weylElement u v t)⁻¹ := by
  simp only [weylElement, inv_neg, R.u_neg, R.v_neg, _root_.mul_inv_rev, mul_assoc]

private theorem weyl_eq_v_mul_u_mul_v (R : UnipotentRelations u v) {t : F} (ht : t ≠ 0) : weylElement u v t =
    v (-t⁻¹) * u t * v (-t⁻¹) := by
  have h := R.weyl_mul_u t ht t
  rw [show -t / t ^ 2 = -t⁻¹ by field_simp, mul_inv_eq_iff_eq_mul.symm] at h
  calc weylElement u v t = weylElement u v t * u t * (u t)⁻¹ := by group
    _ = v (-t⁻¹) * weylElement u v t * (u t)⁻¹ := by rw [← h];  group
    _ = v (-t⁻¹) * u t * v (-t⁻¹) := by rw [weylElement]; group

private theorem u_eq_v_mul_weyl_mul_v (R : UnipotentRelations u v) {t : F} (ht : t ≠ 0) : u t = v t⁻¹ * weylElement u v t * v t⁻¹ := by
  rw [R.weyl_eq_v_mul_u_mul_v ht, R.v_neg]
  group

private theorem weyl_one_mul_u (R : UnipotentRelations u v) (a : F) : weylElement u v 1 * u a = v (-a) * weylElement u v 1 := by
  simpa using R.weyl_mul_u 1 one_ne_zero a

private theorem weyl_one_mul_v (R : UnipotentRelations u v) (b : F) : weylElement u v 1 * v b = u (-b) * weylElement u v 1 := by
  simpa using R.weyl_mul_v 1 one_ne_zero b

private theorem v_mul_torus (R : UnipotentRelations u v) {t : F} (ht : t ≠ 0) (β : F) :
    v β * torusElement u v t = torusElement u v t * v (β * t ^ 2) := by
  have h₁ := R.weyl_mul_u t ht (-(β * t ^ 2))
  have h₂ := R.weyl_one_mul_u (-(β * t ^ 2))
  rw [show - -(β * t ^ 2) / t ^ 2 = β by field_simp] at h₁
  rw [neg_neg] at h₂
  calc v β * torusElement u v t = weylElement u v t * u (-(β * t ^ 2)) * (weylElement u v 1)⁻¹ := by rw [h₁, torusElement, mul_assoc]
    _ = torusElement u v t * (weylElement u v 1 * u (-(β * t ^ 2))) * (weylElement u v 1)⁻¹ := by rw [torusElement]; group
    _ = torusElement u v t * v (β * t ^ 2) := by rw [h₂]; group

private theorem weyl_one_mul_torus (R : UnipotentRelations u v) {t : F} (ht : t ≠ 0) :
    weylElement u v 1 * torusElement u v t = weylElement u v t⁻¹ := by
  have hu := R.weyl_one_mul_u t
  have hWitness := R.weyl_one_mul_v (-t⁻¹)
  rw [neg_neg] at hWitness
  rw [R.weyl_eq_v_mul_u_mul_v (inv_ne_zero ht), inv_inv, torusElement, ← mul_assoc, mul_inv_eq_iff_eq_mul]
  calc weylElement u v 1 * weylElement u v t = weylElement u v 1 * u t * v (-t⁻¹) * u t := by simp only [weylElement, mul_assoc]
    _ = v (-t) * (weylElement u v 1 * v (-t⁻¹)) * u t := by rw [hu]; group
    _ = v (-t) * u t⁻¹ * (weylElement u v 1 * u t) := by rw [hWitness]; group
    _ = v (-t) * u t⁻¹ * v (-t) * weylElement u v 1 := by rw [hu]; group

private theorem weyl_mul_torus (R : UnipotentRelations u v) {s t : F} (hs : s ≠ 0) (ht : t ≠ 0) :
    weylElement u v s * torusElement u v t = weylElement u v (s * t⁻¹) := by
  have h := R.torus_mul s hs t⁻¹ (inv_ne_zero ht)
  calc weylElement u v s * torusElement u v t = weylElement u v s * (weylElement u v 1)⁻¹ * (weylElement u v 1 *
      torusElement u v t) := by group
    _ = weylElement u v s * (weylElement u v 1)⁻¹ * (weylElement u v t⁻¹ * (weylElement u v 1)⁻¹) * weylElement u v 1 := by
      rw [R.weyl_one_mul_torus ht]; group
    _ = weylElement u v (s * t⁻¹) := by rw [h]; group

private theorem weyl_one_mul_weyl (R : UnipotentRelations u v) {t : F} (ht : t ≠ 0) :
    weylElement u v 1 * weylElement u v t = torusElement u v (-t⁻¹) := by
  have hneg : (-1 : F) ≠ 0 := neg_ne_zero.2 one_ne_zero
  have hWeylNegOneEqInv : weylElement u v (-1) = (weylElement u v 1)⁻¹ := R.weyl_neg 1
  have hTorusNegOneMulNegOne := R.torus_mul (-1) hneg (-1) hneg
  rw [hWeylNegOneEqInv, neg_mul_neg, one_mul, mul_inv_cancel] at hTorusNegOneMulNegOne
  have hTorusInvMulNegOne := R.torus_mul t⁻¹ (inv_ne_zero ht) (-1) hneg
  rw [hWeylNegOneEqInv, mul_neg_one] at hTorusInvMulNegOne
  calc weylElement u v 1 * weylElement u v t = weylElement u v 1 * torusElement u v t * weylElement u v 1 *
      1 := by rw [torusElement]; group
    _ = weylElement u v t⁻¹ * weylElement u v 1 *
        ((weylElement u v 1)⁻¹ * (weylElement u v 1)⁻¹ * ((weylElement u v 1)⁻¹ * (weylElement u v 1)⁻¹)) := by
      rw [R.weyl_one_mul_torus ht, hTorusNegOneMulNegOne]
    _ = torusElement u v (-t⁻¹) := by rw [torusElement, ← hTorusInvMulNegOne]; group

private theorem bruhat_map_of_lower_left_eq_zero {g : SpecialLinearGroup (Fin 2) F} (h : g 1 0 = 0) :
    bruhatMap u v g = torusElement u v (g 1 1) * v (g 0 1 * g 1 1) := ite_eq_left h

private theorem bruhat_map_of_lower_left_ne_zero {g : SpecialLinearGroup (Fin 2) F} (h : g 1 0 ≠ 0) :
    bruhatMap u v g = v (g 0 0 / g 1 0) * weylElement u v (g 1 0) * v (g 1 1 / g 1 0) := ite_eq_right h

private theorem bruhat_map_upper_unipotent (b : F) : bruhatMap u v (upperUnipotent b) = v b := by
  rw [bruhat_map_of_lower_left_eq_zero (upper_unipotent_one_zero b)]
  simp [torusElement]

private theorem bruhat_map_one (R : UnipotentRelations u v) : bruhatMap u v 1 = 1 := by
  have h : (1 : SpecialLinearGroup (Fin 2) F) = upperUnipotent 0 := by apply ext_entries <;> simp
  rw [h, bruhat_map_upper_unipotent, R.v_zero]

private theorem bruhat_map_weyl_one (R : UnipotentRelations u v) : bruhatMap u v (weylElement lowerUnipotent
    upperUnipotent 1) = weylElement u v 1 := by
  obtain ⟨hPart1, -, hValOneZero, hRest4⟩ := weyl_element_entries (one_ne_zero (α := F))
  rw [bruhat_map_of_lower_left_ne_zero (by rw [hValOneZero]; exact one_ne_zero), hPart1, hValOneZero, hRest4]
  simp [R.v_zero]

private theorem bruhat_map_upper_mul (R : UnipotentRelations u v) (β : F) (g : SpecialLinearGroup (Fin 2) F) :
    bruhatMap u v (upperUnipotent β * g) = v β * bruhatMap u v g := by
  have hTopLeft : (upperUnipotent β * g) 0 0 = g 0 0 + β * g 1 0 := by simp [mul_entry]
  have hTopRight : (upperUnipotent β * g) 0 1 = g 0 1 + β * g 1 1 := by simp [mul_entry]
  have hBottomLeft : (upperUnipotent β * g) 1 0 = g 1 0 := by simp [mul_entry]
  have hBottomRight : (upperUnipotent β * g) 1 1 = g 1 1 := by simp [mul_entry]
  by_cases hc : g 1 0 = 0
  · have hd : g 1 1 ≠ 0 := by
      intro hd
      simpa [hc, hd] using det_entries_eq_one g
    rw [bruhat_map_of_lower_left_eq_zero hc, bruhat_map_of_lower_left_eq_zero (hBottomLeft.trans hc), hTopRight,
        hBottomRight, ← mul_assoc, R.v_mul_torus hd, mul_assoc,
      ← R.v_add]
    congr 2
    ring
  · rw [bruhat_map_of_lower_left_ne_zero hc, bruhat_map_of_lower_left_ne_zero (hBottomLeft ▸ hc), hTopLeft,
      hBottomLeft, hBottomRight, ← mul_assoc, ← mul_assoc, ← R.v_add]
    congr 3
    field_simp
    ring

private theorem bruhat_map_weyl_one_mul (R : UnipotentRelations u v) (g : SpecialLinearGroup (Fin 2) F) :
    bruhatMap u v (weylElement lowerUnipotent upperUnipotent 1 * g) = weylElement u v 1 * bruhatMap u v g := by
  obtain ⟨hPart1, hValZeroOne, hValOneZero, hRest4⟩ := weyl_element_entries (one_ne_zero (α := F))
  set W : SpecialLinearGroup (Fin 2) F := weylElement lowerUnipotent upperUnipotent 1
  have hTopLeft : (W * g) 0 0 = -g 1 0 := by simp [mul_entry, hPart1, hValZeroOne]
  have hTopRight : (W * g) 0 1 = -g 1 1 := by simp [mul_entry, hPart1, hValZeroOne]
  have hBottomLeft : (W * g) 1 0 = g 0 0 := by simp [mul_entry, hValOneZero, hRest4]
  have hBottomRight : (W * g) 1 1 = g 0 1 := by simp [mul_entry, hValOneZero, hRest4]
  have hDetEqOne := det_entries_eq_one g
  by_cases hc : g 1 0 = 0
  ·
    have hDiagMulEqOne : g 0 0 * g 1 1 = 1 := by linear_combination hDetEqOne + g 0 1 * hc
    have hd : g 1 1 ≠ 0 := right_ne_zero_of_mul_eq_one hDiagMulEqOne
    have ha : g 0 0 = (g 1 1)⁻¹ := eq_inv_of_mul_eq_one_left hDiagMulEqOne
    rw [bruhat_map_of_lower_left_eq_zero hc, bruhat_map_of_lower_left_ne_zero
        (hBottomLeft ▸ left_ne_zero_of_mul_eq_one hDiagMulEqOne), hTopLeft, hBottomLeft, hBottomRight, hc, neg_zero,
      zero_div, R.v_zero, one_mul, ← mul_assoc, R.weyl_one_mul_torus hd, ha, div_inv_eq_mul]
  by_cases ha : g 0 0 = 0
  ·
    have hb : g 0 1 = -(g 1 0)⁻¹ := by
      field_simp
      linear_combination -hDetEqOne + g 1 1 * ha
    rw [bruhat_map_of_lower_left_ne_zero hc, bruhat_map_of_lower_left_eq_zero (hBottomLeft.trans ha), hTopRight,
        hBottomRight, ha, zero_div, R.v_zero, one_mul, ← mul_assoc,
      R.weyl_one_mul_weyl hc, hb, neg_mul_neg, div_eq_mul_inv]
  ·
    have hs : -(g 0 0 / g 1 0) ≠ 0 := neg_ne_zero.2 (div_ne_zero ha hc)
    have ht : -(g 1 0)⁻¹ ≠ 0 := neg_ne_zero.2 (inv_ne_zero hc)
    have hleft : (-(g 0 0 / g 1 0))⁻¹ = -g 1 0 / g 0 0 := by field_simp
    have hmid : -(g 0 0 / g 1 0) * (-(g 1 0)⁻¹)⁻¹ = g 0 0 := by field_simp
    have hright : -g 1 0 / g 0 0 * (-(g 1 0)⁻¹) ^ 2 + g 1 1 / g 1 0 = g 0 1 / g 0 0 := by
      field_simp
      linear_combination hDetEqOne
    rw [bruhat_map_of_lower_left_ne_zero hc, bruhat_map_of_lower_left_ne_zero (hBottomLeft ▸ ha), hTopLeft, hBottomLeft, hBottomRight]
    symm
    calc weylElement u v 1 * (v (g 0 0 / g 1 0) * weylElement u v (g 1 0) * v (g 1 1 / g 1 0))
        = weylElement u v 1 * v (g 0 0 / g 1 0) * weylElement u v (g 1 0) * v (g 1 1 / g 1 0) := by group
      _ = u (-(g 0 0 / g 1 0)) * (weylElement u v 1 * weylElement u v (g 1 0)) * v (g 1 1 / g 1 0) := by
        rw [R.weyl_one_mul_v]; group
      _ = v (-g 1 0 / g 0 0) * weylElement u v (-(g 0 0 / g 1 0)) * (v (-g 1 0 / g 0 0) * torusElement u v (-(g 1 0)⁻¹)) *
          v (g 1 1 / g 1 0) := by
        rw [R.u_eq_v_mul_weyl_mul_v hs, R.weyl_one_mul_weyl hc, hleft]; group
      _ = v (-g 1 0 / g 0 0) * (weylElement u v (-(g 0 0 / g 1 0)) * torusElement u v (-(g 1 0)⁻¹)) *
          (v (-g 1 0 / g 0 0 * (-(g 1 0)⁻¹) ^ 2) * v (g 1 1 / g 1 0)) := by
        rw [R.v_mul_torus ht]; group
      _ = v (-g 1 0 / g 0 0) * weylElement u v (g 0 0) * v (g 0 1 / g 0 0) := by
        rw [R.weyl_mul_torus hs ht, hmid, ← R.v_add, hright]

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
  have hBetaMemMultipliers : ∀ β : F, upperUnipotent β ∈ R.multipliers2 := fun β g => by
    rw [R.bruhat_map_upper_mul, bruhat_map_upper_unipotent]
  have hWeylOne : weylElement lowerUnipotent upperUnipotent (1 : F) ∈ R.multipliers2 := fun g => by
    rw [R.bruhat_map_weyl_one_mul, R.bruhat_map_weyl_one]
  have hAMemMultipliers : ∀ a : F, lowerUnipotent a ∈ R.multipliers2 := fun a => by
    rw [← R.multipliers2.mul_mem_cancel_right hWeylOne, ← weyl_one_mul_upper_neg]
    exact R.multipliers2.mul_mem hWeylOne (hBetaMemMultipliers _)
  have htop : ⊤ ≤ R.multipliers2 := by
    rw [← closure_unipotents_eq_top, Subgroup.closure_le]
    rintro _ (⟨a, rfl⟩ | ⟨b, rfl⟩)
    exacts [hAMemMultipliers a, hBetaMemMultipliers b]
  exact htop (Subgroup.mem_top x) g

private theorem bruhat_map_lower_unipotent (R : UnipotentRelations u v) (a : F) : bruhatMap u v (lowerUnipotent a) = u a := by
  have h := congrArg (bruhatMap u v) (weyl_one_mul_upper_neg a)
  rw [R.bruhat_map_mul, R.bruhat_map_mul, R.bruhat_map_weyl_one, bruhat_map_upper_unipotent, R.weyl_one_mul_v, neg_neg] at h
  exact (mul_right_cancel h).symm
end UnipotentRelations

theorem exists_hom_of_unipotent_relations {F G : Type} [Field F] [Group G] (u v : F → G) (hu : ∀ a b, u (a + b) = u a * u b)
    (hWitness : ∀ a b, v (a + b) = v a * v b)
    (h₁ : ∀ t ≠ 0, ∀ a, weylElement u v t * u a = v (-a / t ^ 2) * weylElement u v t)
    (h₂ : ∀ t ≠ 0, ∀ b, weylElement u v t * v b = u (-(t ^ 2 * b)) * weylElement u v t)
    (h₃ : ∀ s ≠ 0, ∀ t ≠ 0, weylElement u v s * (weylElement u v 1)⁻¹ * (weylElement u v t * (weylElement u v 1)⁻¹) =
      weylElement u v (s * t) * (weylElement u v 1)⁻¹) :
    ∃ ρ : SpecialLinearGroup (Fin 2) F →* G, (∀ a, ρ (lowerUnipotent a) = u a) ∧ ∀ b, ρ (upperUnipotent b) = v b :=
  have R : UnipotentRelations u v := ⟨hu, hWitness, h₁, h₂, h₃⟩
  ⟨MonoidHom.mk' (bruhatMap u v) R.bruhat_map_mul, R.bruhat_map_lower_unipotent, UnipotentRelations.bruhat_map_upper_unipotent⟩
end AuxiliaryTheory.PrimeCoordinates
