/- Reading edition
Builds the residue field of a base valuation with reduction maps, transfers each
directional valuation to a valuation on that field, and checks constants form a subfield
and derivations descend compatibly.
-/

import P.Arithmetic.L.LocalRealizabilityConditions
import P.Arithmetic.C.CharTwoValuedFieldGrowth

noncomputable section
namespace ArithmeticCore.GaussNorm
open Classical ArithmeticCore.ValuationComplexes

theorem le_iff_dim_lt_or_eq_and_order_ge2 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : x ≤ y ↔ size2 x < size2 y ∨
    size2 x = size2 y ∧ secondaryOrder y ≤ secondaryOrder x := by
  lift x to Multiplicative (ℝ ×ₗ ℤ) using hx
  lift y to Multiplicative (ℝ ×ₗ ℤ) using hy
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff]
  simp [size2, secondaryOrder]

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D)
local notation "ι" => algebraMap K F

theorem base_indicator_le_of_direction_le2 {g h : F} (d : S.Dir) (a : S.w d g ≤ S.w d h) : S.projectedUnitValuation g ≤
    S.projectedUnitValuation h := by
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  have hh : h ≠ 0 := by rintro rfl; simp [hg] at a
  rw [le_iff_dim_lt_or_eq_and_order_ge2 (by simpa using hg) (by simpa using hh)] at a ⊢
  rw [S.size, S.size] at a
  rw [S.real2, S.real2]
  exact a.imp id fun b => ⟨b.1, le_rfl⟩
theorem dir_lt_of_base_lt2 {g h : F} (d : S.Dir) (a : S.projectedUnitValuation g < S.projectedUnitValuation h) : S.w d g < S.w d h :=
  lt_of_not_ge fun b => a.not_ge (base_indicator_le_of_direction_le2 S d b)
theorem dir_lt_one_of_base_lt_one {g : F} (d : S.Dir) (a : S.projectedUnitValuation g < 1) : S.w d g < 1 := by
  simpa using dir_lt_of_base_lt2 S (h := 1) d (by simpa using a)
theorem dir_le_const_iff_order_nonneg {g : F} {c : K} (d : S.Dir) (hg : g ≠ 0) (a : S.projectedUnitValuation g =
    S.projectedUnitValuation (ι c)) :
    S.w d g ≤ S.w d (ι c) ↔ 0 ≤ secondaryOrder (S.w d g) := by
  have hc : ι c ≠ 0 := fun e => by simp [e, hg] at a
  rw [le_iff_dim_lt_or_eq_and_order_ge2 (by simpa using hg) ((S.w d).ne_zero_iff.2 hc), S.size, S.size, a, S.const]
  simp

abbrev ResidueField4 : Type := IsLocalRing.ResidueField S.projectedUnitValuation.valuationSubring
def residue3 (f : F) : ResidueField4 S := if h : S.projectedUnitValuation f ≤
    1 then IsLocalRing.residue S.projectedUnitValuation.valuationSubring ⟨f, h⟩ else 0
variable {S} {f g : F}
theorem residue_of_le_one (a : S.projectedUnitValuation f ≤ 1) : residue3 S f =
    IsLocalRing.residue S.projectedUnitValuation.valuationSubring ⟨f, a⟩ := dif_pos a
theorem residue_add5 (a : S.projectedUnitValuation f ≤ 1) (b : S.projectedUnitValuation g ≤ 1) : residue3 S (f + g) =
    residue3 S f + residue3 S g := by
  rw [residue_of_le_one a, residue_of_le_one b, residue_of_le_one (S.projectedUnitValuation.map_add_le a b), ← map_add]; rfl
theorem base_indicator_mul_le_one (a : S.projectedUnitValuation f ≤ 1) (b : S.projectedUnitValuation g ≤ 1) :
    S.projectedUnitValuation (f * g) ≤ 1 := by rw [map_mul]; exact mul_le_one' a b
theorem residue_mul5 (a : S.projectedUnitValuation f ≤ 1) (b : S.projectedUnitValuation g ≤ 1) : residue3 S (f * g) =
    residue3 S f * residue3 S g := by
  rw [residue_of_le_one a, residue_of_le_one b, residue_of_le_one (base_indicator_mul_le_one a b), ← map_mul]; rfl
theorem residue_one3 : residue3 S 1 = 1 := by rw [residue_of_le_one (by simp)]; exact map_one _
theorem residue_eq_zero_iff6 (a : S.projectedUnitValuation f ≤ 1) : residue3 S f = 0 ↔ S.projectedUnitValuation f < 1 := by
  rw [residue_of_le_one a, IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]
theorem reduce_eq_zero_of_lt_one (a : S.projectedUnitValuation f < 1) : residue3 S f = 0 := (residue_eq_zero_iff6 a.le).2 a
theorem residue_sub (a : S.projectedUnitValuation f ≤ 1) (b : S.projectedUnitValuation g ≤ 1) : residue3 S (f - g) =
    residue3 S f - residue3 S g := by
  rw [eq_sub_iff_add_eq, ← residue_add5 (S.projectedUnitValuation.map_sub_le a b) b, sub_add_cancel]
theorem residue_eq_iff_sub_lt_one (a : S.projectedUnitValuation f ≤ 1) (b : S.projectedUnitValuation g ≤ 1) :
    residue3 S f = residue3 S g ↔ S.projectedUnitValuation (f - g) < 1 := by
  rw [← residue_eq_zero_iff6 (S.projectedUnitValuation.map_sub_le a b), residue_sub a b, sub_eq_zero]
theorem exists_lift_residue (x : ResidueField4 S) : ∃ f, S.projectedUnitValuation f ≤ 1 ∧ residue3 S f = x := by
  obtain ⟨f, rfl⟩ := IsLocalRing.residue_surjective x
  exact ⟨f, f.2, residue_of_le_one f.2⟩
def up (x : ResidueField4 S) : F := (exists_lift_residue x).choose
theorem base_indicator_up_le_one (x : ResidueField4 S) : S.projectedUnitValuation (up x) ≤ 1 := (exists_lift_residue x).choose_spec.1
theorem lift_reduce_sub_lt_one (a : S.projectedUnitValuation f ≤ 1) : S.projectedUnitValuation (up (residue3 S f) -
    f) < 1 := (residue_eq_iff_sub_lt_one (base_indicator_up_le_one _) a).1 (exists_lift_residue _).choose_spec.2
def directionalResidueValue (d : S.Dir) (x : ResidueField4 S) : Γ := if x = 0 then 0 else S.w d (up x)
theorem lowerUnit_reduce_eq (d : S.Dir) (a : S.projectedUnitValuation f = 1) : directionalResidueValue d (residue3 S f) = S.w d f := by
  rw [directionalResidueValue, if_neg (fun e => ((residue_eq_zero_iff6 a.le).1 e).ne a)]
  exact (S.w d).map_eq_of_sub_lt (dir_lt_of_base_lt2 S d (a ▸ lift_reduce_sub_lt_one a.le))
theorem lowerUnit_zero (d : S.Dir) : directionalResidueValue d 0 = 0 := if_pos rfl
theorem lowerUnit_reduce_le (d : S.Dir) (a : S.projectedUnitValuation f ≤ 1) : directionalResidueValue d (residue3 S f) ≤ S.w d f := by
  rcases a.lt_or_eq with b | b
  · rw [reduce_eq_zero_of_lt_one b, lowerUnit_zero]; exact zero_le'
  · exact (lowerUnit_reduce_eq d b).le
theorem eq_zero_or_unit_lift (x : ResidueField4 S) : x = 0 ∨ ∃ f, S.projectedUnitValuation f = 1 ∧ residue3 S f = x := by
  obtain ⟨f, a, rfl⟩ := exists_lift_residue x
  exact a.lt_or_eq.imp reduce_eq_zero_of_lt_one fun b => ⟨f, b, rfl⟩
def val (d : S.Dir) : Valuation (ResidueField4 S) Γ where
  toFun := directionalResidueValue d
  map_zero' := lowerUnit_zero d
  map_one' := by rw [← residue_one3, lowerUnit_reduce_eq d (by simp), map_one]
  map_mul' x y := by
    rcases eq_zero_or_unit_lift x with rfl | ⟨f, a, rfl⟩
    · rw [zero_mul, lowerUnit_zero, zero_mul]
    rcases eq_zero_or_unit_lift y with rfl | ⟨g, b, rfl⟩
    · rw [mul_zero, lowerUnit_zero, mul_zero]
    rw [← residue_mul5 a.le b.le, lowerUnit_reduce_eq d a, lowerUnit_reduce_eq d b, lowerUnit_reduce_eq d (by rw [map_mul,
        a, b, one_mul]), map_mul]
  map_add_le_max' x y := by
    show directionalResidueValue d (x + y) ≤ max (directionalResidueValue d x) (directionalResidueValue d y)
    rcases eq_zero_or_unit_lift x with rfl | ⟨f, a, rfl⟩
    · rw [zero_add]; exact le_max_right _ _
    rcases eq_zero_or_unit_lift y with rfl | ⟨g, b, rfl⟩
    · rw [add_zero]; exact le_max_left _ _
    rw [← residue_add5 a.le b.le, lowerUnit_reduce_eq d a, lowerUnit_reduce_eq d b]
    exact (lowerUnit_reduce_le d (S.projectedUnitValuation.map_add_le a.le b.le)).trans ((S.w d).map_add f g)
theorem val_apply3 (d : S.Dir) (x : ResidueField4 S) : val d x = directionalResidueValue d x := rfl
variable (S) in
def constants5 : Subfield (ResidueField4 S) where
  carrier := {x | ∃ c : K, S.projectedUnitValuation (ι c) ≤ 1 ∧ residue3 S (ι c) = x}
  mul_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, by rw [map_mul]; exact base_indicator_mul_le_one ha hb, by rw [map_mul, residue_mul5 ha hb]⟩
  one_mem' := ⟨1, by simp, by rw [map_one, residue_one3]⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, by rw [map_add]; exact S.projectedUnitValuation.map_add_le ha hb, by rw [map_add, residue_add5 ha hb]⟩
  zero_mem' := ⟨0, by simp, reduce_eq_zero_of_lt_one (by simp)⟩
  neg_mem' := by
    rintro _ ⟨a, ha, rfl⟩
    refine ⟨-a, by simpa using ha, ?_⟩
    rw [map_neg, ← zero_sub, residue_sub (by simp) ha, reduce_eq_zero_of_lt_one (by simp), zero_sub]
  inv_mem' := by
    rintro _ ⟨a, ha, rfl⟩
    rcases ha.lt_or_eq with b | b
    · exact ⟨0, by simp, by rw [reduce_eq_zero_of_lt_one b, inv_zero, reduce_eq_zero_of_lt_one (by simp)]⟩
    · have h0 : ι a ≠ 0 := fun e => by simp [e] at b
      have h1 : S.projectedUnitValuation (ι a⁻¹) ≤ 1 := by rw [map_inv₀, map_inv₀, b, inv_one]
      refine ⟨a⁻¹, h1, eq_inv_of_mul_eq_one_left ?_⟩
      rw [← residue_mul5 h1 ha, map_inv₀, inv_mul_cancel₀ h0, residue_one3]

theorem base_two_lt_one : S.projectedUnitValuation 2 < 1 := by simpa using S.small
theorem base_indicator_mul_lt_one_of_lt_of_le (a : S.projectedUnitValuation f < 1) (b : S.projectedUnitValuation g ≤ 1) :
    S.projectedUnitValuation (f * g) < 1 := by
  rw [map_mul]; exact mul_lt_one_of_lt_of_le a b

theorem exists_derivation_scale (h : DiophantineExamples.HasAdaptedDerivativeParameter S ∅) : ∃ c : K, c ≠ 0 ∧
    (∀ g, S.projectedUnitValuation (D g / ι c) ≤ S.projectedUnitValuation g) ∧
    (∀ g, S.projectedUnitValuation g ≤ 1 → S.projectedUnitValuation (D g / ι c) < 1 →
        ∃ a, S.projectedUnitValuation a ≤ 1 ∧ S.projectedUnitValuation (g - a * a) < 1) ∧
    ∀ g d, S.projectedUnitValuation g = 1 → S.projectedUnitValuation (D g / ι c) = 1 → S.w d g ≤ 1 → S.w d (D g / ι c) ≤ 1 := by
  obtain ⟨τ, ⟨⟨h0, h1, h2⟩, h3⟩, h4, h5⟩ := h
  obtain ⟨c, hc⟩ := S.scale (D τ / τ)
  have c0 : ι c ≠ 0 := fun e => by simp [e, h0, h4] at hc
  have p1 : 0 < S.projectedUnitValuation (ι c) := zero_lt_iff.2 (S.projectedUnitValuation.ne_zero_iff.2 c0)
  have p2 : 0 < S.projectedUnitValuation τ := zero_lt_iff.2 (S.projectedUnitValuation.ne_zero_iff.2 h0)
  have e : S.projectedUnitValuation (D τ) = S.projectedUnitValuation (ι c) * S.projectedUnitValuation τ := by rw [← hc,
      ← map_mul, div_mul_cancel₀ _ h0]
  have hE : ∀ g, S.projectedUnitValuation (D g / ι c) ≤ S.projectedUnitValuation g := fun g => by
    have := h3 g
    rw [map_mul, e, ← mul_assoc] at this
    rw [map_div₀, div_le_iff₀ p1]; exact le_of_mul_le_mul_right this p2
  refine ⟨c, fun z => c0 (by rw [z, map_zero]), hE, fun g hg hD => ?_, fun g d hg hD hd => ?_⟩
  · obtain ⟨a, b, hr⟩ := h2 g
    have r1 : S.projectedUnitValuation (g - a ^ 2 - τ * b ^ 2) < 1 := hr.trans_lt (mul_lt_one_of_lt_of_le base_two_lt_one hg)
    have r2 : S.projectedUnitValuation (a ^ 2 + τ * b ^ 2) ≤ 1 := by
      have := S.projectedUnitValuation.map_sub_le hg r1.le
      rwa [show g - (g - a ^ 2 - τ * b ^ 2) = a ^ 2 + τ * b ^ 2 by ring] at this
    rw [h1, max_le_iff] at r2
    have ha : S.projectedUnitValuation a ≤ 1 := (pow_le_one_iff_of_nonneg zero_le' two_ne_zero).1 r2.1
    have hb : S.projectedUnitValuation (τ * b * (D b / ι c)) ≤ 1 := by
      refine le_trans ?_ r2.2
      rw [map_mul, map_mul, mul_assoc, pow_two]
      exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (hE b))
    have hImageEq2 : S.projectedUnitValuation (D τ / ι c * b ^ 2) < 1 := by
      have := S.projectedUnitValuation.map_sub_lt (S.projectedUnitValuation.map_sub_lt
          (S.projectedUnitValuation.map_sub_lt hD ((hE _).trans_lt r1))
        (base_indicator_mul_lt_one_of_lt_of_le base_two_lt_one (base_indicator_mul_le_one ha ((hE a).trans ha))))
            (base_indicator_mul_lt_one_of_lt_of_le base_two_lt_one hb)
      convert this using 2
      simp only [map_sub, pow_two, Derivation.leibniz, smul_eq_mul]; ring
    rw [map_mul, map_div₀, e, mul_div_cancel_left₀ _ p1.ne', ← map_mul] at hImageEq2
    refine ⟨a, ha, ?_⟩
    have := S.projectedUnitValuation.map_add_lt r1 hImageEq2
    rwa [show g - a ^ 2 - τ * b ^ 2 + τ * b ^ 2 = g - a * a by ring] at this
  · have hStepAux5 : g ≠ 0 := fun z => by simp [z] at hg
    rw [map_div₀, div_eq_one_iff_eq      p1.ne'] at hD
    have d0 : D g ≠ 0 := fun z => by     rw [z, map_zero] at hD; exact p1.ne hD
    have := (h5 g hStepAux5 (by rw [map_mul, hD, hg, one_mul, e]) d).2.1
      ((dir_le_const_iff_order_nonneg S (c := 1) d hStepAux5 (by simpa using hg)).1 (by simpa using hd))
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((S.w d).ne_zero_iff.2 c0))]
    exact (dir_le_const_iff_order_nonneg S d d0 hD).2 this

theorem reduce_deriv_lift_eq {c : K} (hE : ∀ g, S.projectedUnitValuation (D g / ι c) ≤ S.projectedUnitValuation g)
    (a : S.projectedUnitValuation f ≤ 1) :
    residue3 S (D (up (residue3 S f)) / ι c) = residue3 S (D f / ι c) := by
  rw [residue_eq_iff_sub_lt_one ((hE _).trans (base_indicator_up_le_one _)) ((hE _).trans a), ← sub_div, ← map_sub]
  exact (hE _).trans_lt (lift_reduce_sub_lt_one a)

def toCharTwoValuedField (h : DiophantineExamples.HasAdaptedDerivativeParameter S ∅) : CharTwoValuedField (ResidueField4 S) where
  D := S.Dir
  v := val
  C := constants5 S
  two := by rw [← one_add_one_eq_two, ← residue_one3, ← residue_add5 (by simp) (by simp), one_add_one_eq_two,
      reduce_eq_zero_of_lt_one base_two_lt_one]
  const := by
    rintro d _ ⟨c, hc, rfl⟩
    refine (lowerUnit_reduce_le d hc).trans ?_
    rcases hc.lt_or_eq with b | b
    · exact (dir_lt_one_of_base_lt_one S d b).le
    · simpa using (dir_le_const_iff_order_nonneg S (c := 1) d (fun z => by simp [z] at b) (by simpa using b)).2 (S.const d c).ge
  reg x hx := by
    rcases eq_zero_or_unit_lift x with rfl | ⟨f, a, rfl⟩
    · exact (constants5 S).zero_mem
    obtain ⟨c, hc⟩ := S.regular f fun d => lowerUnit_reduce_eq d a ▸ hx d
    have h1 : S.projectedUnitValuation (ι c) ≤ 1 := by simpa using S.projectedUnitValuation.map_sub_le a.le hc.le
    exact ⟨c, h1, ((residue_eq_iff_sub_lt_one a.le h1).2 hc).symm⟩
  deriv6 x := residue3 S (D (up x) / ι (exists_derivation_scale h).choose)
  derivation_add x y := by
    have hE := (exists_derivation_scale h).choose_spec.2.1
    obtain ⟨f, a, rfl⟩ := exists_lift_residue x
    obtain ⟨g, b, rfl⟩ := exists_lift_residue y
    rw [← residue_add5 a b, reduce_deriv_lift_eq hE a, reduce_deriv_lift_eq hE b, reduce_deriv_lift_eq hE
        (S.projectedUnitValuation.map_add_le a b), map_add, add_div,
      residue_add5 ((hE _).trans a) ((hE _).trans b)]
  hDerivSq x y := by
    have hE := (exists_derivation_scale h).choose_spec.2.1
    obtain ⟨f, a, rfl⟩ := exists_lift_residue x
    obtain ⟨g, b, rfl⟩ := exists_lift_residue y
    have a2 := base_indicator_mul_le_one a a
    rw [pow_two, ← residue_mul5 a a, ← residue_mul5 a2 b, reduce_deriv_lift_eq hE b, reduce_deriv_lift_eq hE
        (base_indicator_mul_le_one a2 b), ← residue_mul5 a2 ((hE _).trans b),
      residue_eq_iff_sub_lt_one ((hE _).trans (base_indicator_mul_le_one a2 b)) (base_indicator_mul_le_one a2 ((hE _).trans b))]
    convert base_indicator_mul_lt_one_of_lt_of_le base_two_lt_one (base_indicator_mul_le_one
        (base_indicator_mul_le_one a b) ((hE f).trans a)) using 2
    simp only [Derivation.leibniz, smul_eq_mul]; ring
  derivative_one2 := by
    rw [← residue_one3, reduce_deriv_lift_eq (exists_derivation_scale h).choose_spec.2.1
        (by simp)]; exact reduce_eq_zero_of_lt_one (by simp)
  ker x hx := by
    obtain ⟨-, hE, h2, -⟩ := (exists_derivation_scale h).choose_spec
    obtain ⟨f, a, rfl⟩ := exists_lift_residue x
    rw [reduce_deriv_lift_eq hE a, residue_eq_zero_iff6 ((hE _).trans a)] at hx
    obtain ⟨b, hb, e⟩ := h2 f a hx
    exact ⟨residue3 S b, by rw [pow_two, ← residue_mul5 hb hb, residue_eq_iff_sub_lt_one a (base_indicator_mul_le_one hb hb)]; exact e⟩
  derived_le_of_brackets d x hx := by
    obtain ⟨-, hE, -, h3⟩ := (exists_derivation_scale h).choose_spec
    obtain ⟨f, a, rfl⟩ := exists_lift_residue x
    rw [reduce_deriv_lift_eq hE a]
    refine (lowerUnit_reduce_le d ((hE _).trans a)).trans ?_
    rcases ((hE f).trans a).lt_or_eq with b | b
    · exact (dir_lt_one_of_base_lt_one S d b).le
    · have a1 : S.projectedUnitValuation f = 1 := le_antisymm a (b ▸ hE f)
      exact h3 f d a1 b (lowerUnit_reduce_eq d a1 ▸ hx)

end ArithmeticCore.GaussNorm
