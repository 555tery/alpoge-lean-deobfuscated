/- Reading edition
Extends a ring homomorphism to fractions with nonvanishing denominators and constructs a
compatible point reduction under explicit fraction representation hypotheses.
-/

module
public import P.Arithmetic.R.ResidueMapAlgebraicProperties

@[expose] public section

noncomputable section

namespace ArithmeticCore.FrobeniusProjectiveFiltration

open coordinateData.V FunctionFields IntermediateField Module Polynomial

variable {k L residueField6 boundedField : Type} [Field k] [Field L] [Algebra k L] [Field residueField6] [Field boundedField] [Algebra residueField6 boundedField]

section Construction

variable {A : Subring L} (ρ : A →+* boundedField)

def localizationAtKernel : Subring L where
  carrier := {f | ∃ b : A, ρ b ≠ 0 ∧ f * b ∈ A}
  mul_mem' := by
    rintro f g ⟨b, hb, hfb⟩ ⟨c, hc, hgEq8⟩
    refine ⟨b * c, by rw [map_mul]; exact mul_ne_zero hb hc, ?_⟩
    have e : f * g * ((b * c : A) : L) = (f * b) * (g * c) := by push_cast; ring
    rw [e]
    exact mul_mem hfb hgEq8
  one_mem' := ⟨1, by simp, by simp⟩
  add_mem' := by
    rintro f g ⟨b, hb, hfb⟩ ⟨c, hc, hgEq8⟩
    refine ⟨b * c, by rw [map_mul]; exact mul_ne_zero hb hc, ?_⟩
    have e : (f + g) * ((b * c : A) : L) = (f * b) * c + (g * c) * b := by push_cast; ring
    rw [e]
    exact add_mem (mul_mem hfb c.2) (mul_mem hgEq8 b.2)
  zero_mem' := ⟨1, by simp, by simp⟩
  neg_mem' := by
    rintro f ⟨b, hb, hfb⟩
    exact ⟨b, hb, by rw [neg_mul]; exact neg_mem hfb⟩

theorem mem_localization_at_kernel {f : L} : f ∈ localizationAtKernel ρ ↔ ∃ b : A, ρ b ≠ 0 ∧ f * b ∈ A :=
  Iff.rfl

def localizedValue (f : localizationAtKernel ρ) : boundedField :=
  ρ ⟨f * (mem_localization_at_kernel ρ |>.1 f.2).choose, (mem_localization_at_kernel ρ |>.1 f.2).choose_spec.2⟩ /
    ρ (mem_localization_at_kernel ρ |>.1 f.2).choose

theorem localized_value_eq_div (f : localizationAtKernel ρ) (b : A) (hb : ρ b ≠ 0) (h : (f : L) * b ∈ A) :
    localizedValue ρ f = ρ ⟨f * b, h⟩ / ρ b := by
  obtain ⟨hb₀, h₀⟩ := (mem_localization_at_kernel ρ |>.1 f.2).choose_spec
  set b₀ := (mem_localization_at_kernel ρ |>.1 f.2).choose
  have e : (⟨f * b₀, h₀⟩ : A) * b = ⟨f * b, h⟩ * b₀ := Subtype.ext (by push_cast; ring)
  have e' := congrArg ρ e
  rw [map_mul, map_mul] at e'
  rw [localizedValue, div_eq_div_iff hb₀ hb, e']

def localizedHom : localizationAtKernel ρ →+* boundedField where
  toFun := localizedValue ρ
  map_one' := by
    rw [localized_value_eq_div ρ 1 1 (by simp) (by simp)]
    have e : (⟨((1 : localizationAtKernel ρ) : L) * ((1 : A) : L), by simp⟩ : A) = 1 := Subtype.ext (by simp)
    rw [e, map_one, div_one]
  map_mul' := by
    intro f g
    obtain ⟨b, hb, hfb⟩ := (mem_localization_at_kernel ρ).1 f.2
    obtain ⟨c, hc, hgEq8⟩ := (mem_localization_at_kernel ρ).1 g.2
    have hbc : ρ (b * c) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hb hc
    have e : ((f * g : localizationAtKernel ρ) : L) * ((b * c : A) : L) = (f * b) * (g * c) := by
      push_cast; ring
    have hm : ((f * g : localizationAtKernel ρ) : L) * ((b * c : A) : L) ∈ A := e ▸ mul_mem hfb hgEq8
    rw [localized_value_eq_div ρ _ _ hbc hm, localized_value_eq_div ρ f b hb hfb, localized_value_eq_div ρ g c hc hgEq8,
      show (⟨_, hm⟩ : A) = ⟨_, hfb⟩ * ⟨_, hgEq8⟩ from Subtype.ext e, map_mul, map_mul, mul_div_mul_comm]
  map_zero' := by
    rw [localized_value_eq_div ρ 0 1 (by simp) (by simp)]
    have e : (⟨((0 : localizationAtKernel ρ) : L) * ((1 : A) : L), by simp⟩ : A) = 0 := Subtype.ext (by simp)
    rw [e, map_zero, zero_div]
  map_add' := by
    intro f g
    obtain ⟨b, hb, hfb⟩ := (mem_localization_at_kernel ρ).1 f.2
    obtain ⟨c, hc, hgEq8⟩ := (mem_localization_at_kernel ρ).1 g.2
    have hbc : ρ (b * c) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hb hc
    have e : ((f + g : localizationAtKernel ρ) : L) * ((b * c : A) : L) = (f * b) * c + b * (g * c) := by
      push_cast; ring
    have hm : ((f + g : localizationAtKernel ρ) : L) * ((b * c : A) : L) ∈ A :=
      e ▸ add_mem (mul_mem hfb c.2) (mul_mem b.2 hgEq8)
    rw [localized_value_eq_div ρ _ _ hbc hm, localized_value_eq_div ρ f b hb hfb, localized_value_eq_div ρ g c hc hgEq8,
      show (⟨_, hm⟩ : A) = ⟨_, hfb⟩ * c + b * ⟨_, hgEq8⟩ from Subtype.ext e, map_add, map_mul, map_mul,
      map_mul, div_add_div _ _ hb hc]

end Construction

theorem exists_reduction_of_fraction_reps (V : ValuationSubring k) (r : V →+* residueField6) (hr : Function.Surjective r)
    (hr₀ : ∀ a : V, r a = 0 ↔ V.valuation (a : k) < 1) (A : Subring L) (ρ : A →+* boundedField)
    (hBaseMem14 : ∀ a : V, algebraMap k L a ∈ A) (hρ : ∀ a : V, ρ ⟨algebraMap k L a, hBaseMem14 a⟩ = algebraMap residueField6 boundedField (r a))
    (hL : ∀ f : L, f ≠ 0 → ∃ (c : k) (a b : A), ρ a ≠ 0 ∧ ρ b ≠ 0 ∧ f = algebraMap k L c * a / b)
    (hFrac2 : ∀ g : boundedField, ∃ a b : A, ρ b ≠ 0 ∧ g = ρ a / ρ b) :
    ∃ R : FrobeniusPointReduction k L residueField6 boundedField, R.baseValuationSubring = V ∧ (∀ a : V, R.reduceBase a = r a) ∧
      ∀ a : A, (a : L) ∈ R.W ∧ R.residueMap8 a = ρ a := by
  classical
  have hNE : ∀ {b : A}, ρ b ≠ 0 → (b : L) ≠ 0 := fun {b} hb h => hb (by
    rw [show b = 0 from Subtype.ext h, map_zero])
  let W : ValuationSubring L :=
    { toSubring := localizationAtKernel ρ
      mem_or_inv_mem' := by
        intro f
        by_cases hf : f = 0
        · left
          rw [hf]
          exact (localizationAtKernel ρ).zero_mem
        obtain ⟨c, a, b, ha, hb, rfl⟩ := hL f hf
        have hc0 : c ≠ 0 := by rintro rfl; simp at hf
        rcases V.mem_or_inv_mem c with hc | hc
        · left
          refine ⟨b, hb, ?_⟩
          have e : algebraMap k L c * a / b * b = algebraMap k L ((⟨c, hc⟩ : V) : k) * a := by
            rw [div_mul_cancel₀ _ (hNE hb)]
          rw [e]
          exact mul_mem (hBaseMem14 _) a.2
        · right
          refine ⟨a, ha, ?_⟩
          have e : (algebraMap k L c * a / b)⁻¹ * a = algebraMap k L ((⟨c⁻¹, hc⟩ : V) : k) * b := by
            have := hNE ha
            have : algebraMap k L c ≠ 0 := (_root_.map_ne_zero _).2 hc0
            simp only [map_inv₀]
            field_simp
          rw [e]
          exact mul_mem (hBaseMem14 _) b.2 }
  have hMemW7 : ∀ {f : L}, f ∈ W ↔ ∃ b : A, ρ b ≠ 0 ∧ f * b ∈ A := Iff.rfl
  have hRadical : W.comap (algebraMap k L) = V := by
    ext c
    rw [ValuationSubring.mem_comap]
    constructor
    · rintro ⟨b, hb, hcb⟩
      by_contra hc
      have hc0 : c ≠ 0 := by rintro rfl; exact hc (zero_mem V)
      have hci : c⁻¹ ∈ V := (V.mem_or_inv_mem c).resolve_left hc
      have hr0 : r ⟨c⁻¹, hci⟩ = 0 := (hr₀ _).2 ((V.valuation.one_lt_val_iff hc0).1
        (lt_of_not_ge (fun h => hc ((V.valuation_le_one_iff c).1 h))))
      apply hb
      have e : b = (⟨algebraMap k L ((⟨c⁻¹, hci⟩ : V) : k), hBaseMem14 _⟩ : A) * ⟨_, hcb⟩ := Subtype.ext (by
        have : algebraMap k L c ≠ 0 := (_root_.map_ne_zero _).2 hc0
        simp only [Subring.coe_mul, map_inv₀]
        field_simp)
      rw [e, map_mul, hρ, hr0, map_zero, zero_mul]
    · intro hc
      exact ⟨1, by simp, by simpa using hBaseMem14 ⟨c, hc⟩⟩
  have hMapEq22 : ∀ (a : A) (h : (a : L) ∈ W), localizedHom ρ ⟨a, h⟩ = ρ a := by
    intro a h
    change localizedValue ρ ⟨a, h⟩ = ρ a
    rw [localized_value_eq_div ρ _ 1 (by simp) (by simp), map_one, div_one]
    congr 1
    exact Subtype.ext (by simp)
  let R : FrobeniusPointReduction k L residueField6 boundedField :=
    { W := W
      residueMap10 := localizedHom ρ
      baseMap9 := r.comp (ValuationSubring.inclusion _ _ hRadical.le)
      residue_surjective2 := by
        intro g
        obtain ⟨a, b, hb, rfl⟩ := hFrac2 g
        have hm : (a : L) / b * b ∈ A := by rw [div_mul_cancel₀ _ (hNE hb)]; exact a.2
        refine ⟨⟨(a : L) / b, b, hb, hm⟩, ?_⟩
        change localizedValue ρ ⟨(a : L) / b, b, hb, hm⟩ = _
        rw [localized_value_eq_div ρ _ b hb hm]
        congr 2
        exact Subtype.ext (div_mul_cancel₀ _ (hNE hb))
      redEqZeroIff := by
        intro f
        rw [← ValuationSubring.valuation_lt_one_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
        constructor
        · intro h hu
          exact (hu.map (localizedHom ρ)).ne_zero h
        · intro hu
          by_contra h
          obtain ⟨b, hb, hfb⟩ := (hMemW7).1 f.2
          change localizedValue ρ f ≠ 0 at h
          rw [localized_value_eq_div ρ f b hb hfb] at h
          have ha : ρ ⟨_, hfb⟩ ≠ 0 := fun h' => h (by rw [h', zero_div])
          have hfNeZero2 : (f : L) ≠ 0 := fun h' => ha (by
            rw [show (⟨_, hfb⟩ : A) = 0 from Subtype.ext (by simp [h']), map_zero])
          have hinv : (f : L)⁻¹ ∈ W := ⟨⟨_, hfb⟩, ha, by
            rw [show (f : L)⁻¹ * (((⟨_, hfb⟩ : A)) : L) = b by
              simp only; rw [← mul_assoc, inv_mul_cancel₀ hfNeZero2, one_mul]]
            exact b.2⟩
          exact hu (isUnit_iff_exists_inv.2 ⟨⟨_, hinv⟩, Subtype.ext (mul_inv_cancel₀ hfNeZero2)⟩)
      baseRedSurjective := by
        intro y
        obtain ⟨x, rfl⟩ := hr y
        exact ⟨⟨x, hRadical.ge x.2⟩, rfl⟩
      redAlgebraMap := by
        intro a
        change localizedHom ρ ⟨_, _⟩ = algebraMap residueField6 boundedField (r ⟨a, _⟩)
        rw [← hρ ⟨a, hRadical.le a.2⟩]
        exact hMapEq22 ⟨_, hBaseMem14 ⟨a, hRadical.le a.2⟩⟩ _ }
  refine ⟨R, hRadical, fun a => ?_, fun a => ?_⟩
  · have h : (a : k) ∈ R.baseValuationSubring := hRadical.ge a.2
    exact FrobeniusPointReduction.reduceBase_coe (R := R) ⟨(a : k), h⟩
  · have h : (a : L) ∈ R.W := ⟨1, by simp, by simp⟩
    refine ⟨h, ?_⟩
    rw [show (a : L) = ((⟨a, h⟩ : R.W) : L) from rfl, FrobeniusPointReduction.reduce_coe]
    exact hMapEq22 a h

end ArithmeticCore.FrobeniusProjectiveFiltration
