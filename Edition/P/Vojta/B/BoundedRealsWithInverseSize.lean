/- Reading edition
Introduces reals whose size counts both the value and its inverse, and proves closure
facts for bounded families under projection, inversion, division, natural number inverses
and quotients by quantities at least one.
-/

import P.Vojta.C.ComputablyBoundedSizeCalculus

noncomputable section

namespace ArithmeticCore.Vojta

structure RealWithInverse where
  val : ℝ

abbrev ofReal2 (x : ℝ) : RealWithInverse := ⟨x⟩

instance : HasSize RealWithInverse := ⟨fun x => sz x.val + sz x.val⁻¹⟩

namespace ShiftChainCondition
variable {α : Type} [HasSize α]

theorem bounded_mk_of_inv {f : α → ℝ} (h : ShiftChainCondition f) (h' : ShiftChainCondition fun a =>
    (f a)⁻¹) : ShiftChainCondition fun a => ofReal2 (f a) := h.pair2 h'

@[fun_prop] theorem bounded_val {f : α → RealWithInverse} (h : ShiftChainCondition f) : ShiftChainCondition fun a => (f a).val :=
  h.of_sz_le fun _ => Nat.le_add_right _ _

theorem bounded_val_inv {f : α → RealWithInverse} (h : ShiftChainCondition f) : ShiftChainCondition fun a =>
    (f a).val⁻¹ := h.of_sz_le fun _ => Nat.le_add_left _ _

theorem bounded_div_val {f : α → ℝ} {g : α → RealWithInverse} (hf : ShiftChainCondition f) (hg :
    ShiftChainCondition g) : ShiftChainCondition fun a => f a / (g a).val :=
  hf.real_mul hg.bounded_val_inv

theorem bounded_inv_of_one_le (f : α → ℝ) (h : ∀ a, 1 ≤ f a) : ShiftChainCondition fun a => (f a)⁻¹ :=
    (const (1 : ℝ)).of_abs_le3 fun a => by
  rw [abs_inv, abs_of_nonneg (zero_le_one.trans (h a))]
  exact inv_le_one_of_one_le₀ (h a)

theorem bounded_nat_inv (f : α → ℕ) : ShiftChainCondition fun a => (f a : ℝ)⁻¹ := (const (1 : ℝ)).of_abs_le3 fun a => by
  rw [abs_inv, Nat.abs_cast]
  exact Nat.cast_inv_le_one _

theorem bounded_mk_div {f : α → RealWithInverse} {g : α → ℝ} (hf : ShiftChainCondition f) (hg :
    ShiftChainCondition g) (h : ∀ a, 1 ≤ g a) :
    ShiftChainCondition fun a => ofReal2 ((f a).val / g a) :=
  bounded_mk_of_inv (hf.bounded_val.real_mul (bounded_inv_of_one_le g h)) (by simpa using hg.bounded_div_val hf)

theorem choose {β : Type} [HasSize β] {Q : α → β → Prop} {B : α → ℕ} (hB : ShiftChainCondition B) (h : ∀ a, ∃ b, sz b ≤ B a ∧ Q a b) :
    ∃ c : α → β, ShiftChainCondition c ∧ ∀ a, Q a (c a) := by
  choose c h1 h2 using h
  exact ⟨c, hB.of_sz_le h1, h2⟩

end ShiftChainCondition

end ArithmeticCore.Vojta
