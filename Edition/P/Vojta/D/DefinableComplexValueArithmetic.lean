/- Reading edition
Proves definable complex valued families are closed under integer constants, addition,
subtraction, multiplication, negation, powers, inversion, division and definable case
splits, via polynomial evaluation and graph characterizations.
-/

import P.Vojta.B.BoundedPolynomialSizeAndDefinableValues
noncomputable section
namespace ArithmeticCore.Vojta.DefinableAlgebraOps
open ArithmeticCore.Vojta MvPolynomial
open scoped Classical

variable (holdsAtLocal : V.Vojta.PolynomialBoundProperties) (D : DefinableLogic) {Γ : GaussianRayAgreement}
include holdsAtLocal D

theorem definableValue_intCast {m : Γ.P → ℤ} (hm : ShiftChainCondition m) : IsDefinableValue Γ fun π _ =>
    (m π : ℂ) := definableValue_intCast_aux holdsAtLocal D hm

theorem definableValue_natCast {n : Γ.P → ℕ} (hn : ShiftChainCondition n) : IsDefinableValue Γ fun π _ => (n π : ℂ) :=
  (definableValue_intCast_aux holdsAtLocal D (m := fun π => (n π : ℤ)) hn.natCast_int).congr fun _ _ => (Int.cast_natCast _).symm

theorem definableValue_zero : IsDefinableValue Γ fun _ _ => (0 : ℂ) :=
  (definableValue_intCast_aux holdsAtLocal D (m := fun _ => (0 : ℤ)) (.const _)).congr fun _ _ => Int.cast_zero.symm

theorem definableValue_one : IsDefinableValue Γ fun _ _ => (1 : ℂ) :=
  (definableValue_intCast_aux holdsAtLocal D (m := fun _ => (1 : ℤ)) (.const _)).congr fun _ _ => Int.cast_one.symm

theorem definableValue_aeval_binary {φ ψ : ∀ π, Γ.X π → ℂ} (h : IsDefinableValue Γ φ) (h' : IsDefinableValue Γ ψ)
    (f : MvPolynomial (Unit ⊕ Unit) ℤ) :
    IsDefinableValue Γ fun π x => aeval (Sum.elim (fun _ => φ π x) fun _ => ψ π x) f :=
  definableValue_aeval holdsAtLocal D (W := fun _ => Unit ⊕ Unit) (fun _ =>
      f) (.const _) (definableFamily_sum_elim (definableFamily_unit h) (definableFamily_unit h'))

theorem definableValue_add {φ ψ : ∀ π, Γ.X π → ℂ} (h : IsDefinableValue Γ φ) (h' : IsDefinableValue Γ ψ) :
    IsDefinableValue Γ fun π x => φ π x + ψ π x :=
  (definableValue_aeval_binary holdsAtLocal D h h' (X (.inl ()) + X (.inr ()))).congr fun _ _ => by simp

theorem definableValue_sub {φ ψ : ∀ π, Γ.X π → ℂ} (h : IsDefinableValue Γ φ) (h' : IsDefinableValue Γ ψ) :
    IsDefinableValue Γ fun π x => φ π x - ψ π x :=
  (definableValue_aeval_binary holdsAtLocal D h h' (X (.inl ()) - X (.inr ()))).congr fun _ _ => by simp

theorem definableValue_mul {φ ψ : ∀ π, Γ.X π → ℂ} (h : IsDefinableValue Γ φ) (h' : IsDefinableValue Γ ψ) :
    IsDefinableValue Γ fun π x => φ π x * ψ π x :=
  (definableValue_aeval_binary holdsAtLocal D h h' (X (.inl ()) * X (.inr ()))).congr fun _ _ => by simp

theorem definableValue_neg {φ : ∀ π, Γ.X π → ℂ} (h : IsDefinableValue Γ φ) : IsDefinableValue Γ fun π x => -φ π x :=
  (definableValue_aeval_binary holdsAtLocal D h h (-X (.inl ()))).congr fun _ _ => by simp

theorem definableValue_pow {φ : ∀ π, Γ.X π → ℂ} {n : Γ.P → ℕ} (h : IsDefinableValue Γ φ) (hn : ShiftChainCondition n) :
    IsDefinableValue Γ fun π x => φ π x ^ n π :=
  (definableValue_aeval holdsAtLocal D (W := fun _ => Unit) (fun π => X () ^ n π)
    (shiftChain_size_of_bounded (g := fun π => n π * 1) (hn.mul (.const 1)) fun π =>
        bounded_pow7 holdsAtLocal (bounded_X7 holdsAtLocal _) _) (definableFamily_unit h)).congr
    fun _ _ => by simp

omit holdsAtLocal D in
theorem eq_inv_iff_mul_eq_one_or_both_zero2 (a φ : ℂ) : a = φ⁻¹ ↔ a * φ = 1 ∨ (φ = 0 ∧ a = 0) := by
  rcases eq_or_ne φ 0 with h | h
  · simp [h]
  · rw [mul_eq_one_iff_eq_inv₀ h]
    simp [h]

theorem definableValue_inv {φ : ∀ π, Γ.X π → ℂ} (h : IsDefinableValue Γ φ) : IsDefinableValue Γ fun π x => (φ π x)⁻¹ :=
  definableValue_of_graph D fun _ ρ _ ha => (D.or (definable_eq_values D (definableValue_mul holdsAtLocal D ha
      (h.pull ρ)) (definableValue_one holdsAtLocal D))
    (D.and (definable_eq_values D (h.pull ρ) (definableValue_zero holdsAtLocal D)) (definable_eq_values D ha
        (definableValue_zero holdsAtLocal D)))).congr fun _ _ => eq_inv_iff_mul_eq_one_or_both_zero2 _ _

theorem definableValue_div {φ ψ : ∀ π, Γ.X π → ℂ} (h : IsDefinableValue Γ φ) (h' : IsDefinableValue Γ ψ) :
    IsDefinableValue Γ fun π x => φ π x / ψ π x :=
  (definableValue_mul holdsAtLocal D h (definableValue_inv holdsAtLocal D h')).congr fun _ _ => div_eq_mul_inv _ _

omit holdsAtLocal in
theorem definableValue_ite {R : ∀ π, Γ.X π → Prop} {φ ψ : ∀ π, Γ.X π → ℂ} [∀ π x, Decidable (R π x)] (hR : UniformlyDefinable Γ R)
    (h : IsDefinableValue Γ φ) (h' : IsDefinableValue Γ ψ) : IsDefinableValue Γ fun π x => if R π x then φ π x else ψ π x :=
  definableValue_of_graph D fun _ ρ _ ha => (D.or (D.and (hR.pull ρ) (definable_eq_values D ha (h.pull ρ)))
    (D.and (D.not (hR.pull ρ)) (definable_eq_values D ha (h'.pull ρ)))).congr fun π x => by
      by_cases hc : R (ρ.par π) (ρ.pt x) <;> simp [hc]

end ArithmeticCore.Vojta.DefinableAlgebraOps
