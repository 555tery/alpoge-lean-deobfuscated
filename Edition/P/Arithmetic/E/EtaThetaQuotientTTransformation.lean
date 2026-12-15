/- Reading edition
Proves the T transformation of the theta over eta quotient components, combining the eta
shift factor with a root of unity identity under the admissible parameter conditions.
-/

module
public import P.Arithmetic.T.ThetaComponentTransformationStatements

@[expose] public section

namespace ArithmeticCore.ExtendedVars.RationalPlaces

open ArithmeticResults Real Matrix UpperHalfPlane
open scoped MatrixGroups ModularForm

namespace ThetaEtaTTransform

theorem eta_add_one (z : ℂ) :
    ModularForm.eta (z + 1) = Complex.exp (2 * π * Complex.I / 24) * ModularForm.eta z := by
  have hq : ∀ m : ℕ, ModularForm.eta_q m (z + 1) = ModularForm.eta_q m z := by
    intro m
    rw [ModularForm.eta_q_eq_pow, ModularForm.eta_q_eq_pow, mul_add, mul_one, Complex.exp_add,
      Complex.exp_two_pi_mul_I, mul_one]
  simp only [ModularForm.eta, hq, Function.Periodic.qParam]
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem exp_phase_eq_scaledAddChar {p n s k : ℕ} [hp : Fact p.Prime] (hp20 : 20 ≤ p) (ht : admissibleParams p n s k)
    (N : ℤ) (hN : N ≡ 2 * n [ZMOD 48]) (x : Fin 3 → ZMod p) (hx : (N : ZMod p) = x ⬝ᵥ x) :
    Complex.exp (2 * π * Complex.I * N / (48 * p)) * Complex.exp (2 * π * Complex.I / 24) ^ s = scaledAddChar (x ⬝ᵥ x) := by
  have hLarge2 : (48 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 48 := by
      have : ((48 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
      exact (ZMod.natCast_eq_zero_iff 48 p).mp this
    have hle : p ≤ 48 := Nat.le_of_dvd (by norm_num) hd
    have hpr := hp.out
    interval_cases p <;> first | omega | norm_num at hpr
  obtain ⟨w, hw⟩ : ∃ w : ℤ, (48 : ZMod p) * w = 1 :=
    ⟨((48 : ZMod p)⁻¹).val, by simp [mul_inv_cancel₀ hLarge2]⟩
  obtain ⟨u, hu⟩ : (p : ℤ) ∣ 48 * w - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hw, sub_self]
  obtain ⟨j, hj⟩ : (48 : ℤ) ∣ N - 2 * n := (Int.ModEq.dvd hN.symm)
  obtain ⟨t, hTMul⟩ : ∃ t : ℕ, n + s * p = 24 * t := by
    obtain ⟨hn, hAuxBound, hc⟩ := ht
    have h3 : (n + s * p) % 3 = 0 := by
      rcases hc with ⟨hp3, rfl, -⟩ | ⟨hp3, rfl, -⟩ <;>
        rcases hn with rfl | rfl | rfl | rfl <;> omega
    have hInvPow8 : (n + s * p) % 8 = 0 := by
      rcases hc with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> omega
    exact ⟨(n + s * p) / 24, by omega⟩
  have hinv : (48 : ZMod p)⁻¹ = (w : ZMod p) := inv_eq_of_mul_eq_one_right hw
  have hchar : scaledAddChar (x ⬝ᵥ x) = Complex.exp (2 * π * Complex.I * ((w * N : ℤ) : ℂ) / p) := by
    rw [scaledAddChar, ← hx, hinv, ← Int.cast_mul, ZMod.stdAddChar_coe]
  rw [hchar, ← Complex.exp_nat_mul, ← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-(u * t - 2 * s * w + j * u), ?_⟩
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hu' : (48 * w - 1 : ℂ) = p * u := by exact_mod_cast hu
  have hj' : (N : ℂ) - 2 * n = 48 * j := by exact_mod_cast hj
  have ht' : (n : ℂ) + s * p = 24 * t := by exact_mod_cast hTMul
  push_cast
  field_simp
  linear_combination 24 * (-((N : ℂ) + 2 * p * s) * hu' - p * u * hj' - 2 * p * u * ht')

end ThetaEtaTTransform

open ThetaEtaTTransform in
theorem theta_eta_T_transformation : SpanCoverTTransformation := by
  intro p n s k _ κ hp20 ht hκ τ x
  have hT : ((ModularGroup.T • τ : ℍ) : ℂ) = (τ : ℂ) + 1 := by
    rw [modular_T_smul, coe_vadd]
    push_cast
    ring
  have hden : denom ModularGroup.T τ = 1 := by simp [denom, ModularGroup.coe_T]
  rw [ModularForm.SL_slash_apply, hden, _root_.one_zpow, mul_one]
  simp only [etaTwist, thetaComponent]
  rw [hT, eta_add_one, mul_pow, ← mul_assoc, ← mul_assoc, ← tsum_mul_right, ← tsum_mul_left]
  congr 1
  congr 1
  funext v
  split_ifs with hWitness
  · by_cases h0 : κ v = 0
    · simp [h0]
    have hCongr3 : v ⬝ᵥ v ≡ 2 * n [ZMOD 48] := by
      have hsq := hκ.1 v
      split_ifs at hsq with hc
      · exact hc.2
      · exact absurd (pow_eq_zero_iff two_ne_zero |>.mp hsq) h0
    have hx : (((v ⬝ᵥ v : ℤ)) : ZMod p) = x ⬝ᵥ x := by
      subst hWitness
      simp [dotProduct]
    rw [← exp_phase_eq_scaledAddChar hp20 ht _ hCongr3 x hx]
    have hsplit : Complex.exp (2 * π * Complex.I * ((τ : ℂ) + 1) * ((v ⬝ᵥ v : ℤ) : ℂ) / (48 * p)) =
        Complex.exp (2 * π * Complex.I * τ * ((v ⬝ᵥ v : ℤ) : ℂ) / (48 * p)) *
          Complex.exp (2 * π * Complex.I * ((v ⬝ᵥ v : ℤ) : ℂ) / (48 * p)) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    rw [hsplit]
    ring
  · simp

end ArithmeticCore.ExtendedVars.RationalPlaces
