/- Reading edition
Uses the iterated Leibniz rule to construct Taylor homomorphisms, prove uniqueness from
differential identities on generators, and construct truncated maps when the required
factorial is invertible.
-/

import Mathlib
import P.AdditionalResults.D.DerivationPolynomialAndHeightEstimates

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.G.Iterate3

open Finset PowerSeries

theorem iterate_derivation_add2 {A : Type} [CommRing A] (D : Derivation ℤ A A) (n : ℕ) (a b : A) :
    (⇑D)^[n] (a + b) = (⇑D)^[n] a + (⇑D)^[n] b := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply, map_add, ih]

theorem iterate_zero3 {A : Type} [CommRing A] (D : Derivation ℤ A A) (n : ℕ) :
    (⇑D)^[n] (0 : A) = 0 :=
  Function.iterate_fixed (map_zero D) n

theorem iterate_derivation_succ_one {A : Type} [CommRing A] (D : Derivation ℤ A A) (n : ℕ) :
    (⇑D)^[n + 1] (1 : A) = 0 := by
  rw [Function.iterate_succ_apply, Derivation.map_one_eq_zero, iterate_zero3]

theorem iterate_derivation_mul2 {A : Type} [CommRing A] (D : Derivation ℤ A A) (n : ℕ) (a b : A) :
    (⇑D)^[n] (a * b) =
      ∑ hInjective28 ∈ antidiagonal n, n.choose hInjective28.1 • ((⇑D)^[hInjective28.1] a * (⇑D)^[hInjective28.2] b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_antidiagonal_choose_succ_nsmul (M := A) (fun i j => (⇑D)^[i] a * (⇑D)^[j] b) n]
    simp only [Function.iterate_succ_apply', ih, map_sum, map_nsmul, Derivation.leibniz,
      smul_eq_mul, nsmul_add, sum_add_distrib]
    congr 1
    refine sum_congr rfl fun hInjective28 hij => ?_
    rw [n.choose_symm_of_eq_add (mem_antidiagonal.1 hij).symm, mul_comm]

theorem choose_mul_factorials {O : Type} [CommRing O] (i j : ℕ) :
    ((i + j).choose i : O) * (Nat.factorial i : O) * (Nat.factorial j : O) =
      (Nat.factorial (i + j) : O) := by
  rw [Nat.choose_symm_add]
  have h := congrArg (fun n : ℕ => (n : O)) (Nat.add_choose_mul_factorial_mul_factorial i j)
  push_cast at h
  exact h

noncomputable def trunc {A O : Type} [CommRing A] [CommRing O] (D : Derivation ℤ A A)
    (α : A →+* O) (T : ℕ) (b : A) : Polynomial O :=
  ∑ j ∈ range T, Polynomial.C (α ((⇑D)^[j] b) * Ring.inverse (Nat.factorial j : O)) *
    Polynomial.X ^ j

theorem trunc_coeff {A O : Type} [CommRing A] [CommRing O] (D : Derivation ℤ A A)
    (α : A →+* O) (T : ℕ) (b : A) (n : ℕ) :
    (trunc D α T b).coeff n =
      if n < T then α ((⇑D)^[n] b) * Ring.inverse (Nat.factorial n : O) else 0 := by
  rw [trunc, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp only [mem_range]

theorem eval_eq_mod_pow_of_pow_dvd_sub {O : Type} [CommRing O] (t : O) (T : ℕ) {p q : Polynomial O}
    (h : Polynomial.X ^ T ∣ p - q) :
    Ideal.Quotient.mk (Ideal.span {t ^ T}) (p.eval t) =
      Ideal.Quotient.mk (Ideal.span {t ^ T}) (q.eval t) := by
  rw [Ideal.Quotient.eq, ← Polynomial.eval_sub, Ideal.mem_span_singleton]
  simpa using Polynomial.eval_dvd (x := t) h

theorem factorial_is_unit_of_le {O : Type} [CommRing O] {T j : ℕ} (hT : IsUnit (Nat.factorial T : O))
    (hj : j ≤ T) : IsUnit (Nat.factorial j : O) :=
  isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.factorial_dvd_factorial hj)) hT

theorem choose_mul_inv_factorial {O : Type} [CommRing O] (i j : ℕ) (mul_inv_and_inv_mul_of_isUnit : IsUnit (Nat.factorial i : O))
    (hFactJ : IsUnit (Nat.factorial j : O)) (isUnit_det2 : IsUnit (Nat.factorial (i + j) : O)) :
    ((i + j).choose i : O) * Ring.inverse (Nat.factorial (i + j) : O) =
      Ring.inverse (Nat.factorial i : O) * Ring.inverse (Nat.factorial j : O) := by
  have h := choose_mul_factorials (O := O) i j
  calc ((i + j).choose i : O) * Ring.inverse (Nat.factorial (i + j) : O)
      = ((i + j).choose i : O) * Ring.inverse (Nat.factorial (i + j) : O) *
          (Ring.inverse (Nat.factorial i : O) * (Nat.factorial i : O)) *
          (Ring.inverse (Nat.factorial j : O) * (Nat.factorial j : O)) := by
        rw [Ring.inverse_mul_cancel _ mul_inv_and_inv_mul_of_isUnit, Ring.inverse_mul_cancel _ hFactJ]; ring
    _ = Ring.inverse (Nat.factorial i : O) * Ring.inverse (Nat.factorial j : O) *
          (((i + j).choose i : O) * (Nat.factorial i : O) * (Nat.factorial j : O)) *
          Ring.inverse (Nat.factorial (i + j) : O) := by ring
    _ = Ring.inverse (Nat.factorial i : O) * Ring.inverse (Nat.factorial j : O) *
          ((Nat.factorial (i + j) : O) * Ring.inverse (Nat.factorial (i + j) : O)) := by
        rw [h]; ring
    _ = Ring.inverse (Nat.factorial i : O) * Ring.inverse (Nat.factorial j : O) := by
        rw [Ring.mul_inverse_cancel _ isUnit_det2, mul_one]

noncomputable def derivationTaylorHom {A L : Type} [CommRing A] [CommRing L] [Algebra ℚ L]
    (D : Derivation ℤ A A) (α : A →+* L) : A →+* PowerSeries L where
  toFun := derivationTaylorSeries D α
  map_one' := by
    ext n
    rcases n with _ | n
    · simp [derivationTaylorSeries]
    · simp [derivationTaylorSeries, iterate_derivation_succ_one]
  map_mul' := by
    intro a b
    ext n
    simp only [derivationTaylorSeries, coeff_mul, coeff_mk]
    rw [iterate_derivation_mul2, map_sum, smul_sum]
    refine sum_congr rfl fun hInjective28 hij => ?_
    obtain ⟨i, j⟩ := hInjective28
    have hn : i + j = n := mem_antidiagonal.1 hij
    subst hn
    rw [map_nsmul, map_mul, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, smul_mul_smul_comm]
    congr 1
    have h := choose_mul_factorials (O := ℚ) i j
    have hi : (Nat.factorial i : ℚ) ≠ 0 := by positivity
    have hj : (Nat.factorial j : ℚ) ≠ 0 := by positivity
    have hc : ((i + j).choose i : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right i j)).ne'
    rw [← h]
    field_simp
  map_zero' := by
    ext n
    simp [derivationTaylorSeries]
  map_add' := by
    intro a b
    ext n
    simp [derivationTaylorSeries, smul_add]

end CyclicIsogenyBounds.G.Iterate3

namespace CyclicIsogenyBounds.G

open Finset PowerSeries CyclicIsogenyBounds.G.Iterate3

theorem taylor_hom_and_derivative : TaylorHomAndDerivative := by
  intro A L _ _ _ D α
  refine ⟨⟨derivationTaylorHom D α, fun b => rfl⟩, ?_⟩
  intro b
  ext n
  rw [coeff_derivative]
  simp only [derivationTaylorSeries, coeff_mk]
  rw [← Function.iterate_succ_apply]
  have e : ((n : L) + 1) = ((n + 1 : ℕ) : L) := by push_cast; ring
  rw [e, mul_comm, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
  congr 1
  rw [Nat.factorial_succ]
  push_cast
  field_simp

theorem taylor_coefficient_derivation : TaylorCoefficientDerivation := by
  intro A _ _ D b
  ext j
  simp only [derivationTaylorSeries, coeff_mk, RingHom.id_apply]
  rw [map_rat_smul, ← Function.iterate_succ_apply, Function.iterate_succ_apply']

theorem taylor_uniqueness_on_generators : TaylorUniquenessOnGenerators := by
  intro Y L _ _ _ D S hS Φ hΦ
  have hDerivPhi : ∀ b, derivative (Φ b) = Φ (D b) := by
    intro b
    have hb : b ∈ Subring.closure S := hS ▸ Subring.mem_top b
    induction hb using Subring.closure_induction with
    | mem x hx => exact hΦ x hx
    | zero => simp
    | one => simp
    | add x y _ _ hx hy => simp only [map_add, hx, hy]
    | neg x _ hx => simp only [map_neg, hx]
    | mul x y _ _ hx hy => simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, hx, hy]
  have key : ∀ n b, coeff n (Φ b) =
      ((Nat.factorial n : ℚ))⁻¹ • constantCoeff (Φ ((⇑D)^[n] b)) := by
    intro n
    induction n with
    | zero => intro b; simp
    | succ n ih =>
      intro b
      have h1 := coeff_derivative (Φ b) n
      rw [hDerivPhi, ih, ← Function.iterate_succ_apply] at h1
      have e : coeff (n + 1) (Φ b) =
          ((n + 1 : ℚ))⁻¹ • (coeff (n + 1) (Φ b) * ((n : L) + 1)) := by
        rw [show ((n : L) + 1) = algebraMap ℚ L (n + 1) by simp, mul_comm, ← Algebra.smul_def,
          smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
      rw [e, ← h1, smul_smul]
      congr 1
      rw [Nat.factorial_succ]
      push_cast
      field_simp
  intro b
  ext n
  rw [key]
  simp only [derivationTaylorSeries, coeff_mk, RingHom.comp_apply]

end CyclicIsogenyBounds.G

namespace CyclicIsogenyBounds.G.Iterate3

open Finset PowerSeries

noncomputable def truncatedTaylorHom {A O : Type} [CommRing A] [CommRing O] (D : Derivation ℤ A A)
    (α : A →+* O) (t : O) (T : ℕ) (hT : IsUnit (Nat.factorial T : O)) :
    A →+* O ⧸ Ideal.span {t ^ T} where
  toFun b := Ideal.Quotient.mk _ ((trunc D α T b).eval t)
  map_one' := by
    show Ideal.Quotient.mk _ ((trunc D α T 1).eval t) = 1
    rw [← map_one (Ideal.Quotient.mk (Ideal.span {t ^ T})), ← Polynomial.eval_one (x := t)]
    apply eval_eq_mod_pow_of_pow_dvd_sub
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    rw [Polynomial.coeff_sub, trunc_coeff, if_pos hd, Polynomial.coeff_one]
    rcases d with _ | d
    · simp
    · simp [iterate_derivation_succ_one]
  map_mul' := by
    intro a b
    show Ideal.Quotient.mk _ ((trunc D α T (a * b)).eval t) =
      Ideal.Quotient.mk _ ((trunc D α T a).eval t) * Ideal.Quotient.mk _ ((trunc D α T b).eval t)
    rw [← map_mul, ← Polynomial.eval_mul]
    apply eval_eq_mod_pow_of_pow_dvd_sub
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    rw [Polynomial.coeff_sub, trunc_coeff, if_pos hd, Polynomial.coeff_mul, sub_eq_zero,
      iterate_derivation_mul2, map_sum, sum_mul]
    refine sum_congr rfl fun hInjective28 hij => ?_
    obtain ⟨i, j⟩ := hInjective28
    have hn : i + j = d := mem_antidiagonal.1 hij
    subst hn
    have hi : i < T := by omega
    have hj : j < T := by omega
    rw [trunc_coeff, trunc_coeff, if_pos hi, if_pos hj, map_nsmul, map_mul, nsmul_eq_mul]
    have e := choose_mul_inv_factorial (O := O) i j (factorial_is_unit_of_le hT hi.le) (factorial_is_unit_of_le hT hj.le)
      (factorial_is_unit_of_le hT hd.le)
    calc ((i + j).choose i : O) * (α ((⇑D)^[i] a) * α ((⇑D)^[j] b)) *
          Ring.inverse (Nat.factorial (i + j) : O)
        = α ((⇑D)^[i] a) * α ((⇑D)^[j] b) *
          (((i + j).choose i : O) * Ring.inverse (Nat.factorial (i + j) : O)) := by ring
      _ = _ := by rw [e]; ring
  map_zero' := by
    show Ideal.Quotient.mk _ ((trunc D α T 0).eval t) = 0
    simp [trunc]
  map_add' := by
    intro a b
    show Ideal.Quotient.mk _ ((trunc D α T (a + b)).eval t) =
      Ideal.Quotient.mk _ ((trunc D α T a).eval t) + Ideal.Quotient.mk _ ((trunc D α T b).eval t)
    rw [← map_add, ← Polynomial.eval_add]
    congr 2
    simp only [trunc, iterate_derivation_add2, map_add, add_mul, sum_add_distrib]

end CyclicIsogenyBounds.G.Iterate3

namespace CyclicIsogenyBounds.G

open CyclicIsogenyBounds.G.Iterate3 in
theorem exists_truncated_taylor_hom : TruncatedTaylorHomExistence := by
  intro A O _ _ D α t T hT
  refine ⟨truncatedTaylorHom D α t T hT, fun b => ?_⟩
  show Ideal.Quotient.mk _ ((trunc D α T b).eval t) = _
  congr 1
  rw [trunc, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  ring

end CyclicIsogenyBounds.G
