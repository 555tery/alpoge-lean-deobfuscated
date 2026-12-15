import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import Mathlib.RingTheory.WittVector.FrobeniusFractionField
import Mathlib.RingTheory.WittVector.Teichmuller

/-!
# Witt-adic completeness and Hensel lifting

Reading edition of project 11, P.M95651.

For a field `k` of prime characteristic `p`, multiplication by `p ^ n` in
`WittVector p k` shifts coordinates by `n` and raises them to the `p ^ n`-th
power. When `k` is perfect, divisibility by `p ^ n`—and hence membership in the
`n`-th power of the ideal `(p)`—is characterized by vanishing of the first `n`
Witt coordinates. This makes `WittVector p k` `(p)`-adically complete and hence
Henselian, allowing simple roots of polynomials over `k` with unit leading
coefficient to lift to roots in `WittVector p k`.
-/

noncomputable section

namespace EffectiveRothReading

open Polynomial

section WittHensel

variable (p : ℕ) [hp : Fact p.Prime] {k : Type} [Field k] [CharP k p]

-- Project 11 · P.M95651 · lines 10–28
/-- Multiplying a Witt vector over a characteristic-`p` field by `p ^ n` zeroes
the first `n` coordinates and shifts the remaining coordinates with `p ^ n`-th powers. -/
theorem mul_p_pow_coeffs (y : WittVector p k) : ∀ n : ℕ,
    (∀ i < n, (y * (p : WittVector p k) ^ n).coeff i = 0) ∧
      ∀ i, (y * (p : WittVector p k) ^ n).coeff (i + n) = y.coeff i ^ p ^ n := by
  intro n
  induction n with
  | zero => exact ⟨fun i hi => absurd hi (Nat.not_lt_zero _), fun i => by simp⟩
  | succ n ih =>
    have hvf : y * (p : WittVector p k) ^ (n + 1) =
        WittVector.verschiebung (WittVector.frobenius (y * (p : WittVector p k) ^ n)) := by
      rw [WittVector.verschiebung_frobenius, pow_succ, mul_assoc]
    rw [hvf]
    refine ⟨fun i hi => ?_, fun i => ?_⟩
    · cases i with
      | zero => exact WittVector.verschiebung_coeff_zero _
      | succ j =>
        rw [WittVector.verschiebung_coeff_succ, WittVector.coeff_frobenius_charP, ih.1 j (by omega),
          zero_pow hp.out.ne_zero]
    · rw [show i + (n + 1) = (i + n) + 1 by omega, WittVector.verschiebung_coeff_succ,
        WittVector.coeff_frobenius_charP, ih.2 i, ← pow_mul, ← pow_succ]

variable [PerfectRing k p]

-- Project 11 · P.M95651 · lines 32–49
/-- Over a perfect field of characteristic `p`, `p ^ n ∣ x` in `WittVector p k` iff
the first `n` coordinates of `x` vanish. -/
theorem p_pow_dvd_iff_coeff_zero (n : ℕ) (x : WittVector p k) :
    (p : WittVector p k) ^ n ∣ x ↔ ∀ i < n, x.coeff i = 0 := by
  constructor
  · rintro ⟨y, rfl⟩ i hi
    rw [mul_comm]
    exact (mul_p_pow_coeffs p y n).1 i hi
  · intro h
    by_cases hx : x = 0
    · rw [hx]
      exact dvd_zero _
    obtain ⟨m, b, hb, rfl⟩ := WittVector.exists_eq_pow_p_mul x hx
    by_cases hmn : n ≤ m
    · exact (pow_dvd_pow _ hmn).mul_right _
    · exfalso
      have h1 := h m (by omega)
      have h2 := (mul_p_pow_coeffs p b m).2 0
      rw [zero_add, mul_comm] at h2
      rw [h2] at h1
      exact hb (pow_eq_zero_iff (pow_ne_zero _ hp.out.ne_zero) |>.mp h1)

-- Project 11 · P.M95651 · lines 51–56
/-- Membership in the `n`-th submodule power `(p) ^ n • ⊤` is equivalent to
vanishing of the first `n` Witt coordinates. -/
theorem mem_p_pow_smul_top_iff_coeff_zero (n : ℕ) (x : WittVector p k) :
    x ∈ ((Ideal.span {(p : WittVector p k)}) ^ n • ⊤ : Submodule (WittVector p k)
        (WittVector p k)) ↔
      ∀ i < n, x.coeff i = 0 := by
  rw [Ideal.smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  exact p_pow_dvd_iff_coeff_zero p n x

-- Project 11 · P.M95651 · lines 58–67
omit [CharP k p] [PerfectRing k p] in
/-- Two Witt vectors have equal `n`-truncations iff their first `n` coordinates agree. -/
theorem truncate_eq_iff_coeff_eq (n : ℕ) (x y : WittVector p k) :
    WittVector.truncate n x = WittVector.truncate n y ↔ ∀ i < n, x.coeff i = y.coeff i := by
  constructor
  · intro h i hi
    have := congrArg (fun t => TruncatedWittVector.coeff ⟨i, hi⟩ t) h
    simpa [WittVector.coeff_truncate] using this
  · intro h
    ext i
    simp [WittVector.coeff_truncate, h i i.2]

-- Project 11 · P.M95651 · lines 69–74
omit [CharP k p] [PerfectRing k p] in
/-- Vanishing of the first `n` coordinates of `x - y` is equivalent to agreement
of the first `n` coordinates of `x` and `y`. -/
theorem sub_coeff_zero_iff_coeff_eq (n : ℕ) (x y : WittVector p k) :
    (∀ i < n, (x - y).coeff i = 0) ↔ ∀ i < n, x.coeff i = y.coeff i := by
  rw [← truncate_eq_iff_coeff_eq p n x y, ← sub_eq_zero, ← map_sub,
    ← (WittVector.truncate n).map_zero, truncate_eq_iff_coeff_eq p n (x - y) 0]
  simp

-- Project 11 · P.M95651 · lines 76–81
/-- Congruence modulo `(p) ^ n • ⊤` is equivalent to agreement on the first `n`
Witt coordinates. -/
theorem smodEq_p_pow_iff_coeff_eq (n : ℕ) (x y : WittVector p k) :
    x ≡ y [SMOD
        ((Ideal.span {(p : WittVector p k)}) ^ n • ⊤ : Submodule (WittVector p k)
        (WittVector p k))] ↔
      ∀ i < n, x.coeff i = y.coeff i := by
  rw [SModEq.sub_mem, mem_p_pow_smul_top_iff_coeff_zero, sub_coeff_zero_iff_coeff_eq]

-- Project 11 · P.M95651 · lines 83–93
/-- `WittVector p k` is `(p)`-adically complete when `k` is a perfect field of
characteristic `p`. -/
theorem witt_isAdicComplete :
    IsAdicComplete (Ideal.span {(p : WittVector p k)}) (WittVector p k) where
  haus' x hx := by
    ext i
    have := (smodEq_p_pow_iff_coeff_eq p (i + 1) x 0).1 (hx (i + 1)) i (Nat.lt_succ_self i)
    simpa using this
  prec' f hf := by
    refine ⟨WittVector.mk p (fun i => (f (i + 1)).coeff i), fun n => ?_⟩
    rw [smodEq_p_pow_iff_coeff_eq]
    intro i hi
    exact ((smodEq_p_pow_iff_coeff_eq p (i + 1) _ _).1 (hf (Nat.succ_le_of_lt hi)) i
        (Nat.lt_succ_self i)).symm

-- Project 11 · P.M95651 · lines 95–134
/-- Hensel's lemma for `WittVector p k`: any simple root `a : k` of the reduction of
a polynomial `f` with unit leading coefficient lifts to a root `ρ` of `f` with
zeroth Witt coordinate `a`. -/
theorem exists_witt_root_of_simple_root (f : Polynomial (WittVector p k))
    (hf : IsUnit f.leadingCoeff)
    (a : k) (ha : (f.map WittVector.constantCoeff).eval a = 0)
    (hd : (f.map WittVector.constantCoeff).derivative.eval a ≠ 0) :
    ∃ ρ : WittVector p k, f.eval ρ = 0 ∧ ρ.coeff 0 = a := by
  have := witt_isAdicComplete p (k := k)
  have := IsAdicComplete.henselianRing (WittVector p k) (Ideal.span {(p : WittVector p k)})
  have hφ : ∀ x : WittVector p k, WittVector.constantCoeff x = x.coeff 0 := fun _ => rfl
  have c0 : ∀ (g : Polynomial (WittVector p k)) (x : WittVector p k),
      (g.eval x).coeff 0 = (g.map WittVector.constantCoeff).eval (x.coeff 0) := by
    intro g x
    rw [← hφ, ← hφ, Polynomial.eval_map, Polynomial.eval₂_hom]
  have h1 : ∀ z : WittVector p k, z ∈ Ideal.span {(p : WittVector p k)} ↔ z.coeff 0 = 0 := by
    intro z
    rw [Ideal.mem_span_singleton, ← pow_one (p : WittVector p k), p_pow_dvd_iff_coeff_zero]
    exact ⟨fun h => h 0 Nat.one_pos, fun h i hi => by rw [Nat.lt_one_iff.mp hi]; exact h⟩
  obtain ⟨u, hu⟩ := hf
  have hScaledMonic : (Polynomial.C (↑u⁻¹ : WittVector p k) * f).Monic :=
    Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one (by rw [← hu]; exact u.inv_mul)
  have hgm : (Polynomial.C (↑u⁻¹ : WittVector p k) * f).map WittVector.constantCoeff =
      Polynomial.C (WittVector.constantCoeff (↑u⁻¹ : WittVector p k))
          * f.map WittVector.constantCoeff := by
    rw [Polynomial.map_mul, Polynomial.map_C]
  have hcu : WittVector.constantCoeff (↑u⁻¹ : WittVector p k) ≠ 0 :=
    (u⁻¹.isUnit.map WittVector.constantCoeff).ne_zero
  obtain ⟨ρ, hρ, hcong⟩ := HenselianRing.is_henselian _ hScaledMonic (WittVector.teichmuller p a) (by
      rw [h1, c0, WittVector.teichmuller_coeff_zero, hgm, Polynomial.eval_mul,
          Polynomial.eval_C, ha, mul_zero]) (by
      refine IsUnit.map _ (WittVector.isUnit_of_coeff_zero_ne_zero (p := p) (k := k) _ ?_)
      rw [c0, WittVector.teichmuller_coeff_zero, ← Polynomial.derivative_map, hgm,
        Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C]
      exact mul_ne_zero hcu hd)
  refine ⟨ρ, ?_, ?_⟩
  · have e : (Polynomial.C (↑u⁻¹ : WittVector p k) * f).eval ρ = 0 := hρ
    rw [Polynomial.eval_mul, Polynomial.eval_C] at e
    exact (u⁻¹.isUnit.mul_right_eq_zero).1 e
  · have e := (h1 _).1 hcong
    rw [← hφ, map_sub, hφ, hφ, WittVector.teichmuller_coeff_zero, sub_eq_zero] at e
    exact e

end WittHensel

end EffectiveRothReading
