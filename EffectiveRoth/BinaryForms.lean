import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Binary Form Decompositions

Reading edition of project 11, `P.M74519` (and `P.M75506`, lines 92–97).

For any field `K` and nonzero homogeneous binary form `h : MvPolynomial (Fin 2) K` of degree
`δ ≤ H`, constructs low-degree polynomial representations of `(X 0 * X 1) ^ (2 * H)` modulo
`X 1 ^ (H - δ) * h` and either `X 1 ^ (3 * H)` or `X 0 ^ (3 * H)`.
-/

namespace EffectiveRothReading

open MvPolynomial

section BinaryForms

variable {K : Type} [Field K]

-- Project 11 · P.M74519 · lines 10–13
/-- Express a binary monomial `monomial t c` in terms of `X i ^ t i * X k ^ t k` for `i ≠ k`. -/
private theorem monomial_eq_C_mul_X_pow {i k : Fin 2} (hik : i ≠ k) (t : Fin 2 →₀ ℕ) (c : K) :
    monomial t c = C c * (X i ^ t i * X k ^ t k) := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
  fin_cases i <;> fin_cases k <;> simp [mul_comm] at hik ⊢

-- Project 11 · P.M74519 · lines 15–19
/-- Every monomial in the support of a homogeneous binary form of degree `m` has exponent sum `m`. -/
private theorem support_exponents_sum {i k : Fin 2} (hik : i ≠ k)
    {f : MvPolynomial (Fin 2) K} {m : ℕ} (hf : f.IsHomogeneous m)
    {t : Fin 2 →₀ ℕ} (ht : t ∈ f.support) : t i + t k = m := by
  have h := hf (mem_support_iff.mp ht)
  simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] at h
  fin_cases i <;> fin_cases k <;> (simp_all; try omega)

-- Project 11 · P.M74519 · lines 21–25
/-- Extensionality for `Fin 2 →₀ ℕ` at two distinct coordinates `i ≠ k`. -/
private theorem finsupp_fin2_ext {i k : Fin 2} (hik : i ≠ k) {s t : Fin 2 →₀ ℕ}
    (hi : t i = s i) (hk : t k = s k) : t = s := by
  ext l
  fin_cases i <;> fin_cases k <;> fin_cases l <;> simp_all

-- Project 11 · P.M74519 · lines 27–29
/-- Total degree of a product of powers of two variables. -/
private theorem totalDegree_X_pow_mul_X_pow_le (i k : Fin 2) (a b : ℕ) :
    (X i ^ a * X k ^ b : MvPolynomial (Fin 2) K).totalDegree ≤ a + b :=
  (totalDegree_mul _ _).trans (by rw [totalDegree_X_pow, totalDegree_X_pow])

-- Project 11 · P.M74519 · lines 31–34
/-- A nonzero binary polynomial has a support monomial minimizing the exponent of coordinate `k`. -/
private theorem exists_min_support_coord {f : MvPolynomial (Fin 2) K} (hf : f ≠ 0) (k : Fin 2) :
    ∃ s ∈ f.support, ∀ t ∈ f.support, s k ≤ t k :=
  f.support.exists_min_image (fun t => t k)
    (Finset.nonempty_iff_ne_empty.mpr fun h => hf (support_eq_empty.mp h))

-- Project 11 · P.M74519 · lines 36–39
/-- `g` admits a bounded-degree decomposition `u * f + v * X k ^ N` relative to total degree `D`. -/
private def BinaryElimRepr (f : MvPolynomial (Fin 2) K) (k : Fin 2) (m N D : ℕ)
    (g : MvPolynomial (Fin 2) K) : Prop :=
  ∃ u v : MvPolynomial (Fin 2) K,
    g = u * f + v * X k ^ N ∧ u.totalDegree ≤ D - m ∧ v.totalDegree ≤ D - N

-- Project 11 · P.M74519 · lines 41–43
private theorem BinaryElimRepr.zero {f : MvPolynomial (Fin 2) K} {k : Fin 2} {m N D : ℕ} :
    BinaryElimRepr f k m N D 0 :=
  ⟨0, 0, by ring, by simp, by simp⟩

-- Project 11 · P.M74519 · lines 45–52
private theorem BinaryElimRepr.add {f : MvPolynomial (Fin 2) K} {k : Fin 2} {m N D : ℕ}
    {g₁ g₂ : MvPolynomial (Fin 2) K}
    (h₁ : BinaryElimRepr f k m N D g₁) (h₂ : BinaryElimRepr f k m N D g₂) :
    BinaryElimRepr f k m N D (g₁ + g₂) := by
  obtain ⟨u₁, v₁, rfl, hu₁, hv₁⟩ := h₁
  obtain ⟨u₂, v₂, rfl, hu₂, hv₂⟩ := h₂
  exact ⟨u₁ + u₂, v₁ + v₂, by ring, (totalDegree_add _ _).trans (max_le hu₁ hu₂),
    (totalDegree_add _ _).trans (max_le hv₁ hv₂)⟩

-- Project 11 · P.M74519 · lines 54–60
private theorem BinaryElimRepr.C_mul {f : MvPolynomial (Fin 2) K} {k : Fin 2} {m N D : ℕ}
    {g : MvPolynomial (Fin 2) K} (c : K) (h : BinaryElimRepr f k m N D g) :
    BinaryElimRepr f k m N D (C c * g) := by
  obtain ⟨u, v, rfl, hu, hv⟩ := h
  exact ⟨C c * u, C c * v, by ring,
    (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact hu),
    (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact hv)⟩

-- Project 11 · P.M74519 · lines 62–118
/-- Inductive elimination step expressing `X i ^ a * X k ^ b` as `u * f + v * X k ^ N`
with controlled total degrees, using a minimal-`k`-exponent monomial `s` of `f`. -/
private theorem monomial_pow_binaryElimRepr {i k : Fin 2} (hik : i ≠ k)
    {f : MvPolynomial (Fin 2) K} {m : ℕ} (hf : f.IsHomogeneous m)
    {s : Fin 2 →₀ ℕ} (hs : s ∈ f.support) (hmin : ∀ t ∈ f.support, s k ≤ t k)
    (N : ℕ) : ∀ a b : ℕ, s k ≤ b → m + N ≤ a + b + 1 + s k →
      BinaryElimRepr f k m N (a + b) (X i ^ a * X k ^ b) := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
  intro b hb hab
  by_cases hNb : N ≤ b
  · refine ⟨0, X i ^ a * X k ^ (b - N), ?_, by simp, ?_⟩
    · rw [zero_mul, zero_add, mul_assoc, ← pow_add, Nat.sub_add_cancel hNb]
    · exact (totalDegree_X_pow_mul_X_pow_le i k a (b - N)).trans (by omega)
  push Not at hNb
  have hsum := support_exponents_sum hik hf hs
  have hsi : s i ≤ a := by omega
  have hc0 : f.coeff s ≠ 0 := mem_support_iff.mp hs
  have hsplit : f = monomial s (f.coeff s) + ∑ t ∈ f.support.erase s, monomial t (f.coeff t) :=
    (as_sum f).trans (Finset.add_sum_erase f.support (fun t => monomial t (f.coeff t)) hs).symm
  have hmono : monomial s (f.coeff s) = f - ∑ t ∈ f.support.erase s, monomial t (f.coeff t) :=
    eq_sub_iff_add_eq.mpr hsplit.symm
  have h1 : X i ^ a * X k ^ b =
      C (f.coeff s)⁻¹ * (X i ^ (a - s i) * X k ^ (b - s k)) * monomial s (f.coeff s) := by
    rw [monomial_eq_C_mul_X_pow hik]
    have e1 : (X i : MvPolynomial (Fin 2) K) ^ a = X i ^ (a - s i) * X i ^ s i := by
      rw [← pow_add, Nat.sub_add_cancel hsi]
    have e2 : (X k : MvPolynomial (Fin 2) K) ^ b = X k ^ (b - s k) * X k ^ s k := by
      rw [← pow_add, Nat.sub_add_cancel hb]
    have hC : C (f.coeff s)⁻¹ * C (f.coeff s) = (1 : MvPolynomial (Fin 2) K) := by
      rw [← C_mul, inv_mul_cancel₀ hc0, C_1]
    rw [e1, e2]
    linear_combination (-(X i ^ (a - s i) * X i ^ s i * (X k ^ (b - s k) * X k ^ s k))) * hC
  have h2 : X i ^ a * X k ^ b = C (f.coeff s)⁻¹ * (X i ^ (a - s i) * X k ^ (b - s k)) * f +
      ∑ t ∈ f.support.erase s,
        C (-((f.coeff s)⁻¹ * f.coeff t)) * (X i ^ (a - s i + t i) * X k ^ (b - s k + t k)) := by
    rw [h1, hmono, mul_sub, sub_eq_add_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [monomial_eq_C_mul_X_pow hik, pow_add, map_neg, map_mul]
    ring
  rw [h2]
  refine BinaryElimRepr.add
      ⟨C (f.coeff s)⁻¹ * (X i ^ (a - s i) * X k ^ (b - s k)), 0, by ring, ?_, by simp⟩ ?_
  · exact (totalDegree_mul _ _).trans (by
      rw [totalDegree_C, zero_add]
      exact (totalDegree_X_pow_mul_X_pow_le i k _ _).trans (by omega))
  · refine Finset.sum_induction _ (BinaryElimRepr f k m N (a + b))
      (fun _ _ => BinaryElimRepr.add) BinaryElimRepr.zero
      fun t ht => BinaryElimRepr.C_mul _ ?_
    obtain ⟨htne, htf⟩ := Finset.mem_erase.mp ht
    have htsum := support_exponents_sum hik hf htf
    have hsk_lt : s k < t k := by
      refine lt_of_le_of_ne (hmin t htf) fun h => htne (finsupp_fin2_ext hik ?_ h.symm)
      omega
    have hab' : a - s i + t i + (b - s k + t k) = a + b := by omega
    have key := ih (a - s i + t i) (by omega) (b - s k + t k) (by omega) (by omega)
    rwa [hab'] at key

end BinaryForms

-- Project 11 · P.M74519 · lines 120–143 & P.M75506 · lines 92–97
/-- For any field `K` and nonzero homogeneous binary form `h` of degree `δ ≤ H`,
`(X 0 * X 1) ^ (2 * H)` has bounded-degree decompositions relative to `X 1 ^ (H - δ) * h`
and both `X 1 ^ (3 * H)` and `X 0 ^ (3 * H)`. -/
theorem binary_form_decompositions :
    ∀ (K : Type) [Field K] (h : MvPolynomial (Fin 2) K) (δ H : ℕ),
      h ≠ 0 → h.IsHomogeneous δ → δ ≤ H →
      (∃ a b : MvPolynomial (Fin 2) K, a.totalDegree ≤ 4 * H ∧ b.totalDegree ≤ 4 * H ∧
        (X 0 * X 1) ^ (2 * H) = a * (X 1 ^ (H - δ) * h) + b * X 1 ^ (3 * H)) ∧
      (∃ a b : MvPolynomial (Fin 2) K, a.totalDegree ≤ 4 * H ∧ b.totalDegree ≤ 4 * H ∧
        (X 0 * X 1) ^ (2 * H) = a * (X 1 ^ (H - δ) * h) + b * X 0 ^ (3 * H)) := by
  intro K _ h δ H hh hhom hδ
  have e1 : (X 1 : MvPolynomial (Fin 2) K) ^ (2 * H) = X 1 ^ (H + δ) * X 1 ^ (H - δ) := by
    rw [← pow_add]; congr 1; omega
  constructor
  · obtain ⟨s, hs, hmin⟩ := exists_min_support_coord hh 1
    have _ := support_exponents_sum (by decide : (0 : Fin 2) ≠ 1) hhom hs
    obtain ⟨u, v, huv, hu, hv⟩ := monomial_pow_binaryElimRepr
        (by decide : (0 : Fin 2) ≠ 1) hhom hs hmin
      (2 * H + δ) (2 * H) (H + δ) (by omega) (by omega)
    refine ⟨u, v, hu.trans (by omega), hv.trans (by omega), ?_⟩
    have e2 : (X 1 : MvPolynomial (Fin 2) K) ^ (3 * H) = X 1 ^ (2 * H + δ) * X 1 ^ (H - δ) := by
      rw [← pow_add]; congr 1; omega
    rw [mul_pow, e1, e2]
    linear_combination (X 1 : MvPolynomial (Fin 2) K) ^ (H - δ) * huv
  · obtain ⟨s, hs, hmin⟩ := exists_min_support_coord hh 0
    have _ := support_exponents_sum (by decide : (1 : Fin 2) ≠ 0) hhom hs
    obtain ⟨u, v, huv, hu, hv⟩ := monomial_pow_binaryElimRepr
        (by decide : (1 : Fin 2) ≠ 0) hhom hs hmin
      (3 * H) (H + δ) (2 * H) (by omega) (by omega)
    refine ⟨u, X 1 ^ (H - δ) * v, hu.trans (by omega),
      (totalDegree_mul _ _).trans (by rw [totalDegree_X_pow]; omega), ?_⟩
    rw [mul_pow, e1]
    linear_combination (X 1 : MvPolynomial (Fin 2) K) ^ (H - δ) * huv

end EffectiveRothReading
