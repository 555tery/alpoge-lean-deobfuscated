/- Reading edition
Defines iterated derivation coefficients and a truncated Taylor-type operator of length p.
Proves additivity, linearity over constants, evaluation at zeros, behaviour on products,
and degree bounds in a multiplicative filtration.
-/

module
public import P.AbelianHeights.W.WittChartCertificatesAndHeightBounds

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.WittJetDerivations

open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore

section Taylor

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]

def weightedDerivIterate (E : Derivation K A A) (δ₀ : A) : ℕ → A → A
  | 0, F => F
  | j + 1, F => δ₀ * E (weightedDerivIterate E δ₀ j F) - (2 * j : A) * E δ₀ * weightedDerivIterate E δ₀ j F

def taylorOperator (p : ℕ) (E : Derivation K A A) (δ₀ ρ F : A) : A :=
  ∑ j ∈ Finset.range p,
    ((j.factorial : K)⁻¹) • ((-ρ) ^ j * δ₀ ^ (2 * (p - 1 - j)) * weightedDerivIterate E δ₀ j F)

variable (p : ℕ) (E : Derivation K A A) (δ₀ ρ ρ₁ : A)

theorem taylorCoeff_add (j : ℕ) (F G : A) :
    weightedDerivIterate E δ₀ j (F + G) = weightedDerivIterate E δ₀ j F + weightedDerivIterate E δ₀ j G := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [weightedDerivIterate, ih, map_add]
    ring

theorem taylorCoeff_const_mul {s : A} (hs : E s = 0) (j : ℕ) (F : A) :
    weightedDerivIterate E δ₀ j (s * F) = s * weightedDerivIterate E δ₀ j F := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [weightedDerivIterate, ih, Derivation.leibniz, hs, smul_eq_mul, mul_zero, add_zero]
    ring

theorem taylorOperator_add (F G : A) :
    taylorOperator p E δ₀ ρ (F + G) = taylorOperator p E δ₀ ρ F + taylorOperator p E δ₀ ρ G := by
  simp only [taylorOperator, taylorCoeff_add, mul_add, smul_add, Finset.sum_add_distrib]

theorem taylorCoeff_zero (j : ℕ) : weightedDerivIterate E δ₀ j 0 = 0 := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [weightedDerivIterate, ih, map_zero, mul_zero, sub_zero]

theorem taylorOperator_sum {β : Type} (s : Finset β) (f : β → A) :
    taylorOperator p E δ₀ ρ (∑ b ∈ s, f b) = ∑ b ∈ s, taylorOperator p E δ₀ ρ (f b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [taylorOperator, taylorCoeff_zero]
  | insert b s hb ih => rw [Finset.sum_insert hb, Finset.sum_insert hb, taylorOperator_add, ih]

theorem taylorOperator_const_mul {s : A} (hs : E s = 0) (F : A) :
    taylorOperator p E δ₀ ρ (s * F) = s * taylorOperator p E δ₀ ρ F := by
  simp only [taylorOperator, Finset.mul_sum, taylorCoeff_const_mul E δ₀ hs, mul_smul_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  ring

theorem eval_taylorOperator_of_eval_zero (hp : 0 < p) (φ : A →ₐ[K] K) (hρ : φ ρ = 0) (F : A) :
    φ (taylorOperator p E δ₀ ρ F) = φ δ₀ ^ (2 * (p - 1)) * φ F := by
  rw [taylorOperator, map_sum, Finset.sum_eq_single 0]
  · simp [weightedDerivIterate]
  · intro j _ hj
    rw [map_smul, map_mul, map_mul, map_pow, map_neg, hρ, neg_zero, zero_pow hj, zero_mul,
      zero_mul, smul_zero]
  · intro h
    exact absurd (Finset.mem_range.2 hp) h

theorem taylorCoeff_succ_mul (hρ : E ρ = δ₀) (F : A) (j : ℕ) :
    weightedDerivIterate E δ₀ (j + 1) (ρ * F) =
      ρ * weightedDerivIterate E δ₀ (j + 1) F + ((j + 1 : ℕ) : A) * δ₀ ^ 2 * weightedDerivIterate E δ₀ j F := by
  induction j with
  | zero =>
    simp only [weightedDerivIterate, Derivation.leibniz, hρ, smul_eq_mul]
    push_cast
    ring
  | succ j ih =>
    have hX : weightedDerivIterate E δ₀ (j + 1) F =
        δ₀ * E (weightedDerivIterate E δ₀ j F) - (2 * j : A) * E δ₀ * weightedDerivIterate E δ₀ j F := rfl
    have hL : weightedDerivIterate E δ₀ (j + 1 + 1) (ρ * F) = δ₀ * E (weightedDerivIterate E δ₀ (j + 1) (ρ * F)) -
        (2 * ((j + 1 : ℕ) : A)) * E δ₀ * weightedDerivIterate E δ₀ (j + 1) (ρ * F) := rfl
    have hR : weightedDerivIterate E δ₀ (j + 1 + 1) F = δ₀ * E (weightedDerivIterate E δ₀ (j + 1) F) -
        (2 * ((j + 1 : ℕ) : A)) * E δ₀ * weightedDerivIterate E δ₀ (j + 1) F := rfl
    rw [hL, hR, ih]
    have hn : ∀ n : ℕ, E (n : A) = 0 := fun n => E.map_natCast n
    simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow, hρ, hn, smul_eq_mul,
      nsmul_eq_mul, mul_zero, add_zero]
    rw [hX]
    push_cast
    ring

theorem taylorOperator_mul_rho [CharP K p] (hp : p.Prime) (hρ : E ρ = δ₀) (F : A) :
    taylorOperator p E δ₀ ρ (ρ * F) =
      ρ ^ p * (-((((p - 1).factorial : K)⁻¹) • ((-1) ^ p * weightedDerivIterate E δ₀ (p - 1) F))) := by
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, (Nat.sub_add_cancel hp.one_lt.le).symm⟩
  set g : ℕ → A := fun j =>
    ((j.factorial : K)⁻¹) • ((-ρ) ^ (j + 1) * δ₀ ^ (2 * (n + 1 - 1 - j)) * weightedDerivIterate E δ₀ j F)
  have hcast : ∀ j : ℕ, j + 1 ≤ n → ((j + 1 : ℕ) : K) ≠ 0 := by
    intro j hj h
    rw [CharP.cast_eq_zero_iff K (n + 1)] at h
    exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos j) (by omega) h
  have key : ∀ m, m ≤ n → ∑ j ∈ Finset.range (m + 1),
      ((j.factorial : K)⁻¹) • ((-ρ) ^ j * δ₀ ^ (2 * (n + 1 - 1 - j)) *
        weightedDerivIterate E δ₀ j (ρ * F)) = -g m := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [g, Finset.sum_range_one, weightedDerivIterate, pow_zero, one_mul, zero_add, pow_one]
      rw [← smul_neg]
      congr 1
      ring
    | succ m ih =>
      intro hm
      rw [Finset.sum_range_succ, ih (by omega), taylorCoeff_succ_mul E δ₀ ρ hρ]
      have hc := hcast m hm
      have hfac : ((m + 1).factorial : K)⁻¹ * ((m + 1 : ℕ) : K) = (m.factorial : K)⁻¹ := by
        rw [Nat.factorial_succ, Nat.cast_mul]
        have : (m.factorial : K) ≠ 0 := by
          rw [Ne, CharP.cast_eq_zero_iff K (n + 1)]
          exact (Nat.Prime.dvd_factorial hp).not.2 (by omega)
        field_simp
      have hPowSplit9 : δ₀ ^ (2 * (n + 1 - 1 - (m + 1))) * δ₀ ^ 2 = δ₀ ^ (2 * (n + 1 - 1 - m)) := by
        rw [← pow_add]
        congr 1
        omega
      simp only [g]
      rw [mul_add, smul_add]
      have h2 : ((m + 1).factorial : K)⁻¹ • ((-ρ) ^ (m + 1) * δ₀ ^ (2 * (n + 1 - 1 - (m + 1))) *
          (((m + 1 : ℕ) : A) * δ₀ ^ 2 * weightedDerivIterate E δ₀ m F)) =
          (m.factorial : K)⁻¹ • ((-ρ) ^ (m + 1) * δ₀ ^ (2 * (n + 1 - 1 - m)) *
            weightedDerivIterate E δ₀ m F) := by
        rw [← hfac, mul_smul, ← hPowSplit9]
        congr 1
        rw [← map_natCast (algebraMap K A), Algebra.smul_def]
        ring
      rw [h2]
      have h1 : ((m + 1).factorial : K)⁻¹ • ((-ρ) ^ (m + 1) * δ₀ ^ (2 * (n + 1 - 1 - (m + 1))) *
          (ρ * weightedDerivIterate E δ₀ (m + 1) F)) =
          -(((m + 1).factorial : K)⁻¹ • ((-ρ) ^ (m + 1 + 1) * δ₀ ^ (2 * (n + 1 - 1 - (m + 1))) *
            weightedDerivIterate E δ₀ (m + 1) F)) := by
        rw [← smul_neg]
        congr 1
        ring
      rw [h1]
      abel
  rw [taylorOperator, key n le_rfl]
  simp only [g, Nat.add_sub_cancel, Nat.sub_self, mul_zero, pow_zero, mul_one]
  rw [neg_pow ρ (n + 1), mul_neg, mul_smul_comm]
  congr 2
  ring

variable (Filtration2 : ℝ → Submodule K A)

theorem pow_mul_mem_filtration
    (hmul : ∀ a b x y, x ∈ Filtration2 a → y ∈ Filtration2 b → x * y ∈ Filtration2 (a + b)) {y x : A} {b a : ℝ}
    (hy : y ∈ Filtration2 b) (hx : x ∈ Filtration2 a) (n : ℕ) : y ^ n * x ∈ Filtration2 (n * b + a) := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    have := hmul _ _ _ _ hy ih
    rw [pow_succ', mul_assoc]
    convert this using 2
    push_cast
    ring

theorem weighted_deriv_iterate_mem_filtration
    (hmul : ∀ a b x y, x ∈ Filtration2 a → y ∈ Filtration2 b → x * y ∈ Filtration2 (a + b))
    (hmono : ∀ a b, a ≤ b → Filtration2 a ≤ Filtration2 b) {c e d : ℝ}
    (hδ : δ₀ ∈ Filtration2 c) (hE : ∀ a x, x ∈ Filtration2 a → E x ∈ Filtration2 (a + e)) {F : A} (hF : F ∈ Filtration2 d)
    (j : ℕ) : weightedDerivIterate E δ₀ j F ∈ Filtration2 (d + j * (c + e)) := by
  induction j with
  | zero => simp only [weightedDerivIterate, Nat.cast_zero, zero_mul, add_zero]; exact hF
  | succ j ih =>
    simp only [weightedDerivIterate]
    refine Submodule.sub_mem _ ?_ ?_
    · refine hmono _ _ (le_of_eq ?_) (hmul _ _ _ _ hδ (hE _ _ ih))
      push_cast
      ring
    · have h2 := hmul _ _ _ _ (hE _ _ hδ) ih
      have h3 : ((2 * j : ℕ) : A) * (E δ₀ * weightedDerivIterate E δ₀ j F) ∈
          Filtration2 (c + e + (d + j * (c + e))) := by
        have h5 := nsmul_mem h2 (2 * j)
        rwa [nsmul_eq_mul] at h5
      have h4 : (2 * j : A) * E δ₀ * weightedDerivIterate E δ₀ j F =
          ((2 * j : ℕ) : A) * (E δ₀ * weightedDerivIterate E δ₀ j F) := by
        push_cast; ring
      rw [h4]
      refine hmono _ _ (le_of_eq ?_) h3
      push_cast
      ring

theorem taylorOperator_mem_filtration
    (hmul : ∀ a b x y, x ∈ Filtration2 a → y ∈ Filtration2 b → x * y ∈ Filtration2 (a + b))
    (hmono : ∀ a b, a ≤ b → Filtration2 a ≤ Filtration2 b) {c e r d : ℝ} (hc : 0 ≤ c) (he : 0 ≤ e) (hr : 0 ≤ r)
    (hδ : δ₀ ∈ Filtration2 c) (hρ : ρ ∈ Filtration2 r) (hE : ∀ a x, x ∈ Filtration2 a → E x ∈ Filtration2 (a + e)) {F : A}
    (hF : F ∈ Filtration2 d) : taylorOperator p E δ₀ ρ F ∈ Filtration2 (d + ((p - 1 : ℕ) : ℝ) * (r + 2 * c + e)) := by
  unfold taylorOperator
  refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ ?_
  have hJLe6 : j ≤ p - 1 := by have := Finset.mem_range.1 hj; omega
  have hG := weighted_deriv_iterate_mem_filtration (E := E) (δ₀ := δ₀) (Filtration2 := Filtration2) hmul hmono hδ hE hF j
  have h1 := pow_mul_mem_filtration Filtration2 hmul hδ hG (2 * (p - 1 - j))
  have hNormPow : -ρ ∈ Filtration2 r := Submodule.neg_mem _ hρ
  have h2 := pow_mul_mem_filtration Filtration2 hmul hNormPow h1 j
  rw [mul_assoc]
  refine hmono _ _ ?_ h2
  have hj' : (j : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by exact_mod_cast hJLe6
  have hcast : ((2 * (p - 1 - j) : ℕ) : ℝ) = 2 * (((p - 1 : ℕ) : ℝ) - j) := by
    rw [Nat.cast_mul, Nat.cast_sub hJLe6]; push_cast; ring
  rw [hcast]
  nlinarith [mul_nonneg (sub_nonneg.2 hj') hr, mul_nonneg (sub_nonneg.2 hj') he,
    mul_nonneg (sub_nonneg.2 hj') hc, mul_nonneg (Nat.cast_nonneg j : (0 : ℝ) ≤ j) hc]

theorem taylorCoeff_mul_rho1_decomp (hERho : E ρ = δ₀) (hERhoOne : E ρ₁ = -(ρ ^ (p - 1) * δ₀))
    (hmul : ∀ a b x y, x ∈ Filtration2 a → y ∈ Filtration2 b → x * y ∈ Filtration2 (a + b))
    (hmono : ∀ a b, a ≤ b → Filtration2 a ≤ Filtration2 b) {c e r d : ℝ} (hc : 0 ≤ c) (he : 0 ≤ e) (hr : 0 ≤ r)
    (hδ : δ₀ ∈ Filtration2 c) (hρ : ρ ∈ Filtration2 r) (hE : ∀ a x, x ∈ Filtration2 a → E x ∈ Filtration2 (a + e)) {F : A}
    (hF : F ∈ Filtration2 d) (j : ℕ) : ∃ Y, j ≤ p → Y ∈ Filtration2 (d + j * (r + 2 * c + e)) ∧
      weightedDerivIterate E δ₀ j (ρ₁ * F) = ρ₁ * weightedDerivIterate E δ₀ j F + ρ ^ (p - j) * Y := by
  induction j with
  | zero => exact ⟨0, fun _ => ⟨Submodule.zero_mem _, by simp [weightedDerivIterate]⟩⟩
  | succ j ih =>
    obtain ⟨Y, hY⟩ := ih
    set G := weightedDerivIterate E δ₀ j F with hGEq2
    refine ⟨-(ρ ^ j * (δ₀ * (δ₀ * G))) + ((p - j : ℕ) : A) * (δ₀ * (δ₀ * Y)) +
      ρ * (δ₀ * E Y) - ((2 * j : ℕ) : A) * (ρ * (E δ₀ * Y)), fun hj => ?_⟩
    obtain ⟨hTermMem4, hTermEq9⟩ := hY (by omega)
    have hG := weighted_deriv_iterate_mem_filtration (E := E) (δ₀ := δ₀) (Filtration2 := Filtration2) hmul hmono hδ hE hF j
    rw [← hGEq2] at hG
    constructor
    · have hs : 0 ≤ r + 2 * c + e := by linarith
      have hjn : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      refine Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.neg_mem _ ?_) ?_) ?_) ?_
      · have := pow_mul_mem_filtration Filtration2 hmul     hρ (hmul _ _ _ _ hδ (hmul _ _ _ _ hδ hG)) j
        refine hmono _ _ ?_ this
        push_cast
        nlinarith [mul_nonneg hjn hc, mul_nonneg hjn hr, mul_nonneg hjn he]
      · have h5 := nsmul_mem (hmul _ _ _ _ hδ (hmul _ _ _ _ hδ hTermMem4)) (p - j)
        rw [nsmul_eq_mul] at h5
        refine hmono _ _ ?_ h5
        push_cast
        nlinarith
      · refine hmono _ _ ?_ (hmul _ _ _ _ hρ (hmul _ _ _ _ hδ (hE _ _ hTermMem4)))
        push_cast
        nlinarith
      · have h5 := nsmul_mem (hmul _ _ _ _ hρ (hmul _ _ _ _ (hE _ _ hδ) hTermMem4)) (2 * j)
        rw [nsmul_eq_mul] at h5
        refine hmono _ _ ?_ h5
        push_cast
        nlinarith
    · obtain ⟨m, hm⟩ : ∃ m, p = m + j + 1 := ⟨p - j - 1, by omega⟩
      have e1 : p - j = m + 1 := by omega
      have e2 : p - (j + 1) = m := by omega
      have e3 : p - 1 = m + j := by omega
      rw [e1] at hTermEq9
      rw [e2]
      simp only [weightedDerivIterate]
      rw [hTermEq9, ← hGEq2, map_add, Derivation.leibniz, Derivation.leibniz, Derivation.leibniz_pow,
        hERhoOne, hERho, e3, e1]
      simp only [smul_eq_mul, nsmul_eq_mul]
      push_cast
      ring

theorem taylorOperator_mul_rho1_decomp (hERho : E ρ = δ₀)
    (hERhoOne : E ρ₁ = -(ρ ^ (p - 1) * δ₀))
    (hmul : ∀ a b x y, x ∈ Filtration2 a → y ∈ Filtration2 b → x * y ∈ Filtration2 (a + b))
    (hmono : ∀ a b, a ≤ b → Filtration2 a ≤ Filtration2 b) {c e r d : ℝ} (hc : 0 ≤ c) (he : 0 ≤ e) (hr : 0 ≤ r)
    (hδ : δ₀ ∈ Filtration2 c) (hρ : ρ ∈ Filtration2 r) (hE : ∀ a x, x ∈ Filtration2 a → E x ∈ Filtration2 (a + e)) {F : A}
    (hF : F ∈ Filtration2 d) : ∃ Y ∈ Filtration2 (d + ((p - 1 : ℕ) : ℝ) * (r + 2 * c + e)),
      taylorOperator p E δ₀ ρ (ρ₁ * F) = ρ₁ * taylorOperator p E δ₀ ρ F + ρ ^ p * Y := by
  have key := fun j => taylorCoeff_mul_rho1_decomp p E δ₀ ρ ρ₁ Filtration2 hERho hERhoOne hmul hmono hc he hr hδ hρ
    hE hF j
  choose termCoeff termSpec using key
  refine ⟨∑ j ∈ Finset.range p, ((j.factorial : K)⁻¹) •
    ((-1 : A) ^ j * (δ₀ ^ (2 * (p - 1 - j)) * termCoeff j)), ?_, ?_⟩
  · refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ ?_
    have hJLe6 : j ≤ p - 1 := by have := Finset.mem_range.1 hj; omega
    obtain ⟨hTermMem4, -⟩ := termSpec j (by omega)
    have h1 := pow_mul_mem_filtration Filtration2 hmul hδ hTermMem4 (2 * (p - 1 - j))
    have hSignCancel : (-1 : A) ^ j * (δ₀ ^ (2 * (p - 1 - j)) * termCoeff j) =
        ((-1 : K) ^ j) • (δ₀ ^ (2 * (p - 1 - j)) * termCoeff j) := by
      rw [Algebra.smul_def]; simp
    rw [hSignCancel]
    refine Submodule.smul_mem _ _ (hmono _ _ ?_ h1)
    have hj' : (j : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by exact_mod_cast hJLe6
    have hcast : ((2 * (p - 1 - j) : ℕ) : ℝ) = 2 * (((p - 1 : ℕ) : ℝ) - j) := by
      rw [Nat.cast_mul, Nat.cast_sub hJLe6]; push_cast; ring
    rw [hcast]
    nlinarith [mul_nonneg (sub_nonneg.2 hj') hr, mul_nonneg (sub_nonneg.2 hj') he,
      mul_nonneg (sub_nonneg.2 hj') hc]
  · unfold taylorOperator
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hJLe6 : j ≤ p := (Finset.mem_range.1 hj).le
    obtain ⟨-, hTermEq9⟩ := termSpec j hJLe6
    rw [hTermEq9, mul_smul_comm, mul_smul_comm, ← smul_add]
    congr 1
    have hPowSplit9 : ρ ^ p = ρ ^ (p - j) * ρ ^ j := by rw [← pow_add, Nat.sub_add_cancel hJLe6]
    rw [hPowSplit9, neg_pow]
    ring

end Taylor

end ArithmeticCore.AbelianHeights2.WittJetDerivations
