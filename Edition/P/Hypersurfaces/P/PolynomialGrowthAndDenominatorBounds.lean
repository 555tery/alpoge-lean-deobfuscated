/- Reading edition
Establishes polynomial evaluation bounds, lower bounds for conjugates of nonzero algebraic
integers, homogeneous scaling estimates, and common denominator bounds.
-/

import Mathlib
set_option autoImplicit false

namespace SmoothHypersurfaces2.AuxInequalities
open MvPolynomial NumberField

theorem mono {a b c : ℕ} {M : ℝ} (h : 1 ≤ M) (ha : a ≤ c) (hb : b ≤ c) : a * M ^ b ≤ c * M ^ c :=
  mul_le_mul (Nat.cast_le.2 ha) (pow_le_pow_right₀ h hb) (by positivity) (by positivity)
def HasPolynomialGrowthOnUnitPolydisc {σ τ : Type} (u : (σ → ℂ) → (τ → ℂ) → ℂ) (c : ℕ) : Prop := ∀ y x (M : ℝ), 1 ≤ M → (∀ a, ‖y a‖ ≤ M) → (∀ a, ‖x a‖ ≤ 1) → ‖u y x‖ ≤ c * M ^ c
variable {σ τ : Type} {u w : (σ → ℂ) → (τ → ℂ) → ℂ} {c c' : ℕ}
theorem HasPolynomialGrowthOnUnitPolydisc.le (h : HasPolynomialGrowthOnUnitPolydisc u c) (l : c ≤ c') : HasPolynomialGrowthOnUnitPolydisc u c' := fun y x M a b e => (h y x M a b e).trans (mono a l l)
theorem HasPolynomialGrowthOnUnitPolydisc.add (h : HasPolynomialGrowthOnUnitPolydisc u c) (h' : HasPolynomialGrowthOnUnitPolydisc w c') : HasPolynomialGrowthOnUnitPolydisc (fun y x => u y x + w y x) (c + c') := fun y x M a b e => (norm_add_le _ _).trans (by
  rw [Nat.cast_add, add_mul]
  exact add_le_add ((h y x M a b e).trans (by gcongr; omega)) ((h' y x M a b e).trans (by gcongr; omega)))
theorem HasPolynomialGrowthOnUnitPolydisc.mul (h : HasPolynomialGrowthOnUnitPolydisc u c) (h' : HasPolynomialGrowthOnUnitPolydisc w 1) : HasPolynomialGrowthOnUnitPolydisc (fun y x => u y x * w y x) (c + 1) := fun y x M a b e => (norm_mul_le _ _).trans
  ((mul_le_mul (h y x M a b e) (h' y x M a b e) (norm_nonneg _) (by positivity)).trans (by
    rw [Nat.cast_one, one_mul, mul_assoc, ← pow_add]
    exact mono a c.le_succ le_rfl))
theorem exists_integer_poly_growth_bound (τ : Type) (ψ : MvPolynomial σ ℤ) : ∃ c, HasPolynomialGrowthOnUnitPolydisc (fun y (_ : τ → ℂ) => eval₂Hom (Int.castRingHom ℂ) y ψ) c := by
  induction ψ using MvPolynomial.induction_on with
  | C a => exact ⟨a.natAbs, fun y x M h _ _ => le_trans (by simp) (mono (a := a.natAbs) h le_rfl (Nat.zero_le _))⟩
  | add p q hp hq => exact ⟨_, by simpa only [map_add] using hp.choose_spec.add hq.choose_spec⟩
  | mul_X p i hp => exact ⟨_, by simpa only [map_mul, eval₂Hom_X'] using hp.choose_spec.mul (w := fun y _ => y i) fun y _ M _ b _ => by simpa using b i⟩
theorem exists_nested_poly_growth_bound (G : MvPolynomial τ (MvPolynomial σ ℤ)) : ∃ c, HasPolynomialGrowthOnUnitPolydisc (fun y x => eval x (map (eval₂Hom (Int.castRingHom ℂ) y) G)) c := by
  induction G using MvPolynomial.induction_on with
  | C a => exact ⟨_, by simpa only [map_C, eval_C] using (exists_integer_poly_growth_bound τ a).choose_spec⟩
  | add p q hp hq => exact ⟨_, by simpa only [map_add] using hp.choose_spec.add hq.choose_spec⟩
  | mul_X p i hp => exact ⟨_, by simpa only [map_mul, map_X, eval_X] using hp.choose_spec.mul (w := fun _ x => x i) fun _ x M a _ e => by simpa using (e i).trans a⟩
theorem exists_uniform_polynomial_growth_bound {ι : Type} [Finite ι] {u : ι → (σ → ℂ) → (τ → ℂ) → ℂ} (h : ∀ i, ∃ c, HasPolynomialGrowthOnUnitPolydisc (u i) c) : ∃ c, ∀ i, HasPolynomialGrowthOnUnitPolydisc (u i) c := by
  choose c hc using h
  obtain ⟨b, hb⟩ := (Set.finite_range c).bddAbove
  exact ⟨b, fun i => (hc i).le (hb ⟨i, rfl⟩)⟩

theorem norm2 {L : Type} [Field L] [NumberField L] {w : L} {B : ℝ} {r : ℕ} (hr : Module.finrank ℚ L ≤ r) (i : IsIntegral ℤ w) (hwNe5 : w ≠ 0) (hOneLeB9 : 1 ≤ B)
    (h : ∀ ι : L →+* ℂ, ‖ι w‖ ≤ B) : ∃ D : ℕ, 0 < D ∧ (∃ z, IsIntegral ℤ z ∧ (D : L) = w * z) ∧ ∀ ι : L →+* ℂ, D ≤ ‖ι w‖ * B ^ r := by
  obtain ⟨w, rfl⟩ : ∃ v : 𝓞 L, (v : L) = w := ⟨⟨w, i⟩, rfl⟩
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.1 (Ideal.absNorm_mem (Ideal.span {w}))
  rw [Ideal.absNorm_span_singleton] at hz
  refine ⟨(Algebra.norm ℤ w).natAbs, Int.natAbs_pos.2 (Algebra.norm_ne_zero_iff.2 fun e => hwNe5 (by simp [e])),
    ⟨z, z.2, by simpa using congrArg (algebraMap (𝓞 L) L) hz⟩, fun ι => ?_⟩
  have := norm_norm_le_norm_mul_house_pow (w : L) ι
  rw [← Algebra.coe_norm_int, Int.norm_cast_rat, Int.norm_eq_abs] at this
  rw [Nat.cast_natAbs, Int.cast_abs]
  exact this.trans (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (house_nonneg _) ((canonicalEmbedding.norm_le_iff _ _).2 h) _).trans
    (pow_le_pow_right₀ hOneLeB9 (by omega))) (norm_nonneg _))

theorem eval_smul_of_is_homogeneous4 {n e : ℕ} {P : MvPolynomial (Fin n) ℂ} (h : P.IsHomogeneous e) (c : ℂ) (x : Fin n → ℂ) : eval (c • x) P = c ^ e * eval x P := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have : ∑ i, m i = e := by
    rw [← h (mem_support_iff.1 hm), Finsupp.weight_apply, Finsupp.sum_fintype] <;> simp
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, this]
  ring
theorem norm_pow_le_of_normalized_eval_bound {n e : ℕ} {P : Fin n → MvPolynomial (Fin n) ℂ} (hP : ∀ j, (P j).IsHomogeneous e) (e0 : e ≠ 0) {T : ℝ} (hTNonneg17 : 0 ≤ T)
    (h : ∀ (x : Fin n → ℂ) i, (∀ a, ‖x a‖ ≤ 1) → x i = 1 → 1 ≤ T * ‖fun j => eval x (P j)‖) (x : Fin n → ℂ) : ‖x‖ ^ e ≤ T * ‖fun j => eval x (P j)‖ := by
  rcases eq_or_ne x 0 with rfl | x0
  · rw [norm_zero, zero_pow e0]
    positivity
  obtain ⟨i₀, h₀⟩ := Function.ne_iff.1 x0
  have : Nonempty (Fin n) := ⟨i₀⟩
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => ‖x i‖
  have p : 0 < ‖x i‖ := (norm_pos_iff.2 h₀).trans_le (hi i₀)
  have z := norm_pos_iff.1 p
  have q := h ((x i)⁻¹ • x) i (fun a => by rw [Pi.smul_apply, norm_smul, norm_inv, inv_mul_le_one₀ p]; exact hi a) (inv_mul_cancel₀ z)
  have r : (fun j => eval x (P j)) = x i ^ e • fun j => eval ((x i)⁻¹ • x) (P j) := _root_.funext fun j => by
    rw [Pi.smul_apply, smul_eq_mul, ← eval_smul_of_is_homogeneous4 (hP j), smul_inv_smul₀ z]
  rw [r, norm_smul, norm_pow, mul_left_comm]
  exact (pow_le_pow_left₀ (norm_nonneg _) ((pi_norm_le_iff_of_nonneg p.le).2 hi) e).trans (le_mul_of_one_le_right (by positivity) q)
theorem den {L : Type} [Field L] {n d : ℕ} (d0 : d ≠ 0) {F : MvPolynomial (Fin n) L} (hom : F.IsHomogeneous d) {H : ℝ}
    (h : ∀ α, ∃ b : ℕ, 0 < b ∧ (b : ℝ) ≤ H ∧ IsIntegral ℤ ((b : L) * F.coeff α)) : ∃ b : ℕ, 0 < b ∧
      (b : ℝ) ≤ H ^ (Finset.finsuppAntidiag (Finset.univ : Finset (Fin n)) d).card ∧ ∀ α, IsIntegral ℤ ((b : L) ^ d * F.coeff α) := by
  choose b hNonneg56 b1 b2 using h
  refine ⟨∏ α ∈ Finset.finsuppAntidiag Finset.univ d, b α, Finset.prod_pos fun α _ => hNonneg56 α, ?_, fun α => ?_⟩
  · rw [Nat.cast_prod, ← Finset.prod_const]
    gcongr with α
    exact b1 α
  by_cases z : F.coeff α = 0
  · rw [z, mul_zero]
    exact isIntegral_zero
  have : ∑ i, α i = d := by
    rw [← hom z, Finsupp.weight_apply, Finsupp.sum_fintype] <;> simp
  obtain ⟨t, ht⟩ := (Finset.dvd_prod_of_mem b (Finset.mem_finsuppAntidiag.2 ⟨this, Finset.subset_univ _⟩)).trans (dvd_pow_self _ d0)
  rw [← Nat.cast_pow, ht, Nat.cast_mul, mul_right_comm]
  exact (b2 α).mul (isIntegral_natCast t)
end SmoothHypersurfaces2.AuxInequalities
