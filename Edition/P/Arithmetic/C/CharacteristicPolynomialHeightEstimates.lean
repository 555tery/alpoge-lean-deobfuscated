/- Reading edition
Combines integrality and norm estimates for products of linear factors with rational
height bounds to control restricted coordinates of characteristic polynomial coefficients.
-/

import P.ExplicitBounds.B.BoundedAlgebraicSpecializationData

section

noncomputable section
namespace ArithmeticCore.UniformSelection.HeightDescent
open Polynomial NumberField
namespace HeightBounds8

theorem linear_factor_prod_coeff_bounds {ι : Type} {c : ι → ℂ} {N : ℕ} {H : ℝ} (hH : 1 ≤ H)
    (hN : ∀ i, IsIntegral ℤ ((N : ℂ) * c i)) (hc : ∀ i, ‖c i‖ ≤ H) (t : Finset ι) (k : ℕ) :
    IsIntegral ℤ ((N : ℂ) ^ t.card * (∏ i ∈ t, (X - C (c i))).coeff k) ∧
      ‖(∏ i ∈ t, (X - C (c i))).coeff k‖ ≤ (2 * H) ^ t.card := by
  classical
  induction t using Finset.induction_on generalizing k with
  | empty =>
    rw [Finset.prod_empty, Finset.card_empty, pow_zero, pow_zero, one_mul, coeff_one]
    split_ifs
    · exact ⟨isIntegral_one, norm_one.le⟩
    · exact ⟨isIntegral_zero, norm_zero.le.trans zero_le_one⟩
  | insert a t ha ih =>
    have hpos : 0 ≤ (2 * H) ^ t.card := pow_nonneg (by linarith) _
    have shift : IsIntegral ℤ ((N : ℂ) ^ t.card * (X * ∏ i ∈ t, (X - C (c i))).coeff k) ∧
        ‖(X * ∏ i ∈ t, (X - C (c i))).coeff k‖ ≤ (2 * H) ^ t.card := by
      rcases k with _ | k
      · rw [coeff_X_mul_zero, mul_zero, norm_zero]
        exact ⟨isIntegral_zero, hpos⟩
      · rw [coeff_X_mul]
        exact ih k
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, sub_mul, coeff_sub, coeff_C_mul]
    constructor
    · have h := ((isIntegral_natCast N).mul shift.1).sub ((hN a).mul (ih k).1)
      convert h using 1
      ring
    · refine (norm_sub_le _ _).trans ?_
      have h := mul_le_mul (hc a) (ih k).2 (norm_nonneg _) (zero_le_one.trans hH)
      have h' := le_mul_of_one_le_left hpos hH
      rw [norm_mul, pow_succ]
      linarith [shift.2]

theorem embedding_norm_le_mul_height {F : Type} [Field F] [NumberField F] (φ : F →+* ℂ) (x : F) :
    ‖φ x‖ ≤ Height.mulHeight₁ x := by
  classical
  have mul : ∀ a b : ℝ, 1 ≤ a → 1 ≤ b → 1 ≤ a * b := fun _ _ => one_le_mul_of_one_le_of_one_le
  have finite : 1 ≤ ∏ᶠ v : FinitePlace F, max (v x) 1 :=
    finprod_induction (fun y : ℝ => 1 ≤ y) le_rfl mul fun _ => le_max_right _ _
  have others : 1 ≤ ∏ v ∈ Finset.univ.erase (InfinitePlace.mk φ), max (v x) 1 ^ v.mult :=
    Finset.prod_induction _ (fun y : ℝ => 1 ≤ y) mul le_rfl fun _ _ => one_le_pow₀ (le_max_right _ _)
  have own : ‖φ x‖ ≤ max (InfinitePlace.mk φ x) 1 ^ (InfinitePlace.mk φ).mult :=
    (le_max_left (InfinitePlace.mk φ x) 1).trans (le_self_pow₀ (le_max_right _ _) InfinitePlace.mult_ne_zero)
  rw [NumberField.mulHeight₁_eq, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (InfinitePlace.mk φ)), mul_assoc]
  exact own.trans (le_mul_of_one_le_right ((norm_nonneg _).trans own) (mul _ _ others finite))

theorem rat_mul_height_le_of_scaled_integer {q : ℚ} {n : ℕ} {z : ℤ} {A : ℝ} (hn : n ≠ 0) (hz : (z : ℚ) = n * q) (hA : 1 ≤ A)
    (hq : |(q : ℝ)| ≤ A) : Height.mulHeight₁ q ≤ A * n := by
  have e : q = Rat.divInt z n := by
    rw [Rat.divInt_eq_div, hz, Int.cast_natCast, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hn)]
  have dvd : (q.den : ℤ) ∣ n := by
    rw [e]
    exact Rat.den_dvd z n
  have den : (q.den : ℝ) ≤ n := Nat.cast_le.2 (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Int.natCast_dvd_natCast.1 dvd))
  have num : (q.num : ℝ) = q * q.den := by exact_mod_cast (Rat.mul_den_eq_num q).symm
  rw [Rat.mulHeight₁_eq_max, Nat.cast_max]
  refine max_le ?_ (den.trans (le_mul_of_one_le_left (Nat.cast_nonneg n) hA))
  rw [Nat.cast_natAbs, Int.cast_abs, num, abs_mul, Nat.abs_cast]
  exact mul_le_mul hq den (Nat.cast_nonneg _) (zero_le_one.trans hA)

def coordinateHeightFactor2 (b : ℕ) : ℕ := 2 * b ^ 2 + 3 * b

theorem bound_of_dominating_function (hC : ArithBounds.Construction6.CharpolyEqProdEmbeddings) {G : ℕ →
    ℕ} (hG : ∀ b, coordinateHeightFactor2 b ≤ G b) :
    ArithBounds.Construction6.LeftCoordinateHeightBound G := by
  intro X b s r d F _ _ x₀ S hd hX hdb hS i
  have σ : Fin d ≃ (F →ₐ[ℚ] ℂ) := (Fintype.equivFinOfCardEq ((AlgHom.card ℚ F ℂ).trans hd)).symm
  obtain ⟨N, hNPos, hNLeHeight, hN⟩ := exists_nat_le_mulHeight₁ x₀
  have hX2 : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have hXE : (X : ℝ) ≤ Real.exp (StatementData.ht x₀) := (Real.log_le_iff_le_exp (by linarith)).1 hS
  have hHtNonneg : 0 ≤ StatementData.ht x₀ := (Real.log_natCast_nonneg X).trans hS
  have hH : Height.mulHeight₁ x₀ = Real.exp (StatementData.ht x₀) ^ d := by
    have hdCastNeZero : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hd ▸ Module.finrank_pos.ne')
    rw [← Real.exp_nat_mul, StatementData.ht, hd, mul_div_cancel₀ _ hdCastNeZero, Height.logHeight₁_eq_log_mulHeight₁,
      Real.exp_log (Height.mulHeight₁_pos x₀)]
  have coeff : ∀ l, (∃ z : ℤ, (z : ℚ) = (N ^ d : ℕ) * ArithBounds.Construction6.charpolyCoefficients d x₀ l) ∧
      |(ArithBounds.Construction6.charpolyCoefficients d x₀ l : ℝ)| ≤ (2 * Height.mulHeight₁ x₀) ^ d := fun l => by
    have h := linear_factor_prod_coeff_bounds (c := fun j => σ j x₀) (N := N) (Height.one_le_mulHeight₁ x₀)
      (fun j => by simpa using map_isIntegral_int (σ j) hN) (fun j => embedding_norm_le_mul_height (σ j).toRingHom x₀)
      Finset.univ l
    rw [← hC F σ x₀ hd, coeff_map, Finset.card_univ, Fintype.card_fin] at h
    refine ⟨IsIntegrallyClosed.isIntegral_iff.1 ((isIntegral_algebraMap_iff (B := ℂ)).1 ?_), ?_⟩
    · rw [map_mul, map_natCast, Nat.cast_pow]
      exact h.1
    · rw [← Complex.norm_ratCast]
      exact h.2
  choose z hz using fun l => (coeff l).1
  generalize hE : Real.exp (StatementData.ht x₀) = E at hXE hH
  have hTwoLeE : 2 ≤ E := hX2.trans hXE
  have hOneLeE : 1 ≤ E := by linarith
  have size : |(S.leftCoordinates i : ℝ)| ≤ E ^ d * (E ^ b * (E * E ^ d) ^ d) := by
    have term : ∀ l, |((S.left (.inl i) l : ℤ) : ℝ) * (ArithBounds.Construction6.charpolyCoefficients d x₀ l :
        ℝ)| ≤ E ^ b * (E * E ^ d) ^ d := fun l => by
      have left : |((S.left (.inl i) l : ℤ) : ℝ)| ≤ (X : ℝ) ^ b := by
        rw [← Int.cast_abs, ← Nat.cast_natAbs]
        exact_mod_cast S.inv.2.2.1 (.inl i) l
      have right := (coeff l).2
      rw [hH] at right
      rw [abs_mul]
      refine mul_le_mul (left.trans ?_) (right.trans ?_) (abs_nonneg _) (by positivity) <;> gcongr
    have card : (d : ℝ) ≤ E ^ d := by
      have two : (d : ℝ) ≤ 2 ^ d := by exact_mod_cast Nat.lt_two_pow_self.le
      exact two.trans (by gcongr)
    rw [ArithBounds.Construction6.SumProductState.leftCoordinates]
    push_cast
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun l _ => term l).trans ?_)
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    gcongr
  have den : ((∑ l, S.left (.inl i) l * z l : ℤ) : ℚ) = (N ^ d : ℕ) * S.leftCoordinates i := by
    rw [ArithBounds.Construction6.SumProductState.leftCoordinates, Finset.mul_sum, Int.cast_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [Int.cast_mul, hz, mul_left_comm]
  have height : Height.mulHeight₁ (S.leftCoordinates i) ≤ E ^ G b := by
    have expand : E ^ d * (E ^ b * (E * E ^ d) ^ d) = E ^ (d + (b + (d + 1) * d)) := by ring
    rw [expand] at size
    rw [hH] at hNLeHeight
    calc Height.mulHeight₁ (S.leftCoordinates i) ≤ E ^ (d + (b + (d + 1) * d)) * (N ^ d : ℕ) :=
          rat_mul_height_le_of_scaled_integer (pow_ne_zero d hNPos) den (one_le_pow₀ hOneLeE) size
      _ ≤ E ^ (d + (b + (d + 1) * d)) * (E ^ d) ^ d := by
          rw [Nat.cast_pow]
          gcongr
      _ ≤ E ^ G b := by
          rw [← pow_mul, ← pow_add]
          exact pow_le_pow_right₀ hOneLeE (le_trans (by rw [coordinateHeightFactor2]; nlinarith [Nat.mul_le_mul hdb hdb]) (hG b))
  rw [Height.logHeight₁_eq_log_mulHeight₁, Real.log_le_iff_le_exp (Height.mulHeight₁_pos _), Real.exp_nat_mul, hE]
  exact height

end HeightBounds8

end ArithmeticCore.UniformSelection.HeightDescent
