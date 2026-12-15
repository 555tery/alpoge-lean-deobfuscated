/- Reading edition
Combines local vanishing order estimates for the shifted Weierstrass cubic with torsion
point identities to study divisibility of the discriminant order by three.
-/

module
public import P.Arithmetic.R.RationalTorsionDeltaDivisibility

@[expose] public section

namespace ArithmeticCore.ExtendedVars.RationalPlaces

open ArithmeticResults IsDedekindDomain NumberField WeierstrassCurve
open scoped Classical

namespace TorsionDiscriminantOrderDivisibility

section FieldScaling

variable {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))

theorem order_one5 : projectiveVanishingOrder w (1 : L) = 0 := by
  simp [projectiveVanishingOrder]

theorem order_mul16 {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    projectiveVanishingOrder w (x * y) = projectiveVanishingOrder w x + projectiveVanishingOrder w y := by
  unfold projectiveVanishingOrder
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy)]
  ring

theorem order_pow10 {x : L} (hx : x ≠ 0) (n : ℕ) : projectiveVanishingOrder w (x ^ n) = n * projectiveVanishingOrder w x := by
  induction n with
  | zero => simp [order_one5]
  | succ n ih =>
    rw [pow_succ, order_mul16 w (pow_ne_zero _ hx) hx, ih]
    push_cast
    ring

theorem order_inv6 {x : L} (hx : x ≠ 0) : projectiveVanishingOrder w x⁻¹ = -projectiveVanishingOrder w x := by
  have h := order_mul16 w hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, order_one5] at h
  omega

theorem order_neg6 (x : L) : projectiveVanishingOrder w (-x) = projectiveVanishingOrder w x := by
  unfold projectiveVanishingOrder
  rw [Valuation.map_neg]

theorem order_prod3 {ι : Type} (s : Finset ι) (f : ι → L) (hf : ∀ i ∈ s, f i ≠ 0) :
    projectiveVanishingOrder w (∏ i ∈ s, f i) = ∑ i ∈ s, projectiveVanishingOrder w (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [order_one5]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      order_mul16 w (hf a (Finset.mem_insert_self a s))
        (Finset.prod_ne_zero_iff.mpr fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

theorem order_nat_cast_nonneg2 (n : ℕ) : 0 ≤ projectiveVanishingOrder w (n : L) := by
  have h := w.valuation_le_one (K := L) (n : 𝓞 L)
  push_cast at h
  unfold projectiveVanishingOrder
  by_cases hn : (n : L) = 0
  · simp [hn]
  · have := (WithZero.log_le_log ((Valuation.ne_zero_iff _).2 hn) one_ne_zero).2 h
    rw [WithZero.log_one] at this
    omega

theorem min_order_le_order_add2 {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x + y ≠ 0) :
    min (projectiveVanishingOrder w x) (projectiveVanishingOrder w y) ≤ projectiveVanishingOrder w (x + y) := by
  have hWitness := Valuation.map_add (w.valuation L) x y
  have h0 : ∀ z : L, z ≠ 0 → w.valuation L z ≠ 0 := fun z hz => (Valuation.ne_zero_iff _).2 hz
  unfold projectiveVanishingOrder
  rcases le_total (w.valuation L x) (w.valuation L y) with h | h
  · rw [max_eq_right h] at hWitness
    have := (WithZero.log_le_log (h0 _ hxy) (h0 _ hy)).2 hWitness
    exact le_trans (min_le_right _ _) (by omega)
  · rw [max_eq_left h] at hWitness
    have := (WithZero.log_le_log (h0 _ hxy) (h0 _ hx)).2 hWitness
    exact le_trans (min_le_left _ _) (by omega)

theorem order_add_eq_left_of_lt {x y : L} (hx : x ≠ 0) (hy : y = 0 ∨ projectiveVanishingOrder w x < projectiveVanishingOrder w y) :
    x + y ≠ 0 ∧ projectiveVanishingOrder w (x + y) = projectiveVanishingOrder w x := by
  by_cases hy0 : y = 0
  · subst hy0
    simpa using hx
  have hlt := hy.resolve_left hy0
  have h0 : ∀ z : L, z ≠ 0 → w.valuation L z ≠ 0 := fun z hz => (Valuation.ne_zero_iff _).2 hz
  unfold projectiveVanishingOrder at hlt
  have hWitness : w.valuation L y < w.valuation L x :=
    (WithZero.log_lt_log (h0 _ hy0) (h0 _ hx)).1 (by omega)
  have heq := Valuation.map_add_eq_of_lt_left (w.valuation L) hWitness
  refine ⟨fun h => h0 _ hx ?_, ?_⟩
  · rw [← heq, h, map_zero]
  · unfold projectiveVanishingOrder
    rw [heq]

def TripleOrderAbove (m : ℤ) (x : L) : Prop := x = 0 ∨ m < 3 * projectiveVanishingOrder w x

variable {w}

theorem TripleOrderAbove.mono {m n : ℤ} {x : L} (h : TripleOrderAbove w m x) (hnm : n ≤ m) : TripleOrderAbove w n x :=
  h.imp_right fun h => by omega

theorem TripleOrderAbove.add {m : ℤ} {x y : L} (hx : TripleOrderAbove w m x) (hy : TripleOrderAbove w m y) :
    TripleOrderAbove w m (x + y) := by
  by_cases hxy : x + y = 0
  · exact Or.inl hxy
  by_cases hx0 : x = 0
  · subst hx0
    simpa using hy
  by_cases hy0 : y = 0
  · subst hy0
    simpa using hx
  have h1 := hx.resolve_left hx0
  have h2 := hy.resolve_left hy0
  have h := min_order_le_order_add2 w hx0 hy0 hxy
  right
  rcases min_choice (projectiveVanishingOrder w x) (projectiveVanishingOrder w y) with hm | hm <;> rw [hm] at h <;> omega

theorem TripleOrderAbove.neg2 {m : ℤ} {x : L} (hx : TripleOrderAbove w m x) : TripleOrderAbove w m (-x) := by
  unfold TripleOrderAbove at hx ⊢
  rwa [neg_eq_zero, order_neg6]

theorem TripleOrderAbove.sub2 {m : ℤ} {x y : L} (hx : TripleOrderAbove w m x) (hy : TripleOrderAbove w m y) :
    TripleOrderAbove w m (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg2

theorem TripleOrderAbove.mul {m n : ℤ} {x y : L} (hx : TripleOrderAbove w m x) (hy : TripleOrderAbove w n y) :
    TripleOrderAbove w (m + n) (x * y) := by
  by_cases hx0 : x = 0
  · simp [TripleOrderAbove, hx0]
  by_cases hy0 : y = 0
  · simp [TripleOrderAbove, hy0]
  have h1 := hx.resolve_left hx0
  have h2 := hy.resolve_left hy0
  right
  rw [order_mul16 w hx0 hy0]
  omega

theorem TripleOrderAbove.mul_left_of_order_eq_zero {m : ℤ} {c x : L} (hc : c ≠ 0 ∧ projectiveVanishingOrder w c = 0)
    (hx : TripleOrderAbove w m x) : TripleOrderAbove w m (c * x) := by
  by_cases hx0 : x = 0
  · simp [TripleOrderAbove, hx0]
  right
  rw [order_mul16 w hc.1 hx0, hc.2]
  have := hx.resolve_left hx0
  omega

theorem unit_order_two_pow_mul_three_pow (h2 : projectiveVanishingOrder w (2 : L) = 0) (h3 : projectiveVanishingOrder w (3 : L) = 0) {c : L} (i j : ℕ)
    (hc : c = 2 ^ i * 3 ^ j) : c ≠ 0 ∧ projectiveVanishingOrder w c = 0 := by
  subst hc
  refine ⟨mul_ne_zero (pow_ne_zero _ two_ne_zero) (pow_ne_zero _ three_ne_zero), ?_⟩
  rw [order_mul16 w (pow_ne_zero _ two_ne_zero) (pow_ne_zero _ three_ne_zero),
    order_pow10 w two_ne_zero, order_pow10 w three_ne_zero, h2, h3]
  simp

theorem inv_ne_zero_and_order_eq_zero {c : L} (hc : c ≠ 0 ∧ projectiveVanishingOrder w c = 0) : c⁻¹ ≠ 0 ∧ projectiveVanishingOrder w c⁻¹ = 0 :=
  ⟨inv_ne_zero hc.1, by rw [order_inv6 w hc.1, hc.2, neg_zero]⟩

end FieldScaling

section AuxiliaryLemmas10

theorem two_cubic_eq_shifted_cubic {K : Type} [Field K] [CharZero K] (W : WeierstrassCurve K) (x : K) :
    importedTwoCubic W x = 4 * (x + W.b₂ / 12) ^ 3 - W.c₄ / 12 * (x + W.b₂ / 12) - W.c₆ / 216 := by
  rw [importedTwoCubic, WeierstrassCurve.c₄, WeierstrassCurve.c₆]
  ring

theorem eq_or_eq_neg_of_x_rep_eq2 {K : Type} [Field K] {W : WeierstrassCurve K} {P Q : W.toAffine.Point}
    (hP : P ≠ 0) (hQ : Q ≠ 0) (h : P.xRep 0 = Q.xRep 0) : P = Q ∨ P = -Q := by
  rcases P with _ | ⟨x₁, y₁, h₁⟩
  · exact absurd rfl hP
  rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · exact absurd rfl hQ
  apply Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep
  simp only [Affine.Point.xRep_some, Matrix.cons_val_zero] at h ⊢
  rw [h]

theorem x_add_sub_two_cubic_identity {K : Type} [Field K] [CharZero K] (W : WeierstrassCurve K)
    {P Q : W.toAffine.Point}
    (hP : P ≠ 0) (hQ : Q ≠ 0) (hx : P.xRep 0 ≠ Q.xRep 0) :
    2 * (P.xRep 0 - Q.xRep 0) ^ 2 *
        ((P + Q).xRep 0 + (P - Q).xRep 0 + 2 * P.xRep 0 + 2 * Q.xRep 0 + W.b₂ / 2) =
      importedTwoCubic W (P.xRep 0) + importedTwoCubic W (Q.xRep 0) := by
  rcases P with _ | ⟨x₁, y₁, h₁⟩
  · exact absurd rfl hP
  rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · exact absurd rfl hQ
  simp only [Affine.Point.xRep_some, Matrix.cons_val_zero] at hx ⊢
  rw [sub_eq_add_neg (Affine.Point.some x₁ y₁ h₁), Affine.Point.neg_some,
    Affine.Point.add_of_X_ne hx, Affine.Point.add_of_X_ne hx]
  simp only [Affine.Point.xRep_some, Matrix.cons_val_zero, Affine.addX, Affine.slope_of_X_ne hx,
    Affine.negY, importedTwoCubic, b₂, b₄, b₆]
  have e₁ := (Affine.equation_iff _ _).1 h₁.1
  have e₂ := (Affine.equation_iff _ _).1 h₂.1
  have hD : x₁ - x₂ ≠ 0 := sub_ne_zero.2 hx
  have hl : (y₁ - y₂) / (x₁ - x₂) * (x₁ - x₂) = y₁ - y₂ := div_mul_cancel₀ _ hD
  have hl' : (y₁ - (-y₂ - W.a₁ * x₂ - W.a₃)) / (x₁ - x₂) * (x₁ - x₂) =
      y₁ - (-y₂ - W.a₁ * x₂ - W.a₃) := div_mul_cancel₀ _ hD
  linear_combination 4 * e₁ + 4 * e₂ +
    (2 * ((y₁ - y₂) / (x₁ - x₂) * (x₁ - x₂) + (y₁ - y₂)) + 2 * W.a₁ * (x₁ - x₂)) * hl +
    (2 * ((y₁ - (-y₂ - W.a₁ * x₂ - W.a₃)) / (x₁ - x₂) * (x₁ - x₂) +
      (y₁ - (-y₂ - W.a₁ * x₂ - W.a₃))) + 2 * W.a₁ * (x₁ - x₂)) * hl'

variable {L : Type} [Field L] [NumberField L]

theorem exists_base_x_of_galois_fixed {W : WeierstrassCurve L} {T : GeometricPoints W}
    (hT : ∀ σ : AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L, galoisAction W σ T = T) :
    ∃ x : L, T.xRep 0 = algebraMap L (AlgebraicClosure L) x := by
  rcases T with _ | ⟨X, Y, h⟩
  · exact ⟨1, by rw [map_one]; rfl⟩
  have hfix : ∀ σ : AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L, σ X = X := by
    intro σ
    have h' := hT σ
    simp only [galoisAction, Affine.Point.map_some, Affine.Point.some.injEq,
      AlgEquiv.coe_toAlgHom] at h'
    exact h'.1
  obtain ⟨x, hx⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed X).2 hfix
  exact ⟨x, by simp [hx]⟩

theorem two_cubic_base_change (W : WeierstrassCurve L) (x : L) :
    importedTwoCubic (W.baseChange (AlgebraicClosure L)) (algebraMap L _ x) =
      algebraMap L _ (importedTwoCubic W x) := by
  simp [importedTwoCubic, WeierstrassCurve.baseChange, WeierstrassCurve.map_b₂, WeierstrassCurve.map_b₄,
    WeierstrassCurve.map_b₆, map_ofNat]

end AuxiliaryLemmas10

section Cubic

variable {L : Type} [Field L] [NumberField L] {w : HeightOneSpectrum (𝓞 L)}

theorem orders_zero_of_six_mul_unit {p : ℕ} (hp0 : (p : L) ≠ 0) (hw : w.valuation L (6 * p : L) = 1) :
    projectiveVanishingOrder w (2 : L) = 0 ∧ projectiveVanishingOrder w (3 : L) = 0 ∧ projectiveVanishingOrder w (p : L) = 0 := by
  have hSixP : projectiveVanishingOrder w (6 * p : L) = 0 := by
    unfold projectiveVanishingOrder
    rw [hw]
    simp
  have hFirstBound4 := order_nat_cast_nonneg2 (L := L) w 2
  have sampleDegrees := order_nat_cast_nonneg2 (L := L) w 3
  have hNormLeR := order_nat_cast_nonneg2 (L := L) w p
  simp only [Nat.cast_ofNat] at hFirstBound4 sampleDegrees
  rw [show (6 * p : L) = 2 * 3 * p by ring,
    order_mul16 w (mul_ne_zero two_ne_zero three_ne_zero) hp0, order_mul16 w two_ne_zero three_ne_zero]
    at hSixP
  omega

theorem triple_order_above_cubic_linear (h2 : projectiveVanishingOrder w (2 : L) = 0) (h3 : projectiveVanishingOrder w (3 : L) = 0) {c₄ ξ : L} {b : ℤ}
    (h4 : TripleOrderAbove w (2 * b) c₄) (hξ : TripleOrderAbove w b ξ) :
    TripleOrderAbove w (3 * b) (4 * ξ ^ 3 - c₄ / 12 * ξ) := by
  have u4 := unit_order_two_pow_mul_three_pow h2 h3 (c := 4) 2 0 (by norm_num)
  have hC12 := inv_ne_zero_and_order_eq_zero (unit_order_two_pow_mul_three_pow h2 h3 (c := 12) 2 1 (by norm_num))
  rw [show 4 * ξ ^ 3 - c₄ / 12 * ξ = 4 * (ξ * ξ * ξ) - 12⁻¹ * (c₄ * ξ) by ring]
  exact (TripleOrderAbove.mul_left_of_order_eq_zero u4 (((hξ.mul hξ).mul hξ).mono (by omega))).sub2
    (TripleOrderAbove.mul_left_of_order_eq_zero hC12 ((h4.mul hξ).mono (by omega)))

theorem shifted_cubic_order_le (h2 : projectiveVanishingOrder w (2 : L) = 0) (h3 : projectiveVanishingOrder w (3 : L) = 0) {c₄ c₆ ξ : L} {b : ℤ}
    (hb : ¬ (3 : ℤ) ∣ b) (h6 : c₆ ≠ 0) (hLeMul : projectiveVanishingOrder w c₆ = b) (h4 : TripleOrderAbove w (2 * b) c₄) :
    4 * ξ ^ 3 - c₄ / 12 * ξ - c₆ / 216 ≠ 0 ∧ projectiveVanishingOrder w (4 * ξ ^ 3 - c₄ / 12 * ξ - c₆ / 216) ≤ b ∧
      (projectiveVanishingOrder w (4 * ξ ^ 3 - c₄ / 12 * ξ - c₆ / 216) = b → TripleOrderAbove w b ξ) := by
  have hC216 := inv_ne_zero_and_order_eq_zero (unit_order_two_pow_mul_three_pow h2 h3 (c := 216) 3 3 (by norm_num))
  have hc : -216⁻¹ * c₆ ≠ 0 ∧ projectiveVanishingOrder w (-216⁻¹ * c₆) = b :=
    ⟨mul_ne_zero (neg_ne_zero.2 hC216.1) h6, by
      rw [order_mul16 w (neg_ne_zero.2 hC216.1) h6, order_neg6, hC216.2, hLeMul, zero_add]⟩
  by_cases hξ : TripleOrderAbove w b ξ
  · have ht := triple_order_above_cubic_linear h2 h3 h4 hξ
    rw [show 4 * ξ ^ 3 - c₄ / 12 * ξ - c₆ / 216 = -216⁻¹ * c₆ + (4 * ξ ^ 3 - c₄ / 12 * ξ) by ring]
    obtain ⟨hNonzero, heq⟩ := order_add_eq_left_of_lt w hc.1 (ht.imp_right fun h => by rw [hc.2]; omega)
    exact ⟨hNonzero, by rw [heq, hc.2], fun _ => hξ⟩
  · have hXiNeZero : ξ ≠ 0 := fun h => hξ (Or.inl h)
    have ht : ¬ b < 3 * projectiveVanishingOrder w ξ := fun h => hξ (Or.inr h)
    have ht' : 3 * projectiveVanishingOrder w ξ < b := by
      rcases lt_or_eq_of_le (not_lt.1 ht) with h | h
      · exact h
      · exact absurd ⟨projectiveVanishingOrder w ξ, h.symm⟩ hb
    have hXi : TripleOrderAbove w (3 * projectiveVanishingOrder w ξ - 1) ξ := Or.inr (by omega)
    have u4 := unit_order_two_pow_mul_three_pow h2 h3 (c := 4) 2 0 (by norm_num)
    have hC12 := inv_ne_zero_and_order_eq_zero (unit_order_two_pow_mul_three_pow h2 h3 (c := 12) 2 1 (by norm_num))
    have hx : 4 * ξ ^ 3 ≠ 0 ∧ projectiveVanishingOrder w (4 * ξ ^ 3) = 3 * projectiveVanishingOrder w ξ :=
      ⟨mul_ne_zero u4.1 (pow_ne_zero _ hXiNeZero), by
        rw [order_mul16 w u4.1 (pow_ne_zero _ hXiNeZero), u4.2, order_pow10 w hXiNeZero]
        push_cast
        ring⟩
    have hc' : TripleOrderAbove w (9 * projectiveVanishingOrder w ξ) (-216⁻¹ * c₆) := Or.inr (by rw [hc.2]; omega)
    have hr : TripleOrderAbove w (9 * projectiveVanishingOrder w ξ) (12⁻¹ * -(c₄ * ξ) + -216⁻¹ * c₆) :=
      ((TripleOrderAbove.mul_left_of_order_eq_zero hC12 (h4.mul hXi).neg2).mono (by omega)).add hc'
    rw [show 4 * ξ ^ 3 - c₄ / 12 * ξ - c₆ / 216 = 4 * ξ ^ 3 + (12⁻¹ * -(c₄ * ξ) + -216⁻¹ * c₆) by
      ring]
    obtain ⟨hNonzero, heq⟩ := order_add_eq_left_of_lt w hx.1 (hr.imp_right fun h => by rw [hx.2]; omega)
    exact ⟨hNonzero, by rw [heq, hx.2]; omega, fun h => by rw [heq, hx.2] at h; omega⟩

theorem discriminant_order_eq_twice_c6_order (h2 : projectiveVanishingOrder w (2 : L) = 0) (h3 : projectiveVanishingOrder w (3 : L) = 0) {W : WeierstrassCurve L}
    (hΔ : W.Δ ≠ 0) (hj : 0 ≤ projectiveVanishingOrder w (jInv2 W)) (hThree2 : ¬ (3 : ℤ) ∣ projectiveVanishingOrder w W.Δ) :
    W.c₆ ≠ 0 ∧ projectiveVanishingOrder w W.Δ = 2 * projectiveVanishingOrder w W.c₆ ∧ TripleOrderAbove w (2 * projectiveVanishingOrder w W.c₆) W.c₄ := by
  have hcFour : W.c₄ = 0 ∨ (W.c₄ ≠ 0 ∧ projectiveVanishingOrder w W.Δ < 3 * projectiveVanishingOrder w W.c₄) := by
    by_cases h : W.c₄ = 0
    · exact Or.inl h
    right
    refine ⟨h, ?_⟩
    have hj' := hj
    unfold jInv2 at hj'
    rw [div_eq_mul_inv, order_mul16 w (pow_ne_zero _ h) (inv_ne_zero hΔ), order_pow10 w h,
      order_inv6 w hΔ] at hj'
    push_cast at hj'
    rcases lt_or_eq_of_le (show projectiveVanishingOrder w W.Δ ≤ 3 * projectiveVanishingOrder w W.c₄ by omega) with h' | h'
    · exact h'
    · exact absurd ⟨_, h'⟩ hThree2
  have hC1728 := unit_order_two_pow_mul_three_pow h2 h3 (c := 1728) 6 3 (by norm_num)
  have hx : -1728 * W.Δ ≠ 0 ∧ projectiveVanishingOrder w (-1728 * W.Δ) = projectiveVanishingOrder w W.Δ :=
    ⟨mul_ne_zero (neg_ne_zero.2 hC1728.1) hΔ, by
      rw [order_mul16 w (neg_ne_zero.2 hC1728.1) hΔ, order_neg6, hC1728.2, zero_add]⟩
  have hrel : W.c₆ ^ 2 = -1728 * W.Δ + W.c₄ ^ 3 := by linear_combination W.c_relation
  have hy : W.c₄ ^ 3 = 0 ∨ projectiveVanishingOrder w (-1728 * W.Δ) < projectiveVanishingOrder w (W.c₄ ^ 3) := by
    rcases hcFour with h | ⟨h0, h⟩
    · left
      rw [h]
      ring
    · right
      rw [hx.2, order_pow10 w h0]
      push_cast
      exact h
  obtain ⟨hNonzero, heq⟩ := order_add_eq_left_of_lt w hx.1 hy
  rw [← hrel] at hNonzero heq
  have h6 : W.c₆ ≠ 0 := fun h => hNonzero (by rw [h]; ring)
  rw [order_pow10 w h6, hx.2] at heq
  push_cast at heq
  refine ⟨h6, by omega, ?_⟩
  rcases hcFour with h | ⟨_, h⟩
  · exact Or.inl h
  · exact Or.inr (by omega)

theorem order_normalized_square_product {s : Finset ℕ} (f : ℕ → L) (hf : ∀ k ∈ s, f k ≠ 0) {Δ : L} (hΔ : Δ ≠ 0) {b : ℤ}
    (hd : projectiveVanishingOrder w Δ = 2 * b) :
    (∏ k ∈ s, f k) ^ 2 / Δ ^ s.card ≠ 0 ∧
      projectiveVanishingOrder w ((∏ k ∈ s, f k) ^ 2 / Δ ^ s.card) = ∑ k ∈ s, 2 * (projectiveVanishingOrder w (f k) - b) := by
  have hP : ∏ k ∈ s, f k ≠ 0 := Finset.prod_ne_zero_iff.2 hf
  refine ⟨div_ne_zero (pow_ne_zero _ hP) (pow_ne_zero _ hΔ), ?_⟩
  rw [div_eq_mul_inv, order_mul16 w (pow_ne_zero _ hP) (inv_ne_zero (pow_ne_zero _ hΔ)),
    order_inv6 w (pow_ne_zero _ hΔ), order_pow10 w hP, order_pow10 w hΔ, order_prod3 w s f hf, hd]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  push_cast
  ring

end Cubic

end TorsionDiscriminantOrderDivisibility

open TorsionDiscriminantOrderDivisibility in
theorem discriminant_order_dvd_three_of_inputs : TorsionDiscriminantOrderDivisibility := by
  intro hT _ L _ _ W p hΔ hp hFifth hfix w hw hj
  by_contra hThree2
  have : Fact p.Prime := ⟨hp⟩
  have hp0 : (p : L) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  obtain ⟨h2, h3, hAux3⟩ := orders_zero_of_six_mul_unit hp0 hw
  obtain ⟨h6, hd, h4⟩ := discriminant_order_eq_twice_c6_order h2 h3 hΔ hj hThree2
  set b := projectiveVanishingOrder w W.c₆ with hLeMul
  have hb : ¬ (3 : ℤ) ∣ b := by omega
  have hApply3 : ∀ x : L, importedTwoCubic W x ≠ 0 ∧ projectiveVanishingOrder w (importedTwoCubic W x) ≤ b ∧
      (projectiveVanishingOrder w (importedTwoCubic W x) = b → TripleOrderAbove w b (x + W.b₂ / 12)) := fun x => by
    rw [two_cubic_eq_shifted_cubic]
    exact shifted_cubic_order_le h2 h3 hb h6 hLeMul.symm h4
  obtain ⟨e, he, hProdBound⟩ := hT L W p hΔ (by omega)
  have hte : ∀ v, p • e v = 0 := fun v => by
    rw [← map_nsmul]
    convert e.map_zero
    ext i
    simp
  have hTorsion : ∀ {T : GeometricPoints W}, p • T = 0 → ∀ k : ℕ, p • (k • T) = 0 := fun hT k => by
    rw [smul_comm, hT, smul_zero]
  have hdesc : ∀ T : GeometricPoints W, p • T = 0 →
      ∃ x : L, T.xRep 0 = algebraMap L (AlgebraicClosure L) x :=
    fun T hT => exists_base_x_of_galois_fixed fun σ => hfix T σ hT
  choose! hxPowPos hxL using hdesc
  obtain ⟨r, hr⟩ : ∃ r : GeometricPoints W → L, ∀ T, r T =
      (∏ k ∈ Finset.Ico 1 p, importedTwoCubic W (hxPowPos (k • T))) ^ 2 / W.Δ ^ (Finset.Ico 1 p).card :=
    ⟨_, fun _ => rfl⟩
  have hDivBound : ∀ T : GeometricPoints W, p • T = 0 →
      normalizedTorsionProduct (W.baseChange (AlgebraicClosure L)) p T = algebraMap L _ (r T) := by
    intro T hT
    have hDeltaAux : (W.baseChange (AlgebraicClosure L)).Δ = algebraMap L _ W.Δ := by
      rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
    have hProdEq18 :
        ∏ k ∈ Finset.Ico 1 p, importedTwoCubic (W.baseChange (AlgebraicClosure L)) ((k • T).xRep 0) =
        algebraMap L _ (∏ k ∈ Finset.Ico 1 p, importedTwoCubic W (hxPowPos (k • T))) := by
      rw [map_prod]
      exact Finset.prod_congr rfl fun k _ => by rw [hxL _ (hTorsion hT k), two_cubic_base_change]
    rw [normalizedTorsionProduct, hProdEq18, hDeltaAux, hr, Nat.card_Ico, map_div₀, map_pow, map_pow]
  have hwAux7 : ∀ T : GeometricPoints W, r T ≠ 0 ∧
      projectiveVanishingOrder w (r T) = ∑ k ∈ Finset.Ico 1 p, 2 * (projectiveVanishingOrder w (importedTwoCubic W (hxPowPos (k • T))) - b) := by
    intro T
    rw [hr]
    exact order_normalized_square_product (fun k => importedTwoCubic W (hxPowPos (k • T))) (fun k _ => (hApply3 _).1) hΔ hd
  have hL :
      (p : L) ^ (12 * (p - 1)) * ∏ v ∈ Finset.univ.erase (0 : Fin 2 → ZMod p), r (e v) = 1 := by
    apply (algebraMap L (AlgebraicClosure L)).injective
    rw [map_one, ← hProdBound, map_mul, map_pow, map_natCast, map_prod]
    congr 1
    exact Finset.prod_congr rfl fun v _ => (hDivBound _ (hte v)).symm
  have hsum := congrArg (projectiveVanishingOrder w) hL
  rw [order_mul16 w (pow_ne_zero _ hp0) (Finset.prod_ne_zero_iff.2 fun v _ => (hwAux7 _).1),
    order_pow10 w hp0, hAux3, order_prod3 w _ _ (fun v _ => (hwAux7 _).1), order_one5,
    Finset.sum_congr rfl fun v _ => (hwAux7 (e v)).2] at hsum
  simp only [mul_zero, zero_add] at hsum
  have hnp : ∀ T : GeometricPoints W, ∀ k ∈ Finset.Ico 1 p,
      2 * (projectiveVanishingOrder w (importedTwoCubic W (hxPowPos (k • T))) - b) ≤ 0 := fun T k _ => by
    have := (hApply3 (hxPowPos (k • T))).2.1
    omega
  have hZeroTerm := (Finset.sum_eq_zero_iff_of_nonpos fun v _ => Finset.sum_nonpos (hnp (e v))).1 hsum
  have hPowLe : ∀ T : GeometricPoints W, p • T = 0 → T ≠ 0 → TripleOrderAbove w b (hxPowPos T + W.b₂ / 12) := by
    intro T hT hT0
    obtain ⟨v, rfl⟩ := he.2 T hT
    have hWitness : v ∈ Finset.univ.erase 0 :=
      Finset.mem_erase.2 ⟨fun h => hT0 (by rw [h, map_zero]), Finset.mem_univ _⟩
    have h1 := (Finset.sum_eq_zero_iff_of_nonpos (hnp (e v))).1 (hZeroTerm v hWitness) 1
      (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)
    rw [one_smul] at h1
    exact (hApply3 _).2.2 (by omega)
  have hv₀ : (fun _ => 1 : Fin 2 → ZMod p) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  obtain ⟨P, hPe⟩ : ∃ P, P = e (fun _ => 1) := ⟨_, rfl⟩
  have hP0 : P ≠ 0 := fun h => hv₀ (he.1 (hPe ▸ h.trans e.map_zero.symm))
  have hPAux : p • P = 0 := hPe ▸ hte _
  have hValEq : addOrderOf P = p := addOrderOf_eq_prime hPAux hP0
  have hk : ∀ k : ℕ, k • P = 0 → p ∣ k := fun k hk => hValEq ▸ addOrderOf_dvd_of_nsmul_eq_zero hk
  have hFixTwoP : 2 • P ≠ 0 := fun h => by
    have := Nat.le_of_dvd (by norm_num) (hk 2 h)
    omega
  have hThreeP : 3 • P ≠ 0 := fun h => by
    have := Nat.le_of_dvd (by norm_num) (hk 3 h)
    omega
  have hX : P.xRep 0 ≠ (2 • P).xRep 0 := by
    intro h
    rcases eq_or_eq_neg_of_x_rep_eq2 hP0 hFixTwoP h with h' | h'
    · exact hP0 (left_eq_add.1 (h'.trans (two_nsmul P)))
    · apply hThreeP
      rw [show 3 • P = P + 2 • P by abel]
      nth_rewrite 1 [h']
      exact neg_add_cancel _
  have auxiliaryBlockCompatibility := x_add_sub_two_cubic_identity (W.baseChange (AlgebraicClosure L)) hP0 hFixTwoP hX
  have hb₂ : (W.baseChange (AlgebraicClosure L)).b₂ = algebraMap L _ W.b₂ := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_b₂]
  rw [show P + 2 • P = 3 • P by abel, show P - 2 • P = -P by abel, Affine.Point.xRep_neg,
    hxL P hPAux, hxL _ (hTorsion hPAux 2), hxL _ (hTorsion hPAux 3), two_cubic_base_change, two_cubic_base_change,
    hb₂] at auxiliaryBlockCompatibility
  have hEqMap : 2 * (hxPowPos P - hxPowPos (2 • P)) ^ 2 *
      (hxPowPos (3 • P) + hxPowPos P + 2 * hxPowPos P + 2 * hxPowPos (2 • P) + W.b₂ / 2) =
        importedTwoCubic W (hxPowPos P) + importedTwoCubic W (hxPowPos (2 • P)) := by
    apply (algebraMap L (AlgebraicClosure L)).injective
    simpa [map_ofNat] using auxiliaryBlockCompatibility
  have b1 := hPowLe P hPAux hP0
  have b2 := hPowLe _ (hTorsion hPAux 2) hFixTwoP
  have first_index_card_le_two_pow_T := hPowLe _ (hTorsion hPAux 3) hThreeP
  have hLeMul3 := unit_order_two_pow_mul_three_pow h2 h3 (c := 2) 1 0 (by norm_num)
  have hLeU := unit_order_two_pow_mul_three_pow h2 h3 (c := 3) 0 1 (by norm_num)
  have hC108 := inv_ne_zero_and_order_eq_zero (unit_order_two_pow_mul_three_pow h2 h3 (c := 108) 2 3 (by norm_num))
  have hleft := TripleOrderAbove.mul_left_of_order_eq_zero hLeMul3 ((((b1.sub2 b2).mul (b1.sub2 b2)).mul
    ((first_index_card_le_two_pow_T.add (TripleOrderAbove.mul_left_of_order_eq_zero hLeU b1)).add (TripleOrderAbove.mul_left_of_order_eq_zero hLeMul3 b2))).mono
      (show 3 * b ≤ b + b + b by omega))
  have hc : -108⁻¹ * W.c₆ ≠ 0 ∧ projectiveVanishingOrder w (-108⁻¹ * W.c₆) = b :=
    ⟨mul_ne_zero (neg_ne_zero.2 hC108.1) h6, by
      rw [order_mul16 w (neg_ne_zero.2 hC108.1) h6, order_neg6, hC108.2, zero_add]⟩
  have hAddBound4 := (triple_order_above_cubic_linear h2 h3 h4 b1).add (triple_order_above_cubic_linear h2 h3 h4 b2)
  obtain ⟨hNonzero, heq⟩ := order_add_eq_left_of_lt w hc.1 (hAddBound4.imp_right fun h => by rw [hc.2]; omega)
  rw [show 2 * ((hxPowPos P + W.b₂ / 12 - (hxPowPos (2 • P) + W.b₂ / 12)) *
      (hxPowPos P + W.b₂ / 12 - (hxPowPos (2 • P) + W.b₂ / 12)) *
      (hxPowPos (3 • P) + W.b₂ / 12 + 3 * (hxPowPos P + W.b₂ / 12) + 2 * (hxPowPos (2 • P) + W.b₂ / 12))) =
      -108⁻¹ * W.c₆ + ((4 * (hxPowPos P + W.b₂ / 12) ^ 3 - W.c₄ / 12 * (hxPowPos P + W.b₂ / 12)) +
        (4 * (hxPowPos (2 • P) + W.b₂ / 12) ^ 3 - W.c₄ / 12 * (hxPowPos (2 • P) + W.b₂ / 12))) by
    rw [two_cubic_eq_shifted_cubic, two_cubic_eq_shifted_cubic] at hEqMap
    linear_combination hEqMap] at hleft
  rcases hleft with h | h
  · exact hNonzero h
  · rw [heq, hc.2] at h
    omega

end ArithmeticCore.ExtendedVars.RationalPlaces
