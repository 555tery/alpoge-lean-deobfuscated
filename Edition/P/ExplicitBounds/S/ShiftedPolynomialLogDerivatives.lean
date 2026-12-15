/- Reading edition
Extends polynomial families by a new variable and two shifts, computes their logarithmic
directional derivatives and derives auxiliary rational vanishing criteria.
-/

import P.ExplicitBounds.P.ProjectiveFrameCountingReductions
import P.ExplicitBounds.D.DirectionalDerivativesAndFloorCells
import P.ExplicitBounds.I.IntegerPolynomialComplexityBounds

noncomputable section
namespace ArithBounds.CountingFieldsBounds2.TowerConstants2.ControlledColorPairReduction
open ArithmeticCore ArithmeticCore.V ArithmeticCore.V.ArithmeticRigidity MvPolynomial Height ArithmeticCore.V.Vojta
open Fintype (card)

def extendPoint {ι : Type} (u : ℚ) (y : ι → ℚ) : Option ι → ℚ := fun o => o.elim u y

def shiftedFamily {ι Φ : Type} (ξ : Φ → MvPolynomial ι ℤ) : Option (Φ ⊕ Φ ⊕ Φ) →
    MvPolynomial (Option ι) ℤ
  | none => X none
  | some (Sum.inl i) => rename some (ξ i)
  | some (Sum.inr (Sum.inl i)) => rename some (ξ i) + X none
  | some (Sum.inr (Sum.inr i)) => rename some (ξ i) + C 1

def logDerivativeVector {ι : Type} [Fintype ι] {s : ℕ} (y : ι → ℚ) (v : Fin s → ι → ℚ)
    (P : MvPolynomial ι ℤ) :
    Fin s → ℚ := fun a => segmentPoint y (v a) P / aeval y P

def halfUnitBin (K : ℕ) (t : ℚ) : Fin (2 * K + 1) :=
  ⟨min (Int.toNat (⌊(2 : ℚ) * t⌋ + K)) (2 * K),
      lt_of_le_of_lt (min_le_right _ _) (Nat.lt_succ_self _)⟩

theorem directional_derivative_add {σ : Type} [Fintype σ] (e v : σ → ℚ) (p q : MvPolynomial σ ℤ) :
    segmentPoint e v (p + q) = segmentPoint e v p + segmentPoint e v q := by
  simp [segmentPoint, mul_add, Finset.sum_add_distrib]

theorem segment_point_sub {σ : Type} [Fintype σ] (e v w : σ → ℚ) (f : MvPolynomial σ ℤ) :
    segmentPoint e (v - w) f = segmentPoint e v f - segmentPoint e w f := by
  simp [segmentPoint, sub_mul, Finset.sum_sub_distrib]

theorem directional_derivative_const {σ : Type} [Fintype σ] (e v : σ → ℚ) (c : ℤ) : segmentPoint e v (C c) = 0 := by
  simp [segmentPoint]

theorem directional_derivative_var2 {σ : Type} [Fintype σ] (e v : σ → ℚ) (j : σ) : segmentPoint e v (X j) = v j := by
  unfold segmentPoint
  rw [Finset.sum_eq_single j (fun i _ hi => by rw [pderiv_X_of_ne (Ne.symm hi)]; simp) (by simp)]
  simp [pderiv_X_self]

theorem dot_log_derivative_vector {ι : Type} [Fintype ι] {s : ℕ} (y : ι → ℚ) (v : Fin s → ι → ℚ)
    (z : Fin s → ℚ)
    (P : MvPolynomial ι ℤ) : z ⬝ᵥ logDerivativeVector y v P = segmentPoint y (∑ a, z a • v a) P / aeval y P := by
  rw [CountingFieldsBounds2.DirectionalDerivativeFloorCells.segment_point_sum_smul, Finset.sum_div]
  simp only [dotProduct, logDerivativeVector, mul_div_assoc]

variable {ι Φ : Type} [Fintype ι]

omit [Fintype ι] in
theorem aeval_extend_rename_some (u : ℚ) (y : ι → ℚ) (f : MvPolynomial ι ℤ) :
    aeval (extendPoint u y) (rename some f) = aeval y f := by
  rw [aeval_rename]; rfl

theorem directional_derivative_rename_some (u : ℚ) (y : ι → ℚ) (w : Option ι → ℚ) (f : MvPolynomial ι ℤ) :
    segmentPoint (extendPoint u y) w (rename some f) = segmentPoint y (w ∘ some) f :=
  CountingFieldsBounds2.DirectionalDerivativeFloorCells.segment_point_rename_of_injective (Option.some_injective ι) _ _ _

omit [Fintype ι] in
theorem aeval_shifted_new_var (u : ℚ) (y : ι → ℚ) (ξ : Φ → MvPolynomial ι ℤ) :
    aeval (extendPoint u y) (shiftedFamily ξ none) = u := by
  simp [shiftedFamily, extendPoint]

omit [Fintype ι] in
theorem aeval_shifted_original (u : ℚ) (y : ι → ℚ) (ξ : Φ → MvPolynomial ι ℤ) (i : Φ) :
    aeval (extendPoint u y) (shiftedFamily ξ (some (Sum.inl i))) = aeval y (ξ i) :=
  aeval_extend_rename_some u y (ξ i)

omit [Fintype ι] in
theorem aeval_shifted_add_var (u : ℚ) (y : ι → ℚ) (ξ : Φ → MvPolynomial ι ℤ) (i : Φ) :
    aeval (extendPoint u y) (shiftedFamily ξ (some (Sum.inr (Sum.inl i)))) = aeval y (ξ i) + u := by
  show aeval (extendPoint u y) (rename some (ξ i) + X none) = _
  rw [map_add, aeval_extend_rename_some, aeval_X]; rfl

omit [Fintype ι] in
theorem aeval_shifted_add_one (u : ℚ) (y : ι → ℚ) (ξ : Φ → MvPolynomial ι ℤ) (i : Φ) :
    aeval (extendPoint u y) (shiftedFamily ξ (some (Sum.inr (Sum.inr i)))) = aeval y (ξ i) + 1 := by
  show aeval (extendPoint u y) (rename some (ξ i) + C 1) = _
  rw [map_add, aeval_extend_rename_some, aeval_C, map_one]

theorem directional_derivative_new_var (u : ℚ) (y : ι → ℚ) (ξ : Φ → MvPolynomial ι ℤ) (w : Option ι → ℚ) :
    segmentPoint (extendPoint u y) w (shiftedFamily ξ none) = w none :=
  directional_derivative_var2 _ _ _

theorem directional_derivative_original (u : ℚ) (y : ι → ℚ) (ξ : Φ → MvPolynomial ι ℤ) (w : Option ι → ℚ)
    (i : Φ) :
    segmentPoint (extendPoint u y) w (shiftedFamily ξ (some (Sum.inl i))) = segmentPoint y (w ∘ some) (ξ i) :=
  directional_derivative_rename_some u y w (ξ i)

theorem directional_derivative_add_var (u : ℚ) (y : ι → ℚ) (ξ : Φ → MvPolynomial ι ℤ)
    (w : Option ι → ℚ) (i : Φ) :
    segmentPoint (extendPoint u y) w (shiftedFamily ξ (some (Sum.inr (Sum.inl i)))) =
        segmentPoint y (w ∘ some) (ξ i) + w none := by
  show segmentPoint (extendPoint u y) w (rename some (ξ i) + X none) = _
  rw [directional_derivative_add, directional_derivative_rename_some, directional_derivative_var2]

theorem directional_derivative_add_one (u : ℚ) (y : ι → ℚ) (ξ : Φ → MvPolynomial ι ℤ)
    (w : Option ι → ℚ) (i : Φ) :
    segmentPoint (extendPoint u y) w (shiftedFamily ξ (some (Sum.inr (Sum.inr i)))) =
        segmentPoint y (w ∘ some) (ξ i) := by
  show segmentPoint (extendPoint u y) w (rename some (ξ i) + C 1) = _
  rw [directional_derivative_add, directional_derivative_rename_some, directional_derivative_const, add_zero]

theorem logHeight_two_pow (n : ℕ) : logHeight₁ ((2 : ℚ) ^ n) = n * Real.log 2 := by
  rw [logHeight₁_pow]
  congr 1
  simpa using Rat.logHeight₁_natCast 2

theorem eq_zero_of_padic_le_one_abs_lt_one {x : ℚ} (h : ∀ q : ℕ, q.Prime → padicNorm q x ≤ 1)
    (hx : |x| < 1) :
    x = 0 := by
  have hden : x.den = 1 := by
    by_contra hd
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hd
    haveI := Fact.mk hp
    have hnum : ¬ (p : ℤ) ∣ x.num := by
      intro hn
      have h2 := Nat.dvd_gcd (Int.natCast_dvd.1 hn) hpd
      rw [x.reduced.gcd_eq_one] at h2
      exact hp.not_dvd_one h2
    have hn1 : padicNorm p (x.num : ℚ) = 1 := (padicNorm.int_eq_one_iff _).2 hnum
    have hDenNormLtOne : padicNorm p (x.den : ℚ) < 1 := (padicNorm.nat_lt_one_iff _).2 hpd
    have hDenNormPos : 0 < padicNorm p (x.den : ℚ) := by
      rcases (padicNorm.nonneg (p := p) (x.den : ℚ)).lt_or_eq with h' | h'
      · exact h'
      · exact absurd (padicNorm.zero_of_padicNorm_eq_zero h'.symm) (by exact_mod_cast x.den_nz)
    have h3 := h p hp
    rw [← Rat.num_div_den x, padicNorm.div, hn1, div_le_one hDenNormPos] at h3
    linarith
  obtain ⟨z, rfl⟩ : ∃ z : ℤ, x = z := ⟨x.num, (Rat.coe_int_num_of_den_eq_one hden).symm⟩
  have h3 : |z| < 1 := by exact_mod_cast hx
  have h4 : z = 0 := by rw [abs_lt] at h3; omega
  simp [h4]

theorem padic_norm_two_mul_le_one {M n q : ℕ} (hq : q.Prime) {x z : ℚ} (hz : z = 2 ^ n)
    (h : padicNorm q x ≤ ((if q ∣ M ∨ padicNorm q z = 1 then 1 else q : ℕ) : ℚ)) :
        padicNorm q (2 * x) ≤ 1 := by
  haveI := Fact.mk hq
  subst hz
  rw [padicNorm.mul]
  by_cases h2 : q = 2
  · subst h2
    have hTwoAdicNormTwo : padicNorm 2 (2 : ℚ) = 2⁻¹ := by
      have := padicNorm.padicNorm_p_of_prime (p := 2)
      exact_mod_cast this
    have hle : padicNorm 2 x ≤ 2 := h.trans (by split_ifs <;> norm_num)
    rw [hTwoAdicNormTwo]
    linarith
  · have hnd : ¬ q ∣ 2 ^ n := fun hd => h2
        ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 (hq.dvd_of_dvd_pow hd))
    have hu : padicNorm q ((2 : ℚ) ^ n) = 1 := by
      have := (padicNorm.nat_eq_one_iff (p := q) (2 ^ n)).2 hnd
      exact_mod_cast this
    have h2' : padicNorm q (2 : ℚ) = 1 := by
      have := (padicNorm.nat_eq_one_iff (p := q) 2).2
        (fun hd => h2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 hd))
      exact_mod_cast this
    rw [if_pos (Or.inr hu), Nat.cast_one] at h
    rw [h2', one_mul]
    exact h

end ControlledColorPairReduction

open ArithmeticCore ArithmeticCore.V ArithmeticCore.V.ArithmeticRigidity MvPolynomial Height ArithmeticCore.V.Vojta
open Fintype (card)

open ControlledColorPairReduction in
theorem shifted_family_bound_of_components : ControlledColorPairReduction := by
  intro _ hSumHeight hPAux A m k M ρ C ι Φ _ _ y ξ t J coloring hA hk hM hξ hy hBound hRhoLe hCount
  classical
  have hJ1 : (1 : ℝ) ≤ J := le_trans (Nat.one_le_cast.2 (Nat.one_le_pow _ _ (by omega))) hBound
  set n : ℕ := ⌈J⌉₊ with hn
  have hJLeN : J ≤ n := Nat.le_ceil J
  have hn1 : (n : ℝ) < J + 1 := Nat.ceil_lt_add_one (by linarith)
  have hLogTwoLower := Real.log_two_gt_d9
  have hLogTwoUpper := Real.log_two_lt_d9
  have hExpHalfJLtTwoPowN : Real.exp (J / 2) < (2 : ℝ) ^ n := by
    have h2 : (2 : ℝ) ^ n = Real.exp (n * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [h2, Real.exp_lt_exp]
    nlinarith [mul_le_mul_of_nonneg_right hJLeN (le_of_lt (lt_trans (by norm_num) hLogTwoLower))]
  have hOneLeTwoPowA : 1 ≤ 2 ^ A := Nat.one_le_two_pow
  have hTwoPowALe : 2 ^ A ≤ 2 ^ (3 * A + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hAn : 2 ^ A + 1 ≤ 2 ^ (3 * A + 2) := by
    calc 2 ^ A + 1 ≤ 2 ^ A + 2 ^ A := Nat.add_le_add_left hOneLeTwoPowA _
      _ = 2 ^ (A + 1) := by ring
      _ ≤ 2 ^ (3 * A + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hcard : card (Option ι) + card (Option (Φ ⊕ Φ ⊕ Φ)) ≤ 3 * A + 2 := by
    simp only [Fintype.card_option, Fintype.card_sum]; omega
  have hsym : ∀ o, Bounded2 (2 ^ (3 * A + 2)) (shiftedFamily ξ o) := by
    have hX : Bounded2 (2 ^ A) (X none : MvPolynomial (Option ι) ℤ) :=
      DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_mono5 hOneLeTwoPowA
          (DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_variable _)
    have hC : Bounded2 (2 ^ A) (MvPolynomial.C 1 : MvPolynomial (Option ι) ℤ) :=
      DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_const_of_nat_abs_le
          (by rw [Int.natAbs_one]; exact Nat.one_le_two_pow)
    rintro (_ | i | i | i)
    · exact DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_mono5 Nat.one_le_two_pow
        (DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_variable _)
    · exact DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_mono5 hTwoPowALe
        (DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_rename (hξ i) _)
    · exact DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_mono5 hAn
          (DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_add2 (DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_rename
              (hξ i) _) hX)
    · exact DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_mono5 hAn
          (DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_add2 (DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_rename
              (hξ i) _) hC)
  have hFourLeTwoPow : (4 : ℝ) ≤ 2 ^ (3 * A + 2) := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (3 * A + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hPowTwoLe : (2 : ℝ) ^ A ≤ 2 ^ (3 * A + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hScaledHeightLe : ∀ l, logHeight₁ (extendPoint (2 ^ n) y l) ≤ 2 ^ (3 * A + 2) * J := by
    rintro (_ | l)
    · show logHeight₁ ((2 : ℚ) ^ n) ≤ _
      rw [logHeight_two_pow]
      nlinarith [mul_le_mul_of_nonneg_left hLogTwoUpper.le (Nat.cast_nonneg n : (0 : ℝ) ≤ n),
        mul_le_mul_of_nonneg_right hFourLeTwoPow (by linarith : (0 : ℝ) ≤ J)]
    · exact (hy l).trans (mul_le_mul_of_nonneg_right hPowTwoLe (by linarith))
  rcases hPAux (3 * A + 2) m k (Option ι) (Option (Φ ⊕ Φ ⊕ Φ)) (extendPoint (2 ^ n) y)
      (shiftedFamily ξ)
      (t.trans Function.Embedding.some) J hcard hk hsym hScaledHeightLe hBound with hLeft6 | ⟨s, v, hkLeS, hli, hfr⟩
  · exact Or.inl hLeft6
  right
  have hsA : s ≤ A + 1 := by
    have := hli.fintype_card_le_finrank
    simp only [Fintype.card_fin, Module.finrank_fintype_fun_eq_card, Fintype.card_option] at this
    omega
  have hRhoPowKPos : (0 : ℝ) < (ρ : ℝ) ^ k := lt_of_le_of_lt (by positivity) hCount
  have hOneLeRho : 1 ≤ ρ := by
    rcases Nat.eq_zero_or_pos ρ with h0 | h0
    · rw [h0, Nat.cast_zero, zero_pow hk.ne'] at hRhoPowKPos
      exact absurd hRhoPowKPos (lt_irrefl 0)
    · exact h0
  set R : ℕ := (A + 1) * ρ with hR
  have hFourRLtTwoPowN : (4 * (R : ℚ)) < 2 ^ n := by
    have h : 4 * (R : ℝ) < (2 : ℝ) ^ n := by
      have : (R : ℝ) = (A + 1) * ρ := by rw [hR]; push_cast; ring
      rw [this]
      linarith [hRhoLe, hExpHalfJLtTwoPowN]
    exact_mod_cast h
  set N : ℕ := 2 * (2 * R) + 1 with hN
  let bucket : (Fin s → ℚ) → Fin (C * N) := fun x =>
    finProdFinEquiv (coloring (fun l => (∑ a, x a • v a) (some l)),
      halfUnitBin (2 * R) (x ⬝ᵥ logDerivativeVector (extendPoint (2 ^ n) y) v (shiftedFamily ξ none)))
  have hCountLtRhoPowS : ((C * N : ℕ) : ℝ) * M * Real.exp (2 * J) < (ρ : ℝ) ^ s := by
    have hRhoPowKLePowS : (ρ : ℝ) ^ k ≤ (ρ : ℝ) ^ s := pow_le_pow_right₀ (by exact_mod_cast hOneLeRho) hkLeS
    have : ((C * N : ℕ) : ℝ) = C * (4 * ((A + 1) * ρ) + 1) := by rw [hN, hR]; push_cast; ring
    rw [this]
    linarith
  obtain ⟨x, x', hXNeXPrime, hcol, hPairBound, hLogLt⟩ :=
      hSumHeight s {o // aeval (extendPoint (2 ^ n) y) (shiftedFamily ξ o) ≠ 0}
      (fun o => aeval (extendPoint (2 ^ n) y) (shiftedFamily ξ o.1))
      (fun o => logDerivativeVector (extendPoint (2 ^ n) y) v (shiftedFamily ξ o.1)) (2 * J) M ρ
      (C * N) bucket (fun o => o.2) hM hfr hCountLtRhoPowS
  set X₁ : Option ι → ℚ := ∑ a, x a • v a with hX₁
  set X₂ : Option ι → ℚ := ∑ a, x' a • v a with hX₂
  set W : Option ι → ℚ := ∑ a, (x - x') a • v a with hW
  have hWEqSub : W = X₁ - X₂ := by
    simp only [hW, hX₁, hX₂, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
  have hWNeZero : W ≠ 0 := by
    intro h0
    have := Fintype.linearIndependent_iff.1 hli (x - x') h0
    exact hXNeXPrime (sub_eq_zero.1 (funext fun a => by simpa using this a))
  have hColorEq : coloring (fun l => X₁ (some l)) = coloring (fun l => X₂ (some l)) ∧
      halfUnitBin (2 * R) (x ⬝ᵥ logDerivativeVector (extendPoint (2 ^ n) y) v (shiftedFamily ξ none)) =
        halfUnitBin (2 * R) (x' ⬝ᵥ logDerivativeVector (extendPoint (2 ^ n) y) v (shiftedFamily ξ none)) :=
    Prod.mk.inj (finProdFinEquiv.injective hcol)
  have hSubDotEq : ∀ P, (x - x') ⬝ᵥ logDerivativeVector (extendPoint (2 ^ n) y) v P =
      segmentPoint (extendPoint (2 ^ n) y) W P / aeval (extendPoint (2 ^ n) y) P :=
    fun P => dot_log_derivative_vector _ _ (x - x') P
  have hSMulRhoLeR : (s : ℚ) * ρ ≤ (R : ℚ) := by
    rw [hR]; push_cast; gcongr; exact_mod_cast hsA
  have hbd' : ∀ o, aeval (extendPoint (2 ^ n) y) (shiftedFamily ξ o) ≠ 0 →
      |x ⬝ᵥ logDerivativeVector (extendPoint (2 ^ n) y) v (shiftedFamily ξ o)| ≤ R ∧
      |x' ⬝ᵥ logDerivativeVector (extendPoint (2 ^ n) y) v (shiftedFamily ξ o)| ≤ R := by
    intro o ho
    have h := hPairBound ⟨o, ho⟩
    exact ⟨h.1.trans hSMulRhoLeR, h.2.trans hSMulRhoLeR⟩
  have hEvalNeZero2 : ∀ o, aeval (extendPoint (2 ^ n) y) (shiftedFamily ξ o) ≠ 0 →
      |segmentPoint (extendPoint (2 ^ n) y) X₁ (shiftedFamily ξ o)| ≤
          R * |aeval (extendPoint (2 ^ n) y) (shiftedFamily ξ o)| ∧
      |segmentPoint (extendPoint (2 ^ n) y) X₂ (shiftedFamily ξ o)| ≤
          R * |aeval (extendPoint (2 ^ n) y) (shiftedFamily ξ o)| := by
    intro o ho
    have h := hbd' o ho
    rw [dot_log_derivative_vector, dot_log_derivative_vector, abs_div, abs_div,
      div_le_iff₀ (abs_pos.2 ho), div_le_iff₀ (abs_pos.2 ho)] at h
    exact h
  have hPrimeEval : ∀ o, aeval (extendPoint (2 ^ n) y) (shiftedFamily ξ o) ≠ 0 → ∀ q : ℕ, q.Prime →
      padicNorm q ((x - x') ⬝ᵥ logDerivativeVector (extendPoint (2 ^ n) y) v (shiftedFamily ξ o)) ≤
        ((if q ∣ M ∨ padicNorm q (aeval (extendPoint (2 ^ n) y) (shiftedFamily ξ o)) =
            1 then 1 else q : ℕ) : ℚ) :=
    fun o ho q hq => hLogLt ⟨o, ho⟩ q hq
  have hTwoPowEval : ∀ o, aeval (extendPoint (2 ^ n) y) (shiftedFamily ξ o) = 2 ^ n →
      |2 * ((x - x') ⬝ᵥ logDerivativeVector (extendPoint (2 ^ n) y) v (shiftedFamily ξ o))| < 1 →
      (x - x') ⬝ᵥ logDerivativeVector (extendPoint (2 ^ n) y) v (shiftedFamily ξ o) = 0 := by
    intro o hWitness hEvalCond
    have ho : aeval (extendPoint (2 ^ n) y) (shiftedFamily ξ o) ≠ 0 := by rw [hWitness]; positivity
    have := eq_zero_of_padic_le_one_abs_lt_one (fun q hq =>
        padic_norm_two_mul_le_one hq hWitness (hPrimeEval o ho q hq)) hEvalCond
    linarith
  have hWNoneZero : W none = 0 := by
    have hEvalNoneNeZero : aeval (extendPoint (2 ^ n) y) (shiftedFamily ξ none) ≠ 0 := by
      rw [aeval_shifted_new_var]; positivity
    have hb := hbd' none hEvalNoneNeZero
    have hTwoBound := CountingFieldsBounds2.DirectionalDerivativeFloorCells.abs_sub_lt_inv_of_same_floor_cell (c := 2) (B := (R : ℚ))
      (K := 2 * R) (by norm_num) (le_of_eq (by push_cast; ring)) hb.1 hb.2
      (congrArg Fin.val hColorEq.2)
    have h0 := hTwoPowEval none (aeval_shifted_new_var _ y ξ) (by
      rw [sub_dotProduct, abs_mul, abs_two]
      linarith)
    rw [hSubDotEq, directional_derivative_new_var, aeval_shifted_new_var] at h0
    exact (div_eq_zero_iff.1 h0).resolve_right (by positivity)
  have hDiffEq : W ∘ some = X₁ ∘ some - X₂ ∘ some := by rw [hWEqSub]; rfl
  have hD : ∀ i, aeval y (ξ i) = 0 → segmentPoint y (W ∘ some) (ξ i) = 0 := by
    intro i h0
    have hv1 : aeval (extendPoint (2 ^ n) y)
        (shiftedFamily ξ (some (Sum.inr (Sum.inr i)))) = 1 := by
      rw [aeval_shifted_add_one, h0, zero_add]
    have hb := hEvalNeZero2 _ (by rw [hv1]; exact one_ne_zero)
    rw [hv1, directional_derivative_add_one, directional_derivative_add_one, abs_one, mul_one] at hb
    have hAbsEvalLeTwoR : |segmentPoint y (W ∘ some) (ξ i)| ≤ 2 * R := by
      rw [hDiffEq, segment_point_sub]
      have h1 := abs_le.1 hb.1
      have h2 := abs_le.1 hb.2
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have hvu : aeval (extendPoint (2 ^ n) y) (shiftedFamily ξ (some (Sum.inr (Sum.inl i)))) =
        2 ^ n := by
      rw [aeval_shifted_add_var, h0, zero_add]
    have hz := hTwoPowEval _ hvu (by
      rw [hSubDotEq, hvu, directional_derivative_add_var, hWNoneZero, add_zero, abs_mul, abs_two, abs_div,
        abs_of_pos (by positivity : (0 : ℚ) < 2 ^ n)]
      rw [show 2 * (|segmentPoint y (W ∘ some) (ξ i)| / 2 ^ n) =
          2 * |segmentPoint y (W ∘ some) (ξ i)| / 2 ^ n by ring,
        div_lt_one (by positivity)]
      linarith)
    rw [hSubDotEq, hvu, directional_derivative_add_var, hWNoneZero, add_zero] at hz
    exact (div_eq_zero_iff.1 hz).resolve_right (by positivity)
  have hsome : (fun l => X₁ (some l)) - (fun l => X₂ (some l)) = W ∘ some := by rw [hWEqSub]; rfl
  refine ⟨fun l => X₁ (some l), fun l => X₂ (some l), ?_, hColorEq.1, fun i => ⟨?_, fun hi => ?_⟩⟩
  · intro h
    apply hWNeZero
    funext o
    rcases o with _ | l
    · exact hWNoneZero
    · have hl := congrFun h l
      show W (some l) = 0
      rw [hWEqSub, Pi.sub_apply]
      exact sub_eq_zero.2 hl
  · intro q hq
    rw [hsome]
    by_cases h0 : aeval y (ξ i) = 0
    · rw [hD i h0, h0]
      simp
    · haveI := Fact.mk hq
      have hWitness := aeval_shifted_original (2 ^ n) y ξ i
      have h := hPrimeEval (some (Sum.inl i)) (by rw [hWitness]; exact h0) q hq
      rw [hSubDotEq, hWitness, directional_derivative_original] at h
      rw [show segmentPoint y (W ∘ some) (ξ i) =
          aeval y (ξ i) * (segmentPoint y (W ∘ some) (ξ i) / aeval y (ξ i)) by
        field_simp, padicNorm.mul]
      exact mul_le_mul_of_nonneg_left h (padicNorm.nonneg _)
  · have hWitness := aeval_shifted_original (2 ^ n) y ξ i
    have hb := hEvalNeZero2 (some (Sum.inl i)) (by rw [hWitness]; exact hi)
    rw [hWitness, directional_derivative_original, directional_derivative_original] at hb
    exact hb

end ArithBounds.CountingFieldsBounds2.TowerConstants2

end
