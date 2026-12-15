/- Reading edition
Uses four alternative valuation inequalities and the differentiated curve equation to
express the designated differential as a valuation ring multiple of a logarithmic
differential.
-/

import P.AbelianHeights.E.ExplicitFamilyHeightIngredients

noncomputable section

namespace ArithmeticCore.AbelianHeights2.ArtinSchreier

open CategoryTheory AlgebraicGeometry CartesianMonoidalCategory NumberField IsDedekindDomain MeasureTheory Module
open WeierstrassCurve KaehlerDifferential
open scoped ENNReal NNReal

namespace curve_log_differential_representation

variable {F : Type} [Field F]

def Good (O : ValuationSubring F) (u c : F) : Prop := u ≠ 0 ∧ c ≠ 0 ∧ u * c⁻¹ ∈ O

theorem fail {O : ValuationSubring F} {u c : F} (hu : u ≠ 0) (h : ¬ Good O u c) :
    ∃ p : O, p ∈ IsLocalRing.maximalIdeal O ∧ c = u * p := by
  by_cases hc : c = 0
  · exact ⟨0, Ideal.zero_mem _, by simp [hc]⟩
  have hn : u * c⁻¹ ∉ O := fun h' => h ⟨hu, hc, h'⟩
  have hm : (u * c⁻¹)⁻¹ ∈ O.nonunits := O.inv_mem_nonunits_iff.mpr (Or.inr hn)
  obtain ⟨ha, hmax⟩ := O.mem_nonunits_iff_exists_mem_maximalIdeal.mp hm
  refine ⟨_, hmax, ?_⟩
  show c = u * (u * c⁻¹)⁻¹
  field_simp

theorem coe_valuation_subring_ofNat (O : ValuationSubring F) (n : ℕ) [n.AtLeastTwo] :
    ((no_index (OfNat.ofNat n : O)) : F) = OfNat.ofNat n :=
  rfl

theorem one_not_mem_maximal_ideal {O : ValuationSubring F} : (1 : O) ∉ IsLocalRing.maximalIdeal O :=
  fun h => (mem_nonunits_iff.mp ((IsLocalRing.mem_maximalIdeal _).mp h)) isUnit_one

theorem curve_valuation_ratio_cases (O : ValuationSubring F) (t : ℕ) (x y : F)
    (hc : y ^ 2 + x * y = x ^ 3 + 4 * t * x ^ 2 + t * x) (hη : 2 * y + x ≠ 0) :
    Good O x (2 * y + x) ∨ Good O y (3 * x ^ 2 + 8 * t * x + t - y) ∨
      Good O (2 * y + x) (2 * (3 * x ^ 2 + 8 * t * x + t - y) + (2 * y + x)) ∨
      Good O (3 * x ^ 2 + 8 * t * x + t - y)
        ((6 * x + 8 * t) * (2 * y + x) - (3 * x ^ 2 + 8 * t * x + t - y)) := by
  by_contra hno
  simp only [not_or] at hno
  obtain ⟨n1, hFirstBound4, sampleDegrees, hPeriod2⟩ := hno
  have hOneNotMem : (1 : O) ∉ IsLocalRing.maximalIdeal O := one_not_mem_maximal_ideal
  have hx0 : x ≠ 0 := by
    rintro rfl
    apply hη
    have h2 : y ^ 2 = 0 := by linear_combination hc
    have : y = 0 := pow_eq_zero_iff two_ne_zero |>.mp h2
    simp [this]
  obtain ⟨p1, hp1, e1⟩ := fail hx0 n1
  by_cases hXIntegral : x ∈ O
  · have hY5 : y ∈ O := by
      by_contra hY5
      have hr : y⁻¹ ∈ O.nonunits := O.inv_mem_nonunits_iff.mpr (Or.inr hY5)
      obtain ⟨hIntegral15, hrm⟩ := O.mem_nonunits_iff_exists_mem_maximalIdeal.mp hr
      have hy0 : y ≠ 0 := by rintro rfl; exact hY5 O.zero_mem
      have hyr : y * y⁻¹ = 1 := mul_inv_cancel₀ hy0
      have e : (1 : O) = ⟨y⁻¹, hIntegral15⟩ * (-⟨x, hXIntegral⟩ + (⟨x, hXIntegral⟩ ^ 3 + 4 * t * ⟨x, hXIntegral⟩ ^ 2
          + t * ⟨x, hXIntegral⟩) * ⟨y⁻¹, hIntegral15⟩) := by
        apply Subtype.ext
        push_cast [coe_valuation_subring_ofNat]
        linear_combination (y⁻¹ ^ 2) * hc - (y * y⁻¹ + 1 + x * y⁻¹) * hyr
      exact hOneNotMem (by rw [e]; exact Ideal.mul_mem_right _ _ hrm)
    have hy0 : y ≠ 0 := by
      rintro rfl
      have h1 : (p1 : F) = 1 := by
        have : x * 1 = x * p1 := by linear_combination e1
        exact (mul_left_cancel₀ hx0 this).symm
      exact hOneNotMem (by rw [show (1 : O) = p1 from Subtype.ext (by simp [h1])]; exact hp1)
    obtain ⟨p2, hp2, e2⟩ := fail hy0 hFirstBound4
    have hXiNeZero : 3 * x ^ 2 + 8 * t * x + t - y ≠ 0 := by
      intro h0
      exact sampleDegrees ⟨hη, by rw [h0]; simpa using hη, by rw [h0]; simp [hη]⟩
    obtain ⟨hStep16, hp3, e3⟩ := fail hη sampleDegrees
    obtain ⟨hSucc, hFourBound, hEstimate12⟩ := fail hXiNeZero hPeriod2
    have hD : (12 * x + 16 * t + 1 : F) = hStep16 - hSucc + hStep16 * hSucc := by
      have h0 : (2 * y + x) * (12 * x + 16 * t + 1 - hStep16 + hSucc - hStep16 * hSucc) = 0 := by
        linear_combination (1 + (hSucc : F)) * e3 + 2 * hEstimate12
      have := (mul_eq_zero.mp h0).resolve_left hη
      linear_combination this
    set m := IsLocalRing.maximalIdeal O with hm
    have hUpperBound2 : (12 * (⟨x, hXIntegral⟩ : O) + 16 * t + 1) ∈ m := by
      have : (12 * (⟨x, hXIntegral⟩ : O) + 16 * t + 1) = hStep16 - hSucc + hStep16 * hSucc :=
        Subtype.ext (by push_cast [coe_valuation_subring_ofNat]; exact hD)
      rw [this]
      exact m.add_mem (m.sub_mem hp3 hFourBound) (m.mul_mem_left _ hFourBound)
    have hgm : (6 * (⟨x, hXIntegral⟩ : O) ^ 2 + 16 * t * ⟨x, hXIntegral⟩ + ⟨x, hXIntegral⟩ + 2 * t) ∈ m := by
      have : (6 * (⟨x, hXIntegral⟩ : O) ^ 2 + 16 * t * ⟨x, hXIntegral⟩ + ⟨x, hXIntegral⟩ + 2 * t)
          = 2 * ((⟨y, hY5⟩ : O) * p2) + ⟨x, hXIntegral⟩ * p1 :=
        Subtype.ext (by push_cast [coe_valuation_subring_ofNat]; linear_combination 2 * e2 + e1)
      rw [this]
      exact m.add_mem (m.mul_mem_left _ (m.mul_mem_left _ hp2)) (m.mul_mem_left _ hp1)
    have hProdBound : (⟨x, hXIntegral⟩ : O) * (4 * ⟨x, hXIntegral⟩ + 1) * (⟨x, hXIntegral⟩ + 4 * t) ∈ m := by
      have : (⟨x, hXIntegral⟩ : O) * (4 * ⟨x, hXIntegral⟩ + 1) * (⟨x, hXIntegral⟩ + 4 * t)
          = ((⟨x, hXIntegral⟩ : O) * p1) * ((⟨x, hXIntegral⟩ : O) * p1) :=
        Subtype.ext (by
          push_cast [coe_valuation_subring_ofNat]
          linear_combination -4 * hc + (2 * y + x + x * p1) * e1)
      rw [this]
      exact m.mul_mem_right _ (m.mul_mem_left _ hp1)
    have hpr : m.IsPrime := (IsLocalRing.maximalIdeal.isMaximal O).isPrime
    generalize (⟨x, hXIntegral⟩ : O) = X at hUpperBound2 hgm hProdBound
    generalize ((t : ℕ) : O) = T at hUpperBound2 hgm hProdBound
    rcases hpr.mem_or_mem hProdBound with h | h
    · rcases hpr.mem_or_mem h with h | h
      · apply hOneNotMem
        rw [show (1 : O) = (12 * X + 16 * T + 1) - 8 * (6 * X ^ 2 + 16 * T * X + X + 2 * T)
            + X * (48 * X + 128 * T - 4) by ring]
        exact m.add_mem (m.sub_mem hUpperBound2 (m.mul_mem_left _ hgm)) (m.mul_mem_right _ h)
      · apply hOneNotMem
        rw [show (1 : O) = (4 * X + 1) + 2 * X * (16 * (6 * X ^ 2 + 16 * T * X + X + 2 * T)
            - (4 * X + 1) * (6 * (4 * X + 1) + 64 * T - 8) + 2 * (12 * X + 16 * T + 1)
            - 6 * (4 * X + 1)) by ring]
        exact m.add_mem h (m.mul_mem_left _ (m.sub_mem (m.add_mem (m.sub_mem
          (m.mul_mem_left _ hgm) (m.mul_mem_right _ h)) (m.mul_mem_left _ hUpperBound2))
          (m.mul_mem_left _ h)))
    · apply hOneNotMem
      rw [show (1 : O) = ((12 * X + 16 * T + 1) - 12 * (X + 4 * T))
          * ((12 * X + 16 * T + 1) - 12 * (X + 4 * T))
          - 32 * ((6 * X ^ 2 + 16 * T * X + X + 2 * T)
            - (X + 4 * T) * (6 * (X + 4 * T) - 32 * T + 1)) by ring]
      exact m.sub_mem (m.mul_mem_right _ (m.sub_mem hUpperBound2 (m.mul_mem_left _ h)))
        (m.mul_mem_left _ (m.sub_mem hgm (m.mul_mem_right _ h)))
  · have hs : x⁻¹ ∈ O.nonunits := O.inv_mem_nonunits_iff.mpr (Or.inr hXIntegral)
    obtain ⟨hsMem, hOff2⟩ := O.mem_nonunits_iff_exists_mem_maximalIdeal.mp hs
    have hxs : x * x⁻¹ = 1 := mul_inv_cancel₀ hx0
    have hy0 : y ≠ 0 := by
      rintro rfl
      have hc0 : (0 : F) = x ^ 3 + 4 * t * x ^ 2 + t * x := by linear_combination hc
      have e : (1 : O) = ⟨x⁻¹, hsMem⟩ * (-4 * t - t * ⟨x⁻¹, hsMem⟩) := by
        apply Subtype.ext
        push_cast [coe_valuation_subring_ofNat]
        linear_combination (-(x⁻¹) ^ 3) * hc0 + (-4 * x⁻¹ ^ 2 * t * x - x⁻¹ ^ 2 * t
          - x⁻¹ ^ 2 * x ^ 2 - 4 * x⁻¹ * t - x⁻¹ * x - 1) * hxs
      exact hOneNotMem (by rw [e]; exact Ideal.mul_mem_right _ _ hOff2)
    obtain ⟨q, hq, e2⟩ := fail hy0 hFirstBound4
    have h1 : x ^ 2 * ((p1 : F) ^ 2 - 1) = 4 * x ^ 3 + 16 * t * x ^ 2 + 4 * t * x := by
      linear_combination (-(2 * y + x + x * p1)) * e1 + 4 * hc
    have h2 : 4 * x = (p1 : F) ^ 2 - 1 - 16 * t - 4 * t * x⁻¹ := by
      linear_combination (-(x⁻¹) ^ 2) * h1 + ((p1 : F) ^ 2 * x⁻¹ * x + p1 ^ 2
        - 16 * x⁻¹ * t * x - 4 * x⁻¹ * t - 4 * x⁻¹ * x ^ 2 - x⁻¹ * x - 16 * t - 4 * x - 1) * hxs
    have h3 : 6 * x + 16 * t + 2 * t * x⁻¹ = ((p1 : F) - 1) * (1 + q) := by
      linear_combination 2 * x⁻¹ * e2 + x⁻¹ * (1 + (q : F)) * e1
        + ((p1 : F) * q + p1 - q - 16 * t - 6 * x - 1) * hxs
    have h4 : (1 : F) = x⁻¹ * (-8 * t - 4 * t * ((p1 : F) ^ 2 - 1 - 16 * t - 4 * t * x⁻¹))
        + p1 * (3 * p1 - 2 - 2 * q) + q * 2 := by
      linear_combination (3 - 4 * t * x⁻¹) * h2 - 2 * h3 + 16 * t * hxs
    have e : (1 : O) = ⟨x⁻¹, hsMem⟩ * (-8 * t - 4 * t * (p1 ^ 2 - 1 - 16 * t - 4 * t * ⟨x⁻¹, hsMem⟩))
        + p1 * (3 * p1 - 2 - 2 * q) + q * 2 := by
      apply Subtype.ext
      push_cast [coe_valuation_subring_ofNat]
      linear_combination h4
    set m := IsLocalRing.maximalIdeal O
    exact hOneNotMem (by
      rw [e]
      exact m.add_mem (m.add_mem (m.mul_mem_right _ hOff2) (m.mul_mem_right _ hp1))
        (m.mul_mem_right _ hq))

theorem curve_differential_relation (K : Type) [Field K] [Algebra K F] (t : ℕ) (x y : F)
    (hc : y ^ 2 + x * y = x ^ 3 + 4 * t * x ^ 2 + t * x) :
    (2 * y + x) • D K F y = (3 * x ^ 2 + 8 * t * x + t - y) • D K F x := by
  have h := congrArg (D K F) hc
  have h4 : D K F (4 : F) = 0 := by simpa using (D K F).map_natCast 4
  simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow, Derivation.map_natCast, h4,
    smul_zero, add_zero] at h
  linear_combination (norm := module) h

theorem exists_log_differential_of_ratio (K : Type) [Field K] [Algebra K F] (O : ValuationSubring F) (u c : F)
    (ω : KaehlerDifferential K F) (hg : Good O u c) (hd : D K F u = c • ω) :
    ∃ a ∈ O, ∃ v : Fˣ, ω = a • (v : F)⁻¹ • D K F v := by
  obtain ⟨hu, hc, hO⟩ := hg
  refine ⟨u * c⁻¹, hO, Units.mk0 u hu, ?_⟩
  rw [Units.val_mk0, hd, smul_smul, smul_smul]
  rw [show u * c⁻¹ * u⁻¹ * c = 1 by field_simp, one_smul]

end curve_log_differential_representation

theorem curve_log_differential_representation : InvariantDifferentialLogForm := by
  intro K F _ _ _ O t x y hc
  unfold isOnFamilyCurve at hc
  by_cases hη : 2 * y + x = 0
  · exact ⟨0, O.zero_mem, 1, by simp [hη]⟩
  have h2 : D K F (2 : F) = 0 := by simpa using (D K F).map_natCast 2
  have h3 : D K F (3 : F) = 0 := by simpa using (D K F).map_natCast 3
  have hAuxBound : D K F (8 : F) = 0 := by simpa using (D K F).map_natCast 8
  set ω := (2 * y + x)⁻¹ • D K F x with hω
  have hdx : D K F x = (2 * y + x) • ω := by
    rw [hω, smul_smul, mul_inv_cancel₀ hη, one_smul]
  have hdy : D K F y = (3 * x ^ 2 + 8 * t * x + t - y) • ω := by
    have hr := ArithmeticCore.AbelianHeights2.ArtinSchreier.curve_log_differential_representation.curve_differential_relation K t x y hc
    calc D K F y = (2 * y + x)⁻¹ • ((2 * y + x) • D K F y) := by
          rw [smul_smul, inv_mul_cancel₀ hη, one_smul]
      _ = (3 * x ^ 2 + 8 * t * x + t - y) • ω := by
          rw [hr, hω, smul_smul, smul_smul, mul_comm]
  have hDiffAux6 : D K F (2 * y + x) = (2 * (3 * x ^ 2 + 8 * t * x + t - y) + (2 * y + x)) • ω := by
    simp only [map_add, Derivation.leibniz, h2, smul_zero, add_zero]
    rw [hdy, hdx]
    module
  have hbSize : D K F (3 * x ^ 2 + 8 * t * x + t - y)
      = ((6 * x + 8 * t) * (2 * y + x) - (3 * x ^ 2 + 8 * t * x + t - y)) • ω := by
    simp only [map_add, map_sub, Derivation.leibniz, Derivation.leibniz_pow,
      Derivation.map_natCast, h3, hAuxBound, smul_zero, add_zero]
    rw [hdy, hdx]
    module
  rcases ArithmeticCore.AbelianHeights2.ArtinSchreier.curve_log_differential_representation.curve_valuation_ratio_cases O t x y hc hη with h | h | h | h
  · exact ArithmeticCore.AbelianHeights2.ArtinSchreier.curve_log_differential_representation.exists_log_differential_of_ratio K O _ _ ω h hdx
  · exact ArithmeticCore.AbelianHeights2.ArtinSchreier.curve_log_differential_representation.exists_log_differential_of_ratio K O _ _ ω h hdy
  · exact ArithmeticCore.AbelianHeights2.ArtinSchreier.curve_log_differential_representation.exists_log_differential_of_ratio K O _ _ ω h hDiffAux6
  · exact ArithmeticCore.AbelianHeights2.ArtinSchreier.curve_log_differential_representation.exists_log_differential_of_ratio K O _ _ ω h hbSize

end ArithmeticCore.AbelianHeights2.ArtinSchreier
