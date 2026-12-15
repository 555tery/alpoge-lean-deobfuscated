/- Reading edition
Shows a curve with nonzero A, B and discriminant yields a positive coprime abc triple from
4A³/g and 27B²/g, normalised by sign so its sum is the largest term.
-/

module

public import P.Consequences.C.ConductorCountingArithmeticReductions

@[expose] public section

namespace ArithmeticResults.DiscriminantCounting

private theorem normalized_triple_props {u v : ℤ} (hu : u ≠ 0) (hWitness : 0 < v) (hw : u + v ≠ 0)
    (huv : IsCoprime u v) {p : ℕ × ℕ}
    (hp : p = if 0 < u then (u.natAbs, v.natAbs)
      else if 0 < u + v then ((u + v).natAbs, u.natAbs) else (v.natAbs, (u + v).natAbs)) :
    0 < p.1 ∧ 0 < p.2 ∧ p.1.Coprime p.2 ∧
      ((p.1 : ℤ) + p.2) = max (max |u| v) |u + v| ∧
      (p.1 : ℤ) * p.2 * (p.1 + p.2) = |u| * v * |u + v| := by
  obtain ⟨a, b, hab⟩ := huv
  split_ifs at hp with h₁ h₂ <;> subst hp
  · refine ⟨by omega, by omega, Int.isCoprime_iff_gcd_eq_one.mp ⟨a, b, hab⟩, ?_, ?_⟩ <;>
      simp only [Int.natCast_natAbs, abs_of_pos h₁, abs_of_pos hWitness,
        abs_of_pos (by omega : 0 < u + v)]
    omega
  · refine ⟨by omega, by omega,
      Int.isCoprime_iff_gcd_eq_one.mp ⟨b, a - b, by linear_combination hab⟩, ?_, ?_⟩ <;>
      simp only [Int.natCast_natAbs, abs_of_neg (by omega : u < 0), abs_of_pos h₂]
    · omega
    · ring
  · refine ⟨by omega, by omega,
      Int.isCoprime_iff_gcd_eq_one.mp ⟨b - a, a, by linear_combination hab⟩, ?_, ?_⟩ <;>
      simp only [Int.natCast_natAbs, abs_of_neg (by omega : u < 0), abs_of_pos hWitness,
        abs_of_neg (by omega : u + v < 0)]
    · omega
    · ring

theorem abc_triple_of_curve : NormalizedAbcPairIdentities := by
  intro A B hA hB hD
  have h4 : (4 * A ^ 3).natAbs = 4 * A.natAbs ^ 3 := by simp [Int.natAbs_mul, Int.natAbs_pow]
  have hPow27 : (27 * B ^ 2).natAbs = 27 * B.natAbs ^ 2 := by simp [Int.natAbs_mul, Int.natAbs_pow]
  have hg : 0 < discriminantTermGcd A B := Nat.gcd_pos_of_pos_left _ (by positivity)
  have hzSpec3 : (0 : ℤ) < discriminantTermGcd A B := by exact_mod_cast hg
  have hdBound : (discriminantTermGcd A B : ℤ) ∣ 4 * A ^ 3 := Int.natCast_dvd.mpr (h4 ▸ Nat.gcd_dvd_left _ _)
  have hBBound2 : (discriminantTermGcd A B : ℤ) ∣ 27 * B ^ 2 := Int.natCast_dvd.mpr (hPow27 ▸ Nat.gcd_dvd_right _ _)
  have hu : reducedCubicTerm A B * discriminantTermGcd A B = 4 * A ^ 3 := Int.ediv_mul_cancel hdBound
  have hWitness : reducedSquareTerm A B * discriminantTermGcd A B = 27 * B ^ 2 := Int.ediv_mul_cancel hBBound2
  have hw : (reducedCubicTerm A B + reducedSquareTerm A B) * discriminantTermGcd A B = discriminantForm A B := by
    rw [add_mul, hu, hWitness, discriminantForm]
  have hcop : IsCoprime (reducedCubicTerm A B) (reducedSquareTerm A B) := by
    rw [Int.isCoprime_iff_gcd_eq_one, reducedCubicTerm, reducedSquareTerm, Int.gcd_div hdBound hBBound2, Int.gcd, h4, hPow27,
      Int.natAbs_natCast]
    exact Nat.div_self hg
  have hTwoLe : 0 < B ^ 2 := lt_of_le_of_ne (sq_nonneg B) (pow_ne_zero 2 hB).symm
  have hvPos : 0 < reducedSquareTerm A B := by nlinarith
  have hu0 : reducedCubicTerm A B ≠ 0 := by
    rintro h
    rw [h, zero_mul] at hu
    exact hA (by simpa using hu.symm)
  have hw0 : reducedCubicTerm A B + reducedSquareTerm A B ≠ 0 := by
    rintro h
    rw [h, zero_mul] at hw
    exact hD hw.symm
  obtain ⟨ha, hb, hab, hsum, hProdBound⟩ := normalized_triple_props (p := normalizedAbcPair A B) hu0 hvPos hw0 hcop rfl
  have hDecomp7 : |reducedCubicTerm A B| * discriminantTermGcd A B = 4 * |A| ^ 3 := by
    rw [← abs_of_pos hzSpec3, ← abs_mul, hu, abs_mul, abs_pow]
    norm_num
  have ev : reducedSquareTerm A B * discriminantTermGcd A B = 27 * |B| ^ 2 := by rw [hWitness, sq_abs]
  have hEvalSingle : |reducedCubicTerm A B + reducedSquareTerm A B| * discriminantTermGcd A B = |discriminantForm A B| := by
    rw [← abs_of_pos hzSpec3, ← abs_mul, hw]
  refine ⟨ha, hb, hab, ?_, ?_⟩ <;> rw [← Nat.cast_inj (R := ℤ)] <;> push_cast
  · rw [hsum, max_mul_of_nonneg _ _ hzSpec3.le, max_mul_of_nonneg _ _ hzSpec3.le, hDecomp7, ev, hEvalSingle]
  · calc _ = (|reducedCubicTerm A B| * discriminantTermGcd A B) * (reducedSquareTerm A B * discriminantTermGcd A B) *
          (|reducedCubicTerm A B + reducedSquareTerm A B| * discriminantTermGcd A B) := by rw [hProdBound]; ring
      _ = _ := by rw [hDecomp7, ev, hEvalSingle]

end ArithmeticResults.DiscriminantCounting
