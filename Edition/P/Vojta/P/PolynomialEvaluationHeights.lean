/- Reading edition
Shows evaluating integer polynomials commutes with valuation reduction, compares numerator
and denominator sizes of a rational scaled to an integer, and bounds heights of bounded
polynomial evaluations.
-/

module
public import P.Vojta.C.CutWeightAndSizedElementBasics

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly.FirstIntegralVolumeAssembly
open MvPolynomial Height ArithmeticCore.V ArithmeticCore.V.Vojta

theorem aeval_mem_and_val_aeval14 {K F γ : Type} [Field K] [Field F] (z : RationalPoint2 K F) (y : γ → K) (hy : ∀ k, y k ∈ z.A)
    (P : MvPolynomial γ ℤ) : MvPolynomial.aeval y P ∈ z.A ∧ z.val (MvPolynomial.aeval y P) = MvPolynomial.aeval (z.val ∘ y) P := by
  set w : γ → z.A := fun k => ⟨y k, hy k⟩
  have hsub : (MvPolynomial.aeval w P : K) = MvPolynomial.aeval y P := by
    have := congrArg (fun f => f P) (MvPolynomial.comp_aeval (R := ℤ) (f := w) z.A.subtype.toIntAlgHom)
    simpa [w] using this
  have hValComp : z.val ∘ y = z.φ ∘ w := by
    funext k
    simp [RationalPoint2.val, hy k, w]
  refine ⟨hsub ▸ (MvPolynomial.aeval w P).2, ?_⟩
  have hφ := congrArg (fun f => f P) (MvPolynomial.comp_aeval (R := ℤ) (f := w) z.φ.toIntAlgHom)
  simp only [AlgHom.comp_apply, RingHom.toIntAlgHom_apply] at hφ
  rw [hValComp, ← hsub]
  refine Eq.trans ?_ hφ
  simp [RationalPoint2.val]

private theorem num_den_le_of_int_eq_mul {q : ℚ} {Z : ℤ} {D : ℕ} (hD : 0 < D) (h : (Z : ℚ) = D * q) :
    max q.num.natAbs q.den ≤ max Z.natAbs D := by
  have hD' : (D : ℤ) ≠ 0 := by exact_mod_cast hD.ne'
  have hq : q = Rat.divInt Z D := by
    rw [Rat.divInt_eq_div, h]
    field_simp
    push_cast
    ring
  refine max_le_max ?_ ?_
  · rcases eq_or_ne Z 0 with rfl | hDataZ
    · simp [hq]
    · rw [hq]
      exact Nat.le_of_dvd (Int.natAbs_pos.mpr hDataZ) (Int.natAbs_dvd_natAbs.mpr (Rat.num_dvd Z hD'))
  · rw [hq]
    have := Rat.den_dvd Z D
    exact Nat.le_of_dvd hD (by exact_mod_cast this)

theorem log_height_aeval_le_of_bounded3 {γ : Type} [Fintype γ] {g : ℕ} {P : MvPolynomial γ ℤ} (hP : Bounded2 g P) (y : γ → ℚ) :
    logHeight₁ (MvPolynomial.aeval y P) ≤ g * Real.log 2 + 2 * g * ∑ k, logHeight₁ (y k) := by
  set H : γ → ℕ := fun k => max (y k).num.natAbs (y k).den
  have hOneLeH : ∀ k, 1 ≤ H k := fun k => le_max_of_le_right (y k).den_pos
  set D : ℕ := ∏ k, (y k).den ^ g with hDDef
  have hD : 0 < D := Finset.prod_pos fun k _ => pow_pos (y k).den_pos g
  have hExpLeG : ∀ a ∈ P.support, ∀ k, a k ≤ g := fun a ha k =>
    ((le_degreeOf_of_mem_support k ha).trans (degreeOf_le_totalDegree P k)).trans hP.1
  set Z : ℤ := ∑ a ∈ P.support, P.coeff a * ∏ k, (y k).num ^ a k * ((y k).den : ℤ) ^ (g - a k) with hDataZ
  have hZEq : (Z : ℚ) = D * MvPolynomial.aeval y P := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.mul_sum, hDataZ]
    push_cast
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [hDDef]
    push_cast
    rw [mul_left_comm, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [← Rat.mul_den_eq_num, mul_pow, mul_assoc, ← pow_add, Nat.add_sub_of_le (hExpLeG a ha k)]
    ring
  have hZNatAbsLe : Z.natAbs ≤ 2 ^ g * ∏ k, H k ^ g := by
    have hTermBound : ∀ a ∈ P.support,
        |∏ k, (y k).num ^ a k * ((y k).den : ℤ) ^ (g - a k)| ≤ ∏ k, (H k : ℤ) ^ g := by
      intro a ha
      rw [Finset.abs_prod]
      refine Finset.prod_le_prod₀ (fun k _ => abs_nonneg _) fun k _ => ?_
      calc _ ≤ (H k : ℤ) ^ a k * (H k : ℤ) ^ (g - a k) := by
            rw [abs_mul, abs_pow, abs_pow]
            gcongr
            · rw [← Int.natCast_natAbs]
              exact_mod_cast le_max_left _ _
            · rw [Nat.abs_cast]
              exact_mod_cast le_max_right _ _
        _ = _ := by rw [← pow_add, Nat.add_sub_of_le (hExpLeG a ha k)]
    have hsum : (∑ a ∈ P.support, |P.coeff a| : ℤ) ≤ 2 ^ g := by
      have h := hP.2
      have h' : ((∑ a ∈ P.support, (P.coeff a).natAbs : ℕ) : ℤ) ≤ 2 ^ g := by exact_mod_cast h
      simpa [Int.natCast_natAbs] using h'
    have habs : |Z| ≤ 2 ^ g * ∏ k, (H k : ℤ) ^ g := by
      calc |Z| ≤ ∑ a ∈ P.support, |P.coeff a| * ∏ k, (H k : ℤ) ^ g := by
            rw [hDataZ]
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a ha => ?_)
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (hTermBound a ha) (abs_nonneg _)
        _ = (∑ a ∈ P.support, |P.coeff a|) * ∏ k, (H k : ℤ) ^ g := by rw [Finset.sum_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right hsum (Finset.prod_nonneg fun k _ => by positivity)
    have h2 : ((Z.natAbs : ℕ) : ℤ) ≤ ((2 ^ g * ∏ k, H k ^ g : ℕ) : ℤ) := by
      rw [Int.natCast_natAbs]
      push_cast
      exact habs
    exact_mod_cast h2
  have hDLe : D ≤ 2 ^ g * ∏ k, H k ^ g :=
    calc D ≤ ∏ k, H k ^ g := Finset.prod_le_prod fun k _ => Nat.pow_le_pow_left (le_max_right _ _) g
      _ ≤ _ := Nat.le_mul_of_pos_left _ (by positivity)
  have hmax := (num_den_le_of_int_eq_mul hD hZEq).trans (max_le hZNatAbsLe hDLe)
  have hHCastNeZero : ∀ k, (H k : ℝ) ≠ 0 := fun k => Nat.cast_ne_zero.mpr (by have := hOneLeH k; omega)
  have hpos : (0 : ℝ) < ((max (MvPolynomial.aeval y P).num.natAbs (MvPolynomial.aeval y P).den : ℕ) : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (MvPolynomial.aeval y P).den_pos (le_max_right _ _)
  have hS : 0 ≤ ∑ k, logHeight₁ (y k) := Finset.sum_nonneg fun k _ => by positivity
  have hg : (0 : ℝ) ≤ g := by positivity
  rw [Rat.logHeight₁_eq_log_max]
  calc _ ≤ Real.log ((2 ^ g * ∏ k, H k ^ g : ℕ) : ℝ) := Real.log_le_log hpos (by exact_mod_cast hmax)
    _ = g * Real.log 2 + g * ∑ k, logHeight₁ (y k) := by
        push_cast
        rw [Real.log_mul (by positivity) (Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ (hHCastNeZero k)),
          Real.log_pow, Real.log_prod (fun k _ => pow_ne_zero _ (hHCastNeZero k)), Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Real.log_pow, Rat.logHeight₁_eq_log_max]
    _ ≤ _ := by nlinarith

end ArithmeticCore.V.AtlasAssembly.FirstIntegralVolumeAssembly
