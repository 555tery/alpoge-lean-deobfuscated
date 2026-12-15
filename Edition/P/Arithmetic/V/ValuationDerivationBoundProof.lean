/- Reading edition
Bounds v(Dx/x) by derivatives of units in a bounded subalgebra, and shows a unit with
large derivative has a unit of strictly larger one. This proves the valuation derivation
bound by contradiction.
-/

module
public import P.Arithmetic.E.EffectiveHeightBoundFrameworkPart2
public import P.Vojta.L.LocalLogarithmicDerivativeBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.EffectiveDerivationBounds
open ArithmeticCore.V

section IndexSet
variable {K : Type} [Field K] [CharZero K]

theorem logDeriv_bound_by_units (v : Valuation K (WithZero (Multiplicative ℤ)))
    (B : Subalgebra ℚ K) (hB : ∀ b ∈ B, v b ≤ 1) (hunit : ∀ x, v x = 1 → ∃ a ∈ B, ∃ b ∈ B, v b = 1 ∧ x * b = a)
    (d : Derivation ℚ K K) {q : K} (hqNe4 : q ≠ 0) (hq : v q < 1) (hDerivZero6 : v (d q / q) ≤ 1) {x : K} (hx : x ≠ 0) :
    ∃ a ∈ B, ∃ b ∈ B, v a = 1 ∧ v b = 1 ∧ v (d x / x) ≤ max (max (v (d a)) (v (d b))) 1 := by
  obtain ⟨α, hα⟩ := WithZero.ne_zero_iff_exists.mp ((Valuation.ne_zero_iff v).mpr hx)
  obtain ⟨β, hβ⟩ := WithZero.ne_zero_iff_exists.mp ((Valuation.ne_zero_iff v).mpr hqNe4)
  have hBetaNeg : Multiplicative.toAdd β < 0 := by
    have h : (β : WithZero (Multiplicative ℤ)) < ((1 : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) := by
      rw [WithZero.coe_one, hβ]
      exact hq
    exact WithZero.coe_lt_coe.mp h
  have hw : v (x ^ (-Multiplicative.toAdd β) * q ^ Multiplicative.toAdd α) = 1 := by
    rw [map_mul, map_zpow₀, map_zpow₀, ← hα, ← hβ, ← WithZero.coe_zpow, ← WithZero.coe_zpow, ← WithZero.coe_mul,
      ← WithZero.coe_one, WithZero.coe_inj]
    apply Multiplicative.toAdd.injective
    simp only [toAdd_mul, toAdd_zpow, toAdd_one, smul_eq_mul]
    ring
  obtain ⟨a, ha, b, hb, hvb, hab⟩ := hunit _ hw
  have hbNeZero : b ≠ 0 := (Valuation.ne_zero_iff v).mp (by rw [hvb]; exact one_ne_zero)
  have hva : v a = 1 := by rw [← hab, map_mul, hw, hvb, one_mul]
  have ha0 : a ≠ 0 := (Valuation.ne_zero_iff v).mp (by rw [hva]; exact one_ne_zero)
  have hxe : x ^ (-Multiplicative.toAdd β) ≠ 0 := zpow_ne_zero _ hx
  have hqPowNeZero : q ^ Multiplicative.toAdd α ≠ 0 := zpow_ne_zero _ hqNe4
  have hDerivQuot : d (x ^ (-Multiplicative.toAdd β) * q ^ Multiplicative.toAdd α) /
      (x ^ (-Multiplicative.toAdd β) * q ^ Multiplicative.toAdd α) =
      ((-Multiplicative.toAdd β : ℤ) : K) * (d x / x) + ((Multiplicative.toAdd α : ℤ) : K) * (d q / q) := by
    rw [LogJacobianBounds.log_deriv_mul2 d hxe hqPowNeZero, LogJacobianBounds.log_deriv_zpow d hx,
      LogJacobianBounds.log_deriv_zpow d hqNe4]
  have hquot : x ^ (-Multiplicative.toAdd β) * q ^ Multiplicative.toAdd α = a * b⁻¹ := by
    rw [← hab, mul_assoc, mul_inv_cancel₀ hbNeZero, mul_one]
  have hab' : d (x ^ (-Multiplicative.toAdd β) * q ^ Multiplicative.toAdd α) /
      (x ^ (-Multiplicative.toAdd β) * q ^ Multiplicative.toAdd α) = d a / a - d b / b := by
    rw [hquot, LogJacobianBounds.log_deriv_mul2 d ha0 (inv_ne_zero hbNeZero), LogJacobianBounds.log_deriv_inv2 d hbNeZero,
      sub_eq_add_neg]
  have hLin2 : ((-Multiplicative.toAdd β : ℤ) : K) * (d x / x) =
      (d a / a - d b / b) + -(((Multiplicative.toAdd α : ℤ) : K) * (d q / q)) := by
    linear_combination hab' - hDerivQuot
  have hE : v ((-Multiplicative.toAdd β : ℤ) : K) = 1 := by
    have h := LogJacobianBounds.valuation_rat_cast_eq_one v B hB ((-Multiplicative.toAdd β : ℤ) : ℚ) (by exact_mod_cast (by omega))
    rwa [Rat.cast_intCast] at h
  have hValAlpha : v ((Multiplicative.toAdd α : ℤ) : K) ≤ 1 := by
    have h := hB _ (B.algebraMap_mem ((Multiplicative.toAdd α : ℤ) : ℚ))
    rwa [eq_ratCast, Rat.cast_intCast] at h
  refine ⟨a, ha, b, hb, hva, hvb, ?_⟩
  calc v (d x / x) = v (((-Multiplicative.toAdd β : ℤ) : K) * (d x / x)) := by rw [map_mul, hE, one_mul]
    _ = v ((d a / a - d b / b) + -(((Multiplicative.toAdd α : ℤ) : K) * (d q / q))) := by rw [hLin2]
    _ ≤ max (v (d a / a - d b / b)) (v (-(((Multiplicative.toAdd α : ℤ) : K) * (d q / q)))) :=
        Valuation.map_add v _ _
    _ ≤ max (max (v (d a)) (v (d b))) 1 := by
        refine max_le_max ((Valuation.map_sub v _ _).trans_eq ?_) ?_
        · rw [map_div₀, map_div₀, hva, hvb, div_one, div_one]
        · rw [Valuation.map_neg, map_mul]
          exact (mul_le_mul' hValAlpha hDerivZero6).trans_eq (one_mul 1)

theorem exists_unit_larger_derivative (v : Valuation K (WithZero (Multiplicative ℤ))) (R B : Subalgebra ℚ K)
    (hRLeB2 : R ≤ B) (hB : ∀ b ∈ B, v b ≤ 1) (hint : ∀ b ∈ B, IsIntegral R b)
    (hunit : ∀ x, v x = 1 → ∃ a ∈ B, ∃ b ∈ B, v b = 1 ∧ x * b = a) (d : Derivation ℚ K K)
    (hR : ∀ r ∈ R, v (d r) ≤ 1) {q : K} (hqNe4 : q ≠ 0) (hq : v q < 1) (hDerivZero6 : v (d q / q) ≤ 1)
    {u : K} (hu : u ∈ B) (hvu : v u = 1) (hdu : 1 < v (d u)) :
    ∃ u' ∈ B, v u' = 1 ∧ v (d u) < v (d u') := by
  classical
  have hex : ∃ n, ∃ f : Polynomial R, f.natDegree ≤ n ∧ v (f.coeff n : K) = 1 ∧ v (Polynomial.aeval u f) < 1 := by
    obtain ⟨p, hpSpec, hp⟩ := hint u hu
    refine ⟨p.natDegree, p, le_rfl, ?_, ?_⟩
    · rw [Polynomial.coeff_natDegree, hpSpec.leadingCoeff]
      simp
    · rw [Polynomial.aeval_def, hp, map_zero]
      exact zero_lt_one
  have hspec := Nat.find_spec hex
  have hMinimal : ∀ m < Nat.find hex, ¬ ∃ f : Polynomial R, f.natDegree ≤ m ∧ v (f.coeff m : K) = 1 ∧
      v (Polynomial.aeval u f) < 1 := fun m hm => Nat.find_min hex hm
  generalize Nat.find hex = n at hspec hMinimal
  obtain ⟨f, hfDeg, hfc, hfu⟩ := hspec
  cases n with
  | zero =>
    exfalso
    rw [Polynomial.eq_C_of_natDegree_le_zero hfDeg, Polynomial.aeval_C] at hfu
    exact (ne_of_lt hfu) hfc
  | succ k =>
    have hDerivDeg : (Polynomial.derivative f).natDegree ≤ k :=
      (Polynomial.natDegree_derivative_le f).trans (by omega)
    have hlead : v ((Polynomial.derivative f).coeff k : K) = 1 := by
      rw [Polynomial.coeff_derivative]
      have e : ((f.coeff (k + 1) * ((k : R) + 1) : R) : K) = (f.coeff (k + 1) : K) * (((k + 1 : ℕ) : ℚ) : K) := by
        push_cast
        ring
      rw [e, map_mul, hfc, LogJacobianBounds.valuation_rat_cast_eq_one v B hB _ (by positivity), one_mul]
    have hDerivValOne : v (Polynomial.aeval u (Polynomial.derivative f)) = 1 :=
      le_antisymm (hB _ (LogJacobianBounds.aeval_mem_of_subalgebra_le R B hRLeB2 hu _))
        (not_lt.mp fun h => hMinimal k (Nat.lt_succ_self k) ⟨_, hDerivDeg, hlead, h⟩)
    have hsub := LogJacobianBounds.valuation_aeval_deriv_error_le_one v R d hR (le_of_eq hvu) f
    have hValDerivMul : v (Polynomial.aeval u (Polynomial.derivative f) * d u) = v (d u) := by
      rw [map_mul, hDerivValOne, one_mul]
    have hlt : v (d (Polynomial.aeval u f) - Polynomial.aeval u (Polynomial.derivative f) * d u) <
        v (Polynomial.aeval u (Polynomial.derivative f) * d u) := hsub.trans_lt (by rw [hValDerivMul]; exact hdu)
    have hValDEq : v (d (Polynomial.aeval u f)) = v (d u) := by
      calc v (d (Polynomial.aeval u f))
          = v ((d (Polynomial.aeval u f) - Polynomial.aeval u (Polynomial.derivative f) * d u) +
              Polynomial.aeval u (Polynomial.derivative f) * d u) := by rw [sub_add_cancel]
        _ = max (v (d (Polynomial.aeval u f) - Polynomial.aeval u (Polynomial.derivative f) * d u))
              (v (Polynomial.aeval u (Polynomial.derivative f) * d u)) :=
            Valuation.map_add_of_distinct_val v (ne_of_lt hlt)
        _ = v (d u) := by rw [max_eq_right (le_of_lt hlt), hValDerivMul]
    have hValDeriv2 : v (d u) ≠ 0 := (zero_lt_one.trans hdu).ne'
    have hEvalNeZero : Polynomial.aeval u f ≠ 0 := by
      intro h
      rw [h, map_zero, map_zero] at hValDEq
      exact hValDeriv2 hValDEq.symm
    have hValPos : 0 < v (Polynomial.aeval u f) := lt_of_le_of_ne zero_le (Ne.symm ((Valuation.ne_zero_iff v).mpr hEvalNeZero))
    have hgt : v (d u) < v (d (Polynomial.aeval u f) / Polynomial.aeval u f) := by
      rw [map_div₀, hValDEq, lt_div_iff₀ hValPos]
      exact mul_lt_of_lt_one_right (zero_lt_one.trans hdu) hfu
    obtain ⟨a, ha, b, hb, hva, hvb, hle⟩ :=
      logDeriv_bound_by_units v B hB hunit d hqNe4 hq hDerivZero6 hEvalNeZero
    rcases lt_max_iff.mp (hgt.trans_le hle) with h | h
    · rcases lt_max_iff.mp h with h | h
      · exact ⟨a, ha, hva, h⟩
      · exact ⟨b, hb, hvb, h⟩
    · exact absurd (hdu.trans h) (lt_irrefl 1)

end IndexSet

theorem valuation_derivation_bound : ValuationDerivationBound := by
  intro K _ _ v R B hRLeB2 hB hint hunit d hR hN q hqNe4 hq hDerivZero6 x
  refine not_lt.mp fun hcon => ?_
  have hx : x ≠ 0 := by
    rintro rfl
    simp at hcon
  obtain ⟨a, ha, b, hb, hva, hvb, hle⟩ := logDeriv_bound_by_units v B hB hunit d hqNe4 hq hDerivZero6 hx
  obtain ⟨u0, hu0, hValU0One, hValDeriv2⟩ : ∃ u ∈ B, v u = 1 ∧ 1 < v (d u) := by
    rcases lt_max_iff.mp (hcon.trans_le hle) with h | h
    · rcases lt_max_iff.mp h with h | h
      · exact ⟨a, ha, hva, h⟩
      · exact ⟨b, hb, hvb, h⟩
    · exact absurd h (lt_irrefl 1)
  have hUnbounded : ∀ n : ℕ, ∃ u ∈ B, v u = 1 ∧
      ((Multiplicative.ofAdd ((n : ℤ) + 1) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) ≤ v (d u) := by
    intro n
    induction n with
    | zero =>
      refine ⟨u0, hu0, hValU0One, ?_⟩
      have h := LogJacobianBounds.ofAdd_succ_le_of_lt (j := 0) (y := v (d u0)) (by rwa [ofAdd_zero, WithZero.coe_one])
      rwa [Nat.cast_zero]
    | succ n ih =>
      obtain ⟨u, hu, hvu, hle⟩ := ih
      have h1 : (1 : WithZero (Multiplicative ℤ)) < v (d u) := by
        refine lt_of_lt_of_le ?_ hle
        rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← ofAdd_zero, Multiplicative.ofAdd_lt]
        omega
      obtain ⟨u', hu', huVal, hlt⟩ :=
        exists_unit_larger_derivative v R B hRLeB2 hB hint hunit d hR hqNe4 hq hDerivZero6 hu hvu h1
      refine ⟨u', hu', huVal, ?_⟩
      rw [Nat.cast_succ]
      exact LogJacobianBounds.ofAdd_succ_le_of_lt (hle.trans_lt hlt)
  obtain ⟨N, hN⟩ := hN
  have hNNeZero : N ≠ 0 := by
    intro h0
    obtain ⟨u, hu, -, hle⟩ := hUnbounded 0
    have h := hle.trans (hN u hu)
    rw [h0] at h
    exact absurd h (not_le.mpr (WithZero.zero_lt_coe _))
  obtain ⟨γ, rfl⟩ := WithZero.ne_zero_iff_exists.mp hNNeZero
  obtain ⟨u, hu, -, hle⟩ := hUnbounded (Multiplicative.toAdd γ).toNat
  have h : (((Multiplicative.toAdd γ).toNat : ℕ) : ℤ) + 1 ≤ Multiplicative.toAdd γ :=
    WithZero.coe_le_coe.mp (hle.trans (hN u hu))
  have h2 := Int.self_le_toNat (Multiplicative.toAdd γ)
  omega

end ArithmeticCore.EffectiveDerivationBounds
