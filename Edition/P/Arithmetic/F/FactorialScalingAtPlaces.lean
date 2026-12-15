/- Reading edition
Defines the underlying absolute value at each place and uses factorial scaling to convert
normalized place bounds into absolute value estimates and conversely.
-/

module
public import P.Arithmetic.P.PairToAtlasTransferStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.Complete2.ValuationTransferReduction
open StatementData NumberField Module ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Main7 ArithmeticCore.V.Main7.HeightTransfer2 ArithmeticCore.V.AbcCriteria

variable {F : Type} [Field F] [NumberField F]

omit [NumberField F] in
private theorem infinite_place_not_nonarchimedean (v : InfinitePlace F) : ¬ IsNonarchimedean v.1 := by
  intro h
  have h2 := h 1 1
  have e2 : v.1 ((1 : F) + 1) = 2 := by
    have h2' := v.map_natCast 2
    rw [Nat.cast_ofNat] at h2'
    rw [one_add_one_eq_two]
    exact h2'
  have e1 : v.1 (1 : F) = 1 := map_one v.1
  rw [e2, e1, max_self] at h2
  norm_num at h2

private theorem finite_place_nonarchimedean (v : FinitePlace F) : IsNonarchimedean v.1 :=
  fun a b => FinitePlace.add_le v a b

private theorem finitePlace_natCast_le_one (v : FinitePlace F) (n : ℕ) : v.1 (n : F) ≤ 1 :=
  (finite_place_nonarchimedean v).apply_natCast_le_one (by simp) (map_one v.1)

private theorem finitePlace_natCast_pos (v : FinitePlace F) {n : ℕ} (hn : n ≠ 0) : 0 < v.1 (n : F) :=
  v.1.pos (Nat.cast_ne_zero.mpr hn)
def placeAbsoluteValue2 : IndexSet F → AbsoluteValue F ℝ
  | .inl v => v.1
  | .inr v => v.1

def scale_transfer_props (g : ℕ) : IndexSet F → ℚ
  | .inl _ => (g.factorial : ℚ)⁻¹
  | .inr _ => g.factorial

theorem scale_eq_factorial_or_inv (g : ℕ) (w : IndexSet F) : scale_transfer_props g w = g.factorial ∨ scale_transfer_props g w = (g.factorial : ℚ)⁻¹ := by
  cases w with
  | inl _ => exact Or.inr rfl
  | inr _ => exact Or.inl rfl

theorem abs_scaled_le_one_of_norm_bound (w : IndexSet F) (g : ℕ) (x : F) (hx : w.norm x ≤ w.bound (factorialPNat g)) :
    placeAbsoluteValue2 w (x * (scale_transfer_props g w : F)) ≤ 1 := by
  have hpos : (0 : ℝ) < g.factorial := by exact_mod_cast g.factorial_pos
  cases w with
  | inl v =>
    have hn : v.1 (g.factorial : F) = g.factorial := v.map_natCast _
    simp only [IndexSet.norm, IndexSet.bound, ArithmeticCore.Complete2.factorialPNat, PNat.mk_coe] at hx
    change v.1 x ^ v.mult ≤ max (v.1 (g.factorial : F) ^ v.mult) (v.1 (g.factorial : F) ^ v.mult)⁻¹ at hx
    rw [hn] at hx
    have h1 : (1 : ℝ) ≤ (g.factorial : ℝ) ^ v.mult := one_le_pow₀ (by exact_mod_cast g.factorial_pos)
    have hmax : max ((g.factorial : ℝ) ^ v.mult) ((g.factorial : ℝ) ^ v.mult)⁻¹ = (g.factorial : ℝ) ^ v.mult :=
      max_eq_left ((inv_le_one_of_one_le₀ h1).trans h1)
    rw [hmax, pow_le_pow_iff_left₀ (v.1.nonneg x) hpos.le InfinitePlace.mult_ne_zero] at hx
    change v.1 (x * (((g.factorial : ℚ)⁻¹ : ℚ) : F)) ≤ 1
    rw [map_mul, Rat.cast_inv, Rat.cast_natCast, map_inv₀, hn, mul_inv_le_iff₀ hpos, one_mul]
    exact hx
  | inr v =>
    simp only [IndexSet.norm, IndexSet.bound, ArithmeticCore.Complete2.factorialPNat, PNat.mk_coe] at hx
    change v.1 x ≤ max (v.1 (g.factorial : F)) (v.1 (g.factorial : F))⁻¹ at hx
    have hle := finitePlace_natCast_le_one v g.factorial
    have hp := finitePlace_natCast_pos v g.factorial_ne_zero
    rw [max_eq_right (hle.trans (one_le_inv₀ hp |>.mpr hle))] at hx
    change v.1 (x * (((g.factorial : ℚ)) : F)) ≤ 1
    rw [map_mul, Rat.cast_natCast]
    calc v.1 x * v.1 (g.factorial : F) ≤ (v.1 (g.factorial : F))⁻¹ * v.1 (g.factorial : F) :=
          mul_le_mul_of_nonneg_right hx hp.le
      _ = 1 := inv_mul_cancel₀ hp.ne'

theorem one_le_factorial_bound_mul_norm (w : IndexSet F) {N M : ℕ} (hN : 0 < N) (hNM : N ≤ M) (x : F)
    (h : placeAbsoluteValue2 w (N : F) ≤ archimedeanFactor2 (placeAbsoluteValue2 w) M * placeAbsoluteValue2 w x) :
    1 ≤ w.bound (factorialPNat M) * w.norm x := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNLeM : (N : ℝ) ≤ M := by exact_mod_cast hNM
  cases w with
  | inl v =>
    change v.1 (N : F) ≤ archimedeanFactor2 v.1 M * v.1 x at h
    have hAbsNLe : v.1 (N : F) = N := v.map_natCast N
    simp only [archimedeanFactor2, infinite_place_not_nonarchimedean v, ↓reduceIte, hAbsNLe] at h
    simp only [IndexSet.norm, IndexSet.bound, ArithmeticCore.Complete2.factorialPNat, PNat.mk_coe]
    change 1 ≤ max (v.1 (M.factorial : F) ^ v.mult) (v.1 (M.factorial : F) ^ v.mult)⁻¹ * v.1 x ^ v.mult
    have hMove : v.1 (M.factorial : F) = M.factorial := v.map_natCast _
    rw [hMove]
    have hM : (M : ℝ) ≤ M.factorial := by exact_mod_cast Nat.self_le_factorial M
    have hMBound : (0 : ℝ) ≤ M := by positivity
    have hx0 : 0 ≤ v.1 x := v.1.nonneg x
    calc (1 : ℝ) ≤ ((M : ℝ) * v.1 x) ^ v.mult := one_le_pow₀ (hN1.trans h)
      _ = (M : ℝ) ^ v.mult * v.1 x ^ v.mult := mul_pow _ _ _
      _ ≤ (M.factorial : ℝ) ^ v.mult * v.1 x ^ v.mult :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hMBound hM _) (pow_nonneg hx0 _)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hx0 _)
  | inr v =>
    change v.1 (N : F) ≤ archimedeanFactor2 v.1 M * v.1 x at h
    simp only [archimedeanFactor2, finite_place_nonarchimedean v, ↓reduceIte, one_mul] at h
    simp only [IndexSet.norm, IndexSet.bound, ArithmeticCore.Complete2.factorialPNat, PNat.mk_coe]
    change 1 ≤ max (v.1 (M.factorial : F)) (v.1 (M.factorial : F))⁻¹ * v.1 x
    have hp := finitePlace_natCast_pos v M.factorial_ne_zero
    have hDivEq2 : v.1 (M.factorial : F) ≤ v.1 (N : F) := by
      obtain ⟨k, hk⟩ := Nat.dvd_factorial hN hNM
      rw [hk, Nat.cast_mul, map_mul]
      exact mul_le_of_le_one_right (v.1.nonneg _) (finitePlace_natCast_le_one v k)
    have hx0 : 0 ≤ v.1 x := v.1.nonneg x
    calc (1 : ℝ) = (v.1 (M.factorial : F))⁻¹ * v.1 (M.factorial : F) := (inv_mul_cancel₀ hp.ne').symm
      _ ≤ (v.1 (M.factorial : F))⁻¹ * v.1 x :=
          mul_le_mul_of_nonneg_left (hDivEq2.trans h) (inv_nonneg.mpr hp.le)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hx0

end ArithmeticCore.Complete2.ValuationTransferReduction
