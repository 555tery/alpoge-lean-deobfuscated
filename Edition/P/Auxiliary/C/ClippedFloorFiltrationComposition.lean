/- Reading edition
Defines a clipped shifted floor function, establishes its monotonicity and bounds, and
identifies its filtration composition with normalized truncation after scaling and
translation.
-/

module

public import P.Auxiliary.C.CoordinateFiltrationsAndSupportBounds

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone
namespace LocalModels.OppositeSplitting
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

def clippedFloor (δ θ : ℝ) (R : ℕ) (a : ℝ) : ℝ := (⌊max (-R : ℝ) (min R (a / δ + θ))⌋ : ℤ)

variable {δ θ : ℝ} {R : ℕ}

theorem le_clippedFloor_iff (hδ : 0 < δ) {m : ℤ} {a : ℝ} : m ≤ clippedFloor δ θ R a ↔ m ≤ -(R : ℤ) ∨ (m ≤ R ∧ (m - θ) * δ ≤ a) := by
  rw [clippedFloor, Int.cast_le, Int.le_floor, le_max_iff, le_min_iff, ← sub_le_iff_le_add, le_div_iff₀ hδ]
  norm_cast

theorem clippedFloor_mono (hδ : 0 < δ) : Monotone (clippedFloor δ θ R) := fun a b h => by
  unfold clippedFloor
  gcongr

theorem abs_clippedFloor_le (a : ℝ) : |clippedFloor δ θ R a| ≤ R := by
  have hR : (-R : ℝ) ≤ R := neg_le_self R.cast_nonneg
  refine abs_le.2 ⟨?_, (Int.floor_le _).trans (max_le hR (min_le_left _ _))⟩
  have : -(R : ℤ) ≤ ⌊max (-R : ℝ) (min R (a / δ + θ))⌋ := Int.le_floor.2 (by push_cast; exact le_max_left _ _)
  rw [clippedFloor]
  exact_mod_cast this

theorem clippedFloor_admissible (hδ : 0 < δ) : Filtration2.FrobeniusData (clippedFloor δ θ R) :=
  ⟨clippedFloor_mono hδ, R, fun a => (abs_clippedFloor_le a).trans (le_mul_of_one_le_right R.cast_nonneg (by simp))⟩

theorem reflectedClippedFloor_admissible (hδ : 0 < δ) : Filtration2.FrobeniusData fun a => -clippedFloor δ θ R (-a) :=
  ⟨fun _ _ h => neg_le_neg (clippedFloor_mono hδ (neg_le_neg h)), R, fun a => by
    rw [abs_neg]
    exact (abs_clippedFloor_le _).trans (le_mul_of_one_le_right R.cast_nonneg (by simp))⟩

theorem comp_clippedFloor_eq_normalizeTrunc {δ : ℝ≥0} (hδ : (0 : ℝ) < δ) (n : M.F) :
    Filtration2.comp (clippedFloor δ θ R) (clippedFloor_admissible hδ) n = normalizeTrunc R ((δ⁻¹ • n).translate2 θ) := by
  ext1
  funext a
  have ceil : ∀ b, a ≤ clippedFloor δ θ R b ↔ ((⌈a⌉ : ℤ) : ℝ) ≤ clippedFloor δ θ R b := fun b => by
    rw [clippedFloor, Int.cast_le, Int.ceil_le]
  have ne : δ⁻¹ ≠ 0 := inv_ne_zero (NNReal.coe_pos.1 hδ).ne'
  simp only [Filtration2.step_comp, normalizeTrunc, Filtration2.step_discretize, Filtration2.step_truncate,
      Filtration2.step_translate, Filtration2.smul_step_of_ne_zero ne, sub_zero,
    div_one, one_mul, zero_add, Set.mem_ofPred_eq, ceil, le_clippedFloor_iff hδ, NNReal.coe_natCast, NNReal.coe_inv,
    div_inv_eq_mul]
  norm_cast
  split_ifs with low high
  · simp only [low, true_or, iSup_pos, n.top]
  · simp only [low, high, false_or, true_and]
    exact le_antisymm (iSup₂_le fun _ hb => n.anti hb) (le_iSup₂_of_le _ le_rfl le_rfl)
  · simp only [low, high, false_and, or_false, iSup_false, iSup_bot]

theorem comp_reflectedClippedFloor_step (hδ : 0 < δ) (n' : M.F) {m : ℤ} (low : -(R : ℤ) < m) (high : m ≤ R) :
    (Filtration2.comp _ (reflectedClippedFloor_admissible (θ := θ) (R := R) hδ) n').step (1 - m) = ⨆ b > -((m - θ) * δ), n'.step b := by
  have cut : ∀ b : ℝ, 1 - (m : ℝ) ≤ -clippedFloor δ θ R (-b) ↔ b > -((m - θ) * δ) := fun b => by
    have lt : 1 - (m : ℝ) ≤ -clippedFloor δ θ R (-b) ↔ ¬ m ≤ clippedFloor δ θ R (-b) := by
      rw [clippedFloor]
      norm_cast
      omega
    rw [lt, le_clippedFloor_iff hδ, or_iff_right low.not_ge, and_iff_right high, not_le, gt_iff_lt, neg_lt]
  simp only [Filtration2.step_comp, Set.mem_ofPred_eq, cut]

end LocalModels.OppositeSplitting
end AuxiliaryTheory
