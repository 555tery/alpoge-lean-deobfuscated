/- Reading edition
Develops Gauss norms of multivariate power series over a valued field, proving uniqueness
and existence under geometric coefficient decay, and assembles them into a valuation on a
ring embedded into power series.
-/

module
public import P.AbelianHeights.D.DerivationTaylorExpansionTools
public import Mathlib.GroupTheory.ArchimedeanDensely
public import Mathlib.Data.Int.WithZero
public import Mathlib.Data.Finsupp.Interval

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Neron2.chartImpliesDerivationChart
open scoped WithZero

variable {L : Type} [Field L] {g : ℕ} (v : Valuation L ℤᵐ⁰) (q : ℤᵐ⁰)

def HasGeometricCoeffBound (F : MvPowerSeries (Fin g) L) : Prop := ∀ α, v (MvPowerSeries.coeff α F) ≤ q ^ α.degree

variable {v q}

theorem hasGaussNorm.unique2 {F : MvPowerSeries (Fin g) L} {a b : ℤᵐ⁰} (ha : hasGaussNorm v F a)
    (hb : hasGaussNorm v F b) : a = b := by
  obtain ⟨α, hα⟩ := ha.2
  obtain ⟨β, hβ⟩ := hb.2
  exact le_antisymm (hα ▸ hb.1 α) (hβ ▸ ha.1 β)

theorem hasGaussNorm.eq_zero_iff_series_eq_zero {F : MvPowerSeries (Fin g) L} {a : ℤᵐ⁰} (ha : hasGaussNorm v F a) :
    a = 0 ↔ F = 0 := by
  constructor
  · rintro rfl
    exact MvPowerSeries.ext fun n => by simpa using le_antisymm (ha.1 n) zero_le'
  · rintro rfl
    obtain ⟨α, hα⟩ := ha.2
    simpa using hα.symm

theorem hasGaussNorm_zero : hasGaussNorm v (0 : MvPowerSeries (Fin g) L) 0 :=
  ⟨fun β => by simp, 0, by simp⟩

theorem hasGaussNorm_one : hasGaussNorm v (1 : MvPowerSeries (Fin g) L) 1 := by
  classical
  refine ⟨fun β => ?_, 0, by simp [MvPowerSeries.coeff_one]⟩
  rw [MvPowerSeries.coeff_one]
  split_ifs <;> simp

theorem hasGaussNorm_C_mul {F : MvPowerSeries (Fin g) L} {a : ℤᵐ⁰} (ha : hasGaussNorm v F a) (c : L) :
    hasGaussNorm v (MvPowerSeries.C c * F) (v c * a) := by
  refine ⟨fun β => ?_, ?_⟩
  · rw [MvPowerSeries.coeff_C_mul, map_mul]
    exact mul_le_mul' le_rfl (ha.1 β)
  · obtain ⟨α, hα⟩ := ha.2
    exact ⟨α, by rw [MvPowerSeries.coeff_C_mul, map_mul, hα]⟩

theorem exists_hasGaussNorm_of_baseDecay (hq : q < 1) {F : MvPowerSeries (Fin g) L} (hF : HasGeometricCoeffBound v q F) :
    ∃ a, hasGaussNorm v F a := by
  by_cases h0 : F = 0
  · exact ⟨0, h0 ▸ hasGaussNorm_zero⟩
  obtain ⟨α₀, hα₀⟩ : ∃ α, MvPowerSeries.coeff α F ≠ 0 := by
    by_contra! h
    exact h0 (MvPowerSeries.ext fun n => by simp [h n])
  have hc : v (MvPowerSeries.coeff α₀ F) ≠ 0 := (Valuation.ne_zero_iff v).2 hα₀
  obtain ⟨N, hN⟩ := exists_pow_lt₀ hq (Units.mk0 _ hc)
  let S : Finset (Fin g →₀ ℕ) := Finset.Iic (Finsupp.equivFunOnFinite.symm fun _ => N)
  have hOutsideLt : ∀ β ∉ S, v (MvPowerSeries.coeff β F) < v (MvPowerSeries.coeff α₀ F) := by
    intro β hβ
    have hDegreeLe : N ≤ β.degree := by
      simp only [S, Finset.mem_Iic, Finsupp.le_def, not_forall, not_le] at hβ
      obtain ⟨j, hj⟩ := hβ
      rw [Finsupp.degree_eq_sum]
      exact (le_of_lt (by simpa using hj)).trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ j))
    calc v (MvPowerSeries.coeff β F) ≤ q ^ β.degree := hF β
      _ ≤ q ^ N := pow_le_pow_right_of_le_one' hq.le hDegreeLe
      _ < _ := by simpa using hN
  have hAlphaMem : α₀ ∈ S := by
    by_contra h
    exact lt_irrefl _ (hOutsideLt α₀ h)
  obtain ⟨α₁, hAlphaOneMem, hmax⟩ := Finset.exists_max_image S (fun β => v (MvPowerSeries.coeff β F)) ⟨α₀, hAlphaMem⟩
  refine ⟨v (MvPowerSeries.coeff α₁ F), fun β => ?_, α₁, rfl⟩
  by_cases hβ : β ∈ S
  · exact hmax β hβ
  · exact (hOutsideLt β hβ).le.trans (hmax α₀ hAlphaMem)

open Classical in
variable (v) in
def gaussValue3 (F : MvPowerSeries (Fin g) L) : ℤᵐ⁰ :=
  if h : ∃ a, hasGaussNorm v F a then h.choose else 0

theorem hasGaussNorm.gaussNorm_eq {F : MvPowerSeries (Fin g) L} {a : ℤᵐ⁰} (ha : hasGaussNorm v F a) :
    gaussValue3 v F = a := by
  have h : ∃ a, hasGaussNorm v F a := ⟨a, ha⟩
  rw [gaussValue3, dif_pos h]
  exact h.choose_spec.unique2 ha

theorem hasGaussNorm_gaussNorm (hq : q < 1) {F : MvPowerSeries (Fin g) L} (hF : HasGeometricCoeffBound v q F) :
    hasGaussNorm v F (gaussValue3 v F) := by
  obtain ⟨a, ha⟩ := exists_hasGaussNorm_of_baseDecay hq hF
  rwa [ha.gaussNorm_eq]

variable {A : Type} [CommRing A] (τ : A →+* MvPowerSeries (Fin g) L)

def inducedGaussValuation (hq : q < 1) (hτ : ∀ r, HasGeometricCoeffBound v q (τ r)) (hG : gaussNormMultiplicative) : Valuation A ℤᵐ⁰ where
  toFun r := gaussValue3 v (τ r)
  map_zero' := by rw [map_zero]; exact hasGaussNorm_zero.gaussNorm_eq
  map_one' := by rw [map_one]; exact hasGaussNorm_one.gaussNorm_eq
  map_mul' r s := by
    rw [map_mul]
    exact (hG L ℤᵐ⁰ g v _ _ _ _ (hasGaussNorm_gaussNorm hq (hτ r))
      (hasGaussNorm_gaussNorm hq (hτ s))).gaussNorm_eq
  map_add_le_max' r s := by
    obtain ⟨α, hα⟩ := (hasGaussNorm_gaussNorm hq (hτ (r + s))).2
    show gaussValue3 v (τ (r + s)) ≤ max (gaussValue3 v (τ r)) (gaussValue3 v (τ s))
    rw [← hα, map_add, map_add]
    exact (v.map_add _ _).trans (max_le_max ((hasGaussNorm_gaussNorm hq (hτ r)).1 α)
      ((hasGaussNorm_gaussNorm hq (hτ s)).1 α))

theorem gaussValuation_apply (hq : q < 1) (hτ : ∀ r, HasGeometricCoeffBound v q (τ r)) (hG : gaussNormMultiplicative) (r : A) :
    inducedGaussValuation τ hq hτ hG r = gaussValue3 v (τ r) := rfl

end ArithmeticCore.AbelianHeights2.Neron2.chartImpliesDerivationChart
