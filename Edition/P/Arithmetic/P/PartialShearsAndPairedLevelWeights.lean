/- Reading edition
Decomposes coordinate shears into elementary transvections, proves surjectivity of the
additive shear map, and establishes linearity and vanishing criteria for paired level
weights.
-/

import P.Arithmetic.I.InfiniteDepthLatticeModel
import P.CoordinateModels.P.PairedShearsAndLogarithmicBudgets

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.G
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm

section Frames
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem zero_shear_eq_self (Z : IsPlaneNorm dep → IntegerProcess) : survives dep (0 : ι → IntegerSequence) Z = Z := by
  funext ⟨β, b⟩
  cases b <;> simp [survives]

def partialShear2 (s : Finset (SignedDigitExpansion dep)) (y : ι → IntegerSequence) (Z : IsPlaneNorm dep →
    IntegerProcess) : IsPlaneNorm dep → IntegerProcess
  | (β, false) => if β ∈ s then Z (β, false) + y (SignedDigitExpansion.slot β) • Z (β, true) else Z (β, false)
  | (β, true) => Z (β, true)

theorem partial_shear_empty (y : ι → IntegerSequence) (Z : IsPlaneNorm dep → IntegerProcess) : partialShear2 ∅ y Z = Z := by
  funext ⟨β, b⟩
  cases b <;> simp [partialShear2]

theorem partial_shear_univ (y : ι → IntegerSequence) (Z : IsPlaneNorm dep → IntegerProcess) :
    partialShear2 Finset.univ y Z = survives dep y Z := by
  funext ⟨β, b⟩
  cases b <;> simp [partialShear2, survives]

theorem partial_shear_insert {s : Finset (SignedDigitExpansion dep)} {β : SignedDigitExpansion dep} (hβ : β ∉ s) (y : ι →
    IntegerSequence) (Z : IsPlaneNorm dep → IntegerProcess) :
    partialShear2 (insert β s) y Z = TransvectionCancel.shearMatrix (β, false) (β, true) (y (SignedDigitExpansion.slot β))
        (partialShear2 s y Z) := by
  funext ⟨γ, b⟩
  cases b
  · by_cases hγ : γ = β
    · simp [partialShear2, TransvectionCancel.shearMatrix, hγ, hβ]
    · simp [partialShear2, TransvectionCancel.shearMatrix, hγ]
  · simp [partialShear2, TransvectionCancel.shearMatrix]

theorem shear_induction {P : (IsPlaneNorm dep → IntegerProcess) → Prop} {y : ι → IntegerSequence} {Z : IsPlaneNorm dep →
    IntegerProcess} (base : P Z)
    (step : ∀ V β, P V → P (TransvectionCancel.shearMatrix (β, false) (β, true) (y (SignedDigitExpansion.slot β)) V)) :
        P (survives dep y Z) := by
  rw [← partial_shear_univ]
  induction (Finset.univ : Finset (SignedDigitExpansion dep)) using Finset.induction_on with
  | empty => rwa [partial_shear_empty]
  | insert β s hβ ih => exact partial_shear_insert hβ y Z ▸ step _ β ih

def shearAddHom2 {A : Type} [CommRing A] (y : ι → A) : (IsPlaneNorm dep → A) →+ (IsPlaneNorm dep → A) where
  toFun := survives dep y
  map_zero' := by
    funext ⟨β, b⟩
    cases b <;> simp [survives]
  map_add' v w := by
    funext ⟨β, b⟩
    cases b
    · simp only [survives, Pi.add_apply, smul_eq_mul]
      ring
    · rfl

theorem shear_add_hom_surjective {A : Type} [CommRing A] (y : ι → A) : Function.Surjective (shearAddHom2 (dep := dep) y) := fun v =>
  ⟨survives dep (-y) v, by
    funext ⟨β, b⟩
    cases b <;> simp [shearAddHom2, survives]⟩

end Frames

section Weights
variable {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {n : ℕ}

theorem level_lt_of_pos (hd : ∀ l, dep l ≤ n) (β : SignedDigitExpansion dep) : SignedDigitExpansion.depth3 β < n :=
    lt_of_lt_of_le β.2 (hd _)

def depthIndex (hd : ∀ l, dep l ≤ n) (β : SignedDigitExpansion dep) : Fin n := ⟨SignedDigitExpansion.depth3 β, level_lt_of_pos hd β⟩

def pairedWeight (s t : SignedDigitExpansion dep → ℝ≥0) (α : IsPlaneNorm dep) : ℝ≥0 := if α.2 then t α.1 else s α.1

theorem wt_eq_block_level_weights (hd : ∀ l, dep l ≤ n) (s t : SignedDigitExpansion dep → ℝ≥0) :
    wt dep (n := n) s t = blockLevelWeights (fun α => depthIndex hd α.1) (pairedWeight s t) := by
  funext q
  simp [wt, blockLevelWeights, levelWeight, depthIndex, pairedWeight, Fin.ext_iff]

theorem wt_apply_false (hd : ∀ l, dep l ≤ n) (s t : SignedDigitExpansion dep → ℝ≥0) (β : SignedDigitExpansion dep) (j : Fin n) :
    wt dep s t ((β, false), j) = levelWeight (depthIndex hd β) (s β) j := by
  simp [wt_eq_block_level_weights hd, blockLevelWeights, pairedWeight]

theorem wt_apply_true (hd : ∀ l, dep l ≤ n) (s t : SignedDigitExpansion dep → ℝ≥0) (β : SignedDigitExpansion dep) (j : Fin n) :
    wt dep s t ((β, true), j) = levelWeight (depthIndex hd β) (t β) j := by
  simp [wt_eq_block_level_weights hd, blockLevelWeights, pairedWeight]

theorem wt_add (s s' t t' : SignedDigitExpansion dep → ℝ≥0) : wt dep (n := n) (s + s') (t + t') = wt dep s t + wt dep s' t' := by
  funext q
  simp only [wt, Pi.add_apply]
  split_ifs <;> simp

theorem wt_smul (ξ : ℝ≥0) (s t : SignedDigitExpansion dep → ℝ≥0) : wt dep (n := n) (ξ • s) (ξ • t) = ξ • wt dep s t := by
  funext q
  simp only [wt, Pi.smul_apply]
  split_ifs <;> simp

theorem wt_eq_zero_iff (hd : ∀ l, dep l ≤ n) {s t : SignedDigitExpansion dep → ℝ≥0} : wt dep (n := n) s t = 0 ↔ s = 0 ∧ t = 0 := by
  refine ⟨fun h => ⟨funext fun β => ?_, funext fun β => ?_⟩, ?_⟩
  · simpa [wt_apply_false hd, levelWeight] using congrFun h ((β, false), depthIndex hd β)
  · simpa [wt_apply_true hd, levelWeight] using congrFun h ((β, true), depthIndex hd β)
  · rintro ⟨rfl, rfl⟩
    funext q
    simp [wt]

def depthOneCoord (ϖ : ι) (h1 : dep ϖ = 1) : SignedDigitExpansion dep := ⟨(ϖ, 0), show 0 < dep ϖ by omega⟩

theorem slot_eq_iff_eq_depth_one_coord {ϖ : ι} (h1 : dep ϖ = 1) {β : SignedDigitExpansion dep} :
    SignedDigitExpansion.slot β = ϖ ↔ β = depthOneCoord ϖ h1 := by
  obtain ⟨⟨l, j⟩, hj⟩ := β
  change l = ϖ ↔ _
  constructor
  · rintro rfl
    have hj' : j < dep l := hj
    have : j = 0 := by omega
    subst this
    rfl
  · intro e
    exact congrArg (fun b : SignedDigitExpansion dep => b.1.1) e

theorem wt_of_depth_one_slot_indicator (hd : ∀ l, dep l ≤ n) {ϖ : ι} (h1 : dep ϖ = 1) {s : SignedDigitExpansion dep → ℝ≥0}
    (hs : ∀ β, s β = if SignedDigitExpansion.slot β = ϖ then 1 else 0) :
    wt dep (n := n) s 0 = fun p => if p.1 = (depthOneCoord ϖ h1, false) then levelWeight (depthIndex hd
        (depthOneCoord ϖ h1)) 1 p.2 else 0 := by
  funext ⟨⟨β, b⟩, j⟩
  cases b
  · by_cases hβ : β = depthOneCoord ϖ h1 <;> simp [wt_apply_false hd, hs, slot_eq_iff_eq_depth_one_coord h1, hβ, levelWeight]
  · simp [wt]

end Weights

theorem small_smul_of_log_budget_eq_zero {R : GrowthScale} {X : IntegerProcess} (h : R.BoxLaw X R.logSquaredScale)
    {u : IntegerSequence} (hu : R.ExpBounded u)
    (h0 : R.budget (fun i => Real.log (max 1 |(u i : ℝ)|)) = 0) : R.Small2 (u • X) := fun ε hε => by
  refine TransvectionCancel.imported_below_smul h.le_ack_five_factorial_add _ ?_
  filter_upwards [CoordinateModels.PairedCoordinateShears2.eventually_scaled_size_le_exp
      (CoordinateModels.PairedCoordinateShears2.tendsto_log_size_div_scale hu) (h0.trans_lt hε),
    GrowthScale.tendsto_scale_atTop.eventually_ge_atTop 1] with i hi hIndexJ
  refine le_trans ?_ hi
  rw [mul_assoc]
  exact le_mul_of_one_le_left (by positivity) hIndexJ

end ArithmeticCore.G
