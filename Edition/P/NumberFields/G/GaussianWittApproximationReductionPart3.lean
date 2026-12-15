/- Reading edition
Derives Gaussian Witt action approximation from torus operator expansions, product action
construction, sheared frame validity, cone decomposition, and indicator eigen estimates.
-/

import P.NumberFields.G.GaussianWittApproximationCriteriaPart3

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.CMFieldProperties2.GaussianWittApproximation
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm AuxiliaryTheory.CoordinateModels
    AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate ArithmeticCore.NumberFields MetricCone

theorem gaussian_approximation_reduction : GaussianApproximationReduction := by
  intro hGrowth hExistsLift hGroundFamily hSplit hSplitInput2 p _ _ W n ζ ξ κ l ι _ _ dep E s hp hDepthPos hC hE
  have hj : ∀ β : WittPolynomials.CoordIndex dep, coordLevel dep β < n := fun β => lt_of_lt_of_le β.2 (hDepthPos β.1.1)
  obtain ⟨b, hb⟩ := hC.action (coordLevel dep) hj E hE
  let d : GaussianFiltrationData ζ κ (coordLevel dep) E := ⟨hC.exact, hj, hE, b⟩
  choose c₁ hc₁ using fun β : WittPolynomials.CoordIndex dep => hGrowth p (b.X β) (b.size2 β) hp
  let frobIter : (ι → ResidueClosureWittVectors p) → ι → ResidueClosureWittVectors p := fun y i =>
      (WittVector.frobenius)^[dep i - 1] (y i)
  choose c₂ hc₂ using fun q : WittPolynomials.CoordIndex dep × s => hb q.1 (frobIter q.2.1 q.1.1.1)
  obtain ⟨C, hCBound⟩ := (Set.finite_range (Sum.elim c₁ c₂)).bddAbove
  have hK₁ : ∀ β, c₁ β ≤ ⌈C⌉₊ := fun β => (hCBound ⟨Sum.inl β, rfl⟩).trans (Nat.le_ceil C)
  have hK₂ : ∀ q, c₂ q ≤ ⌈C⌉₊ := fun q => (hCBound ⟨Sum.inr q, rfl⟩).trans (Nat.le_ceil C)
  refine ⟨d, Fintype.card (WittPolynomials.CoordIndex dep) * ⌈C⌉₊, ?_⟩
  filter_upwards [eventually_all.2 hc₁, eventually_all.2 hc₂] with D hDFirst hDSecond
  choose u hu using hDFirst
  let u' : ∀ β, WittOperatorExpansion (d.shearedGrading β) D (⌈C⌉₊ : ℕ) := fun β => (u β).mono (hK₁ β)
  obtain ⟨w, hw⟩ := hExistsLift p W n ζ κ (coordLevel dep) E d D ⌈C⌉₊ u'
  refine ⟨w, fun y hy x hx T a => ?_⟩
  have hsplit := hSplit p W n ζ ξ κ dep E (frobIter y) hj hC.spanningFamily hE (hGroundFamily p dep (frobIter y))
  have hPowPos : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) D
  have ht : ∀ β, IsEigen ((u' β).U (x β)).1 (d.shearedGrading β 0).up
      (ξ E (blockPairRow β (frobIter y β.1.1)) (Pi.single ((), ⟨β.1.2, hj β⟩) 1)) ((⌈C⌉₊ : ℕ) / (p : ℝ) ^ D) := by
    intro β
    have hn := (approx_unitAction_iff.1 (hDSecond ⟨β, y, hy⟩ (x β) (hx β))).1
    rw [← hu β (x β)] at hn
    exact hn.mono (div_le_div_of_nonneg_right (hK₂ _) hPowPos.le)
  have hSplitSpec := hSplitInput2 p W n ζ κ (coordLevel dep) E d D _ u' x _ (shearedIndicatorCone ξ E
      (frobIter y)) _ hsplit.1 hsplit.2 ht T
  have hcard : (T.card : ℝ) * ((⌈C⌉₊ : ℕ) / (p : ℝ) ^ D) ≤
      ((Fintype.card (WittPolynomials.CoordIndex dep) * ⌈C⌉₊ : ℕ) : ℝ) / (p : ℝ) ^ D := by
    rw [Nat.cast_mul, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Finset.card_le_univ T)) (by positivity)
  have key := hSplitSpec.mono hcard a
  rw [hw x]
  simp only [stageSubmodule2, mul_one]
  exact key

end ArithmeticCore.NumberFields.CMFieldProperties2.GaussianWittApproximation
