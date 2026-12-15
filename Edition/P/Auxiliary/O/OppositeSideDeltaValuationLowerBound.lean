/- Reading edition
Combines asymptotic tensor-power restriction with a quantitative lower bound for split
tensor triples to prove flat asymptotically monotone valuations are at least (4 − ε) log
|Q| on approximations to half the opposite-side delta.
-/

module

public import P.Auxiliary.L.LabeledTensorValuationGridBounds
public import P.Auxiliary.W.WeightedEdgeDiagonalTensorBounds
public import P.Auxiliary.A.AsymptoticRestrictionMonotone
public import P.Auxiliary.G.GridTensorsInFlatPlanes
import P.Auxiliary.T.ThreeStepConeAsymptoticRestriction
import P.Auxiliary.R.RationalSplittingOfHalfIndicator

@[expose] public section

open Finset Filter Topology

namespace AuxiliaryTheory

open TensorWordExpansion ThreeStepRestriction

private theorem val_le_of_asympRestricts_tensorPow {Λ : Type} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] {X Y₁ Y₂ : Λ → Type}
    [∀ v, Fintype (X v)] [∀ v, Fintype (Y₁ v)] [∀ v, Fintype (Y₂ v)] {S : (∀ v, X v) → ℚ} {T₁ : (∀ v, Y₁ v) → ℚ}
    {T₂ : (∀ v, Y₂ v) → ℚ} {F : TensorValuation Λ} (hF : F.asympMonotoneAll) (h₁ : Integral T₁ ∧ T₁ ≠ 0) (h₂ : Integral T₂ ∧ T₂ ≠ 0)
    {a β : ℕ} (h : AsympRestricts GrowthClass.allFunctions S (tensor2 (scale2 a T₁) (scale2 β T₂))) :
    F.val (mkLabeled S id) ≤ a * F.val (mkLabeled T₁ id) + β * F.val (mkLabeled T₂ id) := by
  rw [← F.pow, ← F.pow]
  exact (TensorValuation.AsympMonotone.le' hF ((h₁.1.scale2 _).tensor2 (h₂.1.scale2 _)) (tensor_ne_zero
      (tensorPow_ne_zero h₁.2 _) (tensorPow_ne_zero h₂.2 _)) h id).trans
    (F.val_prod_le_add ..)

private theorem split_flat_val_lower_bound {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q] {m q ρ β : ℕ} {ε e b c : ℝ}
    {L : Fin 3 → (CellSide → Q) → ℚ} (hL : Split2 L e b) (hSmallProduct2 : 3 ^ (ρ + 2) * e ^ ρ * b ^ 2 ≤ 1 / 2)
    (hb : GluingValuationBound ε m q) (hm : 0 < m) (hε : 0 ≤ ε) (hu : Real.log 2 ≤ ε * Real.log (Fintype.card Q))
    (hβ : secondaryExponentRate ε m q (ρ + 2) + 1 ≤ β) (F : Flat) (hF : F.asympMonotoneAll)
    (hc₁ : ∀ D : (CellSide → Q) → ℚ, (F.comap2 extendedGridEmbedding).val (mkLabeled (gradedFamily m D) id) ≤
        F.val (mkLabeled D signedBasisVector) + c)
    (hc₂ : ∀ u : ℝ, 0 ≤ u → (F.comap2 extendedGridEmbedding).val (mkLabeled (weightedEdgeTensor
        (offDiagonalPairs m) pairDist u) id) ≤ u + c) :
    (8 * m + 8 * √2 * q) * (ρ + 2 : ℕ) * Real.log (Fintype.card Q) ≤
      (2 * m + 1) * (F.val (mkLabeled (L 0) signedBasisVector) + c) + β * (Real.log (Fintype.card Q) + c) := by
  obtain ⟨D, hint, hD0, hD⟩ := exists_integral_nonzero_equiv (L 0)
  have h₁ : Integral (gradedFamily m D) ∧ gradedFamily m D ≠ 0 := ⟨integral_gridSum hint, gridSum_ne_zero hm hD0⟩
  have h₂ := And.intro (integral_weighted_edge_tensor (E := offDiagonalPairs m) (len := pairDist) (ρ := Real.log (Fintype.card Q)))
    (weighted_edge_tensor_ne_zero (len := pairDist) (ρ := Real.log (Fintype.card Q)) (offDiagonalPairs_nonempty hm))
  have hle := asympRestricts_of_cone_bounds hL hSmallProduct2 (fun h k hh =>
      glued_val_le_of_comparison hb hm hh hε hu L fun G y => (hD _ G y).ge) h₁ h₂ hε hm hβ
  have hGridComap := val_le_of_asympRestricts_tensorPow (F := F.comap2 extendedGridEmbedding)
      (TensorValuation.AsympMonotone.comap2 hF extendedGridEmbedding) h₁ h₂ hle
  have hFunctionSpaceResult := lineDiagonal_lower_bound (A := Fin (ρ + 2) → Q) (B := Fin ((ρ + 2) * q) → Q) hm F
  have h1 := mul_le_mul_of_nonneg_left (hc₁ D) (2 * m + 1).cast_nonneg
  have h2 := mul_le_mul_of_nonneg_left (hc₂ _ (Real.log_natCast_nonneg (Fintype.card Q))) β.cast_nonneg
  rw [hD] at h1
  simp only [Fintype.card_pi, prod_const, card_univ, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at hFunctionSpaceResult
  push_cast at *
  linarith

theorem flat_val_approx_oppositeSideDelta_ge (K ε : ℝ) (hε : 0 < ε) : ∃ q₀ : ℕ, ∀ (Q : Type) [Fintype Q] [DecidableEq Q],
    q₀ ≤ Fintype.card Q → ∀ F : Flat, F.asympMonotoneAll → ∀ (D : (CellSide → Q) → ℚ) (Z : (CellSide → Q) → ℤ),
      (∀ z, |(oppositeSideDelta Q z : ℝ) / 2 - D z - Z z| ≤ 1 / (Fintype.card Q : ℝ) ^ 6) →
      (∀ z, |(D z : ℝ)| ≤ (Fintype.card Q : ℝ) ^ K) →
      (4 - ε) * Real.log (Fintype.card Q) ≤ F.val (mkLabeled D signedBasisVector) := by
  set ρ := 2 * (⌈K⌉₊ + 7) + 1 with hρ
  set ε' := ε / (10 * (ρ + 2 : ℕ)) with hε'
  have hε0 : 0 < ε' := by positivity
  obtain ⟨m, ⟨q, hb⟩, hm, hEventualAtM⟩ := ((eventually_val_glued_tensor_le hε0).and ((eventually_gt_atTop 0).and
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop (7 / ε)))).exists
  obtain ⟨c, hc⟩ := exists_uniform_grid_bounds hm
  set β := ⌈secondaryExponentRate ε' m q (ρ + 2) + 1⌉₊
  have hLogTendsto : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨q₀, hq₀⟩ := eventually_atTop.1 ((eventually_ge_atTop (2 * 3 ^ (ρ + 2))).and
    ((hLogTendsto.eventually_ge_atTop (Real.log 2 / ε')).and (hLogTendsto.eventually_ge_atTop ((2 * m + 1 + β) * c))))
  refine ⟨q₀, fun Q _ _ hQ F hF D Z hE hD => ?_⟩
  obtain ⟨hcard, hQAux, hconst⟩ := hq₀ _ hQ
  have hTwoLeCardQ : 2 ≤ Fintype.card Q := (Nat.le_mul_of_pos_right 2 (by positivity)).trans hcard
  have : Nonempty Q := Fintype.card_pos_iff.1 (by omega)
  have hD' : ∀ z, |(D z : ℝ)| ≤ (Fintype.card Q : ℝ) ^ ⌈K⌉₊ := fun z => (hD z).trans <| by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast one_le_two.trans hTwoLeCardQ) (Nat.le_ceil K)
  have key := split_flat_val_lower_bound (split_satisfies_bounds hTwoLeCardQ hE hD') (power_constant_le_half
      (by exact_mod_cast hcard)) hb hm hε0.le
    ((div_le_iff₀' hε0).1 hQAux) (Nat.le_ceil _) F hF ((hc F).1 Q) (hc F).2
  have hScaledValEq : F.val (mkLabeled (indeterminateValues2 D Z 0) signedBasisVector) =
      F.val (mkLabeled D signedBasisVector) := F.smul two_ne_zero D signedBasisVector
  have hEpsilonExpressionEq : secondaryExponentRate ε' m q (ρ + 2) = (8 * m + 8 * √2 * q) * (ρ + 2 : ℕ) - 8 * m + ε * m := by
    rw [secondaryExponentRate, hε']
    field_simp
    ring
  have hβ : (β : ℝ) ≤ secondaryExponentRate ε' m q (ρ + 2) + 2 :=
    (Nat.ceil_lt_add_one (add_nonneg (secondaryExponentRate_nonneg hε0.le (by omega)) zero_le_one)).le.trans_eq (by ring)
  have hu : 0 ≤ Real.log (Fintype.card Q) := Real.log_natCast_nonneg _
  rw [hScaledValEq, ← hρ] at key
  generalize Real.log (Fintype.card Q) = u at *
  have h1 := mul_le_mul_of_nonneg_right hβ hu
  have h2 := mul_le_mul_of_nonneg_right ((div_le_iff₀ hε).1 hEventualAtM) hu
  rw [hEpsilonExpressionEq] at h1
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 2 * m + 1)
  linarith [mul_nonneg hε.le hu]

end AuxiliaryTheory
