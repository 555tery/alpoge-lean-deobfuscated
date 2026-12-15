/- Reading edition
Defines the block extension of a period matrix by a column w and corner σ, and the
extension of characteristics. For large real t, the extension with σ = tI stays in the
Siegel domain.
-/

module
public import P.AbelianHeights.T.ThetaFramesAndRelativeHeights

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.BoundedDifferenceChartEquations

open Matrix Complex

variable {g M : ℕ}

def blockExtendMatrix (τ : Matrix (Fin g) (Fin g) ℂ) (w : Fin g → ℂ) (σ : ℂ) : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ :=
  Matrix.of fun i j => Fin.lastCases (motive := fun _ => ℂ) (Fin.lastCases (motive := fun _ => ℂ) σ w j)
    (fun i' => Fin.lastCases (motive := fun _ => ℂ) (w i') (fun j' => τ i' j') j) i

def extendCharacteristic (c : ThetaCharacteristic g M) (e e' : Fin M) : ThetaCharacteristic (g + 1) M :=
  (Fin.lastCases (motive := fun _ => Fin M) e c.1, Fin.lastCases (motive := fun _ => Fin M) e' c.2)

theorem eventually_siegel_block_extension {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : sourceSiegel τ) (w : Fin g → ℂ) :
    ∀ᶠ t : ℝ in Filter.atTop, sourceSiegel (blockExtendMatrix τ w (t * I)) := by
  classical
  set Y : Matrix (Fin g) (Fin g) ℝ := τ.map im with hYDef
  set v : Fin g → ℝ := fun i => (w i).im
  have hY : Y.PosDef := hτ.2
  have hYSymm : Yᵀ = Y := by rw [hYDef, ← transpose_map, hτ.1.eq]
  set u : Fin g → ℝ := Y⁻¹ *ᵥ v with huEq
  have hYMulVecU : Y *ᵥ u = v := by
    rw [huEq, mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det Y).mp hY.isUnit), one_mulVec]
  filter_upwards [Filter.eventually_gt_atTop (v ⬝ᵥ u)] with t ht
  have hsymm : (blockExtendMatrix τ w (t * I)).IsSymm := by
    refine IsSymm.ext fun i j => ?_
    induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
      simp [blockExtendMatrix, hτ.1.apply]
  refine ⟨hsymm, posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun x hx => ?_⟩⟩
  · refine IsHermitian.ext fun i j => ?_
    simpa using congrArg Complex.im (hsymm.apply i j)
  set x' : Fin g → ℝ := fun i => x (Fin.castSucc i)
  set a : ℝ := x (Fin.last g)
  have hImagQuadraticForm : star x ⬝ᵥ ((blockExtendMatrix τ w (t * I)).map im *ᵥ x) =
      x' ⬝ᵥ (Y *ᵥ x') + a * (x' ⬝ᵥ v) + a * (v ⬝ᵥ x') + t * a ^ 2 := by
    simp [dotProduct, mulVec, Fin.sum_univ_castSucc, blockExtendMatrix, Y, v, x', a, Finset.mul_sum, mul_add,
      Finset.sum_add_distrib]
    have hc : ∀ i, x (Fin.last g) * (x i.castSucc * (w i).im) = x i.castSucc * ((w i).im * x (Fin.last g)) :=
      fun i => by ring
    simp only [hc]
    ring
  have hDotMulVecEq : u ⬝ᵥ (Y *ᵥ x') = v ⬝ᵥ x' := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hYSymm, hYMulVecU]
  have hsq : (x' + a • u) ⬝ᵥ (Y *ᵥ (x' + a • u)) =
      x' ⬝ᵥ (Y *ᵥ x') + a * (x' ⬝ᵥ v) + a * (v ⬝ᵥ x') + a ^ 2 * (v ⬝ᵥ u) := by
    rw [mulVec_add, mulVec_smul, hYMulVecU, dotProduct_add, add_dotProduct, add_dotProduct, dotProduct_smul,
      smul_dotProduct, smul_dotProduct, dotProduct_smul, hDotMulVecEq, dotProduct_comm u v]
    simp only [smul_eq_mul]
    ring
  have hnn : 0 ≤ (x' + a • u) ⬝ᵥ (Y *ᵥ (x' + a • u)) := by
    simpa using hY.posSemidef.dotProduct_mulVec_nonneg (x' + a • u)
  rw [hImagQuadraticForm]
  by_cases h0 : a = 0
  · have hXPrimeNeZero : x' ≠ 0 := by
      intro h
      apply hx
      funext i
      induction i using Fin.lastCases with
      | last => exact h0
      | cast i => exact congrFun h i
    have hpos := hY.dotProduct_mulVec_pos hXPrimeNeZero
    simp only [star_trivial] at hpos
    simpa [h0] using hpos
  · have hpos : 0 < (t - v ⬝ᵥ u) * a ^ 2 := mul_pos (sub_pos.mpr ht) (by positivity)
    nlinarith [hsq, hnn, hpos]

end ArithmeticCore.AbelianHeights2.BoundedDifferenceChartEquations
