/- Reading edition
Expands a theta constant of a block-extended period matrix with an extended characteristic
as a sum over integers of exponential factors times lower-genus theta series at shifted
arguments.
-/

module
public import P.AbelianHeights.S.SiegelBlockExtension
public import P.AbelianHeights.T.ThetaSeriesSummability

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.BoundedDifferenceChartEquations

open Matrix Complex

variable {g M : ℕ}

private theorem snoc_blockExtend_quadratic (τ : Matrix (Fin g) (Fin g) ℂ) (w : Fin g → ℂ) (σ : ℂ)
    (u : Fin g → ℂ) (v : ℂ) :
    Fin.snoc (α := fun _ => ℂ) u v ⬝ᵥ blockExtendMatrix τ w σ *ᵥ Fin.snoc (α := fun _ => ℂ) u v =
      u ⬝ᵥ τ *ᵥ u + 2 * v * (u ⬝ᵥ w) + σ * v ^ 2 := by
  simp only [dotProduct, mulVec, Fin.sum_univ_castSucc, blockExtendMatrix, Matrix.of_apply, Fin.snoc_castSucc,
    Fin.snoc_last, Fin.lastCases_castSucc, Fin.lastCases_last, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  have h1 : ∀ x, v * (w x * u x) = u x * (w x * v) := fun x => by ring
  have h2 : ∀ i, 2 * v * (u i * w i) = u i * (w i * v) + u i * (w i * v) := fun i => by ring
  simp only [h1, h2, Finset.sum_add_distrib]
  ring

private theorem snoc_dotProduct_snoc (u a : Fin g → ℂ) (v b : ℂ) :
    Fin.snoc (α := fun _ => ℂ) u v ⬝ᵥ Fin.snoc (α := fun _ => ℂ) a b = u ⬝ᵥ a + v * b := by
  simp [dotProduct, Fin.sum_univ_castSucc]

theorem thetaConstant_blockExtend_eq_tsum (hM : 0 < M) {τ : Matrix (Fin g) (Fin g) ℂ} {w : Fin g → ℂ} {σ : ℂ}
    (h : sourceSiegel (blockExtendMatrix τ w σ)) (c : ThetaCharacteristic g M) (e e' : Fin M) :
    thetaConstant M (blockExtendMatrix τ w σ) (extendCharacteristic c e e') =
      ∑' k : ℤ, cexp (Real.pi * I * σ * ((k : ℂ) + ((e : ℕ) : ℂ) / M) ^ 2 +
          2 * Real.pi * I * ((k : ℂ) + ((e : ℕ) : ℂ) / M) * ((e' : ℕ) : ℂ) / M) *
        thetaSeries M τ (((k : ℂ) + ((e : ℕ) : ℂ) / M) • w) c := by
  rw [thetaConstant, thetaSeries, ← (Fin.snocEquiv fun _ => ℤ).tsum_eq, Summable.tsum_prod]
  · refine tsum_congr fun k => ?_
    rw [thetaSeries, ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    simp only [← Complex.exp_add]
    congr 1
    set v : ℂ := (k : ℂ) + ((e : ℕ) : ℂ) / M
    set u : Fin g → ℂ := fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M
    have hu : (fun j => (((Fin.snocEquiv fun _ => ℤ) (k, n) j : ℤ) : ℂ) + (((extendCharacteristic c e e').1 j : ℕ) : ℂ) / M) =
        Fin.snoc (α := fun _ => ℂ) u v := by
      funext j
      refine Fin.lastCases ?_ (fun i => ?_) j <;> simp [Fin.snocEquiv, extendCharacteristic, u, v]
    have hb : (fun j => (0 : Fin (g + 1) → ℂ) j + (((extendCharacteristic c e e').2 j : ℕ) : ℂ) / M) =
        Fin.snoc (α := fun _ => ℂ) (fun j => ((c.2 j : ℕ) : ℂ) / M) (((e' : ℕ) : ℂ) / M) := by
      funext j
      refine Fin.lastCases ?_ (fun i => ?_) j <;> simp [extendCharacteristic]
    have hz : (fun j => (v • w) j + ((c.2 j : ℕ) : ℂ) / M) = v • w + fun j => ((c.2 j : ℕ) : ℂ) / M := rfl
    rw [hu, hb, hz, snoc_blockExtend_quadratic, snoc_dotProduct_snoc, dotProduct_add, dotProduct_smul,
      smul_eq_mul]
    ring
  · obtain hs := (ArithmeticCore.AbelianHeights2.summable_norm_weighted_term 0 h (fun j =>
      (((extendCharacteristic c e e').1 j : ℕ) : ℝ) / M)
      fun j => (((extendCharacteristic c e e').2 j : ℕ) : ℂ) / M).of_norm
    refine (hs.comp_injective (Fin.snocEquiv fun _ => ℤ).injective).congr fun p => ?_
    simp [ArithmeticCore.AbelianHeights2.multisetMonomial, ArithmeticCore.AbelianHeights2.thetaExpTerm]

end ArithmeticCore.AbelianHeights2.BoundedDifferenceChartEquations
