/- Reading edition
Shows that symmetric power images of monotone submodule families depend only on the first
row up to scaling and computes their behavior under shift matrices.
-/

module

public import P.Auxiliary.S.SymmetricPowersAndProjectiveCharts
public import P.Auxiliary.C.CoordinateFiltrationsAndSupportBounds
import P.Auxiliary.G.GradedSaturationAndSymmetricPowers
import P.Auxiliary.L.LowerTriangularSigmaTensorInvariance

@[expose] public section

open Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone
namespace LocalModels
namespace BoundIndependence
open SubmoduleModel SubmoduleModel.Sub
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {g g' : Matrix (Fin 2) (Fin 2) K} {X X' : ℕ → M.Sub Unit}

def filteredWindow (g : Matrix (Fin 2) (Fin 2) K) (X : ℕ → M.Sub Unit) (e : ℕ) : M.Sub (Fin e) :=
  (productSub fun j : Fin e => X j).map (symPowMatrix g e)

theorem map_symPow_eq_comap_inv (hg : g.det ≠ 0) {e : ℕ} (A : M.Sub (Fin e)) :
    A.map (symPowMatrix g e) = A.comap2 (symPowMatrix g⁻¹ e) :=
  map_eq_comap_of_inverse (by rw [← symPowMatrix_mul, Matrix.nonsing_inv_mul g hg.isUnit, symPowMatrix_one])
    (by rw [← symPowMatrix_mul, Matrix.mul_nonsing_inv g hg.isUnit, symPowMatrix_one]) A

theorem symPowFamily_top (hg : g.det ≠ 0) (hX : ∀ j, X j = ⊤) (e : ℕ) : filteredWindow g X e = ⊤ := by
  simp only [filteredWindow, hX, sigmaTensor_top, map_symPow_eq_comap_inv hg, comap_top2]

private theorem symPowMatrix_eq_zero_of_lt {u : Matrix (Fin 2) (Fin 2) K} (hu : u 0 1 = 0) {e : ℕ} {i j : Fin e} (h : i < j) :
    symPowMatrix u e i j = 0 := by
  rw [symPowMatrix, linearForm, hu, C_0, add_zero, mul_pow, ← C_pow, mul_assoc, coeff_C_mul, coeff_X_pow_mul',
    ite_eq_right (not_le.2 (show (i : ℕ) < j from h)), mul_zero]

private theorem symPowFamily_le_of_row_smul (hg : g.det ≠ 0) {c : K} (h : g' 0 = c • g 0) (hX : Monotone X) (e : ℕ) :
    filteredWindow g' X e ≤ filteredWindow g X e := by
  have eq : g' = g' * g⁻¹ * g := (Matrix.nonsing_inv_mul_cancel_right _ _ hg.isUnit).symm
  have hu : (g' * g⁻¹) 0 1 = 0 := by
    have := congrFun (congrFun (Matrix.mul_nonsing_inv g hg.isUnit) 0) 1
    rw [Matrix.mul_apply] at this ⊢
    simp only [h, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, this]
    simp
  rw [filteredWindow, eq, symPowMatrix_mul, ← Sub.map_map2]
  exact Sub.map_mono2 _ (map_sigmaTensor_le_of_lowerTriangular (fun _ _ hij => hX hij) fun _ _ => symPowMatrix_eq_zero_of_lt hu)

theorem symPowFamily_eq_of_row_smul (hg : g.det ≠ 0) (hg' : g'.det ≠ 0) {c : K} (h : g' 0 = c • g 0) (hX : Monotone X) (e : ℕ) :
    filteredWindow g' X e = filteredWindow g X e := by
  have hc : c ≠ 0 := by
    rintro rfl
    exact hg' (Matrix.det_eq_zero_of_row_eq_zero 0 (congrFun (h.trans (zero_smul _ _))))
  exact le_antisymm (symPowFamily_le_of_row_smul hg h hX e) (symPowFamily_le_of_row_smul hg' (c :=
      c⁻¹) (by rw [h, inv_smul_smul₀ hc]) hX e)

private theorem shiftMatrix_action_cons_zero {e : ℕ} (y : Fin e → M.W) : act2 M.W (shiftMatrix (1 : K) 0 e) y = Fin.cons 0 y := by
  funext i
  simp only [arithmeticAction_apply, shiftMatrix, ite_self, add_zero]
  refine Fin.cases ?_ (fun i => ?_) i <;> simp [Fin.val_inj]

private theorem shiftMatrix_action_snoc_zero {e : ℕ} (y : Fin e → M.W) : act2 M.W (shiftMatrix (0 : K) 1 e) y = Fin.snoc y 0 := by
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp [arithmeticAction_apply, shiftMatrix, fun j : Fin e => j.2.ne']
  · simp [arithmeticAction_apply, shiftMatrix, Fin.val_inj]

private theorem sigmaTensor_cons_bot (h₀ : X' 0 = ⊥) (h : ∀ j, X' (j + 1) = X j) (e : ℕ) :
    (productSub fun j : Fin (e + 1) => X' j) = (productSub fun j : Fin e => X j).map (shiftMatrix 1 0 e) := by
  refine Sub.ext fun x => (mem_sigmaTensor_iff _ x).trans (Fin.forall_fin_succ.trans ?_)
  simp only [Sub.mem_map2, mem_sigmaTensor_iff, shiftMatrix_action_cons_zero, Fin.val_zero, Fin.val_succ, h₀, h]
  constructor
  · rintro ⟨hx₀, hx⟩
    have : x 0 = 0 := congrFun hx₀ ()
    exact ⟨Fin.tail x, hx, this ▸ Fin.cons_self_tail x⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨rfl, hy⟩

private theorem comap_sigmaTensor_snoc_zero (X : ℕ → M.Sub Unit) (e : ℕ) :
    (productSub fun j : Fin (e + 1) => X j).comap2 (shiftMatrix 0 1 e) = productSub fun j : Fin e => X j := by
  refine Sub.ext fun y => ?_
  simp only [Sub.mem_comap2, mem_sigmaTensor_iff, shiftMatrix_action_snoc_zero, Fin.forall_fin_succ', Fin.snoc_castSucc, Fin.snoc_last,
    Fin.val_castSucc]
  exact and_iff_left (Submodule.zero_mem _)

theorem symPowFamily_cons_bot (h₀ : X' 0 = ⊥) (h : ∀ j, X' (j + 1) = X j) (e : ℕ) :
    filteredWindow g X' (e + 1) = (filteredWindow g X e).map (shiftMatrix (g 0 0) (g 0 1) e) := by
  rw [filteredWindow, filteredWindow, sigmaTensor_cons_bot h₀ h, Sub.map_map2, Sub.map_map2,
      GradedSaturation.symPowMatrix_mul_shiftMatrix]
  simp

private theorem comap_symPowFamily_secondRow (hg : g.det ≠ 0) (e : ℕ) :
    (filteredWindow g X (e + 1)).comap2 (shiftMatrix (g 1 0) (g 1 1) e) = filteredWindow g X e := by
  have inv := fun j => congrFun (congrFun (Matrix.mul_nonsing_inv g hg.isUnit) 1) j
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at inv
  rw [filteredWindow, filteredWindow, map_symPow_eq_comap_inv hg, map_symPow_eq_comap_inv hg, comap_comap2,
      GradedSaturation.symPowMatrix_mul_shiftMatrix, inv, inv,
    ← comap_comap2, ← comap_sigmaTensor_snoc_zero X e]
  simp

theorem comap_symPowFamily_shiftMatrix (hg : g.det ≠ 0) {α β : K} (h : g 0 0 * β ≠ g 0 1 * α) (hX : Monotone X) (e : ℕ) :
    (filteredWindow g X (e + 1)).comap2 (shiftMatrix α β e) = filteredWindow g X e := by
  have det : (!![g 0 0, g 0 1; α, β] : Matrix (Fin 2) (Fin 2) K).det ≠ 0 := by
    rwa [Matrix.det_fin_two_of, sub_ne_zero]
  have row : (!![g 0 0, g 0 1; α, β] : Matrix (Fin 2) (Fin 2) K) 0 = (1 : K) • g 0 := by
    funext i
    fin_cases i <;> simp
  rw [← symPowFamily_eq_of_row_smul hg det row hX, ← symPowFamily_eq_of_row_smul hg det row hX]
  exact comap_symPowFamily_secondRow det e

end BoundIndependence
end LocalModels
end AuxiliaryTheory
