/- Reading edition
Combines three-point section bounds and filtration moment identities to express total
dimension defect as a squared norm difference and extract a small local defect by
averaging.
-/

module

public import P.Auxiliary.S.SupportFiltrationScores
public import P.PrimeCoordinates.B.BinomialCoefficientSpacesAndEvaluation
public import P.Auxiliary.P.PolynomialCoefficientActionsAndSupport

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.BinomialFiltrationBounds
open LocalModels FiniteRankModel MetricCone
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

theorem exists_restriction {c : ℕ → ℕ → ℝ} (hc : ∀ s d, 0 ≤ c s d) {T s₀ W : ℕ} (hW : 0 < W) (hT : s₀ + 2 * W ≤ T)
    {S : ℝ} (hS : ∑ t ∈ Finset.range T, ∑ s ∈ Finset.range (t + 1), c s (t + 1 - s) ≤ S) :
    ∃ a < W, ∃ u < W, (W : ℝ) ^ 2 * c (s₀ + a) (u + 1) ≤ S := by
  by_contra hcon
  push Not at hcon
  have ne : (Finset.range W).Nonempty := Finset.nonempty_range_iff.2 hW.ne'
  have h₁ : ∑ _a ∈ Finset.range W, ∑ _u ∈ Finset.range W, S <
      ∑ a ∈ Finset.range W, ∑ u ∈ Finset.range W, (W : ℝ) ^ 2 * c (s₀ + a) (u + 1) :=
    Finset.sum_lt_sum_of_nonempty ne fun a ha => Finset.sum_lt_sum_of_nonempty ne fun u hu =>
      hcon a (Finset.mem_range.1 ha) u (Finset.mem_range.1 hu)
  have h₂ : ∑ a ∈ Finset.range W, ∑ u ∈ Finset.range W, c (s₀ + a) (u + 1) ≤ S := by
    refine le_trans ?_ hS
    simp only [Finset.range_eq_Ico]
    rw [← Finset.sum_Ico_Ico_comm]
    calc ∑ a ∈ Finset.Ico 0 W, ∑ u ∈ Finset.Ico 0 W, c (s₀ + a) (u + 1)
        = ∑ s ∈ Finset.Ico s₀ (W + s₀), ∑ u ∈ Finset.range W, c s (u + 1) := by
          rw [← Finset.range_eq_Ico, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
      _ ≤ ∑ s ∈ Finset.Ico s₀ (W + s₀), ∑ t ∈ Finset.Ico s T, c s (t + 1 - s) := by
          refine Finset.sum_le_sum fun s hs => ?_
          have hs := Finset.mem_Ico.1 hs
          rw [Finset.sum_Ico_eq_sum_range]
          refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega : W ≤ T - s))
            fun u _ _ => hc _ _).trans_eq (Finset.sum_congr rfl fun u _ => ?_)
          rw [show s + u + 1 - s = u + 1 by omega]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico (by omega) (by omega))
          fun s _ _ => Finset.sum_nonneg fun t _ => hc _ _
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum] at h₁
  nlinarith [sq_nonneg (W : ℝ)]

structure FiltrationConfiguration (M : FiniteRankModel.{0} K) where
  x₀ : M.F
  x' : M.F
  x₁ : M.F
  R : ℕ
  hStepLeft2 : IsIntegerStep x₀ R
  boundedBy_dual : IsIntegerStep x' R
  hStepRight : IsIntegerStep x₁ R
  compl : ∀ m : ℤ, IsCompl (x₀.step m) (x'.step (1 - m))

namespace FiltrationConfiguration
variable (T : FiltrationConfiguration M)

def threeBranchMatrices (K : Type) [Field K] : Fin 3 → Matrix (Fin 2) (Fin 2) K := ![1, !![0, 1; 1, 0], !![1, -1; 0, 1]]

theorem det_cycle_matrix_ne_zero (v : Fin 3) : (threeBranchMatrices K v).det ≠
    0 := by fin_cases v <;> simp [threeBranchMatrices, Matrix.det_fin_two]

theorem chart_first_rows_pairwise_distinct : Pairwise fun v w => threeBranchMatrices K v 0 0 *
    threeBranchMatrices K w 0 1 ≠ threeBranchMatrices K v 0 1 * threeBranchMatrices K w 0 0 := by
  intro v w h
  fin_cases v <;> fin_cases w <;> simp_all [threeBranchMatrices]

theorem isIntegerStep_three_point (v : Fin 3) : IsIntegerStep (![T.x₀, T.x', T.x₁] v) T.R := by
  fin_cases v
  exacts [T.hStepLeft2, T.boundedBy_dual, T.hStepRight]

def exists_geometric_base_change : Data2 M 3 := ⟨threeBranchMatrices K, det_cycle_matrix_ne_zero,
    chart_first_rows_pairwise_distinct, ![T.x₀, T.x', T.x₁], fun _ => T.R, T.isIntegerStep_three_point⟩
def A (i : ℕ) : M.Sub Unit := T.x₀.step (T.R - i)
def A' (i : ℕ) : M.Sub Unit := T.x'.step (T.R - i)
def P (l : ℤ) : M.Sub Unit := T.x₁.step l

theorem monotone_A : Monotone T.A := fun i j h => T.x₀.anti (by gcongr)
theorem monotone_A_complement : Monotone T.A' := fun i j h => T.x'.anti (by gcongr)
theorem totalRadius_eq_three_mul : T.exists_geometric_base_change.degree2 = 3 * T.R := by simp [Data2.degree2,
    exists_geometric_base_change]

theorem inf_eq_bot_of_le_twice_radius {e i : ℕ} (he : e ≤ 2 * T.R) (hi : i < e) : T.A i ⊓ T.A' (e - 1 - i) = ⊥ := by
  have h := (T.compl (T.R - i)).inf_eq_bot
  rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at h
  refine le_bot_iff.1 ((inf_le_inf_left _ (T.x'.anti ?_)).trans h.le)
  have : e - 1 - i + i + 1 ≤ 2 * T.R := by omega
  have : ((e - 1 - i : ℕ) : ℝ) + i + 1 ≤ 2 * T.R := by exact_mod_cast this
  linarith

theorem firstMoment_add_eq_zero : T.x₀.mean2 + T.x'.mean2 = 0 := by
  have h₀ := T.hStepLeft2.state_comparison_of_same_subset
  have h' := T.boundedBy_dual.state_comparison_of_same_subset
  rw [← Finset.sum_range_reflect] at h'
  have sum : ∑ i ∈ Finset.range (2 * T.R), size2 (T.x₀.step (T.R - i)) +
      ∑ i ∈ Finset.range (2 * T.R), size2 (T.x'.step (T.R - (2 * T.R - 1 - i : ℕ))) = 2 * T.R * M.mass2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (g := fun _ => M.mass2) fun i hi => ?_]
    · simp
    · have hi := Finset.mem_range.1 hi
      have h := T.compl (T.R - i)
      have e : ((2 * T.R - 1 - i : ℕ) : ℝ) = 2 * T.R - 1 - i := by
        rw [Nat.sub_sub, Nat.cast_sub (by omega)]; push_cast; ring
      rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
        show 1 - ((T.R : ℝ) - i) = T.R - (2 * T.R - 1 - i) by ring, ← e] at h
      rw [← dim_sup_add_dim_inf, h.sup_eq_top, h.inf_eq_bot, dim_bot, add_zero, FiniteRankModel.mass2]
  linarith

theorem symPow_swap_action_eq_rev (e : ℕ) (y : Fin e → M.W) (i : Fin e) : act2 M.W (symPowMatrix
    (threeBranchMatrices K 1) e) y i = y i.rev := by
  rw [arithmeticAction_apply, Finset.sum_eq_single i.rev (fun j _ hj => ?_) (by simp)]
  · have : e - 1 - (e - (i + 1)) = i := by have := i.2; omega
    simp [symPowMatrix, linearForm, threeBranchMatrices, this]
  · have : (i : ℕ) ≠ e - 1 - j := fun h => hj (Fin.ext (by have := j.2; rw [Fin.val_rev]; omega))
    simp [symPowMatrix, linearForm, threeBranchMatrices, coeff_X_pow, this]

theorem binomialMatrix_mul_symPow_sub_one (e : ℕ) : binomialMatrix K e * symPowMatrix (threeBranchMatrices K 2) e = 1 := by
  ext j k
  have bas : PolynomialAction.right_independent_of_basis_change (threeBranchMatrices K 2) e k = (X - C 1) ^ (k :
      ℕ) := by simp [PolynomialAction.right_independent_of_basis_change, linearForm, threeBranchMatrices, sub_eq_add_neg]
  have h := PolynomialAction.sum_coeff_mul_eq_coeff_apply (taylor (1 : K))
      (PolynomialAction.degree_transformed_monomial_lt (threeBranchMatrices K 2) k.2) j
  have hTaylorEq : taylor (1 : K) (PolynomialAction.right_independent_of_basis_change (threeBranchMatrices K 2) e k) = X ^ (k : ℕ) := by
    rw [bas, taylor_pow, map_sub, taylor_X, taylor_C, add_sub_cancel_right]
  simp only [hTaylorEq, taylor_X_pow, C_1, coeff_X_add_one_pow] at h
  refine h.trans ?_
  simp [coeff_X_pow, Matrix.one_apply, Fin.val_inj]

theorem step_fiber_le_interpolation_bound (e : ℕ) : T.exists_geometric_base_change.product_le_sections e ≤
    coefficientSpace T.A T.A' T.P e T.R := by
  intro f hf
  have mem : ∀ v, ∃ y : Fin e → M.W, (∀ j : Fin e, y j ∈ toSubmodule2 ((T.exists_geometric_base_change.z v).step (T.R - j))) ∧
      act2 M.W (symPowMatrix (threeBranchMatrices K v) e) y = f := fun v => by
    obtain ⟨y, hy, h⟩ := iInf_le (fun v => (productSub fun j : Fin e =>
      (T.exists_geometric_base_change.z v).step (T.exists_geometric_base_change.R v - j)).map (symPowMatrix
          (T.exists_geometric_base_change.g v) e)) v hf
    exact ⟨y, (mem_sigmaTensor_iff _ _).1 hy, h⟩
  refine ⟨(mem_sigmaTensor_iff _ _).2 fun i => ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨y, hy, rfl⟩ := mem 0
    rw [show threeBranchMatrices K 0 = 1 from rfl, symPowMatrix_one, arithmeticAction_one_apply]
    exact hy i
  · obtain ⟨y, hy, rfl⟩ := mem 1
    rw [symPow_swap_action_eq_rev, show e - 1 - i = i.rev by rw [Fin.val_rev]; omega]
    exact hy i.rev
  · obtain ⟨y, hy, rfl⟩ := mem 2
    rw [SubmoduleModel.Sub.val_comap, SetLike.mem_coe, Submodule.mem_comap, arithmeticAction_comp_apply,
        binomialMatrix_mul_symPow_sub_one, arithmeticAction_one_apply]
    refine (mem_sigmaTensor_iff _ _).2 fun j => ?_
    rw [P, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
    exact hy j

def mapVector (s d : ℕ) : ℝ := size2 (T.P (T.R - s)) - size2 (Val T.A T.A' T.P (2 * T.R + d) (T.R - s))

theorem map_vector_nonneg (s d : ℕ) : 0 ≤ T.mapVector s d := sub_nonneg.2 (dim_mono (val_le_step _ _))

def sectionDefect (e : ℕ) : ℝ := ∑ j ∈ Finset.range e, size2 (T.x₁.step ((3 * T.R : ℕ) - j)) -
    size2 (T.exists_geometric_base_change.product_le_sections e)

theorem sectionDefect_nonneg_of_le_twice_radius {e : ℕ} (he : e ≤ 2 * T.R) : 0 ≤ T.sectionDefect e := by
  have := dim_mono (T.step_fiber_le_interpolation_bound e)
  rw [coefficientSpace_eq_bot_of_inf_eq_bot fun i hi => T.inf_eq_bot_of_le_twice_radius he hi, dim_bot] at this
  exact sub_nonneg.2 (this.trans (Finset.sum_nonneg fun _ _ => dim_nonneg _))

theorem sum_antidiagonal_le (t : ℕ) : ∑ s ∈ Finset.range t, T.mapVector s (t - s) ≤ T.sectionDefect (2 * T.R + t) := by
  have h := (dim_mono (T.step_fiber_le_interpolation_bound (2 * T.R + t))).trans
    (dim_coefficientSpace_le_sum_val T.monotone_A T.monotone_A_complement (fun i hi => T.inf_eq_bot_of_le_twice_radius le_rfl hi) t T.R)
  simp only [mapVector, Finset.sum_sub_distrib, sectionDefect, Finset.sum_range_add]
  refine sub_le_sub (le_add_of_nonneg_of_le (Finset.sum_nonneg fun _ _ => dim_nonneg _) (le_of_eq ?_)) h
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [P]
  congr 2
  push_cast
  ring

variable [Infinite K]

theorem sum_step_dims_eq_moments {z : M.F} {ρ : ℕ} (hz : IsIntegerStep z ρ) :
    ∑ e ∈ Finset.range (2 * ρ), ∑ j ∈ Finset.range (e + 1), size2 (z.step (ρ - j)) =
      (norm2 z ^ 2 + (2 * ρ + 1) * z.mean2 + ρ * (ρ + 1) * M.mass2) / 2 := by
  let D : Data2 M 1 := ⟨fun _ => 1, fun _ => by simp, Subsingleton.pairwise, fun _ => z, fun _ => ρ, fun _ => hz⟩
  have hp : ((1, 1) : K × K) ≠ 0 := by simp
  have hR : D.degree2 = ρ := by simp [Data2.degree2, D]
  have h := D.sum_dim_product_eq_norm_sq hp
  simp only [D.dim_product_eq_sum_steps hp, supportFiltration_eval_one D _ hp, hR, Fin.sum_univ_one] at h
  exact h

theorem sum_sectionDefect_eq_norm_sq_sub_half {q : K × K} (hq : q ≠ 0) :
    ∑ e ∈ Finset.range (2 * (3 * T.R)), T.sectionDefect (e + 1) = (norm2 T.x₁ ^ 2 -
        norm2 (T.exists_geometric_base_change.supportFiltration.eval2 q) ^ 2) / 2 := by
  have h := T.exists_geometric_base_change.sum_dim_product_eq_norm_sq hq
  have hm : ∑ v, (T.exists_geometric_base_change.z v).mean2 = T.x₁.mean2 := by
    rw [Fin.sum_univ_three]
    exact (congrArg (· + T.x₁.mean2) T.firstMoment_add_eq_zero).trans (zero_add _)
  rw [T.totalRadius_eq_three_mul, hm] at h
  simp only [sectionDefect, Finset.sum_sub_distrib]
  rw [h, sum_step_dims_eq_moments (T.hStepRight.mono (by omega : T.R ≤ 3 * T.R))]
  ring

theorem exists_window_entry_le_norm_gap {q : K × K} (hq : q ≠ 0) {s₀ W : ℕ} (hW : 0 < W) (hT : s₀ + 2 * W ≤ 4 * T.R) :
    ∃ a < W, ∃ u < W, (W : ℝ) ^ 2 * T.mapVector (s₀ + a) (u + 1) ≤ (norm2 T.x₁ ^ 2 -
        norm2 (T.exists_geometric_base_change.supportFiltration.eval2 q) ^ 2) / 2 := by
  refine exists_restriction T.map_vector_nonneg hW hT ?_
  rw [← T.sum_sectionDefect_eq_norm_sq_sub_half hq, show 2 * (3 * T.R) = 2 * T.R + 4 * T.R by ring, Finset.sum_range_add]
  refine le_add_of_nonneg_of_le (Finset.sum_nonneg fun e he => T.sectionDefect_nonneg_of_le_twice_radius (Finset.mem_range.1 he)) ?_
  exact Finset.sum_le_sum fun t _ => T.sum_antidiagonal_le (t + 1)

end FiltrationConfiguration
end AuxiliaryTheory.PrimeCoordinates.BinomialFiltrationBounds
