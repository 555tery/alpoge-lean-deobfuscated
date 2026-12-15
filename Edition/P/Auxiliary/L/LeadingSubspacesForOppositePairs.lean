/- Reading edition
Expresses leading subspaces through sums of graded projections, computes their dimensions,
and proves stabilization once the coordinate window covers the relevant filtration range.
-/

module

public import P.Auxiliary.F.FilteredCoefficientWindowDimensions

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace SubmoduleModel SubmoduleModel.Sub
namespace LocalModels.OppositePair
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

def sumRow (K : Type) [Field K] (n : ℕ) : Matrix Unit (Fin n) K := fun _ _ => 1

theorem arithmetic_action_sum_row {n : ℕ} (x : Fin n → M.W) : act2 M.W (sumRow K n) x () = ∑ i, x i := by
  simp only [arithmeticAction_apply, sumRow, one_smul]

variable (c : CellDecomposition M) (n : ℕ) (N : ℤ)

def diagonal2 : M.Sub (Fin n) := joinShiftedUnit (fun m => intStep c.z m ⊓ intStep c.z' (-m)) n N

def lead (S : M.Sub (Fin n)) : M.Sub Unit := ((S ⊔ joinShiftedUnit (intStep c.z) n (N + 1)) ⊓ diagonal2 c n N).map (sumRow K n)

def sumGradedProjections (x : Fin n → M.W) : M.W := ∑ i : Fin n, prob c (N - i) (x i)

variable {c n N}

theorem proj_sum_graded_projections (x : Fin n → M.W) (i : Fin n) : prob c (N - i) (sumGradedProjections c n N x) =
    prob c (N - i) (x i) := by
  rw [sumGradedProjections, map_sum, Finset.sum_eq_single i (fun k _ hk => projection_orthogonal c (by omega) _)
      (by simp), projection_idempotent]

theorem lead_mono {S S' : M.Sub (Fin n)} (h : S ≤ S') : lead c n N S ≤ lead c n N S' :=
  map_mono2 _ (inf_le_inf_right _ (sup_le_sup_right h _))

private theorem mem_next_step_block_iff {x : Fin n → M.W} :
    x ∈ (joinShiftedUnit (intStep c.z) n (N + 1)).1 ↔ ∀ i : Fin n, x i ∈ (intStep c.z (N - i + 1)).toSubmodule2 := by
  simp only [mem_coefficient_window_iff, add_sub_right_comm]

private theorem proj_eq_of_mem_graded_block {d : Fin n → M.W} (hd : d ∈ (diagonal2 c n N).1) (i : Fin n) :
    prob c (N - i) (d i) = d i := projection_eq_self_of_mem_both (mem_coefficient_window_iff.1 hd i).1
        (mem_coefficient_window_iff.1 hd i).2

private theorem projections_mem_graded_block (x : Fin n → M.W) : (fun i : Fin n => prob c (N - i) (x i)) ∈ (diagonal2 c n N).1 :=
  mem_coefficient_window_iff.2 fun _ => mem_inf_toSubmodule.2 ⟨projection_mem_intStep c _ _, projection_mem_opposite_intStep c _ _⟩

variable {S : M.Sub (Fin n)} (hS : S ≤ joinShiftedUnit (intStep c.z) n N)
include hS

theorem mem_lead_iff {w : M.W} : w ∈ (lead c n N S).toSubmodule2 ↔ ∃ x ∈ S.1, sumGradedProjections c n N x = w := by
  simp only [lead, mem_map_toSubmodule, arithmetic_action_sum_row]
  constructor
  · rintro ⟨d, ⟨hd, hd'⟩, rfl⟩
    obtain ⟨x, hx, t, ht, rfl⟩ := mem_sup2.1 hd
    refine ⟨x, hx, Finset.sum_congr rfl fun i _ => ?_⟩
    rw [← proj_eq_of_mem_graded_block hd' i, Pi.add_apply, map_add, mem_intStep_iff_projections_below.1
        (mem_next_step_block_iff.1 ht i) _ (by omega), add_zero]
  · rintro ⟨x, hx, rfl⟩
    refine ⟨_, ⟨mem_sup2.2 ⟨x, hx, _, ?_, add_sub_cancel x _⟩, projections_mem_graded_block x⟩, rfl⟩
    rw [← neg_sub]
    exact Submodule.neg_mem _ (mem_next_step_block_iff.2 fun i => sub_projection_mem_next_step (mem_coefficient_window_iff.1 (hS hx) i))

theorem dimension_lead : FiniteRankModel.size2 (lead c n N S) = FiniteRankModel.size2 S - FiniteRankModel.size2 (M :=
    M) (S ⊓ joinShiftedUnit (intStep c.z) n (N + 1)) := by
  set P := joinShiftedUnit (intStep c.z) n (N + 1)
  have ker : (S ⊔ P) ⊓ diagonal2 c n N ⊓ Sub.comap2 (sumRow K n) ⊥ = ⊥ := le_bot_iff.1 fun d hd => by
    have h₀ : sumGradedProjections c n N d = 0 := by
      have := congrFun (mem_bot2.1 (mem_comap2.1 hd.2)) ()
      rw [arithmetic_action_sum_row] at this
      exact (Finset.sum_congr rfl fun i _ => proj_eq_of_mem_graded_block hd.1.2 i).trans this
    refine mem_bot2.2 (funext fun i => ?_)
    rw [← proj_eq_of_mem_graded_block hd.1.2 i, ← proj_sum_graded_projections, h₀, map_zero, Pi.zero_apply]
  have hInterBot : (S ⊔ P) ⊓ diagonal2 c n N ⊓ P = ⊥ := le_bot_iff.1 fun d hd =>
    mem_bot2.2 (funext fun i => eq_zero_of_mem_separated_steps (mem_next_step_block_iff.1 hd.2 i)
        (mem_coefficient_window_iff.1 hd.1.2 i).2)
  have span : (S ⊔ P) ⊓ diagonal2 c n N ⊔ P = S ⊔ P := by
    refine le_antisymm (sup_le inf_le_left le_sup_right) (sup_le (fun x hx => ?_) le_sup_right)
    have ht : (x - fun i : Fin n => prob c (N - i) (x i)) ∈ P.1 :=
      mem_next_step_block_iff.2 fun i => sub_projection_mem_next_step (mem_coefficient_window_iff.1 (hS hx) i)
    refine mem_sup2.2 ⟨_, ⟨mem_sup2.2 ⟨x, hx, _, P.1.neg_mem ht, ?_⟩, projections_mem_graded_block x⟩, _, ht, add_sub_cancel _ x⟩
    rw [neg_sub, add_sub_cancel]
  have h₁ := FiniteRankModel.dim_eq_map_add_ker (sumRow K n) ((S ⊔ P) ⊓ diagonal2 c n N)
  have h₂ := FiniteRankModel.dim_sup_add_dim_inf ((S ⊔ P) ⊓ diagonal2 c n N) P
  have h₃ := FiniteRankModel.dim_sup_add_dim_inf S P
  rw [ker, FiniteRankModel.dim_bot] at h₁
  rw [hInterBot, span, FiniteRankModel.dim_bot] at h₂
  rw [lead]
  linarith
omit hS

variable {g : Matrix (Fin 2) (Fin 2) K} (𝔟 : SaturatedFamily M)

def stableLead (g : Matrix (Fin 2) (Fin 2) K) (c : CellDecomposition M) : M.Sub Unit :=
  lead c (2 * c.R + 1) c.R (filteredWindow 𝔟 (intStep c.z) g (2 * c.R + 1) c.R)

variable (hg : g.det ≠ 0)
include hg

theorem dimension_stable_lead (c : CellDecomposition M) : FiniteRankModel.size2 (stableLead 𝔟 g c) = 𝔟.growthRate := by
  rw [stableLead, dimension_lead (filtered_window_le_window _ _), ← dim_filtered_window_difference 𝔟 (intStep c.z) hg (N :=
      c.R) (n := 2 * c.R)
    (intStep_eq_bot_of_lt c.int (by omega)) (intStep_eq_top_of_le_neg c.int (by omega)), filteredWindow, inf_assoc,
    inf_eq_right.2 (coefficient_window_succ_le (intStep_antitone _) _ _), filteredWindow]

private theorem lead_extend_upper (h : (c.R : ℤ) ≤ N) :
    lead c (n + 1) (N + 1) (filteredWindow 𝔟 (intStep c.z) g (n + 1) (N + 1)) = lead c n N (filteredWindow 𝔟 (intStep c.z) g n N) := by
  have cons : ∀ x : Fin n → M.W, sumGradedProjections c (n + 1) (N + 1) (Fin.cons 0 x) = sumGradedProjections c n N x := fun x => by
    simp [sumGradedProjections, Fin.sum_univ_succ]
  refine Sub.ext fun w => ?_
  rw [mem_iff_mem_toSubmodule, mem_iff_mem_toSubmodule, mem_lead_iff (filtered_window_le_window _ _),
      mem_lead_iff (filtered_window_le_window _ _),
    filtered_window_eq_map_mul_X 𝔟 _ hg (intStep_eq_bot_of_lt c.int (by omega))]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, e⟩
    exact ⟨x, hx, by rw [← e, mul_X_action_eq_cons_zero, cons]⟩
  · rintro ⟨x, hx, e⟩
    exact ⟨_, ⟨x, hx, rfl⟩, by rw [← e, mul_X_action_eq_cons_zero, cons]⟩

private theorem lead_extend_lower (h : N - n < -c.R) :
    lead c (n + 1) N (filteredWindow 𝔟 (intStep c.z) g (n + 1) N) = lead c n N (filteredWindow 𝔟 (intStep c.z) g n N) := by
  have init : ∀ x : Fin (n + 1) → M.W, sumGradedProjections c (n + 1) N x = sumGradedProjections c n N (act2 M.W (trunc K n (n + 1)) x) :=
    fun x => by
      rw [trunc_action_eq_restrict n.le_succ, sumGradedProjections, Fin.sum_univ_castSucc, Fin.val_last,
          projection_zero_below_bound h, add_zero]
      rfl
  refine Sub.ext fun w => ?_
  rw [mem_iff_mem_toSubmodule, mem_iff_mem_toSubmodule, mem_lead_iff (filtered_window_le_window _ _),
      mem_lead_iff (filtered_window_le_window _ _),
    ← map_trunc_filtered_window 𝔟 _ hg (intStep_eq_top_of_le_neg c.int h.le)]
  constructor
  · rintro ⟨x, hx, e⟩
    exact ⟨_, ⟨x, hx, rfl⟩, by rw [← e, init]⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, e⟩
    exact ⟨x, hx, by rw [← e, init]⟩

theorem lead_eq_stable_lead (h₀ : (c.R : ℤ) ≤ N) (h₁ : N + c.R < n) : lead c n N (filteredWindow 𝔟 (intStep c.z) g n N) =
    stableLead 𝔟 g c := by
  obtain ⟨a, rfl⟩ := Int.le.dest h₀
  obtain ⟨b, rfl⟩ : ∃ b, n = 2 * c.R + 1 + a + b := ⟨n - (2 * c.R + 1 + a), by omega⟩
  clear h₀ h₁
  induction b with
  | succ b ih => rw [← add_assoc, lead_extend_lower 𝔟 hg (by omega), ih]
  | zero =>
    induction a with
    | zero => simp only [stableLead, add_zero, Nat.cast_zero]
    | succ a ih =>
      rw [← ih, ← lead_extend_upper 𝔟 hg (N := c.R + a) (by omega), Nat.cast_succ, add_assoc (c.R : ℤ)]
      rfl

end LocalModels.OppositePair
end AuxiliaryTheory
