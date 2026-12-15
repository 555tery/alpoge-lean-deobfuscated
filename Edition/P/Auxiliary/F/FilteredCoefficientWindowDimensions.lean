/- Reading edition
Uses zero insertion and truncation to compare successive filtered coefficient windows and
computes their dimension difference when the boundary steps are bottom and top.
-/

module

public import P.Auxiliary.O.OppositeFiltrationProjections

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace SubmoduleModel SubmoduleModel.Sub
namespace LocalModels.OppositePair
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

def joinShiftedUnit (s : ℤ → M.Sub Unit) (n : ℕ) (N : ℤ) : M.Sub (Fin n) := productSub fun i : Fin n => s (N - i)

theorem mem_coefficient_window_iff {s : ℤ → M.Sub Unit} {n : ℕ} {N : ℤ} {x : Fin n → M.W} :
    x ∈ (joinShiftedUnit s n N).1 ↔ ∀ i : Fin n, x i ∈ (s (N - i)).toSubmodule2 := mem_sigmaTensor_iff _ x

theorem coefficient_window_mono {s s' : ℤ → M.Sub Unit} {n : ℕ} {N N' : ℤ} (h : ∀ i : ℕ, s (N - i) ≤ s' (N' - i)) :
    joinShiftedUnit s n N ≤ joinShiftedUnit s' n N' := sigmaTensor_mono fun i => h i

theorem coefficient_window_succ_le {s : ℤ → M.Sub Unit} (hs : Antitone s) (n : ℕ) (N : ℤ) : joinShiftedUnit s n (N +
    1) ≤ joinShiftedUnit s n N :=
  coefficient_window_mono fun _ => hs (by omega)

theorem support_eq_coefficient_window (z : M.F) (R : ℕ) : jetStepSpace z R = joinShiftedUnit (intStep z) (2 * R) R := by
  simp only [jetStepSpace, joinShiftedUnit, intStep, Int.cast_sub, Int.cast_natCast]

theorem mul_X_action_eq_cons_zero {n : ℕ} (x : Fin n → M.W) :
    act2 M.W (multMatrix (X ^ 1 : K[X]) n (n + 1)) x = (Fin.cons 0 x : Fin (n + 1) → M.W) := by
  funext r
  refine Fin.cases ?_ (fun r => ?_) r
  · simp [arithmeticAction_apply, multMatrix]
  · simp [arithmeticAction_apply, multMatrix, coeff_X_pow, Fin.val_inj]

theorem trunc_action_eq_restrict {q q' : ℕ} (h : q ≤ q') (x : Fin q' → M.W) :
    act2 M.W (trunc K q q') x = fun i => x (Fin.castLE h i) :=
  arithmeticAction_of_selection_entries (Fin.castLE h) _ (fun k => by simp) (fun k i hi => ite_eq_right fun e => hi (Fin.ext e.symm)) x

theorem coordinate_action_eq_apply {e : ℕ} (j : Fin e) (x : Fin e → M.W) : act2 M.W (coord2 K e j) x () = x j :=
  congrFun (arithmeticAction_of_selection_entries (fun _ => j) _ (fun k => by simp)
    (fun k i hi => ite_eq_right fun e => hi (Fin.ext e)) x) ()

variable {g : Matrix (Fin 2) (Fin 2) K} (𝔟 : SaturatedFamily M) (s : ℤ → M.Sub Unit) {n : ℕ} {N : ℤ}

def filteredWindow (g : Matrix (Fin 2) (Fin 2) K) (n : ℕ) (N : ℤ) : M.Sub (Fin n) := 𝔟.jets g n ⊓ joinShiftedUnit s n N

theorem filtered_window_le_window : filteredWindow 𝔟 s g n N ≤ joinShiftedUnit s n N := inf_le_right

variable (hg : g.det ≠ 0)
include hg

theorem cons_zero_mem_iff {x : Fin n → M.W} :
    (Fin.cons 0 x : Fin (n + 1) → M.W) ∈ (𝔟.jets g (n + 1)).1 ↔ x ∈ (𝔟.jets g n).1 := by
  rw [← mul_X_action_eq_cons_zero, ← mem_comap2, 𝔟.comap_X_pow_jets hg]

theorem filtered_window_eq_map_mul_X (h : s (N + 1) = ⊥) :
    filteredWindow 𝔟 s g (n + 1) (N + 1) = (filteredWindow 𝔟 s g n N).map (multMatrix (X ^ 1) n (n + 1)) := by
  have idx : ∀ i : Fin n, N + 1 - (i.succ : ℕ) = N - i := fun i => by simp
  refine Sub.ext fun y => ⟨fun hy => ?_, ?_⟩
  · have h₀ : y 0 = 0 := by simpa [h, mem_bot_toSubmodule_iff] using mem_coefficient_window_iff.1 hy.2 0
    have e : (Fin.cons 0 (Fin.tail y) : Fin (n + 1) → M.W) = y := by rw [← h₀, Fin.cons_self_tail]
    refine ⟨Fin.tail y, ⟨(cons_zero_mem_iff 𝔟 hg).1 (e.symm ▸ hy.1), mem_coefficient_window_iff.2 fun i =>
        ?_⟩, (mul_X_action_eq_cons_zero _).trans e⟩
    rw [← idx]
    exact mem_coefficient_window_iff.1 hy.2 i.succ
  · rintro ⟨x, hx, rfl⟩
    rw [mul_X_action_eq_cons_zero]
    refine ⟨(cons_zero_mem_iff 𝔟 hg).2 hx.1, mem_coefficient_window_iff.2 fun i => Fin.cases (Submodule.zero_mem _) (fun i => ?_) i⟩
    rw [idx]
    exact mem_coefficient_window_iff.1 hx.2 i

theorem map_trunc_filtered_window (h : s (N - n) = ⊤) :
    (filteredWindow 𝔟 s g (n + 1) N).map (trunc K n (n + 1)) = filteredWindow 𝔟 s g n N := by
  have e : joinShiftedUnit s (n + 1) N = (joinShiftedUnit s n N).comap2 (trunc K n (n + 1)) := Sub.ext fun x => by
    rw [mem_comap2, trunc_action_eq_restrict n.le_succ, mem_coefficient_window_iff, mem_coefficient_window_iff, Fin.forall_fin_succ']
    simp only [Fin.val_last, h, mem_top_toSubmodule, and_true]
    rfl
  rw [filteredWindow, e, map_inf_comap, 𝔟.map_trunc_jets hg n.le_succ, filteredWindow]

theorem dim_filtered_window_of_bot (h : s (N + 1) = ⊥) : FiniteRankModel.size2 (filteredWindow 𝔟 s g (n + 1) (N + 1)) =
    FiniteRankModel.size2 (filteredWindow 𝔟 s g n N) := by
  rw [filtered_window_eq_map_mul_X 𝔟 s hg h, FiniteRankModel.dim_eq_map_add_ker (multMatrix (X ^ 1) n (n + 1)) (filteredWindow 𝔟 s g n N),
    comap_multMatrix_bot (by simp) n 1 (by simp), inf_bot_eq, FiniteRankModel.dim_bot, add_zero]

theorem dim_filtered_window_of_top (h : s (N - n) = ⊤) : FiniteRankModel.size2 (filteredWindow 𝔟 s g (n + 1) N) =
    FiniteRankModel.size2 (filteredWindow 𝔟 s g n N) + 𝔟.growthRate := by
  have ker : Sub.comap2 (trunc K n (n + 1)) (⊥ : M.Sub (Fin n)) ≤ joinShiftedUnit s (n + 1) N := fun x hx => by
    rw [mem_comap2, trunc_action_eq_restrict n.le_succ, mem_bot2] at hx
    refine mem_coefficient_window_iff.2 fun i => Fin.lastCases ?_ (fun i => ?_) i
    · simp only [Fin.val_last, h, mem_top_toSubmodule]
    · exact (show x i.castSucc = 0 from congrFun hx i) ▸ Submodule.zero_mem _
  have h₁ := FiniteRankModel.dim_eq_map_add_ker (trunc K n (n + 1)) (filteredWindow 𝔟 s g (n + 1) N)
  have h₂ := FiniteRankModel.dim_eq_map_add_ker (trunc K n (n + 1)) (𝔟.jets g (n + 1))
  rw [map_trunc_filtered_window 𝔟 s hg h, filteredWindow, inf_assoc, inf_eq_right.2 ker] at h₁
  rw [𝔟.map_trunc_jets hg n.le_succ, 𝔟.val_jet hg, 𝔟.val_jet hg] at h₂
  push_cast at h₂
  rw [filteredWindow]
  linarith

theorem dim_filtered_window_difference (h₀ : s (N + 1) = ⊥) (h₁ : s (N - n) = ⊤) :
    FiniteRankModel.size2 (filteredWindow 𝔟 s g (n + 1) N) - FiniteRankModel.size2 (filteredWindow 𝔟 s g (n +
        1) (N + 1)) = 𝔟.growthRate := by
  rw [dim_filtered_window_of_bot 𝔟 s hg h₀, dim_filtered_window_of_top 𝔟 s hg h₁, add_sub_cancel_left]

end LocalModels.OppositePair
end AuxiliaryTheory
