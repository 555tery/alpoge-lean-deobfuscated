/- Reading edition
Develops block manipulations for operators with respect to an integer grading by
projections, including vanishing criteria from tail containment, reversal of gradings, and
triangularity of comparison operators between gradings.
-/

module

public import P.PrimeCoordinates.I.IntegerGradingsAndOppositeFiltrations

@[expose] public section

open Filter Topology
open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.GradedUnipotent
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} (G : IntegerGrading M) {f g : M.toSubmoduleModel.endomorphismAlgebra}

theorem ext_blocks (h : ∀ a b, G.π a * f * G.π b = G.π a * g * G.π b) : f = g :=
  G.ext_proj_mul fun a => G.ext_mul_proj (h a)

theorem mul_eq_sum_proj_mul (s : Finset ℤ) (h : ∀ c ∉ s, f * G.π c * g = 0) : f * g = ∑ c ∈ s, f * G.π c * g := by
  refine sub_eq_zero.1 (eq_zero_of_rank_bound_tendsto_zero G.rank_one_sub_sum_proj_tendsto_zero
      ((eventually_ge_atTop s).mono fun t ht => ?_))
  rw [Finset.sum_subset ht fun c _ => h c, ← Finset.sum_mul, ← Finset.mul_sum, ← sub_mul, ← mul_one_sub]
  exact (FiniteRankModel.rank_mul_le_both _ _).1.trans (FiniteRankModel.rank_mul_le_both _ _).2

theorem mul_eq_proj_mul_of_single (c : ℤ) (h : ∀ d ≠ c, f * G.π d * g = 0) : f * g = f * G.π c * g := by
  rw [mul_eq_sum_proj_mul G {c} fun d hd => h d (Finset.notMem_singleton.1 hd), Finset.sum_singleton]

theorem mul_eq_zero_of_proj (h : ∀ d, f * G.π d * g = 0) : f * g = 0 := mul_eq_sum_proj_mul G ∅ fun d _ => h d

theorem proj_mul_eq_zero_of_range_le {s : Set ℤ} (h : endoRange f ≤ endoRange (G.prob s)) {a : ℤ} (ha : a ∉ s) : G.π a * f = 0 := by
  rw [← (endoRange_le_iff_mul_eq (G.setProj_idempotent s)).1 h, ← mul_assoc, IntegerGrading.prob, G.proj_mul_diagonal,
      Set.indicator_of_notMem ha, zero_smul,
    zero_mul]

theorem proj_mul_eq_zero_of_lowerTail {c a : ℤ} (h : endoRange f ≤ G.lowerTail c) (ha : c ≤ a) : G.π a * f = 0 :=
  proj_mul_eq_zero_of_range_le G (h.trans (G.lowerTail_eq_range_setProj c).le) (by simpa using ha)

theorem proj_mul_eq_zero_of_upperTail {c a : ℤ} (h : endoRange f ≤ G.upperTail c) (ha : a < c) : G.π a * f = 0 :=
  proj_mul_eq_zero_of_range_le G (h.trans (G.upperTail_eq_range_setProj c).le) (by simpa using ha)

theorem block_diag_mul_diag (φ ψ : ℤ → K) (f : M.toSubmoduleModel.endomorphismAlgebra) (a b : ℤ) :
    G.π a * (G.subst_computed_inputs φ * f * G.subst_computed_inputs ψ) * G.π b = (φ a * ψ b) • (G.π a * f * G.π b) := by
  calc G.π a * (G.subst_computed_inputs φ * f * G.subst_computed_inputs ψ) * G.π b =
      G.π a * G.subst_computed_inputs φ * f * (G.subst_computed_inputs ψ * G.π b) := by noncomm_ring
    _ = _ := by rw [G.proj_mul_diagonal, G.diagonal_mul_proj, smul_mul_assoc, smul_mul_smul_comm]

theorem stab_diagonal_upperTail (φ : ℤ → K) (j : ℤ) : Stab (G.subst_computed_inputs φ) (G.upperTail j) :=
  (G.endoMap_upperTail _ j).trans_le (iSup₂_le fun l hl => by
    rw [G.diagonal_mul_proj]
    exact (SubmoduleModel.Sub.endoMap_smul_le _ _ _).trans (G.range_proj_le_upperTail hl))

theorem reverse_lowerTail (i : ℤ) : G.reverse2.lowerTail i = G.upperTail (-i) :=
  le_antisymm (iSup₂_le fun l hl => G.range_proj_le_upperTail (by omega))
    (iSup₂_le fun l hl => le_iSup₂_of_le (-l - 1) (by omega) (by simp [IntegerGrading.reverse2]))

theorem reverse_proj (i : ℤ) : G.reverse2.π (-i - 1) = G.π i := by simp [IntegerGrading.reverse2]

theorem reverse_diagonal (φ : ℤ → K) : G.reverse2.subst_computed_inputs φ = G.subst_computed_inputs fun i =>
    φ (-i - 1) := G.ext_mul_proj fun i => by
  rw [G.diagonal_mul_proj, ← reverse_proj, G.reverse2.diagonal_mul_proj]

theorem dim_upperTail_sub_succ (i : ℤ) : FiniteRankModel.size2 (G.upperTail i) - FiniteRankModel.size2 (G.upperTail (i +
    1)) = FiniteRankModel.size2 (endoRange (G.π i)) := by
  have := FiniteRankModel.rank_add_orthogonal_idempotents (G.idem i) (G.setProj_idempotent (Set.Ici (i + 1)))
    (proj_mul_eq_zero_of_range_le G le_rfl (by simp)) (by rw [G.setProj_mul_proj, ite_eq_right (by simp)])
  rw [← eq_add_of_sub_eq (G.setProj_Ici_sub_succ i)] at this
  rw [G.upperTail_eq_range_setProj, G.upperTail_eq_range_setProj, dim_endoRange, dim_endoRange, dim_endoRange, this, add_sub_cancel_right]

theorem exists_grading_with_upperTails {P : ℤ → M.Sub Unit} (anti : Antitone P) (c : ∀ i, IsCompl (P i) (G.lowerTail i)) :
    ∃ G' : IntegerGrading M, (∀ i, G'.upperTail i = P i) ∧ ∀ i, G'.lowerTail i = G.lowerTail i := by
  have hDimEq : ∀ i, FiniteRankModel.size2 (P i) = FiniteRankModel.size2 (G.upperTail i) := fun i => by
    linarith [FiniteRankModel.dim_add_eq_mass_of_isCompl (c i), FiniteRankModel.dim_add_eq_mass_of_isCompl (G.isCompl_step_of_no_atom i)]
  refine IntegerGrading.exists_grading_of_compl_tails anti G.lowerTail_monotone c ?_ ?_ (by simpa only [hDimEq,
      dim_upperTail_sub_succ] using G.sq)
  · have lim := CompleteValuedLattice.tendsto_val_iSup (a := fun i => G.upperTail (-i)) fun i j h => G.upperTail_antitone (neg_le_neg h)
    rw [neg_surjective.iSup_comp G.upperTail, G.iSup_upperTail_eq_top] at lim
    exact FiniteRankModel.eq_of_le_of_dim_le le_top
      (le_of_tendsto' lim fun i => (hDimEq (-i)).ge.trans (FiniteRankModel.dim_mono (le_iSup P (-i))))
  · have lim := CompleteValuedLattice.tendsto_val_iInf G.upperTail_antitone
    rw [G.iInf_upperTail_eq_bot, CompleteValuedLattice.val_bot] at lim
    exact CompleteValuedLattice.eq_bot_of_val_nonpos (ge_of_tendsto' lim fun i =>
        (FiniteRankModel.dim_mono (iInf_le P i)).trans (hDimEq i).le)

section Pair
variable {G} {G' : IntegerGrading M} (h : ∀ i, G'.lowerTail i = G.lowerTail i)
include h

theorem proj_mul_proj_eq_zero_of_lt {a b : ℤ} (hab : b < a) : G.π a * G'.π b = 0 :=
  proj_mul_eq_zero_of_lowerTail G ((G'.range_proj_le_lowerTail hab).trans (h a).le) le_rfl

theorem proj_mul_proj_mul_proj_self (i : ℤ) : G.π i * G'.π i * G.π i = G.π i := by
  rw [← mul_eq_proj_mul_of_single G' i fun d hd => ?_, G.idem]
  rcases lt_or_gt_of_ne hd with hd | hd
  · rw [proj_mul_proj_eq_zero_of_lt h hd, zero_mul]
  · rw [mul_assoc, proj_mul_proj_eq_zero_of_lt (fun i => (h i).symm) hd, mul_zero]

variable {u w : M.toSubmoduleModel.endomorphismAlgebra} (hu : ∀ i, u * G.π i = G'.π i * G.π i)
include hu

theorem mul_eq_one_of_proj (hw : ∀ i, w * G'.π i = G.π i * G'.π i) : w * u = 1 := G.ext_mul_proj fun i => by
  rw [mul_assoc, hu, ← mul_assoc, hw, proj_mul_proj_mul_proj_self h, one_mul]

theorem upperTail_map_eq (i : ℤ) : (G.upperTail i).mapEnd u = G'.upperTail i := by
  rw [G.endoMap_upperTail]
  refine iSup_congr fun l => iSup_congr fun _ => le_antisymm (hu l ▸ endoRange_mul_le_left _ _) ?_
  rw [hu]
  exact (congrArg endoRange (proj_mul_proj_mul_proj_self (fun i => (h i).symm) l)).ge.trans (endoRange_mul_le_left _ _)

theorem block_u_eq_zero_of_lt {a b : ℤ} (hab : b < a) : G.π a * u * G.π b = 0 := by
  rw [mul_assoc, hu, ← mul_assoc, proj_mul_proj_eq_zero_of_lt h hab, zero_mul]

theorem block_u_diag (a : ℤ) : G.π a * u * G.π a = G.π a := by rw [mul_assoc, hu, ← mul_assoc, proj_mul_proj_mul_proj_self h]

omit hu in
theorem block_w_eq_zero_of_lt (hw : ∀ i, w * G'.π i = G.π i * G'.π i) {a b : ℤ} (hab : b < a) :
    G.π a * w * G.π b = 0 := mul_eq_zero_of_proj G' fun d => by
  rw [mul_assoc _ w, hw, ← mul_assoc]
  rcases eq_or_ne a d with rfl | hd
  · rw [mul_assoc, proj_mul_proj_eq_zero_of_lt (fun i => (h i).symm) hab, mul_zero]
  · rw [G.trace_zero_on_real_span a d hd, zero_mul, zero_mul]
end Pair

end AuxiliaryTheory.PrimeCoordinates.GradedUnipotent
