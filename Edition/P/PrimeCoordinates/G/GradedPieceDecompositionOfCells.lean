/- Reading edition
Shows that cell split subobjects decompose as finite suprema of their graded pieces, with
additive values and Gram pairings, and that pieces and their complements are cell split
for cancelling opposite pairs.
-/

module

public import P.PrimeCoordinates.P.PrimePowerCellsAndCompatibility
public import P.Auxiliary.O.OppositeFiltrationsAndStepDistances
public import P.Auxiliary.E.EndomorphismStabilityAndCellSplitting

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace
open LocalModels
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} (e : LocalModels.CellDecomposition M) {S T : M.Sub Unit}

def pieceRange (e : LocalModels.CellDecomposition M) : Finset ℤ := Finset.Icc (-(e.R : ℤ)) e.R

private theorem map_finset_sup_le (u : M.toSubmoduleModel.endomorphismAlgebra) (s : Finset ℤ) {A : ℤ → M.Sub Unit}
    (h : ∀ m ∈ s, (A m).mapEnd u ≤ T) : SubmoduleModel.Sub.mapEnd u (s.sup A) ≤ T := by
  refine Finset.sup_induction (p := fun S : M.Sub Unit => S.mapEnd u ≤ T) ?_ (fun a ha b hb => ?_) h
  · rintro _ ⟨x, hx, rfl⟩
    rw [show x = 0 from hx, map_zero]
    exact T.1.zero_mem
  · exact (Submodule.map_sup _ _ _).trans_le (sup_le ha hb)

private theorem exists_projections : ∃ π : ℤ → M.toSubmoduleModel.endomorphismAlgebra,
    (∀ m (S : M.Sub Unit), S ⊓ gradedPiece e m ≤ S.mapEnd (π m)) ∧
    (∀ m (S : M.Sub Unit), S.mapEnd (π m) ≤ gradedPiece e m) ∧
    (∀ m (S : M.Sub Unit), S ≤ gradedPiece e m → S.mapEnd (π m) ≤ S) ∧
    (∀ m m' (S : M.Sub Unit), m ≠ m' → S ≤ gradedPiece e m' → S.mapEnd (π m) ≤ ⊥) ∧
    (∀ S : M.Sub Unit, S ≤ (pieceRange e).sup fun m => S.mapEnd (π m)) ∧
    ∀ S : M.Sub Unit, Filtration2.IsCellSplit e.z e.z' S ↔ ∀ m, S.mapEnd (π m) ≤ S := by
  obtain ⟨π, idem, trace_zero_on_real_span, sum, im, -, -, eval_pairing_cancels⟩ := e.exists_idempotent_of_opposite
  have fix : ∀ m, ∀ x ∈ (gradedPiece e m).1, (fun i => (π m).1 (x i)) = x := fun m x hx => by
    rw [gradedPiece, ← im] at hx
    obtain ⟨y, -, rfl⟩ := SubmoduleModel.Sub.mem_mapEnd.1 hx
    exact funext fun i => LinearMap.congr_fun (congrArg Subtype.val (idem m)) (y i)
  refine ⟨π, fun m S x hx => ⟨x, hx.1, fix m x hx.2⟩, fun m S => ?_, fun m S h y hy => ?_,
    fun m m' S ne h y hy => ?_, fun S x hx => ?_, eval_pairing_cancels⟩
  · rw [gradedPiece, ← im]
    exact SubmoduleModel.Sub.map_end_mono _ le_top
  · obtain ⟨x, hx, rfl⟩ := SubmoduleModel.Sub.mem_mapEnd.1 hy
    rwa [fix m x (h hx)]
  · obtain ⟨x, hx, rfl⟩ := SubmoduleModel.Sub.mem_mapEnd.1 hy
    rw [← fix m' x (h hx)]
    exact funext fun i => LinearMap.congr_fun (congrArg Subtype.val (trace_zero_on_real_span m m' ne)) (x i)
  · have : x = ∑ m ∈ pieceRange e, fun i => (π m).1 (x i) := funext fun i => by
      have := LinearMap.congr_fun (congrArg Subtype.val sum) (x i)
      simpa [pieceRange] using this.symm
    rw [this]
    exact Submodule.sum_mem _ fun m hm => (Finset.le_sup (f := fun m => S.mapEnd (π m)) hm :) ⟨x, hx, rfl⟩

variable {e}
theorem eq_sup_inf_pieces (hS : Filtration2.IsCellSplit e.z e.z' S) : S = (pieceRange e).sup fun m => S ⊓ gradedPiece e m := by
  obtain ⟨π, -, im, -, -, sum, eval_pairing_cancels⟩ := exists_projections e
  refine le_antisymm ((sum S).trans (Finset.sup_mono_fun fun m _ => le_inf ((eval_pairing_cancels S).1 hS m) (im m S))) ?_
  exact Finset.sup_le fun m _ => inf_le_left

section ScaledLevelEstimates
variable (s : Finset ℤ) {A : ℤ → M.Sub Unit} (hA : ∀ m, A m ≤ gradedPiece e m)
include hA
theorem finset_sup_inf_piece (m : ℤ) : s.sup A ⊓ gradedPiece e m = if m ∈ s then A m else ⊥ := by
  obtain ⟨π, le, -, fix, trace_zero_on_real_span, -, -⟩ := exists_projections e
  refine le_antisymm ((le m _).trans (map_finset_sup_le _ s fun m' hm' => ?_)) ?_
  · rcases eq_or_ne m m' with rfl | ne
    · rw [ite_eq_left hm']
      exact fix m _ (hA m)
    · exact (trace_zero_on_real_span m m' _ ne (hA m')).trans bot_le
  · split_ifs with hm
    exacts [le_inf (Finset.le_sup hm) (hA m), bot_le]

theorem isCellSplit_of_le_piece (m : ℤ) : Filtration2.IsCellSplit e.z e.z' (A m) := by
  obtain ⟨π, -, -, fix, trace_zero_on_real_span, -, eval_pairing_cancels⟩ := exists_projections e
  refine (eval_pairing_cancels _).2 fun m' => ?_
  rcases eq_or_ne m' m with rfl | ne
  exacts [fix _ _ (hA _), (trace_zero_on_real_span m' m _ ne (hA m)).trans bot_le]

theorem isCellSplit_finset_sup2 : Filtration2.IsCellSplit e.z e.z' (s.sup A) :=
  e.of_equiv2.isCellSplit_finset_sup s fun m _ => isCellSplit_of_le_piece hA m

theorem val_finset_sup2 : val (s.sup A) = ∑ m ∈ s, val (A m) := by
  induction s using Finset.induction_on with
  | empty => exact CompleteValuedLattice.val_bot
  | insert m s hm ih =>
    have h := ValuedLattice.val_sup_add_val_inf2 (A m) (s.sup A)
    have hInfSupBot : A m ⊓ s.sup A = ⊥ := by
      have := finset_sup_inf_piece s hA m
      rw [ite_eq_right hm] at this
      rw [← le_bot_iff, inf_comm, ← this]
      exact inf_le_inf_left _ (hA m)
    rw [hInfSupBot, CompleteValuedLattice.val_bot, add_zero] at h
    rw [Finset.sup_insert, Finset.sum_insert hm, h, ih]
end ScaledLevelEstimates

theorem sup_gradedPiece_eq_top (e : LocalModels.CellDecomposition M) : (pieceRange e).sup (gradedPiece e) = ⊤ := by
  simpa using (eq_sup_inf_pieces e.of_equiv2.isCellSplit_top).symm

theorem gradedPiece_eq_bot_of_not_mem {m : ℤ} (hm : m ∉ pieceRange e) : gradedPiece e m = ⊥ := by
  have := finset_sup_inf_piece (pieceRange e) (fun _ => le_rfl : ∀ m, gradedPiece e m ≤ gradedPiece e m) m
  rwa [sup_gradedPiece_eq_top, top_inf_eq, ite_eq_right hm] at this

theorem val_eq_sum_pieces (hS : Filtration2.IsCellSplit e.z e.z' S) : val S = ∑ m ∈ pieceRange e, val (S ⊓ gradedPiece e m) := by
  rw [← val_finset_sup2 _ fun m => inf_le_right, ← eq_sup_inf_pieces hS]

theorem eq_of_pieces_eq (hS : Filtration2.IsCellSplit e.z e.z' S) (hT : Filtration2.IsCellSplit e.z e.z' T)
    (h : ∀ m ∈ pieceRange e, S ⊓ gradedPiece e m = T ⊓ gradedPiece e m) : S = T := by
  rw [eq_sup_inf_pieces hS, eq_sup_inf_pieces hT]
  exact Finset.sup_congr rfl h

def combined_hypotheses (e : LocalModels.CellDecomposition M) (m : ℤ) : M.Sub Unit := ((pieceRange e).erase m).sup (gradedPiece e)

theorem piece_inf_complement_eq_bot (e : LocalModels.CellDecomposition M) (m : ℤ) : gradedPiece e m ⊓ combined_hypotheses e m = ⊥ := by
  rw [inf_comm, combined_hypotheses, finset_sup_inf_piece _ (fun _ => le_rfl), ite_eq_right (Finset.notMem_erase m _)]

theorem eq_piece_sup_complement (hS : Filtration2.IsCellSplit e.z e.z' S) (m : ℤ) : S = (S ⊓ gradedPiece e m) ⊔
    (S ⊓ combined_hypotheses e m) := by
  refine le_antisymm ((eq_sup_inf_pieces hS).trans_le (Finset.sup_le fun m' hm' => ?_)) (sup_le inf_le_left inf_le_left)
  rcases eq_or_ne m' m with rfl | ne
  · exact le_sup_left
  · exact le_sup_of_le_right (inf_le_inf_left _ (Finset.le_sup (Finset.mem_erase.2 ⟨ne, hm'⟩)))

theorem piece_isCellSplit_of_cancels {n n' : M.F} (h : Filtration2.IsOpposite n n') (hz :
    Filtration2.CancelsOnSteps n n' e.z) (hz' : Filtration2.CancelsOnSteps n n' e.z') (m : ℤ) :
    Filtration2.IsCellSplit n n' (gradedPiece e m) := (h.isCellSplit_sup_inf (hz _) (hz' _)).2

theorem complement_isCellSplit_of_cancels {n n' : M.F} (h : Filtration2.IsOpposite n n') (hz :
    Filtration2.CancelsOnSteps n n' e.z) (hz' : Filtration2.CancelsOnSteps n n' e.z') (m : ℤ) :
    Filtration2.IsCellSplit n n' (combined_hypotheses e m) := h.isCellSplit_finset_sup _ fun m' _ =>
        piece_isCellSplit_of_cancels h hz hz' m'

theorem gram_indicator_eq_sum_pieces (hS : Filtration2.IsCellSplit e.z e.z' S) {x : M.F} (hx : Filtration2.CancelsOnSteps e.z e.z' x) :
    pairing2 (Filtration2.indicator2 S) x = ∑ m ∈ pieceRange e, pairing2 (Filtration2.indicator2 (S ⊓ gradedPiece e m)) x := by
  simp only [Filtration2.inner_indicator_eq_integral]
  rw [← integral_finsetSum _ fun m _ => Filtration2.integrable_centered_val_inf_step _ x]
  congr 1
  ext a
  rw [val_eq_sum_pieces (e.of_equiv2.isCellSplit_sup_inf hS (hx a)).2, val_eq_sum_pieces hS, Finset.sum_sub_distrib]
  simp only [inf_right_comm S]
  split_ifs <;> simp

theorem gram_indicator_congr {x y : M.F} (h : ∀ a, x.step a ⊓ S = y.step a ⊓ S) : pairing2 (Filtration2.indicator2 S) x =
    pairing2 (Filtration2.indicator2 S) y := by
  simp only [Filtration2.inner_indicator_eq_integral, inf_comm S, h]

end AuxiliaryTheory.PrimeCoordinates
