/- Reading edition
Uses differences of stacked matrix ranks to define a presentation-independent dimension
function and recover prescribed ranks from joins of mapped submodules.
-/

module

public import P.Auxiliary.D.DimensionTheoryOnSubobjectLattices
public import P.Auxiliary.L.LevelIndexedMatrixRankAxioms
public import P.Auxiliary.M.MatrixPresentationsOfSubmodules
public import P.Auxiliary.R.RankNullityAndRelativeDimension

@[expose] public section

open Matrix
open scoped ENNReal
noncomputable section
namespace AuxiliaryTheory.RankRealization2

variable {R T : Type} [CommRing R] [Preorder T] [OrderTop T] (r : LevelMatrixRank R T) {ι κ : Type} [Fintype ι] [Fintype κ]

def RankPresentation.residueCount (w : RankPresentation R T ι) : ℝ := r.N w.a (fromRows w.k w.p) - r.N w.a w.k

theorem RankPresentation.rank_difference_mono {w w' : RankPresentation R T ι} (h : w.val (universalSubmodule R) ≤ w'.val (universalSubmodule R)) : w.residueCount r ≤ w'.residueCount r := by
  obtain ⟨y, hy⟩ := exists_universal_filtered_matrix_solution w.a w.k
  obtain ⟨z, hz, hk, hp⟩ := mem_presented_submodule_iff.1 (h (mem_presented_submodule_iff.2 ⟨y, hy.mem, hy.ker, rfl⟩))
  obtain ⟨θ, hθ, lift⟩ := hy.lift w'.a z hz
  obtain ⟨l, hl⟩ := lift w'.k 0 (hk.trans (arithmeticAction_zero_apply y).symm)
  obtain ⟨l', hl'⟩ := lift w'.p w.p hp
  exact r.stacked_rank_le_of_commuting_square hθ (hl.trans (zero_add _)) hl'

variable (R T) in
@[reducible] def rankStructure : SubmoduleModel.{0} R :=
  SubmoduleModel.of_dist_le2 (FilteredQuotientProduct R T) (fun ι => Set.range (RankPresentation.val (universalSubmodule R) : RankPresentation R T ι → _)) (presentations_form_submodule_system universal_submodule_top)

def residueCount (A : (rankStructure R T).Sub ι) : ℝ := A.2.choose.residueCount r

theorem dimension_eq_rank_difference (A : (rankStructure R T).Sub ι) (w : RankPresentation R T ι) (h : w.val (universalSubmodule R) = A.1) : residueCount r A = w.residueCount r :=
  le_antisymm (RankPresentation.rank_difference_mono r (A.2.choose_spec.trans h.symm).le) (RankPresentation.rank_difference_mono r (A.2.choose_spec.trans h.symm).ge)

theorem dimension_satisfies_rank_nullity : IsAdmissibleZeta (M := rankStructure R T) (residueCount r) where
  mono {_ _ A B} h := RankPresentation.rank_difference_mono r (A.2.choose_spec.le.trans (le_trans h B.2.choose_spec.ge))
  rank_nullity t A := by
    obtain ⟨w, hw⟩ := A.2
    have hFromRowsMeetEq : RankPresentation.val (universalSubmodule R) ⟨w.a, fromRows w.k (t * w.p), w.p⟩ = (A ⊓ SubmoduleModel.Sub.comap2 t ⊥).1 := by
      rw [SubmoduleModel.Sub.val_inf, SubmoduleModel.Sub.val_comap, SubmoduleModel.Sub.val_bot2, ← hw]
      exact (presented_inf_comap_bot w.a w.k w.p t).symm
    have hMapValEq : RankPresentation.val (universalSubmodule R) ⟨w.a, w.k, t * w.p⟩ = (A.map t).1 := by
      rw [SubmoduleModel.Sub.val_map, ← hw]
      exact (map_presented_submodule w.a w.k w.p t).symm
    rw [dimension_eq_rank_difference r A w hw, dimension_eq_rank_difference r _ _ hFromRowsMeetEq, dimension_eq_rank_difference r _ _ hMapValEq]
    simp only [RankPresentation.residueCount, r.rank_from_rows_insert_multiple]
    ring

variable (R) in
def laurentRepresentative (t : T) : (rankStructure R T).Sub Unit :=
  ⟨_, ⟨fun _ : Unit => t, (0 : Matrix Empty Unit R), (1 : Matrix Unit Unit R)⟩, rfl⟩

theorem mem_level_submodule_iff {t : T} {x : Unit → FilteredQuotientProduct R T} : x ∈ (laurentRepresentative R t).1 ↔ x () ∈ universalSubmodule R t := by
  refine mem_presented_submodule_iff.trans ⟨?_, fun h => ⟨x, fun _ => h, arithmeticAction_zero_apply _, arithmeticAction_one_apply _⟩⟩
  rintro ⟨y, hy, -, rfl⟩
  rw [arithmeticAction_one_apply]
  exact hy ()

theorem level_submodule_monotone : Monotone (laurentRepresentative R : T → _) := fun _ _ h _ hx => mem_level_submodule_iff.2 (universal_submodule_monotone h (mem_level_submodule_iff.1 hx))

theorem level_submodule_top : laurentRepresentative R (⊤ : T) = ⊤ := top_unique fun _ _ => mem_level_submodule_iff.2 (universal_submodule_top (R := R) (T := T) ▸ trivial)

theorem dimension_sup_map_vector_eq_rank (a : ι → T) (t : Matrix κ ι R) :
    residueCount r (Finset.univ.sup fun i => SubmoduleModel.Sub.mapVector (fun k => t k i) (laurentRepresentative R (a i))) = r.N a t := by
  rw [dimension_eq_rank_difference r _ ⟨a, (0 : Matrix Empty ι R), t⟩]
  · simp only [RankPresentation.residueCount, r.rank_from_rows_zero, r.zero, sub_zero]
  · rw [SubmoduleModel.Sub.val_finset_sup, Finset.sup_univ_eq_iSup]
    refine (presented_empty_rows_eq_iSup a t).trans (iSup_congr fun i => Submodule.ext fun x => ?_)
    simp only [SubmoduleModel.Sub.mem_vectorImage, mem_level_submodule_iff, Submodule.mem_map, eq_comm (a := x)]
    rfl

theorem dim_matrix_step_constraints_eq {M : FiniteRankModel.{0} R} (A : ι → M.Sub κ) :
    FiniteRankModel.size2 (⨆ i, A i) = (M.rel (Finset.univ.sup A) ⊥).toReal := by
  rw [← Finset.sup_univ_eq_iSup]
  rfl

theorem LevelMatrixRank.exists_surjective_strict_of_complete : ∃ (M : FiniteRankModel.{0} R) (U : T → M.Sub Unit), Monotone U ∧ U ⊤ = ⊤ ∧
    ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → T) (t : Matrix κ ι R),
      FiniteRankModel.size2 (M := M) (⨆ i, SubmoduleModel.Sub.mapVector (fun k => t k i) (U (a i))) = r.N a t := by
  have h := dimension_satisfies_rank_nullity r
  obtain ⟨N, φ, hφ⟩ := (MeasuredSystem.of_dist_le2 (rankStructure R T) _ h.isMeasuredSystem_limLocalRel).exists_strict_preserving_rel
  have hlen : ∀ (ι : Type) [Fintype ι] (A : (rankStructure R T).Sub ι), N.rel (φ.app ι A) ⊥ = ENNReal.ofReal (residueCount r A) := by
    intro ι _ A
    rw [← φ.app_bot, hφ]
    simp only [inf_bot_eq, h.map_const_bot, sub_zero]
  have hfin : N.rel (⊤ : N.toSubmoduleModel.Sub Unit) ⊥ ≠ ∞ := by
    rw [← φ.app_top, hlen]
    exact ENNReal.ofReal_ne_top
  refine ⟨⟨N, hfin⟩, fun t => φ.app Unit (laurentRepresentative R t), fun _ _ e => φ.mono (level_submodule_monotone e), ?_, fun a t => ?_⟩
  · simp only [level_submodule_top, φ.app_top]
  · rw [dim_matrix_step_constraints_eq, ← dimension_sup_map_vector_eq_rank, ← ENNReal.toReal_ofReal (r := residueCount r _) (h.map_const_bot.ge.trans (h.mono bot_le)), ← hlen,
      φ.app_finset_sup]
    simp only [φ.app_vectorImage]

end AuxiliaryTheory.RankRealization2
