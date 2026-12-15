/- Reading edition
Constructs an error subspace from graded tails and intermediate subspaces, proves it
contains weighted substitution errors, and bounds its dimension.
-/

module

public import P.PrimeCoordinates.I.IntegerGradingsAndOppositeFiltrations
public import P.PrimeCoordinates.B.BinomialCoefficientSpacesAndEvaluation
public import P.Auxiliary.E.EndomorphismImagesAndDimensionBounds

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.BinomialFiltrationBounds
open FiniteRankModel
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} (G : IntegerGrading M)

theorem map_mem_of_upperTail {f : M.toSubmoduleModel.endomorphismAlgebra} {i : ℤ} {S : M.Sub Unit} (h : ∀ l ≥ i,
    endoRange (f * G.π l) ≤ S) {w : M.W}
    (hw : w ∈ toSubmodule2 (G.upperTail i)) : f.1 w ∈ toSubmodule2 S :=
  (G.endoMap_upperTail f i).le.trans (iSup₂_le h) ⟨_, hw, rfl⟩

theorem map_mem_of_lowerTail {f : M.toSubmoduleModel.endomorphismAlgebra} {i : ℤ} {S : M.Sub Unit} (h : ∀ l < i,
    endoRange (f * G.π l) ≤ S) {w : M.W}
    (hw : w ∈ toSubmodule2 (G.lowerTail i)) : f.1 w ∈ toSubmodule2 S :=
  (G.endoMap_lowerTail f i).le.trans (iSup₂_le h) ⟨_, hw, rfl⟩

theorem endoRange_zero_le (S : M.Sub Unit) : endoRange (0 : M.toSubmoduleModel.endomorphismAlgebra) ≤ S := by
  rintro _ ⟨x, -, rfl⟩
  exact S.1.zero_mem

theorem projection_range_le_upperTail {i l : ℤ} (h : i ≤ l) : endoRange (G.π l) ≤ G.upperTail i := le_iSup₂ (f :=
    fun l (_ : l ≥ i) => endoRange (G.π l)) l h
theorem projection_range_le_lowerTail {i l : ℤ} (h : l < i) : endoRange (G.π l) ≤ G.lowerTail i := le_iSup₂ (f :=
    fun l (_ : l < i) => endoRange (G.π l)) l h

theorem projection_mem_upperTail (i : ℤ) (w : M.W) : (G.π i).1 w ∈ toSubmodule2 (G.upperTail i) :=
    projection_range_le_upperTail G le_rfl ⟨fun _ => w, trivial, rfl⟩

theorem projection_mem_of_upperTail_succ {i : ℤ} {w : M.W} (hw : w ∈ toSubmodule2 (G.upperTail (i + 1))) (S :
    M.Sub Unit) : (G.π i).1 w ∈ toSubmodule2 S :=
  map_mem_of_upperTail G (fun l hl => by rw [G.trace_zero_on_real_span i l (by omega)]; exact endoRange_zero_le S) hw

theorem projection_mem_of_between_lowerTails {i : ℤ} {S : M.Sub Unit} (h₁ : G.lowerTail i ≤ S) (h₂ : S ≤ G.lowerTail (i + 1)) {w : M.W}
    (hw : w ∈ toSubmodule2 S) : (G.π i).1 w ∈ toSubmodule2 S := by
  have : (1 - G.π i).1 w ∈ toSubmodule2 S := map_mem_of_lowerTail G (fun l hl => by
    rcases eq_or_ne i l with rfl | hNonzero
    · rw [sub_mul, one_mul, G.idem, sub_self]; exact endoRange_zero_le S
    · rw [sub_mul, one_mul, G.trace_zero_on_real_span i l hNonzero, sub_zero]; exact (projection_range_le_lowerTail G
        (by omega)).trans h₁) (toSubmodule_mono h₂ hw)
  simpa using sub_mem hw this

theorem sum_projection_mul_projection (s : Finset ℤ) (l : ℤ) : (∑ i ∈ s, G.π i) * G.π l = if l ∈ s then G.π l else 0 := by
  rw [Finset.sum_mul, ← Finset.sum_ite_eq' s l fun _ => G.π l]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h
  · rw [h, G.idem]
  · exact G.trace_zero_on_real_span i l h

theorem projection_remainder_mem_tails (T : ℤ) (w : M.W) : (1 - ∑ i ∈ Finset.Ico (-T) T,
    G.π i).1 w ∈ toSubmodule2 (G.upperTail T ⊔ G.lowerTail (-T)) := by
  have : (fun _ => w) ∈ (G.upperTail T ⊔ G.lowerTail T).1 := by rw [(G.isCompl_step_of_no_atom T).sup_eq_top]; trivial
  obtain ⟨u, hu, v, hV, h⟩ := SubmoduleModel.Sub.mem_sup2.1 this
  rw [← show u () + v () = w from congrFun h (), map_add]
  refine add_mem (map_mem_of_upperTail G (fun l hl => ?_) (mem_iff_apply_unit_mem_to_submodule.1 hu))
    (map_mem_of_lowerTail G (fun l hl => ?_) (mem_iff_apply_unit_mem_to_submodule.1 hV))
  · rw [sub_mul, one_mul, sum_projection_mul_projection, ite_eq_right (by simp; omega), sub_zero]
    exact (projection_range_le_upperTail G hl).trans le_sup_left
  · rw [sub_mul, one_mul, sum_projection_mul_projection]
    split_ifs with h
    · rw [sub_self]; exact endoRange_zero_le _
    · rw [sub_zero]
      exact (projection_range_le_lowerTail G (by simp at h; omega)).trans le_sup_right

def errorSubspace (Lower : ℤ → M.Sub Unit) (T : ℤ) : M.Sub Unit :=
  G.upperTail T ⊔ G.lowerTail (-T) ⊔ (Finset.Ico (-T) T).sup fun i => G.upperTail i ⊓ Lower i

variable {Lower : ℤ → M.Sub Unit} {T : ℤ}

theorem mem_errorSubspace_of_projections {w : M.W} (h : ∀ i ∈ Finset.Ico (-T) T, (G.π i).1 w ∈ toSubmodule2 (Lower i)) :
    w ∈ toSubmodule2 (errorSubspace G Lower T) := by
  have h₁ : (1 - ∑ i ∈ Finset.Ico (-T) T, G.π i).1 w ∈ toSubmodule2 (errorSubspace G Lower T) :=
      toSubmodule_mono le_sup_left (projection_remainder_mem_tails G T w)
  have h₂ : ∑ i ∈ Finset.Ico (-T) T, (G.π i).1 w ∈ toSubmodule2 (errorSubspace G Lower T) := sum_mem fun i hi =>
    toSubmodule_mono ((Finset.le_sup (f := fun i => G.upperTail i ⊓ Lower i) hi).trans le_sup_right)
        ⟨projection_mem_upperTail G i w, h i hi⟩
  simpa using add_mem h₁ h₂

theorem weighted_subst_error_mem (h₁ : ∀ i, G.lowerTail i ≤ Lower i) (h₂ : ∀ i, Lower i ≤ G.lowerTail (i + 1)) {J : Type} [Fintype J]
    {f : J → M.W} {b : J → K} {c : ℤ → K}
    (h : ∀ i ∈ Finset.Ico (-T) T, ∀ j, f j ∈ toSubmodule2 (G.upperTail (i + 1)) ∨ f j ∈ toSubmodule2 (Lower i) ∨ b j = c i) :
    (G.subst_computed_inputs c).1 (∑ j, f j) - ∑ j, b j • f j ∈ toSubmodule2 (errorSubspace G Lower T) := by
  refine mem_errorSubspace_of_projections G fun i hi => ?_
  have e : (G.π i).1 ((G.subst_computed_inputs c).1 (∑ j, f j)) = c i • (G.π i).1 (∑ j, f j) :=
    LinearMap.congr_fun (congrArg Subtype.val (G.proj_mul_diagonal c i)) _
  rw [map_sub, e, map_sum, map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine sum_mem fun j _ => ?_
  rw [map_smul, ← sub_smul]
  rcases h i hi j with hj | hj | hj
  · exact Submodule.smul_mem _ _ (projection_mem_of_upperTail_succ G hj _)
  · exact Submodule.smul_mem _ _ (projection_mem_of_between_lowerTails G (h₁ i) (h₂ i) hj)
  · rw [hj, sub_self, zero_smul]; exact zero_mem _

theorem dim_finset_sup_le_sum {J : Type} (s : Finset J) (A : J → M.Sub Unit) : size2 (s.sup A) ≤ ∑ j ∈ s, size2 (A j) := by
  induction s using Finset.cons_induction with
  | empty => exact dim_bot.le
  | cons j s hj ih => rw [Finset.sup_cons, Finset.sum_cons]; exact (dim_sup_le_add _ _).trans (add_le_add le_rfl ih)

theorem dim_errorSubspace_le : size2 (errorSubspace G Lower T) ≤ size2 (G.upperTail T) + size2 (G.lowerTail (-T)) +
    ∑ i ∈ Finset.Ico (-T) T, size2 (G.upperTail i ⊓ Lower i) :=
  (dim_sup_le_add _ _).trans (add_le_add (dim_sup_le_add _ _) (dim_finset_sup_le_sum _ _))

end AuxiliaryTheory.PrimeCoordinates.BinomialFiltrationBounds
