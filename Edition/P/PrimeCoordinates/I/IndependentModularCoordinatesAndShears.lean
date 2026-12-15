/- Reading edition
Proves uniformity and independence of distinct modular coordinates and constructs additive
renamings that shear one coordinate while fixing the other.
-/

module

public import P.PrimeCoordinates.L.LocalProbabilityAndIndependentCouplings
public import P.PrimeCoordinates.F.FiniteIntervalAveragesAndEntropyBounds

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.FiniteProbability

variable {q q' : ℕ}

theorem coord_dependsOn_singleton (q l : ℕ) : DependsOn (coord2 q l) (({digitIndex q l} : Finset CoordSlot) : Set CoordSlot) :=
  fun ω ω' h => by simp only [coord2, h (digitIndex q l) (by simp)]

def initialNodeLabel [NeZero q] (h : 2 ≤ q) (l : ℕ) : Fin (SizedIndex.size (digitIndex q l)) ≃ ZMod q :=
  (finCongr (Nat.sub_add_cancel h)).trans (finEquivZMod q)
theorem coord_eq_digit_equiv [NeZero q] (h : 2 ≤ q) (l : ℕ) (ω : SampleDomain) : coord2 q l ω =
    initialNodeLabel h l (ω (digitIndex q l)) := rfl

theorem nondegenerate_coord [NeZero q] (h : 2 ≤ q) (l : ℕ) : Uniform2 (coord2 q l) :=
  (nondegenerate_coord_family h (σ := Unit) ⟨fun _ => l, fun _ _ _ => rfl⟩).comp (uniform_fibers_equiv (Equiv.funUnique Unit _))

theorem indep_coord_of_digit_index_ne {l l' : ℕ} (ne : digitIndex q l ≠ digitIndex q' l') : Indep (coord2 q l) (coord2 q' l') :=
  indep_of_disjoint_supports (coord_dependsOn_singleton q l) (coord_dependsOn_singleton q' l') (by simpa using ne)

section Shift
variable [NeZero q] (h : 2 ≤ q) (firstIndex : ℕ) (q' secondIndex : ℕ)

def shear (v : ℤ) (ω : SampleDomain) : SampleDomain :=
  Function.update ω (digitIndex q firstIndex) ((initialNodeLabel h firstIndex).symm (coord2 q firstIndex ω -
      (v * (coord2 q' secondIndex ω).val : ℤ)))

theorem coord_shear_target (v : ℤ) (ω : SampleDomain) :
    coord2 q firstIndex (shear h firstIndex q' secondIndex v ω) = coord2 q firstIndex ω - (v * (coord2 q' secondIndex ω).val : ℤ) := by
  rw [coord_eq_digit_equiv h, shear, Function.update_self, Equiv.apply_symm_apply]
theorem shear_apply_of_ne (v : ℤ) (ω : SampleDomain) {n : CoordSlot} (hn : n ≠ digitIndex q firstIndex) :
    shear h firstIndex q' secondIndex v ω n = ω n :=
  Function.update_of_ne hn _ _
theorem shear_zero (ω : SampleDomain) : shear h firstIndex q' secondIndex 0 ω = ω := by
  simp [shear, coord_eq_digit_equiv h]

variable {firstIndex q' secondIndex} (ne : digitIndex q firstIndex ≠ digitIndex q' secondIndex)
include ne
theorem coord_shear_source (v : ℤ) (ω : SampleDomain) : coord2 q' secondIndex (shear h firstIndex q' secondIndex v ω) =
    coord2 q' secondIndex ω := by
  rw [coord2, shear_apply_of_ne _ _ _ _ _ _ ne.symm, coord2]
theorem shear_shear (v v' : ℤ) (ω : SampleDomain) :
    shear h firstIndex q' secondIndex v (shear h firstIndex q' secondIndex v' ω) = shear h firstIndex q' secondIndex (v + v') ω := by
  rw [shear, coord_shear_target, coord_shear_source h ne, shear, Function.update_idem, shear]
  congr 2
  push_cast
  ring

def shearPerm (v : ℤ) : Equiv.Perm SampleDomain where
  toFun := shear h firstIndex q' secondIndex v
  invFun := shear h firstIndex q' secondIndex (-v)
  left_inv ω := by rw [shear_shear h ne, neg_add_cancel, shear_zero]
  right_inv ω := by rw [shear_shear h ne, add_neg_cancel, shear_zero]

theorem renaming_shear_perm (v : ℤ) : Renaming (shearPerm h ne v) {digitIndex q firstIndex, digitIndex q' secondIndex} := by
  refine ⟨fun ω => funext fun n => shear_apply_of_ne _ _ _ _ _ _ fun e => n.2 (by simp [e]),
    fun ω ω' e => funext fun n => ?_⟩
  have hOmegaX : ω (digitIndex q firstIndex) = ω' (digitIndex q firstIndex) := congrFun e ⟨digitIndex q firstIndex, by simp⟩
  have hOmegaY : ω (digitIndex q' secondIndex) = ω' (digitIndex q' secondIndex) := congrFun e ⟨digitIndex q' secondIndex, by simp⟩
  change shear h firstIndex q' secondIndex v ω n = shear h firstIndex q' secondIndex v ω' n
  by_cases hn : n.1 = digitIndex q firstIndex
  · obtain ⟨n, hI⟩ := n
    subst hn
    simp only [shear, Function.update_self, coord2, hOmegaX, hOmegaY]
  · rw [shear_apply_of_ne _ _ _ _ _ _ hn, shear_apply_of_ne _ _ _ _ _ _ hn]
    exact congrFun e n

def shearRenaming (v : ℤ) : RenamingGroup := ⟨shearPerm h ne v, _, renaming_shear_perm h ne v⟩
theorem shear_renaming_add (v v' : ℤ) : shearRenaming h ne (v + v') = shearRenaming h ne v * shearRenaming h ne v' :=
  Subtype.ext (Equiv.ext fun ω => (shear_shear h ne v v' ω).symm)
theorem rename_shear_target (v : ℤ) :
    rename2 (shearRenaming h ne v) (coord2 q firstIndex) = fun ω => coord2 q firstIndex ω + (v * (coord2 q' secondIndex ω).val : ℤ) :=
  funext fun ω => (coord_shear_target h firstIndex q' secondIndex (-v) ω).trans (by push_cast; ring)
theorem rename_shear_source (v : ℤ) : rename2 (shearRenaming h ne v) (coord2 q' secondIndex) = coord2 q' secondIndex :=
  funext fun ω => coord_shear_source h ne (-v) ω
end Shift

end AuxiliaryTheory.PrimeCoordinates.FiniteProbability
