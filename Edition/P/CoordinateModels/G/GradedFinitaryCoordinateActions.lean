/- Reading edition
Describes actions on modular blocks and grading components, computes elementary shears and
unit scalings, and constructs an automorphism sending two basis vectors to prescribed
distinct coordinates.
-/

module

public import P.CoordinateModels.T.TransvectionsAndIntegerGradings
public import P.CoordinateModels.S.SubmodulesModPowerPrime
public import P.PrimeCoordinates.F.FinitaryCoordinateSubspaces

@[expose] public section

open Filter
noncomputable section
namespace AuxiliaryTheory.CoordinateModels
open AuxiliaryTheory.PrimeCoordinates
variable {p m : ℕ} {k k' : ℕ →₀ ℤ} {g : LinearGroup p m}

theorem mem_grade_iff {c : ℤ} {v : LevelVector p m} : v ∈ levelSet p m k c ↔ ∀ l, k l ≠ c → v l = 0 := Finsupp.mem_supported' _ _

theorem mem_modularAction_iff {N : Condition p m} {v : LevelVector p m} : v ∈ modularAction g N ↔ g.1.symm v ∈ N :=
    Submodule.mem_map_equiv _

theorem modularAction_eq_of_mem_iff {N N' : Condition p m} (h : ∀ v, g.1 v ∈ N' ↔ v ∈ N) : modularAction g N = N' :=
  Submodule.ext fun v => by rw [mem_modularAction_iff, ← h, LinearEquiv.apply_symm_apply]

theorem modularAction_span_singleton (g : LinearGroup p m) (v : LevelVector p m) : modularAction g (toFamily2 v) = toFamily2 (g.1 v) := by
  rw [modularAction, Submodule.map_span, Set.image_singleton, LinearEquiv.coe_coe]

theorem survives_one (l : ℕ) : PrimeCoordinates.survives (1 : LinearGroup p m) l = basisVector l := rfl
theorem LinearGroup.mul_apply2 (g g' : LinearGroup p m) (v : LevelVector p m) : (g * g').1 v = g.1 (g'.1 v) := rfl

theorem mapsLevels.mul {g' : LinearGroup p m} {k'' : ℕ →₀ ℤ} (h : mapsLevels g k' k'') (h' : mapsLevels g' k k') :
    mapsLevels (g * g') k k'' :=
  fun c => by rw [← h c, ← h' c, modularAction, modularAction, modularAction, ← Submodule.map_comp]; rfl
theorem homogeneous_of_le_grade {N : Condition p m} {c : ℤ} (h : N ≤ levelSet p m k c) : PositivelyHomogeneous k N :=
  le_antisymm (le_iSup_of_le c (le_inf le_rfl h)) (iSup_le fun _ => inf_le_left)

theorem shear_basis_self (a : ℕ) (u : LevelVector p m) : (transvectionElem a u).1 (basisVector a) = basisVector a + u.erase a := by
  rw [transvectionElem_apply, Finsupp.single_eq_same, one_smul]
theorem shear_eq_self_of_coord_zero {a : ℕ} (u : LevelVector p m) {v : LevelVector p m} (h : v a =
    0) : (transvectionElem a u).1 v = v := by
  rw [transvectionElem_apply, h, zero_smul, add_zero]
theorem shear_basis_of_ne {a l : ℕ} (u : LevelVector p m) (h : l ≠ a) : (transvectionElem a u).1 (basisVector l) = basisVector l :=
  shear_eq_self_of_coord_zero u (Finsupp.single_eq_of_ne h.symm)
theorem shear_apply_self (a : ℕ) (u v : LevelVector p m) : (transvectionElem a u).1 v a = v a := by simp [transvectionElem_apply]
theorem shear_preserves_grading {a : ℕ} {u : LevelVector p m} (h : u.erase a ∈ levelSet p m k (k a)) :
    mapsLevels (transvectionElem a u) k k := fun c =>
  modularAction_eq_of_mem_iff fun v => by
    rcases eq_or_ne (k a) c with rfl | ne
    · rw [transvectionElem_apply, Submodule.add_mem_iff_left _ (Submodule.smul_mem _ _ h)]
    · refine ⟨fun H => ?_, fun H => ?_⟩
      · rwa [shear_eq_self_of_coord_zero u ((shear_apply_self a u v).symm.trans (mem_grade_iff.1 H a ne))] at H
      · rwa [shear_eq_self_of_coord_zero u (mem_grade_iff.1 H a ne)]

def scaleCoordinate (b : ℕ) (u : (ZMod (p ^ (m + 1)))ˣ) : LinearGroup p m :=
  MixedLift.finitaryDilatransvection (Finsupp.lapply b) ((u.1 - 1) • basisVector b) (by simp)
    ((eventually_gt_atTop b).mono fun l hl => by simp [Finsupp.single_eq_of_ne hl.ne])
variable {a b l : ℕ} (u : (ZMod (p ^ (m + 1)))ˣ)
theorem scaleCoordinate_apply (v : LevelVector p m) : (scaleCoordinate b u).1 v = v + v b • (u.1 - 1) • basisVector b :=
    MixedLift.finitaryDilatransvection_apply _ _ v
theorem scaleCoordinate_apply_self (v : LevelVector p m) : (scaleCoordinate b u).1 v b = u * v b := by
  simp [scaleCoordinate_apply, sub_mul, mul_comm (v b)]
theorem scaleCoordinate_apply_of_ne (h : l ≠ b) (v : LevelVector p m) : (scaleCoordinate b u).1 v l = v l := by
  simp [scaleCoordinate_apply, Finsupp.single_eq_of_ne h]
theorem scaleCoordinate_basis_self : (scaleCoordinate b u).1 (basisVector b) = u.1 • basisVector b := by
  rw [scaleCoordinate_apply, Finsupp.single_eq_same, one_smul, sub_smul, one_smul, add_sub_cancel]
theorem scaleCoordinate_basis_of_ne (h : l ≠ b) : (scaleCoordinate b u).1 (basisVector l) = basisVector l := by
  rw [scaleCoordinate_apply, Finsupp.single_eq_of_ne h.symm, zero_smul, add_zero]
theorem scaleCoordinate_eq_zero_iff (v : LevelVector p m) (l : ℕ) : (scaleCoordinate b u).1 v l = 0 ↔ v l = 0 := by
  rcases eq_or_ne l b with rfl | h
  · rw [scaleCoordinate_apply_self, Units.mul_right_eq_zero]
  · rw [scaleCoordinate_apply_of_ne u h]
theorem scaleCoordinate_preserves_grading (b : ℕ) (k : ℕ →₀ ℤ) : mapsLevels (scaleCoordinate b u) k k := fun _ =>
  modularAction_eq_of_mem_iff fun v => by simp only [mem_grade_iff, scaleCoordinate_eq_zero_iff]

def swapBasis (p m a b : ℕ) : LinearGroup p m :=
  ⟨Finsupp.domLCongr (Equiv.swap a b), ((eventually_ne_atTop a).and (eventually_ne_atTop b)).mono fun l hl => by
    rw [Finsupp.domLCongr_single, Equiv.swap_apply_of_ne_of_ne hl.1 hl.2]⟩
theorem swapNodes_basis (a b l : ℕ) : (swapBasis p m a b).1 (basisVector l) = basisVector (Equiv.swap a b l) :=
    Finsupp.domLCongr_single ..

theorem exists_basis_images_zero_one (h : a ≠ b) : ∃ g : LinearGroup p m, PrimeCoordinates.survives g 0 =
    basisVector a ∧ PrimeCoordinates.survives g 1 = basisVector b := by
  refine ⟨swapBasis p m 0 a * swapBasis p m 1 (Equiv.swap 0 a b), ?_, ?_⟩
  · have : Equiv.swap 0 a b ≠ 0 := fun e => h (by simpa using (Equiv.swap_apply_eq_iff.1 e).symm)
    rw [PrimeCoordinates.survives, LinearGroup.mul_apply2, swapNodes_basis,
        Equiv.swap_apply_of_ne_of_ne zero_ne_one this.symm, swapNodes_basis,
      Equiv.swap_apply_left]
  · rw [PrimeCoordinates.survives, LinearGroup.mul_apply2, swapNodes_basis, Equiv.swap_apply_left, swapNodes_basis, Equiv.swap_apply_self]

end AuxiliaryTheory.CoordinateModels
