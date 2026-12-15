/- Reading edition
Proves basic facts about lifted generator actions on Witt coordinate vectors, including
linearity, vanishing of selected coordinates, and preservation of primitivity via
reduction to the residue field and injectivity there.
-/

import P.NumberFields.S.SwapBasedOrbitLineRenamingPart2

noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.ProjectiveLineIndex
open AuxiliaryTheory ArithmeticCore.NumberFields
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector)

namespace LiftedActionBasicProperties
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

theorem liftedGeneratorAction_eq_linearCombination (g : LinearGroup p m) (v : WittCoordinates3 p) :
    liftedGeneratorAction g v = Finsupp.linearCombination (ResidueClosureWittVectors p) (fun l =>
        liftLevelVector (g.1 (basisVector l))) v :=
  (Finsupp.linearCombination_apply _ _).symm

theorem liftedGeneratorAction_apply_eq_zero (g : LinearGroup p m) (v : WittCoordinates3 p) (i : ℕ)
    (h : ∀ l, v l ≠ 0 → g.1 (basisVector l) i = 0) : liftedGeneratorAction g v i = 0 := by
  unfold liftedGeneratorAction
  rw [Finsupp.sum_apply]
  refine Finset.sum_eq_zero fun l hl => ?_
  simp [liftLevelVector, h l (Finsupp.mem_support_iff.1 hl)]

omit [Fact p.Prime] in
theorem apply_zero_of_mem_hyp_zero {a : LevelVector p m} (ha : a ∈ CoordinateModels.hyp (1 : LinearGroup p m) 0) : a 0 = 0 := by
  have hle : CoordinateModels.hyp (1 : LinearGroup p m) 0 ≤ LinearMap.ker (Finsupp.lapply 0) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨k, hk, rfl⟩
    change (Finsupp.single k (1 : ZMod (p ^ (m + 1)))) 0 = 0
    rw [Finsupp.single_apply]
    exact ite_eq_right_iff.2 fun h => absurd h (Set.mem_compl_singleton_iff.1 hk)
  simpa using hle ha

def residueCastHom (p m : ℕ) [Fact p.Prime] : ZMod (p ^ (m + 1)) →+* PrimeFieldClosure p :=
  ZMod.castHom (dvd_pow_self p m.succ_ne_zero) (PrimeFieldClosure p)

def reduceCoordinates2 : WittCoordinates3 p →+ (ℕ →₀ PrimeFieldClosure p) :=
  Finsupp.mapRange.addMonoidHom (WittVector.constantCoeff (p := p) (R := PrimeFieldClosure p)).toAddMonoidHom

def reduce (g : LinearGroup p m) : (ℕ →₀ PrimeFieldClosure p) →ₗ[PrimeFieldClosure p] (ℕ →₀ PrimeFieldClosure p) :=
  Finsupp.linearCombination (PrimeFieldClosure p) fun l => (g.1 (basisVector l)).mapRange (residueCastHom p m) (map_zero _)

theorem constantCoeff_val_cast (x : ZMod (p ^ (m + 1))) :
    WittVector.constantCoeff ((x.val : ResidueClosureWittVectors p)) = residueCastHom p m x := by
  rw [map_natCast, residueCastHom, ZMod.castHom_apply, ZMod.natCast_val]

theorem reduceMod_smul_liftLevelVector (x : ResidueClosureWittVectors p) (a : LevelVector p m) :
    reduceCoordinates2 (x • liftLevelVector a) = WittVector.constantCoeff x • a.mapRange (residueCastHom p m) (map_zero _) := by
  ext i
  show WittVector.constantCoeff (x * ((a i).val : ResidueClosureWittVectors p)) = WittVector.constantCoeff x * residueCastHom p m (a i)
  rw [map_mul, constantCoeff_val_cast]

theorem reduce_coordinates_lifted_generator_action (g : LinearGroup p m) (v : WittCoordinates3 p) :
    reduceCoordinates2 (liftedGeneratorAction g v) = reduce g (reduceCoordinates2 v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp [liftedGeneratorAction_eq_linearCombination]
  | add v w hWitness hw =>
    rw [liftedGeneratorAction_eq_linearCombination, map_add, ← liftedGeneratorAction_eq_linearCombination,
      ← liftedGeneratorAction_eq_linearCombination, map_add, hWitness, hw, map_add, map_add]
  | single l x =>
    rw [liftedGeneratorAction, Finsupp.sum_single_index (by rw [zero_smul]), reduceMod_smul_liftLevelVector]
    simp [reduceCoordinates2, reduce, Finsupp.linearCombination_single]

theorem reduce_mapRange (g : LinearGroup p m) (a : LevelVector p m) :
    reduce g (a.mapRange (residueCastHom p m) (map_zero _)) = (g.1 a).mapRange (residueCastHom p m) (map_zero _) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [Finsupp.mapRange_add (map_add _), map_add, ha, hb]
  | single l r =>
    have hSingle : (Finsupp.single l r : LevelVector p m) = r • basisVector l := by simp
    rw [Finsupp.mapRange_single, reduce, Finsupp.linearCombination_single, hSingle, map_smul]
    ext i
    simp

theorem reduce_injective (g : LinearGroup p m) : Function.Injective (reduce g) := by
  have hinv : (reduce g⁻¹).comp (reduce g) = LinearMap.id := by
    refine Finsupp.lhom_ext fun l b => ?_
    have hInvApply : (g⁻¹).1 (g.1 (basisVector l)) = basisVector l := by
      rw [← LinearEquiv.mul_apply, ← Subgroup.coe_mul, inv_mul_cancel]
      rfl
    have hSingle : reduce g (Finsupp.single l b) = b • (g.1 (basisVector l)).mapRange (residueCastHom p m) (map_zero _) :=
      Finsupp.linearCombination_single _ _ _
    rw [LinearMap.comp_apply, hSingle, map_smul, reduce_mapRange, hInvApply, Finsupp.mapRange_single, map_one,
        Finsupp.smul_single_one, LinearMap.id_apply]
  exact Function.LeftInverse.injective (g := reduce g⁻¹) fun w => LinearMap.congr_fun hinv w

theorem isUnit_iff_constantCoeff_ne_zero (x : ResidueClosureWittVectors p) : IsUnit x ↔ WittVector.constantCoeff x ≠ 0 :=
  ⟨fun h => (h.map _).ne_zero, fun h => WittVector.isUnit_of_coeff_zero_ne_zero x (by simpa using h)⟩

theorem is_primitive_lifted_generator_action (g : LinearGroup p m) {v : WittCoordinates3 p} (hWitness :
    v.IsPrimitive3) : (liftedGeneratorAction g v).IsPrimitive3 := by
  obtain ⟨l, hl⟩ := hWitness
  have hNonzero : reduceCoordinates2 v ≠ 0 := fun h =>
    (isUnit_iff_constantCoeff_ne_zero _).1 hl (by simpa [reduceCoordinates2] using DFunLike.congr_fun h l)
  have hne' : reduceCoordinates2 (liftedGeneratorAction g v) ≠ 0 := by
    rw [reduce_coordinates_lifted_generator_action]
    exact fun h => hNonzero (reduce_injective g (h.trans (map_zero _).symm))
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hne'
  exact ⟨i, (isUnit_iff_constantCoeff_ne_zero _).2 (by simpa [reduceCoordinates2] using hi)⟩

end LiftedActionBasicProperties

open LiftedActionBasicProperties in
theorem liftedGeneratorAction_properties : LiftedActionBasicProperties := by
  intro p _ m g v i hDim _ hVecProp hWitness
  refine ⟨liftedGeneratorAction_apply_eq_zero g v 0 fun l hl => ?_, is_primitive_lifted_generator_action g hWitness,
    liftedGeneratorAction_apply_eq_zero g v i, fun c => ?_⟩
  · have hlNeZero : l ≠ 0 := by
      rintro rfl
      exact hl hDim
    have hmem : basisVector l ∈ CoordinateModels.hyp (1 : LinearGroup p m) 0 := Submodule.subset_span ⟨l, hlNeZero, rfl⟩
    refine apply_zero_of_mem_hyp_zero ?_
    rw [← hVecProp]
    exact Submodule.mem_map_of_mem hmem
  · simp only [liftedGeneratorAction_eq_linearCombination, map_smul]

end ArithmeticCore.NumberFields.AuxiliaryEstimates.ProjectiveLineIndex
