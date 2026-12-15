/- Reading edition
Computes the two-coordinate grading and its interaction with coordinate hyperplanes, then
constructs a shear followed in composition by a sign change acting on twisted blocks.
-/

module

public import P.CoordinateModels.G.GradedFinitaryCoordinateActions

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.CoordinateModels.TwistedBlockOrbits
open AuxiliaryTheory.PrimeCoordinates
variable {p m a b : ℕ}

def selectedPoint (a b : ℕ) : ℕ →₀ ℤ := Finsupp.single a 1 + Finsupp.single b 1
theorem selectedPoint_apply (h : a ≠ b) (l : ℕ) : selectedPoint a b l = if l ∈ ({a, b} : Finset ℕ) then 1 else 0 := by
  simp only [selectedPoint, Finsupp.add_apply, Finsupp.single_apply, Finset.mem_insert, Finset.mem_singleton]
  grind
theorem levelSet_selectedPoint_one (h : a ≠ b) : levelSet p m (selectedPoint a b) 1 = .span _ {basisVector a, basisVector b} := by
  have : {l | selectedPoint a b l = 1} = {a, b} := Set.ext fun l => by
    simp only [Set.mem_ofPred_eq, selectedPoint_apply h, Finset.mem_insert, Finset.mem_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    grind
  rw [levelSet, this, Finsupp.supported_eq_span_single, Set.image_pair]

theorem toFamily_neg (v : LevelVector p m) : toFamily2 (-v) = toFamily2 v := by
  rw [← neg_one_smul (ZMod (p ^ (m + 1))) v]
  exact Submodule.span_singleton_smul_eq isUnit_neg_one v
theorem toFamily_nsmul_unit_smul {u : ZMod (p ^ (m + 1))} (hu : IsUnit u) (n : ℕ) (v : LevelVector p m) :
    toFamily2 (n • u • v) = toFamily2 (n • v) := by
  rw [smul_comm]
  exact Submodule.span_singleton_smul_eq hu _
theorem slopeBlock_fg (i : ℕ) (s : ZMod (p ^ (m + 1))) : (twistedBlock i a b s).FG :=
  (Submodule.fg_span_singleton _).sup (Submodule.fg_span_singleton _)
theorem fg_span_pair (v w : LevelVector p m) : (Submodule.span _ {v, w} : Condition p m).FG := Submodule.fg_span (Set.toFinite _)
theorem twistedBlock_le_span_pair (i : ℕ) (s : ZMod (p ^ (m + 1))) : twistedBlock i a b s ≤ .span _ {basisVector a, basisVector b} := by
  have ha : basisVector a ∈ (.span _ {basisVector a, basisVector b} : Condition p m) := Submodule.subset_span (by simp)
  have hb : basisVector b ∈ (.span _ {basisVector a, basisVector b} : Condition p m) := Submodule.subset_span (by simp)
  exact sup_le ((Submodule.span_singleton_le_iff_mem ..).2 (nsmul_mem (add_mem ha (Submodule.smul_mem _ _ hb)) _))
    ((Submodule.span_singleton_le_iff_mem ..).2 (nsmul_mem hb _))
theorem skewLattice_eq_twistedBlock {g : LinearGroup p m} (h₀ : PrimeCoordinates.survives g 0 =
    basisVector a) (h₁ : PrimeCoordinates.survives g 1 = basisVector b) (s : ZMod (p ^ (m + 1))) :
    skewLattice g s = twistedBlock 0 a b s := by
  rw [skewLattice, twistedBlock, h₀, h₁, Submodule.span_insert, pow_zero, one_smul, zero_add, pow_one, Nat.cast_smul_eq_nsmul]

theorem hyp_sup_span_pair_eq_top [Fact p.Prime] : hyp 1 a ⊔ .span _ {basisVector a, basisVector b} = (⊤ : Condition p m) :=
  top_le_iff.1 ((isCompl_span_hyp (1 : LinearGroup p m) a).symm.sup_eq_top.ge.trans
    (sup_le_sup_left (Submodule.span_mono (by simp [survives_one])) _))
theorem hyp_inf_span_pair [Fact p.Prime] (h : a ≠ b) : hyp 1 a ⊓ .span _ {basisVector a, basisVector b} =
    (toFamily2 (basisVector b) : Condition p m) := by
  have le : (toFamily2 (basisVector b) : Condition p m) ≤ hyp 1 a :=
    (Submodule.span_singleton_le_iff_mem ..).2 (mem_hyp_one_iff.2 (Finsupp.single_eq_of_ne h))
  rw [Submodule.span_insert, sup_comm, inf_comm, sup_inf_assoc_of_le _ le,
    ← survives_one a, (isCompl_span_hyp (1 : LinearGroup p m) a).inf_eq_bot, sup_bot_eq]

theorem scaleCoordinate_twistedBlock (h : a ≠ b) (u : (ZMod (p ^ (m + 1)))ˣ) (i : ℕ) (s : ZMod (p ^ (m + 1))) :
    modularAction (scaleCoordinate b u) (twistedBlock i a b s) = twistedBlock i a b (s * u.1) := by
  rw [twistedBlock, twistedBlock, modularAction, Submodule.map_sup, ← modularAction, ← modularAction,
      modularAction_span_singleton, modularAction_span_singleton, map_nsmul, map_nsmul, map_add, map_smul,
      scaleCoordinate_basis_self,
    scaleCoordinate_basis_of_ne u h, toFamily_nsmul_unit_smul u.isUnit, smul_smul]

def pairReflection (p m a b : ℕ) : LinearGroup p m := transvectionElem a (basisVector b) * scaleCoordinate b (-1)
theorem pairReflection_basis_left (h : a ≠ b) : (pairReflection p m a b).1 (basisVector a) = basisVector a + basisVector b := by
  rw [pairReflection, LinearGroup.mul_apply2, scaleCoordinate_basis_of_ne _ h, shear_basis_self, Finsupp.erase_single_ne h]
theorem pairReflection_basis_right (h : a ≠ b) : (pairReflection p m a b).1 (basisVector b) = -basisVector b := by
  rw [pairReflection, LinearGroup.mul_apply2, scaleCoordinate_basis_self, map_smul, shear_basis_of_ne _ h.symm,
      Units.val_neg, Units.val_one, neg_one_smul]
theorem pairReflection_twistedBlock_one (h : a ≠ b) : modularAction (pairReflection p m a b) (twistedBlock 0 a b 1) =
    twistedBlock 0 a b 0 := by
  rw [twistedBlock, twistedBlock, modularAction, Submodule.map_sup, ← modularAction, ← modularAction,
      modularAction_span_singleton, modularAction_span_singleton, map_nsmul, map_nsmul, map_add, map_smul,
      pairReflection_basis_left h,
    pairReflection_basis_right h, smul_neg (p ^ (0 + 1)), toFamily_neg, one_smul, zero_smul, add_neg_cancel_right, add_zero]
theorem pairReflection_mapsLevels (h : a ≠ b) : mapsLevels (pairReflection p m a b) (selectedPoint a b) (selectedPoint a b) := by
  refine (shear_preserves_grading ?_).mul (scaleCoordinate_preserves_grading _ b _)
  rw [Finsupp.erase_single_ne h, selectedPoint_apply h a, ite_eq_left (by simp), levelSet_selectedPoint_one h]
  exact Submodule.subset_span (by simp)

end AuxiliaryTheory.CoordinateModels.TwistedBlockOrbits
