/- Reading edition
Represents lists of vector and torus-point pairs as finitely supported chains, proves
algebraic rules for scaled chains, and shows the associated projective numerators are
stable under reordering, addition, torus scaling and transvections.
-/

module

public import P.CoordinateModels.S.ShearWordFactorizationAndProjection
public import P.CoordinateModels.W.WittTeichmullerDefectIdeal
import P.CoordinateModels.G.GradingEquivarianceAndShearActions

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels
open MetricCone AuxiliaryTheory.PrimeCoordinates
variable {p m : ℕ} [Fact p.Prime] {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : TorusOrbits m Ω κ) {ι : Type}

abbrev CoeffChains (p m : ℕ) [Fact p.Prime] (ι : Type) := (ι → PrimeFieldClosure p) →₀ LevelVector p m
def toFinsupp2 (𝔴 : IndexedLevelList p m ι) : CoeffChains p m ι := (𝔴.map fun l => Finsupp.single l.2 l.1).sum
def dyadicScale (x : CoeffChains p m ι) : IndexedLevelList p m ι := x.support.toList.map fun t => (x t, t)
def scaleChain (χ : MulGroupRing (ι → PrimeFieldClosure p)) (w : LevelVector p m) : CoeffChains p m ι :=
    χ.coeff.mapRange (· • w) (zero_smul _ _)
theorem toFinsupp_toList (x : CoeffChains p m ι) : toFinsupp2 (dyadicScale x) = x := by
  rw [toFinsupp2, dyadicScale, List.map_map]
  exact (Finset.sum_map_toList _ _).trans (Finsupp.sum_single x)
theorem toFinsupp_append (𝔴 suffix : IndexedLevelList p m ι) : toFinsupp2 (𝔴 ++ suffix) = toFinsupp2 𝔴 +
    toFinsupp2 suffix := by simp [toFinsupp2]
theorem scaleChain_add (χ χ' : MulGroupRing (ι → PrimeFieldClosure p)) (w : LevelVector p m) : scaleChain (χ + χ') w =
    scaleChain χ w + scaleChain χ' w := by
  ext1 t
  simp [scaleChain, add_smul]
theorem scaleChain_neg (χ : MulGroupRing (ι → PrimeFieldClosure p)) (w : LevelVector p m) : scaleChain (-χ) w = -scaleChain χ w := by
  ext1 t
  simp [scaleChain]
theorem scaleChain_zero (w : LevelVector p m) : scaleChain (0 : MulGroupRing (ι → PrimeFieldClosure p)) w = 0 := by simp [scaleChain]
theorem scaleChain_single (z : ℤ) (t : ι → PrimeFieldClosure p) (w : LevelVector p m) : scaleChain (z • monoElt t) w =
    Finsupp.single t (z • w) := by
  simp [scaleChain, monoElt]
theorem toFinsupp_cons (l : LevelVector p m × (ι → PrimeFieldClosure p)) (𝔴 : IndexedLevelList p m ι) :
    toFinsupp2 (l :: 𝔴) = Finsupp.single l.2 l.1 + toFinsupp2 𝔴 := by
  simp [toFinsupp2]
theorem scaleChain_apply (χ : MulGroupRing (ι → PrimeFieldClosure p)) (w : LevelVector p m) (t : ι →
    PrimeFieldClosure p) : scaleChain χ w t = χ.coeff t • w := rfl
theorem scaleChain_mul_single (s : ι → PrimeFieldClosure p) (χ : MulGroupRing (ι → PrimeFieldClosure p)) (w : LevelVector p m) :
    scaleChain (monoElt s * χ) w = (scaleChain χ w).mapDomain (s * ·) := by
  induction χ using MonoidAlgebra.induction_linear with
  | zero => simp [scaleChain_zero]
  | add χ χ' h h' => rw [mul_add, scaleChain_add, scaleChain_add, Finsupp.mapDomain_add, h, h']
  | single t z => simp [scaleChain, monoElt, MonoidAlgebra.single_mul_single]
theorem fst_eq_of_mem_toList {x : CoeffChains p m ι} {l : LevelVector p m × (ι → PrimeFieldClosure p)} (h :
    l ∈ dyadicScale x) : l.1 = x l.2 := by
  obtain ⟨t, _, rfl⟩ := List.mem_map.1 h
  rfl
theorem scaleChain_add_apply_eq_zero {a b : ℕ} (hab : a ≠ b) (χ : MulGroupRing (ι → PrimeFieldClosure p)) {y :
    CoeffChains p m ι} (hy : ∀ t, y t a = 0)
    (t : ι → PrimeFieldClosure p) : (scaleChain χ (basisVector b) + y : CoeffChains p m ι) t a = 0 := by
  rw [Finsupp.add_apply, Finsupp.add_apply, hy, scaleChain_apply, Finsupp.smul_apply, Finsupp.single_eq_of_ne hab,
    _root_.smul_zero, add_zero]
private theorem toFinsupp_map_mul (s : ι → PrimeFieldClosure p) (𝔴 : IndexedLevelList p m ι) :
    toFinsupp2 (𝔴.map fun l => (l.1, s * l.2)) = (toFinsupp2 𝔴).mapDomain (s * ·) := by
  induction 𝔴 with
  | nil => simp [toFinsupp2]
  | cons l 𝔴 ih => rw [List.map_cons, toFinsupp_cons, toFinsupp_cons, ih, Finsupp.mapDomain_add, Finsupp.mapDomain_single]
private def coordinateTransfer (a b : ℕ) : CoeffChains p m ι →+ CoeffChains p m ι :=
  Finsupp.mapRange.addMonoidHom
    ((Finsupp.lapply (R := ZMod (p ^ (m + 1))) a).smulRight (basisVector b : LevelVector p m)).toAddMonoidHom
private theorem coordShift_apply (a b : ℕ) (x : CoeffChains p m ι) (t : ι → PrimeFieldClosure p) :
    coordinateTransfer a b x t = x t a • basisVector b := rfl
private theorem toFinsupp_flatMap (a b : ℕ) (s : ι → PrimeFieldClosure p) (𝔴 : IndexedLevelList p m ι) :
    toFinsupp2 (𝔴.flatMap fun l => [l, (l.1 a • basisVector b, s * l.2)]) = toFinsupp2 𝔴 + (coordinateTransfer a b
        (toFinsupp2 𝔴)).mapDomain (s * ·) := by
  induction 𝔴 with
  | nil => simp [toFinsupp2]
  | cons l 𝔴 ih =>
    have h : coordinateTransfer a b (Finsupp.single l.2 l.1 : CoeffChains p m ι) = Finsupp.single l.2 (l.1 a • basisVector b) :=
      Finsupp.mapRange_single (hf := map_zero _)
    rw [List.flatMap_cons, toFinsupp_append, ih, toFinsupp_cons, toFinsupp_cons, toFinsupp_cons, map_add, h, Finsupp.mapDomain_add,
      Finsupp.mapDomain_single, show toFinsupp2 ([] : IndexedLevelList p m ι) = 0 from rfl]
    abel

namespace TorusOrbits
private theorem stable_toList_erase (x : CoeffChains p m ι) (t : ι → PrimeFieldClosure p) :
    UniformGeometricApprox p (X.orbitPoint (dyadicScale x)) (X.orbitPoint ((x t, t) :: dyadicScale (x.erase t))) := by
  classical
  by_cases ht : x t = 0
  · refine UniformGeometricApprox.of_eq2 fun D i => ?_
    rw [word_point_cons, ht, torusConjugate_zero_vector, one_smul, Finsupp.erase_of_notMem_support (by simpa using ht)]
  · have h : dyadicScale (x.erase t) = (x.support.erase t).toList.map fun s => (x s, s) := by
      rw [dyadicScale, Finsupp.support_erase]
      refine List.map_congr_left fun s hs => ?_
      rw [Finsupp.erase_ne (Finset.ne_of_mem_erase (Finset.mem_toList.1 hs))]
    rw [h, dyadicScale]
    refine X.packed_stages_of_word_perm (List.Perm.map (fun s => (x s, s)) (l₂ := t :: (x.support.erase t).toList) ?_)
    have h' := Finset.toList_insert (Finset.notMem_erase t x.support)
    rwa [Finset.insert_erase (Finsupp.mem_support_iff.2 ht)] at h'
private theorem stable_toList_toFinsupp (𝔴 : IndexedLevelList p m ι) : UniformGeometricApprox p (X.orbitPoint 𝔴)
    (X.orbitPoint (dyadicScale (toFinsupp2 𝔴))) := by
  induction 𝔴 with
  | nil => exact UniformGeometricApprox.of_eq2 fun D i => by simp [toFinsupp2, dyadicScale]
  | cons l 𝔴 ih =>
    have h := (ih.trans (X.stable_toList_erase (toFinsupp2 𝔴) l.2)).smul fun D i => X.indicatorWeight 0 l.1 D (l.2 i)
    refine ((UniformGeometricApprox.of_eq2 fun D i => X.word_point_cons l 𝔴 D i).trans h).trans
      ((UniformGeometricApprox.of_eq2 fun D i => ?_).trans (X.stable_toList_erase (toFinsupp2 (l :: 𝔴)) l.2).symm)
    rw [toFinsupp_cons, word_point_cons, word_point_cons, Finsupp.erase_add, Finsupp.erase_single, zero_add, Finsupp.add_apply,
      Finsupp.single_eq_same, torusConjugate_add, mul_smul]
theorem stable_of_toFinsupp_eq {𝔴 suffix : IndexedLevelList p m ι} (h : toFinsupp2 𝔴 = toFinsupp2 suffix) :
    UniformGeometricApprox p (X.orbitPoint 𝔴) (X.orbitPoint suffix) :=
  (X.stable_toList_toFinsupp 𝔴).trans (h ▸ (X.stable_toList_toFinsupp suffix).symm)
def chainAction (x : CoeffChains p m ι) : ℕ → ι → ValPreservingAut (Ω.Sub Unit) := X.orbitAt (dyadicScale x)
def projectiveNumerator (x : CoeffChains p m ι) : ℕ → ι → Ω.F := X.orbitPoint (dyadicScale x)
theorem stable_projectiveNumerator (𝔴 : IndexedLevelList p m ι) : UniformGeometricApprox p (X.orbitPoint 𝔴)
    (X.projectiveNumerator (toFinsupp2 𝔴)) := X.stable_of_toFinsupp_eq (toFinsupp_toList _).symm
theorem projectiveNumerator_zero (D : ℕ) (i : ι) : X.projectiveNumerator (0 : CoeffChains p m ι) D i =
    X.ζ (toFamily2 (basisVector 0)) := by
  simp [projectiveNumerator, dyadicScale, orbitPoint_nil]
theorem stable_action_add (𝔴 : IndexedLevelList p m ι) (x : CoeffChains p m ι) : UniformGeometricApprox p (fun D i =>
    X.orbitAt 𝔴 D i • X.projectiveNumerator x D i) (X.projectiveNumerator (toFinsupp2 𝔴 + x)) :=
  (UniformGeometricApprox.of_eq2 fun D i => (X.orbitPoint_append 𝔴 (dyadicScale x) D i).symm).trans
      (X.stable_of_toFinsupp_eq (by rw [toFinsupp_append, toFinsupp_toList, toFinsupp_toList]))
theorem stable_chainAction_add (x y : CoeffChains p m ι) : UniformGeometricApprox p (fun D i =>
    X.chainAction x D i • X.projectiveNumerator y D i) (X.projectiveNumerator (x + y)) := by
  simpa only [toFinsupp_toList, chainAction] using X.stable_action_add (dyadicScale x) y
theorem chainAction_smul_of_le_hyp (x : CoeffChains p m ι) (D : ℕ) (i : ι) {N : Condition p m} (h : isTame N) (hN : N ≤ hyp 1 0) :
    X.chainAction x D i • X.ζ N = X.ζ N := by
  rw [chainAction]
  induction dyadicScale x with
  | nil => exact one_smul _ _
  | cons l 𝔴 ih => rw [shear_product_cons, mul_smul, ih, X.torusConjugate_smul_of_le_hyp 0 _ D _ h hN]
theorem stable_projectiveNumerator_single (w : LevelVector p m) : UniformGeometricApprox p (X.projectiveNumerator
    (Finsupp.single (1 : ι → PrimeFieldClosure p) w)) fun _ _ => (X.affineLineGrading w).up := by
  have h : toFinsupp2 [(w, (1 : ι → PrimeFieldClosure p))] = Finsupp.single 1 w := by simp [toFinsupp2]
  refine (h ▸ (X.stable_projectiveNumerator [(w, 1)]).symm).trans (UniformGeometricApprox.of_eq2 fun D i => ?_)
  have h1 : Units.mk0 (1 : PrimeFieldClosure p) one_ne_zero = 1 := Units.ext rfl
  rw [word_point_cons, orbitPoint_nil]
  change X.indicatorWeight 0 w D 1 • _ = _
  rw [indicatorWeight, dite_eq_right one_ne_zero, h1, map_one, inv_one, map_one, one_mul, mul_one,
    X.action_smul_zeta _ (admissible_line _), modularAction_span_singleton, transvectionElem_apply, Finsupp.single_eq_same, one_smul]
  rfl
theorem projectiveNumerator_over {𝒩 : Set (Condition p m)} {W : Condition p m} (hW : ∀ u ∈ W,
    toFamily2 (basisVector 0 + u.erase 0) ∈ 𝒩) (hH : hyp 1 0 ∈ 𝒩)
    {x : CoeffChains p m ι} (h : ∀ t, x t ∈ W) (D : ℕ) (i : ι) : X.Over 𝒩 (X.projectiveNumerator x D i) := by
  refine X.word_filtration_over hW hH D fun l hl => ?_
  obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
  exact fst_eq_of_mem_toList hl' ▸ h l'.2

variable {a b : ℕ} (ha : a ≠ 0) (χ : MulGroupRing (ι → PrimeFieldClosure p)) {y : CoeffChains p m ι} (hy : ∀ t, y t a = 0)
include ha hy
theorem stable_torus_scale (r : ι → (PrimeFieldClosure p)ˣ) : UniformGeometricApprox p (fun D i =>
    unitAction2 ((X.coordGrading a).tor p D (r i)) • X.projectiveNumerator (scaleChain χ (basisVector a) + y) D i)
    (X.projectiveNumerator (scaleChain (monoElt (fun i => (r i : PrimeFieldClosure p)) * χ) (basisVector a) + y)) := by
  have c₁ : ∀ D i, GradingEquivariant (X.gradingOf (Finsupp.single 0 1 + Finsupp.single a 1)) (X.chainAction
      (scaleChain χ (basisVector a)) D i) :=
    X.shear_product_grading_equivariant fun x hx l _ hl => by
      obtain rfl : l = a := by
        by_contra h
        exact hl (by rw [fst_eq_of_mem_toList hx, scaleChain_apply, Finsupp.smul_apply, Finsupp.single_eq_of_ne h, _root_.smul_zero])
      simp [ha, ha.symm]
  have c₂ : ∀ D i, GradingEquivariant (X.coordGrading a) (X.chainAction y D i) :=
      X.shear_product_grading_equivariant fun x hx l _ hl => by
    have h : l ≠ a := fun h => hl (by rw [fst_eq_of_mem_toList hx, h, hy])
    rw [Finsupp.single_eq_of_ne h, Finsupp.single_eq_of_ne ha.symm]
  have y₀ : PrimeEventualFamily (X.coordGrading 0) p (X.projectiveNumerator y) := X.word_point_eventual_grading_bound _
  have hStepRel : PrimeEventualFamily (X.coordGrading a) p (X.projectiveNumerator y) :=
    (PrimeEventualFamily.of_cancels fun _ _ => X.gradingOf_cancels_zeta (admissible_line (basisVector 0))
        (homogeneous_basis_line _ 0)).smul_of_grading_equivariant c₂
  have fix : ∀ D i, unitAction2 ((X.coordGrading a).tor p D (r i)) • X.projectiveNumerator y D i =
      X.projectiveNumerator y D i := fun D i => by
    rw [projectiveNumerator, word_point_eq_shear_product_smul, ← mul_smul, ← chainAction, ← (c₂ D i).commute_tor,
        mul_smul, coordGrading, tor_fixes_basis_line]
  have q₀ := (X.word_point_eventual_grading_bound (dyadicScale (scaleChain χ (basisVector a) +
      y))).of_packed_stages (X.stable_chainAction_add _ y).symm
  have hCombinedRel := bounded_add ((bounded_add y₀ hStepRel).smul_of_grading_equivariant c₁) (bounded_neg q₀)
  rw [add_neg_cancel_comm] at hCombinedRel
  have s₁ := ((stable_torus_add q₀ hCombinedRel r).smul fun D i => unitAction2 ((X.coordGrading 0).tor p D (r i))⁻¹).symm
  have s₂ := (stable_torus_add y₀ hStepRel r).smul fun D i => unitAction2 ((X.coordGrading 0).tor p D (r i))⁻¹ *
      X.chainAction (scaleChain χ (basisVector a)) D i
  have s₃ := X.stable_action_add ((dyadicScale (scaleChain χ (basisVector a))).map fun x => (x.1, (fun i =>
      (r i : PrimeFieldClosure p)) * x.2)) y
  rw [toFinsupp_map_mul, toFinsupp_toList, ← scaleChain_mul_single] at s₃
  refine ((X.stable_chainAction_add _ y).symm.smul _).trans (((UniformGeometricApprox.of_eq2 fun D i => ?_).trans s₁).trans
    (((UniformGeometricApprox.of_eq2 fun D i => ?_).trans s₂).trans ((UniformGeometricApprox.of_eq2 fun D i => ?_).trans s₃)))
  · rw [map_mul, mul_smul, map_inv]
    exact (inv_smul_smul _ _).symm
  · rw [mul_smul, ← mul_smul _ (X.chainAction _ D i), ← (c₁ D i).commute_tor, mul_smul]
  · rw [map_mul, mul_smul (unitAction2 _) (unitAction2 _), ← X.tor_conjugate_shear_product, mul_smul _ (unitAction2 _)]
    exact congrArg _ (congrArg _ (fix D i))
theorem stable_torusConjugate_shift (hb : b ≠ 0) (hab : a ≠ b) (s : ι → PrimeFieldClosure p) :
    UniformGeometricApprox p (fun D i => X.indicatorWeight a (basisVector b) D (s i) • X.projectiveNumerator
        (scaleChain χ (basisVector a) + y) D i)
      (X.projectiveNumerator (scaleChain χ (basisVector a) + (scaleChain (monoElt s * χ) (basisVector b) + y))) := by
  classical
  let r : ι → (PrimeFieldClosure p)ˣ := fun i => if h : s i = 0 then 1 else Units.mk0 _ h
  let ε : ι → PrimeFieldClosure p := fun i => if s i = 0 then 0 else 1
  let g : ι → ValPreservingAut (Ω.Sub Unit) := fun i => if s i = 0 then 1 else X.a (transvectionElem a (basisVector b))
  have hs : monoElt ε * monoElt (fun i => (r i : PrimeFieldClosure p)) = monoElt s := by
    rw [monoElt, monoElt, MonoidAlgebra.single_mul_single, one_mul, monoElt]
    congr 1
    funext i
    by_cases h : s i = 0 <;> simp [ε, r, h]
  have hγ : ∀ D i, X.indicatorWeight a (basisVector b) D (s i) =
      (unitAction2 ((X.coordGrading a).tor p D (r i)))⁻¹ * g i * unitAction2 ((X.coordGrading a).tor p D (r i)) := fun D i => by
    by_cases h : s i = 0 <;> simp [indicatorWeight, r, g, h]
  have hy' := scaleChain_add_apply_eq_zero hab (monoElt s * χ) hy
  set χ' := monoElt (fun i => (r i : PrimeFieldClosure p)) * χ with hχ'
  have hc : coordinateTransfer a b (scaleChain χ' (basisVector a) + y) = scaleChain χ' (basisVector b) := by
    ext1 t
    rw [coordShift_apply, Finsupp.add_apply, Finsupp.add_apply, hy, add_zero, scaleChain_apply, scaleChain_apply, Finsupp.smul_apply,
      Finsupp.single_eq_same, smul_assoc, one_smul]
  have s₁ := (X.stable_torus_scale ha χ hy r).smul fun _ i => g i
  have s₂ := X.stable_projectiveNumerator ((dyadicScale (scaleChain χ' (basisVector a) + y)).flatMap fun l =>
      [l, (l.1 a • basisVector b, ε * l.2)])
  rw [toFinsupp_flatMap, toFinsupp_toList, hc, ← scaleChain_mul_single, hχ', ← mul_assoc, hs, add_assoc, add_comm y] at s₂
  have s₃ := (s₁.trans ((UniformGeometricApprox.of_eq2 fun D i =>
      X.conditional_basis_shear_word_point ha hb hab s _ D i).trans s₂)).trans (X.stable_torus_scale ha χ hy' r).symm
  refine (UniformGeometricApprox.of_eq2 fun D i => ?_).trans ((s₃.smul fun D i =>
      (unitAction2 ((X.coordGrading a).tor p D (r i)))⁻¹).trans
    (UniformGeometricApprox.of_eq2 fun D i => inv_smul_smul _ _))
  rw [hγ, mul_smul, mul_smul]
theorem stable_torusConjugate_inv_shift (hb : b ≠ 0) (hab : a ≠ b) (s : ι → PrimeFieldClosure p) :
    UniformGeometricApprox p (fun D i => (X.indicatorWeight a (basisVector b) D (s i))⁻¹ • X.projectiveNumerator
        (scaleChain χ (basisVector a) + y) D i)
      (X.projectiveNumerator (scaleChain χ (basisVector a) + (scaleChain (-(monoElt s * χ)) (basisVector b) + y))) := by
  have hy' := scaleChain_add_apply_eq_zero hab (-(monoElt s * χ)) hy
  have h := X.stable_torusConjugate_shift ha χ hy' hb hab s
  rw [scaleChain_neg, add_neg_cancel_left, ← scaleChain_neg] at h
  exact (h.smul fun D i => (X.indicatorWeight a (basisVector b) D (s i))⁻¹).symm.trans
      (UniformGeometricApprox.of_eq2 fun D i => inv_smul_smul _ _)
end TorusOrbits

end AuxiliaryTheory.CoordinateModels
