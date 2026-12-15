/- Reading edition
Defines equivariance under grading operators and proves how weighted shears, their
products and their action on coordinate lines interact with grading and torus actions.
-/

module

public import P.CoordinateModels.T.TorusOrbitPointsOfLevelLists
public import P.CoordinateModels.G.GradedFinitaryCoordinateActions

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels
open MetricCone AuxiliaryTheory.PrimeCoordinates

section commutesWithCalc
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

def GradingEquivariant (N : GradingRep M) (e : ValPreservingAut (M.Sub Unit)) : Prop :=
  ∀ f S, e.1 (S.mapEnd (N.subst_computed_inputs f)) = (e.1 S).mapEnd (N.subst_computed_inputs f)

namespace GradingEquivariant
variable {N : GradingRep M} {e e' : ValPreservingAut (M.Sub Unit)}
theorem one2 : GradingEquivariant N 1 := fun _ _ => rfl
theorem mul (h : GradingEquivariant N e) (h' : GradingEquivariant N e') : GradingEquivariant N (e * e') := fun f S => by
  change e.1 (e'.1 _) = (e.1 (e'.1 S)).mapEnd _
  rw [h', h]
theorem abelianProd {l : List (ValPreservingAut (M.Sub Unit))} (h : ∀ e ∈ l, GradingEquivariant N e) : GradingEquivariant N l.prod :=
  List.prod_induction _ (fun _ _ => mul) one2 h
theorem scaleParameter {u : (Compatibility M)ˣ} (h : N.commutesWithCalc u.1) : GradingEquivariant N (unitAction2 u) := fun f S => by
  change (S.mapEnd _).mapEnd u.1 = (S.mapEnd u.1).mapEnd _
  rw [← SubmoduleModel.Sub.mapEnd_mul, ← SubmoduleModel.Sub.mapEnd_mul, (h f).eq]
theorem stackedShiftMatrix (h : GradingEquivariant N e) {f : ℝ → K} {x y : M.F} {c : ℝ} (s : IsEigen (N.subst_computed_inputs f) x y c) :
    IsEigen (N.subst_computed_inputs f) (e • x) (e • y) c := fun a => by
  rw [ValPreservingAut.smul_step_of_ne_zero, ValPreservingAut.smul_step_of_ne_zero, ← h]
  exact e.1.monotone (s a)
theorem commute_tor (h : GradingEquivariant N e) (p D : ℕ) (t : Kˣ) : e * unitAction2 (N.tor p D t) = unitAction2 (N.tor p D t) * e :=
  Subtype.ext (OrderIso.ext (funext fun S => h _ S))
end GradingEquivariant

theorem PrimeEventualFamily.smul_of_grading_equivariant {N : GradingRep M} {p : ℕ} {ι : Type} {y : ℕ → ι →
    M.F} (h : PrimeEventualFamily N p y) {e : ℕ → ι → ValPreservingAut (M.Sub Unit)}
    (he : ∀ D i, GradingEquivariant N (e D i)) : PrimeEventualFamily N p fun D i => e D i • y D i := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, hc.mono fun D hD i f hf hp => (he D i).stackedShiftMatrix (hD i f hf hp)⟩
end commutesWithCalc

section PointDifferenceCriterion
variable {p m : ℕ}
theorem shear_preserves_weight_of_support {k : ℕ →₀ ℤ} {a : ℕ} {u : LevelVector p m} (h : ∀ l, l ≠ a → u l ≠ 0 → k l = k a) :
    mapsLevels (transvectionElem a u) k k := shear_preserves_grading (mem_grade_iff.2 fun l hl => by
  by_cases hla : l = a
  · rw [hla, Finsupp.erase_same]
  · rw [Finsupp.erase_ne hla]
    exact not_not.1 fun hu => hl (h l hla hu))
theorem shear_mul_zero_shear {a : ℕ} (ha : a ≠ 0) {w : LevelVector p m} (hw : w 0 = 0) (u : LevelVector p m) :
    transvectionElem a w * transvectionElem 0 u = transvectionElem 0 (u + u a • w.erase a) * transvectionElem a w := by
  refine Subtype.ext (LinearEquiv.ext fun v => ?_)
  change (transvectionElem a w).1 ((transvectionElem 0 u).1 v) = (transvectionElem 0 _).1 ((transvectionElem a w).1 v)
  have h0 : (w.erase a) 0 = 0 := by rw [Finsupp.erase_ne ha.symm, hw]
  have h1 : (u a • w.erase a).erase 0 = u a • w.erase a :=
    Finsupp.erase_of_notMem_support (by simp [h0])
  simp only [transvectionElem_apply, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.erase_ne ha, h0, Finsupp.erase_add, h1,
    smul_eq_mul, mul_zero, add_zero, add_smul, smul_add, mul_smul]
  abel
theorem admissible_line (v : LevelVector p m) : isTame (toFamily2 v) := Or.inl (Submodule.fg_span_singleton v)
theorem homogeneous_basis_line (k : ℕ →₀ ℤ) (a : ℕ) : PositivelyHomogeneous k (toFamily2 (basisVector a : LevelVector p m)) :=
  homogeneous_of_le_grade (c := k a) ((Submodule.span_singleton_le_iff_mem _ _).2 (Finsupp.single_mem_supported _ _ rfl))
end PointDifferenceCriterion

variable {p m : ℕ} [Fact p.Prime] {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : TorusOrbits m Ω κ) {ι : Type}

namespace TorusOrbits
theorem grading_equivariant_of_fixed {g : LinearGroup p m} {N : GradingRep Ω} (h : X.actGrading g N =
    N) : GradingEquivariant N (X.a g) := fun f S => by
  change (X.act.hom g).app Unit _ = ((X.act.hom g).app Unit S).mapEnd _
  rw [app_endoMap, N.map_calc (X.act.hom_preserves_rank g)]
  exact congrArg (fun N' : GradingRep Ω => SubmoduleModel.Sub.mapEnd (N'.subst_computed_inputs f) _) h
theorem weighted_shear_grading_equivariant {k : ℕ →₀ ℤ} {a : ℕ} {u : LevelVector p m} (h : ∀ l, l ≠ a → u l ≠ 0 →
    k l = k a) (D : ℕ) (t : PrimeFieldClosure p) :
    GradingEquivariant (X.gradingOf k) (X.indicatorWeight a u D t) := by
  unfold indicatorWeight
  split_ifs with ht
  · exact GradingEquivariant.one2
  · have hc : (X.gradingOf k).commutesWithCalc ((X.coordGrading a).tor p D (Units.mk0 t ht)).1 := X.gradingOf_compatible _ _ _
    exact ((GradingEquivariant.scaleParameter hc.inv2).mul (X.grading_equivariant_of_fixed (X.limitSmul_gradingOf
        (shear_preserves_weight_of_support h)))).mul (GradingEquivariant.scaleParameter hc)
theorem shear_product_grading_equivariant {k : ℕ →₀ ℤ} {𝔴 : IndexedLevelList p m ι} (h : ∀ x ∈ 𝔴, ∀ l, l ≠ 0 →
    x.1 l ≠ 0 → k l = k 0) (D : ℕ) (i : ι) :
    GradingEquivariant (X.gradingOf k) (X.orbitAt 𝔴 D i) := by
  refine GradingEquivariant.abelianProd fun e he => ?_
  simp only [IndexedLevelList.at, List.map_map, List.mem_map] at he
  obtain ⟨x, hx, rfl⟩ := he
  exact X.weighted_shear_grading_equivariant (h x hx) D _
theorem tor_fixes_basis_line (k : ℕ →₀ ℤ) (a D : ℕ) (t : (PrimeFieldClosure p)ˣ) :
    unitAction2 ((X.gradingOf k).tor p D t) • X.ζ (toFamily2 (basisVector a)) = X.ζ (toFamily2 (basisVector a)) :=
  smul_eq_self_of_stab fun c => GradingRep.stab_diagonal (X.gradingOf_cancels_zeta (admissible_line _) (homogeneous_basis_line k a) c) _

theorem shear_product_cons (x : LevelVector p m × (ι → PrimeFieldClosure p)) (𝔴 : IndexedLevelList p m ι) (D : ℕ) (i : ι) :
    X.orbitAt (x :: 𝔴) D i = X.indicatorWeight 0 x.1 D (x.2 i) * X.orbitAt 𝔴 D i := by simp [orbitAt, levelProduct, IndexedLevelList.at]
theorem shear_product_nil (D : ℕ) (i : ι) : X.orbitAt ([] : IndexedLevelList p m ι) D i = 1 := rfl
theorem word_point_eq_shear_product_smul (𝔴 : IndexedLevelList p m ι) (D : ℕ) (i : ι) : X.orbitPoint 𝔴 D i =
    X.orbitAt 𝔴 D i • X.ζ (toFamily2 (basisVector 0)) := rfl
theorem word_point_cons (x : LevelVector p m × (ι → PrimeFieldClosure p)) (𝔴 : IndexedLevelList p m ι) (D : ℕ) (i : ι) :
    X.orbitPoint (x :: 𝔴) D i = X.indicatorWeight 0 x.1 D (x.2 i) •
        X.orbitPoint 𝔴 D i := by rw [word_point_eq_shear_product_smul, shear_product_cons, mul_smul,
        word_point_eq_shear_product_smul]
theorem tor_conjugate_shear_product (𝔴 : IndexedLevelList p m ι) (r : ι → (PrimeFieldClosure p)ˣ) (D : ℕ) (i : ι) :
    unitAction2 ((X.coordGrading 0).tor p D (r i))⁻¹ * X.orbitAt 𝔴 D i * unitAction2 ((X.coordGrading 0).tor p D (r i)) =
      X.orbitAt (𝔴.map fun x => (x.1, (fun i => (r i : PrimeFieldClosure p)) * x.2)) D i := by
  induction 𝔴 with
  | nil => simp [shear_product_nil]
  | cons x 𝔴 ih =>
    rw [List.map_cons, shear_product_cons, shear_product_cons, ← ih]
    simp only [Pi.mul_apply]
    rw [← torusConjugate_conj_mul, map_inv]
    group
theorem basis_shear_mul_weighted_shear {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (u : LevelVector p m)
    (D : ℕ) (t : PrimeFieldClosure p) :
    X.a (transvectionElem a (basisVector b)) * X.indicatorWeight 0 u D t = X.indicatorWeight 0 (u + u a •
        basisVector b) D t * X.a (transvectionElem a (basisVector b)) := by
  unfold indicatorWeight
  split_ifs with ht
  · rw [mul_one, one_mul]
  have hc : GradingEquivariant (X.coordGrading 0) (X.a (transvectionElem a (basisVector b))) :=
      X.grading_equivariant_of_fixed (X.limitSmul_gradingOf (shear_preserves_weight_of_support fun l _ hl => by
    obtain rfl : l = b := by
      by_contra h
      exact hl (Finsupp.single_eq_of_ne h)
    rw [Finsupp.single_eq_of_ne ha, Finsupp.single_eq_of_ne hb]))
  have h₁ : Commute (X.a (transvectionElem a (basisVector b))) (unitAction2 ((X.coordGrading 0).tor p D
      (Units.mk0 t ht))) := hc.commute_tor p D _
  have h₂ := congrArg X.a (shear_mul_zero_shear ha (w := basisVector b) (Finsupp.single_eq_of_ne hb.symm) u)
  rw [map_mul, map_mul, Finsupp.erase_single_ne hab] at h₂
  rw [map_inv, ← mul_assoc, ← mul_assoc, h₁.inv_right.eq, mul_assoc _ (X.a _) (X.a _), h₂, mul_assoc, mul_assoc,
    h₁.eq]
  simp only [mul_assoc]
open Classical in
theorem conditional_basis_shear_word_point {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (s : ι →
    PrimeFieldClosure p) (𝔴 : IndexedLevelList p m ι) (D : ℕ) (i : ι) :
    (if s i = 0 then 1 else X.a (transvectionElem a (basisVector b))) • X.orbitPoint 𝔴 D i =
      X.orbitPoint (𝔴.flatMap fun x => [x, (x.1 a • basisVector b, (fun i => if s i = 0 then 0 else 1) * x.2)]) D i := by
  induction 𝔴 with
  | nil =>
    rw [List.flatMap_nil, orbitPoint_nil]
    split_ifs
    · exact one_smul _ _
    · rw [X.action_smul_zeta _ (admissible_line _), modularAction_span_singleton, transvectionElem_apply,
        Finsupp.single_eq_of_ne ha, zero_smul, add_zero]
  | cons x 𝔴 ih =>
    rw [List.flatMap_cons, List.cons_append, List.cons_append, List.nil_append, word_point_cons, word_point_cons, word_point_cons, ← ih]
    by_cases hs : s i = 0
    · simp [hs, torusConjugate_zero]
    · simp only [hs, ite_false, Pi.mul_apply, one_mul, ← mul_smul]
      rw [X.basis_shear_mul_weighted_shear ha hb hab, torusConjugate_add, mul_assoc]
end TorusOrbits

end AuxiliaryTheory.CoordinateModels
