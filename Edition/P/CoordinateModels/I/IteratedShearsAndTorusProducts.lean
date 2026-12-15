/- Reading edition
Builds torus products from lists of active coordinates, proves permutation invariance of
the resulting expression and relates adjoining a fresh coordinate to a shear action.
-/

module

public import P.CoordinateModels.P.PolynomialIdealPowersAndCoordinateLines

@[expose] public section

open Filter
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.IteratedTorusShears
open MetricCone AuxiliaryTheory.PrimeCoordinates
variable {p m : ℕ} [Fact p.Prime] {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : TorusOrbits m Ω κ) {ι : Type}

omit [Fact p.Prime] in
theorem mem_grade_iff {k : ℕ →₀ ℤ} {c : ℤ} {v : LevelVector p m} : v ∈ levelSet p m k c ↔ ∀ l, k l ≠ c → v l = 0 :=
  Finsupp.mem_supported' _ _

omit [Fact p.Prime] in
theorem shear_mem_weight_space {k : ℕ →₀ ℤ} {a : ℕ} {u : LevelVector p m} (hu : ∀ l, k l ≠ k a → u l = 0) {c : ℤ} {v : LevelVector p m}
    (hWitness : v ∈ levelSet p m k c) : transvection2 a u v ∈ levelSet p m k c := by
  rw [mem_grade_iff] at hWitness ⊢
  intro l hl
  rw [transvection_apply2, Finsupp.add_apply, Finsupp.smul_apply, hWitness l hl, zero_add]
  by_cases ha : k a = c
  · rw [Finsupp.erase_apply, hu l (ha ▸ hl), ite_self, _root_.smul_zero]
  · rw [hWitness a ha, _root_.zero_smul]

omit [Fact p.Prime] in
theorem shear_preserves_grading {k : ℕ →₀ ℤ} {a : ℕ} {u : LevelVector p m} (hu : ∀ l, k l ≠ k a → u l =
    0) : mapsLevels (transvectionElem a u) k k := by
  intro c
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun v hWitness => shear_mem_weight_space hu hWitness) fun v hWitness => ?_
  refine ⟨transvection2 a (-u) v, shear_mem_weight_space (fun l hl => by rw [Finsupp.neg_apply, hu l hl, neg_zero]) hWitness, ?_⟩
  have := transvection_neg_cancel a (-u) v
  rwa [neg_neg] at this

omit [Fact p.Prime] in
theorem admissible_line (v : LevelVector p m) : isTame (toFamily2 v) := Or.inl (Submodule.fg_span_singleton v)

omit [Fact p.Prime] in
theorem modularAction_span_singleton (g : LinearGroup p m) (v : LevelVector p m) : modularAction g (toFamily2 v) = toFamily2 (g.1 v) := by
  rw [modularAction, Submodule.map_span, Set.image_singleton]; rfl

omit [Fact p.Prime] in
theorem homogeneous_scaled_basisLine {a : ℕ} {v : LevelVector p m} (hWitness : v a =
    0) : PositivelyHomogeneous (Finsupp.single a 1) (toFamily2 v) := by
  have h : toFamily2 v ≤ levelSet p m (Finsupp.single a 1) 0 := by
    rw [Submodule.span_singleton_le_iff_mem, mem_grade_iff]
    intro l hl
    rwa [show l = a from by_contra fun e => hl (Finsupp.single_eq_of_ne e)]
  exact le_antisymm (le_iSup_of_le 0 (le_inf le_rfl h)) (iSup_le fun _ => inf_le_left)

theorem packed_stages_of_cases {L : Type*} [CompleteValuedLattice L] {q : ℕ} {x y : ℕ → ι → Filtration2 L} (P : ι → Prop)
    (h : UniformGeometricApprox q (fun D (i : {i // P i}) => x D i) fun D i => y D i)
    (h' : UniformGeometricApprox q (fun D (i : {i // ¬ P i}) => x D i) fun D i => y D i) : UniformGeometricApprox q x y := by
  refine UniformGeometricApprox.of_finite_fibers2 P fun j => ?_
  by_cases hj : j
  · exact h.comp fun _ (i : {i // P i = j}) => ⟨i.1, i.2.mpr hj⟩
  · exact h'.comp fun _ (i : {i // P i = j}) => ⟨i.1, fun hi => hj (i.2.mp hi)⟩

theorem packed_stages_conjugate {L : Type*} [CompleteValuedLattice L] {q : ℕ} {x x' : ℕ → ι → Filtration2 L} {T S U : ℕ →
    ι → ValPreservingAut L} {E : ValPreservingAut L}
    (A : UniformGeometricApprox q (fun D i => U D i • x D i) fun D i => (T D i * S D i) • x D i)
    (B : UniformGeometricApprox q (fun D i => U D i • x' D i) fun D i => (T D i * S D i) • x' D i)
    (hS : ∀ D i, S D i • x D i = x D i) (hE : ∀ D i, E • x D i = x' D i) (hU : ∀ D i, Commute E (U D i)) :
    UniformGeometricApprox q (fun D i => ((T D i)⁻¹ * E * T D i) • x D i) fun D i => S D i • x' D i := by
  refine (UniformGeometricApprox.of_eq2 fun D i => ?_).trans ((A.symm.smul fun D i => (T D i)⁻¹ * E).trans
    ((UniformGeometricApprox.of_eq2 fun D i => ?_).trans ((B.smul fun D i =>
        (T D i)⁻¹).trans (UniformGeometricApprox.of_eq2 fun D i => ?_))))
  · rw [mul_smul (T D i), hS, mul_smul _ (T D i)]
  · rw [mul_smul, ← mul_smul E, (hU D i).eq, mul_smul, hE]
  · rw [mul_smul, inv_smul_smul]

theorem grading_condition_of_coord_one {a : ℕ} {v : ι → LevelVector p m} (fin : (Set.range v).Finite) (h : ∀ i, v i a = 1) :
    PrimeEventualFamily (X.coordGrading a) p fun _ i => X.ζ (toFamily2 (v i)) := by
  have := fin.to_subtype
  refine PrimeEventualFamily.of_finite_fibers2 (fun i => (⟨v i, i, rfl⟩ : Set.range v)) ?_
  rintro ⟨_, i₀, rfl⟩
  have e : (fun (_ : ℕ) (i : {i // (⟨v i, i, rfl⟩ : Set.range v) = ⟨v i₀, i₀, rfl⟩}) => X.ζ (toFamily2 (v i))) =
      fun _ _ => X.ζ (toFamily2 (v i₀)) := by
    funext _ i
    rw [show v i = v i₀ from congrArg Subtype.val i.2]
  rw [e]
  exact (X.single_weight_line_of_coord_eq_one (h i₀)).weightedColumnBlocks _

theorem tor_smul_eq_of_cancels2 {N : GradingRep Ω} {y : Ω.F} (h : N.CancelsOnSteps y) (D : ℕ) (t :
    (PrimeFieldClosure p)ˣ) : unitAction2 (N.tor p D t) • y = y :=
  smul_eq_self_of_stab fun a => GradingRep.stab_diagonal (h a) _

theorem commute_tor_of_preserves_grading {g : LinearGroup p m} {k : ℕ →₀ ℤ} (h : mapsLevels g k k) (D : ℕ) (t : (PrimeFieldClosure p)ˣ) :
    Commute (X.a g) (unitAction2 ((X.gradingOf k).tor p D t)) := by
  rw [commute_iff_eq, X.action_mul_torus, X.limitSmul_gradingOf h]

theorem exists_power_series_correction {a : ℕ} (ha : a ≠ 0) (t : ι → (PrimeFieldClosure p)ˣ) {s : ℕ → ι →
    (Compatibility Ω)ˣ} {v : ι → LevelVector p m}
    (fin : (Set.range v).Finite) (v0 : ∀ i, v i 0 = 0) (va : ∀ i, v i a = 0)
    (s0 : ∀ D i, (X.coordGrading 0).commutesWithCalc (s D i).1) (toRatSubalgebra : ∀ D i, (X.coordGrading a).commutesWithCalc (s D i).1)
    (hCommute14 : ∀ D i, Commute (X.a (transvectionElem 0 (basisVector a))) (unitAction2 (s D i))) :
    UniformGeometricApprox p (fun D i => (unitAction2 ((X.coordGrading 0).tor p D (t i))⁻¹ * X.a (transvectionElem 0
        (basisVector a)) * unitAction2 ((X.coordGrading 0).tor p D (t i))) •
            unitAction2 (s D i) • X.ζ (toFamily2 (basisVector 0 + v i)))
      fun D i => unitAction2 ((X.coordGrading a).tor p D (t i) * s D i) • X.ζ (toFamily2 (basisVector 0 + (basisVector a + v i))) := by
  have hGraded : PrimeEventualFamily (X.coordGrading 0) p fun D i => unitAction2 (s D i) • X.ζ (toFamily2 (basisVector 0 + v i)) :=
    (grading_condition_of_coord_one X (v := fun i => basisVector 0 + v i)
      ((fin.image (basisVector 0 + ·)).subset (by rintro _ ⟨i, rfl⟩; exact ⟨_, ⟨i, rfl⟩, rfl⟩)) fun i => by simp [v0]).scaleParameter s0
  have hHomog : ∀ D i, (X.coordGrading a).CancelsOnSteps (unitAction2 (s D i) • X.ζ (toFamily2 (basisVector 0 + v i))) := fun D i =>
    (toRatSubalgebra D i).eval_pairing_cancels (X.gradingOf_cancels_zeta (admissible_line _)
        (homogeneous_scaled_basisLine (by simp [va, ha])))
  have hRangeFinite : (Set.range fun i => basisVector 0 + (basisVector a + v i)).Finite :=
    (fin.image fun w => basisVector 0 + (basisVector a + w)).subset (by rintro _ ⟨i, rfl⟩; exact ⟨_, ⟨i, rfl⟩, rfl⟩)
  have hScaleZero := (grading_condition_of_coord_one X (a := 0) hRangeFinite fun i => by simp [v0, ha]).scaleParameter s0
  have hScaleA := (grading_condition_of_coord_one X (a := a) hRangeFinite fun i => by simp [va, ha]).scaleParameter toRatSubalgebra
  have hE : ∀ D i, X.a (transvectionElem 0 (basisVector a)) • unitAction2 (s D i) • X.ζ (toFamily2 (basisVector 0 + v i)) =
      unitAction2 (s D i) • X.ζ (toFamily2 (basisVector 0 + (basisVector a + v i))) := fun D i => by
    rw [← mul_smul, (hCommute14 D i).eq, mul_smul, X.action_smul_zeta _ (admissible_line _), modularAction_span_singleton,
        transvectionElem_apply]
    congr 3
    rw [Finsupp.erase_single_ne ha.symm]
    simp [v0, add_assoc, add_comm (v i)]
  have hT : ∀ D r, Commute (X.a (transvectionElem 0 (basisVector a)))
      (unitAction2 ((X.gradingOf (Finsupp.single 0 1 + Finsupp.single a 1)).tor p D r)) := by
    refine commute_tor_of_preserves_grading X (shear_preserves_grading fun l hl => Finsupp.single_eq_of_ne ?_)
    rintro rfl
    simp [ha] at hl
  have A := TorusOrbits.stable_torus_add hGraded (PrimeEventualFamily.of_cancels hHomog) t
  have B := TorusOrbits.stable_torus_add hScaleZero hScaleA t
  simp only [map_mul, map_inv] at A B ⊢
  exact (packed_stages_conjugate A B (fun D i => tor_smul_eq_of_cancels2 (hHomog D i) D (t i)) hE fun D i => hT D (t i)).trans
    (UniformGeometricApprox.of_eq2 fun D i => (mul_smul _ _ _).symm)

section Right
open Classical in
def activeTorusProduct (𝔞 : List (ℕ × (ι → PrimeFieldClosure p))) (D : ℕ) (i : ι) : (Compatibility Ω)ˣ :=
  (𝔞.map fun l => if h : l.2 i = 0 then 1 else (X.coordGrading l.1).tor p D (Units.mk0 _ h)).prod
open Classical in
def mul_vec_eq_of_cm_fixed_torsion (m : ℕ) (𝔞 : List (ℕ × (ι → PrimeFieldClosure p))) (i : ι) : LevelVector p m :=
    (𝔞.map fun l => if l.2 i = 0 then 0 else basisVector l.1).sum
def rhs (𝔞 : List (ℕ × (ι → PrimeFieldClosure p))) (D : ℕ) (i : ι) : Ω.F := unitAction2 (activeTorusProduct X 𝔞 D i) •
    X.ζ (toFamily2 (basisVector 0 + mul_vec_eq_of_cm_fixed_torsion m 𝔞 i))

variable {𝔞 otherList : List (ℕ × (ι → PrimeFieldClosure p))} {l : ℕ × (ι → PrimeFieldClosure p)} {i : ι}
theorem torus_product_cons_zero (h : l.2 i = 0) (D : ℕ) : activeTorusProduct X (l :: 𝔞) D i =
    activeTorusProduct X 𝔞 D i := by simp [activeTorusProduct, h]
theorem torus_product_cons_ne_zero (h : l.2 i ≠ 0) (D : ℕ) :
    activeTorusProduct X (l :: 𝔞) D i = (X.coordGrading l.1).tor p D (Units.mk0 _ h) *
        activeTorusProduct X 𝔞 D i := by simp [activeTorusProduct, h]
theorem active_sum_cons_zero (h : l.2 i = 0) : mul_vec_eq_of_cm_fixed_torsion m (l :: 𝔞) i =
    mul_vec_eq_of_cm_fixed_torsion m 𝔞 i := by simp [mul_vec_eq_of_cm_fixed_torsion, h]
theorem active_sum_cons_ne_zero (h : l.2 i ≠ 0) : mul_vec_eq_of_cm_fixed_torsion m (l :: 𝔞) i =
    basisVector l.1 + mul_vec_eq_of_cm_fixed_torsion m 𝔞 i := by simp [mul_vec_eq_of_cm_fixed_torsion, h]

theorem active_sum_finite_range (𝔞 : List (ℕ × (ι → PrimeFieldClosure p))) : (Set.range (mul_vec_eq_of_cm_fixed_torsion m 𝔞)).Finite := by
  induction 𝔞 with
  | nil => exact (Set.finite_singleton 0).subset (by rintro _ ⟨i, rfl⟩; rfl)
  | cons l 𝔞 ih =>
    refine (ih.union (ih.image (basisVector l.1 + ·))).subset ?_
    rintro _ ⟨i, rfl⟩
    by_cases h : l.2 i = 0
    · exact Or.inl ⟨i, (active_sum_cons_zero h).symm⟩
    · exact Or.inr ⟨_, ⟨i, rfl⟩, (active_sum_cons_ne_zero h).symm⟩

theorem active_sum_apply_of_absent {a : ℕ} (h : ∀ l ∈ 𝔞, l.1 ≠ a) (i : ι) : mul_vec_eq_of_cm_fixed_torsion m 𝔞 i a = 0 := by
  induction 𝔞 with
  | nil => rfl
  | cons l 𝔞 ih =>
    have ih := ih fun l' hl' => h l' (List.mem_cons_of_mem _ hl')
    by_cases hl : l.2 i = 0
    · rwa [active_sum_cons_zero hl]
    · rw [active_sum_cons_ne_zero hl, Finsupp.add_apply, ih, Finsupp.single_eq_of_ne (h l List.mem_cons_self).symm, add_zero]

theorem torus_product_induction {P : (Compatibility Ω)ˣ → Prop} (one : P 1) (mul : ∀ u u', P u → P u' → P (u * u')) {D : ℕ}
    (tor : ∀ l ∈ 𝔞, ∀ t, P ((X.coordGrading l.1).tor p D t)) (i : ι) : P (activeTorusProduct X 𝔞 D i) := by
  refine List.prod_induction P mul one fun u hu => ?_
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hu
  split_ifs
  exacts [one, tor l hl _]

theorem grading_commutes_torus_product (a D : ℕ) (i : ι) : (X.coordGrading a).commutesWithCalc (activeTorusProduct X 𝔞 D i).1 :=
  torus_product_induction X (P := fun u => (X.coordGrading a).commutesWithCalc u.1) (fun _ =>
      Commute.one_right _) (fun _ _ => GradingRep.commutesWithCalc.mul)
    (fun _ _ _ => X.gradingOf_compatible _ _ _) i

theorem shear_commutes_torus_product {a : ℕ} (h0 : ∀ l ∈ 𝔞, l.1 ≠ 0) (ha : ∀ l ∈ 𝔞, l.1 ≠ a) (D : ℕ) (i : ι) :
    Commute (X.a (transvectionElem 0 (basisVector a))) (unitAction2 (activeTorusProduct X 𝔞 D i)) := by
  refine torus_product_induction X (P := fun u => Commute (X.a (transvectionElem 0 (basisVector a))) (unitAction2 u)) (by simp)
    (fun u u' h h' => by rw [map_mul]; exact h.mul_right h') (fun l hl t => ?_) i
  refine commute_tor_of_preserves_grading X (shear_preserves_grading fun b hb => Finsupp.single_eq_of_ne ?_) D t
  rintro rfl
  exact hb (by rw [Finsupp.single_eq_of_ne (ha l hl).symm, Finsupp.single_eq_of_ne (h0 l hl).symm])

theorem rhs_grading_condition (h0 : ∀ l ∈ 𝔞, l.1 ≠ 0) : PrimeEventualFamily (X.coordGrading 0) p (rhs X 𝔞) :=
  (grading_condition_of_coord_one X (v := fun i => basisVector 0 + mul_vec_eq_of_cm_fixed_torsion m 𝔞 i)
    (((active_sum_finite_range 𝔞).image (basisVector 0 + ·)).subset (by rintro _ ⟨i, rfl⟩; exact ⟨_, ⟨i, rfl⟩, rfl⟩))
    fun i => by simp [active_sum_apply_of_absent h0]).scaleParameter fun D i => grading_commutes_torus_product X 0 D i

theorem rhs_eq_of_perm (h : 𝔞.Perm otherList) (D : ℕ) (i : ι) : rhs X 𝔞 D i = rhs X otherList D i := by
  have hWitness : mul_vec_eq_of_cm_fixed_torsion m 𝔞 i = mul_vec_eq_of_cm_fixed_torsion m otherList i := (h.map _).sum_eq
  have ht : activeTorusProduct X 𝔞 D i = activeTorusProduct X otherList D i := by
    refine (h.map _).prod_eq' (List.pairwise_map.2 (List.pairwise_of_forall fun l l' => ?_))
    split_ifs
    · exact Commute.one_left _
    · exact Commute.one_left _
    · exact Commute.one_right _
    · exact Commute.units_val_iff.1 (X.gradingOf_compatible _ _ _ _)
  rw [rhs, rhs, hWitness, ht]

theorem packed_shear_rhs_cons (h0 : ∀ l' ∈ l :: 𝔞, l'.1 ≠ 0) (ha : ∀ l' ∈ 𝔞, l'.1 ≠ l.1) :
    UniformGeometricApprox p (fun D i => X.indicatorWeight 0 (basisVector l.1) D (l.2 i) • rhs X 𝔞 D i) (rhs X (l :: 𝔞)) := by
  have hNonzeroFst : ∀ l' ∈ 𝔞, l'.1 ≠ 0 := fun l' hl' => h0 l' (List.mem_cons_of_mem _ hl')
  refine packed_stages_of_cases (fun i => l.2 i = 0) (UniformGeometricApprox.of_eq2 fun D i => ?_) ?_
  · rw [rhs, rhs, torus_product_cons_zero X i.2, active_sum_cons_zero i.2, i.2, X.torusConjugate_zero, one_smul]
  · have S := exists_power_series_correction X (ι := {i // ¬ l.2 i = 0}) (h0 l List.mem_cons_self) (fun i => Units.mk0 _ i.2)
      (s := fun D i => activeTorusProduct X 𝔞 D i) (v := fun i => mul_vec_eq_of_cm_fixed_torsion m 𝔞 i)
      ((active_sum_finite_range 𝔞).subset (by rintro _ ⟨i, rfl⟩; exact ⟨_, rfl⟩)) (fun i => active_sum_apply_of_absent hNonzeroFst _)
      (fun i => active_sum_apply_of_absent ha _) (fun D i => grading_commutes_torus_product X _ D _) (fun D i =>
          grading_commutes_torus_product X _ D _)
      fun D i => shear_commutes_torus_product X hNonzeroFst ha D _
    refine (UniformGeometricApprox.of_eq2 fun D i => ?_).trans (S.trans (UniformGeometricApprox.of_eq2 fun D i => ?_))
    · rw [TorusOrbits.indicatorWeight, dite_eq_right i.2, rhs]
    · rw [rhs, torus_product_cons_ne_zero X i.2, active_sum_cons_ne_zero i.2]
end Right

end AuxiliaryTheory.CoordinateModels.IteratedTorusShears
