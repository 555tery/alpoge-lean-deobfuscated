/- Reading edition
Uses approximate shift units and conjugation between depths to bound the discrepancy
between inverse Frobenius tensor words at depths D′ ≥ D by c/pᴰ.
-/

import P.NumberFields.O.OddPrimeOrbitWordEstimateConditionsPart2
import P.CoordinateModels.S.ShearWordFactorizationAndProjection
import P.CoordinateModels.P.PrimeFiltrationFamilyCalculus

open Filter
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates
open ArithmeticCore.NumberFields AuxiliaryTheory AuxiliaryTheory.MetricCone AuxiliaryTheory.CoordinateModels
    AuxiliaryTheory.CoordinateModels.TorusOrbits
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector)

variable {p : ℕ} [Fact p.Prime]

private theorem frobenius_root_add_pow (D e : ℕ) (t : PrimeFieldClosure p) : inverseIterateFrobenius (D + e) t ^ p ^ e =
    inverseIterateFrobenius D t := by
  apply (iterateFrobeniusEquiv (PrimeFieldClosure p) p D).injective
  conv_rhs => rw [inverseIterateFrobenius, RingEquiv.apply_symm_apply,
    ← (iterateFrobeniusEquiv (PrimeFieldClosure p) p (D + e)).apply_symm_apply t]
  simp only [inverseIterateFrobenius, iterateFrobeniusEquiv_apply, iterateFrobenius_def, ← pow_mul, ← pow_add, add_comm e D]

private theorem scaledFloor_add_inv_prime_pow (D e : ℕ) (a : ℝ) :
    scaledFloor p (D + e) (a + 1 / (p : ℝ) ^ D) = scaledFloor p (D + e) a + ((p ^ e : ℕ) : ℤ) := by
  have hq : (p : ℝ) ^ D ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  unfold scaledFloor
  rw [← Int.floor_add_natCast]
  congr 1
  rw [pow_add]
  push_cast
  field_simp

private def IsApproxShiftUnit {K : Type} [Field K] {M : FiniteRankModel.{0} K} (N : GradingRep M) (p D : ℕ) (u :
    (Compatibility M)ˣ) : Prop :=
  ∃ φ : ℝ → Kˣ, CountablyValued φ ∧ ApproxPrimeShift p D φ ∧ u.1 = N.subst_computed_inputs fun a => (φ a : K)

section Periodic
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {N : GradingRep M} {D : ℕ}

omit [Fact p.Prime] in
private theorem IsApproxShiftUnit.inv2 {u : (Compatibility M)ˣ} (h : IsApproxShiftUnit N p D u) : IsApproxShiftUnit N p D u⁻¹ := by
  obtain ⟨φ, hs, hper, hu⟩ := h
  refine ⟨fun a => (φ a)⁻¹, hs.map _, fun a => by simp only [hper a], Units.inv_eq_of_mul_eq_one_right ?_⟩
  beta_reduce
  rw [hu, GradingRep.subst_computed_inputs, GradingRep.subst_computed_inputs, ← funCalc_mul (hs.map Units.val)
      (hs.map fun x : Kˣ => ((x⁻¹ : Kˣ) : K)),
    ← funCalc_one (C := N.gradedFamily)]
  congr 1
  funext a
  simp

omit [Fact p.Prime] in
private theorem IsApproxShiftUnit.controlled_approx_unit_action {u : (Compatibility M)ˣ} (h :
    IsApproxShiftUnit N p D u) {c : ℝ} {y : M.F} (hy : N.PrimeFiltrationFamily p D c y) :
    ControlledApprox (unitAction2 u • y) y (c / (p : ℝ) ^ D) := by
  obtain ⟨φ, hs, hper, hu⟩ := h
  obtain ⟨ψ, hs', hPerPsi, hu'⟩ := IsApproxShiftUnit.inv2 ⟨φ, hs, hper, hu⟩
  refine approx_unitAction_iff.2 ⟨?_, ?_⟩
  · rw [hu]
    exact hy _ (hs.map _) fun a => by simp only [hper a]
  · rw [hu']
    exact hy _ (hs'.map _) fun a => by simp only [hPerPsi a]
end Periodic

section CMFieldProperties2
variable {m : ℕ} {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : TorusOrbits m Ω κ)

private theorem torus_ratio_is_approx_shift_unit (D e : ℕ) (s : (PrimeFieldClosure p)ˣ) :
    IsApproxShiftUnit (X.coordGrading 0) p D (((X.coordGrading 0).tor p D (s ^ p ^ e))⁻¹ * (X.coordGrading 0).tor p (D + e) s) := by
  refine ⟨fun a => s ^ (scaledFloor p (D + e) a - ((p ^ e : ℕ) : ℤ) * scaledFloor p D a),
    ((CountablyValued.of_measurable_int (measurable_id.mul_const _).floor).map₂ (CountablyValued.of_measurable_int
        (measurable_id.mul_const _).floor)
      fun k k' : ℤ => s ^ (k - ((p ^ e : ℕ) : ℤ) * k')), fun a => ?_, ?_⟩
  · have h0 := scaledFloor_add_inv_prime_pow (p := p) D 0 a
    rw [add_zero, pow_zero, Nat.cast_one] at h0
    simp only
    rw [scaledFloor_add_inv_prime_pow, h0]
    congr 1
    ring
  · rw [Units.val_mul, ← map_inv, GradingRep.tor_val, GradingRep.tor_val, GradingRep.subst_computed_inputs,
      GradingRep.subst_computed_inputs, ← funCalc_mul]
    · congr 1
      funext a
      simp only [Pi.mul_apply]
      rw [← Units.val_zpow_eq_zpow_val, ← Units.val_zpow_eq_zpow_val, ← Units.val_mul]
      congr 1
      rw [inv_zpow', ← zpow_natCast, ← zpow_mul, ← zpow_add]
      congr 1
      push_cast
      ring
    · exact (CountablyValued.of_measurable_int (measurable_id.mul_const _).floor).map _
    · exact (CountablyValued.of_measurable_int (measurable_id.mul_const _).floor).map _

private theorem exists_depth_change_conjugator (D e : ℕ) (w : LevelVector p m) (t : PrimeFieldClosure p) :
    ∃ u : (Compatibility Ω)ˣ, IsApproxShiftUnit (X.coordGrading 0) p D u ∧
    X.indicatorWeight 0 w (D + e) (inverseIterateFrobenius (D + e) t) = unitAction2 u⁻¹ * X.indicatorWeight 0 w D
        (inverseIterateFrobenius D t) * unitAction2 u := by
  by_cases ht : inverseIterateFrobenius (D + e) t = 0
  · have ht' : inverseIterateFrobenius D t = 0 := by rw [← frobenius_root_add_pow D e, ht,
      zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
    refine ⟨1, ⟨fun _ => 1, CountablyValued.const _, fun _ => rfl, ?_⟩, ?_⟩
    · simp only [Units.val_one]
      exact (funCalc_one (C := (X.coordGrading 0).gradedFamily)).symm
    · rw [ht, ht', torusConjugate_zero, torusConjugate_zero, inv_one, map_one, one_mul, one_mul]
  · set s := Units.mk0 _ ht
    have hr : inverseIterateFrobenius D t ≠ 0 := by
      rw [← frobenius_root_add_pow D e]
      exact pow_ne_zero _ ht
    have hrs : Units.mk0 _ hr = s ^ p ^ e := Units.ext (by simp [s, frobenius_root_add_pow])
    refine ⟨_, torus_ratio_is_approx_shift_unit X D e s, ?_⟩
    simp only [TorusOrbits.indicatorWeight, ht, hr, ↓reduceDIte, hrs, map_mul, map_inv]
    group
    rfl

private theorem tensorPow_frobenius_roots_cons (D : ℕ) (l : LevelVector p m × PrimeFieldClosure p) (u :
    List (LevelVector p m × PrimeFieldClosure p)) :
    X.scale2 D (inverseFrobeniusWord D (l :: u)) = X.indicatorWeight 0 l.1 D (inverseIterateFrobenius D l.2) •
        X.scale2 D (inverseFrobeniusWord D u) := by
  simp only [scale2, levelProduct, inverseFrobeniusWord, List.map_cons, List.prod_cons, mul_smul]

private theorem eventually_tensorPow_prime_filtration (u : List (LevelVector p m × PrimeFieldClosure p)) :
    ∃ c : ℝ, ∀ᶠ D in atTop, (X.coordGrading 0).PrimeFiltrationFamily p D c (X.scale2 D (inverseFrobeniusWord D u)) := by
  obtain ⟨c, hc⟩ := X.word_point_eventual_grading_bound (u.map fun l => (l.1, fun k : ℕ => inverseIterateFrobenius k l.2))
  refine ⟨c, hc.mono fun D hD => ?_⟩
  have e : X.orbitPoint (u.map fun l => (l.1, fun k : ℕ => inverseIterateFrobenius k l.2)) D D =
      X.scale2 D (inverseFrobeniusWord D u) := by
    simp only [orbitPoint, IndexedLevelList.at, inverseFrobeniusWord, List.map_map]
    rfl
  exact e ▸ hD D

private theorem tensorPow_depth_approximation : WordCauchyEstimate X := by
  intro u
  induction u with
  | nil =>
    refine ⟨0, Eventually.of_forall fun D D' _ => ?_⟩
    rw [zero_div]
    exact ControlledApprox.refl2 _ le_rfl
  | cons l u ih =>
    obtain ⟨C, hC⟩ := ih
    obtain ⟨c₁, h₁⟩ := eventually_tensorPow_prime_filtration X u
    obtain ⟨c₂, h₂⟩ := eventually_tensorPow_prime_filtration X (l :: u)
    refine ⟨c₂ + 3 * (c₁ + 3 * C), ?_⟩
    filter_upwards [hC, h₁, h₂] with D hC h₁ h₂ D' hD'
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hD'
    obtain ⟨v, hvSpec, hg⟩ := exists_depth_change_conjugator X D e l.1 l.2
    rw [tensorPow_frobenius_roots_cons] at h₂ ⊢
    rw [tensorPow_frobenius_roots_cons, hg, mul_smul, mul_smul]
    have hxy := hC (D + e) hD'
    have n₁ := (hvSpec.controlled_approx_unit_action (h₁.controlled_approx_unit_action hxy)).trans hxy.symm
    have n₃ : ControlledApprox (X.indicatorWeight 0 l.1 D (inverseIterateFrobenius D l.2) • unitAction2 v •
        X.scale2 (D + e) (inverseFrobeniusWord (D + e) u))
        (X.indicatorWeight 0 l.1 D (inverseIterateFrobenius D l.2) • X.scale2 D (inverseFrobeniusWord D u))
            ((c₁ + 3 * C) / (p : ℝ) ^ D) :=
      (n₁.smul _).mono (le_of_eq (by ring))
    have n₄ := hvSpec.inv2.controlled_approx_unit_action (h₂.controlled_approx_unit_action n₃.symm)
    exact (n₃.symm.trans n₄.symm).mono (le_of_eq (by ring))
end CMFieldProperties2

theorem uniform_tensorPow_depth_approximation : OddPrimeOrbitWordCauchyEstimate := fun _ _ _ _ _ X _ => tensorPow_depth_approximation X

end ArithmeticCore.NumberFields.AuxiliaryEstimates
