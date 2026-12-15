/- Reading edition
Proves that primitive level vectors with vanishing zeroth coordinate satisfy the line law
at every admissible level, using intersections of basis lines with shifted lines and
inverse Frobenius words.
-/

import P.NumberFields.W.WittOrbitLineExtensionConditionsPart2

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.ProjectiveLineIndex
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone AuxiliaryTheory.CoordinateModels ArithmeticCore.NumberFields
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector)

namespace OrbitLineBaseCase
variable {p m : ℕ}

theorem eq_zero_of_smul_primitive {a : LevelVector p m} (ha : IsPrimitive2 a) {c : ZMod (p ^ (m + 1))} (h : c • a = 0) : c = 0 := by
  obtain ⟨g, rfl⟩ := ha
  have e : g.1 (c • basisVector 0) = g.1 0 := by rw [map_smul, map_zero]; exact h
  simpa using DFunLike.congr_fun (g.1.injective e) 0

theorem basisLine_inf_linePoint_eq_bot {a : LevelVector p m} (h0 : a 0 = 0) (j : ℕ) : toFamily2 (basisVector 0) ⊓ linearCombo a j = ⊥ := by
  refine eq_bot_iff.2 fun x hx => ?_
  obtain ⟨hx₁, hx₂⟩ := Submodule.mem_inf.1 hx
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx₁
  obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.1 hx₂
  have e := DFunLike.congr_fun hd 0
  simp [h0] at e
  simp [← e]

variable [Fact p.Prime]

theorem shifted_line_inf_basisLine {a : LevelVector p m} (h0 : a 0 = 0) (ha : IsPrimitive2 a) {j : ℕ} (hj : j ≤ m + 1) :
    toFamily2 (basisVector 0 + (p : ZMod (p ^ (m + 1))) ^ (m + 1 - j) • a) ⊓ toFamily2 (basisVector 0) = linearCombo (basisVector 0) (m + 1 - j) := by
  set b := (p : ZMod (p ^ (m + 1))) ^ (m + 1 - j) • a with hb
  have kill : (p : ZMod (p ^ (m + 1))) ^ j • b = 0 := by
    rw [hb, smul_smul, ← pow_add, Nat.add_sub_cancel' hj, CoordinateBoxes.prime_pow_eq_zero_of_le_exponent le_rfl, zero_smul]
  rw [linearCombo, Nat.sub_sub_self hj]
  refine le_antisymm (fun x hx => ?_) ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)
  · obtain ⟨hx₁, hx₂⟩ := Submodule.mem_inf.1 hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx₁
    have hcb : c • b ∈ toFamily2 (basisVector 0) ⊓ linearCombo a j := by
      refine Submodule.mem_inf.2 ⟨?_, Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _)⟩
      have := Submodule.sub_mem _ hx₂ (Submodule.smul_mem _ c (Submodule.mem_span_singleton_self (basisVector 0 : LevelVector p m)))
      rwa [smul_add, add_sub_cancel_left] at this
    rw [basisLine_inf_linePoint_eq_bot h0, Submodule.mem_bot, hb, smul_smul] at hcb
    have hc := eq_zero_of_smul_primitive ha hcb
    rw [mul_comm, ← CoordinateBoxes.modulus_pow_dvd_iff_zero, CoordinateBoxes.prime_pow_dvd_pow_mul_iff le_rfl, Nat.sub_sub_self hj] at hc
    obtain ⟨d, rfl⟩ := hc
    rw [smul_add, mul_comm _ d, mul_smul, mul_smul, kill, _root_.smul_zero, add_zero]
    exact Submodule.smul_mem _ d (Submodule.mem_span_singleton_self _)
  · refine Submodule.mem_inf.2 ⟨?_, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)⟩
    have := Submodule.smul_mem (toFamily2 (basisVector 0 + b)) ((p : ZMod (p ^ (m + 1))) ^ j) (Submodule.mem_span_singleton_self _)
    rwa [smul_add, kill, add_zero] at this

theorem liftLevelVector_pow_smul_compat (a : LevelVector p m) (k : ℕ) :
    (liftLevelVector ((p : ZMod (p ^ (m + 1))) ^ k • a)).CompatibleOrder (m + 1) ((p : ResidueClosureWittVectors p) ^ k • liftLevelVector a) := by
  intro l
  set n := p ^ k * (a l).val with hn
  have cast : ((p : ZMod (p ^ (m + 1))) ^ k • a) l = (n : ZMod (p ^ (m + 1))) := by
    simp [hn]
  have e : (n : ResidueClosureWittVectors p) = ((p ^ (m + 1) : ℕ) : ResidueClosureWittVectors p) * (n / p ^ (m + 1) : ℕ) + (n % p ^ (m + 1) : ℕ) := by
    rw [← Nat.cast_mul, ← Nat.cast_add, Nat.div_add_mod]
  have e' : (p : ResidueClosureWittVectors p) ^ k * ((a l).val : ResidueClosureWittVectors p) = n := by simp [hn]
  refine ⟨-((n / p ^ (m + 1) : ℕ) : ResidueClosureWittVectors p), ?_⟩
  simp only [liftLevelVector, Finsupp.mapRange_apply, Finsupp.smul_apply, smul_eq_mul, cast, ZMod.val_natCast, e', e]
  push_cast
  ring

variable {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {κ : ℝ} {X : TorusOrbits m Ω κ}

theorem tensorPow_single_inverseWord {b : LevelVector p m} (hb : b 0 = 0) (D : ℕ) :
    X.scale2 D (inverseFrobeniusWord D [(b, 1)]) = X.ζ (toFamily2 (basisVector 0 + b)) := by
  have h1 : Units.mk0 (1 : PrimeFieldClosure p) one_ne_zero = 1 := Units.ext rfl
  have hr : inverseIterateFrobenius (p := p) D 1 = 1 := map_one (iterateFrobeniusEquiv (PrimeFieldClosure p) p D).symm
  simp only [inverseFrobeniusWord, List.map_cons, List.map_nil, hr, TorusOrbits.scale2, TorusOrbits.levelProduct, List.prod_cons, List.prod_nil, mul_one]
  rw [TorusOrbits.indicatorWeight, dite_eq_right one_ne_zero, h1, map_one, inv_one, map_one, one_mul, mul_one,
    X.action_smul_zeta _ (Or.inl (Submodule.fg_span_singleton _)), modularAction_span_singleton, transvectionElem_apply, Finsupp.single_eq_same, one_smul,
    Finsupp.erase_of_notMem_support (by simpa using hb)]

theorem pt_prime_pow_smul_lift_level_vector (hL : FiltrationApproximationLaws) (O : WittOrbitPoints X) {a : LevelVector p m} (h0 : a 0 = 0) (k : ℕ) :
    O.pt ((p : ResidueClosureWittVectors p) ^ k • liftLevelVector a) = X.ζ (toFamily2 (basisVector 0 + (p : ZMod (p ^ (m + 1))) ^ k • a)) := by
  set b := (p : ZMod (p ^ (m + 1))) ^ k • a with hbDef4
  have hb : b 0 = 0 := by simp [hbDef4, h0]
  have hw : (teichmullerWordSum [(b, (1 : PrimeFieldClosure p))]).CompatibleOrder (m + 1) ((p : ResidueClosureWittVectors p) ^ k • liftLevelVector a) := by
    simpa [teichmullerWordSum] using liftLevelVector_pow_smul_compat a k
  have lim := O.word [(b, 1)] _ (by simpa using hb) hw
  have const : HasGeometricApproximation p (fun D => X.scale2 D (inverseFrobeniusWord D [(b, 1)])) (X.ζ (toFamily2 (basisVector 0 + b))) :=
    ⟨0, .of_forall fun D => by dsimp only; rw [tensorPow_single_inverseWord hb]; exact ControlledApprox.refl2 _ (zero_div _).ge⟩
  exact (hL p Ω _).2.1 _ _ lim const

end OrbitLineBaseCase

open OrbitLineBaseCase in
theorem orbit_line_base_case : OrbitLineBaseCase := by
  intro hL p _ m Ω κ X O a j h0 ha hj
  set b := (p : ZMod (p ^ (m + 1))) ^ (m + 1 - j) • a with hbDef4
  have fg : ∀ v : LevelVector p m, isTame (toFamily2 v) := fun v => Or.inl (Submodule.fg_span_singleton v)
  have hE : linearCombo (basisVector 0 : LevelVector p m) (m + 1 - j) ≤ toFamily2 (basisVector 0) :=
    (Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  have hAtJ := basisLine_inf_linePoint_eq_bot h0 j
  refine ⟨TorusOrbits.Over.zeta (X := X) (show compatibleAt 1 0 (linearCombo a j) from Or.inl ⟨Submodule.fg_span_singleton _, ?_⟩), ?_⟩
  · exact (Submodule.span_singleton_le_iff_mem _ _).2 (mem_hyp_one_iff.2 (by simp [h0]))
  have hLE : linearCombo a j ⊓ linearCombo (basisVector 0 : LevelVector p m) (m + 1 - j) = ⊥ :=
    eq_bot_iff.2 (hAtJ ▸ le_inf (inf_le_right.trans hE) inf_le_left)
  have hsup : linearCombo a j ⊔ linearCombo (basisVector 0 : LevelVector p m) (m + 1 - j) ⊔ toFamily2 (basisVector 0) = toFamily2 (basisVector 0 + b) ⊔ toFamily2 (basisVector 0) := by
    rw [sup_assoc, sup_eq_right.2 hE]
    refine le_antisymm (sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 ?_) le_sup_right)
      (sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 ?_) le_sup_right)
    · have := Submodule.sub_mem _ (Submodule.mem_sup_left (Submodule.mem_span_singleton_self (basisVector 0 + b)))
        (Submodule.mem_sup_right (Submodule.mem_span_singleton_self (basisVector 0 : LevelVector p m)) :
          (basisVector 0 : LevelVector p m) ∈ toFamily2 (basisVector 0 + b) ⊔ toFamily2 (basisVector 0))
      rwa [add_sub_cancel_left] at this
    · exact Submodule.add_mem _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
        (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
  have hinf : (linearCombo a j ⊔ linearCombo (basisVector 0 : LevelVector p m) (m + 1 - j)) ⊓ toFamily2 (basisVector 0) = linearCombo (basisVector 0 : LevelVector p m) (m + 1 - j) := by
    rw [sup_comm, sup_inf_assoc_of_le _ hE, inf_comm, hAtJ, sup_bot_eq]
  rw [X.additionLawsExistIff.mod (linearCombo a j) (linearCombo (basisVector 0 : LevelVector p m) (m + 1 - j)) (fg _) (fg _), hLE, X.additionLawsExistIff.bot, box_zero,
    X.additionLawsExistIff.mod (linearCombo a j ⊔ linearCombo (basisVector 0 : LevelVector p m) (m + 1 - j)) (toFamily2 (basisVector 0 : LevelVector p m)) (.inl ((Submodule.fg_span_singleton _).sup (Submodule.fg_span_singleton _))) (fg _),
    pt_prime_pow_smul_lift_level_vector hL O h0, X.additionLawsExistIff.mod (toFamily2 (basisVector 0 + b)) (toFamily2 (basisVector 0 : LevelVector p m)) (fg _) (fg _), hsup, hinf, shifted_line_inf_basisLine h0 ha hj]

end ArithmeticCore.NumberFields.AuxiliaryEstimates.ProjectiveLineIndex
