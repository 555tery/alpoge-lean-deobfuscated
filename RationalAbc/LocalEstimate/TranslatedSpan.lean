import RationalAbc.LocalEstimate.Duality

/-!
# From common vanishing to a translated span

Map the span into the dual of the truncated polynomial space. A vector
annihilated by that image satisfies each vanishing condition, hence also
vanishes at z. Taking a second annihilator puts the point functional in
the image. Lifting it back leaves an error in the kernel of π N.
-/

open MvPolynomial
open RationalAbcReading.Auxiliary
open RationalAbcReading.Certificates renaming PrimeFieldClosure → ResidueField
open RationalAbcReading.WeightedCount.Support RationalAbcReading.WeightedPoint

noncomputable section

namespace RationalAbcReading.LocalEstimate

-- Project 11 · P.M57609 · lines 76–81
def PointInTranslatedSpan : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) π E,
  Duality p dep (ResidueField p) π E →
  ∀ (N x : ℝ) (z : ι → ℤ) (ws : List (ι → ℤ)) (T : Finset ι), 0 < N → N ≤ p →
  (∀ F ∈ weightBelow p dep (ResidueField p) 1 N,
    (∀ w ∈ ws, F ∈ translatedWeightAbove dep (ResidueField p) (integerWittPoint p (ResidueField p) w)
      (indicatorWeight T) x) →
    evalWitt (ResidueField p) dep (integerWittPoint p (ResidueField p) z) F = 0) →
  E z ∈ (⨆ w ∈ ws, (dualWeightAtMost p dep (ResidueField p) (indicatorWeight T) x).map
      (LinearMap.mulLeft (ResidueField p) (E w))) ⊔
    dualWeightAtLeast p dep (ResidueField p) 1 N

-- Project 11 · P.M30284 · lines 10–63
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

private theorem index_eq_zero_of_nonpos_weight {I : WittMultiIndex dep} (h : indexWeight p (indicatorWeight Finset.univ) I ≤ 0) :
    I = 0 := by
  by_contra hI
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hpos : ∀ v : WittCoordIdx dep, 0 < indicatorWeight Finset.univ v.1.1 * coordWeight p v := fun v => by
    simp only [indicatorWeight, Finset.mem_univ, ↓reduceIte, one_mul, coordWeight]
    exact div_pos (pow_pos hp _) (pow_pos hp _)
  have hsum : 0 < ∑ v ∈ I.support, (I v : ℝ) * (indicatorWeight Finset.univ v.1.1 * coordWeight p v) :=
    Finset.sum_pos (fun v hv => mul_pos
      (Nat.cast_pos.2 (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hv))) (hpos v))
      (Finsupp.support_nonempty_iff.2 hI)
  simp only [indexWeight, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul] at h
  linarith

private theorem translatedWeightAbove_zero_of_eval_eq_zero {z : ι → ℤ} {F : WittCoordinatePolynomial (ResidueField p) dep}
    (h : evalWitt (ResidueField p) dep (integerWittPoint p (ResidueField p) z) F = 0) :
    F ∈ translatedWeightAbove dep (ResidueField p) (integerWittPoint p (ResidueField p) z)
      (indicatorWeight Finset.univ) 0 := by
  rw [mem_translatedWeightAbove_iff_vanish]
  intro I hI
  rw [index_eq_zero_of_nonpos_weight hI, derivative_zero, Module.End.one_apply, h]

theorem point_in_translated_span : PointInTranslatedSpan := by
  intro p _ ι _ _ dep π E hD N x z ws T _ hNp hz
  -- Lifting an equality in the dual introduces precisely the kernel term.
  set S := ⨆ w ∈ ws, (dualWeightAtMost p dep (ResidueField p) (indicatorWeight T) x).map
      (LinearMap.mulLeft (ResidueField p) (E w)) with hS
  suffices h : π N (E z) ∈ S.map (π N) by
    obtain ⟨s, hs, hs'⟩ := h
    have hk : E z - s ∈ dualWeightAtLeast p dep (ResidueField p) 1 N := by
      rw [← hD.ker N hNp, LinearMap.mem_ker, map_sub, hs', sub_self]
    simpa using Submodule.add_mem_sup hs hk
  simp only [hS, Submodule.map_iSup, hD.map_point N hNp]
  -- A polynomial annihilated by the sum satisfies every point constraint.
  set b := ⨆ w ∈ ws, truncatedAnnihilator p dep (ResidueField p) N
        (translatedWeightAbove dep (ResidueField p) (integerWittPoint p (ResidueField p) w) (indicatorWeight T) x)
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := b), Submodule.mem_dualAnnihilator]
  intro v hv
  have hw : ∀ w ∈ ws, v.1 ∈ translatedWeightAbove dep (ResidueField p)
      (integerWittPoint p (ResidueField p) w) (indicatorWeight T) x := fun w hw => by
    have hle : truncatedAnnihilator p dep (ResidueField p) N
        (translatedWeightAbove dep (ResidueField p) (integerWittPoint p (ResidueField p) w) (indicatorWeight T) x) ≤ b :=
      le_iSup₂_of_le w hw le_rfl
    have := Submodule.dualCoannihilator_anti hle hv
    rwa [truncatedAnnihilator, Subspace.dualAnnihilator_dualCoannihilator_eq, Submodule.mem_comap] at this
  -- At threshold zero the constant multiplier 1 represents the point itself.
  have hPoint :
      E z ∈ (dualWeightAtMost p dep (ResidueField p) (indicatorWeight Finset.univ) 0).map
        (LinearMap.mulLeft (ResidueField p) (E z)) := by
    classical
    refine ⟨1, ?_, mul_one _⟩
    rw [SetLike.mem_coe, dualWeightAtMost, ← C_1, mem_restrictSupport_iff]
    intro a ha
    simp only [support_C, one_ne_zero, ↓reduceIte, Finset.coe_singleton,
      Set.mem_singleton_iff] at ha
    subst ha
    change dualWeight p (indicatorWeight Finset.univ) 0 ≤ 0
    rw [dualWeight, map_zero]
  have hImage := Submodule.mem_map_of_mem (f := π N) hPoint
  rw [hD.map_point N hNp, truncatedAnnihilator, Submodule.mem_dualAnnihilator] at hImage
  exact hImage v (translatedWeightAbove_zero_of_eval_eq_zero (hz v.1 v.2 hw))

end RationalAbcReading.LocalEstimate
