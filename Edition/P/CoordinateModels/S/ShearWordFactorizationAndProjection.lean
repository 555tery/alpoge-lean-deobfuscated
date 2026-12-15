/- Reading edition
Factors shear word actions through torus products and affine line gradings, then transfers
word filtrations under projection and establishes permutation and eventual grading
properties.
-/

module

public import P.CoordinateModels.T.TorusOrbitPointsOfLevelLists
public import P.CoordinateModels.D.DyadicAssociatedGradedLimits
import P.CoordinateModels.C.CentredProjectionsAndShears

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels
open MetricCone AuxiliaryTheory.PrimeCoordinates
variable {p m : ℕ} [Fact p.Prime] {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : TorusOrbits m Ω κ) {ι : Type}

namespace TorusOrbits
open Classical in
def energy (D : ℕ) : LevelVector p m → List (LevelVector p m × PrimeFieldClosure p) → (Compatibility Ω)ˣ
  | _, [] => 1
  | v, l :: 𝔴 => if h : l.2 = 0 then energy D v 𝔴 else
      ((X.affineLineGrading v).tor p D (Units.mk0 _ h))⁻¹ * (X.affineLineGrading (v + l.1)).tor p D (Units.mk0 _ h) * energy D (v + l.1) 𝔴
open Classical in
def _root_.AuxiliaryTheory.CoordinateModels.UpperStack (𝔴 : List (LevelVector p m × PrimeFieldClosure p)) :
    LevelVector p m := (𝔴.map fun l => if l.2 = 0 then 0 else l.1).sum

private theorem energy_cons_of_zero (D : ℕ) (v : LevelVector p m) {l : LevelVector p m × PrimeFieldClosure p} (h : l.2 =
    0) (𝔴 : List (LevelVector p m × PrimeFieldClosure p)) :
    X.energy D v (l :: 𝔴) = X.energy D v 𝔴 := dite_eq_left h
private theorem energy_cons_of_ne_zero (D : ℕ) (v : LevelVector p m) {l : LevelVector p m × PrimeFieldClosure p}
    (h : l.2 ≠ 0) (𝔴 : List (LevelVector p m × PrimeFieldClosure p)) :
    X.energy D v (l :: 𝔴) = ((X.affineLineGrading v).tor p D (Units.mk0 _ h))⁻¹ * (X.affineLineGrading (v +
        l.1)).tor p D (Units.mk0 _ h) *
      X.energy D (v + l.1) 𝔴 := dite_eq_right h
private theorem active_sum_cons_of_zero {l : LevelVector p m × PrimeFieldClosure p} (h : l.2 = 0) (𝔴 :
    List (LevelVector p m × PrimeFieldClosure p)) :
    UpperStack (l :: 𝔴) = UpperStack 𝔴 := by simp [UpperStack, h]
private theorem active_sum_cons_of_ne_zero {l : LevelVector p m × PrimeFieldClosure p} (h : l.2 ≠ 0) (𝔴 :
    List (LevelVector p m × PrimeFieldClosure p)) :
    UpperStack (l :: 𝔴) = l.1 + UpperStack 𝔴 := by simp [UpperStack, h]
private theorem word_filtration_cons (D : ℕ) (l : LevelVector p m × PrimeFieldClosure p) (𝔴 :
    List (LevelVector p m × PrimeFieldClosure p)) :
    X.scale2 D (l :: 𝔴) = X.indicatorWeight 0 l.1 D l.2 • X.scale2 D 𝔴 := by
  rw [scale2, scale2, ← mul_smul, levelProduct, levelProduct, List.map_cons, List.prod_cons]

private theorem shear_mul_weighted_shear_eq_tor (D : ℕ) (v w : LevelVector p m) {t : PrimeFieldClosure p} (h :
    t ≠ 0) : X.a (transvectionElem 0 v) * X.indicatorWeight 0 w D t =
    unitAction2 (((X.affineLineGrading v).tor p D (Units.mk0 _ h))⁻¹ * (X.affineLineGrading (v + w)).tor p D
        (Units.mk0 _ h)) * X.a (transvectionElem 0 (v + w)) := by
  rw [indicatorWeight, dite_eq_right h, ← map_inv ((X.coordGrading 0).tor p D), ← mul_assoc, ← mul_assoc, X.action_mul_torus,
    mul_assoc _ (X.a (transvectionElem 0 v)), ← map_mul X.a, ← transvectionElem_add, mul_assoc, X.action_mul_torus,
        limitSmul_shear, limitSmul_shear, map_inv,
    map_mul unitAction2, mul_assoc]

theorem shear_smul_word_filtration (D : ℕ) (v : LevelVector p m) (𝔴 : List (LevelVector p m × PrimeFieldClosure p)) :
    X.a (transvectionElem 0 v) • X.scale2 D 𝔴 = unitAction2 (X.energy D v 𝔴) • (X.affineLineGrading (v + UpperStack 𝔴)).up := by
  induction 𝔴 generalizing v with
  | nil =>
    change X.a (transvectionElem 0 v) • (1 : ValPreservingAut _) • X.ζ (toFamily2 (basisVector 0)) =
        unitAction2 1 • (X.affineLineGrading (v + 0)).up
    rw [one_smul, map_one, one_smul, add_zero, act_shear_span]
  | cons l 𝔴 ih =>
    rw [word_filtration_cons]
    by_cases h : l.2 = 0
    · rw [energy_cons_of_zero X D v h, active_sum_cons_of_zero h, h, torusConjugate_zero, one_smul, ih]
    · rw [energy_cons_of_ne_zero X D v h, active_sum_cons_of_ne_zero h, ← mul_smul,
        shear_mul_weighted_shear_eq_tor X D v l.1 h, mul_smul, ih, ← mul_smul,
        ← map_mul, add_assoc]

private theorem word_filtration_eq_energy_smul (D : ℕ) (𝔴 : List (LevelVector p m × PrimeFieldClosure p)) :
    X.scale2 D 𝔴 = unitAction2 (X.energy D 0 𝔴) • (X.affineLineGrading (UpperStack 𝔴)).up := by
  have h := X.shear_smul_word_filtration D 0 𝔴
  rwa [transvectionElem_zero, map_one, one_smul, zero_add] at h

private theorem active_sum_mem {W : Condition p m} {𝔴 : List (LevelVector p m × PrimeFieldClosure p)} (h : ∀ l ∈ 𝔴,
    l.1 ∈ W) : UpperStack 𝔴 ∈ W := by
  refine list_sum_mem fun x hx => ?_
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
  split_ifs
  exacts [zero_mem _, h l hl]

private theorem energy_commutes_over {𝒩 : Set (Condition p m)} {W : Condition p m} (hW : ∀ u ∈ W,
    toFamily2 (basisVector 0 + u.erase 0) ∈ 𝒩)
    (hH : hyp 1 0 ∈ 𝒩) (D : ℕ) {𝔴 : List (LevelVector p m × PrimeFieldClosure p)} (h : ∀ l ∈ 𝔴, l.1 ∈ W) {v :
        LevelVector p m} (hWitness : v ∈ W) :
    X.CommutesOver 𝒩 (X.energy D v 𝔴).1 := by
  have tor : ∀ u ∈ W, ∀ t, X.CommutesOver 𝒩 ((X.affineLineGrading u).tor p D t).1 := fun u hu t =>
    CommutesOver.subst_computed_inputs (N := X.affineLineGrading u) (Over.zeta (hW u hu)) (Over.zeta hH) _
  induction 𝔴 generalizing v with
  | nil => exact CommutesOver.one2
  | cons l 𝔴 ih =>
    have ih := @ih fun l hl => h l (List.mem_cons_of_mem _ hl)
    have hl := add_mem hWitness (h l List.mem_cons_self)
    by_cases h0 : l.2 = 0
    · rw [energy_cons_of_zero X D v h0]; exact ih hWitness
    · rw [energy_cons_of_ne_zero X D v h0]; exact ((tor v hWitness _).inv2.mul (tor _ hl _)).mul (ih hl)

theorem word_filtration_over {𝒩 : Set (Condition p m)} {W : Condition p m} (hW : ∀ u ∈ W,
    toFamily2 (basisVector 0 + u.erase 0) ∈ 𝒩) (hH : hyp 1 0 ∈ 𝒩) (D : ℕ)
    {𝔴 : List (LevelVector p m × PrimeFieldClosure p)} (h : ∀ l ∈ 𝔴, l.1 ∈ W) : X.Over 𝒩 (X.scale2 D 𝔴) := by
  rw [word_filtration_eq_energy_smul]
  exact Over.scaleParameter (energy_commutes_over X hW hH D h (zero_mem _)) (Over.zeta (hW _ (active_sum_mem h)))

section Support2
variable {π : LevelVector p m →ₗ[ZMod (p ^ (m + 1))] LevelVector p m}

private theorem active_sum_map (𝔴 : List (LevelVector p m × PrimeFieldClosure p)) : UpperStack (𝔴.map fun l =>
    (π l.1, l.2)) = π (UpperStack 𝔴) := by
  rw [UpperStack, UpperStack, map_list_sum, List.map_map, List.map_map]
  refine congrArg _ (List.map_congr_left fun l _ => ?_)
  by_cases h : l.2 = 0 <;> simp [h]

private theorem energy_projection_limit (hπ : IsCentredProj π) (D : ℕ) (v : LevelVector p m) (𝔴 :
    List (LevelVector p m × PrimeFieldClosure p)) :
    (X.projGrading hπ).IsUnitLimit (X.energy D v 𝔴) (X.energy D (π v) (𝔴.map fun l => (π l.1, l.2))) := by
  induction 𝔴 generalizing v with
  | nil => exact .one2
  | cons l 𝔴 ih =>
    rw [List.map_cons]
    by_cases h : l.2 = 0
    · rw [energy_cons_of_zero X D v h, energy_cons_of_zero X D _ (l := (π l.1, l.2)) h]; exact ih v
    · rw [energy_cons_of_ne_zero X D v h, energy_cons_of_ne_zero X D _ (l := (π l.1, l.2)) h, ← map_add π]
      exact ((X.tor_proj hπ v D _).inv2.mul (X.tor_proj hπ _ D _)).mul (ih _)

private theorem word_filtration_projection_limit (hπ : IsCentredProj π) (D : ℕ) (𝔴 : List (LevelVector p m × PrimeFieldClosure p)) :
    (X.projGrading hπ).HasGradedFiltrationLimit (X.scale2 D 𝔴) (X.scale2 D (𝔴.map fun l => (π l.1, l.2))) := by
  have h := energy_projection_limit X hπ D 0 𝔴
  rw [map_zero] at h
  rw [word_filtration_eq_energy_smul, word_filtration_eq_energy_smul, active_sum_map]
  exact .scaleParameter h.1 h.2 (X.up_proj hπ _)

private def indexWeightPairs (z : List ((LevelVector p m × (ι → PrimeFieldClosure p)) × ℕ)) : List (ℕ × (ι →
    PrimeFieldClosure p)) := z.map fun q => (q.2, q.1.2)

private theorem copied_word_projection_limit (hπ : IsCentredProj π) {z : List ((LevelVector p m × (ι → PrimeFieldClosure p)) × ℕ)}
    (hz : ∀ q ∈ z, π (basisVector q.2) = q.1.1.erase 0) (D : ℕ) (i : ι) :
    (X.projGrading hπ).HasGradedFiltrationLimit (X.orbitPoint (ofNatLevels p m (indexWeightPairs z)) D i)
        (X.orbitPoint (z.map Prod.fst) D i) := by
  have e : ((ofNatLevels p m (indexWeightPairs z)).at i).map (fun l => (π l.1, l.2)) =
      (IndexedLevelList.at (z.map Prod.fst) i).map fun l => (l.1.erase 0, l.2) := by
    simp only [IndexedLevelList.at, ofNatLevels, indexWeightPairs, List.map_map]
    exact List.map_congr_left fun q hq => Prod.ext (hz q hq) rfl
  have h := word_filtration_projection_limit X hπ D ((ofNatLevels p m (indexWeightPairs z)).at i)
  rwa [e, tensorPow_erase] at h
end Support2

omit [Fact p.Prime] in
private theorem map_copy_indices {β : Type} (z : List ((LevelVector p m × β) × ℕ)) :
    (z.map fun q => (q.2, q.1.2)).map Prod.fst = z.map Prod.snd := by
  rw [List.map_map]; rfl

private theorem copy_support_indices_ne_zero {z : List ((LevelVector p m × (ι → PrimeFieldClosure p)) × ℕ)} (h :
    ∀ q ∈ z, q.2 ≠ 0) : ∀ l ∈ indexWeightPairs z, l.1 ≠ 0 := by
  intro l hl
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hl
  exact h q hq

theorem packed_stages_of_word_perm {𝔴 suffix : IndexedLevelList p m ι} (h : 𝔴.Perm suffix) :
    UniformGeometricApprox p (X.orbitPoint 𝔴) (X.orbitPoint suffix) := by
  obtain ⟨π, hπ, z, rfl, nd, hz⟩ := exists_proj_list 𝔴
  obtain ⟨z', e, rfl⟩ := exists_perm_lift Prod.fst h z rfl
  obtain ⟨c, hc⟩ := X.packed_of_perm (𝔞 := indexWeightPairs z) (otherList := indexWeightPairs z')
      (map_copy_indices z ▸ nd) (copy_support_indices_ne_zero fun q hq => (hz q hq).1)
    (e.map _)
  exact ⟨c, hc.mono fun D hD i => GradingRep.controlled_approx_of_graded_limits (copied_word_projection_limit X hπ
      (fun q hq => (hz q hq).2) D i)
    (copied_word_projection_limit X hπ (fun q hq => (hz q (e.mem_iff.2 hq)).2) D i) (hD i)⟩

theorem word_point_eventual_grading_bound (𝔴 : IndexedLevelList p m ι) : PrimeEventualFamily (X.coordGrading 0) p (X.orbitPoint 𝔴) := by
  obtain ⟨π, hπ, z, rfl, nd, hz⟩ := exists_proj_list 𝔴
  obtain ⟨c, hc⟩ := X.orbitPoint_controlled (𝔞 := indexWeightPairs z) (map_copy_indices z ▸ nd)
      (copy_support_indices_ne_zero fun q hq => (hz q hq).1)
  refine ⟨c, hc.mono fun D hD i f hf hp => ?_⟩
  have hφ := X.app_proj hπ 0 f
  rw [map_zero, X.base_grading_zero] at hφ
  have hx := copied_word_projection_limit X hπ (fun q hq => (hz q hq).2) D i
  exact GradingRep.is_eigen_of_graded_limits hφ hx hx (hD i f hf hp)
end TorusOrbits

end AuxiliaryTheory.CoordinateModels
