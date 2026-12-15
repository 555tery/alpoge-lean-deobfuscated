/- Reading edition
Defines places mapping filtrations to a metric space, proves Lipschitz, shift and ray
properties of the centered map, and establishes Busemann function bounds, integral
formulas and equivariance.
-/

module

public import P.Auxiliary.E.EquivariantFiltrationModelErgodicity
public import P.Auxiliary.S.ShiftDataRealNonempty
public import P.Auxiliary.C.ClosedSystemReductionAndGroupActions
public import P.Auxiliary.A.AsymptoticHeightOfClosedSubsystems
import P.Auxiliary.E.EnvelopeRayPairingIntegral

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
set_option warn.classDefReducibility false
universe u

theorem Closed2.exists_continuous_lub_map (T : Closed2) {𝔏 : Type} [CompleteValuedLattice 𝔏] (hm : mass2 𝔏 =
    1) (placeImage : 𝔏 →o T.toSubmoduleModel.Sub Unit)
    (pure : ∀ S, T.isIntegralSaturated (placeImage S)) (valFrobenius : ∀ S, T.growthRate (placeImage S) = val S) :
    ∃ lubMap : Filtration2 𝔏 → T.toMeasuredLattice.X, Continuous lubMap ∧ ∀ y : Filtration2 𝔏, (Set.range y.step).Finite →
      IsLUB (Set.range fun β : ℝ => T.scale2 (-β) (placeImage (y.step β))) (lubMap y).pt.1 :=
  Closed2.PureLift.exists_continuous_lub_map ⟨hm, placeImage, pure, valFrobenius⟩

structure IndexSet (𝔏 : Type) [CompleteValuedLattice 𝔏] where
  T : Closed2
  mass_eq_one : mass2 𝔏 = 1
  placeImage : 𝔏 →o T.toSubmoduleModel.Sub Unit
  pure : ∀ S, T.isIntegralSaturated (placeImage S)
  valFrobenius : ∀ S, T.growthRate (placeImage S) = val S
  B : Set T.toMeasuredLattice.X
  closed_convex_nonempty : ClosedConvexSet B
  lubMap : Filtration2 𝔏 → T.toMeasuredLattice.X
  lifted_point_mem_C : ∀ y, lubMap y ∈ B
  lubContinuous : Continuous lubMap
  lubMapSpec : ∀ y : Filtration2 𝔏, (Set.range y.step).Finite →
    IsLUB (Set.range fun β : ℝ => T.scale2 (-β) (placeImage (y.step β))) (lubMap y).pt.1

namespace IndexSet
variable {𝔏 : Type} [CompleteValuedLattice 𝔏] (v : IndexSet 𝔏)
def volume3 (n : v.T.toMeasuredLattice.X) : ℝ := v.T.toMeasuredLattice.volume3 n.pt.1
def nu2 (y : Filtration2 𝔏) : v.T.toMeasuredLattice.X := v.lubMap y.center2
def b (y : Filtration2 𝔏) (n : v.T.toMeasuredLattice.X) : ℝ := busemannSlope (fun ξ : ℝ≥0 => v.nu2 (ξ • y)) n
def mkUniv (T : Closed2) (hm : mass2 𝔏 = 1) (placeImage : 𝔏 →o T.toSubmoduleModel.Sub Unit)
    (pure : ∀ S, T.isIntegralSaturated (placeImage S)) (valFrobenius : ∀ S, T.growthRate (placeImage S) = val S) : IndexSet 𝔏 where
  T := T
  mass_eq_one := hm
  placeImage := placeImage
  pure := pure
  valFrobenius := valFrobenius
  B := Set.univ
  closed_convex_nonempty := ⟨isClosed_univ, fun _ _ _ _ _ _ => trivial, ⟨ImportedChain.o, trivial⟩⟩
  lubMap := (T.exists_continuous_lub_map hm placeImage pure valFrobenius).choose
  lifted_point_mem_C _ := trivial
  lubContinuous := (T.exists_continuous_lub_map hm placeImage pure valFrobenius).choose_spec.1
  lubMapSpec := (T.exists_continuous_lub_map hm placeImage pure valFrobenius).choose_spec.2

open Closed2.PureLift
private def pre : v.T.PureLift 𝔏 := ⟨v.mass_eq_one, v.placeImage, v.pure, v.valFrobenius⟩
private theorem pre_spec {y : Filtration2 𝔏} (hy : (Set.range y.step).Finite) : v.pre.IsEnvelope y.step (v.lubMap y).pt.1 :=
  v.lubMapSpec y hy
private theorem eq_of_eq_on_finite {Y : Type} [MetricSpace Y] {f g : Filtration2 𝔏 → Y} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ y : Filtration2 𝔏, (Set.range y.step).Finite → f y = g y) (y : Filtration2 𝔏) : f y = g y :=
  congrFun (hf.ext_on Filtration2.dense_finite_range hg h) y

theorem lift_top2 : v.placeImage ⊤ = v.T.o := v.pre.lift_top2
theorem lift_bot : v.placeImage ⊥ = ⊥ := v.pre.lift_bot
theorem lipschitz_map2 : LipschitzWith 1 v.lubMap := by
  refine LipschitzWith.mk_one fun y y' => ?_
  have closed : IsClosed {p : Filtration2 𝔏 × Filtration2 𝔏 | dist (v.lubMap p.1) (v.lubMap p.2) ≤ dist p.1 p.2} :=
    isClosed_le ((v.lubContinuous.comp continuous_fst).dist (v.lubContinuous.comp continuous_snd)) continuous_dist
  refine closure_minimal (fun p hp => ?_) closed (Filtration2.dense_finite_range.prod Filtration2.dense_finite_range (y, y'))
  exact (v.pre_spec hp.1).dist_le2 (v.pre_spec hp.2) (Filtration2.boundedStep_of_finite_range hp.1)
      (Filtration2.boundedStep_of_finite_range hp.2)
theorem height_map2 (y : Filtration2 𝔏) : v.volume3 (v.lubMap y) = y.mean2 :=
  eq_of_eq_on_finite (ImportedChain.continuous_volume.comp v.lubContinuous) Filtration2.continuous_degree (fun _ hz =>
    ((v.pre_spec hz).volume3 (Filtration2.boundedStep_of_finite_range hz)).trans
        (Filtration2.boundedStep_of_finite_range hz).state_comparison_of_same_subset.symm) y
theorem map_shift (y : Filtration2 𝔏) (c : ℝ) : (v.lubMap (y.translate2 c)).pt.1 = v.T.scale2 (-c) (v.lubMap y).pt.1 := by
  have iso : Isometry (ImportedChain.shift c : v.T.toMeasuredLattice.X → _) := Isometry.of_dist_eq (ImportedChain.dist_shift_shift c)
  have e : v.lubMap (y.translate2 c) = (v.lubMap y).shift c := by
    refine eq_of_eq_on_finite (v.lubContinuous.comp (Filtration2.isometry_shift c).continuous) (iso.continuous.comp v.lubContinuous)
      (fun z hz => point_ext ?_) y
    exact ((v.pre_spec (Filtration2.finite_range_shift hz c)).unique ((v.pre_spec hz).scale2
        (Filtration2.boundedStep_of_finite_range hz) c)).trans
      (shift_coe c _).symm
  rw [e, ImportedChain.shift_pt, shift_coe]
theorem center_pt (y : Filtration2 𝔏) : (v.nu2 y).pt.1 = v.T.scale2 y.mean2 (v.lubMap y).pt.1 := by
  rw [nu2, Filtration2.center2, map_shift, neg_neg]
private theorem map_zero4 : v.lubMap 0 = ImportedChain.o :=
  point_ext (((v.pre_spec Filtration2.finite_range_zero).unique envelope_zero).trans origin_point.symm)
theorem center_zero : v.nu2 0 = ImportedChain.o := by rw [nu2, Filtration2.truncation_zero, map_zero4]
theorem center_mem (y : Filtration2 𝔏) : v.nu2 y ∈ v.B := v.lifted_point_mem_C _
theorem height_origin : v.volume3 ImportedChain.o = 0 := v.T.toMeasuredLattice.height_origin Unit

private theorem dist_map_origin (y : Filtration2 𝔏) : dist (v.lubMap y) ImportedChain.o = norm2 y :=
  eq_of_eq_on_finite (v.lubContinuous.dist continuous_const) (continuous_id.dist continuous_const)
    (fun _ hz => (v.pre_spec hz).dist_origin (Filtration2.boundedStep_of_finite_range hz)) y
private theorem ray_map (y : Filtration2 𝔏) : isConstSpeedGeodesic (fun ξ : ℝ≥0 => v.lubMap (ξ • y)) (norm2 y) := fun s t => by
  refine le_antisymm ((v.lipschitz_map2.dist_le_mul _ _).trans_eq ?_) ?_
  · rw [NNReal.coe_one, one_mul, smul_ray_constant_speed y s t]
  · have := abs_dist_sub_le (v.lubMap (s • y)) (v.lubMap (t • y)) ImportedChain.o
    rwa [dist_map_origin, dist_map_origin, normOf_smul, normOf_smul, ← sub_mul, abs_mul, abs_of_nonneg (normOf_nonneg y),
      mul_comm] at this
private theorem map_smul5 (ξ : ℝ≥0) (y : Filtration2 𝔏) : v.nu2 (ξ • y) = v.lubMap (ξ • y.center2) := by rw [nu2,
    Filtration2.truncation_smul]
private theorem ray_center (y : Filtration2 𝔏) : isConstSpeedGeodesic (fun ξ : ℝ≥0 => v.nu2 (ξ • y)) (norm2 y.center2) := by
  simp only [map_smul5]
  exact v.ray_map y.center2
private theorem center_zero_smul (y : Filtration2 𝔏) : v.nu2 ((0 : ℝ≥0) • y) =
    ImportedChain.o := by rw [MetricCone.zero_smul2, center_zero]

theorem busemann_eq_integral (y : Filtration2 𝔏) (hy : (Set.range y.step).Finite) (n) (h0 : v.volume3 n = 0) :
    v.b y n = ∫ β, v.T.heightAt (v.placeImage (y.step β)) n.pt.1 := by
  have hy' : (Set.range y.center2.step).Finite := Filtration2.finite_range_shift hy _
  rw [b, rayPairing_eq_integral_heightIntegrand (P := v.pre) hy' (fun ξ => ?_) (v.ray_center y) (v.center_zero_smul y),
    ← integral_sub_right_eq_self (fun β => v.T.heightAt (v.placeImage (y.step β)) n.pt.1) (-y.mean2)]
  · refine integral_congr_ae (.of_forall fun β => ?_)
    rw [heightIntegrand, show v.T.toMeasuredLattice.volume3 n.pt.1 = 0 from h0, ite_self, sub_zero]
    rfl
  · rw [map_smul5]
    exact v.pre_spec (Filtration2.finite_range_smul hy' ξ)
theorem center_properties (y y' : Filtration2 𝔏) : dist (v.nu2 y) (v.nu2 y') ≤ dist y.center2 y'.center2 ∧ v.volume3 (v.nu2 y) = 0 ∧
    isConstSpeedGeodesic (fun ξ : ℝ≥0 => v.nu2 (ξ • y)) (norm2 y.center2) ∧ v.nu2 ((0 : ℝ≥0) • y) = ImportedChain.o ∧
    ∀ n n', v.volume3 n = 0 → v.volume3 n' = 0 →
      |(v.b y n - v.b y' n) - (v.b y n' - v.b y' n')| ≤ dist y.center2 y'.center2 * dist n n' := by
  refine ⟨by simpa [nu2] using v.lipschitz_map2.dist_le_mul y.center2 y'.center2, by rw [nu2, height_map2,
      Filtration2.degree_truncation v.mass_eq_one],
    v.ray_center y, v.center_zero_smul y, fun n n' _ _ => ?_⟩
  refine (v.ray_center y).abs_rayPairing_sub_sub_le (v.ray_center y') (fun t => ?_) n n'
  refine (v.lipschitz_map2.dist_le_mul _ _).trans_eq ?_
  rw [Filtration2.truncation_smul, Filtration2.truncation_smul, MetricCone.dist_smul_smul, NNReal.coe_one, one_mul, mul_comm]
theorem busemann_origin (y : Filtration2 𝔏) : v.b y ImportedChain.o = 0 := by
  rw [← v.center_zero_smul y]
  exact rayPairing_basepoint fun ξ : ℝ≥0 => v.nu2 (ξ • y)
theorem busemann_smul_shift (ξ : ℝ≥0) (c : ℝ) (y : Filtration2 𝔏) (n) : v.b ((ξ • y).translate2 c) n = ξ * v.b y n := by
  have e : (fun t : ℝ≥0 => v.nu2 (t • (ξ • y).translate2 c)) = fun t : ℝ≥0 => v.nu2 ((t * ξ) • y) := funext fun t => by
    rw [v.map_smul5 t, v.map_smul5 (t * ξ), Filtration2.truncation_translate v.mass_eq_one, Filtration2.truncation_smul ξ, mul_smul t ξ]
  rw [b, e]
  exact (v.ray_center y).rayPairing_reparametrize ξ n
theorem busemann_regular (y : Filtration2 𝔏) : isGeodesicConcave (v.b y) := fun n n' t ht => by
  simp only [b]
  exact ray_limit_of_bound (v.ray_center y) n n' t ht
theorem abs_busemann_le (y : Filtration2 𝔏) (n) : |v.b y n| ≤ norm2 y.center2 * dist n ImportedChain.o := by
  have := (v.ray_center y).abs_rayPairing_sub_le n ImportedChain.o
  rwa [show busemannSlope (fun ξ : ℝ≥0 => v.nu2 (ξ • y)) ImportedChain.o = 0 from v.busemann_origin y, sub_zero] at this
theorem dist_center_origin (y : Filtration2 𝔏) : dist (v.nu2 y) ImportedChain.o = norm2 y.center2 := v.dist_map_origin y.center2
theorem zeroHeight_closed_convex : ClosedConvexSet {n ∈ v.B | v.volume3 n = 0} :=
  v.closed_convex_nonempty.inter2 (ImportedChain.zeroHeight_closed_convex ⟨ImportedChain.o, v.height_origin⟩) ⟨v.nu2 0,
      v.center_mem 0, v.center_zero ▸ v.height_origin⟩
theorem inner_le_busemann (y z : Filtration2 𝔏) : pairing2 y.center2 z.center2 ≤ v.b y (v.nu2 z) ∧ ∀ n, v.volume3 n = 0 →
    dist n (v.nu2 y) ^ 2 ≤ dist n ImportedChain.o ^ 2 + norm2 y.center2 ^ 2 - 2 * v.b y n := by
  constructor
  · rw [← ray_functional_eq_inner]
    refine le_of_tendsto_of_tendsto' ((smul_ray_constant_speed y.center2).tendsto_rayPairingApprox z.center2)
        ((v.ray_center y).tendsto_rayPairingApprox (v.nu2 z))
      fun t => ?_
    have short : dist (v.nu2 z) (v.nu2 (t • y)) ≤ dist z.center2 (t • y.center2) :=
        Filtration2.truncation_smul t y ▸ (v.center_properties z (t • y)).1
    rw [rayPairingApprox, rayPairingApprox, (smul_ray_constant_speed y.center2).dist_zero_left2, (v.ray_center y).dist_zero_left2]
    gcongr
  · intro n _
    have := (v.ray_center y).dist_sq_at_one_le n
    rwa [one_smul, center_zero_smul] at this
theorem center_equivariant (g : v.T.toMeasuredLattice.X → v.T.toMeasuredLattice.X) (hg : Isometry g) (γ : Filtration2 𝔏 → Filtration2 𝔏)
    (hγ : Continuous γ) (hs : ∀ (ξ : ℝ≥0) y, γ (ξ • y) = ξ • γ y) (hc : ∀ y, γ y.center2 = (γ y).center2)
    (h : ∀ y, (Set.range y.step).Finite → v.lubMap (γ y) = g (v.lubMap y)) (y : Filtration2 𝔏) (n) :
    v.nu2 (γ y) = g (v.nu2 y) ∧ v.b (γ y) (g n) = v.b y n := by
  have hNuComm : ∀ z, v.nu2 (γ z) = g (v.nu2 z) := fun z => by
    rw [nu2, ← hc]
    exact eq_of_eq_on_finite (v.lubContinuous.comp hγ) (hg.continuous.comp v.lubContinuous) h z.center2
  refine ⟨hNuComm y, ?_⟩
  simp only [b, ← hs, hNuComm]
  exact rayPairing_isometry hg _ n
end IndexSet

end AuxiliaryTheory
