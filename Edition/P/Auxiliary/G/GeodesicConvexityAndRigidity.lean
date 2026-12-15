/- Reading edition
Establishes distance inequalities, continuity and rigidity for geodesic interpolation, and
derives convexity properties and a criterion using midpoints on a dense subset.
-/

module

public import P.Auxiliary.N.NonpositivelyCurvedSpaceBasics
import P.Auxiliary.F.FlatTriangleEqualityPropagation
import P.Auxiliary.C.CompleteCATZeroSpaceConstructions

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u

namespace CompleteCATZeroSpace
variable {X : Type*} [MetricSpace X] [CompleteCATZeroSpace X]

theorem dist_geodesic_le (x y x' y' : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    dist (interp x y t) (interp x' y' t) ≤ (1 - t) * dist x x' + t * dist y y' :=
  GeodesicGeometry.dist_geodesic_le x y x' y' ht
theorem normalize_to_quadric (x x' y y' : X) : dist x y' ^ 2 + dist x' y ^ 2 - dist x y ^ 2 - dist x' y' ^ 2
    ≤ 2 * dist x x' * dist y y' :=
  GeodesicGeometry.normalize_to_quadric x x' y y'
theorem map_geodesic_of_dist_eq {Y : Type*} [MetricSpace Y] [CompleteCATZeroSpace Y] {f : X → Y} (hf : LipschitzWith 1 f) {x y : X}
    (h : dist (f x) (f y) = dist x y) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : f (interp x y t) = interp (f x) (f y) t :=
  GeodesicGeometry.map_geodesic_of_dist_eq hf h ht
theorem dist_left_geodesic (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : dist x (interp x y t) = t * dist x y :=
  GeodesicGeometry.dist_left_geodesic x y ht
theorem dist_geodesic_right (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    dist (interp x y t) y = (1 - t) * dist x y :=
  GeodesicGeometry.dist_geodesic_right x y ht
theorem eq_geodesic_of_dist_le {x y p : X} {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (h₁ : dist x p ≤ t * dist x y)
    (h₂ : dist p y ≤ (1 - t) * dist x y) : p = interp x y t :=
  GeodesicGeometry.eq_geodesic_of_dist_le ht h₁ h₂
theorem mid_comm (x y : X) : mid x y = mid y x :=
  GeodesicGeometry.mid_comm x y
theorem dist_mid_sq_le (x y z : X) : dist z (mid x y) ^ 2 ≤ (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4 :=
  GeodesicGeometry.dist_mid_sq_le x y z
theorem tendsto_geodesic {α : Type*} {l : Filter α} {x y : α → X} {t : α → ℝ} {a b : X} {τ : ℝ}
    (hx : Tendsto x l (𝓝 a)) (hy : Tendsto y l (𝓝 b)) (ht : Tendsto t l (𝓝 τ)) (h : ∀ i, t i ∈ Set.Icc (0:ℝ) 1)
    (hτ : τ ∈ Set.Icc (0:ℝ) 1) : Tendsto (fun i => interp (x i) (y i) (t i)) l (𝓝 (interp a b τ)) :=
  GeodesicGeometry.tendsto_geodesic hx hy ht h hτ
theorem quadrilateral_inequality (a b c d : X) :
    dist a c ^ 2 + dist b d ^ 2 ≤ dist a b ^ 2 + dist b c ^ 2 + dist c d ^ 2 + dist d a ^ 2 :=
  GeodesicGeometry.quadrilateral_inequality a b c d
theorem dist_geodesic_sq_of_interior_eq {x y z : X} {τ : ℝ} (hτ : τ ∈ Set.Ioo (0:ℝ) 1) (h : dist z (interp x y τ) ^ 2 =
    (1 - τ) * dist z x ^ 2 + τ * dist z y ^ 2 - τ * (1 - τ) * dist x y ^ 2) {s t : ℝ}
    (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) : dist (interp z x s) (interp z y t) ^ 2 =
      s ^ 2 * dist z x ^ 2 + t ^ 2 * dist z y ^ 2 - s * t * (dist z x ^ 2 + dist z y ^ 2 - dist x y ^ 2) :=
  GeodesicGeometry.dist_geodesic_sq_of_interior_eq hτ h hs ht
theorem isometry_map_geodesic {Y : Type*} [MetricSpace Y] [CompleteCATZeroSpace Y] {f : X → Y} (hf : Isometry f) (x y : X)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : f (interp x y t) = interp (f x) (f y) t :=
  map_geodesic_of_dist_eq hf.lipschitz (hf.dist_eq x y) ht
theorem smul_geodesic {G : Type*} [SMul G X] [IsIsometricSMul G X] (g : G) (x y : X) {t : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) 1) : g • interp x y t = interp (g • x) (g • y) t := isometry_map_geodesic (isometry_smul X g) x y ht
theorem isGeodesicConvex.closure2 {K : Set X} (h : isGeodesicConvex K) : isGeodesicConvex (closure K) :=
  GeodesicGeometry.geodesicConvex_closure h
theorem isGeodesicConvex.iInter2 {ι : Sort*} {K : ι → Set X} (h : ∀ i, isGeodesicConvex (K i)) : isGeodesicConvex (⋂ i, K i) :=
  fun x hx y hy t ht => Set.mem_iInter.2 fun i => h i x (Set.mem_iInter.1 hx i) y (Set.mem_iInter.1 hy i) t ht
theorem isGeodesicConvex.inter2 {K K' : Set X} (h : isGeodesicConvex K) (h' : isGeodesicConvex K') : isGeodesicConvex (K ∩ K') :=
  fun x hx y hy t ht => ⟨h x hx.1 y hy.1 t ht, h' x hx.2 y hy.2 t ht⟩
theorem ClosedConvexSet.univ2 [Nonempty X] : ClosedConvexSet (Set.univ : Set X) := ⟨isClosed_univ, fun _ _ _ _ _ _ => trivial, by simp⟩
theorem ClosedConvexSet.inter2 {K K' : Set X} (h : ClosedConvexSet K) (h' : ClosedConvexSet K') (ne :
    (K ∩ K').Nonempty) : ClosedConvexSet (K ∩ K') :=
  ⟨h.closed.inter h'.closed, h.convex.inter2 h'.convex, ne⟩
theorem ClosedConvexSet.iInter2 {ι : Sort*} {K : ι → Set X} (h : ∀ i, ClosedConvexSet (K i)) (ne : (⋂ i, K i).Nonempty) :
    ClosedConvexSet (⋂ i, K i) := ⟨isClosed_iInter fun i => (h i).closed, .iInter2 fun i => (h i).convex, ne⟩
theorem convex_equalizer_isometries {Y : Type*} [MetricSpace Y] [CompleteCATZeroSpace Y] {f g : X → Y} (hf : Isometry f)
    (hg : Isometry g) : isGeodesicConvex {x | f x = g x} := fun x hx y hy t ht => by
  simp only [Set.mem_setOf_eq] at hx hy ⊢
  rw [isometry_map_geodesic hf x y ht, isometry_map_geodesic hg x y ht, hx, hy]
theorem closed_convex_nonempty_range_isometry {Y : Type*} [MetricSpace Y] [CompleteCATZeroSpace Y] [Nonempty X] {f : X →
    Y} (hf : Isometry f) :
    ClosedConvexSet (Set.range f) :=
  GeodesicGeometry.closed_convex_nonempty_range_isometry hf
theorem ClosedConvexSet.filtration_box_structure {K : Set X} (h : ClosedConvexSet K) : CompleteCATZeroSpace K :=
  GeodesicGeometry.completeCATZeroSpace_subtype h
theorem ClosedConvexSet.coe_geodesic {K : Set X} (h : ClosedConvexSet K) (x y : K) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ((haveI := h.filtration_box_structure; interp x y t : K) : X) = interp (x : X) y t :=
  haveI := h.filtration_box_structure; isometry_map_geodesic isometry_subtype_coe x y ht
omit [CompleteCATZeroSpace X] in
theorem of_dense_midpoint_inequality [CompleteSpace X] {D : Set X} (hD : Dense D) (h : ∀ x ∈ D, ∀ y ∈ D, ∃ m, ∀ z ∈ D,
    dist z m ^ 2 ≤ (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4) : CompleteCATZeroSpace X :=
  GeodesicGeometry.of_dense_midpoint_inequality hD h
instance (priority := 100) completeCATZeroSpace_of_innerProduct {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] : CompleteCATZeroSpace E :=
  GeodesicGeometry.completeCATZeroSpace_of_innerProduct
end CompleteCATZeroSpace

end AuxiliaryTheory
