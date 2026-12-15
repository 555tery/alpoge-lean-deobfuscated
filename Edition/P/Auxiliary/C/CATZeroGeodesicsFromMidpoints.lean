/- Reading edition
Uses completeness and closure under midpoints to construct geodesic points satisfying the
CAT(0) squared distance inequality for every parameter in the unit interval.
-/

module

public import P.Auxiliary.C.CompleteCATZeroMidpointAxiom

@[expose] public section

open Filter Topology Set
namespace AuxiliaryTheory.CompleteCATZeroSpace.GeodesicGeometry

theorem Icc_subset_of_closed_midpoint {S : Set ℝ} (hc : IsClosed S) (h0 : 0 ∈ S) (h1 : 1 ∈ S)
    (hm : ∀ s ∈ S, ∀ t ∈ S, (s + t) / 2 ∈ S) : Icc (0:ℝ) 1 ⊆ S := by
  intro t ht
  obtain ⟨a, ⟨haS, hat⟩, ha⟩ := (isCompact_Icc.inter_left hc : IsCompact (S ∩ Icc 0 t)).exists_isGreatest
    ⟨0, h0, le_rfl, ht.1⟩
  obtain ⟨b, ⟨hbMem, hbt⟩, hb⟩ := (isCompact_Icc.inter_left hc : IsCompact (S ∩ Icc t 1)).exists_isLeast
    ⟨1, h1, ht.2, le_rfl⟩
  have hab := hm a haS b hbMem
  rcases le_total ((a + b) / 2) t with h | h
  · have : (a + b) / 2 ≤ a := ha ⟨hab, by linarith [hat.1, hbt.1, ht.1], h⟩
    have : t = a := by linarith [hat.2, hbt.1]
    exact this ▸ haS
  · have : b ≤ (a + b) / 2 := hb ⟨hab, h, by linarith [hat.2, hbt.2, ht.2]⟩
    have : t = b := by linarith [hat.2, hbt.1]
    exact this ▸ hbMem

variable {X : Type*} [MetricSpace X]

def IsGeodesicPoint (x y : X) (t : ℝ) (p : X) : Prop :=
  ∀ z, dist z p ^ 2 ≤ (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2

variable {x y p q : X} {s t : ℝ}

theorem IsGeodesicPoint.dist_left_le (h : IsGeodesicPoint x y t p) (ht : t ∈ Icc (0:ℝ) 1) : dist x p ≤ t * dist x y := by
  refine le_of_sq_le_sq ?_ (mul_nonneg ht.1 dist_nonneg)
  have := h x
  rw [dist_self] at this
  linarith

theorem IsGeodesicPoint.dist_right_le (h : IsGeodesicPoint x y t p) (ht : t ∈ Icc (0:ℝ) 1) : dist p y ≤ (1 - t) * dist x y := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (sub_nonneg.2 ht.2) dist_nonneg)
  have := h y
  rw [dist_self, dist_comm y x, dist_comm y p] at this
  linarith

theorem IsGeodesicPoint.left (h : IsGeodesicPoint x y t p) (ht : t ∈ Icc (0:ℝ) 1) : dist x p = t * dist x y := by
  linarith [h.dist_left_le ht, h.dist_right_le ht, dist_triangle x p y]

theorem IsGeodesicPoint.right (h : IsGeodesicPoint x y t p) (ht : t ∈ Icc (0:ℝ) 1) : dist p y = (1 - t) * dist x y := by
  linarith [h.dist_left_le ht, h.dist_right_le ht, dist_triangle x p y]

theorem IsGeodesicPoint.dist_eq2 (hp : IsGeodesicPoint x y s p) (hq : IsGeodesicPoint x y t q) (hs :
    s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    dist p q = |s - t| * dist x y := by
  apply le_antisymm
  · refine le_of_sq_le_sq ?_ (mul_nonneg (abs_nonneg _) dist_nonneg)
    have := hq p
    rw [dist_comm p x, hp.left hs, hp.right hs] at this
    rw [mul_pow, sq_abs]
    linarith
  · have := abs_dist_sub_le p q x
    rwa [dist_comm p x, dist_comm q x, hp.left hs, hq.left ht, ← sub_mul, abs_mul,
      abs_of_nonneg dist_nonneg] at this

theorem IsGeodesicPoint.mid (hp : IsGeodesicPoint x y s p) (hq : IsGeodesicPoint x y t q) (hs : s ∈ Icc (0:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) {m : X}
    (hm : ∀ z, dist z m ^ 2 ≤ (dist z p ^ 2 + dist z q ^ 2) / 2 - dist p q ^ 2 / 4) :
    IsGeodesicPoint x y ((s + t) / 2) m := fun z => by
  have h := hm z
  rw [hp.dist_eq2 hq hs ht, mul_pow, sq_abs] at h
  linarith [hp z, hq z]

theorem isClosed_geodesic_parameters [CompleteSpace X] (x y : X) : IsClosed {t | t ∈ Icc (0:ℝ) 1 ∧ ∃ p, IsGeodesicPoint x y t p} := by
  refine IsSeqClosed.isClosed fun u t hu hut => ⟨isClosed_Icc.mem_of_tendsto hut (.of_forall fun n => (hu n).1), ?_⟩
  choose p hp using fun n => (hu n).2
  have hc : CauchySeq p := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    have h := (cauchySeq_iff_tendsto_dist_atTop_0.1 hut.cauchySeq).mul_const (dist x y)
    rw [zero_mul] at h
    exact h.congr fun n => by rw [(hp n.1).dist_eq2 (hp n.2) (hu _).1 (hu _).1, Real.dist_eq]
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨a, fun z => le_of_tendsto_of_tendsto' ((tendsto_const_nhds.dist ha).pow 2) ?_ fun n => hp n z⟩
  exact (((hut.const_sub 1).mul_const _).add (hut.mul_const _)).sub ((hut.mul (hut.const_sub 1)).mul_const _)

theorem exists_geodesic_point [CompleteCATZeroSpace X] (x y : X) (t : ℝ) : ∃ p : X, t ∈ Icc (0:ℝ) 1 → ∀ z,
    dist z p ^ 2 ≤ (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2 := by
  by_cases ht : t ∈ Icc (0:ℝ) 1
  · have h := Icc_subset_of_closed_midpoint (isClosed_geodesic_parameters x y) ⟨by simp, x, fun z => by simp⟩
      ⟨by simp, y, fun z => by simp⟩ ?_ ht
    · obtain ⟨p, hp⟩ := h.2
      exact ⟨p, fun _ => hp⟩
    · rintro r ⟨hr, p, hp⟩ s ⟨hs, q, hq⟩
      obtain ⟨m, hm⟩ := CompleteCATZeroSpace.exists_midpoint p q
      exact ⟨⟨by linarith [hr.1, hs.1], by linarith [hr.2, hs.2]⟩, m, hp.mid hq hr hs hm⟩
  · exact ⟨x, fun h => absurd h ht⟩

end AuxiliaryTheory.CompleteCATZeroSpace.GeodesicGeometry
