/- Reading edition
Uses a regular linear combination equal to one to obtain a uniform lower bound for some
generator at points with bounded affine coordinates.
-/

module
public import P.Arithmetic.P.PlaceBoundsForPartitionsOfUnity

@[expose] public section
namespace ArithmeticCore.Complete2.LocalWeilBoundReduction
open Variety2 ArithmeticCore.V.SchemeSetting2

theorem exists_large_generator_of_unit_ideal (hL : ProductFormulaProperties) (hB : AdjoinBoundedValues) {k : Type} [Field k] [NumberField k]
    {V : Variety2 k} {U : V.X.affineOpens} {s : ℕ} {t : Fin s → V.K} (ht : AffineCoordinates U t) {n : ℕ}
    (g c : Fin n → V.K) (hg : ∀ a, ∀ y ∈ U.1, IsRegularAt2 y (g a)) (hc : ∀ a, ∀ y ∈ U.1, IsRegularAt2 y (c a))
    (hPartitionOne : ∑ a, c a * g a = 1) (N : ℕ+) :
    ∃ M : ℕ+, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.RationalPoint2 F) (w : IndexSet F), P.pt ∈ U.1 →
      (∀ j, w.norm (P.value2 (t j)) ≤ w.bound N) → ∃ a, 1 ≤ w.bound M * w.norm (P.value2 (g a)) := by
  classical
  have hreg : ∀ y ∈ U.1, ∀ j, IsRegularAt2 y (t j) := fun y hy j =>
    (ht (t j)).2 (Algebra.subset_adjoin ⟨j, rfl⟩) y hy
  choose N' hN' using fun a => hB k V (Fin s) t (c a) ((ht (c a)).1 (hc a)) N
  refine ⟨2 ^ n * ∏ a, N' a, ?_⟩
  intro F _ _ _ P w hP hBounded3
  have hcg : ∀ a, IsRegularAt2 P.pt (c a * g a) := fun a => (localRing2 P.pt).mul_mem (hc a _ hP) (hg a _ hP)
  have hsum : ∑ a, P.value2 (c a) * P.value2 (g a) = 1 := by
    have h1 : P.value2 (∑ a, c a * g a) = 1 := by
      rw [hPartitionOne, ← map_one (algebraMap k V.K), P.value_algebraMap, map_one]
    rw [value_sum3 P _ hcg] at h1
    simpa only [P.value_mul7 (hc _ _ hP) (hg _ _ hP)] using h1
  obtain ⟨a, ha⟩ := exists_large_term_of_sum_eq_one hL w _ hsum
  refine ⟨a, ?_⟩
  obtain ⟨hmul, -, -, -, -⟩ := (hL F).1 w (P.value2 (c a)) (P.value2 (g a))
  have hg0 : 0 ≤ w.norm (P.value2 (g a)) := ((hL F).1 w (P.value2 (g a)) 0).2.2.1
  have h2 : 1 ≤ w.bound (2 ^ n) := ((hL F).2.1 w (2 ^ n) 1).1
  have hc' : w.norm (P.value2 (c a)) ≤ w.bound (∏ b, N' b) :=
    ((hN' a F P w (hreg _ hP) hBounded3).2).trans (bound_le_bound_prod hL w N' a)
  rw [((hL F).2.1 w (2 ^ n) (∏ b, N' b)).2.1, mul_assoc]
  rw [hmul] at ha
  calc 1 ≤ w.bound (2 ^ n) * (w.norm (P.value2 (c a)) * w.norm (P.value2 (g a))) := ha
    _ ≤ w.bound (2 ^ n) * (w.bound (∏ b, N' b) * w.norm (P.value2 (g a))) := by
      gcongr

end ArithmeticCore.Complete2.LocalWeilBoundReduction
