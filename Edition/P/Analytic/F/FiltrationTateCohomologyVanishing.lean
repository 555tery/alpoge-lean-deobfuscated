/- Reading edition
Proves both Tate cohomology groups of a cyclic action vanish on a complete separated
filtered group when graded pieces satisfy norm and difference lifting conditions, via
successive approximation.
-/

import Mathlib
import P.Analytic.C.CyclicTateCohomologyQuotient
import P.Analytic.C.CyclicCohomologyNormSumIdentities

namespace Deduction2

namespace RayNormReciprocity

namespace NormIndex

namespace CyclicFiltration

open scoped TensorProduct

open NumberField NumberField.InfinitePlace

open Deduction2.RayNormReciprocity.CyclicCohomology

private theorem pow_apply_mem_of_stable {X : Type*} [AddCommGroup X] (σ : AddMonoid.End X)
    (filtration8 : ℕ → AddSubgroup X) (hSigmaStable : ∀ r x, x ∈ filtration8 r → σ x ∈ filtration8 r) (r i : ℕ) (y : X)
    (hy : y ∈ filtration8 r) : (σ ^ i) y ∈ filtration8 r := by
  induction i generalizing y with
  | zero => rw [pow_zero]; exact hy
  | succ i ih => rw [pow_succ]; exact ih (σ y) (hSigmaStable r y hy)

private theorem normSum_mem_of_stable {X : Type*} [AddCommGroup X] (σ : AddMonoid.End X) (n : ℕ)
    (filtration8 : ℕ → AddSubgroup X) (hSigmaStable : ∀ r x, x ∈ filtration8 r → σ x ∈ filtration8 r) (r : ℕ) (y : X)
    (hy : y ∈ filtration8 r) : normSumEnd σ n y ∈ filtration8 r := by
  have e : normSumEnd σ n y = ∑ i ∈ Finset.range n, (σ ^ i) y := by
    unfold normSumEnd; exact AddMonoidHom.finsetSum_apply _ _ _
  rw [e]
  exact AddSubgroup.sum_mem _ (fun i _ => pow_apply_mem_of_stable σ filtration8 hSigmaStable r i y hy)

private theorem surjective_of_successive_approx {X : Type*} [AddCommGroup X] (filtration8 : ℕ → AddSubgroup X)
    (T : AddMonoid.End X) (K : AddSubgroup X) (hTStable : ∀ r y, y ∈ filtration8 r → T y ∈ filtration8 r) (hTK : ∀ y, T y ∈ K)
    (hsep : ∀ x, (∀ r, x ∈ filtration8 r) → x = 0)
    (hcomp : ∀ y : ℕ → X, (∀ r, y r ∈ filtration8 r) →
      ∃ s, ∀ r, s - ∑ i ∈ Finset.range r, y i ∈ filtration8 r)
    (step : ∀ r x, x ∈ filtration8 r → x ∈ K → ∃ y ∈ filtration8 r, x - T y ∈ filtration8 (r + 1))
    (htop : filtration8 0 = ⊤) (x : X) (hx : x ∈ K) : ∃ s, T s = x := by
  classical
  let f : ℕ → X → X := fun r z =>
    if h : z ∈ filtration8 r ∧ z ∈ K then Classical.choose (step r z h.1 h.2) else 0
  let xs : ℕ → X := fun r => Nat.rec (motive := fun _ => X) x (fun r z => z - T (f r z)) r
  let orbitSeq : ℕ → X := fun r => f r (xs r)
  have hXsZero : xs 0 = x := rfl
  have hXsSucc : ∀ r, xs (r + 1) = xs r - T (orbitSeq r) := fun r => rfl
  have hf : ∀ r (h : xs r ∈ filtration8 r ∧ xs r ∈ K),
      orbitSeq r = Classical.choose (step r (xs r) h.1 h.2) := fun r h => dif_pos h
  have hmem : ∀ r, xs r ∈ filtration8 r ∧ xs r ∈ K := by
    intro r
    induction r with
    | zero => exact ⟨by rw [htop]; exact AddSubgroup.mem_top _, hx⟩
    | succ r ih =>
      have hspec := Classical.choose_spec (step r (xs r) ih.1 ih.2)
      rw [hXsSucc, hf r ih]
      exact ⟨hspec.2, K.sub_mem ih.2 (hTK _)⟩
  have hy : ∀ r, orbitSeq r ∈ filtration8 r := by
    intro r
    rw [hf r (hmem r)]
    exact (Classical.choose_spec (step r (xs r) (hmem r).1 (hmem r).2)).1
  have hsum : ∀ r, xs r = x - T (∑ i ∈ Finset.range r, orbitSeq i) := by
    intro r
    induction r with
    | zero => rw [hXsZero, Finset.sum_range_zero, map_zero, sub_zero]
    | succ r ih => rw [hXsSucc, ih, Finset.sum_range_succ, map_add]; abel
  obtain ⟨s, hs⟩ := hcomp orbitSeq hy
  refine ⟨s, ?_⟩
  have h0 : x - T s = 0 := by
    apply hsep
    intro r
    have e : x - T s = xs r - T (s - ∑ i ∈ Finset.range r, orbitSeq i) := by
      rw [hsum r, map_sub]; abel
    rw [e]
    exact (filtration8 r).sub_mem (hmem r).1 (hTStable r _ (hs r))
  exact (sub_eq_zero.mp h0).symm

theorem trivial_tate_cohomology_of_filtration {X : Type*} [AddCommGroup X] (σ : AddMonoid.End X)
    (n : ℕ) (hσ : σ ^ n = 1) (filtration8 : ℕ → AddSubgroup X) (hanti : ∀ r, filtration8 (r + 1) ≤ filtration8 r)
    (htop : filtration8 0 = ⊤) (hSigmaStable : ∀ r x, x ∈ filtration8 r → σ x ∈ filtration8 r)
    (hsep : ∀ x, (∀ r, x ∈ filtration8 r) → x = 0)
    (hcomp : ∀ y : ℕ → X, (∀ r, y r ∈ filtration8 r) →
      ∃ s, ∀ r, s - ∑ i ∈ Finset.range r, y i ∈ filtration8 r)
    (hLift16 : ∀ r x, x ∈ filtration8 r → σ x - x ∈ filtration8 (r + 1) → ∃ y ∈ filtration8 r, x - normSumEnd σ n y ∈ filtration8 (r + 1))
    (g1 : ∀ r x, x ∈ filtration8 r → normSumEnd σ n x ∈ filtration8 (r + 1) →
      ∃ y ∈ filtration8 r, x - (y - σ y) ∈ filtration8 (r + 1)) :
    Nat.card (FixedPointsModNorm σ n) = 1 ∧ Nat.card (oddTateCohomology σ n) = 1 := by
  have hInvariant : ∀ r y, y ∈ filtration8 r → normSumEnd σ n y ∈ filtration8 r := normSum_mem_of_stable σ n filtration8 hSigmaStable
  constructor
  · have key : ∀ z : (1 - σ).ker, (z : X) ∈ (normSumEnd σ n).range := by
      intro z
      obtain ⟨s, hs⟩ := surjective_of_successive_approx filtration8 (normSumEnd σ n) (1 - σ).ker hInvariant
        (fun y => range_normSumEnd_le_ker_one_sub σ n hσ (AddMonoidHom.mem_range.mpr ⟨y, rfl⟩)) hsep hcomp
        (fun r w hw hwK => hLift16 r w hw (by
          have h1 : w - σ w = 0 := AddMonoidHom.mem_ker.mp hwK
          have h2 : σ w - w = 0 := by rw [← neg_sub, h1, neg_zero]
          rw [h2]; exact zero_mem _)) htop z z.2
      exact AddMonoidHom.mem_range.mpr ⟨s, hs⟩
    have hz : ∀ q : FixedPointsModNorm σ n, q = 0 := by
      intro q
      refine QuotientAddGroup.induction_on (C := fun q => q = (0 : FixedPointsModNorm σ n)) q ?_
      intro z
      exact (QuotientAddGroup.eq_zero_iff z).mpr (AddSubgroup.mem_addSubgroupOf.mpr (key z))
    have : Subsingleton (FixedPointsModNorm σ n) := ⟨fun a b => (hz a).trans (hz b).symm⟩
    exact Nat.card_of_subsingleton (0 : FixedPointsModNorm σ n)
  · have hDf : ∀ r y, y ∈ filtration8 r → (1 - σ) y ∈ filtration8 r := by
      intro r y hy
      show y - σ y ∈ filtration8 r
      exact (filtration8 r).sub_mem hy (hSigmaStable r y hy)
    have key : ∀ z : (normSumEnd σ n).ker, (z : X) ∈ (1 - σ).range := by
      intro z
      obtain ⟨s, hs⟩ := surjective_of_successive_approx filtration8 (1 - σ) (normSumEnd σ n).ker hDf
        (fun y => range_one_sub_le_ker_normSumEnd σ n hσ (AddMonoidHom.mem_range.mpr ⟨y, rfl⟩)) hsep hcomp
        (fun r w hw hwK => g1 r w hw (by
          have h1 : normSumEnd σ n w = 0 := AddMonoidHom.mem_ker.mp hwK
          rw [h1]; exact zero_mem _))
        htop z z.2
      exact AddMonoidHom.mem_range.mpr ⟨s, hs⟩
    have hz : ∀ q : oddTateCohomology σ n, q = 0 := by
      intro q
      refine QuotientAddGroup.induction_on (C := fun q => q = (0 : oddTateCohomology σ n)) q ?_
      intro z
      exact (QuotientAddGroup.eq_zero_iff z).mpr (AddSubgroup.mem_addSubgroupOf.mpr (key z))
    have : Subsingleton (oddTateCohomology σ n) := ⟨fun a b => (hz a).trans (hz b).symm⟩
    exact Nat.card_of_subsingleton (0 : oddTateCohomology σ n)

end CyclicFiltration

end NormIndex

end RayNormReciprocity

end Deduction2
