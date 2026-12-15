/- Reading edition
Constructs a finite coloring that excludes controlled pairs of distinct directions when
polynomial evaluations are relatively close and every cluster point is rigid.
-/

import P.ExplicitBounds.T.TowerCountingReductionFramework
import P.ExplicitBounds.D.DirectionalDerivativesAndFloorCells

section

noncomputable section
namespace ArithBounds.CountingFieldsBounds2.TowerConstants2
open ArithmeticCore ArithmeticCore.V ArithmeticCore.V.ArithmeticRigidity MvPolynomial
open ArithmeticCore.V.ArithmeticRigidity (segmentPoint PadicDirectionalDerivativeBound)
open Fintype (card)

namespace RigidClusterColoring

theorem segmentPoint_sub_direction {σ R : Type} [Fintype σ] [CommRing R] (e v v' : σ → R)
    (f : MvPolynomial σ ℤ) :
    segmentPoint e (v - v') f = segmentPoint e v f - segmentPoint e v' f := by
  simp [segmentPoint, sub_mul, Finset.sum_sub_distrib]

theorem segmentPoint_zero_of_padic_bound {σ : Type} [Fintype σ] {M : ℕ} {e v : σ → ℚ} {f : MvPolynomial σ ℤ}
    (h : PadicDirectionalDerivativeBound M e v f) (h0 : aeval e f = 0) : segmentPoint e v f = 0 := by
  have := Fact.mk Nat.prime_two
  have h2 := h 2 Nat.prime_two
  rw [h0, padicNorm.zero, zero_mul] at h2
  exact padicNorm.zero_of_padicNorm_eq_zero (le_antisymm h2 (padicNorm.nonneg _))

theorem transfer_relative_derivative_bound {c ρ : ℕ} {η L approxValue A comparisonValue : ℝ} (hc : 0 < c) (hρ :
    0 < ρ) (hη : 4 * c * ρ * η ≤ 1)
    (h1 : 4 * c * |approxValue| ≤ |comparisonValue|) (h2 : |L - approxValue| ≤ 2 * ρ * |A - comparisonValue|)
        (h3 : |A - comparisonValue| ≤ η * |A|) :
    c * |L| ≤ |A| := by
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hOneLeRho : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hOneLeCRho : (1 : ℝ) ≤ c * ρ := one_le_mul_of_one_le_of_one_le hc1 hOneLeRho
  have hAbsANonneg := abs_nonneg A
  have hEtaLeQuarter : η ≤ 1 / 4 := by
    by_contra h0
    have h : 1 / 4 < η := lt_of_not_ge h0
    have : (4 : ℝ) * η ≤ 4 * (c * ρ) * η := by nlinarith
    nlinarith
  have hEtaMulAbsA : η * |A| ≤ |A| / 4 := by nlinarith
  have hAbsTriangle : |comparisonValue| ≤ |A| + |A - comparisonValue| :=
    abs_le.2 ⟨by linarith [neg_abs_le A, le_abs_self (A - comparisonValue)], by
        linarith [le_abs_self A, neg_abs_le (A - comparisonValue)]⟩
  have hAbsLTriangle : |L| ≤ |approxValue| + |L - approxValue| :=
    abs_le.2 ⟨by linarith [neg_abs_le approxValue, neg_abs_le (L - approxValue)], by
        linarith [le_abs_self approxValue, le_abs_self (L - approxValue)]⟩
  have hFourCMulAbsBound : 4 * (c * |approxValue|) ≤ |A| + |A| / 4 := by linarith
  have hScaledErrorBound : c * |L - approxValue| ≤ |A| / 2 := by
    calc (c : ℝ) * |L - approxValue| ≤ c * (2 * ρ * (η * |A|)) := by gcongr; exact h2.trans (by gcongr)
      _ = (4 * c * ρ * η) * |A| / 2 := by ring
      _ ≤ 1 * |A| / 2 := by gcongr
      _ = |A| / 2 := by ring
  have hScaledIneq := mul_le_mul_of_nonneg_left hAbsLTriangle (by positivity : (0 : ℝ) ≤ c)
  nlinarith

end RigidClusterColoring

theorem rigid_cluster_coloring : RigidClusterColoring := by
  intro c M k ρ σ Φ _ _ ξ η e hc hρ hη hGenAux hApproxDist
  classical
  set y : Option (Fin k) × σ → ℚ := fun l => e l.1 l.2 with hy
  set K : ℕ := 4 * c * ρ with hK
  have hTwoKLt : 2 * K < 8 * c * ρ + 1 := by rw [hK]; ring_nf; omega
  let idx : ℚ → Fin (8 * c * ρ + 1) := fun t =>
    ⟨min (Int.toNat (⌊(4 * c : ℚ) * t⌋ + K)) (2 * K), lt_of_le_of_lt (min_le_right _ _) hTwoKLt⟩
  let ratio : (Option (Fin k) × σ → ℚ) → Φ → ℚ := fun w i =>
    segmentPoint y w (rename (Prod.mk (none : Option (Fin k))) (ξ i)) / aeval y
        (rename (Prod.mk (none : Option (Fin k))) (ξ i))
  let eqv : (Φ → Fin (8 * c * ρ + 1)) ≃ Fin ((8 * c * ρ + 1) ^ card Φ) :=
    Fintype.equivFinOfCardEq (by simp)
  refine ⟨fun w => eqv fun i => idx (ratio w i), ?_⟩
  rintro ⟨v, v', hVNe, hcol, hsym⟩
  set d := v - v' with hd
  have hA : ∀ (j : Option (Fin k)) (f : MvPolynomial σ ℤ), aeval y (rename (Prod.mk j) f) =
      aeval (e j) f := by
    intro j f; rw [aeval_rename]; rfl
  have hPolyAux : ∀ (j : Option (Fin k)) (f : MvPolynomial σ ℤ),
      segmentPoint y d (rename (Prod.mk j) f) = segmentPoint (e j) (fun l => d (j, l)) f := by
    intro j f; rw [CountingFieldsBounds2.DirectionalDerivativeFloorCells.segment_point_rename_of_injective
        (Prod.mk_right_injective j)]; rfl
  have hSegmentZero : ∀ p, aeval y (clusterPolynomials k ξ p) = 0 → segmentPoint y d (clusterPolynomials k ξ p) = 0 :=
    fun p h0 => RigidClusterColoring.segmentPoint_zero_of_padic_bound (hsym p).1 h0
  have hdiff : ∀ p, |segmentPoint y d (clusterPolynomials k ξ p)| ≤
      2 * ρ * |aeval y (clusterPolynomials k ξ p)| := by
    intro p
    by_cases h0 : aeval y (clusterPolynomials k ξ p) = 0
    · rw [hSegmentZero p h0, h0]; simp
    · obtain ⟨hSymLeft2, hSymRight2⟩ := (hsym p).2 h0
      rw [hd, RigidClusterColoring.segmentPoint_sub_direction]
      calc |segmentPoint y v (clusterPolynomials k ξ p) - segmentPoint y v' (clusterPolynomials k ξ p)|
          ≤ |segmentPoint y v (clusterPolynomials k ξ p)| + |segmentPoint y v' (clusterPolynomials k ξ p)| := abs_sub _ _
        _ ≤ 2 * ρ * |aeval y (clusterPolynomials k ξ p)| := by linarith
  have hSegmentBound : ∀ i, 4 * c * |segmentPoint y d (rename (Prod.mk (none : Option (Fin k))) (ξ i))| ≤
      |aeval y (rename (Prod.mk (none : Option (Fin k))) (ξ i))| := by
    intro i
    have hs : clusterPolynomials k ξ (Sum.inl (none, i)) =
        rename (Prod.mk (none : Option (Fin k))) (ξ i) := rfl
    by_cases h0 : aeval y (rename (Prod.mk (none : Option (Fin k))) (ξ i)) = 0
    · rw [← hs] at h0 ⊢; rw [hSegmentZero _ h0, h0]; simp
    · obtain ⟨hSymLeft2, hSymRight2⟩ := (hsym (Sum.inl (none, i))).2 (hs ▸ h0)
      rw [hs] at hSymLeft2 hSymRight2
      set f := rename (Prod.mk (none : Option (Fin k))) (ξ i) with hf
      have hpos : 0 < |aeval y f| := abs_pos.2 h0
      have hr : ∀ w, |segmentPoint y w f| ≤ ρ * |aeval y f| → |ratio w i| ≤ ρ := by
        intro w hw
        show |segmentPoint y w f / aeval y f| ≤ ρ
        rw [abs_div, div_le_iff₀ hpos]; exact hw
      have hidx : idx (ratio v i) = idx (ratio v' i) := congrFun (eqv.injective hcol) i
      have hScaledAux := CountingFieldsBounds2.DirectionalDerivativeFloorCells.abs_sub_lt_inv_of_same_floor_cell (c := 4 * c) (B := ρ)
          (K := K)
        (by positivity) (le_of_eq (by rw [hK]; push_cast; ring)) (hr v hSymLeft2) (hr v' hSymRight2)
            (congrArg Fin.val hidx)
      have hLr : segmentPoint y d f = aeval y f * (ratio v i - ratio v' i) := by
        rw [hd, RigidClusterColoring.segmentPoint_sub_direction, mul_sub]
        show _ = aeval y f * (segmentPoint y v f / aeval y f) - aeval y f * (segmentPoint y v' f / aeval y f)
        rw [mul_div_cancel₀ _ h0, mul_div_cancel₀ _ h0]
      rw [hLr, abs_mul]
      have h4 : (0 : ℚ) < 4 * c := by positivity
      calc (4 * c : ℚ) * (|aeval y f| * |ratio v i - ratio v' i|) ≤
            4 * c * (|aeval y f| * (1 / (4 * c))) := by
            gcongr
        _ = |aeval y f| := by field_simp
  have hsize : ∀ (j : Option (Fin k)) (i : Φ), (c : ℚ) * |segmentPoint (e j) (fun l => d (j, l)) (ξ i)| ≤
      |aeval (e j) (ξ i)| := by
    rintro (_ | j) i
    · have h := hSegmentBound i
      rw [hPolyAux, hA] at h
      have : (c : ℚ) * |segmentPoint (e none) (fun l => d (none, l)) (ξ i)| ≤
          4 * c * |segmentPoint (e none) (fun l => d (none, l)) (ξ i)| := by
        have := abs_nonneg (segmentPoint (e none) (fun l => d (none, l)) (ξ i))
        nlinarith
      linarith
    · have h1 := hSegmentBound i
      have h2 := hdiff (Sum.inr (j, i))
      have hs : clusterPolynomials k ξ (Sum.inr (j, i)) =
          rename (Prod.mk (some j)) (ξ i) - rename (Prod.mk (none : Option (Fin k))) (ξ i) := rfl
      rw [hs, CountingFieldsBounds2.DirectionalDerivativeFloorCells.segmentPoint_sub, map_sub, hPolyAux, hPolyAux, hA, hA] at h2
      rw [hPolyAux, hA] at h1
      have h3 := hApproxDist j i
      generalize segmentPoint (e (some j)) (fun l => d (some j, l)) (ξ i) = L at h2 ⊢
      generalize segmentPoint (e none) (fun l => d (none, l)) (ξ i) = approxValue at h1 h2
      generalize aeval (e (some j)) (ξ i) = A at h2 h3 ⊢
      generalize aeval (e none) (ξ i) = comparisonValue at h1 h2 h3
      have hFourCMulAbsLe : 4 * (c : ℝ) * |(approxValue : ℝ)| ≤ |(comparisonValue : ℝ)| := by exact_mod_cast h1
      have h2' : |(L : ℝ) - approxValue| ≤ 2 * ρ * |(A : ℝ) - comparisonValue| := by exact_mod_cast h2
      have hAbsDiffBound : |(A : ℝ) - comparisonValue| ≤ η * |(A : ℝ)| := by exact_mod_cast h3
      have := RigidClusterColoring.transfer_relative_derivative_bound hc hρ hη hFourCMulAbsLe h2' hAbsDiffBound
      exact_mod_cast this
  have hDSliceZero : ∀ j, (fun l => d (j, l)) = 0 := by
    intro j
    apply hGenAux j
    intro i
    refine ⟨hsize j i, fun q hq => ?_⟩
    have h := (hsym (Sum.inl (j, i))).1 q hq
    have hs : clusterPolynomials k ξ (Sum.inl (j, i)) = rename (Prod.mk j) (ξ i) := rfl
    rw [hs, hPolyAux, hA] at h
    exact h
  exact hVNe (sub_eq_zero.1 (funext fun l => congrFun (hDSliceZero l.1) l.2))

end ArithBounds.CountingFieldsBounds2.TowerConstants2
