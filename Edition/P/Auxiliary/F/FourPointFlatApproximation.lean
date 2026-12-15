/- Reading edition
Constructs four planar reference points and derives a flat approximation for unit ball
labels when opposite distances nearly attain their prescribed total.
-/

module

public import P.Auxiliary.G.GeodesicValuationDistanceConvexity
public import P.Auxiliary.G.GeodesicExtensionOfFunctionals
import P.Auxiliary.G.GeodesicSlopeAndFourPointBound
import P.Auxiliary.A.ApproximateRightTriangleAndBarycenters

@[expose] public section

open Finset Filter Topology

namespace AuxiliaryTheory

theorem FourPointViolation.importedPlaneHeightTheorem {O : GrowthClass} (h : FourPointViolation O) : RealizableByFlat O := by
  obtain ⟨F, hF, hlt⟩ := h
  obtain ⟨Q, G, i, rfl, hG⟩ := F.exists_geodesic_embedding_of hF
  refine FourPointGeometry.realizable_by_flat_of_not_full_slope (fun hno => hlt.not_ge ?_) hG
  simpa only [TensorValuation.comap_d, G.d_comm (i 2) (i 3)] using hno.four_point_inequality (i 0) (i 1) (i 2) (i 3)

noncomputable def referencePoint (l : Fin 2 × Bool) : EuclideanPlane :=
  !₂[0, -3] + EuclideanSpace.single l.1 (if l.2 then 8 else -8)

private theorem referencePoint_horizontal (b : Bool) : referencePoint (0, b) = !₂[if b then 8 else -8, -3] := by
  ext i; fin_cases i <;> simp [referencePoint]

private theorem referencePoint_vertical (b : Bool) : referencePoint (1, b) = !₂[0, -3 + if b then 8 else -8] := by
  ext i; fin_cases i <;> simp [referencePoint]

private theorem referencePoint_injective : Function.Injective referencePoint := by
  rintro ⟨i, b⟩ ⟨j, c⟩ h
  have h0 := congrArg (· 0) h
  have h1 := congrArg (· 1) h
  fin_cases i <;> fin_cases j <;> cases b <;> cases c <;>
    first | rfl | (exfalso; revert h0 h1; norm_num [referencePoint])

private theorem one_lt_norm_referencePoint (l : Fin 2 × Bool) : 1 < ‖referencePoint l‖ := by
  refine lt_of_lt_of_le ?_ (PiLp.norm_apply_le (referencePoint l) 1)
  obtain ⟨i, b⟩ := l
  fin_cases i <;> cases b <;> norm_num [referencePoint]

private theorem dist_sq_referencePoint_cross (b c : Bool) : dist (referencePoint (1, b)) (referencePoint (0, c)) ^ 2 = 128 := by
  rw [referencePoint_horizontal, referencePoint_vertical, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  cases b <;> cases c <;> norm_num [Real.dist_eq]

private theorem referencePoint_translate_triangle (i : Fin 3) : referencePoint (![(0, false), (0, true), (1, true)] i) + !₂[0, 3] =
    (![!₂[-8, 0], !₂[8, 0], !₂[0, 8]] : Fin 3 → EuclideanPlane) i := by
  ext j; fin_cases i <;> fin_cases j <;> norm_num [referencePoint]

private theorem norm_referencePoint_le_eleven (l : Fin 2 × Bool) : ‖referencePoint l‖ ≤ 11 := by
  refine (norm_add_le ..).trans ?_
  have h := FourPointGeometry.plane_dist_le_sum_abs_sub 0 (-3) 0 0
  rw [show (!₂[0, 0] : EuclideanPlane) = 0 by ext i; fin_cases i <;> simp, dist_zero_right] at h
  rw [PiLp.norm_single]
  split_ifs <;> norm_num at h ⊢ <;> linarith

private theorem exists_flat_of_opposite_dist_bound {Λ Q : Type} (pos : Λ → EuclideanPlane) (e : Fin 2 × Bool →
    Λ) (he : ∀ l, pos (e l) = referencePoint l)
    (G : GeodesicValuation Q) (ι : Λ → Q) {δ ε : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hε : 0 ≤ ε) (hDeltaLe9 : 816 * δ ≤ ε ^ 2)
    (hd : ∀ p q : Λ, (∀ i b, (p, q) ≠ (e (i, b), e (i, !b))) → G.d (ι p) (ι q) ≤ dist (pos p) (pos q))
    (hs : 32 - δ ^ 2 / 32 ≤ ∑ i, G.d (ι (e (i, true))) (ι (e (i, false)))) :
    ∃ F' : Flat, (∀ O, G.AsympMonotone O → F'.AsympMonotone O) ∧ F'.PositivelyHomogeneous ∧
        ∀ (x : LabeledTensor Λ) (N : ℝ), x.supportLogLe N →
      (∀ v, ‖pos (x.y v)‖ ≤ 1) →
      F'.val { x with y := pos ∘ x.y } ≤ G.val { x with y := ι ∘ x.y } + (ε + 17 * δ) * N := by
  have hinj : Function.Injective e := fun l l' h => referencePoint_injective (by rw [← he, ← he, h])
  have hDistSqLe : ∀ b c, G.d (ι (e (1, b))) (ι (e (0, c))) ^ 2 ≤ 128 := fun b c => by
    rw [← dist_sq_referencePoint_cross b c, ← he, ← he]
    refine pow_le_pow_left₀ (G.d_nonneg ..) (hd _ _ fun i b' h => ?_) 2
    have h1 := congrArg Prod.fst (hinj (congrArg Prod.fst h))
    have h0 := congrArg Prod.fst (hinj (congrArg Prod.snd h))
    exact one_ne_zero (α := Fin 2) (h1.trans h0.symm)
  rw [Fin.sum_univ_two, G.d_comm] at hs
  obtain ⟨r, hr, θ, hθ, hab, hq, hTriangleDerivative, hTriangleEstimate⟩ :=
      FourPointGeometry.exists_approx_right_triangle G _ _ _ _ hδ hδ1 (hDistSqLe true false) (hDistSqLe true true)
    (hDistSqLe false false) (hDistSqLe false true) hs
  obtain ⟨F', hOneLeF, hNormSq, hFlatBound⟩ := G.exists_flat_of_geodesic_deriv _ _ _ r θ hr hθ hab hq
      hTriangleDerivative _ _ _ !₂[0, 3] rfl rfl rfl (by simp)
  refine ⟨F', hNormSq, hOneLeF, fun x N hN hx => ?_⟩
  choose l hl hOneLe23 hLogHeight2 using fun v => FourPointGeometry.exists_triangle_weights_of_norm_le_one _ (hx v)
  have h1 := hFlatBound { x with y := ι ∘ x.y } N ε l hN hε (fun v => ⟨hl v, hOneLe23 v⟩) fun v => by
    refine (FourPointGeometry.weighted_sq_dist_difference_le (R := 12) (hl v) (hOneLe23 v) hTriangleEstimate (fun _ =>
        G.d_nonneg ..) (fun i => ?_) fun i => ?_).trans
      (by linarith)
    · rw [hLogHeight2, ← referencePoint_translate_triangle, dist_add_right, ← he]
      refine le_of_eq_of_le ?_ (hd _ _ fun j b h => ?_)
      · fin_cases i <;> rfl
      · exact (one_lt_norm_referencePoint (j, b)).not_ge (by rw [← he, ← (Prod.mk.inj h).1]; exact hx v)
    · rw [hLogHeight2, ← referencePoint_translate_triangle, dist_add_right]
      exact (dist_le_norm_add_norm ..).trans ((add_le_add (hx v) (norm_referencePoint_le_eleven _)).trans (by norm_num))
  rw [add_mul, ← add_assoc]
  refine le_trans (F'.val_le_of_close (x := { x with y := _ }) hN (pos ∘ x.y) (by linarith) fun v => ?_)
    (add_le_add h1 le_rfl)
  rw [F'.distEq, ← dist_add_right _ _ !₂[0, 3], sub_add_cancel, Function.comp_apply, ← hLogHeight2]
  exact FourPointGeometry.dist_weighted_sums_le (hl v) (hOneLe23 v) hTriangleEstimate

theorem exists_gap_for_flat_approximation (κ : ℝ) (hκ : 0 < κ) : ∃ γ > 0, ∀ (Λ : Type) (pos : Λ → EuclideanPlane) (e : Fin 2 × Bool → Λ),
    (∀ l, pos (e l) = referencePoint l) → ∀ (O : GrowthClass) (G : TensorValuation Λ), G.AsympMonotone O →
      (∀ p q : Λ, (∀ i b, (p, q) ≠ (e (i, b), e (i, !b))) → G.d p q ≤ dist (pos p) (pos q)) →
      32 - γ ≤ ∑ i, G.d (e (i, true)) (e (i, false)) →
      ∃ F' : Flat, F'.AsympMonotone O ∧ F'.PositivelyHomogeneous ∧ ∀ (x : LabeledTensor Λ) (N : ℝ), x.supportLogLe N →
          (∀ v, ‖pos (x.y v)‖ ≤ 1) →
        F'.val { x with y := pos ∘ x.y } ≤ G.val x + κ * N := by
  obtain ⟨δ, hδ, hδ1, hδ2, hDeltaLeSquare⟩ : ∃ δ > (0 : ℝ), δ ≤ 1 / 2 ∧ δ ≤ κ / 34 ∧ δ ≤ (κ / 2) ^ 2 / 816 :=
    ⟨min (1 / 2) (min (κ / 34) ((κ / 2) ^ 2 / 816)), by positivity, min_le_left .., le_min_iff.1 (min_le_right ..)⟩
  refine ⟨δ ^ 2 / 32, by positivity, fun Λ pos e he O G hG hd hs => ?_⟩
  obtain ⟨Q, G', ι, rfl, hG'⟩ := G.exists_geodesic_embedding_of hG
  simp only [TensorValuation.comap_d] at hd hs
  obtain ⟨F', h1, h2, h3⟩ := exists_flat_of_opposite_dist_bound pos e he G' ι hδ hδ1 (half_pos hκ).le (by linarith) hd hs
  refine ⟨F', h1 O hG', h2, fun x N hN hx => (h3 x N hN hx).trans (add_le_add le_rfl ?_)⟩
  obtain ⟨A, -, hA⟩ := hN
  exact mul_le_mul_of_nonneg_right (by linarith) ((sum_nonneg fun v _ => Real.log_natCast_nonneg _).trans hA)

end AuxiliaryTheory
