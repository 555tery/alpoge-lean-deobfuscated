/- Reading edition
Proves that simultaneous scaled row additions on disjoint row pairs preserve frames and
commute with applying a ring homomorphism to matrix entries.
-/

import P.NumberFields.S.SlopeEstimateDependencyReductionsPart2

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone

namespace RowShearEstimates

variable {p : ℕ} [Fact p.Prime]

theorem is_frame_add_scaled_rows {𝒜 σ B : Type} [Fintype σ] [DecidableEq σ] [Fintype B] {top bot : B → σ}
    (hinj : Function.Injective (Sum.elim top bot)) (s : ResidueClosureWittVectors p) {M : Matrix σ 𝒜 (ResidueClosureWittVectors p)} (hM : IsFrame2 M) :
    IsFrame2 (inverseBasisMatrix top bot s M) := by
  have hsep : ∀ β β', bot β' ≠ top β := fun β β' h => Sum.inl_ne_inr (hinj h.symm)
  unfold IsFrame2 at hM ⊢
  rw [Fintype.linearIndependent_iff] at hM ⊢
  intro g hg
  set s₀ := s.coeff 0
  set g' : σ → PrimeCoordinates.PrimeFieldClosure p := fun γ => g γ + ∑ β, if bot β = γ then g (top β) * s₀ else 0 with hg'
  have key : ∑ γ, g' γ • (fun l => (M γ l).coeff 0) = 0 := by
    rw [← hg]
    funext l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, inverseBasisMatrix, hg']
    simp only [← WittVector.constantCoeff_apply, map_add, map_sum, apply_ite WittVector.constantCoeff, map_mul,
      map_zero]
    simp only [WittVector.constantCoeff_apply, add_mul, mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum,
      mul_ite, ite_mul, mul_zero, zero_mul]
    congr 1
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [s₀]
    ring
  have h0 := hM g' key
  have htop : ∀ β, g (top β) = 0 := fun β => by
    have := h0 (top β)
    simpa [hg', hsep β] using this
  intro γ
  have := h0 γ
  simpa [hg', htop] using this

theorem map_rowShear_eq_addScaledRows {R 𝒜 σ B : Type} [CommRing R] [Fintype 𝒜] [Fintype B] [DecidableEq σ] (f : R →+* ResidueClosureWittVectors p)
    (top bot : B → σ) (c : R) (w : σ → 𝒜 → R) :
    (Matrix.of fun α l => f (addRowsWithCoefficients top bot (fun _ => c) w α l)) =
      inverseBasisMatrix top bot (f c) (Matrix.of fun α l => f (w α l)) := by
  ext α l
  simp [addRowsWithCoefficients, inverseBasisMatrix, map_add, map_sum, apply_ite f, map_mul]

end RowShearEstimates

theorem row_shear_reduction : RowShearReduction := by
  intro hMost hAssume hReduced A n S 𝒜 σ _ _ _ _ B _ Z w a top bot k R H N z C s e p m X T μ hinj hint hμ hsN hH hX hT hrep
  refine (hMost S).mono ((hMost S).and hrep (hReduced S C s X T hsN hH hX hT)) le_rfl ?_
  rintro P hP ⟨⟨hfr, hFrameAux⟩, hCont, hunit, hReductionBound⟩
  have hScaledRowsFrame : IsFrame2 (inverseBasisMatrix top bot (P.2 s) (Matrix.of fun α l => P.2 (w α l))) :=
    RowShearEstimates.is_frame_add_scaled_rows hinj _ hfr
  have hTransformedCondition : IsFrameAtPrime P (addRowsWithCoefficients top bot (fun _ => s) w) := by
    unfold IsFrameAtPrime
    rw [RowShearEstimates.map_rowShear_eq_addScaledRows]
    exact hScaledRowsFrame
  refine ⟨hTransformedCondition, fun E hE => ?_⟩
  have hU := hE.1
  have cont := S.cont P hP
  set M : Matrix σ 𝒜 (ResidueClosureWittVectors P.1) := Matrix.of fun α l => P.2 (w α l) with hM
  set y : Fin k → (A.upper_companion P).M.F := fun v => S.ξ P.1 E (inverseBasisMatrix top bot ((N v : ℤ) : ResidueClosureWittVectors P.1) M) a with hyDef
  set Y := S.ξ P.1 E (inverseBasisMatrix top bot (P.2 s) M) a with hY6
  have hy : ∀ v, S.point2 (addRowsWithCoefficients top bot (fun _ => (N v : A.CoordPolynomial)) w) a P E = y v := fun v => by
    simp only [hyDef, IntervalDimensionModel.point2, RowShearEstimates.map_rowShear_eq_addScaledRows, map_intCast, hM]
  have hY : S.point2 (addRowsWithCoefficients top bot (fun _ => s) w) a P E = Y := by
    simp only [hY6, IntervalDimensionModel.point2, RowShearEstimates.map_rowShear_eq_addScaledRows, hM]
  have hScaledImageEq : S.point2 (addRowsWithCoefficients top bot (fun _ => s) w) ((k : ℝ≥0) • a) P E = (k : ℝ≥0) • Y := by
    simp only [hY6, IntervalDimensionModel.point2, RowShearEstimates.map_rowShear_eq_addScaledRows, hM]
    exact cont.spanningFamily.smul _ _ _ _ hU hScaledRowsFrame
  set r := hRelation3 S a 0 with hrDef
  have hNormYEq : norm2 Y = r := hY ▸ ((hAssume S P _ E hP hTransformedCondition hU).metric a a).2.1
  have hny : ∀ v, norm2 (y v) = r := fun v => hy v ▸ ((hAssume S P _ E hP (hFrameAux v).1 hU).metric a a).2.1
  have hNormXiEq : norm2 (S.ξ P.1 E M a) = r := ((hAssume S P w E hP hfr hU).metric a a).2.1
  have hu : ∀ v, dist (A.restrictValue P (z v)) (y v) ≤ e := fun v => hy v ▸ (hFrameAux v).2 E hE
  have hMappedNInjective : Function.Injective fun v => residueProjectivePoint (N v : ZMod P.1) := ElementaryShear.residue_point_injective.comp hCont
  have hGluedDistLe := (dist_and_norm_charPGlued_le (A.upper_companion P).mass P.1 hMappedNInjective (fun v => A.restrictValue P (z v)) y (wittResiduePoint (P.2 s))).1
  have hGluedNormLe := (dist_and_norm_charPGlued_le (A.upper_companion P).mass P.1 hMappedNInjective y y (wittResiduePoint (P.2 s))).2
  set h := perfectFieldFiltration P.1 (fun v => residueProjectivePoint (N v : ZMod P.1)) y (wittResiduePoint (P.2 s)) with hh
  have hContEstimate := cont.saturated_of_lift_base E M a top bot k N y (P.2 s) hU hfr hinj hint hCont hunit
  have hd : ∀ v, dist (y v) (S.ξ P.1 E (inverseBasisMatrix top bot (N v : ResidueClosureWittVectors P.1) M) a) = 0 := fun v => dist_self _
  simp only [hd, sub_zero, hNormXiEq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hContEstimate
  have hip : k * r ^ 2 - μ ≤ pairing2 h Y := by nlinarith
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hNormHLe : norm2 h ≤ k * r := hGluedNormLe.trans_eq (by simp [hny])
  have hDistScaledYLe : dist h ((k : ℝ≥0) • Y) ≤ √(2 * k * μ) := by
    apply Real.le_sqrt_of_sq_le
    rw [MetricCone.dist_sq_eq_norm_sq_sub_inner, MetricCone.normOf_smul, MetricCone.inner_smul_right2, hNormYEq, NNReal.coe_natCast]
    have := pow_le_pow_left₀ (normOf_nonneg h) hNormHLe 2
    nlinarith
  have hsum : ∑ v, dist (A.restrictValue P (z v)) (y v) ≤ k * e :=
    (Finset.sum_le_sum fun v _ => hu v).trans_eq (by simp)
  rw [hScaledImageEq]
  calc dist (A.restrictValue P (C.eval2 s)) ((k : ℝ≥0) • Y)
      ≤ dist (A.restrictValue P (C.eval2 s)) (perfectFieldFiltration P.1 (fun v => residueProjectivePoint (N v : ZMod P.1)) (fun v => A.restrictValue P (z v))
          (wittResiduePoint (P.2 s))) +
        dist (perfectFieldFiltration P.1 (fun v => residueProjectivePoint (N v : ZMod P.1)) (fun v => A.restrictValue P (z v)) (wittResiduePoint (P.2 s))) h +
        dist h ((k : ℝ≥0) • Y) := dist_triangle4 _ _ _ _
    _ ≤ k * e + √(4 * (k * R) * S.η) + √(2 * k * μ) := by linarith

end ArithmeticCore.NumberFields.SlopeEstimates
