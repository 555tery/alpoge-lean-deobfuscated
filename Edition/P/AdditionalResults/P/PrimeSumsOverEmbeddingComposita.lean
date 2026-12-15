/- Reading edition
Bounds the degree of the compositum of two embedded fields and combines height and
coordinate hypotheses to estimate sums of logarithms of primes.
-/

import Mathlib
import P.AdditionalResults.L.LegendreArithmeticReductionStatements
import P.AdditionalResults.L.LocalEstimatesForLambdaRadicals

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.F.PrimeSumReduction

open NumberField IsDedekindDomain

noncomputable section

theorem finrank_fieldRange {E L : Type} [Field E] [Field L] [CharZero E] [CharZero L]
    (f : E →+* L) : Module.finrank ℚ f.toRatAlgHom.fieldRange = Module.finrank ℚ E :=
  ((AlgEquiv.ofInjectiveField f.toRatAlgHom).toLinearEquiv.finrank_eq).symm

theorem compositum_finrank_le_sq {E L : Type} [Field E] [Field L] [NumberField E] [CharZero L]
    (ι τ : E →+* L) : Module.finrank ℚ (AuxVar2 ι τ) ≤ Module.finrank ℚ E ^ 2 := by
  have h := IntermediateField.finrank_sup_le ι.toRatAlgHom.fieldRange τ.toRatAlgHom.fieldRange
  rw [finrank_fieldRange, finrank_fieldRange] at h
  unfold AuxVar2
  rw [sq]
  exact h

theorem map_affine_height_coordinates {E F : Type} [Field E] [Field F] (φ : E →+* F) (y : Fin 5 → E) :
    (fun i => φ (G.affineHeightCoordinates y i)) = G.affineHeightCoordinates (fun i => φ (y i)) := by
  funext i
  fin_cases i <;> simp [G.affineHeightCoordinates]

theorem affine_height_coordinates_ne_zero {E : Type} [Field E] (y : Fin 5 → E) : G.affineHeightCoordinates y ≠ 0 := by
  intro h
  have := congrFun h 0
  simp [G.affineHeightCoordinates] at this

theorem prime_log_sum_le_for_embedding_pair (core7 : Core.Core) (heightBound4 : G.JointHeightBound) (hGrowthIff : G.CoordinateConditionsEmbeddingIff)
    {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L] (ι τ : E →+* L)
    (hyPos : Fin 5 → E) (hGrowth36 : Good hyPos) (ht : τ (hyPos 0) ≠ ι (hyPos 0)) (extDegree : ℕ) (hFieldLe2 : 1024 ≤ extDegree)
    (hh : ¬ affineHeight2 (hyPos 0) ≤ (Core.towerBound4 extDegree : ℝ)) (hNotStep : ¬ Core.holdsAfterForwardStep hyPos (Core.towerBound4 extDegree)) (heightBound17 : ℝ)
    (hB : Height.logHeight (G.affineHeightCoordinates hyPos) / (Module.finrank ℚ E : ℝ) ≤ heightBound17)
    (P : Finset ℕ) (w0 : ℕ → HeightOneSpectrum (𝓞 (AuxVar2 ι τ))) (hinj : Set.InjOn w0 P)
    (hLogBound47 : ∀ p ∈ P, Real.log p ≤
      Real.log (Core.adicAbs2 (w0 p) (AuxVar2.right ι τ (hyPos 0) - AuxVar2.left ι τ (hyPos 0)))⁻¹)
    (hT : ∀ p ∈ P, ∀ k ≤ Core.towerBound4 extDegree,
      Core.TaylorCongruence (w0 p) (fun i => AuxVar2.left ι τ (hyPos i)) (fun i => AuxVar2.right ι τ (hyPos i)) k) :
    ∑ p ∈ P, Real.log p ≤
      (Module.finrank ℚ (AuxVar2 ι τ) : ℝ) * (2 * heightBound17 / extDegree + (Core.towerBound4 extDegree : ℝ)) := by
  classical
  set leftPts : Fin 5 → AuxVar2 ι τ := fun i => AuxVar2.left ι τ (hyPos i) with point_count_hypotheses_is_formula
  set rightPts : Fin 5 → AuxVar2 ι τ := fun i => AuxVar2.right ι τ (hyPos i) with hTransfer7
  have gy : Good leftPts := (hGrowthIff E (AuxVar2 ι τ) (AuxVar2.left ι τ) hyPos 0).1.mpr hGrowth36
  have hRightProp : Good rightPts := (hGrowthIff E (AuxVar2 ι τ) (AuxVar2.right ι τ) hyPos 0).1.mpr hGrowth36
  have ht' : rightPts 0 - leftPts 0 ≠ 0 := by
    intro h0
    apply ht
    have := congrArg Subtype.val (sub_eq_zero.mp h0)
    exact this
  have hFinrankPos2 : (0 : ℝ) < Module.finrank ℚ (AuxVar2 ι τ) := by exact_mod_cast Module.finrank_pos
  have hFinrankEPos : (0 : ℝ) < Module.finrank ℚ E := by exact_mod_cast Module.finrank_pos
  have hK : (0 : ℝ) < extDegree := by exact_mod_cast (show (0 : ℕ) < extDegree by omega)
  rcases core7 (AuxVar2 ι τ) leftPts rightPts gy hRightProp ht' extDegree hFieldLe2 with h1 | h1 | h1
  · exfalso; apply hh
    rwa [show leftPts 0 = AuxVar2.left ι τ (hyPos 0) from rfl, CyclicIsogenyBounds.G.affine_height_embedding_invariance] at h1
  · exfalso; exact hNotStep ((hGrowthIff E (AuxVar2 ι τ) (AuxVar2.left ι τ) hyPos _).2.mp h1)
  · have hS := h1 (P.image w0) (by
      intro w hw k hk
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hw
      exact hT p hp k hk)
    have hLeftApply := CyclicIsogenyBounds.G.normalized_height_embedding_invariant E (AuxVar2 ι τ) (AuxVar2.left ι τ) (Fin 6) (G.affineHeightCoordinates hyPos) (affine_height_coordinates_ne_zero hyPos)
    have hq3 := CyclicIsogenyBounds.G.normalized_height_embedding_invariant E (AuxVar2 ι τ) (AuxVar2.right ι τ) (Fin 6) (G.affineHeightCoordinates hyPos) (affine_height_coordinates_ne_zero hyPos)
    rw [map_affine_height_coordinates] at hLeftApply hq3
    have h4 := heightBound4 (AuxVar2 ι τ) leftPts rightPts
    have hLogHeightLe : Height.logHeight (Core.jointHeightCoordinates leftPts rightPts) / (Module.finrank ℚ (AuxVar2 ι τ) : ℝ) ≤ 2 * heightBound17 := by
      rw [div_le_iff₀ hFinrankPos2]
      have e1 : Height.logHeight (G.affineHeightCoordinates leftPts) =
          Height.logHeight (G.affineHeightCoordinates hyPos) / (Module.finrank ℚ E : ℝ) * Module.finrank ℚ (AuxVar2 ι τ) := by
        rw [← hLeftApply, div_mul_cancel₀ _ hFinrankPos2.ne']
      have e2 : Height.logHeight (G.affineHeightCoordinates rightPts) =
          Height.logHeight (G.affineHeightCoordinates hyPos) / (Module.finrank ℚ E : ℝ) * Module.finrank ℚ (AuxVar2 ι τ) := by
        rw [← hq3, div_mul_cancel₀ _ hFinrankPos2.ne']
      nlinarith
    have hsum : ∑ p ∈ P, Real.log p ≤ ∑ w ∈ P.image w0, Real.log (Core.adicAbs2 w (rightPts 0 - leftPts 0))⁻¹ := by
      rw [Finset.sum_image hinj]
      exact Finset.sum_le_sum hLogBound47
    rw [← Finset.sum_div] at hS
    rw [div_le_iff₀ hFinrankPos2] at hS
    have : Height.logHeight (Core.jointHeightCoordinates leftPts rightPts) / (Module.finrank ℚ (AuxVar2 ι τ) : ℝ) / (extDegree : ℝ) ≤
        2 * heightBound17 / extDegree := div_le_div_of_nonneg_right hLogHeightLe hK.le
    nlinarith

theorem sum_log_le_card_mul {Z : Type} [DecidableEq Z] (Ps : Finset ℕ) (g : ℕ → Z) (D : ℕ)
    (hD : (Ps.image g).card ≤ D) (B : ℝ) (hB0 : 0 ≤ B)
    (hB : ∀ z ∈ Ps.image g, ∑ p ∈ Ps with g p = z, Real.log p ≤ B) :
    ∑ p ∈ Ps, Real.log p ≤ D * B := by
  rw [← Finset.sum_fiberwise_of_maps_to (t := Ps.image g) (g := g)
    (fun p hp => Finset.mem_image_of_mem g hp)]
  calc _ ≤ ∑ _z ∈ Ps.image g, B := Finset.sum_le_sum hB
    _ = (Ps.image g).card * B := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ D * B := by
      apply mul_le_mul_of_nonneg_right _ hB0
      exact_mod_cast hD

section HeightTransfer3

variable {F : Type} [Field F] [NumberField F]

theorem adic_abs_add_le_max (w : HeightOneSpectrum (𝓞 F)) (a b : F) :
    Core.adicAbs2 w (a + b) ≤ max (Core.adicAbs2 w a) (Core.adicAbs2 w b) := by
  rw [LocalRadicalEstimates.adic_abs_eq_finite_place, LocalRadicalEstimates.adic_abs_eq_finite_place, LocalRadicalEstimates.adic_abs_eq_finite_place]
  exact FinitePlace.add_le _ _ _

theorem adic_abs_neg (w : HeightOneSpectrum (𝓞 F)) (a : F) : Core.adicAbs2 w (-a) = Core.adicAbs2 w a :=
  AbsoluteValue.map_neg _ a

theorem adic_abs_eq_one_of_sub_lt_one (w : HeightOneSpectrum (𝓞 F)) {a b : F} (hb : Core.adicAbs2 w b = 1)
    (hab : Core.adicAbs2 w (a - b) < 1) : Core.adicAbs2 w a = 1 := by
  have h1 : Core.adicAbs2 w a ≤ 1 := by
    have := adic_abs_add_le_max w (a - b) b
    rw [sub_add_cancel, hb] at this
    exact this.trans (max_le hab.le le_rfl)
  have h2 : 1 ≤ Core.adicAbs2 w a := by
    have := adic_abs_add_le_max w (-(a - b)) a
    rw [neg_sub, sub_add_cancel, hb] at this
    have hba : Core.adicAbs2 w (b - a) < 1 := by rw [← neg_sub, adic_abs_neg]; exact hab
    rcases le_max_iff.mp this with h | h
    · exact absurd h (not_le.mpr hba)
    · exact h
  exact le_antisymm h1 h2

end HeightTransfer3

end

end CyclicIsogenyBounds.F.PrimeSumReduction
