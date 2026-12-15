/- Reading edition
Shows that combining two integer coordinate blocks with a natural multiplier preserves row
evaluation and uses this map to reduce the scaled lift problem.
-/

import P.NumberFields.B.BoundedSlopeProofDependencies
import P.NumberFields.A.AdmissibleValueContextInequalitiesPart3
import P.Arithmetic.W.WittCoordinateLawAssembly

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone NumberField HeightElimination
open ArithmeticCore.E (IntegerObservable JointLawApproximation IsAdapted renameFamily2 HasEntropyCost)
open ArithmeticCore.E.InfiniteDepthScaling (map_mem2)

namespace LiftOfScaledSumLift

variable {𝒜 : Type}

def scaledSumCombine (u : ℕ) (v : 𝒜 ⊕ 𝒜 → ℤ) : 𝒜 → ℤ := fun α => v (.inl α) + u * v (.inr α)

theorem scaled_sum_combine_right_invertible (u : ℕ) : IsRightInvertible (scaledSumCombine (𝒜 := 𝒜) u) := by
  refine ⟨fun v v' => ?_, fun v => ⟨Sum.elim v 0, ?_⟩⟩
  · funext α
    simp only [scaledSumCombine, Pi.add_apply]
    ring
  · funext α
    simp [scaledSumCombine]

theorem scaled_sum_combine_lift [Fintype 𝒜] {R : Type} [CommRing R] (u : ℕ) (w : 𝒜 → R) :
    IsRowFormPullback (scaledSumCombine u) (fun _ : Unit => w) fun _ : Unit => Sum.elim w fun l => u * w l := by
  refine ⟨scaled_sum_combine_right_invertible u, fun _ v => ?_⟩
  simp only [tripleForm, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, scaledSumCombine,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  push_cast
  ring

theorem geodesic_profile_zero_of_entropy_cost {β : Type} [Fintype β] {V : β → IntegerObservable} {w : β → ℝ} {I : Finset CoordSlot}
    (h : HasEntropyCost V w I) : JointLawApproximation V w 0 :=
  ⟨fun b => ⟨I, h.1 b⟩, le_of_eq (by rw [h.2, total_variation_self])⟩

end LiftOfScaledSumLift

open LiftOfScaledSumLift in
theorem scaled_sum_lift_reduction : heightReductionStatement := by
  intro hSlopeInput hSlopeStep hSlopeControl hSlopeEstimate finish A n L hL 𝒜 _ _ z z₁ w a u D c hValid hu hz hlift
    Z hDataZ
  obtain ⟨-, -, -, -, -, -, -, hComponent, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    mod_approx_mono2, -, -, -, exists_renaming_of_common_target⟩ := ArithmeticCore.E.witt_coordinate_laws
  set z₂ : 𝒜 ⊕ 𝒜 → ℝ := Sum.elim z₁ fun α => z α - Real.log u with hz₂
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.sizes2.1
  have hHundredLeUPow : (100 : ℝ) ≤ (L.U : ℝ) ^ 20 :=
    hU.trans (le_self_pow₀ (by linarith) (by norm_num))
  have hcard : (Fintype.card (𝒜 ⊕ 𝒜) : ℝ) ≤ L.N := by exact_mod_cast hValid.card
  have hExpNegLe : Real.exp (-L.x) ≤ Real.exp (n * L.S.logP2 - L.x) :=
    Real.exp_le_exp.2 (by nlinarith [hL.piBound2.2.2.2.1, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have hLBound := hL.piBound2.2.2.1
  have hCardSumEq : (Fintype.card (𝒜 ⊕ 𝒜) : ℝ) = 2 * Fintype.card 𝒜 := by
    rw [Fintype.card_sum]; push_cast; ring
  have hNNonneg : (0 : ℝ) ≤ L.N := le_trans (Nat.cast_nonneg _) hcard
  have he0 := (Real.exp_pos (n * L.S.logP2 - L.x)).le
  have hCardExpNegLePi : 20 * (Fintype.card 𝒜 : ℝ) * Real.exp (-L.x) ≤ L.π := by
    have h1 : 20 * (Fintype.card 𝒜 : ℝ) ≤ (L.U : ℝ) ^ 20 * L.N := by nlinarith
    calc _ ≤ (L.U : ℝ) ^ 20 * L.N * Real.exp (n * L.S.logP2 - L.x) :=
          mul_le_mul h1 hExpNegLe (Real.exp_pos _).le (by positivity)
      _ ≤ L.π := hLBound
  have hSumCardExpLePi : 2 * (Fintype.card (𝒜 ⊕ 𝒜) : ℝ) * Real.exp (n * L.S.logP2 - L.x) ≤ L.π := by
    refine le_trans ?_ hLBound
    exact mul_le_mul_of_nonneg_right (by nlinarith) he0
  have hJNonneg : 0 ≤ L.J := by
    have := hL.size.1
    have : 0 ≤ L.H + L.x := by
      linarith [hL.size.2.2.1, hL.size.2.2.2, (Nat.cast_nonneg L.U : (0 : ℝ) ≤ L.U)]
    nlinarith [pow_nonneg (Nat.cast_nonneg L.U : (0 : ℝ) ≤ L.U) 36]
  have hh : 0 ≤ L.h := by unfold LiftParameters.h; positivity
  have hε : 0 ≤ L.ε := by unfold LiftParameters.ε; positivity
  have hμ : 0 ≤ L.μ₁ := le_trans (by positivity) hL.levelBounds3.2.2.1
  obtain ⟨V, I, -, hV⟩ := hComponent (∅ : Finset CoordSlot) z₂
  have hVc : JointLawApproximation V z₂ 0 := geodesic_profile_zero_of_entropy_cost hV
  obtain ⟨y, hy, hLiftSpec⟩ := hlift V hVc
  have hSlopeBound := hSlopeEstimate V z z₁ u L.x hu (by linarith [hL.size.2.2.1, hL.size.2.2.2,
    (Nat.cast_nonneg L.U : (0 : ℝ) ≤ L.U)]) hVc hz
  have happ : map_mem2 (fun v α => v (.inl α) + u * v (.inr α)) V = map_mem2 (scaledSumCombine u) V := rfl
  rw [happ] at hSlopeBound
  obtain ⟨g, hg⟩ := exists_renaming_of_common_target _ Z z _ 0 hSlopeBound hDataZ
  have hoff : IsAdapted (renameFamily2 g (map_mem2 (scaledSumCombine u) V)) Z L.π := by
    unfold IsAdapted at hg ⊢
    linarith
  have hVPiBound : L.S.StructuralData V L.π := by
    intro P hP
    obtain ⟨E, hE⟩ := (hSlopeControl V z₂ L.x hVc).1 L.S hValid.hundred_le_lam P hP
    exact ⟨E, mod_approx_mono2 _ V E _ _ hE hSumCardExpLePi⟩
  have hrep : L.S.IsWittRepresentation V (fun _ : Unit => Sum.elim w fun l => u * w l) ((1 : ℝ≥0) • a) y
      (1 * (c * L.ε)) (90 * L.π) (c * L.μ₁) := by
    rw [one_smul, one_mul]
    refine (hSlopeInput L.S).mono hLiftSpec le_rfl fun P hP hq => ?_
    exact (hSlopeStep L.S P V _ a y _ _ hP hq).controlled_approx_of_same_point y _ _ (by rw [dist_self, zero_add])
      (by linarith [hL.piBound2.1])
  have hD : A.D y ≤ (1 : ℝ≥0) * (D + ((c + 1 : ℕ) : ℝ) * L.h) := by
    rw [NNReal.coe_one, one_mul]
    push_cast
    linarith [hy.2.2]
  obtain ⟨y', hy', hFinishSpec⟩ :=
    finish L hL V Z (scaledSumCombine u) _ (fun _ : Unit => w) a y g 1 _ _ _ one_pos
    hy.1 hD hrep hVPiBound (fun α => hVc.1 α) hoff (scaled_sum_combine_lift u w)
    (by have := hValid.card; rw [Fintype.card_sum] at this; omega) hValid.sum
  refine ⟨y', hy', (hSlopeInput L.S).mono hFinishSpec ?_ fun P hP hq => ?_⟩
  · push_cast
    nlinarith
  · refine (hSlopeStep L.S P Z _ a y' _ _ hP hq).controlled_approx_of_same_point y' _ _ ?_ le_rfl
    rw [dist_self, zero_add]
    push_cast
    linarith

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
