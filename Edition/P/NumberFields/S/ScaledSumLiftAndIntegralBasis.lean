/- Reading edition
Defines the integer combination v(inl α) + u·v(inr α), shows it is right invertible,
bounds log houses of integral basis elements by a degree error constant, and assembles the
scaled sum lift reduction.
-/

import P.NumberFields.P.ProofStepStatementRegistryCopy
import P.NumberFields.A.AdmissibleValueContextInequalitiesPart2
import P.Arithmetic.W.WittCoordinateLawAssemblyPart2

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone NumberField HeightElimination
open ArithmeticCore.E (IntegerObservable JointLawApproximation IsAdapted renameFamily2 ModApprox)
open ArithmeticCore.E.InfiniteDepthScaling (map_mem2)

variable {A : LocalExpansionData} {n : ℕ} {L : LiftParameters A n}

private theorem two_le_scale (h : L.ParameterConditions) : (2 : ℝ) ≤ L.U := by
  have hHundredLeU : (100 : ℝ) ≤ L.U := by exact_mod_cast h.sizes2.1
  linarith

private theorem two_le_scale_pow (h : L.ParameterConditions) {k : ℕ} (hk : 0 < k) : (2 : ℝ) ≤ (L.U : ℝ) ^ k :=
  (two_le_scale h).trans (le_self_pow₀ ((by norm_num : (1 : ℝ) ≤ 2).trans (two_le_scale h)) hk.ne')

private theorem one_le_U_pow (h : L.ParameterConditions) (k : ℕ) : (1 : ℝ) ≤ (L.U : ℝ) ^ k :=
  one_le_pow₀ ((by norm_num : (1 : ℝ) ≤ 2).trans (two_le_scale h))

private theorem one_le_lam2 (h : L.ParameterConditions) : (1 : ℝ) ≤ L.S.lam := (one_le_U_pow h 30).trans h.lam.1

private theorem budget_nonneg2 (h : L.ParameterConditions) : 0 ≤ L.J := by
  have hx : (0 : ℝ) ≤ L.x := (Nat.cast_nonneg _).trans h.size.2.2.2
  exact (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (by linarith [h.size.2.2.1])).trans h.size.1

private theorem h_nonneg (h : L.ParameterConditions) : 0 ≤ L.h :=
  div_nonneg (mul_nonneg (sq_nonneg _) (budget_nonneg2 h)) (pow_nonneg (Nat.cast_nonneg _) _)

private theorem top_nonneg (h : L.ParameterConditions) : 0 ≤ L.top :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (budget_nonneg2 h)

private theorem mul_height_le_top (h : L.ParameterConditions) {c : ℕ} (hc : c ≤ L.U) :
    (c : ℝ) * L.h ≤ L.top := by
  have hh : L.h ≤ (L.S.lam : ℝ) ^ 2 * L.J :=
    div_le_self (mul_nonneg (sq_nonneg _) (budget_nonneg2 h)) (one_le_U_pow h 3)
  calc (c : ℝ) * L.h ≤ L.U * ((L.S.lam : ℝ) ^ 2 * L.J) :=
        mul_le_mul (by exact_mod_cast hc) hh (h_nonneg h) (Nat.cast_nonneg _)
    _ = L.top := by rw [LiftParameters.top]; ring

private theorem active_keys_bounded_of_labeled (h : L.ParameterConditions) {y : A.M.F} {E : ℝ} (hy : A.AdmissibleData L.ρ E y)
    (hE : E ≤ 2 * L.top) : L.S.ActiveKeysBounded y := by
  obtain ⟨fin, hyProp, hD⟩ := hy
  have hρ : L.ρ ≤ L.S.depth5 :=
    (Nat.le_mul_of_pos_left _ (pow_pos (by linarith [h.sizes2.1]) 15)).trans h.low.1
  have hTopLe : 2 * L.top ≤ L.S.Db :=
    (mul_le_mul_of_nonneg_right (two_le_scale_pow h (by norm_num : 0 < 16)) (top_nonneg h)).trans
      h.low.2.1
  exact ⟨fin, LocalModels.IsIntegerStep.mono hyProp hρ, hD.trans (hE.trans hTopLe)⟩

private theorem size_log_cost_le_height (h : L.ParameterConditions) : L.S.sizeLogCost ≤ L.h := by
  rcases le_or_gt L.S.c₀ 0 with hc | hc
  · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)).trans (h_nonneg h)
  have hR : (1 : ℝ) ≤ L.S.depth5 := by exact_mod_cast L.S.one_le
  have hUCubePos : (0 : ℝ) < (L.U : ℝ) ^ 3 := pow_pos (by linarith [two_le_scale h]) 3
  have hsq : (L.S.depth5 : ℝ) ^ 2 ≤ (L.S.depth5 : ℝ) ^ 3 := pow_le_pow_right₀ hR (by norm_num)
  have hUCubeLe : 2 * (L.U : ℝ) ^ 3 ≤ (L.U : ℝ) ^ 60 := by
    have := two_le_scale_pow h (by norm_num : 0 < 57)
    calc 2 * (L.U : ℝ) ^ 3 ≤ (L.U : ℝ) ^ 57 * (L.U : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_right this hUCubePos.le
      _ = (L.U : ℝ) ^ 60 := by ring
  have hc₀ : 0 ≤ L.S.c₀ * (L.S.depth5 : ℝ) ^ 3 := by positivity
  have hIndexJ : L.J ≤ (L.S.lam : ℝ) ^ 2 * L.J :=
    le_mul_of_one_le_left (budget_nonneg2 h) (one_le_pow₀ (one_le_lam2 h))
  rw [LiftParameters.h, le_div_iff₀ hUCubePos, IntervalDimensionModel.sizeLogCost]
  calc 2 * L.S.c₀ * (L.S.depth5 : ℝ) ^ 2 * (L.U : ℝ) ^ 3
      ≤ 2 * (L.U : ℝ) ^ 3 * (L.S.c₀ * (L.S.depth5 : ℝ) ^ 3) := by
        have k : 0 ≤ 2 * L.S.c₀ * (L.U : ℝ) ^ 3 := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hsq k]
    _ ≤ (L.U : ℝ) ^ 60 * (L.S.c₀ * (L.S.depth5 : ℝ) ^ 3) := mul_le_mul_of_nonneg_right hUCubeLe hc₀
    _ ≤ L.J := h.exponent_le_vanishing_bound
    _ ≤ _ := hIndexJ

private theorem translate_witt_le_epsilon_div_two (h : L.ParameterConditions) : L.S.translateWitt ≤ L.ε / 2 := by
  have hUFifthPos : (0 : ℝ) < (L.U : ℝ) ^ 5 := pow_pos (by linarith [two_le_scale h]) 5
  have h2 : 2 ≤ L.ε := by
    rw [LiftParameters.ε, le_div_iff₀ hUFifthPos]
    calc 2 * (L.U : ℝ) ^ 5 ≤ (L.U : ℝ) ^ 25 * (L.U : ℝ) ^ 5 :=
          mul_le_mul_of_nonneg_right (two_le_scale_pow h (by norm_num)) hUFifthPos.le
      _ = (L.U : ℝ) ^ 30 := by ring
      _ ≤ L.S.lam := h.lam.1
  linarith [h.low.2.2.1]

private theorem exceptional_prime_bound_le_mu_one (h : L.ParameterConditions) (h0 : 0 ≤ L.S.levelBounds3) : L.S.levelBounds3 ≤ L.μ₁ :=
  (le_mul_of_one_le_left h0 (one_le_U_pow h 15)).trans h.levelBounds3.1

private theorem exp_error_le_density (h : L.ParameterConditions) {k : ℕ} (hk : k ≤ L.N) :
    2 * (k : ℝ) * Real.exp (n * L.S.logP2 - L.x) ≤ L.π := by
  have hk' : (k : ℝ) ≤ L.N := by exact_mod_cast hk
  have he := (Real.exp_pos (n * L.S.logP2 - L.x)).le
  calc 2 * (k : ℝ) * Real.exp (n * L.S.logP2 - L.x)
      ≤ (L.U : ℝ) ^ 20 * L.N * Real.exp (n * L.S.logP2 - L.x) :=
        mul_le_mul_of_nonneg_right (mul_le_mul (two_le_scale_pow h (by norm_num)) hk' (Nat.cast_nonneg _)
          (pow_nonneg (Nat.cast_nonneg _) _)) he
    _ ≤ L.π := h.piBound2.2.2.1

private theorem exp_neg_error_le_density (h : L.ParameterConditions) {k : ℕ} (hk : k ≤ L.N) :
    2 * (k : ℝ) * Real.exp (-L.x) ≤ L.π := by
  refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)) (exp_error_le_density h hk)
  have : 0 ≤ (n : ℝ) * L.S.logP2 := mul_nonneg (Nat.cast_nonneg _) h.piBound2.2.2.2.1
  linarith

theorem scale_assembly_reduction : ScaleAssemblyReduction := by
  intro inputAux transfer slopeBase hBaseStep finish A n L hL 𝒜 σ _ _ _ _ 𝒜' σ' _ _ _ _
    z z' w w' a a' D D' c c' hD hD' ok lift lift' Z hDataZ
  have K := inputAux L.S
  have hGeoLeft : JointLawApproximation (Z ∘ Sum.inl) z 0 := ArithmeticCore.E.witt_coordinate_laws.1 Z _ 0 hDataZ .inl
  have hGeoRight : JointLawApproximation (Z ∘ Sum.inr) z' 0 := ArithmeticCore.E.witt_coordinate_laws.1 Z _ 0 hDataZ .inr
  obtain ⟨y₁, obj₁, hyFirstSpec⟩ := lift _ hGeoLeft
  obtain ⟨y₂, obj₂, hySecondSpec⟩ := lift' _ hGeoRight
  have hc : (c : ℝ) + c' ≤ L.U := by exact_mod_cast ok.left_independent_input_proof
  have hc₁ : c ≤ L.U := (Nat.le_add_right c c').trans ok.left_independent_input_proof
  have hc₂ : c' ≤ L.U := (Nat.le_add_left c' c).trans ok.left_independent_input_proof
  have ht := ok.ht
  have hActFirst : L.S.ActiveKeysBounded y₁ := active_keys_bounded_of_labeled hL obj₁ (by linarith [mul_height_le_top hL hc₁])
  have hActSecond : L.S.ActiveKeysBounded y₂ := active_keys_bounded_of_labeled hL obj₂ (by linarith [mul_height_le_top hL hc₂])
  obtain ⟨hTransFirst, hTransSecond, hTransThird⟩ := transfer L.S y₁ y₂ hActFirst hActSecond
  have rep : L.S.IsWittRepresentation Z (blockDiagWeights w w') (sumWeightVector a a') (y₁ ⊞₂ y₂)
      (c * L.ε + c' * L.ε + L.S.translateWitt) (90 * L.π) (c * L.μ₁ + c' * L.μ₁ + L.S.levelBounds3) := by
    refine K.mono (K.and (K.and hyFirstSpec hySecondSpec) hTransThird) le_rfl fun P hP hq => ?_
    obtain ⟨⟨r₁, r₂⟩, -, t, -⟩ := hq
    have r := hBaseStep L.S P (Z ∘ Sum.inl) (Z ∘ Sum.inr) w w' a a' y₁ y₂ _ _ _ _ hP
      (fun α => hDataZ.1 _) (fun α => hDataZ.1 _) r₁ r₂ t
    rw [Sum.elim_comp_inl_inr] at r
    obtain ⟨fr, controlled_approx_of_same_point⟩ := r
    refine ⟨fr, fun E hE => controlled_approx_of_same_point E ?_⟩
    obtain ⟨u, hProfileE⟩ := hE
    exact ⟨u, hProfileE.trans (by linarith [hL.piBound2.1])⟩
  have hPiProp : L.S.StructuralData Z L.π := by
    intro P hP
    obtain ⟨E, u, hProfileE⟩ := (slopeBase Z _ L.x hDataZ).1 L.S ok.hundred_le_lam P hP
    exact ⟨E, u, hProfileE.trans (exp_error_le_density hL ok.card)⟩
  obtain ⟨g, hg⟩ := (slopeBase Z _ L.x hDataZ).2 ∅ (fun _ _ => 0) (fun _ => by intro _ _ _; rfl)
    (fun _ _ _ => rfl) fun _ _ _ => by simpa using (Real.exp_pos _).le
  have e : map_mem2 (fun v => v + (fun _ _ => (0 : ℤ)) v) Z = Z := by
    funext β ω
    simp [map_mem2]
  rw [e] at hg
  have off : IsAdapted (renameFamily2 g (map_mem2 id Z)) Z L.π := le_trans hg (exp_neg_error_le_density hL ok.card)
  have hDistLe : A.D (y₁ ⊞₂ y₂) ≤ ((1 : ℝ≥0) : ℝ) * (D + D' + ((c + c' + 1 : ℕ) : ℝ) * L.h) := by
    obtain ⟨-, -, d₁⟩ := obj₁
    obtain ⟨-, -, d₂⟩ := obj₂
    rw [NNReal.coe_one, one_mul]
    push_cast
    linarith [size_log_cost_le_height hL]
  obtain ⟨hShortY1_2, -, -⟩ := obj₁
  obtain ⟨hShortY2_2, -, -⟩ := obj₂
  obtain ⟨y, hyProp2, hySpec⟩ := finish L hL Z Z id (blockDiagWeights w w') (blockDiagWeights w w')
    (sumWeightVector a a') (y₁ ⊞₂ y₂) g 1 (D + D' + ((c + c' + 1 : ℕ) : ℝ) * L.h)
    (c * L.ε + c' * L.ε + L.S.translateWitt) (c * L.μ₁ + c' * L.μ₁ + L.S.levelBounds3)
    one_pos (hShortY1_2.box hShortY2_2) hDistLe (by rw [one_smul, NNReal.coe_one, one_mul]; exact rep) hPiProp hDataZ.1 off
    ⟨⟨fun _ _ => rfl, Function.surjective_id⟩, fun _ _ => rfl⟩ ok.card ok.sum
  refine ⟨y, hyProp2, K.mono hySpec (by push_cast; linarith [exceptional_prime_bound_le_mu_one hL hTransSecond]) fun P _ hq => ?_⟩
  obtain ⟨fr, controlled_approx_of_same_point⟩ := hq
  exact ⟨fr, fun E hE => (controlled_approx_of_same_point E hE).trans (by push_cast; linarith [translate_witt_le_epsilon_div_two hL])⟩

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone NumberField HeightElimination
open ArithmeticCore.E (IntegerObservable JointLawApproximation IsAdapted renameFamily2 HasEntropyCost)
open ArithmeticCore.E.InfiniteDepthScaling (map_mem2)

namespace ScaledSumLift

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

end ScaledSumLift

open ScaledSumLift in
theorem scaled_sum_lift_reduction : heightReductionStatement := by
  intro inputAux hSlopeStep slopeBase hSlopeEstimate finish A n L hL 𝒜 _ _ z z₁ w a u D c hValid hu hz hlift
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
  have hIndexJ : 0 ≤ L.J := by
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
    obtain ⟨E, hE⟩ := (slopeBase V z₂ L.x hVc).1 L.S hValid.hundred_le_lam P hP
    exact ⟨E, mod_approx_mono2 _ V E _ _ hE hSumCardExpLePi⟩
  have hrep : L.S.IsWittRepresentation V (fun _ : Unit => Sum.elim w fun l => u * w l) ((1 : ℝ≥0) • a) y
      (1 * (c * L.ε)) (90 * L.π) (c * L.μ₁) := by
    rw [one_smul, one_mul]
    refine (inputAux L.S).mono hLiftSpec le_rfl fun P hP hq => ?_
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
  refine ⟨y', hy', (inputAux L.S).mono hFinishSpec ?_ fun P hP hq => ?_⟩
  · push_cast
    nlinarith
  · refine (hSlopeStep L.S P Z _ a y' _ _ hP hq).controlled_approx_of_same_point y' _ _ ?_ le_rfl
    rw [dist_self, zero_add]
    push_cast
    linarith

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2

end

end

noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open NumberField Module ArithmeticCore.HeightElimination

variable {F : Type} [Field F] [NumberField F]

private theorem log_root_discriminant_nonneg3 : 0 ≤ logRootDiscriminant F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  exact div_nonneg (Real.log_nonneg h) (Nat.cast_nonneg _)

private theorem log_degree_sq_le_error_constant : 4 * (1 + Real.log (finrank ℚ F)) ^ 2 ≤ degreeErrorConstant F := by
  have := log_root_discriminant_nonneg3 (F := F)
  unfold degreeErrorConstant
  nlinarith [sq_nonneg (1 + Real.log (finrank ℚ F))]

private theorem degree_error_constant_nonneg : 0 ≤ degreeErrorConstant F :=
  le_trans (by positivity) (log_degree_sq_le_error_constant (F := F))

private theorem two_pow_clog_succ_le_four_mul (d : ℕ) (hd : 0 < d) : 2 ^ Nat.clog 2 (d + 1) ≤ 4 * d := by
  have h := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (x := d + 1) (by omega)
  have hr : 0 < Nat.clog 2 (d + 1) := Nat.clog_pos (by norm_num) (by omega)
  obtain ⟨t, ht⟩ : ∃ t, Nat.clog 2 (d + 1) = t + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hr).symm⟩
  rw [ht, pow_succ]
  rw [ht] at h
  change 2 ^ t < d + 1 at h
  omega

private theorem exists_option_embedding_of_le_pow {d r : ℕ} (h : d + 1 ≤ 2 ^ r) :
    ∃ e : Option (Fin d) ↪ Finset (Fin r), e none = ∅ := by
  classical
  obtain ⟨e₀⟩ : Nonempty (Option (Fin d) ↪ Finset (Fin r)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using h)
  exact ⟨e₀.trans (Equiv.swap (e₀ none) ∅).toEmbedding, by simp⟩

private theorem log_house_one9 : logHouse (1 : 𝓞 F) = 0 := by
  have h : house (1 : F) = 1 := by simpa using house_intCast (K := F) 1
  simp [logHouse, h]

private theorem log_house_zero3 : logHouse (0 : 𝓞 F) = 0 := by
  have h : house (0 : F) = 0 := by simpa using house_intCast (K := F) 0
  simp [logHouse, h]

private theorem house_le_exp_log_house (x : 𝓞 F) : house (x : F) ≤ Real.exp (logHouse x) := by
  rw [logHouse, Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
  exact le_max_right _ _

private theorem log_house_basis_le_error_constant {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)} (hω : IntegralBasisBounds F ω)
    (j : Fin (finrank ℚ F)) : logHouse (ω j) ≤ degreeErrorConstant F := by
  have hS : 1 ≤ integralBasisConstant F := Real.one_le_exp (by positivity)
  have hD : 1 ≤ Real.exp (logRootDiscriminant F) := Real.one_le_exp log_root_discriminant_nonneg3
  calc logHouse (ω j) ≤ Real.log (integralBasisConstant F * Real.exp (logRootDiscriminant F)) :=
        Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _))
          (max_le (one_le_mul_of_one_le_of_one_le hS hD) (hω.house_le_of_places j))
    _ = 4 * (1 + Real.log (finrank ℚ F)) ^ 2 + logRootDiscriminant F := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_exp, integralBasisConstant, Real.log_exp]
    _ ≤ degreeErrorConstant F := by
        unfold degreeErrorConstant
        nlinarith [sq_nonneg (1 + Real.log (finrank ℚ F))]

theorem integral_basis_consequence : integralBasisConsequenceStep := by
  intro basis F _ _
  classical
  obtain ⟨ω, hω⟩ := basis F
  have hFinrankPos : 0 < finrank ℚ F := finrank_pos
  obtain ⟨e, he⟩ := exists_option_embedding_of_le_pow (d := finrank ℚ F) (r := Nat.clog 2 (finrank ℚ F + 1))
    (Nat.le_pow_clog (by norm_num) _)
  let m : Option (Fin (finrank ℚ F)) → 𝓞 F := fun o => o.elim 1 fun j => ω j
  refine ⟨⟨Nat.clog 2 (finrank ℚ F + 1), two_pow_clog_succ_le_four_mul _ hFinrankPos, Function.extend e m 0, ?_, ?_, ?_⟩⟩
  · rw [← he, e.injective.extend_apply]
    rfl
  · intro I
    by_cases h : ∃ o, e o = I
    · obtain ⟨o, rfl⟩ := h
      rw [e.injective.extend_apply]
      cases o with
      | none => exact log_house_one9.trans_le degree_error_constant_nonneg
      | some j => exact log_house_basis_le_error_constant hω j
    · rw [Function.extend_apply' _ _ _ h, Pi.zero_apply, log_house_zero3]
      exact degree_error_constant_nonneg
  · intro x
    let c : Option (Fin (finrank ℚ F)) → ℤ := fun o => o.elim 0 fun j => ω.repr x j
    refine ⟨Function.extend e c 0, ?_, ?_, ?_⟩
    · rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e)), Finset.sum_map,
        Fintype.sum_option]
      · simp only [e.injective.extend_apply, c, m, Option.elim, Int.cast_zero, zero_mul, zero_add]
        conv_lhs => rw [← ω.sum_repr x]
        simp [zsmul_eq_mul]
      · intro I _ hI
        have h : ¬∃ o, e o = I := fun ⟨o, ho⟩ => hI (Finset.mem_map.2 ⟨o, Finset.mem_univ _, ho⟩)
        rw [Function.extend_apply' _ _ _ h, Pi.zero_apply, Int.cast_zero, zero_mul]
    · rintro rfl
      funext I
      by_cases h : ∃ o, e o = I
      · obtain ⟨o, rfl⟩ := h
        rw [e.injective.extend_apply]
        cases o <;> simp [c]
      · rw [Function.extend_apply' _ _ _ h]
    · intro I
      have hpos : 0 ≤ Real.exp (degreeErrorConstant F + logHouse x) := (Real.exp_pos _).le
      by_cases h : ∃ o, e o = I
      · obtain ⟨o, rfl⟩ := h
        rw [e.injective.extend_apply]
        cases o with
        | none => simpa [c] using hpos
        | some j =>
          have hS : integralBasisConstant F ≤ Real.exp (degreeErrorConstant F) :=
            Real.exp_le_exp.2 log_degree_sq_le_error_constant
          calc |((ω.repr x j : ℤ) : ℝ)| ≤ integralBasisConstant F * house (x : F) := hω.repr_le_house x j
            _ ≤ Real.exp (degreeErrorConstant F) * Real.exp (logHouse x) :=
              mul_le_mul hS (house_le_exp_log_house x) (house_nonneg _) (Real.exp_pos _).le
            _ = Real.exp (degreeErrorConstant F + logHouse x) := (Real.exp_add _ _).symm
      · rw [Function.extend_apply' _ _ _ h]
        simpa using hpos

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2

end
