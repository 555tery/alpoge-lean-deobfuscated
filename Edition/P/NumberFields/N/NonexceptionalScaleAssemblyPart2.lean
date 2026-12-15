/- Reading edition
Derives elementary positivity and size bounds for scale, budget, height and top parameters
from a nonexceptional valuation bound, then combines transfer, slope and base inputs to
prove the scale assembly reduction.
-/

import P.NumberFields.B.BoundedSlopeProofDependencies
import P.NumberFields.A.AdmissibleValueContextInequalitiesPart3
import P.Arithmetic.W.WittCoordinateLawAssembly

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
  have hJLe : L.J ≤ (L.S.lam : ℝ) ^ 2 * L.J :=
    le_mul_of_one_le_left (budget_nonneg2 h) (one_le_pow₀ (one_le_lam2 h))
  rw [LiftParameters.h, le_div_iff₀ hUCubePos, IntervalDimensionModel.sizeLogCost]
  calc 2 * L.S.c₀ * (L.S.depth5 : ℝ) ^ 2 * (L.U : ℝ) ^ 3
      ≤ 2 * (L.U : ℝ) ^ 3 * (L.S.c₀ * (L.S.depth5 : ℝ) ^ 3) := by
        have k : 0 ≤ 2 * L.S.c₀ * (L.U : ℝ) ^ 3 := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hsq k]
    _ ≤ (L.U : ℝ) ^ 60 * (L.S.c₀ * (L.S.depth5 : ℝ) ^ 3) := mul_le_mul_of_nonneg_right hUCubeLe hc₀
    _ ≤ L.J := h.exponent_le_vanishing_bound
    _ ≤ _ := hJLe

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
  intro hSlopeInput transfer hSlopeControl hBaseStep finish A n L hL 𝒜 σ _ _ _ _ 𝒜' σ' _ _ _ _
    z z' w w' a a' D D' c c' hD hD' ok lift lift' Z hDataZ
  have K := hSlopeInput L.S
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
    obtain ⟨E, u, hProfileE⟩ := (hSlopeControl Z _ L.x hDataZ).1 L.S ok.hundred_le_lam P hP
    exact ⟨E, u, hProfileE.trans (exp_error_le_density hL ok.card)⟩
  obtain ⟨g, hg⟩ := (hSlopeControl Z _ L.x hDataZ).2 ∅ (fun _ _ => 0) (fun _ => by intro _ _ _; rfl)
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
