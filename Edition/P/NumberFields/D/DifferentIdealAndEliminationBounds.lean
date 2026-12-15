/- Reading edition
Finds a nonzero element of the different with bounded house and inverse house, then
combines arithmetic and combinatorial estimates for Taylor elimination.
-/

import P.NumberFields.T.TaylorCongruencesAndCoefficientBounds
import P.NumberFields.F.FractionalIdealLatticeApproximation

noncomputable section
namespace ArithmeticCore.NumberFields
open NumberField Module MvPolynomial TaylorCongruences

section Field
variable (F : Type) [Field F] [NumberField F]

private theorem fieldConstant_nonneg4 : 0 ≤ logRootDiscriminant F := by
  unfold logRootDiscriminant
  have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    have := Int.one_le_abs (discr_ne_zero F)
    exact_mod_cast this
  exact div_nonneg (Real.log_nonneg h1) (Nat.cast_nonneg _)

private theorem two_le_ideal_approximation_constant : 2 ≤ idealApproximationConstant F := by
  unfold idealApproximationConstant
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have he : 1 ≤ Real.exp (logRootDiscriminant F) := Real.one_le_exp (fieldConstant_nonneg4 F)
  have hOneLeSq : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd
  nlinarith

private theorem one_le_log_approximation_scale : 1 ≤ logApproximationScale F := by
  unfold logApproximationScale
  have hOneLeLogSix : (1 : ℝ) ≤ Real.log 6 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have := Real.exp_one_lt_d9
    linarith
  have h3 : Real.log 6 ≤ Real.log (3 * idealApproximationConstant F) :=
    Real.log_le_log (by norm_num) (by linarith [two_le_ideal_approximation_constant F])
  linarith [fieldConstant_nonneg4 F]

private theorem eight_degree_sq_le_integralBasisConst : 8 * (finrank ℚ F : ℝ) ^ 2 ≤ integralBasisConstant F := by
  unfold integralBasisConstant
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  set L := Real.log (finrank ℚ F) with hL
  have hLNonneg25 : 0 ≤ L := Real.log_nonneg (by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F))
  have hExpFourGe : (8 : ℝ) ≤ Real.exp 4 := by
    have h2 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    have : Real.exp 4 = Real.exp 2 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
    rw [this]; nlinarith
  have hsq : (finrank ℚ F : ℝ) ^ 2 = Real.exp (2 * L) := by
    rw [show 2 * L = (2 : ℕ) * L by norm_num, Real.exp_nat_mul, hL, Real.exp_log hd]
  calc 8 * (finrank ℚ F : ℝ) ^ 2 ≤ Real.exp 4 * Real.exp (2 * L) := by
        rw [hsq]; exact mul_le_mul_of_nonneg_right hExpFourGe (Real.exp_pos _).le
    _ = Real.exp (4 + 2 * L) := by rw [Real.exp_add]
    _ ≤ Real.exp (4 * (1 + L) ^ 2) := Real.exp_le_exp.2 (by nlinarith)

variable {F}

private theorem infinitePlace_le_house3 (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq w x]
  simpa [house] using norm_le_pi_norm (canonicalEmbedding F x) w.embedding

private theorem house_le_of_forall_infinitePlace {x : F} {B : ℝ} (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  have hB : 0 ≤ B := (AbsoluteValue.nonneg _ _).trans (h (InfinitePlace.mk σ))
  unfold house
  refine (pi_norm_le_iff_of_nonneg hB).mpr fun φ => ?_
  rw [canonicalEmbedding.apply_at, ← InfinitePlace.apply]
  exact h _

variable (F)

private theorem exists_bounded_different_element : ∃ δ : 𝓞 F, δ ∈ differentIdeal ℤ (𝓞 F) ∧ δ ≠ 0 ∧
    house (δ : F) ≤ Real.exp (logApproximationScale F) ∧ house ((δ : F)⁻¹) ≤ 1 := by
  classical
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hD : (0 : ℝ) < |(discr F : ℝ)| := by
    have := Int.one_le_abs (discr_ne_zero F)
    have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast this
    linarith
  have hNonzero : ((differentIdeal ℤ (𝓞 F) : Ideal (𝓞 F)) :
      FractionalIdeal (nonZeroDivisors (𝓞 F)) F) ≠ 0 :=
    FractionalIdeal.coeIdeal_ne_zero.2 differentIdeal_ne_bot
  have hnorm : ((FractionalIdeal.absNorm
      ((differentIdeal ℤ (𝓞 F) : Ideal (𝓞 F)) : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) :
          ℚ) : ℝ) ≤
      ∏ w : InfinitePlace F, Real.exp (logRootDiscriminant F) ^ w.mult := by
    rw [FractionalIdeal.coeIdeal_absNorm, absNorm_differentIdeal F (𝓞 F),
        Finset.prod_pow_eq_pow_sum,
      InfinitePlace.sum_mult_eq, ← Real.exp_nat_mul]
    unfold logRootDiscriminant
    rw [mul_div_cancel₀ _ hd.ne', Real.exp_log hD]
    exact le_of_eq (by simp [Nat.cast_natAbs])
  obtain ⟨u, hu, hUnitBound⟩ := small_ideal_element_of_approximation F _ (fun _ => Real.exp (logRootDiscriminant F)) hNonzero
    (fun _ => Real.exp_pos _) hnorm
  obtain ⟨δ, hδ, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hu
  have hμ := two_le_ideal_approximation_constant F
  have he : 1 ≤ Real.exp (logRootDiscriminant F) := Real.one_le_exp (fieldConstant_nonneg4 F)
  have hPlaceGeOne : ∀ w : InfinitePlace F, 1 ≤ w (δ : F) := fun w => by
    have := (hUnitBound w).1
    have h2 : 1 ≤ idealApproximationConstant F * Real.exp (logRootDiscriminant F) := by nlinarith
    exact h2.trans this
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  refine ⟨δ, hδ, ?_, ?_, ?_⟩
  · rintro rfl
    have := hPlaceGeOne (InfinitePlace.mk σ)
    simp only [map_zero] at this
    norm_num at this
  · refine house_le_of_forall_infinitePlace fun w => (hUnitBound w).2.trans (le_of_eq ?_)
    unfold logApproximationScale
    rw [Real.exp_add, Real.exp_log (by linarith)]
  · refine house_le_of_forall_infinitePlace fun w => ?_
    rw [map_inv₀]
    exact inv_le_one_of_one_le₀ (hPlaceGeOne w)

end Field

section AuxLemmas12

private theorem card_finsupp_antidiag_le_pow (r a : ℕ) :
    ((Finset.finsuppAntidiag (Finset.univ : Finset (Fin r)) a).card : ℝ) ≤ ((a : ℝ) + 1) ^ r := by
  classical
  have hle : ∀ μ ∈ Finset.finsuppAntidiag (Finset.univ : Finset (Fin r)) a, ∀ i, μ i < a + 1 := by
    intro μ hμ i
    rw [Finset.mem_finsuppAntidiag] at hμ
    have h := Finset.single_le_sum (f := (μ : Fin r → ℕ)) (fun j _ => Nat.zero_le _)
        (Finset.mem_univ i)
    rw [hμ.1] at h
    omega
  have hcard : (Finset.finsuppAntidiag (Finset.univ : Finset (Fin r)) a).card ≤ (a + 1) ^ r := by
    calc _ ≤ (Finset.univ : Finset (Fin r → Fin (a + 1))).card := by
          refine Finset.card_le_card_of_injOn
            (fun μ i => if h : μ i < a + 1 then (⟨μ i, h⟩ : Fin (a + 1)) else 0)
                (by intro _ _; simp) ?_
          intro μ hμ ν hν hμν
          ext i
          have h := congrFun hμν i
          simpa [hle μ hμ i, hle ν hν i] using h
      _ = (a + 1) ^ r := by simp
  exact_mod_cast hcard

private theorem elimination_cost_le_exp (a r : ℕ) (Λ B D N : ℝ) (hΛ : 1 ≤ Λ) (hr : (r : ℝ) ≤ Λ) (hB : 1 ≤ B)
    (hD0 : 0 ≤ D)
    (hD : D ≤ Real.exp Λ) (hN : N ≤ ((a : ℝ) + 1) ^ r) :
    (4 : ℝ) ^ (r * a) * (Real.exp r * ((D * Real.exp ((a + 1) * Λ) + Real.exp (2 * Λ)) *
        (Real.exp (8 * Λ) ^ a * Real.exp (2 * r * a ^ 2)))) +
      N * (Real.exp r * ((D * (B + (4 : ℝ) ^ (r * a) * (Real.exp ((a + 1) * Λ) *
        (Real.exp (2 * (a * 2) * r) * (Real.exp (8 * Λ) ^ a * Real.exp (2 * r * a ^ 2))))) +
            Real.exp (2 * Λ)) *
        (Real.exp (40 * Λ) ^ a * Real.exp (4 * r * a ^ 2)))) ≤
    Real.exp (70 * (a + 1) ^ 2 * Λ) * B := by
  have hLNonneg25 : 0 ≤ Λ := by linarith
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hB0 : 0 ≤ B := by linarith
  have hTwoLeExp : 2 ≤ Real.exp Λ := by linarith [Real.add_one_le_exp Λ]
  have hFourLeExpTwo : (4 : ℝ) ≤ Real.exp 2 := by
    have h1 := Real.add_one_le_exp 1
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith
  have h4 : (4 : ℝ) ^ (r * a) ≤ Real.exp (2 * a * Λ) := by
    calc (4 : ℝ) ^ (r * a) ≤ Real.exp 2 ^ (r * a) := pow_le_pow_left₀ (by norm_num) hFourLeExpTwo _
      _ = Real.exp (((r * a : ℕ) : ℝ) * 2) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (2 * a * Λ) := Real.exp_le_exp.2
          (by push_cast; nlinarith only [mul_le_mul_of_nonneg_left hr ha])
  have hN' : N ≤ Real.exp (a * Λ) := by
    calc N ≤ ((a : ℝ) + 1) ^ r := hN
      _ ≤ Real.exp a ^ r := pow_le_pow_left₀ (by positivity)
          (by linarith [Real.add_one_le_exp (a : ℝ)]) _
      _ = Real.exp (r * a) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (a * Λ) := Real.exp_le_exp.2
          (by nlinarith only [mul_le_mul_of_nonneg_left hr ha])
  have hr' : Real.exp r ≤ Real.exp Λ := Real.exp_le_exp.2 hr
  have hExpFourGe : Real.exp (8 * Λ) ^ a = Real.exp (a * (8 * Λ)) := (Real.exp_nat_mul _ _).symm
  have hExpPowEq : Real.exp (40 * Λ) ^ a = Real.exp (a * (40 * Λ)) := (Real.exp_nat_mul _ _).symm
  have hExpSqLe2 : Real.exp (2 * r * a ^ 2) ≤ Real.exp (2 * a ^ 2 * Λ) :=
    Real.exp_le_exp.2 (by nlinarith only [mul_le_mul_of_nonneg_left hr (sq_nonneg (a : ℝ))])
  have hExpLinLe : Real.exp (2 * (a * 2) * r) ≤ Real.exp (4 * a * Λ) :=
    Real.exp_le_exp.2 (by nlinarith only [mul_le_mul_of_nonneg_left hr ha])
  have hExpFourSqLe : Real.exp (4 * r * a ^ 2) ≤ Real.exp (4 * a ^ 2 * Λ) :=
    Real.exp_le_exp.2 (by nlinarith only [mul_le_mul_of_nonneg_left hr (sq_nonneg (a : ℝ))])
  have two : ∀ E x y : ℝ, x ≤ B * Real.exp E → y ≤ B * Real.exp E → x + y ≤
      B * Real.exp (E + Λ) := by
    intro E x y hx hy
    have := mul_le_mul_of_nonneg_right hTwoLeExp (mul_nonneg hB0 (Real.exp_pos E).le)
    rw [Real.exp_add]
    nlinarith only [this, hx, hy]
  have one_le : ∀ E : ℝ, 0 ≤ E → ∀ x : ℝ, x ≤ Real.exp E → x ≤ B * Real.exp E := by
    intro E _ x hx
    nlinarith only [Real.exp_pos E, hx, hB]
  rw [hExpFourGe, hExpPowEq]
  have hSumLeExp : D * Real.exp ((a + 1) * Λ) + Real.exp (2 * Λ) ≤ Real.exp ((a + 3) * Λ) := by
    have e1 : Real.exp Λ * Real.exp ((a + 1) * Λ) = Real.exp ((a + 2) * Λ) := by
      rw [← Real.exp_add]; ring_nf
    have e2 : Real.exp (2 * Λ) ≤ Real.exp ((a + 2) * Λ) := Real.exp_le_exp.2
        (by nlinarith only [mul_nonneg ha hLNonneg25, mul_nonneg (sq_nonneg (a : ℝ)) hLNonneg25, hLNonneg25])
    have hExpSplit : Real.exp ((a + 3) * Λ) = Real.exp Λ * Real.exp ((a + 2) * Λ) := by
      rw [← Real.exp_add]; ring_nf
    have hMulD := mul_le_mul_of_nonneg_right hD (Real.exp_pos ((a + 1) * Λ)).le
    have hMulExp := mul_le_mul_of_nonneg_right hTwoLeExp (Real.exp_pos ((a + 2) * Λ)).le
    nlinarith only [e1, e2, hExpSplit, hMulD, hMulExp]
  have hTermBound13 : (4 : ℝ) ^ (r * a) * (Real.exp r * ((D * Real.exp ((a + 1) * Λ) + Real.exp (2 * Λ)) *
      (Real.exp (a * (8 * Λ)) * Real.exp (2 * r * a ^ 2)))) ≤
      B * Real.exp ((6 * a ^ 2 + 56 * a + 5) * Λ) := by
    have hle : (4 : ℝ) ^ (r * a) * (Real.exp r * ((D * Real.exp ((a + 1) * Λ) + Real.exp (2 * Λ)) *
        (Real.exp (a * (8 * Λ)) * Real.exp (2 * r * a ^ 2)))) ≤
        Real.exp (2 * a * Λ) * (Real.exp Λ * (Real.exp ((a + 3) * Λ) *
          (Real.exp (a * (8 * Λ)) * Real.exp (2 * a ^ 2 * Λ)))) := by
      refine mul_le_mul h4 (mul_le_mul hr'
          (mul_le_mul hSumLeExp (mul_le_mul_of_nonneg_left hExpSqLe2 (Real.exp_pos _).le)
        (by positivity) (Real.exp_pos _).le) (by positivity) (Real.exp_pos _).le) (by positivity)
            (Real.exp_pos _).le
    have heq : Real.exp (2 * a * Λ) * (Real.exp Λ * (Real.exp ((a + 3) * Λ) *
          (Real.exp (a * (8 * Λ)) * Real.exp (2 * a ^ 2 * Λ)))) =
              Real.exp ((2 * a ^ 2 + 11 * a + 4) * Λ) := by
      simp only [← Real.exp_add]; ring_nf
    refine one_le _ (by positivity) _ (hle.trans (heq.le.trans (Real.exp_le_exp.2 ?_)))
    nlinarith only [mul_nonneg ha hLNonneg25, mul_nonneg (sq_nonneg (a : ℝ)) hLNonneg25, hLNonneg25]
  have hBSumEq : B + (4 : ℝ) ^ (r * a) * (Real.exp ((a + 1) * Λ) *
      (Real.exp (2 * (a * 2) * r) * (Real.exp (a * (8 * Λ)) * Real.exp (2 * r * a ^ 2)))) ≤
      B * Real.exp ((2 * a ^ 2 + 15 * a + 1) * Λ + Λ) := by
    have hle : (4 : ℝ) ^ (r * a) * (Real.exp ((a + 1) * Λ) *
        (Real.exp (2 * (a * 2) * r) * (Real.exp (a * (8 * Λ)) * Real.exp (2 * r * a ^ 2)))) ≤
        Real.exp (2 * a * Λ) * (Real.exp ((a + 1) * Λ) *
          (Real.exp (4 * a * Λ) * (Real.exp (a * (8 * Λ)) * Real.exp (2 * a ^ 2 * Λ)))) := by
      refine mul_le_mul h4 (mul_le_mul_of_nonneg_left (mul_le_mul hExpLinLe
        (mul_le_mul_of_nonneg_left hExpSqLe2 (Real.exp_pos _).le) (by positivity) (Real.exp_pos _).le)
        (Real.exp_pos _).le) (by positivity) (Real.exp_pos _).le
    have heq : Real.exp (2 * a * Λ) * (Real.exp ((a + 1) * Λ) *
          (Real.exp (4 * a * Λ) * (Real.exp (a * (8 * Λ)) * Real.exp (2 * a ^ 2 * Λ)))) =
        Real.exp ((2 * a ^ 2 + 15 * a + 1) * Λ) := by
      simp only [← Real.exp_add]; ring_nf
    have hE : 0 ≤ (2 * a ^ 2 + 15 * a + 1) * Λ := by positivity
    refine two _ _ _ ?_ (one_le _ hE _ (hle.trans heq.le))
    exact le_mul_of_one_le_right hB0 (Real.one_le_exp hE)
  set bTotal := B + (4 : ℝ) ^ (r * a) * (Real.exp ((a + 1) * Λ) *
      (Real.exp (2 * (a * 2) * r) * (Real.exp (a * (8 * Λ)) * Real.exp
          (2 * r * a ^ 2)))) with hExpBound23
  have hTotalNonneg : 0 ≤ bTotal := by positivity
  have hDTotalLe : D * bTotal + Real.exp (2 * Λ) ≤ B * Real.exp ((2 * a ^ 2 + 15 * a + 3) * Λ + Λ) := by
    have hExpMulEq : Real.exp Λ * Real.exp ((2 * a ^ 2 + 15 * a + 1) * Λ + Λ) =
        Real.exp ((2 * a ^ 2 + 15 * a + 3) * Λ) := by rw [← Real.exp_add]; ring_nf
    refine two _ _ _ ?_ (one_le _ (by positivity) _ (Real.exp_le_exp.2
        (by nlinarith only [mul_nonneg ha hLNonneg25, mul_nonneg (sq_nonneg (a : ℝ)) hLNonneg25, hLNonneg25])))
    calc D * bTotal ≤ Real.exp Λ * (B * Real.exp ((2 * a ^ 2 + 15 * a + 1) * Λ + Λ)) :=
          mul_le_mul hD hBSumEq hTotalNonneg (Real.exp_pos _).le
      _ = B * Real.exp ((2 * a ^ 2 + 15 * a + 3) * Λ) := by rw [← hExpMulEq]; ring
  have hUpperBound : N * (Real.exp r * ((D * bTotal + Real.exp (2 * Λ)) *
      (Real.exp (a * (40 * Λ)) * Real.exp (4 * r * a ^ 2)))) ≤
          B * Real.exp ((6 * a ^ 2 + 56 * a + 5) * Λ) := by
    have hle : N * (Real.exp r * ((D * bTotal + Real.exp (2 * Λ)) *
        (Real.exp (a * (40 * Λ)) * Real.exp (4 * r * a ^ 2)))) ≤
        Real.exp (a * Λ) * (Real.exp Λ * ((B * Real.exp ((2 * a ^ 2 + 15 * a + 3) * Λ + Λ)) *
          (Real.exp (a * (40 * Λ)) * Real.exp (4 * a ^ 2 * Λ)))) := by
      refine mul_le_mul hN' (mul_le_mul hr'
          (mul_le_mul hDTotalLe (mul_le_mul_of_nonneg_left hExpFourSqLe (Real.exp_pos _).le)
        (by positivity) (by positivity)) (by positivity) (Real.exp_pos _).le) (by positivity)
            (Real.exp_pos _).le
    have heq : Real.exp (a * Λ) * (Real.exp Λ * ((B * Real.exp ((2 * a ^ 2 + 15 * a + 3) * Λ + Λ)) *
          (Real.exp (a * (40 * Λ)) * Real.exp (4 * a ^ 2 * Λ)))) =
              B * Real.exp ((6 * a ^ 2 + 56 * a + 5) * Λ) := by
      have : Real.exp ((6 * a ^ 2 + 56 * a + 5) * Λ) = Real.exp (a * Λ) * (Real.exp Λ *
          (Real.exp ((2 * a ^ 2 + 15 * a + 3) * Λ + Λ) *
              (Real.exp (a * (40 * Λ)) * Real.exp (4 * a ^ 2 * Λ)))) := by
        simp only [← Real.exp_add]; ring_nf
      rw [this]; ring
    exact hle.trans heq.le
  have hsum := two _ _ _ hTermBound13 hUpperBound
  refine hsum.trans ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hB0
  nlinarith only [mul_nonneg ha hLNonneg25, mul_nonneg (sq_nonneg (a : ℝ)) hLNonneg25, hLNonneg25]

end AuxLemmas12

theorem taylor_elimination_step_assembly : leadingJetLiftReduction := by
  intro hN hV hK hD hPow F _ _ r a s ℓ Λ B hP hB P hPSpec hle
  classical
  obtain ⟨hSizeDeg, hSizeHeight, hΛ⟩ := hP.size
  have hs := hP.house_le_of_places
  have hLogNonneg : 0 ≤ Real.log (integralBasisConstant F) := by unfold integralBasisConstant; rw [Real.log_exp]; positivity
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hScaleLe : logApproximationScale F ≤ Λ := by linarith
  have hOneLeLam : 1 ≤ Λ := (one_le_log_approximation_scale F).trans hScaleLe
  have hRLeLam : (r : ℝ) ≤ Λ := by linarith [one_le_log_approximation_scale F]
  have hbl : 8 * (finrank ℚ F : ℝ) ^ 2 ≤ Real.exp Λ := by
    refine (eight_degree_sq_le_integralBasisConst F).trans ?_
    calc integralBasisConstant F = Real.exp (Real.log (integralBasisConstant F)) :=
          (Real.exp_log (by unfold integralBasisConstant; positivity)).symm
      _ ≤ Real.exp Λ := Real.exp_le_exp.2 (by linarith [one_le_log_approximation_scale F])
  obtain ⟨δ, hMem, hEvalNe, hDeltaHeight, hDetInv⟩ := exists_bounded_different_element F
  have hHouseLe : house (δ : F) ≤ Real.exp Λ := hDeltaHeight.trans (Real.exp_le_exp.2 hScaleLe)
  choose isChartPlace hChartLift2 hDegBound28 using hD F r s ℓ Λ δ hP hMem hHouseLe
  have hsurj : Function.Surjective (value2 s) := fun x => (hP.jacobianMatrix.lift x).imp fun c hc => hc.1
  have hmem := hPow F r a s δ hEvalNe hsurj (fun i => ⟨isChartPlace i, hChartLift2 i⟩) P hPSpec
  obtain ⟨κ, hSpan, hKappaSpec⟩ := hK F r s ℓ Λ hP
  have hEvalZero : ∀ j, aeval s (κ j) = 0 := fun j => by
    have h : κ j ∈ evaluationIdeal s := hSpan ▸ Ideal.subset_span ⟨j, rfl⟩
    exact RingHom.mem_ker.1 h
  rw [← hSpan] at hmem
  obtain ⟨q, hq⟩ := subst_taylor_ideal_pow_congr_sum s κ hEvalZero a P hmem
  have hDeltaPowNe : δ ^ a ≠ 0 := pow_ne_zero _ hEvalNe
  choose c hc using fun f => principal_ideal_approximation F (q f) (δ ^ a) hDeltaPowNe
  obtain ⟨xr, hxr⟩ : ∃ xr : (Fin a → Fin (4 ^ r)) → 𝓞 F, ∀ f, xr f = q f - c f * δ ^ a :=
      ⟨_, fun _ => rfl⟩
  have hConstLe : idealApproximationConstant F ≤ Real.exp Λ := by
    refine le_trans ?_ (Real.exp_le_exp.2 hScaleLe)
    unfold logApproximationScale
    rw [Real.exp_add, Real.exp_log (by linarith [two_le_ideal_approximation_constant F])]
    have := Real.one_le_exp (fieldConstant_nonneg4 F)
    nlinarith [two_le_ideal_approximation_constant F]
  have hRemHouse : ∀ f, house ((xr f : 𝓞 F) : F) ≤ Real.exp ((a + 1) * Λ) := by
    intro f
    have hDeltaPowHouse : house (((δ ^ a : 𝓞 F)) : F) ≤ Real.exp (a * Λ) := by
      push_cast
      calc house ((δ : F) ^ a) ≤ house (δ : F) ^ a := (house_pow _ _).le
        _ ≤ Real.exp Λ ^ a := pow_le_pow_left₀ (house_nonneg _) hHouseLe a
        _ = Real.exp (a * Λ) := (Real.exp_nat_mul Λ a).symm
    apply house_le_of_forall_infinitePlace
    intro w
    rw [hxr f]
    calc w ((q f - c f * δ ^ a : 𝓞 F) : F) ≤ idealApproximationConstant F * w ((δ ^ a : 𝓞 F) : F) := hc f w
      _ ≤ Real.exp Λ * Real.exp (a * Λ) :=
          mul_le_mul hConstLe ((infinitePlace_le_house3 w _).trans hDeltaPowHouse) (by positivity) (by positivity)
      _ = Real.exp ((a + 1) * Λ) := by rw [← Real.exp_add]; ring_nf
  have hKappaOrder : ∀ j, congrBelowDegree 1 (taylorExpansion s (κ j)) 0 := fun j => by
    simpa [hEvalZero j] using subst_taylor_congr_constant s (κ j)
  have hProdOrder : ∀ f : Fin a → Fin (4 ^ r), congrBelowDegree a (taylorExpansion s (∏ k, κ (f k))) 0 := fun f => by
    have h := (congrBelowDegree.prod_pow2 Finset.univ (α := fun k => taylorExpansion s (κ (f k)))
      (β := fun k => taylorExpansion s (κ (f k))) (fun _ => 1) (fun k _ => fun _ _ => rfl)
          (fun k _ => hKappaOrder (f k))).2
    simp only [pow_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        mul_one] at h
    rwa [subst_taylor_hom_prod]
  obtain ⟨baseMap, hEtaNonneg⟩ : ∃ η : MvPolynomial (Fin r) (𝓞 F), η = ∑ f,
      C (c f) * taylorExpansion s (∏ k, κ (f k)) :=
    ⟨_, rfl⟩
  have hEtaOrder : congrBelowDegree a baseMap 0 := by
    have h := congrBelowDegree.sum2 Finset.univ (fun f _ => congrBelowDegree.const_mul3 (c f) (hProdOrder f))
    simpa [← hEtaNonneg] using h
  have hsplit : (∑ f, C (q f) * taylorExpansion s (∏ k, κ (f k))) =
      ∑ f, C (xr f) * taylorExpansion s (∏ k, κ (f k)) + C (δ ^ a) * baseMap := by
    rw [hEtaNonneg, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [hxr f]
    simp only [map_sub, map_mul]
    ring
  have hPOrder : congrBelowDegree (a + 1) (taylorExpansion s P)
      (∑ f, C (xr f) * taylorExpansion s (∏ k, κ (f k)) + C (δ ^ a) * baseMap) :=
    hsplit ▸ hq
  have hhom := congr_homogeneous_part_of_vanishing hEtaOrder
  have hGenOrder : ∀ i, congrBelowDegree 1 (taylorExpansion s (isChartPlace i)) 0 := fun i => by
    refine congrBelowDegree.trans' (congrBelowDegree.mono (hChartLift2 i) (by norm_num)) ?_
    intro μ hμ
    have : μ = 0 := by rwa [Nat.lt_one_iff, Finsupp.degree_eq_zero_iff] at hμ
    subst this
    simp [coeff_C_mul, coeff_X]
  have hPi : ∀ μ ∈ Finset.finsuppAntidiag (Finset.univ : Finset (Fin r)) a,
      congrBelowDegree (a + 1) (taylorExpansion s (∏ i, isChartPlace i ^ μ i)) (C (δ ^ a) * monomial μ 1) ∧
      congrBelowDegree a (taylorExpansion s (∏ i, isChartPlace i ^ μ i)) 0 := by
    intro μ hμ
    rw [Finset.mem_finsuppAntidiag] at hμ
    have h := congrBelowDegree.prod_pow2 Finset.univ (α := fun i => taylorExpansion s (isChartPlace i)) (β := fun i => C δ * X i)
      (fun i => μ i) (fun i _ => hChartLift2 i) (fun i _ => hGenOrder i)
    simp only [hμ.1] at h
    have e2 : (∏ i, (C δ * X i : MvPolynomial (Fin r) (𝓞 F)) ^ μ i) = C (δ ^ a) * monomial μ 1 := by
      have hm : (monomial μ (1 : 𝓞 F)) = ∏ i, (X i : MvPolynomial (Fin r) (𝓞 F)) ^ μ i := by
        rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype]
        intro i; simp
      rw [hm, ← hμ.1, ← Finset.prod_pow_eq_pow_sum, map_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [mul_pow, map_pow]
    rw [subst_taylor_prod_pow, ← e2]
    exact h
  have hlift : ∀ x : 𝓞 F, ∃ Q : MvPolynomial (Fin r) ℤ,
      hasWeightedPolynomialBound ℓ 1 Q (8 * (finrank ℚ F : ℝ) ^ 2 * house (x : F) + Real.exp (2 * Λ)) ∧
          aeval s Q = x := by
    intro x
    obtain ⟨hxSpec, hcx, hw⟩ := hV F r s ℓ Λ hP x
    obtain ⟨Q, hQ, hQs⟩ := (hN F r 1 1 1 s ℓ _ 0 hs).2.2 hxSpec hw
    exact ⟨Q, hQ, hQs.trans hcx⟩
  choose GoodParams hLiftBound11 hTaylorF using fun f => hlift (xr f)
  choose Le hMain3 hTaylorMu using fun μ : Fin r →₀ ℕ => hlift (baseMap.coeff μ)
  have hMulMem8 : ∀ (k k' : ℕ) (P P' : MvPolynomial (Fin r) ℤ) (B B' : ℝ), hasWeightedPolynomialBound ℓ k P B →
      hasWeightedPolynomialBound ℓ k' P' B' →
      hasWeightedPolynomialBound ℓ (k + k') (P * P') (Real.exp (k * r) * (B * B')) :=
    fun k k' P P' B B' => (hN F r k k' 0 s ℓ B B' hs).2.1 P P'
  have hProdBound : ∀ f : Fin a → Fin (4 ^ r), hasWeightedPolynomialBound ℓ (a * 2) (∏ k, κ (f k))
      (Real.exp (8 * Λ) ^ a * Real.exp (2 * r * a ^ 2)) := fun f => by
    have h := hasWeightedPolynomialBound.prod_pow2 hMulMem8 Finset.univ (fun k => κ (f k)) (fun _ => 1) (k := 2)
      (Real.exp_pos _).le (fun k _ => hKappaSpec (f k))
    simp only [pow_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        mul_one] at h
    convert h using 2
  refine ⟨∑ f, GoodParams f * ∏ k, κ (f k) +
    ∑ μ ∈ Finset.finsuppAntidiag Finset.univ a, Le μ * ∏ i, isChartPlace i ^ μ i, ?_, ?_⟩
  · have h1 : congrBelowDegree (a + 1) (taylorExpansion s (∑ f, GoodParams f * ∏ k, κ (f k)))
        (∑ f, C (xr f) * taylorExpansion s (∏ k, κ (f k))) := by
      rw [subst_taylor_sum]
      refine congrBelowDegree.sum2 _ fun f _ => ?_
      rw [subst_taylor_hom_mul]
      have h := congrBelowDegree.mul (m := 0) (k := a) (α := taylorExpansion s (GoodParams f)) (β := C (xr f))
        (by simpa [hTaylorF f] using subst_taylor_congr_constant s (GoodParams f))
            (fun μ hμ => absurd hμ (Nat.not_lt_zero _))
        (fun _ _ => rfl) (hProdOrder f)
      rwa [zero_add] at h
    have h2 : congrBelowDegree (a + 1) (taylorExpansion s (∑ μ ∈ Finset.finsuppAntidiag Finset.univ a, Le μ * ∏ i,
        isChartPlace i ^ μ i))
        (C (δ ^ a) * ∑ μ ∈ Finset.finsuppAntidiag Finset.univ a, monomial μ (baseMap.coeff μ)) := by
      rw [subst_taylor_sum, Finset.mul_sum]
      refine congrBelowDegree.sum2 _ fun μ hμ => ?_
      rw [subst_taylor_hom_mul]
      have h := congrBelowDegree.mul (m := 0) (k := a) (α := taylorExpansion s (Le μ)) (β := C (baseMap.coeff μ))
        (by simpa [hTaylorMu μ] using subst_taylor_congr_constant s (Le μ))
            (fun μ hμ => absurd hμ (Nat.not_lt_zero _))
        (hPi μ hμ).1 (hPi μ hμ).2
      rw [zero_add] at h
      convert h using 1
      rw [C_mul_monomial, C_mul_monomial, C_mul_monomial, mul_one, mul_comm]
    have h3 := congrBelowDegree.const_mul3 (δ ^ a) (congrBelowDegree.symm' hhom)
    have h4 := congrBelowDegree.add h1 (congrBelowDegree.trans' h2 h3)
    rw [← subst_taylor_hom_add] at h4
    exact congrBelowDegree.trans' h4 (congrBelowDegree.symm' hPOrder)
  · have hTermBound13 : ∀ f : Fin a → Fin (4 ^ r), hasWeightedPolynomialBound ℓ (4 * a + 1) (GoodParams f * ∏ k, κ (f k))
        (Real.exp r * ((8 * (finrank ℚ F : ℝ) ^ 2 * Real.exp ((a + 1) * Λ) + Real.exp (2 * Λ)) *
          (Real.exp (8 * Λ) ^ a * Real.exp (2 * r * a ^ 2)))) := fun f => by
      have h := hMulMem8 1 (a * 2) _ _ _ _ (hLiftBound11 f) (hProdBound f)
      refine hasWeightedPolynomialBound.mono h (by omega) ?_
      rw [Nat.cast_one, one_mul]
      gcongr
      exact hRemHouse f
    have hS1 := hasWeightedPolynomialBound.sum2 Finset.univ (fun f _ => hTermBound13 f)
    have hCoeffBound : ∀ μ ∈ Finset.finsuppAntidiag (Finset.univ : Finset (Fin r)) a,
        house ((baseMap.coeff μ : 𝓞 F) : F) ≤ B + (4 : ℝ) ^ (r * a) * (Real.exp ((a + 1) * Λ) *
          (Real.exp (2 * (a * 2) * r) * (Real.exp (8 * Λ) ^ a * Real.exp (2 * r * a ^ 2)))) := by
      intro μ hμ
      have hDegree2 : μ.degree = a := by
        rw [Finset.mem_finsuppAntidiag] at hμ; rw [Finsupp.degree_eq_sum]; exact hμ.1
      have hc := hPOrder μ (by omega)
      have hc' : (taylorExpansion s P).coeff μ =
          ∑ f, xr f * (taylorExpansion s (∏ k, κ (f k))).coeff μ + δ ^ a * baseMap.coeff μ := by
        rw [hc, show ∀ p q : MvPolynomial (Fin r) (𝓞 F), (p + q).coeff μ =
            p.coeff μ + q.coeff μ from
          fun p q => by simp, coeff_sum, coeff_C_mul]
        simp only [coeff_C_mul]
      have hDeltaNe : (δ : F) ≠ 0 := by exact_mod_cast hEvalNe
      have he : ((baseMap.coeff μ : 𝓞 F) : F) = ((δ : F)⁻¹) ^ a *
          (((taylorExpansion s P).coeff μ : F) + (-1 : ℤ) * ∑ f, ((xr f : 𝓞 F) : F) *
            (((taylorExpansion s (∏ k, κ (f k))).coeff μ : 𝓞 F) : F)) := by
        have hinv : (δ : F) ^ a * ((δ : F)⁻¹) ^ a = 1 := by
          rw [← mul_pow, mul_inv_cancel₀ hDeltaNe, one_pow]
        rw [hc']; push_cast; linear_combination (-((baseMap.coeff μ : 𝓞 F) : F)) * hinv
      have hA : house (((taylorExpansion s P).coeff μ : 𝓞 F) : F) ≤ B := by
        have h := hle μ (by omega)
        refine le_trans ?_ h
        exact le_mul_of_one_le_right (house_nonneg _) (Real.one_le_exp (by positivity))
      have hKc : ∀ f : Fin a → Fin (4 ^ r),
          house ((((taylorExpansion s (∏ k, κ (f k))).coeff μ : 𝓞 F)) : F) ≤
          Real.exp (2 * (a * 2) * r) * (Real.exp (8 * Λ) ^ a * Real.exp (2 * r * a ^ 2)) := by
        intro f
        have h := (hN F r (a * 2) 0 (a + 1) s ℓ _ 0 hs).1 _ (hProdBound f) μ (by omega)
        push_cast at h
        refine le_trans ?_ h
        exact le_mul_of_one_le_right (house_nonneg _) (Real.one_le_exp (by positivity))
      have hS : house (∑ f, ((xr f : 𝓞 F) : F) *
          (((taylorExpansion s (∏ k, κ (f k))).coeff μ : 𝓞 F) : F)) ≤
          (4 : ℝ) ^ (r * a) * (Real.exp ((a + 1) * Λ) *
            (Real.exp (2 * (a * 2) * r) * (Real.exp (8 * Λ) ^ a * Real.exp (2 * r * a ^ 2)))) := by
        refine (house_sum_le_sum_house _ _).trans ?_
        refine (Finset.sum_le_sum fun f _ => (house_mul_le _ _).trans
          (mul_le_mul (hRemHouse f) (hKc f) (house_nonneg _) (by positivity))).trans ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_fin,
          nsmul_eq_mul]
        push_cast
        rw [← pow_mul]
      rw [he]
      calc house (((δ : F)⁻¹) ^ a * (((taylorExpansion s P).coeff μ : F) + (-1 : ℤ) * ∑ f,
            ((xr f : 𝓞 F) : F) *
            (((taylorExpansion s (∏ k, κ (f k))).coeff μ : 𝓞 F) : F)))
          ≤ house ((δ : F)⁻¹) ^ a * (house (((taylorExpansion s P).coeff μ : 𝓞 F) : F) + house
              (((-1 : ℤ) : F)) *
            house (∑ f, ((xr f : 𝓞 F) : F) *
                (((taylorExpansion s (∏ k, κ (f k))).coeff μ : 𝓞 F) : F))) := by
            refine (house_mul_le _ _).trans ?_
            rw [← house_pow]
            exact mul_le_mul_of_nonneg_left
                ((house_add_le _ _).trans (add_le_add le_rfl (house_mul_le _ _)))
              (house_nonneg _)
        _ ≤ 1 ^ a * (B + 1 * ((4 : ℝ) ^ (r * a) * (Real.exp ((a + 1) * Λ) *
            (Real.exp (2 * (a * 2) * r) *
                (Real.exp (8 * Λ) ^ a * Real.exp (2 * r * a ^ 2)))))) := by
            simp only [house_intCast, abs_neg, abs_one, Int.cast_one, one_mul]
            exact mul_le_mul (pow_le_pow_left₀ (house_nonneg _) hDetInv a) (by linarith [hA, hS])
              (add_nonneg (house_nonneg _) (house_nonneg _)) (by positivity)
        _ = _ := by ring
    have hUpperBound : ∀ μ ∈ Finset.finsuppAntidiag (Finset.univ : Finset (Fin r)) a,
        hasWeightedPolynomialBound ℓ (4 * a + 1) (Le μ * ∏ i, isChartPlace i ^ μ i)
        (Real.exp r * ((8 * (finrank ℚ F : ℝ) ^ 2 *
            (B + (4 : ℝ) ^ (r * a) * (Real.exp ((a + 1) * Λ) *
          (Real.exp (2 * (a * 2) * r) * (Real.exp (8 * Λ) ^ a * Real.exp (2 * r * a ^ 2))))) +
          Real.exp (2 * Λ)) * (Real.exp (40 * Λ) ^ a * Real.exp (4 * r * a ^ 2)))) := fun μ hμ => by
      have hsum : ∑ i, μ i = a := (Finset.mem_finsuppAntidiag.1 hμ).1
      have hSumBound := hasWeightedPolynomialBound.prod_pow2 hMulMem8 Finset.univ isChartPlace (fun i => μ i) (k := 4) (Real.exp_pos _).le
        (fun i _ => hDegBound28 i)
      simp only [hsum, Nat.cast_ofNat] at hSumBound
      have h := hMulMem8 1 (a * 4) _ _ _ _ (hMain3 μ) hSumBound
      refine hasWeightedPolynomialBound.mono h (by omega) ?_
      rw [Nat.cast_one, one_mul]
      gcongr
      exact hCoeffBound μ hμ
    have hAddBound := hasWeightedPolynomialBound.add hS1 (hasWeightedPolynomialBound.sum2 _ hUpperBound)
    refine hasWeightedPolynomialBound.mono hAddBound le_rfl ?_
    rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_fin,
      nsmul_eq_mul, nsmul_eq_mul]
    push_cast
    rw [← pow_mul]
    exact elimination_cost_le_exp a r Λ B _ _ hOneLeLam hRLeLam hB (by positivity) hbl (card_finsupp_antidiag_le_pow r a)

end ArithmeticCore.NumberFields
