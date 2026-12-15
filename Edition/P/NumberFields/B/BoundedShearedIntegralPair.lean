/- Reading edition
Combines balanced integral representatives, shear identities, height estimates and loss
invariance to obtain a bounded sheared pair with nonzero form evaluation.
-/

import P.NumberFields.I.IntegralCoordinatesAndWittGraphData

noncomputable section
namespace ArithmeticCore.NumberFields.CoordDual.Data2
open NumberField Module MvPolynomial ArithmeticCore.HeightElimination ArithmeticCore.NumberFields

variable {F : Type} [Field F] [NumberField F]

private theorem eval_smul_of_isHomogeneous {R : Type} [CommRing R] {q : ℕ} {G : MvPolynomial (Fin 2) R}
    (hG : G.IsHomogeneous q) (c : R) (v : Fin 2 → R) : eval (c • v) G = c ^ q * eval v G := by
  simp only [eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have hDegSum : ∑ i, e i = q := by
    rw [← Finsupp.degree_eq_sum]
    by_contra hNonzero
    exact (mem_support_iff.mp he) (hG.coeff_eq_zero hNonzero)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hDegSum]
  ring

private theorem eval_ne_zero_of_proportional_pair {R : Type} [CommRing R] [IsDomain R] {q : ℕ} {G : MvPolynomial (Fin 2) R}
    (hG : G.IsHomogeneous q) {a b a₁ b₁ : R} (hb₁ : b₁ ≠ 0) (hab : a₁ * b = b₁ * a) (hWitness : eval ![a, b] G ≠ 0) :
    eval ![a₁, b₁] G ≠ 0 := by
  intro h0
  have hSmulEq : b • ![a₁, b₁] = b₁ • ![a, b] := by
    simp only [Matrix.smul_cons, Matrix.smul_empty, smul_eq_mul]
    rw [mul_comm b a₁, hab, mul_comm b b₁]
  have h1 : eval (b • ![a₁, b₁]) G = eval (b₁ • ![a, b]) G := by rw [hSmulEq]
  rw [eval_smul_of_isHomogeneous hG, eval_smul_of_isHomogeneous hG, h0, mul_zero] at h1
  exact mul_ne_zero (pow_ne_zero _ hb₁) hWitness h1.symm

private theorem logHouse_le_log_of_places_le {x : 𝓞 F} {B : ℝ} (hB : 1 ≤ B) (hx : ∀ w : InfinitePlace F, w (x : F) ≤ B) :
    logHouse x ≤ Real.log B := by
  unfold logHouse
  refine Real.log_le_log (lt_max_of_lt_left one_pos) (max_le hB ?_)
  refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun φ => ?_
  have := hx (InfinitePlace.mk φ)
  rwa [InfinitePlace.apply] at this

private theorem log_house_le_of_house_le_exp4 {x : 𝓞 F} {H : ℝ} (hH : 0 ≤ H) (hx : house (x : F) ≤ Real.exp H) : logHouse x ≤ H := by
  unfold logHouse
  calc Real.log (max 1 (house (x : F))) ≤ Real.log (Real.exp H) :=
        Real.log_le_log (lt_max_of_lt_left one_pos) (max_le (Real.one_le_exp hH) hx)
    _ = H := Real.log_exp H

theorem bounded_sheared_pair_of_components (hB : BalancedIntegralPairExists) (hC : NumberFieldConstantBounds) (hSC : ArithmeticCore.Gadget.BoundedGoodShearExists)
    (hSA : ArithmeticCore.Gadget.ShearIdentities) (hSK : ArithmeticCore.Gadget.ShearCoeffLogHouseBound) (hV : ArithmeticCore.Gadget.HomogeneousEvalLogHouseBound)
    (hR : ArithmeticCore.Gadget.EvaluationRadicalBound) (hTS : ArithmeticCore.Gadget.ProjectiveLossInvariance)
    (hRel17 : ArithmeticCore.Gadget.ShearLossInvariance) : BoundedShearedPairExists := by
  intro F _ _ q G H a b hG hH hcoeff hb hWitness hL
  obtain ⟨-, hμ, -, -, -⟩ := hC F
  obtain ⟨a₁, b₁, hb₁, hab, hSpan2, hnorm⟩ := hB F a b hb
  set h := StatementData.ht ((a : F) / b)
  set μ := idealApproximationConstant F
  set L := Real.log (2 * (finrank ℚ F + q + 1))
  have hGNeZero : G ≠ 0 := by rintro rfl; simp at hWitness
  have hMuPos : 0 < μ := by linarith
  have hLogTwoPos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLogTwoLe : Real.log 2 ≤ Real.log μ := Real.log_le_log (by norm_num) hμ
  have hLogTwoLeL : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by nlinarith)
  have hHNonneg : 0 ≤ h := by linarith
  have hLogExp : Real.log (3 * μ * Real.exp h) = logApproximationFactor F + h := by
    rw [Real.log_mul (by positivity) (Real.exp_pos h).ne', Real.log_exp]; rfl
  have hB1 : 1 ≤ 3 * μ * Real.exp h := by nlinarith [Real.one_le_exp hHNonneg]
  have hPlaceLower : ∀ w : InfinitePlace F, h + Real.log μ ≤ Real.log (max (w (a₁ : F)) (w (b₁ : F))) := by
    intro w
    calc h + Real.log μ = Real.log (μ * Real.exp h) := by
          rw [Real.log_mul hMuPos.ne' (Real.exp_pos h).ne', Real.log_exp]; ring
      _ ≤ _ := Real.log_le_log (by positivity) (hSpan2 w).1
  obtain ⟨j, hj, hjSpec, hwx⟩ := hSC F q G hGNeZero hG a₁ b₁ _ hPlaceLower
  obtain ⟨-, hEvalShift, hIdealShift, -, -⟩ := hSA (𝓞 F) (j : 𝓞 F) G
  have hEvalEq : eval ![a₁ + j * b₁, b₁] (shearPolynomial j G) = eval ![a₁, b₁] G := hEvalShift a₁ b₁
  have hv₁ : eval ![a₁, b₁] G ≠ 0 := eval_ne_zero_of_proportional_pair hG hb₁ hab hWitness
  have hxc : ((a₁ + j * b₁ : 𝓞 F) : F) = (a₁ : F) + j * b₁ := by push_cast; rfl
  have hSpanEq : Ideal.span {a₁ + (j : 𝓞 F) * b₁, b₁} = Ideal.span {a₁, b₁} :=
    Ideal.span_pair_add_mul_right a₁ b₁ _
  have hjBound : ((j : ℝ) + 1) ≤ finrank ℚ F + q + 1 := by exact_mod_cast Nat.succ_le_succ hj
  have hFinrankPos : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hCoeffHouse : ∀ i, logHouse (G.coeff i) ≤ H := fun i => log_house_le_of_house_le_exp4 hH (hcoeff i)
  have hHouseBound : ∀ c : 𝓞 F, (∀ w : InfinitePlace F, w (c : F) ≤ 3 * μ * Real.exp h) → logHouse c ≤ h + logApproximationFactor F :=
    fun c hc => (logHouse_le_log_of_places_le hB1 hc).trans hLogExp.le |>.trans (by linarith)
  have ha₁ : logHouse a₁ ≤ h + logApproximationFactor F := hHouseBound a₁ fun w => (le_max_left _ _).trans (hSpan2 w).2
  have hb1House : logHouse b₁ ≤ h + logApproximationFactor F := hHouseBound b₁ fun w => (le_max_right _ _).trans (hSpan2 w).2
  refine ⟨j, a₁ + j * b₁, b₁, hj, by linear_combination hab, hb₁, ?_, ?_, ?_, ?_, hb1House, ?_, ?_, ?_, ?_⟩
  · show ArithmeticCore.Gadget.evalBinaryForm (ArithmeticCore.Gadget.shearMatrix (j : 𝓞 F) G) 0 1 ≠ 0
    rw [hIdealShift]
    exact hjSpec
  · rw [hEvalEq]; exact hv₁
  · intro w
    have h1 := hwx w
    rw [← hxc] at h1
    have h2 : h - L ≤ Real.log (w ((a₁ + j * b₁ : 𝓞 F) : F)) := by linarith
    refine ⟨?_, h2⟩
    by_contra hlt
    have := Real.log_nonpos (apply_nonneg w _) (le_of_lt (not_le.mp hlt))
    linarith
  · have hx : ∀ w : InfinitePlace F, w ((a₁ + j * b₁ : 𝓞 F) : F) ≤ ((j : ℝ) + 1) * (3 * μ * Real.exp h) := by
      intro w
      have hA := (le_max_left _ _).trans (hSpan2 w).2
      have hPlaceLe := (le_max_right _ _).trans (hSpan2 w).2
      rw [hxc, ← InfinitePlace.norm_embedding_eq w, map_add, map_mul, map_natCast]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_natCast, InfinitePlace.norm_embedding_eq, InfinitePlace.norm_embedding_eq]
      nlinarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
    have hj1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
    refine (logHouse_le_log_of_places_le (one_le_mul_of_one_le_of_one_le hj1 hB1) hx).trans ?_
    rw [Real.log_mul (by positivity) (by positivity), hLogExp]
    linarith [Real.log_le_log (by positivity) hjBound]
  · rw [hSpanEq]; exact hnorm
  · rw [hEvalEq]
    refine (hV F q G H a₁ b₁ hG hH hCoeffHouse).trans ?_
    have hq : (0 : ℝ) ≤ q := q.cast_nonneg
    nlinarith [max_le ha₁ hb1House]
  · have hR2 := hR F q (ArithmeticCore.Gadget.shearMatrix (j : 𝓞 F) G) _ _ hb₁
      (show ArithmeticCore.Gadget.evalBinaryForm _ _ _ ≠ 0 by rw [hEvalShift]; exact hv₁)
    rw [hRel17, hTS F q G a b a₁ b₁ hG hb hb₁ hab, hSpanEq] at hR2
    rw [div_le_iff₀ hFinrankPos]
    have : binaryFormRadical q G a b = ArithmeticCore.Gadget.normalizedValuationLoss q G a b := rfl
    rw [this]
    exact hR2.trans (by linarith)
  · intro i
    refine (hSK F q G H j hG hH hCoeffHouse i).trans ?_
    have hq : (0 : ℝ) ≤ q := q.cast_nonneg
    have := Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left hjBound (by norm_num : (0 : ℝ) ≤ 2))
    nlinarith

end ArithmeticCore.NumberFields.CoordDual.Data2
