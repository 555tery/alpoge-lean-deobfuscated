/- Reading edition
Combines bounded linear combinations, sheared integral representatives, power scaling, and
power decomposition to construct integral solutions of the graph equations with arithmetic
bounds.
-/

import P.NumberFields.A.ArithmeticEstimatesForIntegralGraphData
import P.Arithmetic.L.LogHouseClosurePropertiesDuplicate
import P.Arithmetic.L.LogNormProductLemmasDuplicate

noncomputable section
namespace ArithmeticCore.NumberFields.CoordDual.Data2
open NumberField Module ArithmeticCore.HeightElimination ArithmeticCore.NumberFields
open scoped nonZeroDivisors

namespace BoundedLinearCombination
variable {F : Type} [Field F] [NumberField F]

theorem house_le_of_places_le2 (x : F) {B : ℝ} (hB : 0 ≤ B) (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  unfold house
  refine (pi_norm_le_iff_of_nonneg hB).2 fun φ => ?_
  have := h (InfinitePlace.mk φ)
  rwa [InfinitePlace.apply, ← NumberField.canonicalEmbedding.apply_at] at this

theorem place_le_house (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq]
  unfold house
  rw [← NumberField.canonicalEmbedding.apply_at]
  exact norm_le_pi_norm _ _

theorem place_sub_mul_le (w : InfinitePlace F) (a b c : F) : w (a - b * c) ≤ w a + w b * w c := by
  simp only [← InfinitePlace.norm_embedding_eq, map_sub, map_mul]
  exact (norm_sub_le _ _).trans (by rw [norm_mul])

theorem logHouse_le_log_of_house_le (x : 𝓞 F) {B : ℝ} (hB : 1 ≤ B) (h : house (x : F) ≤ B) : logHouse x ≤ Real.log B :=
  Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le hB h)

theorem log_house_le_log_add_log_house (x y : 𝓞 F) {B : ℝ} (hB : 1 ≤ B)
    (h : house (x : F) ≤ B * max 1 (house (y : F))) :
    logHouse x ≤ Real.log B + logHouse y := by
  have hy : (1 : ℝ) ≤ max 1 (house (y : F)) := le_max_left _ _
  calc logHouse x ≤ Real.log (B * max 1 (house (y : F))) :=
        logHouse_le_log_of_house_le x (one_le_mul_of_one_le_of_one_le hB hy) h
    _ = Real.log B + logHouse y := Real.log_mul (by linarith) (by linarith)

theorem span_pair_norm_bound_of_log_bound (x y : 𝓞 F) (hx : x ≠ 0) (hμ : 0 < idealApproximationConstant F)
    (hN : Real.log (Ideal.absNorm (Ideal.span {x, y}) : ℝ) ≤ finrank ℚ F * logApproximationFactor F) :
    ((Ideal.span {x, y} : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 ∧
      ((FractionalIdeal.absNorm ((Ideal.span {x, y} : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) :
          ℚ) : ℝ) ≤
        ∏ w : InfinitePlace F, (3 * idealApproximationConstant F) ^ w.mult := by
  refine ⟨?_, ?_⟩
  · rw [Ne, FractionalIdeal.coeIdeal_eq_zero]
    intro h
    have hmem : x ∈ (Ideal.span {x, y} : Ideal (𝓞 F)) := Ideal.subset_span (by simp)
    rw [h, Ideal.mem_bot] at hmem
    exact hx hmem
  · rw [FractionalIdeal.coeIdeal_absNorm, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
    push_cast
    rcases (Nat.cast_nonneg (α := ℝ) (Ideal.absNorm (Ideal.span {x, y}))).eq_or_lt with h0 | hpos
    · rw [← h0]; positivity
    · calc ((Ideal.absNorm (Ideal.span {x, y}) : ℕ) : ℝ) ≤ Real.exp (finrank ℚ F * logApproximationFactor F) :=
            (Real.log_le_iff_le_exp hpos).1 hN
        _ = (3 * idealApproximationConstant F) ^ finrank ℚ F := by
            rw [logApproximationFactor, ← Real.log_pow, Real.exp_log (by positivity)]

end BoundedLinearCombination

open BoundedLinearCombination in
theorem bounded_linear_combination_of_bounds (hB : fractionalIdealPlaceBounds) (hR : boundedIntegralRemainder) (hC : NumberFieldConstantBounds) :
    BoundedLinearCombination := by
  intro F _ _ x y hx hx1 hN
  have hμ : 2 ≤ idealApproximationConstant F := (hC F).2.1
  obtain ⟨hI0, hnorm⟩ := span_pair_norm_bound_of_log_bound x y hx (by linarith) hN
  obtain ⟨u, huBound, hu⟩ := hB F _ (fun _ => 3 * idealApproximationConstant F) hI0 (fun _ => by positivity) hnorm
  obtain ⟨M, hMI, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 huBound
  obtain ⟨s, t, hst⟩ := Ideal.mem_span_pair.1 hMI
  obtain ⟨c, hc⟩ := hR F t x hx
  set μ := idealApproximationConstant F with hMuDef
  have hM : ∀ w : InfinitePlace F, 3 * μ ^ 2 ≤ w (M : F) ∧ w (M : F) ≤ 9 * μ ^ 2 := fun w => by
    have := hu w
    exact ⟨by nlinarith [this.1], by nlinarith [this.2]⟩
  have hℓ : logApproximationFactor F = Real.log (3 * μ) := rfl
  refine ⟨s + c * y, t - c * x, M, by rw [← hst]; ring, ?_, ?_, ?_, ?_⟩
  · obtain ⟨w₀⟩ : Nonempty (InfinitePlace F) := inferInstance
    rintro rfl
    have := (hM w₀).1
    simp only [map_zero] at this
    nlinarith
  · have hHouseLe : house (M : F) ≤ (3 * μ) ^ 2 :=
      house_le_of_places_le2 _ (by positivity) fun w => (hM w).2.trans (by nlinarith)
    calc logHouse M ≤ Real.log ((3 * μ) ^ 2) := logHouse_le_log_of_house_le M (one_le_pow₀ (by linarith)) hHouseLe
      _ = 2 * logApproximationFactor F := by rw [Real.log_pow, hℓ]; norm_num
  · have ht : house (((t - c * x : 𝓞 F)) : F) ≤ (3 * μ) * max 1 (house (x : F)) :=
      house_le_of_places_le2 _ (by positivity) fun w => (hc w).trans (by
        have h1 : w (x : F) ≤ max 1 (house (x : F)) := (place_le_house w _).trans (le_max_right _ _)
        have h2 : (1 : ℝ) ≤ max 1 (house (x : F)) := le_max_left _ _
        nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ μ)])
    have := log_house_le_log_add_log_house (t - c * x) x (by linarith) ht
    rw [hℓ]; linarith
  · have key : ∀ w : InfinitePlace F, w ((s + c * y : 𝓞 F) : F) ≤ 9 * μ ^ 2 + μ * w (y : F) :=
        fun w => by
      have e : ((s + c * y : 𝓞 F) : F) * (x : F) = (M : F) - ((t - c * x : 𝓞 F) : F) * (y : F) := by
        rw [← hst]; push_cast; ring
      have hmul : w (((s + c * y : 𝓞 F) : F) * (x : F)) =
          w ((s + c * y : 𝓞 F) : F) * w (x : F) := by
        simp only [← InfinitePlace.norm_embedding_eq, map_mul]
      have hy0 : 0 ≤ w (y : F) := (norm_nonneg _).trans_eq (InfinitePlace.norm_embedding_eq w _)
      have h1 : w ((s + c * y : 𝓞 F) : F) * w (x : F) ≤ 9 * μ ^ 2 + μ * w (x : F) * w (y : F) := by
        rw [← hmul, e]
        refine (place_sub_mul_le w _ _ _).trans ?_
        nlinarith [(hM w).2, mul_le_mul_of_nonneg_right (hc w) hy0]
      have hxw := hx1 w
      rcases le_or_gt (w ((s + c * y : 𝓞 F) : F) - μ * w (y : F)) 0 with h | h
      · nlinarith
      · nlinarith [mul_le_mul_of_nonneg_left hxw h.le]
    have hs : house (((s + c * y : 𝓞 F)) : F) ≤ (3 * μ) ^ 3 * max 1 (house (y : F)) := by
      refine house_le_of_places_le2 _ (by positivity) fun w => (key w).trans ?_
      have h1 : w (y : F) ≤ max 1 (house (y : F)) := (place_le_house w _).trans (le_max_right _ _)
      have h2 : (1 : ℝ) ≤ max 1 (house (y : F)) := le_max_left _ _
      calc 9 * μ ^ 2 + μ * w (y : F) ≤ (9 * μ ^ 2 + μ) * max 1 (house (y : F)) := by
            nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ μ)]
        _ ≤ (3 * μ) ^ 3 * max 1 (house (y : F)) :=
            mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
    have := log_house_le_log_add_log_house (s + c * y) y (one_le_pow₀ (by linarith)) hs
    rw [Real.log_pow, ← hℓ] at this
    push_cast at this
    linarith

end ArithmeticCore.NumberFields.CoordDual.Data2

end

noncomputable section
namespace ArithmeticCore.NumberFields.CoordDual.Data2
open NumberField Module MvPolynomial ArithmeticCore.HeightElimination ArithmeticCore.NumberFields

variable {F : Type} [Field F] [NumberField F]

private theorem eval_smul_of_isHomogeneous {R : Type} [CommRing R] {q : ℕ}
    {G : MvPolynomial (Fin 2) R}
    (hG : G.IsHomogeneous q) (c : R) (v : Fin 2 → R) : eval (c • v) G = c ^ q * eval v G := by
  simp only [eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have hDegSum : ∑ i, e i = q := by
    rw [← Finsupp.degree_eq_sum]
    by_contra hNonzero
    exact (mem_support_iff.mp he) (hG.coeff_eq_zero hNonzero)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, hDegSum]
  ring

private theorem eval_ne_zero_of_proportional_pair {R : Type} [CommRing R] [IsDomain R] {q : ℕ}
    {G : MvPolynomial (Fin 2) R}
    (hG : G.IsHomogeneous q) {a b a₁ b₁ : R} (hb₁ : b₁ ≠ 0) (hab : a₁ * b = b₁ * a)
    (hWitness : eval ![a, b] G ≠ 0) :
    eval ![a₁, b₁] G ≠ 0 := by
  intro h0
  have hSmulEq : b • ![a₁, b₁] = b₁ • ![a, b] := by
    simp only [Matrix.smul_cons, Matrix.smul_empty, smul_eq_mul]
    rw [mul_comm b a₁, hab, mul_comm b b₁]
  have h1 : eval (b • ![a₁, b₁]) G = eval (b₁ • ![a, b]) G := by rw [hSmulEq]
  rw [eval_smul_of_isHomogeneous hG, eval_smul_of_isHomogeneous hG, h0, mul_zero] at h1
  exact mul_ne_zero (pow_ne_zero _ hb₁) hWitness h1.symm

private theorem logHouse_le_log_of_places_le {x : 𝓞 F} {B : ℝ} (hB : 1 ≤ B)
    (hx : ∀ w : InfinitePlace F, w (x : F) ≤ B) :
    logHouse x ≤ Real.log B := by
  unfold logHouse
  refine Real.log_le_log (lt_max_of_lt_left one_pos) (max_le hB ?_)
  refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun φ => ?_
  have := hx (InfinitePlace.mk φ)
  rwa [InfinitePlace.apply] at this

private theorem log_house_le_of_house_le_exp4 {x : 𝓞 F} {H : ℝ} (hH : 0 ≤ H) (hx : house (x : F) ≤ Real.exp H) :
    logHouse x ≤ H := by
  unfold logHouse
  calc Real.log (max 1 (house (x : F))) ≤ Real.log (Real.exp H) :=
        Real.log_le_log (lt_max_of_lt_left one_pos) (max_le (Real.one_le_exp hH) hx)
    _ = H := Real.log_exp H

theorem bounded_sheared_pair_of_components (hB : BalancedIntegralPairExists) (hC : NumberFieldConstantBounds) (hSC : ArithmeticCore.SquarefreeHomogeneousForm.BoundedGoodShearExists)
    (hSA : ArithmeticCore.SquarefreeHomogeneousForm.ShearIdentities) (hSK : ArithmeticCore.SquarefreeHomogeneousForm.ShearCoeffLogHouseBound)
    (hV : ArithmeticCore.SquarefreeHomogeneousForm.HomogeneousEvalLogHouseBound)
    (hR : ArithmeticCore.SquarefreeHomogeneousForm.EvaluationRadicalBound) (hTS : ArithmeticCore.SquarefreeHomogeneousForm.ProjectiveLossInvariance)
    (hRel17 : ArithmeticCore.SquarefreeHomogeneousForm.ShearLossInvariance) : BoundedShearedPairExists := by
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
  have hUpper : ∀ c : 𝓞 F, (∀ w : InfinitePlace F, w (c : F) ≤ 3 * μ * Real.exp h) → logHouse c ≤
      h + logApproximationFactor F :=
    fun c hc => (logHouse_le_log_of_places_le hB1 hc).trans hLogExp.le |>.trans (by linarith)
  have ha₁ : logHouse a₁ ≤ h + logApproximationFactor F := hUpper a₁ fun w => (le_max_left _ _).trans (hSpan2 w).2
  have hb1House : logHouse b₁ ≤ h + logApproximationFactor F := hUpper b₁ fun w => (le_max_right _ _).trans (hSpan2 w).2
  refine ⟨j, a₁ + j * b₁, b₁, hj, by linear_combination hab, hb₁, ?_, ?_, ?_, ?_, hb1House, ?_,
      ?_, ?_, ?_⟩
  · show ArithmeticCore.SquarefreeHomogeneousForm.evalBinaryForm (ArithmeticCore.SquarefreeHomogeneousForm.shearMatrix (j : 𝓞 F) G) 0 1 ≠ 0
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
  · have hx : ∀ w : InfinitePlace F, w ((a₁ + j * b₁ : 𝓞 F) : F) ≤
        ((j : ℝ) + 1) * (3 * μ * Real.exp h) := by
      intro w
      have hA := (le_max_left _ _).trans (hSpan2 w).2
      have hPlaceLe := (le_max_right _ _).trans (hSpan2 w).2
      rw [hxc, ← InfinitePlace.norm_embedding_eq w, map_add, map_mul, map_natCast]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_natCast, InfinitePlace.norm_embedding_eq,
          InfinitePlace.norm_embedding_eq]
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
  · have hMemRadical := hR F q (ArithmeticCore.SquarefreeHomogeneousForm.shearMatrix (j : 𝓞 F) G) _ _ hb₁
      (show ArithmeticCore.SquarefreeHomogeneousForm.evalBinaryForm _ _ _ ≠ 0 by rw [hEvalShift]; exact hv₁)
    rw [hRel17, hTS F q G a b a₁ b₁ hG hb hb₁ hab, hSpanEq] at hMemRadical
    rw [div_le_iff₀ hFinrankPos]
    have : binaryFormRadical q G a b = ArithmeticCore.SquarefreeHomogeneousForm.normalizedValuationLoss q G a b := rfl
    rw [this]
    exact hMemRadical.trans (by linarith)
  · intro i
    refine (hSK F q G H j hG hH hCoeffHouse i).trans ?_
    have hq : (0 : ℝ) ≤ q := q.cast_nonneg
    have := Real.log_le_log (by positivity)
        (mul_le_mul_of_nonneg_left hjBound (by norm_num : (0 : ℝ) ≤ 2))
    nlinarith

end ArithmeticCore.NumberFields.CoordDual.Data2

end

noncomputable section
namespace ArithmeticCore.NumberFields.CoordDual.Data2
open NumberField Module MvPolynomial ArithmeticCore.HeightElimination ArithmeticCore.NumberFields
open AuxiliaryTheory.CoordinateModels.PrimeFactorGroups (ex)

private theorem eval_rename_binary_variables {R : Type} [CommRing R] {r : ℕ} (z : witnessIndex r → R)
    (P : MvPolynomial (Fin 2) R) :
    eval z (rename ![(.inl 0 : witnessIndex r), .inl 1] P) = eval ![z (.inl 0), z (.inl 1)] P := by
  have hz : z ∘ ![(.inl 0 : witnessIndex r), .inl 1] = ![z (.inl 0), z (.inl 1)] := by
    funext i
    fin_cases i <;> rfl
  rw [eval_rename, hz]

private theorem one_le_place_pow_mul_prod_pow {F : Type} [Field F] [NumberField F] {n : ℕ} (x : 𝓞 F)
    (u : Fin n → 𝓞 F)
    (K : ℕ) (e : Fin n → ℕ) (w : InfinitePlace F) (hx : 1 ≤ w (x : F)) (hu : ∀ i, 1 ≤ w (u i : F)) :
    1 ≤ w ((x ^ K * ∏ i, u i ^ e i : 𝓞 F) : F) := by
  push_cast
  rw [map_mul, map_pow, map_prod]
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hx)
    (Finset.one_le_prod₀ fun i _ => by rw [map_pow]; exact one_le_pow₀ (hu i))

private theorem le_log_norm_of_le_log_places (hL : LogNormProperties) {F : Type} [Field F] [NumberField F]
    (x : 𝓞 F)
    (hx : x ≠ 0) (c : ℝ) (hc : ∀ w : InfinitePlace F, c ≤ Real.log (w (x : F))) : c ≤
        logNorm2 x := by
  have hxF : (x : F) ≠ 0 := by exact_mod_cast hx
  have hpos : ∀ w : InfinitePlace F, 0 < w (x : F) := fun w => w.pos_iff.mpr hxF
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hnorm : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ∏ w : InfinitePlace F, w (x : F) ^ w.mult := by
    rw [InfinitePlace.prod_eq_abs_norm, ← Algebra.coe_norm_int]
    push_cast
    rfl
  have hlog : Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| = ∑ w : InfinitePlace F,
      w.mult * Real.log (w (x : F)) := by
    rw [hnorm, Real.log_prod (fun w _ => (pow_pos (hpos w) _).ne')]
    simp [Real.log_pow]
  have hsum : finrank ℚ F * c ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (x : F)) := by
    rw [← InfinitePlace.sum_mult_eq, Nat.cast_sum, Finset.sum_mul]
    exact Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hc w) (Nat.cast_nonneg _)
  have key := (hL F x x hx hx).2.2.2.2
  rw [hlog] at key
  nlinarith

theorem integral_graph_data_of_components : ∀ (_ : NumberFieldConstantBounds) (_ : LogNormProperties) (_ : BoundedShearedPairExists) (_ : PowerScalingExists)
    (_ : BoundedPowerDecomposition) (_ : BoundedProductRelation) (_ : BoundedLinearCombination), IntegralGraphDataExists := by
  intro _ hL hP hN hU hS hB F _ _ q r K G H a b hr hG hH hAProp hb hab hh
  obtain ⟨j, x, y, hj, -, -, hlead, hY, hw, hLogX, hlBound, hnorm, hYBound, hMemRadical, hClosureAux⟩ :=
    hP F q G H a b hG hH hAProp hb hab hh
  set Y := eval ![x, y] (shearPolynomial j G) with hYDef
  obtain ⟨β, ζ, s₀, hZetaMul, hs₀, hSizeZeta, hBetaAux, hSplit⟩ := hN F r (by omega) Y hY
  obtain ⟨u, n₀, y', hn₀, hu0, hfac, hFacBound, hHeightYLower, hlu, hPsiSpec, hPsiAux, hwu⟩ := hU F r hr Y hY
  set ψ := ∏ i, u i ^ (ex r i - 1)
  have hx0 : x ≠ 0 := by
    obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
    have hxF : (x : F) ≠ 0 := w.pos_iff.mp (lt_of_lt_of_le one_pos (hw w).1)
    exact fun h => hxF (by rw [h]; exact_mod_cast rfl)
  have hPsiNeZero : ψ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hu0 i)
  have hProdNeZero : x ^ K * ψ ≠ 0 := mul_ne_zero (pow_ne_zero _ hx0) hPsiNeZero
  have hOneLePlace : ∀ w : InfinitePlace F, 1 ≤ w ((x ^ K * ψ : 𝓞 F) : F) := fun w =>
    one_le_place_pow_mul_prod_pow x u K _ w (hw w).1 fun i => hwu w i
  obtain ⟨ζ', ρ', hsplit, hRhoSpec, hZetaSpec⟩ := hS F β ζ s₀ (x ^ K * ψ) hZetaMul hProdNeZero hOneLePlace
  obtain ⟨s', t', M, hBezout, hMBound, hLogMax, hlt', hOneLeKappa⟩ := hB F x y hx0 (fun w => (hw w).1) hnorm
  have hHtLe : StatementData.ht ((a : F) / b) - Real.log (2 * (finrank ℚ F + q + 1)) ≤ logNorm2 x :=
    le_log_norm_of_le_log_places hL x hx0 _ fun w => (hw w).2
  have hlφ : logNorm2 (x ^ K * ψ) = K * logNorm2 x + logNorm2 ψ := by
    rw [(hL F (x ^ K) ψ (pow_ne_zero _ hx0) hPsiNeZero).2.2.1, (hL F x x hx0 hx0).2.2.2.1 K]
  have hLogHouseMul : logHouse (x ^ K * ψ) ≤ K * logHouse x + logHouse ψ := by
    linarith [(ArithmeticCore.F.log_house_norm_properties F (x ^ K) ψ).1, ArithmeticCore.F.logHouse_pow_le2 ArithmeticCore.F.log_house_norm_properties x K]
  refine ⟨j, Sum.elim ![x, y, β, Y * ζ ^ r, ζ', ρ', y', x ^ K * ψ, s', t'] u, s₀, n₀, M, ?_⟩
  refine
    { rel := ?_
      shift := hj
      lead := hlead
      value_ne_zero_iff_isUnitAt2 := hY
      ne := ⟨hs₀, hn₀, hMBound, hx0, hProdNeZero⟩
      coeff := hClosureAux
      const := ⟨hSizeZeta, hFacBound, hLogMax⟩
      value := hYBound
      point := ⟨hLogX, hlBound, hHtLe⟩
      unit := ⟨hBetaAux, hSplit⟩
      auxiliary_structure_of_components := ?_
      logHouseBound2 := ?_
      sizes := ⟨hRhoSpec, (by linarith : logHouse ρ' ≤ logHouse β + 3 * logApproximationFactor F), hHeightYLower, hOneLeKappa, hlt', hlu⟩ }
  · intro i
    fin_cases i <;>
      simp only [auxiliaryPolynomialSystem, eval_rename_binary_variables, Sum.elim_inl, Sum.elim_inr, map_sub, map_mul,
          map_add,
        map_pow, map_prod, eval_C, eval_X, Matrix.cons_val, Fin.reduceFinMk, Fin.isValue] <;>
      try simp only [← hYDef]
    · rw [← hZetaMul]; ring
    · exact sub_eq_zero.mpr hfac
    · exact sub_eq_zero.mpr hsplit
    · exact sub_self _
    · exact sub_eq_zero.mpr hBezout
  · show K * logNorm2 x + ((1 - 2 / (r : ℝ)) * logNorm2 Y - binaryFormRadical q G a b - logApproximationFactor F) ≤
      logNorm2 (x ^ K * ψ)
    rw [hlφ]
    linarith
  · show logHouse (x ^ K * ψ) ≤ K * logHouse x + logNorm2 Y + r ^ 4 * logApproximationFactor F
    linarith

end ArithmeticCore.NumberFields.CoordDual.Data2

end
