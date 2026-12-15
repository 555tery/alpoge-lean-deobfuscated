/- Reading edition
Collects a finite encoding of admissible rectangle shapes with cardinality bounds, height
nonnegativity, substitution identities for Jacobian charts, and several double exponential
and factorial growth estimates for descent levels.
-/

import P.Arithmetic.W.WittSubstitutionFiltrationLemmas
import P.Arithmetic.P.PairedTorsionStageConstruction
import P.Arithmetic.L.LocalExponentAndKernelBounds
import P.Arithmetic.R.RelativeHeightInequalityAndDescent

namespace ArithmeticCore.FixedDegree2.RectangleOrderCodes
open Fintype (card)

abbrev RectangleCode (s r W : ℕ) : Type :=
  Fin 3 × Bool × ((Fin s ⊕ Fin r) → Fin (2 * W + 1)) × (Fin s ⊕ Fin r) ×
      (Fin (s + 1) → Equiv.Perm (Fin (s + r)))

def RectangleCode.exponent16 {s r W : ℕ} (c : RectangleCode s r W) (l : Fin s ⊕ Fin r) : ℤ :=
  if c.1 = 0 then 0 else ((c.2.2.1 l : ℕ) : ℤ) - W

def RectangleCode.kind {s r W : ℕ} (c : RectangleCode s r W) : Fin 3 :=
  if c.1 = 1 ∧ c.exponent16 c.2.2.2.1 = 0 then 2 else c.1

def RectangleCode.toRectangleRepresentation2 {s r W : ℕ} (c : RectangleCode s r W) : RectangleRepresentation (Fin s ⊕ Fin r) :=
  ⟨c.kind, c.2.1, c.exponent16, c.2.2.2.1⟩

theorem RectangleCode.toRepresentation_isAdmissible {s r W : ℕ} (c : RectangleCode s r W) : c.toRectangleRepresentation2.IsAdmissible12 W := by
  refine ⟨fun l => ?_, fun h => ?_, fun h => ?_⟩
  · simp only [toRectangleRepresentation2, exponent16]
    split_ifs
    · simp
    · have := (c.2.2.1 l).isLt
      omega
  · funext l
    simp only [toRectangleRepresentation2, kind] at h ⊢
    split_ifs at h with h'
    · exact absurd h (by decide)
    · simp [exponent16, h]
  · simp only [toRectangleRepresentation2, kind] at h ⊢
    split_ifs at h with h'
    · exact absurd h (by decide)
    · intro h0
      exact h' ⟨h, h0⟩

theorem card_codeSpace_eq (s r W : ℕ) :
    card (RectangleCode s r W) = 3 * (2 * ((2 * W + 1) ^ (s + r) *
        ((s + r) * (s + r).factorial ^ (s + 1)))) := by
  simp only [RectangleCode, Fintype.card_prod, Fintype.card_fun, Fintype.card_perm, Fintype.card_fin,
    Fintype.card_bool, Fintype.card_sum]

private theorem six_mul_le_four_pow (K : ℕ) (hK : 2 ≤ K) : 6 * K ≤ 4 ^ (2 * K - 2) := by
  induction K, hK using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h : 2 * (n + 1) - 2 = (2 * n - 2) + 2 := by omega
    rw [h, pow_add]
    omega

theorem card_codeSpace_le {K s r W : ℕ} (hs : 0 < s) (hK : s + r ≤ K) (hW : (K + 1) ^ K ≤ W) :
    card (RectangleCode s r W) ≤ (W + 2) ^ (4 * K) := by
  rw [card_codeSpace_eq]
  rcases Nat.lt_or_ge K 2 with h1 | h2
  · obtain rfl : s = 1 := by omega
    obtain rfl : r = 0 := by omega
    obtain rfl : K = 1 := by omega
    norm_num
    nlinarith [Nat.zero_le W, sq_nonneg (W + 2), Nat.zero_le (W * W), Nat.zero_le (W * W * W)]
  · set n := s + r
    set A := W + 2
    have hA1 : 1 ≤ A := by omega
    have hKA : (K + 1) ^ K ≤ A := by omega
    have hfac : n.factorial ≤ A :=
      (Nat.factorial_le hK).trans ((Nat.factorial_le_pow K).trans
        ((Nat.pow_le_pow_left (by omega) K).trans hKA))
    have htwo : 2 ^ K ≤ A := (Nat.pow_le_pow_left (by omega) K).trans hKA
    have hbase : (2 * W + 1) ^ n ≤ A ^ (K + 1) := by
      calc (2 * W + 1) ^ n ≤ (2 * A) ^ n := Nat.pow_le_pow_left (by omega) n
        _ ≤ (2 * A) ^ K := Nat.pow_le_pow_right (by omega) hK
        _ = 2 ^ K * A ^ K := mul_pow 2 A K
        _ ≤ A * A ^ K := Nat.mul_le_mul_right _ htwo
        _ = A ^ (K + 1) := by ring
    have hFacPowLe : n.factorial ^ (s + 1) ≤ A ^ (K + 1) :=
      (Nat.pow_le_pow_left hfac _).trans (Nat.pow_le_pow_right hA1 (by omega))
    have h6 : 6 * K ≤ A ^ (2 * K - 2) :=
      (six_mul_le_four_pow K h2).trans (Nat.pow_le_pow_left
          ((Nat.pow_le_pow_right (by norm_num) h2).trans htwo) _)
    calc 3 * (2 * ((2 * W + 1) ^ n * (n * n.factorial ^ (s + 1))))
        = 6 * n * ((2 * W + 1) ^ n * n.factorial ^ (s + 1)) := by ring
      _ ≤ 6 * K * (A ^ (K + 1) * A ^ (K + 1)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 6 hK) (Nat.mul_le_mul hbase hFacPowLe)
      _ ≤ A ^ (2 * K - 2) * (A ^ (K + 1) * A ^ (K + 1)) := Nat.mul_le_mul_right _ h6
      _ = A ^ (4 * K) := by
          rw [← pow_add, ← pow_add]
          congr 1
          omega

end ArithmeticCore.FixedDegree2.RectangleOrderCodes

namespace ArithmeticCore.FixedDegree2
open Fintype (card)

namespace RectangleOrderEnumeration

private def exists_sum_bound {s r W : ℕ} (c : RectangleOrderCodes.RectangleCode s r W) :
    Fin (s + 1) → (Fin (s + r) ≃ Fin s ⊕ Fin r) :=
  fun j => (c.2.2.2.2 j).trans finSumFinEquiv.symm

private theorem exists_sign_vectors_with_rep_and_schedule {s r W : ℕ} (κ : RectangleRepresentation (Fin s ⊕ Fin r)) (hκ : κ.IsAdmissible12 W)
    (τ : Fin (s + 1) → (Fin (s + r) ≃ Fin s ⊕ Fin r)) :
    ∃ c : RectangleOrderCodes.RectangleCode s r W, c.toRectangleRepresentation2 = κ ∧ exists_sum_bound c = τ := by
  obtain ⟨hb, h0, h1⟩ := hκ
  have hlt : ∀ l, (κ.e l + W).toNat < 2 * W + 1 := fun l => by
    have := hb l
    omega
  refine ⟨(κ.kind, κ.real, fun l => ⟨(κ.e l + W).toNat, hlt l⟩, κ.i₀,
    fun j => (τ j).trans finSumFinEquiv), ?_, ?_⟩
  · have hExp : RectangleOrderCodes.RectangleCode.exponent16
        ((κ.kind, κ.real, fun l => ⟨(κ.e l + W).toNat, hlt l⟩, κ.i₀,
          fun j => (τ j).trans finSumFinEquiv) : RectangleOrderCodes.RectangleCode s r W) = κ.e := by
      funext l
      simp only [RectangleOrderCodes.RectangleCode.exponent16]
      split_ifs with hk
      · rw [h0 hk]
        rfl
      · have := hb l
        show (((κ.e l + W).toNat : ℕ) : ℤ) - W = κ.e l
        omega
    obtain ⟨k, b, e, i⟩ := κ
    simp only [RectangleOrderCodes.RectangleCode.toRectangleRepresentation2, RectangleOrderCodes.RectangleCode.kind, hExp]
    congr 1
    simp only at h1 ⊢
    split_ifs with h
    · exact absurd h.2 (h1 h.1)
    · rfl
  · funext j
    ext x
    simp [exists_sum_bound]

end RectangleOrderEnumeration

theorem finite_rectangle_order_encoding : RectangleOrderEnumeration := by
  intro s r K W hs hK hW
  refine ⟨RectangleOrderCodes.RectangleCode s r W, inferInstance, RectangleOrderCodes.RectangleCode.toRectangleRepresentation2,
    RectangleOrderEnumeration.exists_sum_bound, RectangleOrderCodes.card_codeSpace_le hs hK hW,
    RectangleOrderCodes.RectangleCode.toRepresentation_isAdmissible, fun κ hκ τ => ?_⟩
  obtain ⟨c, hc, hτ⟩ := RectangleOrderEnumeration.exists_sign_vectors_with_rep_and_schedule κ hκ τ
  exact ⟨c, hc, hτ⟩

end ArithmeticCore.FixedDegree2

namespace ArithmeticCore.FixedDegree2
open ArithmeticCore.V.FourPointHypotheses ArithmeticCore.NumberFields ArithmeticCore.UniformExplicitBoundsForm NumberField Module
open StatementData (ht)

private theorem fieldHeightConstant_nonneg2 (F : Type) [Field F] [NumberField F] : 0 ≤ fieldConstant2 F := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hD : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
  have hD' : (1 : ℝ) ≤ |(discr F : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast hD
  have h1 : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
  have h2 : 0 ≤ logRootDiscriminant F := div_nonneg (Real.log_nonneg hD') (by positivity)
  unfold fieldConstant2
  positivity

private theorem height_nonneg21 {F : Type} [Field F] [NumberField F] {γ : Type} [Fintype γ]
    (c : γ → F) : 0 ≤ parameterHeight c := by
  have h : 0 ≤ ∑ k, ht (c k) := Finset.sum_nonneg fun k _ =>
    div_nonneg (Height.zero_le_logHeight₁ (c k)) (Nat.cast_nonneg _)
  unfold parameterHeight
  linarith

private theorem hundred_mul_cube_le_baseGrowth (b : ℕ) : 100 * (b + 1) ^ 3 ≤ baseGrowth 0 b := by
  have h1 : (b + 1) ^ 3 ≤ (b + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h2 : 100 ≤ (b + 2) ^ 97 :=
    calc 100 ≤ 2 ^ 97 := by norm_num
      _ ≤ (b + 2) ^ 97 := Nat.pow_le_pow_left (by omega) 97
  calc 100 * (b + 1) ^ 3 ≤ (b + 2) ^ 97 * (b + 2) ^ 3 := Nat.mul_le_mul h2 h1
    _ = baseGrowth 0 b := by simp only [baseGrowth]; ring

private theorem baseGrowth_le_importedBound (hF : GrowthIterationProperties) (b : ℕ) : baseGrowth 0 b ≤ importedProjectiveLevelBound 0 2 b := by
  have h := ((hF 0).2.2 (baseGrowth 0) (hF 0).1).1 1 (9 ^ 2) b b (by norm_num) le_rfl
  rw [Function.iterate_one] at h
  exact h

private theorem hundred_mul_sq_le_importedBound (hF : GrowthIterationProperties) {K W g : ℕ} (hK : K ≤ W) (hW : W ≤ g) :
    100 * (K + 1) * (W + 1) ^ 2 ≤ importedProjectiveLevelBound 0 2 g := by
  have hK' : K + 1 ≤ g + 1 := by omega
  have hW' : (W + 1) ^ 2 ≤ (g + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  calc 100 * (K + 1) * (W + 1) ^ 2 ≤ 100 * (g + 1) * (g + 1) ^ 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 100 hK') hW'
    _ = 100 * (g + 1) ^ 3 := by ring
    _ ≤ baseGrowth 0 g := hundred_mul_cube_le_baseGrowth g
    _ ≤ importedProjectiveLevelBound 0 2 g := baseGrowth_le_importedBound hF g

theorem field_constant_bound_from_growth : FieldConstantBoundFromGrowth := by
  intro hF F _ _ K W g γ _ c J hK hW hIndexJ
  have hN : ((100 * (K + 1) * (W + 1) ^ 2 : ℕ) : ℝ) ≤ (importedProjectiveLevelBound 0 2 g : ℝ) := by
    exact_mod_cast hundred_mul_sq_le_importedBound hF hK hW
  have he := fieldHeightConstant_nonneg2 F
  have hh := height_nonneg21 c
  have hL : (0 : ℝ) ≤ (importedProjectiveLevelBound 0 2 g : ℝ) := Nat.cast_nonneg _
  calc ((100 * (K + 1) * (W + 1) ^ 2 : ℕ) : ℝ) * fieldConstant2 F
      ≤ (importedProjectiveLevelBound 0 2 g : ℝ) * fieldConstant2 F := mul_le_mul_of_nonneg_right hN he
    _ ≤ (importedProjectiveLevelBound 0 2 g : ℝ) * (parameterHeight c + fieldConstant2 F) :=
        mul_le_mul_of_nonneg_left (by linarith) hL
    _ ≤ J := hIndexJ

end ArithmeticCore.FixedDegree2

namespace ArithmeticCore.FixedDegree2

theorem small_tangent_of_zero_codimension : SmallTangentOfZeroCodimension :=
  fun _ _ _ _ _ _ _ hs hX hx hV => StageChainConstructionAssembly.KernelLocalData.exists_bounded_vecMul_of_identity hs hx hV hX

end ArithmeticCore.FixedDegree2

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.UniformExplicitBoundsForm
open ArithmeticCore.V.HeightBounds3.SubstMap (subst)

namespace TorsionChartEquationsVanish

theorem eval_subst_eq_eval_params_vars3 {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S)
    (q : MvPolynomial (γ ⊕ ι) ℤ) : eval x (subst c q) = evalParamsVars c x q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [subst, evalParamsVars]
  | add q q' hq hq' => simp only [subst, map_add] at hq hq' ⊢; rw [hq, hq']
  | mul_X q n hq =>
    simp only [subst, map_mul] at hq ⊢
    rw [hq]
    rcases n with j | l <;> simp [evalParamsVars]

theorem pderiv_subst {γ ι S : Type} [CommRing S] (c : γ → S) (l : ι)
    (q : MvPolynomial (γ ⊕ ι) ℤ) :
    pderiv l (subst c q) = subst c (pderiv (Sum.inr l) q) := by
  classical
  induction q using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add q q' hq hq' => simp only [subst, map_add] at hq hq' ⊢; rw [hq, hq']
  | mul_X q n hq =>
    simp only [subst] at hq ⊢
    rcases n with j | i
    · simp [hq]
    · by_cases h : i = l <;> simp [hq, h]

end TorsionChartEquationsVanish

open TorsionChartEquationsVanish in
theorem torsion_chart_equations_vanish : TorsionChartEquationsVanish := by
  intro F _ _ s r φ _ d k θ g 𝓛 c V A S ch h _ e i
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hApprox, -, -, -, -, -, hM, -⟩ := h
  obtain ⟨⟨C, -, hν⟩, -⟩ := hM
  rcases i with ⟨i, _ | a⟩
  · simp only [differenceChartEquations, Option.elim]
    rw [eval_subst_eq_eval_params_vars3]
    exact hApprox.zero i
  · simp only [differenceChartEquations, Option.elim]
    change ∑ l, eval d.x (pderiv l (subst c (𝓛.ρ i))) * (d.x l * d.ν l a) = 0
    have hcol : ∀ l, d.x l * d.ν l a = ∑ b, V b l * C b a := fun l => by
      rw [hν, Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [logTangentMatrix]
      field_simp [hApprox.ne_zero l]
    simp_rw [hcol, pderiv_subst, eval_subst_eq_eval_params_vars3, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun b _ => ?_
    have ht := hApprox.tangent b i
    calc ∑ l, evalParamsVars c d.x (pderiv (Sum.inr l) (𝓛.ρ i)) * (V b l * C b a)
        = (∑ l, evalParamsVars c d.x (pderiv (Sum.inr l) (𝓛.ρ i)) * V b l) * C b a := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun l _ => by ring
      _ = 0 := by rw [ht, zero_mul]

end ArithmeticCore.FixedDegree2

end

namespace ArithmeticCore.FixedDegree2

private theorem double_exp_mono3 {a b : ℕ} (h : a ≤ b) : 2 ^ 2 ^ a ≤ 2 ^ 2 ^ b :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

private theorem recursiveHeightThreshold_mono (d n : ℕ) {L L' : ℕ} (h : L ≤ L') :
    recursiveHeightThreshold d n L ≤ recursiveHeightThreshold d n L' := by
  unfold recursiveHeightThreshold mainScaleExponent
  exact Nat.mul_le_mul_left _ (by omega)

private theorem lt_recursive_height_threshold (d n L : ℕ) : L < recursiveHeightThreshold d n L := by
  unfold recursiveHeightThreshold mainScaleExponent
  calc L < L + 8 * (d + 3) + 1 := by omega
    _ ≤ _ := Nat.le_mul_of_pos_left _ (by positivity)

private theorem level_pow_le_double_exp (hDescentGrowth : DescentLevelGrowthBound) (d L : ℕ) :
    (descentProjectiveBound d L + 1) ^ (d + 1) ≤ 2 ^ 2 ^ (L + descentLevelIncrement d) :=
  ((Nat.pow_le_pow_left (by omega) _).trans
    (Nat.pow_le_pow_right (by omega) (by omega))).trans (hDescentGrowth d L)

private theorem initial_level_le_double_exp (baseBound12 : ProjectiveBoundMonotone) (hDescentGrowth : DescentLevelGrowthBound) (n d L : ℕ) :
    recursiveHeightFactor d n 0 L ≤ 2 ^ 2 ^ (L + descentLevelIncrement d) := by
  have h : recursiveHeightFactor d n 0 L ≤ descentProjectiveBound d L := by
    rw [recursiveHeightFactor]
    exact baseBound12 d _ _ (double_exp_mono3 (Nat.le_add_right L (8 * (d + 3))))
  calc recursiveHeightFactor d n 0 L ≤ descentProjectiveBound d L + 2 := by omega
    _ ≤ (descentProjectiveBound d L + 2) ^ (d + 3) := Nat.le_self_pow (by omega) _
    _ ≤ _ := hDescentGrowth d L

private theorem mul_le_of_forall_lt2 {a b c A s : ℕ} (ha : a ≤ 2 ^ 2 ^ A) (hb : b ≤ 2 ^ 2 ^ A)
    (hc : c ≤ 2 ^ 2 ^ (A + s + 2)) : a * b * c ≤ 2 ^ 2 ^ (A + (s + 1) + 2) := by
  have hSumAux : 2 ^ A + 2 ^ A ≤ 2 ^ (A + s + 2) := by
    rw [← two_mul, ← pow_succ']
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hTop : 2 ^ (A + (s + 1) + 2) = 2 ^ (A + s + 2) + 2 ^ (A + s + 2) := by
    rw [show A + (s + 1) + 2 = A + s + 2 + 1 by omega, pow_succ]
    ring
  calc a * b * c ≤ 2 ^ 2 ^ A * 2 ^ 2 ^ A * 2 ^ 2 ^ (A + s + 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc
    _ = 2 ^ (2 ^ A + 2 ^ A + 2 ^ (A + s + 2)) := by rw [← pow_add, ← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem descent_level_double_exp_bound : HeightFactorBoundFromGrowth := by
  intro baseBound12 hDescentGrowth d n s
  induction s with
  | zero =>
    intro L
    have h := lt_recursive_height_threshold d n (L + (0 + 1) * descentLevelIncrement d)
    exact (initial_level_le_double_exp baseBound12 hDescentGrowth n d L).trans (double_exp_mono3 (by omega))
  | succ s ih =>
    intro L
    have hAddStep : L + descentLevelIncrement d + (s + 1) * descentLevelIncrement d = L + (s + 1 + 1) * descentLevelIncrement d := by
      ring
    have hIH4 := ih (L + descentLevelIncrement d)
    rw [hAddStep] at hIH4
    have hLAux3 : L + descentLevelIncrement d ≤ L + (s + 1 + 1) * descentLevelIncrement d := by nlinarith
    have hAuxBound17 := lt_recursive_height_threshold d n (L + (s + 1 + 1) * descentLevelIncrement d)
    rw [recursiveHeightFactor]
    exact mul_le_of_forall_lt2 (double_exp_mono3 (recursiveHeightThreshold_mono d n (by omega)))
      ((level_pow_le_double_exp hDescentGrowth d L).trans (double_exp_mono3 (by omega))) hIH4

end ArithmeticCore.FixedDegree2

namespace ArithmeticCore.FixedDegree2

private theorem two_pow_le_factorial_succ (d : ℕ) : 2 ^ d ≤ (d + 1).factorial := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.factorial_succ, pow_succ]
    have h2 : 2 ≤ d + 1 + 1 := by omega
    calc 2 ^ d * 2 ≤ (d + 1).factorial * (d + 1 + 1) := Nat.mul_le_mul ih h2
      _ = (d + 1 + 1) * (d + 1).factorial := Nat.mul_comm _ _

private theorem cube_pow_succ_pow_seven_le (f : ℕ) (hf : 1 ≤ f) : ((f ^ 6) ^ 3 + 1) ^ 7 ≤ 128 * f ^ 126 := by
  have h1 : 1 ≤ f ^ 18 := Nat.one_le_pow _ _ hf
  have h2 : (f ^ 6) ^ 3 + 1 ≤ 2 * f ^ 18 := by
    rw [show (f ^ 6) ^ 3 = f ^ 18 by ring]; omega
  calc ((f ^ 6) ^ 3 + 1) ^ 7 ≤ (2 * f ^ 18) ^ 7 := Nat.pow_le_pow_left h2 7
    _ = 128 * f ^ 126 := by ring

private theorem discr_degree_bound (d n : ℕ) :
    d + n + 2 + (d + 1) * (8 * (d + 3) + 1460 * (d + 11)) + 8 * (d + 3) + 1 ≤
      (n + 2) * (6010 * (d + 3) ^ 2) := by
  ring_nf
  nlinarith [Nat.zero_le (n * d), Nat.zero_le (n * d ^ 2), Nat.zero_le d, Nat.zero_le n]

private theorem constant_product_le_factorial_pow (d n f A B C : ℕ) (hf : 24 ≤ f) (hd : d + 3 ≤ f)
    (hA : A ≤ 128 * f ^ 126) (hB : B ≤ f ^ 2) (hC : C ≤ (n + 2) * (6010 * f ^ 2)) :
    10 ^ 25 * (2 * (n + 2)) * A * B * C + d + 3 ≤ f ^ 160 * (n + 2) ^ 2 := by
  have h1 : 10 ^ 25 * (2 * (n + 2)) * A * B * C ≤
      10 ^ 25 * (2 * (n + 2)) * (128 * f ^ 126) * f ^ 2 * ((n + 2) * (6010 * f ^ 2)) := by
    gcongr
  have h2 : 10 ^ 25 * (2 * (n + 2)) * (128 * f ^ 126) * f ^ 2 * ((n + 2) * (6010 * f ^ 2)) =
      (10 ^ 25 * 2 * 128 * 6010) * f ^ 130 * (n + 2) ^ 2 := by ring
  have hK : 10 ^ 25 * 2 * 128 * 6010 ≤ f ^ 29 :=
    calc 10 ^ 25 * 2 * 128 * 6010 ≤ 24 ^ 29 := by norm_num
      _ ≤ f ^ 29 := Nat.pow_le_pow_left hf 29
  have h3 : (10 ^ 25 * 2 * 128 * 6010) * f ^ 130 * (n + 2) ^ 2 ≤ f ^ 159 * (n + 2) ^ 2 := by
    calc (10 ^ 25 * 2 * 128 * 6010) * f ^ 130 * (n + 2) ^ 2
        ≤ f ^ 29 * f ^ 130 * (n + 2) ^ 2 := by gcongr
      _ = f ^ 159 * (n + 2) ^ 2 := by ring
  have hf1 : 1 ≤ f := by omega
  have h4 : f ≤ f ^ 159 * (n + 2) ^ 2 := by
    calc f = f ^ 1 * 1 := by ring
      _ ≤ f ^ 159 * (n + 2) ^ 2 :=
        Nat.mul_le_mul (Nat.pow_le_pow_right hf1 (by norm_num)) (Nat.one_le_pow _ _ (by omega))
  have h5 : 2 * (f ^ 159 * (n + 2) ^ 2) ≤ f ^ 160 * (n + 2) ^ 2 := by
    calc 2 * (f ^ 159 * (n + 2) ^ 2) ≤ f * (f ^ 159 * (n + 2) ^ 2) := by gcongr; omega
      _ = f ^ 160 * (n + 2) ^ 2 := by ring
  omega

theorem descent_exponent_factorial_bound : DescentExponentFactorialBound := by
  intro d n hd
  unfold recursiveHeightThreshold mainScaleExponent ArithmeticCore.One.factorialBound descentLevelIncrement
  have hf : 24 ≤ (d + 3).factorial := by
    have : (3 + 1).factorial ≤ (d + 3).factorial := Nat.factorial_le (by omega)
    simpa [Nat.factorial] using this
  have hCubeLe2 : d + 3 ≤ (d + 3).factorial := Nat.self_le_factorial _
  have hB : 2 ^ d * (d + 2).factorial ≤ (d + 3).factorial ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul ((two_pow_le_factorial_succ d).trans (Nat.factorial_le (by omega)))
      (Nat.factorial_le (by omega))
  have hC : d + n + 2 + (d + 1) * (8 * (d + 3) + 1460 * (d + 11)) + 8 * (d + 3) + 1 ≤
      (n + 2) * (6010 * (d + 3).factorial ^ 2) :=
    (discr_degree_bound d n).trans (by gcongr)
  exact constant_product_le_factorial_pow d n _ _ _ _ hf hCubeLe2 (cube_pow_succ_pow_seven_le _ (by omega)) hB hC

end ArithmeticCore.FixedDegree2

namespace ArithmeticCore.FixedDegree2
open ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.Vojta

namespace TangentSystemSizeMonotone

theorem polynomial_bound_mono {τ : Type} {g g' : ℕ} (hg : g ≤ g') {P : MvPolynomial τ ℤ}
    (hP : Bounded2 g P) : Bounded2 g' P :=
  ⟨hP.1.trans hg, hP.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

end TangentSystemSizeMonotone

theorem rational_tangent_system_size_mono : TangentSystemSizeMonotone := by
  intro σ r 𝓛 g g' hg h
  exact ⟨h.1.trans hg, fun i => TangentSystemSizeMonotone.polynomial_bound_mono hg (h.2.1 i),
    fun i => TangentSystemSizeMonotone.polynomial_bound_mono hg (h.2.2 i)⟩

end ArithmeticCore.FixedDegree2
