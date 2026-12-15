/- Reading edition
Constructs a truncated Witt inverse numerator with controlled weights and variables, and
establishes filtration and numerical estimates used in the first annihilation stage.
-/

import P.Arithmetic.W.WittEvaluationWeightsAndScaling
import P.Arithmetic.W.WittArithmeticAndGenericPairWeights
import P.Arithmetic.I.InverseNumeratorAlgebra
import P.CoordinateModels.R.ReindexingAndWeightFiltrations

section

noncomputable section
namespace ArithmeticCore.SquarefreeHomogeneousForm.MonicPolynomialData
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

namespace TaylorStepMembership2

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem weighted_homogeneous_mem_weightAtMost {m N₀ D : ℕ} {P : CoordPolynomial K (constantDepth 2 (m + 1))}
    (hP : P.IsWeightedHomogeneous (wittDegreeWeight p (constantDepth 2 (m + 1))) N₀) (hN : N₀ ≤ p ^ m * D) :
    P ∈ weightAtMost p _ K 1 D := by
  refine mem_weightAtMost_iff.2 fun a ha => ?_
  have hw : Finsupp.weight (wittDegreeWeight p (constantDepth 2 (m + 1))) a = N₀ := hP (mem_support_iff.1 ha)
  have hw' : (N₀ : ℝ) = ∑ v ∈ a.support, (a v : ℝ) * (p : ℝ) ^ v.1.2 := by
    rw [← hw, Finsupp.weight_apply, Finsupp.sum]
    push_cast
    simp [wittDegreeWeight, smul_eq_mul]
  have hPrimePowPos : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  rw [WittEvaluationWeightBound.monomial_weight_constant_depth]
  simp_rw [← mul_div_assoc]
  rw [← Finset.sum_div, ← hw', div_le_iff₀ hPrimePowPos]
  have : ((N₀ : ℕ) : ℝ) ≤ ((p ^ m * D : ℕ) : ℝ) := Nat.cast_le.2 hN
  push_cast at this
  linarith

theorem mul_mem_submodule_mul_weight_at_most4 {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ} {I : Submodule K (CoordPolynomial K dep)} {A B : ℝ}
    {s t : CoordPolynomial K dep} (hs : s ∈ weightAtMost p dep K ω B) (ht : t ∈ I * weightAtMost p dep K ω A) :
    s * t ∈ I * weightAtMost p dep K ω (A + B) := by
  induction ht using Submodule.mul_induction_on' with
  | mem_mul_mem i hi u hu =>
    rw [mul_left_comm]
    exact Submodule.mul_mem_mul hi (by rw [mul_comm]; exact mul_mem_weightAtMost hu hs)
  | add x _ z _ hx hz =>
    rw [mul_add]
    exact add_mem hx hz

end TaylorStepMembership2

end ArithmeticCore.SquarefreeHomogeneousForm.MonicPolynomialData

end

end

section

noncomputable section
namespace ArithmeticCore.SquarefreeHomogeneousForm.MonicPolynomialData
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

namespace BoundedWittInverseNumerator

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} (dep : ι → ℕ)

def scaledWeightFiltration5 (m : ℕ) (ω : ι → ℝ) (lam : ℝ) : WittAuxiliary.Filtration2 (CoordPolynomial K dep) where
  F γ := (weightAtMost p dep K ω (γ * lam / p ^ m)).toAddSubgroup
  one := by
    have h := pow_mem_weight_le (p := p) (dep := dep) (K := K) (ω := ω) (Q := 0)
        (zero_mem (weightAtMost p dep K ω 0)) 0
    simpa using h
  mul := fun {x y a b} ha hb => by
    have h := mul_mem_weightAtMost (p := p) ha hb
    show a * b ∈ weightAtMost p dep K ω (((x + y : ℤ) : ℝ) * lam / p ^ m)
    convert h using 2
    push_cast
    ring

def variableExclusionFiltration (u : CoordIndex dep) : WittAuxiliary.Filtration2 (CoordPolynomial K dep) where
  F _ :=
    { carrier := {P | u ∉ P.vars}
      add_mem' := fun {a b} ha hb h => by
        classical
        exact (Finset.mem_union.1 (vars_add_subset a b h)).elim ha hb
      zero_mem' := by simp
      neg_mem' := fun {a} ha => by simpa [vars_neg] using ha }
  one := by simp
  mul := fun {_ _ a b} ha hb h => by
    classical
    exact (Finset.mem_union.1 (vars_mul a b h)).elim ha hb

end BoundedWittInverseNumerator

theorem bounded_witt_inverse_numerator : BoundedWittInverseNumerator := by
  intro p _ K _ _ ι dep m y
  refine ⟨ArithmeticCore.UniformSelection.IsSplitGadget.wittInverseNumerator (m + 1) y, ?_, ?_, ?_⟩
  · rw [ArithmeticCore.UniformSelection.IsSplitGadget.truncate_mul_inverse_numerator]
    exact congrArg _ (map_pow _ _ _).symm
  · intro ω lam _ _ hy j hj
    have hI : WittAuxiliary.HasWittDegreeBound (BoundedWittInverseNumerator.scaledWeightFiltration5 p K dep m ω lam) 1 m y := fun i hi => by
      show y.coeff i ∈ weightAtMost p dep K ω _
      convert hy i hi using 2
      push_cast
      ring
    have h := ArithmeticCore.UniformSelection.IsSplitGadget.inverse_numerator_degree_bound (m + 1) hI j hj
    change _ ∈ weightAtMost p dep K ω _ at h
    convert h using 2
    push_cast
    ring
  · intro u hu j hj
    exact ArithmeticCore.UniformSelection.IsSplitGadget.inverse_numerator_degree_bound (Φ := BoundedWittInverseNumerator.variableExclusionFiltration K dep u) (m + 1) (D := y)
        (fun i hi => hu i hi) j hj

end ArithmeticCore.SquarefreeHomogeneousForm.MonicPolynomialData

end

end

section

noncomputable section
namespace ArithmeticCore.SquarefreeHomogeneousForm.MonicPolynomialData
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.HeightElimination ArithmeticCore.SquarefreeHomogeneousForm

namespace StageDegreeEstimates

section ImportedGeneralCase
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem mem_weight_at_most_of_le24 {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') {Q : CoordPolynomial K dep} (hQ : Q ∈ weightAtMost p dep K ω γ) :
    Q ∈ weightAtMost p dep K ω γ' :=
  mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 hQ a ha).trans h

theorem algebra_map_mem_weight_zero (ω : ι → ℝ) (c : K) : algebraMap K (CoordPolynomial K dep) c ∈ weightAtMost p dep K ω 0 := by
  have h := pow_mem_weight_le (Submodule.zero_mem (weightAtMost p dep K ω 0)) 0
  rw [pow_zero, Nat.cast_zero, zero_mul] at h
  rw [Algebra.algebraMap_eq_smul_one]
  exact Submodule.smul_mem _ _ h

theorem relax_product_weight_bound (N : Submodule K (CoordPolynomial K dep)) {c c' : ℝ} (h : c ≤ c') {x : CoordPolynomial K dep}
    (hx : x ∈ N * weightAtMost p dep K 1 c) : x ∈ N * weightAtMost p dep K 1 c' :=
  Submodule.mul_le.2 (fun _ hu _ hWitness => Submodule.mul_mem_mul hu (mem_weight_at_most_of_le24 h hWitness)) hx

omit [Fact p.Prime] in
theorem mem_sup_mul_weightAtMost (N N' : Submodule K (CoordPolynomial K dep)) {c : ℝ} {x : CoordPolynomial K dep}
    (hx : x ∈ N * weightAtMost p dep K 1 c) :
    x ∈ (N' ⊔ N) * weightAtMost p dep K 1 c :=
  Submodule.mul_le.2 (fun _ hu _ hWitness => Submodule.mul_mem_mul (Submodule.mem_sup_right hu) hWitness) hx

theorem mul_mem_submodule_mul_weight_at_most4 (N : Submodule K (CoordPolynomial K dep)) {c c' : ℝ} {x y : CoordPolynomial K dep}
    (hx : x ∈ N * weightAtMost p dep K 1 c) (hy : y ∈ weightAtMost p dep K 1 c') :
        x * y ∈ N * weightAtMost p dep K 1 (c + c') := by
  have h : N * weightAtMost p dep K 1 c * weightAtMost p dep K 1 c' ≤ N * weightAtMost p dep K 1 (c + c') := by
    rw [mul_assoc]
    exact Submodule.mul_le.2 fun u hu v hWitness =>
      Submodule.mul_mem_mul hu (Submodule.mul_le.2 (fun f hf g hg => mul_mem_weightAtMost hf hg) hWitness)
  exact h (Submodule.mul_mem_mul hx hy)

theorem geometric_sum_mem_weightAtMost {x y : CoordPolynomial K dep} {c : ℝ} (hc : 0 ≤ c) (hx : x ∈ weightAtMost p dep K 1 c)
    (hy : y ∈ weightAtMost p dep K 1 c) (n : ℕ) :
    ∑ i ∈ Finset.range n, x ^ i * y ^ (n - 1 - i) ∈ weightAtMost p dep K 1 (n * c) := by
  refine Submodule.sum_mem _ fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  refine mem_weight_at_most_of_le24 ?_ (mul_mem_weightAtMost (pow_mem_weight_le hx i) (pow_mem_weight_le hy (n - 1 - i)))
  have h : (i : ℝ) + ((n - 1 - i : ℕ) : ℝ) ≤ n := by
    rw [← Nat.cast_add]
    exact Nat.cast_le.2 (by omega)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right h hc

end ImportedGeneralCase

theorem combined_degree_le_stage_bound {q s l m κ r : ℕ} (hq : 1 ≤ q) (hr : 2 ≤ r) :
    2 * betaWeightDiscount r s l m + numeratorPower q m * initialVanishingOrder s l m +
        initialVanishingOrder s l m * (numeratorPower q m + (r ^ 2 + 1) * r ^ 2 + 1) + κ ≤ stageDegreeBound q r s l m κ := by
  unfold stageDegreeBound
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  have hg : betaWeightDiscount r s l m ≤ baseMultiplicity m * (r * l) :=
    Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _)))
  have hG : initialVanishingOrder s l m ≤ baseMultiplicity m * l := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have hC : 2 * (baseMultiplicity m * l) ≤ depthScaledWeightBound s l m := by
    unfold depthScaledWeightBound auxiliaryDegreeAllowance
    nlinarith [Nat.zero_le (baseMultiplicity m * s)]
  have hrFourth : r ≤ r ^ 4 := Nat.le_self_pow (by norm_num) r
  have hOneLePow : 1 ≤ r ^ 4 := Nat.one_le_pow _ _ (by omega)
  have hΨ : (r ^ 2 + 1) * r ^ 2 ≤ 2 * r ^ 4 := by nlinarith [Nat.one_le_pow 2 r (by omega)]
  have h1 : 2 * betaWeightDiscount r s l m ≤ r ^ 4 * depthScaledWeightBound s l m := by
    calc 2 * betaWeightDiscount r s l m ≤ r * (2 * (baseMultiplicity m * l)) := by nlinarith
      _ ≤ r ^ 4 * depthScaledWeightBound s l m := Nat.mul_le_mul hrFourth hC
  have h2 : initialVanishingOrder s l m * ((r ^ 2 + 1) * r ^ 2) ≤ r ^ 4 * depthScaledWeightBound s l m := by
    calc initialVanishingOrder s l m * ((r ^ 2 + 1) * r ^ 2) ≤ baseMultiplicity m * l * (2 * r ^ 4) := Nat.mul_le_mul hG hΨ
      _ = r ^ 4 * (2 * (baseMultiplicity m * l)) := by ring
      _ ≤ r ^ 4 * depthScaledWeightBound s l m := Nat.mul_le_mul_left _ hC
  have h3 : initialVanishingOrder s l m ≤ r ^ 4 * depthScaledWeightBound s l m :=
    (hG.trans (by omega)).trans (Nat.le_mul_of_pos_left _ hOneLePow)
  set Y := numeratorPower q m + depthScaledWeightBound s l m + initialNumeratorDegree q s l m + stageVanishingOrder 1 q s l m κ (1 + 1) with hY
  have hY' : stageVanishingOrder 1 q s l m κ (1 + 1) = 64 * (initialNumeratorDegree q s l m + κ + 1) := by
    simp [stageVanishingOrder, successorOrderBase]
  have hqr : 1 ≤ q * r ^ 4 := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have hScaledLe : r ^ 4 * depthScaledWeightBound s l m ≤ q * r ^ 4 * Y :=
    calc r ^ 4 * depthScaledWeightBound s l m ≤ q * r ^ 4 * depthScaledWeightBound s l m := by nlinarith
      _ ≤ q * r ^ 4 * Y := Nat.mul_le_mul_left _ (by omega)
  have hBudgetLe : initialNumeratorDegree q s l m + κ ≤ q * r ^ 4 * Y :=
      (show initialNumeratorDegree q s l m + κ ≤ Y by omega).trans (Nat.le_mul_of_pos_left _ hqr)
  have hA : numeratorPower q m * initialVanishingOrder s l m = initialNumeratorDegree q s l m := rfl
  have e : initialVanishingOrder s l m * (numeratorPower q m + (r ^ 2 + 1) * r ^ 2 + 1) =
      initialNumeratorDegree q s l m + initialVanishingOrder s l m * ((r ^ 2 + 1) * r ^ 2) + initialVanishingOrder s l m := by
    rw [← hA]; ring
  rw [hA, e, show annihilatingPolynomialDegreeBound 1 q r s l m κ = 100 * (q * r ^ 4 * Y) by unfold annihilatingPolynomialDegreeBound; ring]
  omega

end StageDegreeEstimates

end ArithmeticCore.SquarefreeHomogeneousForm.MonicPolynomialData

end

end

section

noncomputable section
namespace ArithmeticCore.SquarefreeHomogeneousForm.MonicPolynomialData
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.HeightElimination ArithmeticCore.SquarefreeHomogeneousForm

namespace FirstStageImplication

section importedLogarithmicGeneralBound
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}

theorem mem_weight_at_most_of_le23 {x y : ℝ} {Q : CoordPolynomial K dep} (hQ : Q ∈ weightAtMost p dep K ω x) (h : x ≤ y) :
    Q ∈ weightAtMost p dep K ω y :=
  mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 hQ a ha).trans h

theorem mem_submodule_mul_of_le5 {M M' N N' : Submodule K (CoordPolynomial K dep)} (hM : M ≤ M') (hN : N ≤ N') {x : CoordPolynomial K dep}
    (hx : x ∈ M * N) : x ∈ M' * N' :=
  Submodule.mul_le.2 (fun _ ha _ hb => Submodule.mul_mem_mul (hM ha) (hN hb)) hx

theorem mem_weight_le_of_le {x y : ℝ} (h : x ≤ y) : weightAtMost p dep K ω x ≤ weightAtMost p dep K ω y :=
  fun _ hQ => mem_weight_at_most_of_le23 hQ h

end importedLogarithmicGeneralBound

section replicate2
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem frobenius_lift_X_mem_weight_at_most_one5 {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (y : ι) :
    wittFrobeniusSubstitution p (fun _ : ι => m + 1) K (X y) ∈ weightAtMost p (fun _ : ι => m + 1) K 1 1 := by
  simpa using SevenSlotEmbedding.exactWeight_implies_upper_bound (homogeneous_lift_exactWeight (p := p) (dep := fun _ : ι => m + 1) (K := K)
    (fun _ => Nat.le_add_left 1 m) (isHomogeneous_X K y))

end replicate2

section WittLift
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

omit [Fact p.Prime] in
theorem mem_null_succ3 {ι κ φ : Type} {n k : ℕ} {rr : CoordinateFamily p κ (CoordPolynomial K fun _ : ι => n)}
    {τ : ι → ℝ} {γ : ℕ → ℝ} {U : ℕ → φ → CoordPolynomial K fun _ : ι => n} {j : ℕ} {x : CoordPolynomial K fun _ : ι => n}
    (h1 : x ∈ weightAtMost p (fun _ : ι => n) K 1 k) (h2 : x ∈ weightAtMost p (fun _ : ι => n) K τ (γ j))
    (h3 : ∀ f, x ∈ (Submodule.span K {U j f} ⊔ relationSpace p K n k rr ⊔ ArithmeticCore.null p K n k rr τ γ U j) *
      weightAtMost p (fun _ : ι => n) K 1 k) :
    x ∈ ArithmeticCore.null p K n k rr τ γ U (j + 1) := by
  rw [ArithmeticCore.null]
  exact Submodule.mem_sup_right (Submodule.mem_inf.2
      ⟨Submodule.mem_inf.2 ⟨h1, h2⟩, (Submodule.mem_iInf _).2 h3⟩)

end WittLift

theorem degree_parameter_bounds2 {q s l m κ d r : ℕ} (hd : 1 ≤ d) (hq : 1 ≤ q) (hr : 2 ≤ r) :
    d * annihilatingPolynomialDegreeBound 1 q r s l m κ ≤ annihilatingPolynomialDegreeBound d q r s l m κ ∧
    2 * stageDegreeBound q r s l m κ + betaWeightDiscount r s l m + κ + initialNumeratorDegree q s l m ≤ annihilatingPolynomialDegreeBound 1 q r s l m κ / 2 ∧
    initialVanishingOrder s l m + 2 * stageDegreeBound q r s l m κ ≤ annihilatingPolynomialDegreeBound 1 q r s l m κ := by
  have hB : stageVanishingOrder 1 q s l m κ (1 + 1) ≤ stageVanishingOrder d q s l m κ (d + 1) := by
    simp only [stageVanishingOrder]
    refine Nat.mul_le_mul_right _ ((Nat.pow_le_pow_right (by norm_num)
        (by omega : 1 + 1 ≤ d + 1)).trans
      (Nat.pow_le_pow_left (by omega) _))
  have hκ : κ ≤ stageVanishingOrder 1 q s l m κ (1 + 1) := by
    simp only [stageVanishingOrder, successorOrderBase]
    rw [show (8 * 1) ^ (1 + 1) = 64 by norm_num]; omega
  have hlead : initialVanishingOrder s l m ≤ initialNumeratorDegree q s l m := by
    unfold initialNumeratorDegree numeratorPower; exact Nat.le_mul_of_pos_left _ (by positivity)
  have hDiscountLeMul : betaWeightDiscount r s l m ≤ r * depthScaledWeightBound s l m := by
    have h1 : betaWeightDiscount r s l m ≤ r * (baseMultiplicity m * l) := by
      unfold betaWeightDiscount
      calc baseMultiplicity m * ((r - 1) * l - (s + 1) * r) ≤ baseMultiplicity m * (r * l) :=
            Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans (Nat.mul_le_mul_right l (Nat.sub_le r 1)))
        _ = r * (baseMultiplicity m * l) := by ring
    have h2 : baseMultiplicity m * l ≤ depthScaledWeightBound s l m := by
      unfold depthScaledWeightBound auxiliaryDegreeAllowance
      have e : 2 * baseMultiplicity m * (l + s) = baseMultiplicity m * l + (baseMultiplicity m * l + 2 * baseMultiplicity m * s) := by ring
      calc baseMultiplicity m * l ≤ 2 * baseMultiplicity m * (l + s) := by rw [e]; exact Nat.le_add_right _ _
        _ ≤ (m + 1) * (2 * baseMultiplicity m * (l + s)) := Nat.le_mul_of_pos_left _ (by omega)
    exact h1.trans (Nat.mul_le_mul_left _ h2)
  set X₁ := numeratorPower q m + depthScaledWeightBound s l m + initialNumeratorDegree q s l m + stageVanishingOrder 1 q s l m κ (1 + 1) with hX₁
  have hrFourth : r ≤ r ^ 4 := Nat.le_self_pow (by norm_num) r
  have hDiscountLeFourthMul : betaWeightDiscount r s l m ≤ r ^ 4 * X₁ := hDiscountLeMul.trans (Nat.mul_le_mul hrFourth (by omega))
  have hXLeFourthMul : X₁ ≤ r ^ 4 * X₁ := Nat.le_mul_of_pos_left _ (by positivity)
  have hFourthMulLeQMul : r ^ 4 * X₁ ≤ q * (r ^ 4 * X₁) := Nat.le_mul_of_pos_left _ (by omega)
  have hS1 : annihilatingPolynomialDegreeBound 1 q r s l m κ = 100 * (q * (r ^ 4 * X₁)) := by
    simp only [annihilatingPolynomialDegreeBound, hX₁]; ring
  have hSd : annihilatingPolynomialDegreeBound d q r s l m κ = 100 * d * q * r ^ 4 *
      (numeratorPower q m + depthScaledWeightBound s l m + initialNumeratorDegree q s l m + stageVanishingOrder d q s l m κ (d + 1)) := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hS1, hSd]
    have : X₁ ≤ numeratorPower q m + depthScaledWeightBound s l m + initialNumeratorDegree q s l m + stageVanishingOrder d q s l m κ
        (d + 1) := by omega
    calc d * (100 * (q * (r ^ 4 * X₁))) = 100 * d * q * r ^ 4 * X₁ := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ this
  · unfold stageDegreeBound; rw [hS1]; omega
  · unfold stageDegreeBound; rw [hS1]; omega

end FirstStageImplication

end ArithmeticCore.SquarefreeHomogeneousForm.MonicPolynomialData

end

end
