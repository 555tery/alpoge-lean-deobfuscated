/- Reading edition
Bounds the Frobenius images of substituted forms, monomial factors and their interpolated
products in weight filtrations, and computes the fully interpolated product as an explicit
monomial.
-/

import P.ExplicitBounds.A.AlgebraicStepDefinitions
import P.ExplicitBounds.W.WittPolynomialWeightFiltration
import P.CoordinateModels.W.WittAdditionPullbackVariables
import P.ExplicitBounds.A.ArithmeticEncodingAndHeightEstimates

section

noncomputable section

namespace ArithBounds.AlgebraicStep

open AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithBounds.WittPolynomials
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

section Weights

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {d r m : ℕ} (ω : ArithmeticCore.HeightElimination.AuxVar2 r × Fin d → ℝ)

private theorem frobenius_X_mem_weightAtMost (x : ArithmeticCore.HeightElimination.AuxVar2 r × Fin d) :
    wittFrobeniusSubstitution p (uniformDepthProd d r m) K (X x) ∈ weightAtMost p (uniformDepthProd d r m) K ω (ω x) := by
  rw [wittFrobeniusSubstitution, aeval_X, AdditionPullback.wittVariables_coeff (dep := uniformDepthProd d r m) (l := x)
    (Nat.succ_pos m), X_pow_eq_monomial, weightAtMost, monomial_mem_restrictSupport]
  left
  have hp : (p : ℝ) ≠ 0 := mod_cast (Fact.out : p.Prime).ne_zero
  change indexWeight p ω (Finsupp.single _ _) ≤ ω x
  rw [indexWeight, Finsupp.weight_single, nsmul_eq_mul]
  simp only [coordWeight, AdditionPullback.mkCoord, uniformDepthProd, Nat.add_sub_cancel, zero_add, pow_one,
    Nat.cast_pow]
  field_simp
  exact le_of_eq (by ring)

private theorem frobenius_substForm_mem {M : ℝ} {h : MvPolynomial (Fin 2) K} {δ : ℕ}
    (hh : h.IsHomogeneous δ) (i : Fin d) (ha : ω (ArithmeticCore.HeightElimination.AuxVar2.a, i) ≤ M) (hc : ω
        (ArithmeticCore.HeightElimination.AuxVar2.c, i) ≤ M) :
    wittFrobeniusSubstitution p (uniformDepthProd d r m) K (substFormCopy K d r h i) ∈
      weightAtMost p (uniformDepthProd d r m) K ω (δ * M) := by
  have hX (x) (hx : ω x ≤ M) := mem_weight_at_most_of_le (frobenius_X_mem_weightAtMost (p := p) (K := K) (m := m) ω x) hx
  rw [substFormCopy, ← AlgHom.comp_apply]
  refine algHom_homogeneous_mem_weightAtMost _ (fun k => ?_) hh
  fin_cases k
  · simpa using hX _ ha
  · simpa using Submodule.sub_mem _ (hX _ hc) (hX _ ha)

private theorem frobenius_monomialFactor_mem (κ δ : ℕ) (i : Fin d) :
    wittFrobeniusSubstitution p (uniformDepthProd d r m) K (monomialFactor K d r κ δ i) ∈
      weightAtMost p (uniformDepthProd d r m) K ω (δ * ω (ArithmeticCore.HeightElimination.AuxVar2.c, i) + renamingExponent d κ i *
        (ω (ArithmeticCore.HeightElimination.AuxVar2.m, i) + ∑ i' ∈ Finset.univ.erase i,
            ω (ArithmeticCore.HeightElimination.AuxVar2.c, i'))) :=
            by
  have hX (x) := frobenius_X_mem_weightAtMost (p := p) (K := K) (m := m) ω x
  simp only [monomialFactor, map_mul, map_pow, map_prod]
  convert mul_mem_weightAtMost (mul_mem_weightAtMost (pow_mem_weight_le (hX _) δ) (pow_mem_weight_le (hX _) _))
    (pow_mem_weight_le (prod_mem_weightAtMost _ _ _
        fun i' _ => hX (ArithmeticCore.HeightElimination.AuxVar2.c, i')) (renamingExponent d κ i)) using 2
  ring

private theorem frobenius_interpolatedProduct_mem {M E : ℝ} {h : MvPolynomial (Fin 2) K} {δ : ℕ}
    (hh : h.IsHomogeneous δ) (κ j : ℕ) (hJLe7 : j ≤ d) (ha : ∀ i, ω (ArithmeticCore.HeightElimination.AuxVar2.a, i) ≤ M)
    (hc : ∀ i, ω (ArithmeticCore.HeightElimination.AuxVar2.c, i) ≤ M)
    (hE : ∀ i, ω (ArithmeticCore.HeightElimination.AuxVar2.m, i) + ∑ i' ∈ Finset.univ.erase i,
        ω (ArithmeticCore.HeightElimination.AuxVar2.c,
        i') ≤ E) :
    wittFrobeniusSubstitution p (uniformDepthProd d r m) K (interpolatedProduct K d r h κ δ j) ∈
      weightAtMost p (uniformDepthProd d r m) K ω
        (d * δ * M + E * ∑ k ∈ Finset.range j, (ArithmeticCore.HeightElimination.degreeStepFactor d κ (k + 1) : ℝ)) := by
  rw [interpolatedProduct, map_mul, map_prod, map_prod]
  refine mem_weight_at_most_of_le (mul_mem_weightAtMost
    (prod_mem_weightAtMost _ _ (fun _ => δ * M) fun i _ => frobenius_substForm_mem ω hh i (ha i) (hc i))
    (prod_mem_weightAtMost _ _ (fun i => δ * M + renamingExponent d κ i * E) fun i _ =>
      mem_weight_at_most_of_le (frobenius_monomialFactor_mem ω κ δ i) (by gcongr; exacts [hc i, hE i]))) ?_
  have hsum : ∑ i ∈ Finset.univ.filter (fun i : Fin d => (i : ℕ) < j),
      (renamingExponent d κ i : ℝ) * E = E * ∑ k ∈ Finset.range j, (ArithmeticCore.HeightElimination.degreeStepFactor d κ
          (k + 1) : ℝ) := by
    rw [← Finset.sum_mul, mul_comm, Finset.sum_filter]
    congr 1
    refine (Fin.sum_univ_eq_sum_range
      (fun k => if k < j then (ArithmeticCore.HeightElimination.degreeStepFactor d κ (k + 1) : ℝ) else 0) d).trans ?_
    rw [← Finset.sum_filter]
    congr 1
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  have hcard := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun i : Fin d => j ≤ (i : ℕ))
  simp only [not_le, Finset.card_univ, Fintype.card_fin] at hcard
  rw [Finset.sum_add_distrib, hsum, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have hCardSum : ((Finset.univ.filter fun i : Fin d => j ≤ (i : ℕ)).card : ℝ) +
      (Finset.univ.filter fun i : Fin d => (i : ℕ) < j).card = d := by exact_mod_cast hcard
  apply le_of_eq
  linear_combination (δ * M) * hCardSum

end Weights

private theorem prod_erase_pow_eq {ι M : Type*} [Fintype ι] [DecidableEq ι] [CommMonoid M]
    (f : ι → M) (g : ι → ℕ) :
    ∏ i, (∏ j ∈ Finset.univ.erase i, f j) ^ g i = ∏ j, f j ^ ∑ i ∈ Finset.univ.erase j, g i := by
  simp_rw [← Finset.prod_pow, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_comm' fun i j => by simp [ne_comm]

theorem interpolatedProduct_weight_bounds (s l m κ d r : ℕ) (hd : 1 ≤ d) (hr : 2 ≤ r) (p : ℕ) [Fact p.Prime]
    (h : MvPolynomial (Fin 2) (PrimeFieldClosure p)) (δ : ℕ) (hh : h.IsHomogeneous δ) (hδ : δ ≤ κ)
    (τ : ArithmeticCore.HeightElimination.AuxVar2 r → ℝ) (hτ : ∀ x, 0 ≤ τ x) (j : ℕ) (hj1 : 1 ≤ j) (hJLe7 : j ≤ d) :
    wittFrobeniusSubstitution p (uniformDepthProd d r m) _ (interpolatedProduct (PrimeFieldClosure p) d r h κ δ j) ∈
            weightAtMost p (uniformDepthProd d r m) _ 1 (ArithmeticCore.HeightElimination.requiredDegree d r s l m κ : ℝ) ∧
      wittFrobeniusSubstitution p (uniformDepthProd d r m) _ (interpolatedProduct (PrimeFieldClosure p) d r h κ δ j) ∈
        weightAtMost p (uniformDepthProd d r m) _ (fun x =>
            τ x.1) (ArithmeticCore.HeightElimination.indicatorWeight d r s l m κ τ j) := by
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have hSumConst (c : ℝ) (i : Fin d) : ∑ _i' ∈ Finset.univ.erase i, c = ((d : ℝ) - 1) * c := by
    simp [Finset.card_erase_of_mem, Nat.cast_sub hd]
  constructor
  · refine mem_weight_at_most_of_le (frobenius_interpolatedProduct_mem (M := 1) (E := d) 1 hh κ (j + 1) hJLe7
      (fun _ => le_rfl) (fun _ => le_rfl) fun i => by simp [hSumConst]) ?_
    have h1 := scaled_sum_le_next_weight hd κ (j + 1)
    have h2 := weight_mono hd κ (show j + 1 + 1 ≤ d + 1 by omega)
    have h3 := weight_succ_lower_bound hd κ d
    have h4 : 2 * ArithmeticCore.HeightElimination.degreeStepFactor d κ (d + 1) ≤
        ArithmeticCore.HeightElimination.requiredDegree d r s l m κ := by
      have : 2 ≤ 100 * d * r ^ 4 := by nlinarith [Nat.one_le_pow 4 r (by omega)]
      calc 2 * ArithmeticCore.HeightElimination.degreeStepFactor d κ (d + 1) ≤ 100 * d * r ^ 4 *
          ArithmeticCore.HeightElimination.degreeStepFactor d κ (d + 1) :=
          Nat.mul_le_mul_right _ this
        _ ≤ ArithmeticCore.HeightElimination.requiredDegree d r s l m κ := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
    have : d * δ + d * ∑ k ∈ Finset.range (j + 1), ArithmeticCore.HeightElimination.degreeStepFactor d κ (k +
        1) ≤ ArithmeticCore.HeightElimination.requiredDegree d r s l
        m κ := by
      nlinarith [Nat.mul_le_mul_left d hδ]
    rw [mul_one]
    exact_mod_cast this
  · have hM : 0 ≤ max (τ ArithmeticCore.HeightElimination.AuxVar2.a) (max (τ ArithmeticCore.HeightElimination.AuxVar2.b)
      (τ ArithmeticCore.HeightElimination.AuxVar2.c)) := (hτ
      _).trans (le_max_left _ _)
    refine mem_weight_at_most_of_le (frobenius_interpolatedProduct_mem (M := max (τ ArithmeticCore.HeightElimination.AuxVar2.a) (max (τ
        ArithmeticCore.HeightElimination.AuxVar2.b) (τ ArithmeticCore.HeightElimination.AuxVar2.c)))
      (E := (d - 1) * τ ArithmeticCore.HeightElimination.AuxVar2.c + τ ArithmeticCore.HeightElimination.AuxVar2.m) (fun x => τ x.1) hh
      κ (j + 1) hJLe7 (fun _ => le_max_left _ _)
      (fun _ => (le_max_right _ _).trans (le_max_right _ _))
      fun i => by simp [hSumConst]; linarith) ?_
    rw [ArithmeticCore.HeightElimination.indicatorWeight]
    gcongr

theorem interpolatedProduct_full_eq (K : Type) [Field K] (d r κ δ : ℕ) (h : MvPolynomial (Fin 2) K) :
    interpolatedProduct K d r h κ δ d =
      ∏ i, X (ArithmeticCore.HeightElimination.AuxVar2.c, i) ^ cExponent d κ δ i * X (ArithmeticCore.HeightElimination.AuxVar2.m, i) ^
          mExponent d κ i := by
  have h0 : Finset.univ.filter (fun i : Fin d => d ≤ (i : ℕ)) = ∅ :=
    Finset.filter_false_of_mem fun i _ => not_le.2 i.isLt
  have h1 : Finset.univ.filter (fun i : Fin d => (i : ℕ) < d) = Finset.univ :=
    Finset.filter_true_of_mem fun i _ => i.isLt
  simp only [interpolatedProduct, h0, h1, Finset.prod_empty, one_mul, monomialFactor, cExponent,
    mExponent, Finset.prod_mul_distrib, pow_add, prod_erase_pow_eq]
  ring

end ArithBounds.AlgebraicStep
