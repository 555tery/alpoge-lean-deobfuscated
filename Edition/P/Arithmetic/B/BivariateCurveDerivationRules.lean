/- Reading edition
Proves coefficient and product rules for partial differentiation, establishes
compatibility with coefficient maps, and derives a chain rule for evaluations on a plane
curve.
-/

module
public import P.Arithmetic.B.BivariateOperatorsAndCoefficientIndices

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {R S : Type} [CommRing R] [CommRing S]

private theorem partialX_add_aux (u v : R[X][Y]) : partialX2 (u + v) = partialX2 u + partialX2 v := by
  simp only [partialX2, map_add]

private theorem partialX_monomial (n : ℕ) (a : R[X]) : partialX2 (monomial n a) = monomial n (derivative a) := by
  rw [partialX2, Bivariate.swap_monomial, derivative_mul, derivative_C, mul_zero, add_zero, derivative_map,
    map_mul, Bivariate.swap_map_C, Bivariate.swap_C, Polynomial.map_pow, map_X, C_mul_X_pow_eq_monomial]

theorem coeff_partialX (u : R[X][Y]) (j : ℕ) : (partialX2 u).coeff j = derivative (u.coeff j) := by
  induction u using Polynomial.induction_on' with
  | add p q hp hq => rw [partialX_add_aux, coeff_add, hp, hq, coeff_add, derivative_add]
  | monomial n a =>
    rw [partialX_monomial, coeff_monomial, coeff_monomial]
    by_cases h : n = j <;> simp [h]

theorem partialX_add (u v : R[X][Y]) : partialX2 (u + v) = partialX2 u + partialX2 v :=
  partialX_add_aux u v

theorem partialX_sub (u v : R[X][Y]) : partialX2 (u - v) = partialX2 u - partialX2 v := by
  ext1 j; simp [coeff_partialX]

theorem partialX_mul (u v : R[X][Y]) : partialX2 (u * v) = partialX2 u * v + u * partialX2 v := by
  simp only [partialX2, map_mul, derivative_mul, map_add, Bivariate.swap_swap_apply]

theorem partialX_C (q : R[X]) : partialX2 (C q : R[X][Y]) = C (derivative q) := by
  ext1 j; rw [coeff_partialX, coeff_C, coeff_C]; split_ifs <;> simp

theorem partialX_Y : partialX2 (Y : R[X][Y]) = 0 := by
  ext1 j; rw [coeff_partialX, coeff_X, coeff_zero]; split_ifs <;> simp

theorem partialX_map (f : R →+* S) (u : R[X][Y]) :
    partialX2 (u.map (mapRingHom f)) = (partialX2 u).map (mapRingHom f) := by
  ext1 j
  rw [coeff_map, coeff_partialX, coeff_partialX, coeff_map]
  exact derivative_map _ _

theorem curveDerivation_add (G u v : R[X][Y]) : curveDerivation2 G (u + v) = curveDerivation2 G u + curveDerivation2 G v := by
  simp only [curveDerivation2, partialX_add, derivative_add]; ring

theorem curveDerivation_sub (G u v : R[X][Y]) : curveDerivation2 G (u - v) = curveDerivation2 G u - curveDerivation2 G v := by
  simp only [curveDerivation2, partialX_sub, derivative_sub]; ring

theorem curveDerivation_mul (G u v : R[X][Y]) : curveDerivation2 G (u * v) = curveDerivation2 G u * v + u * curveDerivation2 G v := by
  simp only [curveDerivation2, partialX_mul, derivative_mul]; ring

theorem curveDerivation_self (G : R[X][Y]) : curveDerivation2 G G = 0 := by
  simp only [curveDerivation2]; ring

theorem curveDerivation_C (G : R[X][Y]) (q : R[X]) : curveDerivation2 G (C q) = derivative G * C (derivative q) := by
  simp [curveDerivation2, partialX_C]

theorem curveDerivation_map (f : R →+* S) (G u : R[X][Y]) :
    curveDerivation2 (G.map (mapRingHom f)) (u.map (mapRingHom f)) = (curveDerivation2 G u).map (mapRingHom f) := by
  simp only [curveDerivation2, Polynomial.map_sub, Polynomial.map_mul, derivative_map, partialX_map]

theorem weightedCurveOperator_map (f : R →+* S) (G d a : R[X][Y]) :
    weightedCurveOperator (G.map (mapRingHom f)) (d.map (mapRingHom f)) (a.map (mapRingHom f)) =
      (weightedCurveOperator G d a).map (mapRingHom f) := by
  simp only [weightedCurveOperator, curveDerivation_map, Polynomial.map_sub, Polynomial.map_mul]

private theorem partialX_smul (c : R) (u : R[X][Y]) : partialX2 (c • u) = c • partialX2 u := by
  ext1 j; simp [coeff_partialX]

private theorem curveDerivation_smul (G : R[X][Y]) (c : R) (u : R[X][Y]) :
    curveDerivation2 G (c • u) = c • curveDerivation2 G u := by
  simp only [curveDerivation2, partialX_smul, derivative_smul, smul_sub, mul_smul_comm]

private theorem curveDerivation_sum_smul {α : Type} (s : Finset α) (G : R[X][Y]) (c : α → R) (v : α → R[X][Y]) :
    curveDerivation2 G (∑ a ∈ s, c a • v a) = ∑ a ∈ s, c a • curveDerivation2 G (v a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [curveDerivation2, partialX2, map_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, curveDerivation_add, curveDerivation_smul, ih]

theorem weightedCurveOperator_sum_smul {α : Type} (s : Finset α) (G d : R[X][Y]) (c : α → R) (v : α → R[X][Y]) :
    weightedCurveOperator G d (∑ a ∈ s, c a • v a) = ∑ a ∈ s, c a • weightedCurveOperator G d (v a) := by
  rw [weightedCurveOperator, curveDerivation_sum_smul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [weightedCurveOperator, smul_sub, mul_smul_comm, smul_mul_assoc]

private def SatisfiesBivariateChainRule [Algebra R S] (d : Derivation R S S) (x y : S) (u : R[X][Y]) : Prop :=
  d (aevalAeval x y u) = aevalAeval x y (partialX2 u) * d x + aevalAeval x y (derivative u) * d y

theorem derivation_aevalAeval [Algebra R S] (d : Derivation R S S) (x y : S) (u : R[X][Y]) :
    d (aevalAeval x y u) = aevalAeval x y (partialX2 u) * d x + aevalAeval x y (derivative u) * d y := by
  have hmul : ∀ p q : R[X][Y], SatisfiesBivariateChainRule d x y p → SatisfiesBivariateChainRule d x y q →
      SatisfiesBivariateChainRule d x y (p * q) := by
    intro p q hp hq
    simp only [SatisfiesBivariateChainRule] at hp hq ⊢
    rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hp, hq, partialX_mul, derivative_mul]
    simp only [map_add, map_mul]
    ring
  have hAdd2 : ∀ p q : R[X][Y], SatisfiesBivariateChainRule d x y p → SatisfiesBivariateChainRule d x y q →
      SatisfiesBivariateChainRule d x y (p + q) := by
    intro p q hp hq
    simp only [SatisfiesBivariateChainRule] at hp hq ⊢
    rw [map_add, map_add, hp, hq, partialX_add, derivative_add]
    simp only [map_add]
    ring
  have hCReal : ∀ r : R, SatisfiesBivariateChainRule d x y (C (C r)) := by
    intro r
    simp [SatisfiesBivariateChainRule, partialX_C]
  have hX : SatisfiesBivariateChainRule d x y (C X) := by
    simp [SatisfiesBivariateChainRule, partialX_C]
  have hY : SatisfiesBivariateChainRule d x y Y := by
    simp [SatisfiesBivariateChainRule, partialX_Y]
  have hC : ∀ a : R[X], SatisfiesBivariateChainRule d x y (C a) := by
    intro a
    induction a using Polynomial.induction_on with
    | C r => exact hCReal r
    | add p q hp hq => rw [C_add]; exact hAdd2 _ _ hp hq
    | monomial n r h => rw [pow_succ, ← mul_assoc, C_mul]; exact hmul _ _ h hX
  have : SatisfiesBivariateChainRule d x y u := by
    induction u using Polynomial.induction_on with
    | C a => exact hC a
    | add p q hp hq => exact hAdd2 _ _ hp hq
    | monomial n a h => rw [pow_succ, ← mul_assoc]; exact hmul _ _ h hY
  exact this

theorem eval_curveDerivation_mul_dx [Algebra R S] (d : Derivation R S S) {x y : S} {G : R[X][Y]}
    (hG : aevalAeval x y G = 0) (u : R[X][Y]) :
    aevalAeval x y (curveDerivation2 G u) * d x = aevalAeval x y (derivative G) * d (aevalAeval x y u) := by
  have hu := derivation_aevalAeval d x y u
  have h := derivation_aevalAeval d x y G
  rw [hG, map_zero] at h
  simp only [curveDerivation2, map_sub, map_mul]
  linear_combination (-aevalAeval x y (derivative G)) * hu + aevalAeval x y (derivative u) * h

end ArithmeticCore.FrobeniusProjectiveFiltration
