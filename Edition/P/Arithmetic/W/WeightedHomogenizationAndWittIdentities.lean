/- Reading edition
Proves evaluation, divisibility, multiplication, and differentiation formulas for weighted
homogenization and derives an identity relating the first Witt correction to weighted
leading terms.
-/

import P.Arithmetic.W.WittAuxiliaryPolynomialConstruction
import P.Arithmetic.W.WeightedBivariateDivisionBounds

noncomputable section
namespace ArithmeticCore.EffectiveDiophantineBounds
open Polynomial
open D (hInitialBound3 renameToZerothCoordinates LaurentPoly evalBivariate8 coeffwiseDerivative2)

namespace homogenizedAuxiliaryNonvanishing

section
variable {K : Type} [Field K]

theorem weaken_factorial_parameter {a : ℕ} {n : ℤ} {u : K[X][X]} (hu : LaurentPoly a n u) {i j : ℕ} (hi : i ∈ u.support)
    (hj : j ∈ (u.coeff i).support) : ((j + a * i : ℕ) : ℤ) ≤ n := by
  have h1 := hu i (Polynomial.mem_support_iff.mp hi)
  have h2 : (j : ℤ) ≤ (u.coeff i).natDegree := by exact_mod_cast Polynomial.le_natDegree_of_mem_supp j hj
  push_cast
  linarith

theorem scaled_support_weight_add_le {a N e d : ℕ} {n : ℤ} {u : K[X][X]} (hu : LaurentPoly a n u) (he : 2 * (N : ℤ) * n + d ≤ e) {i j : ℕ}
    (hi : i ∈ u.support) (hj : j ∈ (u.coeff i).support) : 2 * N * (j + a * i) + d ≤ e := by
  have h3 := weaken_factorial_parameter hu hi hj
  have h4 : (2 * N : ℤ) * ((j + a * i : ℕ) : ℤ) ≤ 2 * N * n := mul_le_mul_of_nonneg_left h3 (by positivity)
  have h5 : ((2 * N * (j + a * i) + d : ℕ) : ℤ) ≤ e := by push_cast at h4 ⊢; linarith
  exact_mod_cast h5

theorem map_hom_eq_scaled_eval {L : Type} [Field L] (f : hInitialBound3 K →+* L) {a N e : ℕ} {n : ℤ} {u : K[X][X]} (hu : LaurentPoly a n u)
    (he : 2 * (N : ℤ) * n ≤ e) (hw : f (MvPolynomial.X (2, 0)) ≠ 0) :
    f (hom a N e u) = f (MvPolynomial.X (2, 0)) ^ e *
      evalBivariate8 (u.map (mapRingHom (f.comp MvPolynomial.C))) (f (MvPolynomial.X (0, 0)) / f (MvPolynomial.X (2, 0)) ^ (2 * N))
        (f (MvPolynomial.X (1, 0)) / f (MvPolynomial.X (2, 0)) ^ (2 * N * a)) := by
  rw [evalBivariate8, Polynomial.eval_map, Polynomial.eval₂_eq_sum, Polynomial.sum_def, Polynomial.eval_finset_sum,
    Finset.mul_sum, hom, Polynomial.sum_def, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Polynomial.sum_def, map_sum, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.coe_mapRingHom, Polynomial.eval_map, Polynomial.eval₂_eq_sum, Polynomial.sum_def, Finset.sum_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hle := scaled_support_weight_add_le (d := 0) hu (by simpa using he) hi hj
  obtain ⟨m, hm⟩ : ∃ m, e = m + 2 * N * (j + a * i) := ⟨e - 2 * N * (j + a * i), by omega⟩
  rw [hm, Nat.add_sub_cancel]
  simp only [map_mul, map_pow, RingHom.coe_comp, Function.comp_apply]
  rw [div_pow, div_pow, ← pow_mul, ← pow_mul]
  field_simp
  ring

theorem eval_hom_eq_scaled_eval {a N e : ℕ} {n : ℤ} {u : K[X][X]} (hu : LaurentPoly a n u) (he : 2 * (N : ℤ) * n ≤ e)
    (ξ : Fin 3 × Fin 2 → K) (hw : ξ (2, 0) ≠ 0) :
    MvPolynomial.eval ξ (hom a N e u) =
      ξ (2, 0) ^ e * evalBivariate8 u (ξ (0, 0) / ξ (2, 0) ^ (2 * N)) (ξ (1, 0) / ξ (2, 0) ^ (2 * N * a)) := by
  have h := map_hom_eq_scaled_eval (MvPolynomial.eval ξ) hu he (by simpa using hw)
  have hc : (MvPolynomial.eval ξ).comp MvPolynomial.C = RingHom.id K := by ext; simp
  rw [hc, Polynomial.mapRingHom_id, Polynomial.map_id] at h
  simpa using h

theorem hom_is_weighted_homogeneous (p : ℕ) {a N e : ℕ} {n : ℤ} {u : K[X][X]} (hu : LaurentPoly a n u)
    (he : 2 * (N : ℤ) * n ≤ e) : (hom a N e u).IsWeightedHomogeneous (level2 (homogenizationWeights a N) p) e := by
  rw [hom, Polynomial.sum_def]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun i hi => ?_
  rw [Polynomial.sum_def]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun j hj => ?_
  have hle := scaled_support_weight_add_le (d := 0) hu (by simpa using he) hi hj
  obtain ⟨m, hm⟩ : ∃ m, e = m + 2 * N * (j + a * i) := ⟨e - 2 * N * (j + a * i), by omega⟩
  have hx : ∀ (v : Fin 3 × Fin 2) (k : ℕ),
      ((MvPolynomial.X v : hInitialBound3 K) ^ k).IsWeightedHomogeneous (level2 (homogenizationWeights a N) p) (k * level2 (homogenizationWeights a N) p v) :=
    fun v k => (MvPolynomial.isWeightedHomogeneous_X K _ v).pow k
  have := (((MvPolynomial.isWeightedHomogeneous_C (level2 (homogenizationWeights a N) p) ((u.coeff i).coeff j)).mul
    (hx (0, 0) j)).mul (hx (1, 0) i)).mul (hx (2, 0) m)
  rw [hm, Nat.add_sub_cancel]
  convert this using 1
  simp only [level2, homogenizationWeights]
  simp
  ring

theorem homogenizing_var_pow_dvd_hom {a N e d : ℕ} {n : ℤ} {u : K[X][X]} (hu : LaurentPoly a n u) (he : 2 * (N : ℤ) * n + d ≤ e) :
    (MvPolynomial.X (2, 0) : hInitialBound3 K) ^ d ∣ hom a N e u := by
  rw [hom, Polynomial.sum_def]
  refine Finset.dvd_sum fun i hi => ?_
  rw [Polynomial.sum_def]
  refine Finset.dvd_sum fun j hj => ?_
  have hle := scaled_support_weight_add_le hu he hi hj
  exact Dvd.dvd.mul_left (pow_dvd_pow _ (by omega)) _

theorem hom_eq_zero (a N e : ℕ) : hom a N e (0 : K[X][X]) = 0 := by simp [hom]

theorem hom_add_of_disjoint (a N e : ℕ) (u v : K[X][X]) : hom a N e (u + v) = hom a N e u + hom a N e v := by
  unfold hom
  refine Polynomial.sum_add_index _ _ _ (fun i => by simp) fun i c₁ c₂ => ?_
  exact Polynomial.sum_add_index _ _ _ (fun j => by simp) fun j k₁ k₂ => by simp [add_mul]

theorem hom_monomial (a N e i j : ℕ) (k : K) :
    hom a N e (monomial i (monomial j k)) = (MvPolynomial.C k : hInitialBound3 K) * MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) ^ j *
      MvPolynomial.X ((1 : Fin 3), (0 : Fin 2)) ^ i * MvPolynomial.X ((2 : Fin 3), (0 : Fin 2)) ^ (e - 2 * N * (j + a * i)) := by
  unfold hom
  rw [Polynomial.sum_monomial_index _ _ (by simp), Polynomial.sum_monomial_index _ _ (by simp)]

theorem weighted_homogenize_add (a N : ℕ) (G H : K[X][X]) : weightedHomogenize a N (G + H) = weightedHomogenize a N G + weightedHomogenize a N H := by
  unfold weightedHomogenize
  refine Polynomial.sum_add_index _ _ _ (fun i => by simp) fun i c₁ c₂ => ?_
  exact Polynomial.sum_add_index _ _ _ (fun j => by simp) fun j k₁ k₂ => by simp [add_mul]

theorem weighted_homogenize_monomial (a N i j : ℕ) (k : K) :
    weightedHomogenize a N (monomial i (monomial j k)) = MvPolynomial.C k * MvPolynomial.X 0 ^ j * MvPolynomial.X 1 ^ i *
      MvPolynomial.X 2 ^ (2 * N * (a * N - a * i - j)) := by
  unfold weightedHomogenize
  rw [Polynomial.sum_monomial_index _ _ (by simp), Polynomial.sum_monomial_index _ _ (by simp)]

theorem inner_derivative_add4 (u v : K[X][X]) : coeffwiseDerivative2 (u + v) = coeffwiseDerivative2 u + coeffwiseDerivative2 v := by
  unfold coeffwiseDerivative2
  exact Polynomial.sum_add_index _ _ _ (fun i => by simp) fun i c₁ c₂ => by simp

theorem coeff_derivative_monomial2 (i : ℕ) (c : K[X]) : coeffwiseDerivative2 (monomial i c) = monomial i (derivative c) := by
  unfold coeffwiseDerivative2
  rw [Polynomial.sum_monomial_index _ _ (by simp)]

theorem rename_weighted_homogenize_eq_hom (a N : ℕ) (G : K[X][X]) : renameToZerothCoordinates K (weightedHomogenize a N G) = hom a N (2 * N * (a * N)) G := by
  rw [weightedHomogenize, hom, Polynomial.sum_def, Polynomial.sum_def, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.sum_def, Polynomial.sum_def, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [map_mul, map_pow, D.renameToZerothCoordinates, MvPolynomial.rename_X, MvPolynomial.rename_C]
  rw [Nat.sub_sub, Nat.mul_sub, add_comm (a * i) j]

theorem rename_pderiv_one_eq_hom_derivative (a N : ℕ) (G : K[X][X]) :
    renameToZerothCoordinates K (MvPolynomial.pderiv 1 (weightedHomogenize a N G)) = hom a N (2 * N * (a * N) - 2 * N * a) (derivative G) := by
  induction G using Polynomial.induction_on' with
  | add G H hG hH => rw [weighted_homogenize_add, map_add, map_add, hG, hH, derivative_add, hom_add_of_disjoint]
  | monomial n c =>
    induction c using Polynomial.induction_on' with
    | add c d hc hd => rw [map_add (monomial n) c d, weighted_homogenize_add, map_add, map_add, hc, hd, derivative_add, hom_add_of_disjoint]
    | monomial j k =>
      have hAuxBound6 : (monomial j k : K[X]) * (n : K[X]) = monomial j (k * n) := by
        rw [← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, C_mul, ← map_natCast (C : K →+* K[X]) n]
        ring
      rw [weighted_homogenize_monomial, derivative_monomial, hAuxBound6]
      rcases n with _ | n
      · simp [hom_eq_zero]
      · rw [Nat.add_sub_cancel, hom_monomial]
        have hE : 2 * N * (a * N - a * (n + 1) - j) = 2 * N * (a * N) - 2 * N * a - 2 * N * (j + a * n) := by
          rw [Nat.sub_sub, Nat.mul_sub, Nat.sub_sub]
          congr 1
          ring
        rw [hE]
        simp [D.renameToZerothCoordinates, MvPolynomial.pderiv_X, Derivation.leibniz, Derivation.leibniz_pow, Pi.single_apply]
        ring

theorem rename_pderiv_zero_eq_hom_coeff_deriv (a N : ℕ) (G : K[X][X]) :
    renameToZerothCoordinates K (MvPolynomial.pderiv 0 (weightedHomogenize a N G)) = hom a N (2 * N * (a * N) - 2 * N) (coeffwiseDerivative2 G) := by
  induction G using Polynomial.induction_on' with
  | add G H hG hH => rw [weighted_homogenize_add, map_add, map_add, hG, hH, inner_derivative_add4, hom_add_of_disjoint]
  | monomial n c =>
    induction c using Polynomial.induction_on' with
    | add c d hc hd => rw [map_add (monomial n) c d, weighted_homogenize_add, map_add, map_add, hc, hd, ← hom_add_of_disjoint, ← inner_derivative_add4]
    | monomial j k =>
      rw [weighted_homogenize_monomial, coeff_derivative_monomial2, derivative_monomial]
      rcases j with _ | j
      · simp [hom_eq_zero]
      · rw [Nat.add_sub_cancel, hom_monomial]
        have hE : 2 * N * (a * N - a * n - (j + 1)) = 2 * N * (a * N) - 2 * N - 2 * N * (j + a * n) := by
          rw [Nat.sub_sub, Nat.mul_sub, Nat.sub_sub]
          congr 1
          ring
        rw [hE]
        simp [D.renameToZerothCoordinates, MvPolynomial.pderiv_X, Derivation.leibniz, Derivation.leibniz_pow, Pi.single_apply]
        ring

theorem weighted_homogenize_is_homogeneous {a N : ℕ} {G : K[X][X]} (hG : LaurentPoly a (a * N : ℕ) G) :
    (weightedHomogenize a N G).IsWeightedHomogeneous (homogenizationWeights a N) (2 * N * (a * N)) := by
  rw [weightedHomogenize, Polynomial.sum_def]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun i hi => ?_
  rw [Polynomial.sum_def]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun j hj => ?_
  have hle : j + a * i ≤ a * N := by exact_mod_cast weaken_factorial_parameter hG hi hj
  obtain ⟨m, hm⟩ : ∃ m, a * N = j + a * i + m := ⟨a * N - (j + a * i), by omega⟩
  have hx : ∀ (v : Fin 3) (k : ℕ),
      ((MvPolynomial.X v : MvPolynomial (Fin 3) K) ^ k).IsWeightedHomogeneous (homogenizationWeights a N) (k * homogenizationWeights a N v) :=
    fun v k => (MvPolynomial.isWeightedHomogeneous_X K _ v).pow k
  have := (((MvPolynomial.isWeightedHomogeneous_C (homogenizationWeights a N) ((G.coeff i).coeff j)).mul
    (hx 0 j)).mul (hx 1 i)).mul (hx 2 (2 * N * m))
  rw [show a * N - a * i - j = m by omega]
  convert this using 1
  simp only [homogenizationWeights]
  simp
  rw [hm]
  ring

theorem map_rename_zero_eq_eval {L : Type} [CommRing L] (f : hInitialBound3 K →+* L) (C0 : MvPolynomial (Fin 3) K) :
    f (renameToZerothCoordinates K C0) = MvPolynomial.eval₂ (f.comp MvPolynomial.C) (fun j => f (MvPolynomial.X (j, 0))) C0 := by
  induction C0 using MvPolynomial.induction_on with
  | C k => simp [D.renameToZerothCoordinates]
  | add p q hp hq => rw [map_add, map_add, hp, hq, MvPolynomial.eval₂_add]
  | mul_X p j hp =>
    rw [map_mul, map_mul, hp, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
    simp [D.renameToZerothCoordinates]

theorem eval_dehomogenize_at_one {L : Type} [Field L] (φ : K →+* L) (C0 : MvPolynomial (Fin 3) K) (τ σ : L) :
    evalBivariate8 ((dehomogenizeAtOne C0).map (mapRingHom φ)) τ σ = MvPolynomial.eval₂ φ ![τ, σ, 1] C0 := by
  induction C0 using MvPolynomial.induction_on with
  | C k => simp [dehomogenizeAtOne, evalBivariate8]
  | add p q hp hq =>
    rw [dehomogenizeAtOne, map_add, Polynomial.map_add, ← dehomogenizeAtOne, ← dehomogenizeAtOne, MvPolynomial.eval₂_add, ← hp, ← hq]
    simp [evalBivariate8]
  | mul_X p j hp =>
    rw [dehomogenizeAtOne, map_mul, Polynomial.map_mul, ← dehomogenizeAtOne, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, ← hp]
    simp only [evalBivariate8, Polynomial.eval_mul]
    congr 1
    fin_cases j <;> simp

theorem eval_weighted_homogeneous_scale2 {σ R L : Type} [CommSemiring R] [CommSemiring L] (g : R →+* L) {w : σ → ℕ} {n : ℕ}
    {F : MvPolynomial σ R} (hF : F.IsWeightedHomogeneous w n) (c : L) (x : σ → L) :
    MvPolynomial.eval₂ g (fun i => c ^ w i * x i) F = c ^ n * MvPolynomial.eval₂ g x F := by
  conv_lhs => rw [F.as_sum]
  conv_rhs => rw [F.as_sum]
  rw [MvPolynomial.eval₂_sum, MvPolynomial.eval₂_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hw : Finsupp.weight w m = n := hF (MvPolynomial.mem_support_iff.mp hm)
  have hc : (m.prod fun i e => (c ^ w i) ^ e) = c ^ Finsupp.weight w m := by
    rw [Finsupp.weight_apply, Finsupp.prod, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl fun i _ => by rw [← pow_mul, smul_eq_mul, mul_comm]
  rw [hw] at hc
  simp only [MvPolynomial.eval₂_monomial, mul_pow, Finsupp.prod_mul, hc]
  ring

abbrev WittPairFunctionField (K : Type) [Field K] := FractionRing (hInitialBound3 K)

theorem fraction_ring_map_injective : Function.Injective (algebraMap (hInitialBound3 K) (WittPairFunctionField K)) := IsFractionRing.injective _ _

theorem fraction_ring_var_ne_zero (v : Fin 3 × Fin 2) : algebraMap (hInitialBound3 K) (WittPairFunctionField K) (MvPolynomial.X v) ≠ 0 := by
  rw [Ne, ← map_zero (algebraMap (hInitialBound3 K) (WittPairFunctionField K)), fraction_ring_map_injective.eq_iff]
  exact MvPolynomial.X_ne_zero _

theorem rename_eq_hom_dehomogenize {a N e : ℕ} {n : ℤ} {C0 : MvPolynomial (Fin 3) K} (hC : C0.IsWeightedHomogeneous (homogenizationWeights a N) e)
    (hw : LaurentPoly a n (dehomogenizeAtOne C0)) (he : 2 * (N : ℤ) * n ≤ e) : renameToZerothCoordinates K C0 = hom a N e (dehomogenizeAtOne C0) := by
  apply fraction_ring_map_injective
  have hX := fraction_ring_var_ne_zero (K := K) (2, 0)
  rw [map_hom_eq_scaled_eval _ hw he hX, eval_dehomogenize_at_one, map_rename_zero_eq_eval]
  set W := algebraMap (hInitialBound3 K) (WittPairFunctionField K) (MvPolynomial.X (2, 0))
  have hPoint4 : (fun j : Fin 3 => algebraMap (hInitialBound3 K) (WittPairFunctionField K) (MvPolynomial.X (j, 0))) = fun j =>
      W ^ homogenizationWeights a N j * ![algebraMap (hInitialBound3 K) (WittPairFunctionField K) (MvPolynomial.X (0, 0)) / W ^ (2 * N),
        algebraMap (hInitialBound3 K) (WittPairFunctionField K) (MvPolynomial.X (1, 0)) / W ^ (2 * N * a), 1] j := by
    funext j
    fin_cases j <;> simp [homogenizationWeights, W] <;> field_simp
  rw [hPoint4, eval_weighted_homogeneous_scale2 _ hC]

theorem hom_mul {a N e e' : ℕ} {n n' : ℤ} {u v : K[X][X]} (hu : LaurentPoly a n u) (hWitness : LaurentPoly a n' v)
    (he : 2 * (N : ℤ) * n ≤ e) (hOneLeE4 : 2 * (N : ℤ) * n' ≤ e') :
    hom a N (e + e') (u * v) = hom a N e u * hom a N e' v := by
  have huv : LaurentPoly a (n + n') (u * v) := (D.weighted_degree_arithmetic_bounds K a).1 _ _ _ _ hu hWitness
  apply fraction_ring_map_injective
  have hX := fraction_ring_var_ne_zero (K := K) (2, 0)
  rw [map_mul, map_hom_eq_scaled_eval _ huv (by push_cast; linarith) hX, map_hom_eq_scaled_eval _ hu he hX, map_hom_eq_scaled_eval _ hWitness hOneLeE4 hX,
    Polynomial.map_mul]
  simp only [evalBivariate8, Polynomial.eval_mul]
  ring

theorem hom_degree_add {a N e d : ℕ} {n : ℤ} {u : K[X][X]} (hu : LaurentPoly a n u) (he : 2 * (N : ℤ) * n ≤ e) :
    hom a N (e + d) u = MvPolynomial.X (2, 0) ^ d * hom a N e u := by
  apply fraction_ring_map_injective
  have hX := fraction_ring_var_ne_zero (K := K) (2, 0)
  rw [map_mul, map_hom_eq_scaled_eval _ hu (by push_cast; linarith) hX, map_hom_eq_scaled_eval _ hu he hX, map_pow]
  ring

theorem weighted_derivative_sum_eq_lead_terms {p : ℕ} [Fact p.Prime] [CharP K p] {a N e : ℕ} {W : MvPolynomial (Fin 3) K}
    (C0 : MvPolynomial (Fin 3) K) (hW : W.IsWeightedHomogeneous (homogenizationWeights a N) e) :
    MvPolynomial.X (2, 0) ^ p *
        (∑ j, renameToZerothCoordinates K (MvPolynomial.pderiv j W ^ p) * MvPolynomial.X (j, 1) + renameToZerothCoordinates K C0) -
      (e : hInitialBound3 K) * MvPolynomial.X (2, 1) * renameToZerothCoordinates K W ^ p =
      MvPolynomial.X (2, 0) ^ p * renameToZerothCoordinates K C0 + renameToZerothCoordinates K (MvPolynomial.pderiv 1 W) ^ p * lead p (2 * N * a) 1 +
        renameToZerothCoordinates K (MvPolynomial.pderiv 0 W) ^ p * lead p (2 * N) 0 := by
  have hNatCastFrob : ∀ n : ℕ, ((n : hInitialBound3 K)) ^ p = n := fun n => by rw [← frobenius_def, map_natCast]
  have hENonneg := hW.sum_weight_X_mul_pderiv
  simp only [Fin.sum_univ_three, homogenizationWeights, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, one_smul, nsmul_eq_mul] at hENonneg
  have hE := congrArg (renameToZerothCoordinates K) hENonneg
  simp only [map_add, map_mul, map_natCast, D.renameToZerothCoordinates, MvPolynomial.rename_X] at hE
  have hP := congrArg (· ^ p) hE
  simp only [add_pow_char, mul_pow, hNatCastFrob] at hP
  simp only [map_pow, Fin.sum_univ_three, lead, D.renameToZerothCoordinates]
  linear_combination MvPolynomial.X ((2 : Fin 3), (1 : Fin 2)) * hP

end

end homogenizedAuxiliaryNonvanishing

end ArithmeticCore.EffectiveDiophantineBounds
