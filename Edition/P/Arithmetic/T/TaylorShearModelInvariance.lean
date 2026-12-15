/- Reading edition
Uses Taylor translation to preserve quotient norms and irreducibility, derives derivative
identities for shears, and controls transformed model data, evaluations, and coefficient
houses.
-/

import P.Arithmetic.I.IntegralPointReductionStatements
import P.Arithmetic.C.CurveModelTranslationAndRootScaling

noncomputable section
namespace ArithmeticCore.EffectiveDiophantineBounds.SourceBounds.ImportedModel
open Polynomial NumberField ArithmeticCore.EffectiveDiophantineBounds.ImportedModel

section Quotient
variable {R : Type} [CommRing R]

def taylorAdjoinRootEquiv (G : R[X]) (u : R) : AdjoinRoot (taylor u G) ≃ₐ[R] AdjoinRoot G :=
  Ideal.quotientEquivAlg (Ideal.span {taylor u G}) (Ideal.span {G}) (taylorEquiv u).symm (by
    rw [Ideal.map_span, Set.image_singleton]
    congr 2
    exact ((taylorEquiv u).symm_apply_apply G).symm)

theorem adjoin_root_norm_taylor (G H : R[X]) (u : R) :
    Algebra.norm R (AdjoinRoot.mk (taylor u G) (taylor u H)) = Algebra.norm R (AdjoinRoot.mk G H) := by
  rw [← Algebra.norm_eq_of_algEquiv (taylorAdjoinRootEquiv G u) (AdjoinRoot.mk (taylor u G) (taylor u H))]
  congr 1
  exact congrArg (Ideal.Quotient.mk (Ideal.span {G})) ((taylorEquiv u).symm_apply_apply H)

theorem irreducible_taylor [IsDomain R] {G : R[X]} (hG : Irreducible G) (u : R) : Irreducible (taylor u G) :=
  (MulEquiv.irreducible_iff (f := (taylorEquiv u).toRingEquiv.toMulEquiv)).2 hG

end Quotient

section PointDifferenceCriterion
variable {K : Type} [Field K]

theorem inner_derivative_mul4 (u v : K[X][X]) : D.coeffwiseDerivative2 (u * v) = D.coeffwiseDerivative2 u *
    v + u * D.coeffwiseDerivative2 v :=
  Polynomial.ext fun n => by
    simp only [coeff_add, D.coeff_inner_derivative, coeff_mul, derivative_sum, derivative_mul, Finset.sum_add_distrib]

theorem coeff_deriv_X2 : D.coeffwiseDerivative2 (X : K[X][X]) = 0 := by
  have h := D.coeffDeriv_mul_X (1 : K[X][X])
  rwa [one_mul, ← C_1, D.coeffDeriv_C, derivative_one, C_0, zero_mul] at h

theorem coeff_deriv_taylor (u : K[X]) (G : K[X][X]) :
    D.coeffwiseDerivative2 (taylor u G) = taylor u (D.coeffwiseDerivative2 G) + C (derivative u) * taylor u (derivative G) := by
  have hY : D.coeffwiseDerivative2 (X + C u : K[X][X]) = C (derivative u) := by rw [D.coeffDeriv_add,
      coeff_deriv_X2, D.coeffDeriv_C, zero_add]
  refine Polynomial.induction_on G (fun b => ?_) (fun p q hp hq => ?_) (fun n b h => ?_)
  · rw [taylor_C, D.coeffDeriv_C, taylor_C, derivative_C, map_zero, mul_zero, add_zero]
  · rw [map_add, D.coeffDeriv_add, hp, hq, D.coeffDeriv_add, map_add, derivative_add, map_add]
    ring
  · have e : C b * X ^ (n + 1) = C b * X ^ n * X := by ring
    have hd : derivative (C b * X ^ n * X) = derivative (C b * X ^ n) * X + C b * X ^ n := by
      rw [derivative_mul, derivative_X, mul_one]
    rw [e, taylor_mul, taylor_X, inner_derivative_mul4, h, hY, D.coeffDeriv_mul_X, hd]
    simp only [map_add, taylor_mul, taylor_X]
    ring

theorem derivative_taylor {R : Type} [CommRing R] (u : R) (G : R[X]) :
    derivative (taylor u G) = taylor u (derivative G) := by
  rw [taylor_apply, taylor_apply, derivative_comp, derivative_add, derivative_X, derivative_C, add_zero, one_mul]

def shearMatrix (l : K) (G : K[X][X]) : K[X][X] := taylor (-(C l * X)) G

theorem shear_mul (l : K) (G H : K[X][X]) : shearMatrix l (G * H) = shearMatrix l G * shearMatrix l H := taylor_mul _ _ _

theorem shear_C (l : K) (p : K[X]) : shearMatrix l (C p) = C p := taylor_C _ _

theorem coeff_deriv_shear (l : K) (G : K[X][X]) :
    D.coeffwiseDerivative2 (shearMatrix l G) = shearMatrix l (D.coeffwiseDerivative2 G) - C (C l) * shearMatrix l (derivative G) := by
  rw [shearMatrix, coeff_deriv_taylor, derivative_neg, derivative_C_mul_X, map_neg, neg_mul, ← sub_eq_add_neg]
  rfl

theorem derivative_shear (l : K) (G : K[X][X]) : derivative (shearMatrix l G) = shearMatrix l (derivative G) :=
  derivative_taylor _ _

theorem norm_from_zero_shear (l : K) (G H : K[X][X]) : norm2 (shearMatrix l G) (shearMatrix l H) = norm2 G H :=
  adjoin_root_norm_taylor G H _

theorem shear_coeff_nat_degree_le {a N : ℕ} (ha : 1 ≤ a) {G : K[X][X]} (hS : RectangleRepresentation a N G) (l : K) (i : ℕ) :
    ((shearMatrix l G).coeff i).natDegree ≤ a * (N - i) := by
  have hlt : (hasseDeriv i G).natDegree < N + 1 :=
    Nat.lt_succ_of_le ((natDegree_hasseDeriv_le G i).trans ((Nat.sub_le _ _).trans hS.deg.le))
  have hu : (-(C l * X) : K[X]).natDegree ≤ 1 := by
    rw [natDegree_neg]
    exact (natDegree_C_mul_le _ _).trans natDegree_X_le
  rw [shearMatrix, taylor_coeff, eval_eq_sum_range' hlt]
  refine natDegree_sum_le_of_forall_le _ _ fun m _ => ?_
  rw [hasseDeriv_coeff]
  by_cases hm : m + i ≤ N
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hm
    have h1 : ((((m + i).choose i : ℕ) : K[X]) * G.coeff (m + i)).natDegree ≤ a * (N - (m + i)) := by
      refine natDegree_mul_le.trans ?_
      rw [natDegree_natCast, zero_add]
      exact hS.wt _
    have h2 := natDegree_pow_le_of_le m hu
    refine natDegree_mul_le.trans ((add_le_add h1 h2).trans ?_)
    have e1 : N - (m + i) = k := by omega
    have e2 : N - i = m + k := by omega
    rw [e1, e2]
    nlinarith
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hS.deg]; omega), mul_zero, zero_mul, natDegree_zero]
    exact Nat.zero_le _

theorem rectangle_representation_shear {a N : ℕ} (ha : 1 ≤ a) {G : K[X][X]} (hS : RectangleRepresentation a N G)
    (l : K) : RectangleRepresentation a N (shearMatrix l G) :=
  ⟨by rw [Monic, shearMatrix, leadingCoeff_taylor]; exact hS.monic, by rw [shearMatrix, natDegree_taylor]; exact hS.deg,
    shear_coeff_nat_degree_le ha hS l⟩

theorem data_shear_zero {a N l : ℕ} {G : K[X][X]} (hD : MonicRelationDegreeConditions a N l G) :
    MonicRelationDegreeConditions a N 0 (shearMatrix (l : K) G) := by
  have e1 : norm2 (shearMatrix (l : K) G) (derivative (shearMatrix (l : K) G)) = norm2 G (derivative G) := by
    rw [derivative_shear, norm_from_zero_shear]
  have e2 : norm2 (shearMatrix (l : K) G) (((0 : ℕ) : K[X][X]) * derivative (shearMatrix (l : K) G) -
      D.coeffwiseDerivative2 (shearMatrix (l : K) G)) =
      norm2 G ((l : K[X][X]) * derivative G - D.coeffwiseDerivative2 G) := by
    rw [← norm_from_zero_shear (l : K) G ((l : K[X][X]) * derivative G - D.coeffwiseDerivative2 G)]
    congr 1
    have hl : ((l : ℕ) : K[X][X]) = C (C (l : K)) := by simp
    rw [coeff_deriv_shear, hl]
    simp only [shearMatrix, map_sub, taylor_mul, taylor_C, Nat.cast_zero, zero_mul]
    ring
  refine ⟨hD.a1, hD.N2, rectangle_representation_shear hD.a1 hD.shape _, by rw [e1]; exact hD.ne, fun h h1 h2 => ?_⟩
  rw [e1] at h1 ⊢
  rw [e2] at h2
  exact hD.R h h1 h2

theorem irreducible_map_shear {L : Type} [Field L] (ι : K →+* L) {G : K[X][X]}
    (hG : Irreducible (G.map (mapRingHom ι))) (l : K) : Irreducible ((shearMatrix l G).map (mapRingHom ι)) := by
  rw [shearMatrix, map_taylor]
  exact irreducible_taylor hG _

theorem eval_eval_eq_eval_map2 (G : K[X][X]) (q : K[X]) (t : K) :
    (G.eval q).eval t = (G.map (evalRingHom t)).eval (q.eval t) := by
  rw [eval_map]
  change evalRingHom t (eval₂ (RingHom.id _) q G) = _
  rw [hom_eval₂, RingHom.comp_id]
  rfl

theorem eval_shear_shift (l : K) (G : K[X][X]) (s t : K) : D.evalBivariate8 (shearMatrix l G) t (s + l * t) = D.evalBivariate8 G t s := by
  simp only [D.evalBivariate8]
  rw [shearMatrix, taylor_eval, eval_eval_eq_eval_map2, eval_eval_eq_eval_map2]
  congr 1
  simp only [eval_add, eval_C, eval_neg, eval_mul, eval_X]
  ring

theorem data_zero_scale_roots {a N : ℕ} {c : K} {G : K[X][X]} (hD : MonicRelationDegreeConditions a N 0 G) (hc : c ≠ 0) :
    MonicRelationDegreeConditions a N 0 (G.scaleRoots (C c)) := by
  have hMon := hD.shape.monic
  have hdeg := hD.shape.deg
  have hN : 1 ≤ N := by have := hD.N2; omega
  have hk : IsUnit (C c) := Polynomial.isUnit_C.2 (Ne.isUnit hc)
  have e1 : norm2 (G.scaleRoots (C c)) (derivative (G.scaleRoots (C c))) =
      Algebra.norm K[X] (AdjoinRoot.of G (C c ^ (N - 1))) * norm2 G (derivative G) := by
    show Algebra.norm K[X] _ = _
    rw [norm_mk_scaleRoots G _ hk, derivative_scaleRoots_comp hdeg, norm_mk_C_mul]
    rfl
  have e2 : norm2 (G.scaleRoots (C c)) (((0 : ℕ) : K[X][X]) * derivative (G.scaleRoots (C c)) -
      D.coeffwiseDerivative2 (G.scaleRoots (C c))) =
      Algebra.norm K[X] (AdjoinRoot.of G (C c ^ N)) * norm2 G (((0 : ℕ) : K[X][X]) * derivative G - D.coeffwiseDerivative2 G) := by
    simp only [Nat.cast_zero, zero_mul, zero_sub]
    show Algebra.norm K[X] _ = _
    rw [norm_mk_scaleRoots G _ hk, neg_comp, coeffDeriv_scaleRoots_comp hdeg, ← mul_neg, norm_mk_C_mul]
    rfl
  have hu1 := isUnit_norm_of_unit G (hk.pow (N - 1))
  have hu2 := isUnit_norm_of_unit G (hk.pow N)
  have hUnitAux8 : ∀ {v : K[X]} (x : K[X]), IsUnit v → (v * x).natDegree = x.natDegree := fun x hWitness => by
    obtain ⟨e, he, rfl⟩ := Polynomial.isUnit_iff.1 hWitness
    exact natDegree_C_mul he.ne_zero
  refine ⟨hD.a1, hD.N2, ⟨(monic_scaleRoots_iff _).2 hMon, by rw [natDegree_scaleRoots, hdeg], fun i => ?_⟩,
    ?_, fun h h1 h2 => ?_⟩
  · rw [coeff_scaleRoots, ← C_pow]
    exact (natDegree_mul_C_le _ _).trans (hD.shape.wt i)
  · rw [e1]
    exact mul_ne_zero hu1.ne_zero hD.ne
  · rw [e1] at h1 ⊢
    rw [e2] at h2
    rw [hUnitAux8 _ hu1]
    exact hD.R h (hu1.dvd_mul_left.1 h1) (hu2.dvd_mul_left.1 h2)

end PointDifferenceCriterion

section TranscendenceBasisAlgSize
variable {F : Type} [Field F] [NumberField F]

theorem shear_coeff_mem_and_house_le (S : Subring F) {G : F[X][X]} {N l : ℕ} (hG : G.natDegree ≤ N) {B : ℝ} (hB0 : 0 ≤ B)
    (hS : ∀ i k, (G.coeff i).coeff k ∈ S) (hB : ∀ i k, house ((G.coeff i).coeff k) ≤ B) (i k : ℕ) :
    ((shearMatrix (l : F) G).coeff i).coeff k ∈ S ∧
      house (((shearMatrix (l : F) G).coeff i).coeff k) ≤ (N + 1) * ((2 * (l + 1)) ^ N * B) := by
  have hlt : (hasseDeriv i G).natDegree < N + 1 :=
    Nat.lt_succ_of_le ((natDegree_hasseDeriv_le G i).trans ((Nat.sub_le _ _).trans hG))
  have hPointwise : ∀ m, ((hasseDeriv i G).coeff m * (-(C (l : F) * X)) ^ m).coeff k =
      (((m + i).choose i : ℕ) : F) * (-(l : F)) ^ m * (if m ≤ k then (G.coeff (m + i)).coeff (k - m) else 0) := by
    intro m
    have hc : ((((m + i).choose i : ℕ)) : F[X]) = C ((((m + i).choose i : ℕ)) : F) := (map_natCast C _).symm
    have e : (hasseDeriv i G).coeff m * (-(C (l : F) * X)) ^ m =
        C ((((m + i).choose i : ℕ) : F) * (-(l : F)) ^ m) * (G.coeff (m + i) * X ^ m) := by
      rw [hasseDeriv_coeff, hc, C_mul, C_pow, C_neg]
      ring
    rw [e, coeff_C_mul, coeff_mul_X_pow']
  have hsum : ((shearMatrix (l : F) G).coeff i).coeff k = ∑ m ∈ Finset.range (N + 1),
      (((m + i).choose i : ℕ) : F) * (-(l : F)) ^ m * (if m ≤ k then (G.coeff (m + i)).coeff (k - m) else 0) := by
    rw [shearMatrix, taylor_coeff, eval_eq_sum_range' hlt, finsetSum_coeff]
    exact Finset.sum_congr rfl fun m _ => hPointwise m
  have hl : house (-(l : F)) = l := by
    rw [show -(l : F) = ((-(l : ℤ) : ℤ) : F) by push_cast; ring, house_intCast]
    simp
  have h0 : house (0 : F) = 0 := by simpa using house_intCast (K := F) 0
  have hReal : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  rw [hsum]
  refine ⟨S.sum_mem fun m _ => S.mul_mem (S.mul_mem (natCast_mem S _) (S.pow_mem (S.neg_mem (natCast_mem S l)) _))
    (by split_ifs; exacts [hS _ _, S.zero_mem]), ?_⟩
  refine (house_sum_le_sum_house _ _).trans ?_
  calc ∑ m ∈ Finset.range (N + 1), house ((((m + i).choose i : ℕ) : F) * (-(l : F)) ^ m *
        (if m ≤ k then (G.coeff (m + i)).coeff (k - m) else 0))
      ≤ ∑ _m ∈ Finset.range (N + 1), (2 * ((l : ℝ) + 1)) ^ N * B := Finset.sum_le_sum fun m hm => ?_
    _ = (N + 1) * ((2 * (l + 1)) ^ N * B) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring
  rw [Finset.mem_range] at hm
  by_cases hAuxBound6 : m ≤ k ∧ m + i ≤ N
  · simp only [hAuxBound6.1, ↓reduceIte]
    have h1 : (((m + i).choose i : ℕ) : ℝ) ≤ 2 ^ N := by
      exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) hAuxBound6.2)
    have h2 : (l : ℝ) ^ m ≤ ((l : ℝ) + 1) ^ N :=
      (pow_le_pow_left₀ hReal (by linarith) m).trans (pow_le_pow_right₀ (by linarith) (by omega))
    calc house ((((m + i).choose i : ℕ) : F) * (-(l : F)) ^ m * (G.coeff (m + i)).coeff (k - m))
        ≤ house ((((m + i).choose i : ℕ) : F) * (-(l : F)) ^ m) * house ((G.coeff (m + i)).coeff (k - m)) :=
          house_mul_le _ _
      _ ≤ ((((m + i).choose i : ℕ) : ℝ) * (l : ℝ) ^ m) * B := by
          refine mul_le_mul ((house_mul_le _ _).trans ?_) (hB _ _) (house_nonneg _) (by positivity)
          rw [ArithmeticCore.D.house_natCast, ← hl]
          exact mul_le_mul_of_nonneg_left (house_pow _ _).le (Nat.cast_nonneg _)
      _ ≤ (2 ^ N * ((l : ℝ) + 1) ^ N) * B :=
          mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (by positivity) (by positivity)) hB0
      _ = (2 * ((l : ℝ) + 1)) ^ N * B := by rw [mul_pow]
  · have hz : (if m ≤ k then (G.coeff (m + i)).coeff (k - m) else 0) = 0 := by
      split_ifs with h
      · have h' := not_and.1 hAuxBound6 h
        rw [coeff_eq_zero_of_natDegree_lt (p := G) (n := m + i) (by omega), coeff_zero]
      · rfl
    rw [hz, mul_zero, h0]
    positivity

end TranscendenceBasisAlgSize

end ArithmeticCore.EffectiveDiophantineBounds.SourceBounds.ImportedModel
