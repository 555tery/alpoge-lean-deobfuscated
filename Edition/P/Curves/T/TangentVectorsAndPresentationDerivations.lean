/- Reading edition
Constructs derivations from vectors annihilating the defining relations and obtains
nonzero tangent vectors with a prescribed zero coordinate when the Jacobian derivation
vanishes after evaluation.
-/

import P.Curves.W.WeightedCopyIngredientChain

noncomputable section

namespace ArithmeticCore.SmoothCurveData.WeightedCopyFamily



namespace tangent_derivation_of_jacobian_zero

open MvPolynomial

section
variable {A B k : Type} [CommRing A] [CommRing B] [Field k] [Algebra A B] [Algebra A k]
  [Algebra B k] [IsScalarTower A B k] {n : ℕ}
  (P : Algebra.Presentation A B (Fin (n + 1)) (Fin n))

def evalAtFieldPoint : MvPolynomial (Fin (n + 1)) A →ₐ[A] k :=
  (IsScalarTower.toAlgHom A B k).comp (aeval P.val)

lemma eval_at_field_point_apply (p : MvPolynomial (Fin (n + 1)) A) :
    evalAtFieldPoint P p = algebraMap B k (aeval P.val p) := rfl

def directionalDerivative8 (z : Fin (n + 1) → k) : MvPolynomial (Fin (n + 1)) A →ₗ[A] k :=
  ∑ j, z j • ((evalAtFieldPoint (k := k) P).toLinearMap ∘ₗ (pderiv (R := A) j).toLinearMap)

lemma directional_derivative_apply (z : Fin (n + 1) → k) (p : MvPolynomial (Fin (n + 1)) A) :
    directionalDerivative8 P z p = ∑ j, z j * evalAtFieldPoint P (pderiv j p) := by
  simp [directionalDerivative8, smul_eq_mul]

lemma directional_derivative_mul4 (z : Fin (n + 1) → k) (p q : MvPolynomial (Fin (n + 1)) A) :
    directionalDerivative8 P z (p * q) = evalAtFieldPoint P p * directionalDerivative8 P z q + evalAtFieldPoint P q * directionalDerivative8 P z p := by
  simp only [directional_derivative_apply, Derivation.leibniz, smul_eq_mul, map_add, map_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma value_relation_eq_zero (a : Fin n) : evalAtFieldPoint (k := k) P (P.relation a) = 0 := by
  simp [eval_at_field_point_apply]

lemma directional_derivative_eq_zero_of_ker {z : Fin (n + 1) → k} (hz : ∀ a, directionalDerivative8 P z (P.relation a) = 0)
    (p : MvPolynomial (Fin (n + 1)) A) (hp : aeval P.val p = 0) : directionalDerivative8 P z p = 0 := by
  have hmem : p ∈ Ideal.span (Set.range P.relation) := by
    rw [P.span_range_relation_eq_ker, P.ker_eq_ker_aeval_val]
    exact hp
  obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 hmem
  simp [map_sum, directional_derivative_mul4, hz, value_relation_eq_zero]

lemma directional_derivative_congr {z : Fin (n + 1) → k} (hz : ∀ a, directionalDerivative8 P z (P.relation a) = 0)
    {p q : MvPolynomial (Fin (n + 1)) A} (h : aeval P.val p = aeval P.val q) :
    directionalDerivative8 P z p = directionalDerivative8 P z q := by
  have := directional_derivative_eq_zero_of_ker P hz (p - q) (by rw [map_sub, h, sub_self])
  rwa [map_sub, sub_eq_zero] at this

def derivationOfTangentVector (z : Fin (n + 1) → k) (hz : ∀ a, directionalDerivative8 P z (P.relation a) = 0) :
    Derivation A B k where
  toFun b := directionalDerivative8 P z (P.σ b)
  map_add' b c := by
    rw [← map_add]
    exact directional_derivative_congr P hz (by simp)
  map_smul' a b := by
    rw [RingHom.id_apply, ← map_smul]
    exact directional_derivative_congr P hz (by simp [map_smul])
  map_one_eq_zero' := by
    change directionalDerivative8 P z (P.σ 1) = 0
    rw [directional_derivative_congr P hz (q := 1) (by simp)]
    simp [directional_derivative_apply]
  leibniz' a b := by
    change directionalDerivative8 P z (P.σ (a * b)) = a • directionalDerivative8 P z (P.σ b) + b • directionalDerivative8 P z (P.σ a)
    rw [directional_derivative_congr P hz (q := P.σ a * P.σ b) (by simp), directional_derivative_mul4]
    simp [eval_at_field_point_apply, Algebra.smul_def]

lemma shift_derivation_val (z : Fin (n + 1) → k) (hz : ∀ a, directionalDerivative8 P z (P.relation a) = 0)
    (m : Fin (n + 1)) : derivationOfTangentVector P z hz (P.val m) = z m := by
  change directionalDerivative8 P z (P.σ (P.val m)) = z m
  rw [directional_derivative_congr P hz (q := MvPolynomial.X m) (by simp), directional_derivative_apply]
  simp [pderiv_X, Pi.single_apply]

lemma exists_nonzero_tangent_vector_coord_zero (δ : Derivation A B B)
    (hP : ∀ p, δ (aeval P.val p) = aeval P.val (jacobianDet2 P.relation p))
    (hk : ∀ b, algebraMap B k (δ b) = 0) (i : Fin (n + 1)) :
    ∃ z : Fin (n + 1) → k, z ≠ 0 ∧ z i = 0 ∧ ∀ a, directionalDerivative8 P z (P.relation a) = 0 := by
  set M : Matrix (Fin (n + 1)) (Fin (n + 1)) (MvPolynomial (Fin (n + 1)) A) :=
    Matrix.of fun a b =>
      pderiv b (Fin.cons (α := fun _ => _) (MvPolynomial.X i) P.relation a) with hM
  have hDetAux4 : ((evalAtFieldPoint (k := k) P).toRingHom.mapMatrix M).det = 0 := by
    rw [← RingHom.map_det (evalAtFieldPoint (k := k) P).toRingHom M]
    have h := hk (aeval P.val (MvPolynomial.X (R := A) i))
    rw [hP] at h
    exact h
  obtain ⟨z, hzNe15, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hDetAux4
  refine ⟨z, hzNe15, ?_, fun a => ?_⟩
  · have h0 := congrFun hz 0
    simpa [Matrix.mulVec, dotProduct, hM, pderiv_X, Pi.single_apply] using h0
  · have ha := congrFun hz a.succ
    simp only [Matrix.mulVec, dotProduct, hM, RingHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.of_apply, Fin.cons_succ, Pi.zero_apply] at ha
    rw [directional_derivative_apply, ← ha]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _

end

end tangent_derivation_of_jacobian_zero

theorem tangent_derivation_of_jacobian_zero : CotangentStep := by
  intro _ A B _ _ _ δ hδ k _ _ _ _ hk
  obtain ⟨n, P, hP⟩ := hδ
  obtain ⟨z, hzNe15, -, hz⟩ := tangent_derivation_of_jacobian_zero.exists_nonzero_tangent_vector_coord_zero P δ hP hk 0
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hzNe15
  obtain ⟨w, hw0, hwj, hw⟩ := tangent_derivation_of_jacobian_zero.exists_nonzero_tangent_vector_coord_zero P δ hP hk j
  obtain ⟨l, hl⟩ := Function.ne_iff.1 hw0
  refine ⟨tangent_derivation_of_jacobian_zero.derivationOfTangentVector P z hz, tangent_derivation_of_jacobian_zero.derivationOfTangentVector P w hw, P.val j, P.val l, ?_⟩
  rw [tangent_derivation_of_jacobian_zero.shift_derivation_val, tangent_derivation_of_jacobian_zero.shift_derivation_val, tangent_derivation_of_jacobian_zero.shift_derivation_val, tangent_derivation_of_jacobian_zero.shift_derivation_val, hwj,
    mul_zero]
  exact mul_ne_zero hj hl

end ArithmeticCore.SmoothCurveData.WeightedCopyFamily
