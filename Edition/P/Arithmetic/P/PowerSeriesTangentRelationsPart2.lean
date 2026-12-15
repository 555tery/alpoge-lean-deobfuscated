/- Reading edition
Combines first-order power series evaluation formulas with bounded polynomial lifts to
derive tangent relations from the assumed polynomial relation and lifting results.
-/

module
public import P.Arithmetic.S.SharpInequalityTangentReduction
public import P.Arithmetic.S.SmallPolynomialClosureEstimates

@[expose] public section

open scoped BigOperators
noncomputable section

namespace ArithmeticCore.One
open MvPolynomial ArithmeticCore.UniformSelection.PolyNorms

namespace FormalTangentLiftDichotomyReduction

theorem coeff_one_mul2 (f g : PowerSeries ℚ) :
    PowerSeries.coeff 1 (f * g) =
      PowerSeries.constantCoeff f * PowerSeries.coeff 1 g + PowerSeries.coeff 1 f * PowerSeries.constantCoeff g := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ]
  simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]

theorem coeff_one_pow2 (f : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff 1 (f ^ n) = n * PowerSeries.constantCoeff f ^ (n - 1) * PowerSeries.coeff 1 f := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, coeff_one_mul2, ih, map_pow]
    rcases n with _ | n
    · simp
    · simp only [Nat.add_sub_cancel, pow_succ]
      push_cast
      ring

theorem constant_coeff_aeval {σ : Type} (z : σ → PowerSeries ℚ) (Q : MvPolynomial σ ℤ) :
    PowerSeries.constantCoeff (aeval z Q) = aeval (fun l => PowerSeries.constantCoeff (z l)) Q := by
  induction Q using MvPolynomial.induction_on with
  | C k => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p n hp => simp [hp]

theorem coeff_one_aeval3 {σ : Type} [Fintype σ] [DecidableEq σ] (z : σ → PowerSeries ℚ) (Q : MvPolynomial σ ℤ) :
    PowerSeries.coeff 1 (aeval z Q) =
      ∑ l, aeval (fun l => PowerSeries.constantCoeff (z l)) (pderiv l Q) * PowerSeries.coeff 1 (z l) := by
  induction Q using MvPolynomial.induction_on with
  | C k =>
    have hk : (algebraMap ℤ (PowerSeries ℚ)) k = PowerSeries.C (k : ℚ) := by simp
    rw [aeval_C, hk, PowerSeries.coeff_C]
    simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p n hp =>
    rw [map_mul, aeval_X, coeff_one_mul2, hp, constant_coeff_aeval]
    simp [Derivation.leibniz, pderiv_X, Pi.single_apply, add_mul, Finset.sum_add_distrib, Finset.sum_mul,
      apply_ite (aeval _), ite_mul]
    exact Finset.sum_congr rfl fun x _ => by ring

theorem coeff_one_eval_two {σ : Type} [Fintype σ] [DecidableEq σ] (z : σ → PowerSeries ℚ)
    (p : Polynomial (MvPolynomial σ ℤ)) (η : PowerSeries ℚ) :
    PowerSeries.coeff 1 (p.eval₂ (aeval z).toRingHom η) =
      p.sum (fun k e => PowerSeries.coeff 1 (aeval z e) * PowerSeries.constantCoeff η ^ k) +
        p.derivative.eval₂ (aeval fun l => PowerSeries.constantCoeff (z l)).toRingHom (PowerSeries.constantCoeff η) *
          PowerSeries.coeff 1 η := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.eval₂_add, map_add, hp, hq, Polynomial.sum_add_index _ _ _ (by simp)
      (by intros; simp [add_mul]), Polynomial.derivative_add, Polynomial.eval₂_add]
    ring
  | monomial n e =>
    rw [Polynomial.eval₂_monomial, Polynomial.sum_monomial_index _ _ (by simp), Polynomial.derivative_monomial,
      Polynomial.eval₂_monomial, coeff_one_mul2, coeff_one_pow2]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_natCast, map_pow, constant_coeff_aeval]
    ring

theorem exists_nonzero_coeff_with_zero_constant (Q : Polynomial (PowerSeries ℚ)) (hQ : Q ≠ 0) (π : PowerSeries ℚ)
    (hπ : π ≠ 0) (hConstCoeffZero : PowerSeries.constantCoeff π = 0) (h : Q.eval π = 0) :
    ∃ k, Q.coeff k ≠ 0 ∧ PowerSeries.constantCoeff (Q.coeff k) = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, k = Q.natTrailingDegree := ⟨_, rfl⟩
  refine ⟨k, ?_, ?_⟩
  · exact hk ▸ mt Polynomial.trailingCoeff_eq_zero.mp hQ
  obtain ⟨Q', hQ'⟩ : Polynomial.X ^ k ∣ Q :=
    Polynomial.X_pow_dvd_iff.mpr fun _ hd => Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (hk ▸ hd)
  have hcoeff : Q.coeff k = Q'.coeff 0 := by
    rw [hQ', Polynomial.coeff_X_pow_mul']
    simp
  have hEvalZero41 : Q'.eval π = 0 := by
    rw [hQ', Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hπ)
  have hcc : PowerSeries.constantCoeff (Q'.eval π) = 0 := by rw [hEvalZero41, map_zero]
  rw [← Polynomial.eval₂_hom, hConstCoeffZero, Polynomial.eval₂_at_zero] at hcc
  rw [hcoeff]
  exact hcc

variable {X b s r d : ℕ} {a : Fin d → ℚ}

theorem coeff_int_cast_mul (n : ℕ) (k : ℤ) (f : PowerSeries ℚ) :
    PowerSeries.coeff n (algebraMap ℤ (PowerSeries ℚ) k * f) = k * PowerSeries.coeff n f := by
  rw [show algebraMap ℤ (PowerSeries ℚ) k = PowerSeries.C (k : ℚ) by simp, PowerSeries.coeff_C_mul]

def joinedRays (S : SumProductState X b s r a) (e : Fin s → ℚ) (j : Fin s) : PowerSeries ℚ :=
  PowerSeries.mk fun n => if n = 0 then S.leftCoordinateMap j else if n = 1 then e j else 0

theorem constant_coeff_joined_rays (S : SumProductState X b s r a) (e : Fin s → ℚ) (j : Fin s) :
    PowerSeries.constantCoeff (joinedRays S e j) = S.leftCoordinateMap j := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, joinedRays, PowerSeries.coeff_mk]
  simp

theorem coeff_one_joined_rays (S : SumProductState X b s r a) (e : Fin s → ℚ) (j : Fin s) :
    PowerSeries.coeff 1 (joinedRays S e j) = e j := by
  simp [joinedRays, PowerSeries.coeff_mk]

def tripleForm (S : SumProductState X b s r a) (l : Fin d) : MvPolynomial (Fin s ⊕ Fin r) ℤ :=
  ∑ j, C (S.right l (.inl j) * S.scale) * MvPolynomial.X (.inl j) + ∑ i, C (S.right l (.inr i)) * MvPolynomial.X (.inr i)

theorem coeff_aeval_triple_form (S : SumProductState X b s r a) (z : Fin s ⊕ Fin r → PowerSeries ℚ) (l : Fin d) (n : ℕ) :
    PowerSeries.coeff n (aeval z (tripleForm S l)) =
      ∑ j, (S.right l (.inl j) * S.scale : ℚ) * PowerSeries.coeff n (z (.inl j)) +
        ∑ i, (S.right l (.inr i) : ℚ) * PowerSeries.coeff n (z (.inr i)) := by
  simp only [tripleForm, map_add, map_sum, map_mul, aeval_X, aeval_C]
  congr 1 <;> refine Finset.sum_congr rfl fun j _ => ?_
  · rw [← map_mul, coeff_int_cast_mul]
    push_cast
    ring
  · rw [coeff_int_cast_mul]

theorem sum_right_mul_left_eq_coordinate (S : SumProductState X b s r a) (l : Fin d) :
    ∑ m, (S.right l m : ℚ) * ∑ k, (S.left m k : ℚ) * a k = a l := by
  have h := congrFun (congrFun S.inv.2.1 l)
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hk : ∀ k, ∑ m, (S.right l m : ℚ) * ((S.left m k : ℚ) * a k) = (if l = k then 1 else 0) * a k := by
    intro k
    have hk := h k
    rw [Matrix.mul_apply, Matrix.one_apply] at hk
    have hq := congrArg (fun x : ℤ => (x : ℚ)) hk
    push_cast at hq
    rw [← hq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun m _ => by ring
  simp [hk]

theorem triple_form_bounds (S : SumProductState X b s r a) (hX : 2 ≤ X) (hsr : s + r = d) (hdb : d ≤ b) (l : Fin d) :
    (tripleForm S l).totalDegree ≤ 1 ∧ coeffNatAbsSum5 (tripleForm S l) ≤ X ^ (3 * b) := by
  have hX1 : 1 ≤ X := by omega
  have hDLeXPow : d ≤ X ^ b := hdb.trans ((Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hX b))
  have hLinearTermBounds : ∀ (k : ℤ) (v : Fin s ⊕ Fin r), (C k * MvPolynomial.X v : MvPolynomial (Fin s ⊕ Fin r) ℤ).totalDegree ≤ 1 ∧
      coeffNatAbsSum5 (C k * MvPolynomial.X v : MvPolynomial (Fin s ⊕ Fin r) ℤ) = k.natAbs := by
    intro k v
    refine ⟨(totalDegree_mul _ _).trans ?_, ?_⟩
    · rw [totalDegree_C, totalDegree_X]
    · rw [C_mul_X_eq_monomial, SmallPolynomialEstimates.coeff_l1_norm_monomial]
  constructor
  · refine (totalDegree_add _ _).trans (max_le ?_ ?_) <;>
      exact (totalDegree_finsetSum _ _).trans (Finset.sup_le fun _ _ => (hLinearTermBounds _ _).1)
  · have hpos : 1 ≤ X ^ b := Nat.one_le_pow _ _ (by omega)
    unfold tripleForm
    refine (SmallPolynomialEstimates.coeff_l1_norm_add_le _ _).trans ((add_le_add (SmallPolynomialEstimates.coeff_l1_norm_sum_le _ _)
      (SmallPolynomialEstimates.coeff_l1_norm_sum_le _ _)).trans ?_)
    refine (add_le_add (Finset.sum_le_sum fun j _ => (?_ : _ ≤ X ^ b * X ^ b))
      (Finset.sum_le_sum fun i _ => (?_ : _ ≤ X ^ b * X ^ b))).trans ?_
    · rw [(hLinearTermBounds _ _).2, Int.natAbs_mul]
      exact Nat.mul_le_mul (S.inv.2.2.2 l _) S.leadingBound.2
    · rw [(hLinearTermBounds _ _).2]
      exact (S.inv.2.2.2 l _).trans (Nat.le_mul_of_pos_right _ hpos)
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      calc s * (X ^ b * X ^ b) + r * (X ^ b * X ^ b) = d * (X ^ b * X ^ b) := by rw [← hsr, add_mul]
        _ ≤ X ^ b * (X ^ b * X ^ b) := Nat.mul_le_mul_right _ hDLeXPow
        _ = X ^ (3 * b) := by ring

def lift (S : SumProductState X b s r a) (c : ℕ) (ξ : MvPolynomial (Fin d) ℤ) : MvPolynomial (Fin s ⊕ Fin r) ℤ :=
  ∑ m ∈ ξ.support, C (ξ.coeff m * S.scale ^ (c - m.sum fun _ e => e)) * ∏ l ∈ m.support, tripleForm S l ^ m l

theorem aeval_lift_eq_scale_pow_mul (S : SumProductState X b s r a) {c : ℕ} {ξ : MvPolynomial (Fin d) ℤ} (hξ : ξ.totalDegree ≤ c)
    (z : Fin s ⊕ Fin r → PowerSeries ℚ) (γ : Fin d → PowerSeries ℚ)
    (hγ : ∀ l, aeval z (tripleForm S l) = S.scale * γ l) :
    aeval z (lift S c ξ) = (S.scale : PowerSeries ℚ) ^ c * aeval γ ξ := by
  rw [lift, aeval_def γ, eval₂_eq, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hIndexWeightEq : (m.sum fun _ e => e) ≤ c := (le_totalDegree hm).trans hξ
  have hScalePowMul : (S.scale : PowerSeries ℚ) ^ (c - m.sum fun _ e => e) *
      (S.scale : PowerSeries ℚ) ^ (∑ l ∈ m.support, m l) = (S.scale : PowerSeries ℚ) ^ c := by
    rw [← pow_add]
    exact congrArg _ (Nat.sub_add_cancel hIndexWeightEq)
  simp only [map_mul, map_prod, map_pow, map_intCast, hγ, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, eq_intCast]
  rw [← hScalePowMul]
  ring

theorem small_lift2 (S : SumProductState X b s r a) (hX : 2 ≤ X) (hsr : s + r = d) (hdb : d ≤ b) {c : ℕ}
    {ξ : MvPolynomial (Fin d) ℤ} (hξ : Small2 2 c ξ) : Small2 X (c + 4 * b * c + b) (lift S c ξ) := by
  have hX1 : 1 ≤ X := by omega
  have hIndexWeightEq : ∀ m ∈ ξ.support, ∑ l ∈ m.support, m l ≤ c := fun m hm => (le_totalDegree hm).trans hξ.1
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => (totalDegree_mul _ _).trans ?_)
    rw [totalDegree_C, zero_add]
    refine (totalDegree_finsetProd _ _).trans (le_trans ?_ (Nat.le_add_right_of_le (Nat.le_add_right _ _)))
    refine (Finset.sum_le_sum fun l _ => (totalDegree_pow _ _).trans
      (Nat.mul_le_mul_left _ (triple_form_bounds S hX hsr hdb l).1)).trans ?_
    simpa using hIndexWeightEq m hm
  · calc coeffNatAbsSum5 (lift S c ξ)
        ≤ ∑ m ∈ ξ.support, (ξ.coeff m).natAbs * (X ^ (b * c) * X ^ (3 * b * c)) := by
          refine (SmallPolynomialEstimates.coeff_l1_norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
          refine (SmallPolynomialEstimates.coeff_l1_norm_mul_le _ _).trans ?_
          rw [C_apply, SmallPolynomialEstimates.coeff_l1_norm_monomial, Int.natAbs_mul, Int.natAbs_pow, mul_assoc]
          refine Nat.mul_le_mul_left _ (Nat.mul_le_mul ?_ ?_)
          · calc S.scale.natAbs ^ (c - m.sum fun _ e => e) ≤ (X ^ b) ^ c :=
                  (Nat.pow_le_pow_left S.leadingBound.2 _).trans
                    (Nat.pow_le_pow_right (Nat.one_le_pow _ _ (by omega)) (Nat.sub_le _ _))
              _ = X ^ (b * c) := (pow_mul _ _ _).symm
          · refine (SmallPolynomialEstimates.coeff_l1_norm_prod_le _ _).trans ?_
            calc ∏ l ∈ m.support, coeffNatAbsSum5 (tripleForm S l ^ m l) ≤ ∏ l ∈ m.support, X ^ (3 * b * m l) :=
                  Finset.prod_le_prod fun l _ => (SmallPolynomialEstimates.coeff_l1_norm_pow_le _ _).trans
                    ((Nat.pow_le_pow_left (triple_form_bounds S hX hsr hdb l).2 _).trans (pow_mul _ _ _).symm.le)
              _ = X ^ (3 * b * ∑ l ∈ m.support, m l) := by
                  rw [Finset.prod_pow_eq_pow_sum, Finset.mul_sum]
              _ ≤ X ^ (3 * b * c) := Nat.pow_le_pow_right hX1 (Nat.mul_le_mul_left _ (hIndexWeightEq m hm))
      _ = coeffNatAbsSum5 ξ * (X ^ (b * c) * X ^ (3 * b * c)) := by rw [← Finset.sum_mul]; rfl
      _ ≤ X ^ c * (X ^ (b * c) * X ^ (3 * b * c)) :=
          Nat.mul_le_mul_right _ (hξ.2.trans (Nat.pow_le_pow_left hX c))
      _ ≤ X ^ (c + 4 * b * c + b) := by
          rw [← pow_add, ← pow_add]
          exact Nat.pow_le_pow_right hX1 (by nlinarith)

theorem small_mono7 {σ : Type} {Y b b' : ℕ} (hY : 1 ≤ Y) (h : b ≤ b') {P : MvPolynomial σ ℤ} (hP : Small2 Y b P) :
    Small2 Y b' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right hY h)⟩

theorem coeff_one_root_eq_sum_tangent (S : SumProductState X b s r a) (w : Fin s → Fin r → ℚ) (hTangent7 : IsImplicitDerivative S w) (e : Fin s → ℚ)
    (i : Fin r) {η : PowerSeries ℚ} (hη : (S.eqn i).eval₂ (aeval (joinedRays S e)).toRingHom η = 0)
    (hConstCoeff6 : PowerSeries.constantCoeff η = scaledDependentCoord S i) :
    PowerSeries.coeff 1 η = ∑ j, e j * w j i := by
  have h1 := congrArg (PowerSeries.coeff 1) hη
  rw [coeff_one_eval_two, map_zero, hConstCoeff6] at h1
  simp only [constant_coeff_joined_rays, coeff_one_aeval3, coeff_one_joined_rays] at h1
  obtain ⟨hD, hw⟩ := hTangent7 i
  set D := (S.eqn i).derivative.eval₂ (aeval S.leftCoordinateMap).toRingHom (scaledDependentCoord S i) with hDDef
  have hsum : (S.eqn i).sum (fun k P => (∑ j, aeval S.leftCoordinateMap (pderiv j P) * e j) * scaledDependentCoord S i ^ k) =
      -(D * ∑ j, e j * w j i) := by
    have hswap : (S.eqn i).sum (fun k P => (∑ j, aeval S.leftCoordinateMap (pderiv j P) * e j) * scaledDependentCoord S i ^ k) =
        ∑ j, e j * (S.eqn i).sum (fun k P => aeval S.leftCoordinateMap (pderiv j P) * scaledDependentCoord S i ^ k) := by
      simp only [Polynomial.sum_def, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [hswap, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by linear_combination e j * hw j
  rw [hsum] at h1
  have hDMulDiffZero : D * (PowerSeries.coeff 1 η - ∑ j, e j * w j i) = 0 := by linear_combination h1
  exact sub_eq_zero.mp ((mul_eq_zero.mp hDMulDiffZero).resolve_left hD)

end FormalTangentLiftDichotomyReduction

open FormalTangentLiftDichotomyReduction in
theorem tangent_relation : FormalTangentLiftDichotomyReduction := by
  intro hEvalZero41 hVal X b c s r d N a S w ξ hX hsr hdb hTangent7 hξ
  by_cases hrel : HasBoundedRelation X ((4 * (c + 1) * (b + 1)) ^ 16 ^ (d + 1)) S.leftCoordinateMap
  · exact Or.inl hrel
  refine Or.inr fun e => ?_
  have hX1 : 1 ≤ X := by omega
  have hlift : ∀ i, ∃ η : PowerSeries ℚ, (S.eqn i).eval₂ (aeval (joinedRays S e)).toRingHom η = 0 ∧
      PowerSeries.constantCoeff η = scaledDependentCoord S i := by
    intro i
    have hMapEqnConstant : ((S.eqn i).map (aeval (joinedRays S e)).toRingHom).map PowerSeries.constantCoeff =
        (S.eqn i).map (aeval S.leftCoordinateMap).toRingHom := by
      rw [Polynomial.map_map]
      congr 1
      exact MvPolynomial.ringHom_ext (fun k => by simp) (fun j => by simp [constant_coeff_joined_rays])
    obtain ⟨η, h0, hc⟩ := hEvalZero41 ℚ ((S.eqn i).map (aeval (joinedRays S e)).toRingHom) (scaledDependentCoord S i)
      (by rw [hMapEqnConstant, Polynomial.eval_map]; exact (S.entries2 i).2.2)
      (by rw [hMapEqnConstant, Polynomial.derivative_map, Polynomial.eval_map]; exact (hTangent7 i).1)
    exact ⟨η, by rwa [Polynomial.eval_map] at h0, hc⟩
  choose η hη hConstCoeff6 using hlift
  have hEtaLe : ∀ i, PowerSeries.coeff 1 (η i) = ∑ j, e j * w j i := fun i => coeff_one_root_eq_sum_tangent S w hTangent7 e i (hη i) (hConstCoeff6 i)
  set z : Fin s ⊕ Fin r → PowerSeries ℚ := Sum.elim (joinedRays S e) η with hz
  set γ : Fin d → PowerSeries ℚ := fun l => PowerSeries.C ((S.scale : ℚ)⁻¹) * aeval z (tripleForm S l) with hγ
  have hScaleRatNeZero : (S.scale : ℚ) ≠ 0 := Int.cast_ne_zero.mpr S.leadingBound.1
  have hScaleEqConst : (S.scale : PowerSeries ℚ) = PowerSeries.C (S.scale : ℚ) := by simp
  have hEvalEqScaleGamma : ∀ l, aeval z (tripleForm S l) = (S.scale : PowerSeries ℚ) * γ l := by
    intro l
    simp only [hγ, ← mul_assoc]
    rw [hScaleEqConst, ← map_mul, mul_inv_cancel₀ hScaleRatNeZero, map_one, one_mul]
  have hcoeff : ∀ n l, PowerSeries.coeff n (γ l) = (S.scale : ℚ)⁻¹ * PowerSeries.coeff n (aeval z (tripleForm S l)) :=
    fun n l => PowerSeries.coeff_C_mul _ _ _
  have hGammaCoeffZero : ∀ l, PowerSeries.coeff 0 (γ l) = a l := by
    intro l
    rw [hcoeff, coeff_aeval_triple_form]
    simp only [hz, Sum.elim_inl, Sum.elim_inr, PowerSeries.coeff_zero_eq_constantCoeff_apply, constant_coeff_joined_rays,
      hConstCoeff6, scaledDependentCoord, SumProductState.leftCoordinateMap]
    rw [← sum_right_mul_left_eq_coordinate S l, Fintype.sum_sum_type, mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun _ _ => ?_ <;> field_simp
  have hGammaCoeffOne : ∀ l, PowerSeries.coeff 1 (γ l) = ∑ j, e j * Matrix.of (tangentVector S w) j l := by
    intro l
    rw [hcoeff, coeff_aeval_triple_form]
    simp only [hz, Sum.elim_inl, Sum.elim_inr, coeff_one_joined_rays, hEtaLe, Matrix.of_apply, tangentVector]
    simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun _ _ => by field_simp
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by field_simp
  refine ⟨γ, fun l => ⟨hGammaCoeffZero l, hGammaCoeffOne l⟩, fun j hj => ?_⟩
  by_contra hNonzero
  have hG : ∀ i, (S.eqn i).Monic ∧ SmallUnivariate X (c + 4 * b * c + b) (S.eqn i) := fun i =>
    ⟨(S.entries2 i).1, (S.entries2 i).2.1.1.trans (by omega),
      fun k => small_mono7 hX1 (by omega) ((S.entries2 i).2.1.2 k)⟩
  obtain ⟨R, hRNonzero, hRs, hR⟩ := hVal X (c + 4 * b * c + b) s r S.eqn (lift S c (ξ j)) hX hG
    (small_lift2 S hX hsr hdb (hξ j))
  have hπ : aeval z (lift S c (ξ j)) = (S.scale : PowerSeries ℚ) ^ c * aeval γ (ξ j) :=
    aeval_lift_eq_scale_pow_mul S (hξ j).1 z γ hEvalEqScaleGamma
  have hScaleSeriesNeZero : (S.scale : PowerSeries ℚ) ≠ 0 := by
    rw [hScaleEqConst]
    exact fun h => hScaleRatNeZero (by simpa using congrArg PowerSeries.constantCoeff h)
  have hEvalLiftNeZero : aeval z (lift S c (ξ j)) ≠ 0 := by
    rw [hπ]
    exact mul_ne_zero (pow_ne_zero _ hScaleSeriesNeZero) hNonzero
  have hConstCoeffZero : PowerSeries.constantCoeff (aeval z (lift S c (ξ j))) = 0 := by
    have ha : (fun l => PowerSeries.constantCoeff (γ l)) = a :=
      funext fun l => by rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hGammaCoeffZero]
    rw [hπ, map_mul, constant_coeff_aeval, ha, hj, mul_zero]
  obtain ⟨k, hk, hCoeffSpec⟩ := exists_nonzero_coeff_with_zero_constant (R.map (aeval (joinedRays S e)).toRingHom)
    (hRNonzero.map _).ne_zero _ hEvalLiftNeZero hConstCoeffZero (by
      rw [Polynomial.eval_map]
      convert hR (PowerSeries ℚ) (joinedRays S e) η (by convert hη; exact Subsingleton.elim _ _) <;>
        exact Subsingleton.elim _ _)
  rw [Polynomial.coeff_map] at hk hCoeffSpec
  refine hrel ⟨R.coeff k, fun h0 => hk (by rw [h0, map_zero]), small_mono7 hX1 ?_ (hRs.2 k), ?_⟩
  · have hrd : r + 1 ≤ d + 1 := by omega
    have hbase : c + 4 * b * c + b + 2 ≤ 4 * (c + 1) * (b + 1) := by nlinarith
    exact (Nat.pow_le_pow_left hbase _).trans
      (Nat.pow_le_pow_right (by positivity) (Nat.pow_le_pow_right (by norm_num) hrd))
  · have hcc := constant_coeff_aeval (joinedRays S e) (R.coeff k)
    simp only [constant_coeff_joined_rays] at hcc
    rw [← hcc]
    exact hCoeffSpec

end ArithmeticCore.One
