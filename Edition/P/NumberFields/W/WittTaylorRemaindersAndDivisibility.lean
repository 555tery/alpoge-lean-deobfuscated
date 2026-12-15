/- Reading edition
Establishes a truncated root cofactor identity, bounds low-weight Taylor remainders, and
uses polynomial support to prove divisibility by products of distinct lifted variable
powers.
-/

import P.NumberFields.W.WittGraphMembershipCriteria
import P.Arithmetic.W.WittInverseAndStageFiltrationBounds
import P.Arithmetic.W.WittArithmeticAndGenericPairWeights

noncomputable section
namespace ArithmeticCore.NumberFields.CoordDual.MonicPolynomialData
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.NumberFields
open ArithmeticCore.SquarefreeHomogeneousForm.MonicPolynomialData (teichmuller_scaling)

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private theorem rootCofactor_coeff_zero_mem_weight (r m q : ℕ) (g₀ : WittVector p K)
    (θ : Fin q → WittVector p K)
    (v : Fin q) : (rootCofactor p K r m g₀ θ v).coeff 0 ∈ weightAtMost p (auxVarDepth r m) K 1 (q / p ^ m) := by
  have hu : ∀ l, (wittVariables p (auxVarDepth r m) K l).coeff 0 ∈ weightAtMost p (auxVarDepth r m) K 1 (1 / p ^ m) :=
      fun l => by
    simpa using ArithmeticCore.SquarefreeHomogeneousForm.MonicPolynomialData.WittArithmeticWeightBounds.witt_variable_coeff_mem_weight_at_most (ω := 1) m l rfl 0 (Nat.zero_le m)
  have hf : ∀ u ∈ Finset.univ.erase v, (wittVariables p (auxVarDepth r m) K Constraint.numeratorVar).coeff 0 -
      C ((θ u).coeff 0) * (wittVariables p (auxVarDepth r m) K Constraint.denominatorVar).coeff 0 ∈ weightAtMost p (auxVarDepth r m) K 1
          (1 / p ^ m) :=
    fun u _ => sub_mem (hu _)
      (by simpa using mul_mem_weightAtMost (ArithmeticCore.SquarefreeHomogeneousForm.MonicPolynomialData.WittArithmeticWeightBounds.C_mem_weight_at_most_zero2 ((θ u).coeff 0)) (hu _))
  have hProdBound := ArithmeticCore.SquarefreeHomogeneousForm.MonicPolynomialData.WittEvaluationWeightBound.prod_pow_mem_weight_at_most (Finset.univ.erase v) _
      (fun _ => 1) _ hf
  simp only [pow_one, Nat.cast_one, one_mul, Finset.sum_const, nsmul_eq_mul] at hProdBound
  rw [← WittVector.constantCoeff_apply]
  simp only [rootCofactor, map_mul, map_prod, map_sub, WittVector.constantCoeff_apply,
      WittVector.map_coeff]
  refine ArithmeticCore.SquarefreeHomogeneousForm.MonicPolynomialData.WittArithmeticWeightBounds.mem_weight_le_of_le ?_
    (mul_mem_weightAtMost (ArithmeticCore.SquarefreeHomogeneousForm.MonicPolynomialData.WittArithmeticWeightBounds.C_mem_weight_at_most_zero2 (g₀.coeff 0)) hProdBound)
  have hcard : ((Finset.univ.erase v).card : ℝ) ≤ q := by
    exact_mod_cast (Finset.card_erase_le).trans (by simp)
  have hPowPos15 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  rw [zero_add, ← div_eq_mul_one_div]
  exact div_le_div_of_nonneg_right hcard hPowPos15.le

theorem taylor_step_membership2 (hP : TruncatedRootCofactorIdentity) (hH : LowWeightTaylorRemainderBound) : TaylorStepMembership2 := by
  intro p _ K _ r m k q g₀ θ v ρ j₀ c' Y w P N₀ D Λ Γ hw hG hParam hN hNBound hΛ hΓ hx0 hx1 hFinal
  set y := rootCofactor p K r m g₀ θ v with hy
  set c := y.coeff 0 ^ (m + 1) with hc
  set x : CoordinateFamily p (Fin 2) (CoordPolynomial K (auxVarDepth r m)) :=
    ![WittVector.teichmuller p c * wittVariables p (auxVarDepth r m) K Constraint.denominatorVar,
      WittVector.map C (θ v) * (WittVector.teichmuller p c * wittVariables p (auxVarDepth r m) K Constraint.denominatorVar) +
          Y * w] with hx
  set e : CoordinateFamily p (Fin 2) (CoordPolynomial K (auxVarDepth r m)) :=
      ![0, WittVector.map C c' * evaluatedRelations p K r m ρ j₀ * w] with he
  have hEvalScale : c ^ N₀ * ev K _ (binaryWittVariables p K r m) P = ev K _ (x + e) P := by
    rw [← teichmuller_scaling p K (constantDepth 2 (m + 1)) _ (binaryWittVariables p K r m) c N₀ P hParam]
    refine congrArg (fun f => f P) (ev_eq_of_truncate_eq (K := K) (dep := constantDepth 2 (m + 1))
      (z := fun l => WittVector.teichmuller p c * binaryWittVariables p K r m l) (z' := x + e) ?_)
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · simp only [x, e, binaryWittVariables, Pi.add_apply, Matrix.cons_val_zero, add_zero]
    · have hs := hP p K r m q g₀ θ v w hw
      rw [hG, ← hy, ← hc] at hs
      simp only [x, e, binaryWittVariables, Pi.add_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [show constantDepth 2 (m + 1) 1 = m + 1 from rfl, hs]
      exact congrArg (WittVector.truncate (m + 1)) (by ring)
  have hPowBound8 : y.coeff 0 ^ (p ^ m * ((m + 1) * D)) = c ^ (p ^ m * D - N₀) * c ^ N₀ := by
    rw [← pow_add, Nat.sub_add_cancel hN, hc, ← pow_mul]
    ring_nf
  have hHApplied := hH p K r m k ρ j₀ c' P x w D Λ Γ
    (ArithmeticCore.SquarefreeHomogeneousForm.MonicPolynomialData.TaylorStepMembership2.weighted_homogeneous_mem_weightAtMost hParam hN) hNBound hΛ hΓ
    (by intro i; fin_cases i; exacts [hx0, hx1]) hFinal
  have hPowMem : c ^ (p ^ m * D - N₀) ∈ weightAtMost p (auxVarDepth r m) K 1 ((m + 1) * q * D) := by
    have h1 := pow_mem_weight_le (pow_mem_weight_le (rootCofactor_coeff_zero_mem_weight r m q g₀ θ v) (m + 1)) (p ^ m * D - N₀)
    refine ArithmeticCore.SquarefreeHomogeneousForm.MonicPolynomialData.WittArithmeticWeightBounds.mem_weight_le_of_le ?_ h1
    have hPowPos15 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
    have hE : ((p ^ m * D - N₀ : ℕ) : ℝ) ≤ (p : ℝ) ^ m * D := by exact_mod_cast Nat.sub_le _ _
    have hScaledLeD : ((p ^ m * D - N₀ : ℕ) : ℝ) / (p : ℝ) ^ m ≤ D := by
      rw [div_le_iff₀ hPowPos15]; linarith
    calc ((p ^ m * D - N₀ : ℕ) : ℝ) * ((m + 1 : ℕ) * (q / (p : ℝ) ^ m))
        = (m + 1) * q * (((p ^ m * D - N₀ : ℕ) : ℝ) / (p : ℝ) ^ m) := by push_cast; ring
      _ ≤ (m + 1) * q * D := mul_le_mul_of_nonneg_left hScaledLeD (by positivity)
  have hmul := ArithmeticCore.SquarefreeHomogeneousForm.MonicPolynomialData.TaylorStepMembership2.mul_mem_submodule_mul_weight_at_most4 hPowMem hHApplied
  have heq : ((Λ + Γ + (m + 1) * q) * D : ℝ) = (Λ + Γ) * D + (m + 1) * q * D := by ring
  rw [heq, hPowBound8, mul_assoc (c ^ (p ^ m * D - N₀)), hEvalScale, ← mul_sub]
  exact hmul

end ArithmeticCore.NumberFields.CoordDual.MonicPolynomialData

end

noncomputable section
namespace ArithmeticCore.NumberFields.CoordDual.MonicPolynomialData
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.HeightElimination ArithmeticCore.NumberFields

namespace TruncatedRootCofactorIdentity

theorem evalAuxiliaryBinaryForm_eq_linear_mul_cofactor (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m q : ℕ) (g₀ : WittVector p K)
    (θ : Fin q → WittVector p K) (v : Fin q) :
    evalAuxiliaryBinaryForm p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) =
      (wittVariables p (auxVarDepth r m) K Constraint.numeratorVar - WittVector.map C (θ v) * wittVariables p
          (auxVarDepth r m) K Constraint.denominatorVar) *
        rootCofactor p K r m g₀ θ v := by
  simp only [evalAuxiliaryBinaryForm, rootCofactor, eval₂_mul, eval₂_C, eval₂_prod, eval₂_sub, eval₂_X, binaryWittVariables,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v)]
  ring

end TruncatedRootCofactorIdentity

theorem cofactor_truncation_identity : TruncatedRootCofactorIdentity := by
  intro p _ K _ r m q g₀ θ v w h
  rw [TruncatedRootCofactorIdentity.evalAuxiliaryBinaryForm_eq_linear_mul_cofactor, mul_assoc, map_add, map_mul _ (_ - _), h, ← map_mul, ← map_add]
  generalize (WittVector.teichmuller p ((rootCofactor p K r m g₀ θ v).coeff 0 ^ (m + 1)) :
    WittVector p (CoordPolynomial K (auxVarDepth r m))) = t
  generalize wittVariables p (auxVarDepth r m) K Constraint.numeratorVar = b
  generalize wittVariables p (auxVarDepth r m) K Constraint.denominatorVar = a
  generalize WittVector.map C (θ v) = s
  exact congrArg _ (by ring)

end ArithmeticCore.NumberFields.CoordDual.MonicPolynomialData

end

noncomputable section
namespace ArithmeticCore.NumberFields.CoordDual.MonicPolynomialData
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.HeightElimination ArithmeticCore.NumberFields
open ArithmeticCore.SquarefreeHomogeneousForm.MonicPolynomialData (lowWeightTaylorSum)
open ArithmeticCore.SquarefreeHomogeneousForm.MonicPolynomialData.LowWeightTaylorRemainderBound (AuxVar3 auxVarWeight tailVarWeight genericRhoWitt genericTailWitt genericPair leftExponent
  genericPair_hasWittDegreeBound
  generic_pair_support_weight_bound indexWeight_leftExponent_eq mem_weight_le_of_le prod_mem_weightAtMost3 ev_mem_degreeSubmodule)

namespace LowWeightTaylorRemainderBound

section auxEvalHom
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}
  {ρ : Fin 5 → MvPolynomial (Constraint r) (WittVector p K)}
  {w : WittVector p (CoordPolynomial K (auxVarDepth r m))} {c' : WittVector p K} {j₀ : Fin 5}

variable (p K m) in
def auxEvalHom (r : ℕ) (ρ : Fin 5 → MvPolynomial (Constraint r) (WittVector p K))
    (w : WittVector p (CoordPolynomial K (auxVarDepth r m))) :
    MvPolynomial (AuxVar3 m) K →ₐ[K] CoordPolynomial K (auxVarDepth r m) :=
  aeval (Sum.elim (fun v => (evaluatedRelations p K r m ρ v.1.1).coeff v.1.2) fun j => w.coeff j)

theorem truncate_specialize_genericPair (l : Fin 2) :
    WittVector.truncate (m + 1)
        (CoordinateFamily.map (auxEvalHom p K m r ρ w : MvPolynomial (AuxVar3 m) K →+* CoordPolynomial K (auxVarDepth r m))
            (genericPair p K m c' j₀) l) =
      WittVector.truncate (m + 1)
        ((![0, WittVector.map C c' * evaluatedRelations p K r m ρ j₀ * w] :
            CoordinateFamily p (Fin 2) (CoordPolynomial K (auxVarDepth r m))) l) := by
  fin_cases l
  · simp [CoordinateFamily.map, genericPair]
  · show WittVector.truncate (m + 1) (WittVector.map _
        (WittVector.map C c' * genericRhoWitt p K m j₀ * genericTailWitt p K m)) =
      WittVector.truncate (m + 1) (WittVector.map C c' * evaluatedRelations p K r m ρ j₀ * w)
    rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_mul]
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_ <;> refine WittAuxiliary.truncate_eq_iff_coeff.2 fun j
        hj => ?_
    · simp [auxEvalHom]
    · simp only [genericRhoWitt, auxEvalHom, WittVector.map_coeff, WittVector.coeff_mk, Nat.lt_succ_of_le hj,
          ↓reduceDIte]
      exact (aeval_X _ _).trans rfl
    · simp [genericTailWitt, auxEvalHom, hj]

theorem ev_monomial_eq_auxEvalHom2 (I : WittMultiIndex (constantDepth 2 (m + 1))) :
    ev K (constantDepth 2 (m + 1)) (![0, WittVector.map C c' * evaluatedRelations p K r m ρ j₀ * w] :
        CoordinateFamily p (Fin 2) (CoordPolynomial K (auxVarDepth r m)))
        (monomial I 1) =
      auxEvalHom p K m r ρ w (ev K (constantDepth 2 (m + 1)) (genericPair p K m c' j₀) (monomial I 1)) := by
  rw [ev_map_eq, ev_eq_of_truncate_eq (fun l => (truncate_specialize_genericPair l).symm)]

theorem auxEvalHom_monomial2 (d : AuxVar3 m →₀ ℕ) :
    auxEvalHom p K m r ρ w (monomial d 1) =
      ev K (fun _ : Fin 5 => m + 1) (evaluatedRelations p K r m ρ) (monomial (leftExponent d) 1) *
        ∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j) := by
  rw [auxEvalHom, aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fintype.prod_sum_type, ev, aeval_monomial, map_one, one_mul,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp [leftExponent]

theorem prod_coeff_pow_mem_weight2 {Γ : ℝ} (hw : ∀ j ≤ m, w.coeff j ∈ weightAtMost p (auxVarDepth r m) K 1 (Γ * p ^ j / p ^ m))
    (d : AuxVar3 m →₀ ℕ) :
    ∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j) ∈
      weightAtMost p (auxVarDepth r m) K 1 (Γ * ((Finsupp.weight (tailVarWeight p m) d : ℝ) / (p : ℝ) ^ m)) := by
  refine mem_weight_le_of_le (le_of_eq ?_)
    (prod_mem_weightAtMost3 Finset.univ _ _ fun j _ => pow_mem_weight_le (hw j (Nat.lt_succ_iff.1 j.2)) (d (Sum.inr j)))
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type]
  simp [tailVarWeight, Finset.sum_div, Finset.mul_sum, mul_div_assoc]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

end auxEvalHom

section PrimeCharacteristic
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m k : ℕ}
  {ρ : Fin 5 → MvPolynomial (Constraint r) (WittVector p K)} {w : WittVector p (CoordPolynomial K (auxVarDepth r m))}
  {c' : WittVector p K}
  {j₀ : Fin 5}

theorem ev_monomial_mem_ideal_of_weight {d : AuxVar3 m →₀ ℕ} (h1 : 1 ≤ indexWeight p 1 (leftExponent d))
    (hk : indexWeight p 1 (leftExponent d) ≤ k) :
    ev K (fun _ : Fin 5 => m + 1) (evaluatedRelations p K r m ρ)
        (monomial (leftExponent d) 1) ∈ auxiliaryRelationSpace p K r m k ρ := by
  refine Submodule.mem_map_of_mem (Submodule.mem_inf.2 ⟨fun a ha => ?_, fun a ha => ?_⟩)
  · rw [Finset.mem_singleton.1 (support_monomial_subset ha)]; exact h1
  · rw [Finset.mem_singleton.1 (support_monomial_subset ha)]; exact hk

theorem ev_monomial_mem_relation_mul_weight2 {Λ Γ D' : ℝ} (hΛ : 0 ≤ Λ) (hΓ : 0 ≤ Γ)
    (hw : ∀ j ≤ m, w.coeff j ∈ weightAtMost p (auxVarDepth r m) K 1 (Γ * p ^ j / p ^ m))
    (I : WittMultiIndex (constantDepth 2 (m + 1)))
    (h1 : 1 ≤ indexWeight p 1 I) (hID : indexWeight p 1 I ≤ D') (hD' : D' ≤ k) {Q : CoordPolynomial K (auxVarDepth r m)}
    (hQ : Q ∈ weightAtMost p (auxVarDepth r m) K 1 (Λ * (D' - indexWeight p 1 I))) :
    Q * ev K (constantDepth 2 (m + 1))
        (![0, WittVector.map C c' * evaluatedRelations p K r m ρ j₀ * w] : CoordinateFamily p (Fin 2) (CoordPolynomial K (auxVarDepth r m)))
            (monomial I 1) ∈
      auxiliaryRelationSpace p K r m k ρ * weightAtMost p (auxVarDepth r m) K 1 ((Λ + Γ) * D') := by
  have hrel := genericPair_hasWittDegreeBound (K := K) (w := auxVarWeight p m) 1 0 (add_zero 1)
    (fun _ j _ => by rw [one_mul]; exact Nat.cast_pow p j)
        (fun _ _ => by rw [zero_mul]; exact Nat.cast_zero) c' j₀
  have hZeroOneAdd := genericPair_hasWittDegreeBound (K := K) (w := tailVarWeight p m) 0 1 (zero_add 1)
    (fun _ _ _ => by rw [zero_mul]; exact Nat.cast_zero)
        (fun j _ => by rw [one_mul]; exact Nat.cast_pow p j) c' j₀
  rw [ev_monomial_eq_auxEvalHom2, (ev K (constantDepth 2 (m + 1)) (genericPair p K m c' j₀) (monomial I 1)).as_sum, map_sum,
      Finset.mul_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  have hm : monomial d ((ev K (constantDepth 2 (m + 1)) (genericPair p K m c' j₀) (monomial I 1)).coeff d) =
      (ev K (constantDepth 2 (m + 1)) (genericPair p K m c' j₀) (monomial I 1)).coeff d • monomial d
          (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  have hIndexWeightEq : indexWeight p 1 (leftExponent d) = indexWeight p 1 I := by rw [indexWeight_leftExponent_eq, generic_pair_support_weight_bound hrel I hd]
  have hWeightBound := prod_coeff_pow_mem_weight2 hw d
  rw [generic_pair_support_weight_bound hZeroOneAdd I hd] at hWeightBound
  rw [hm, map_smul, auxEvalHom_monomial2, mul_smul_comm,
    show Q * (ev K (fun _ : Fin 5 => m + 1) (evaluatedRelations p K r m ρ) (monomial (leftExponent d) 1) *
        ∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j)) =
      ev K (fun _ : Fin 5 => m + 1) (evaluatedRelations p K r m ρ) (monomial (leftExponent d) 1) *
        ((∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j)) * Q) by ring]
  refine Submodule.smul_mem _ _ (Submodule.mul_mem_mul
      (ev_monomial_mem_ideal_of_weight (hIndexWeightEq ▸ h1) (hIndexWeightEq ▸ hID.trans hD'))
    (mem_weight_le_of_le ?_ (mul_mem_weightAtMost hWeightBound hQ)))
  nlinarith [indexWeight_nonneg (p := p) (ω := (1 : Fin 2 → ℝ)) (fun _ => zero_le_one) I]

end PrimeCharacteristic

end LowWeightTaylorRemainderBound

open LowWeightTaylorRemainderBound in
theorem low_weight_taylor_remainder_bound2 : LowWeightTaylorRemainderBound := by
  intro p _ K _ r m k ρ j₀ c' P x w D' Λ Γ hP hD' hΛ hΓ hx hw
  rw [ev_add_taylor x _ P (subset_refl _), lowWeightTaylorSum,
    ← Finset.sum_filter_add_sum_filter_not _ (fun I => indexWeight p 1 I < 1), add_sub_cancel_left]
  refine Submodule.sum_mem _ fun I hI => ?_
  have h1 : 1 ≤ indexWeight p 1 I := not_lt.1 (Finset.mem_filter.1 hI).2
  by_cases hID : indexWeight p 1 I ≤ D'
  · exact ev_monomial_mem_relation_mul_weight2 hΛ hΓ hw I h1 hID hD'
      (ev_mem_degreeSubmodule (fun _ => rfl) hΛ x (fun v => hx v.1.1 v.1.2 (Nat.lt_succ_iff.1 v.2)) (deriv_mem_weightedDegLe I hP))
  · have hDEqZero : D p K I P = 0 := by
      refine MvPolynomial.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun a ha => ?_)
      have h : indexWeight p 1 a ≤ D' - indexWeight p 1 I := deriv_mem_weightedDegLe I hP ha
      rw [not_le] at hID
      linarith [indexWeight_nonneg (p := p) (ω := (1 : Fin 2 → ℝ)) (fun _ => zero_le_one) a]
    rw [hDEqZero, map_zero, zero_mul]
    exact zero_mem _

end ArithmeticCore.NumberFields.CoordDual.MonicPolynomialData

end

noncomputable section
namespace ArithmeticCore.NumberFields.CoordDual.MonicPolynomialData
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.HeightElimination ArithmeticCore.NumberFields
open ArithmeticCore.SquarefreeHomogeneousForm (movingDerivativeSupportSpace)
open ArithmeticCore.SquarefreeHomogeneousForm.MonicPolynomialData (lowWeightTaylorSum frobeniusRootMatrix wittDegreeWeight)

theorem low_weight_taylor_divisibility (hF : MovingDerivativeDivisibility) : LowWeightTaylorDivisibility := by
  intro p _ K _ r m θ e g P y L U E' N hP hN hLU
  have key : ∀ I ∈ (wittAdditionPullback p (constantDepth 2 (m + 1)) K P).support.filter (fun I => indexWeight p 1 I < 1),
      ∃ R : CoordPolynomial K (auxVarDepth r m), ev K (constantDepth 2 (m + 1))
        ![L, WittVector.map C θ * L + wittVariables p (auxVarDepth r m) K y ^ e * U] (D p K I P) =
            liftedVariable p K r m y ^ N * R := by
    intro I hI
    have hlt := (Finset.mem_filter.1 hI).2
    have h0 : 0 ≤ indexWeight p 1 I := indexWeight_nonneg (p := p) (fun _ => zero_le_one) I
    refine hF p K r m θ e g P I y L U N hP ?_ hLU
    have : ((e : ℝ) + m + 1) * indexWeight p 1 I ≤ (e + m + 1) := by
      have : (0 : ℝ) ≤ e + m + 1 := by positivity
      nlinarith
    linarith
  choose R hR using key
  classical
  refine ⟨∑ I ∈ (wittAdditionPullback p (constantDepth 2 (m + 1)) K P).support.filter (fun I => indexWeight p 1 I < 1),
    (if hI : I ∈ (wittAdditionPullback p (constantDepth 2 (m + 1)) K P).support.filter
        (fun I => indexWeight p 1 I < 1) then R I hI else 0) *
      ev K (constantDepth 2 (m + 1)) E' (monomial I 1), ?_⟩
  rw [lowWeightTaylorSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I hI => ?_
  simp only [hI, ↓reduceDIte]
  rw [hR I hI, mul_assoc]

end ArithmeticCore.NumberFields.CoordDual.MonicPolynomialData

end

noncomputable section
namespace ArithmeticCore.NumberFields.CoordDual.MonicPolynomialData
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.HeightElimination ArithmeticCore.NumberFields
open ArithmeticCore.SquarefreeHomogeneousForm (wittShear movingDerivativeSupportSpace)

namespace MovingDerivativeDivisibility

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

theorem eval_moving_coordinates (θ : WittVector p K) (e : ℕ) (y : Constraint r)
    (L U : WittVector p (CoordPolynomial K (auxVarDepth r m)))
    (Q : CoordPolynomial K (constantDepth 2 (m + 1))) :
    ev K (constantDepth 3 (m + 1)) ![L, wittVariables p (auxVarDepth r m) K y, U]
        (ev K (constantDepth 2 (m + 1)) (wittShear p K m θ e) Q) =
      ev K (constantDepth 2 (m + 1)) ![L, WittVector.map C θ * L + wittVariables p (auxVarDepth r m) K y ^ e * U] Q := by
  set φ := ev K (constantDepth 3 (m + 1)) ![L, wittVariables p (auxVarDepth r m) K y, U]
  have h : ∀ l, WittVector.truncate (m + 1)
      (WittVector.map (φ : CoordPolynomial K (constantDepth 3 (m + 1)) →+* CoordPolynomial K (auxVarDepth r m))
      (wittVariables p (constantDepth 3 (m + 1)) K l)) = WittVector.truncate (m + 1)
          (![L, wittVariables p (auxVarDepth r m) K y, U] l) :=
    fun l => truncate_map_ev_genericWitt (dep := constantDepth 3 (m + 1)) _ l
  have hC : WittVector.map (φ : CoordPolynomial K (constantDepth 3 (m + 1)) →+* CoordPolynomial K (auxVarDepth r m)) (WittVector.map C θ) =
      WittVector.map C θ := by
    ext j
    simp [WittVector.map_coeff, φ, ev]
  rw [ev_map_eq]
  refine DFunLike.congr_fun (ev_eq_of_truncate_eq fun l => ?_) Q
  fin_cases l
  · simpa [wittShear, CoordinateFamily.map] using h 0
  · have h0 : WittVector.truncate (m + 1)
        (WittVector.map (φ : CoordPolynomial K (constantDepth 3 (m + 1)) →+* CoordPolynomial K (auxVarDepth r m))
        (wittVariables p (constantDepth 3 (m + 1)) K 0)) = WittVector.truncate (m + 1) L := h 0
    have h1 : WittVector.truncate (m + 1)
        (WittVector.map (φ : CoordPolynomial K (constantDepth 3 (m + 1)) →+* CoordPolynomial K (auxVarDepth r m))
        (wittVariables p (constantDepth 3 (m + 1)) K 1)) = WittVector.truncate (m + 1) (wittVariables p (auxVarDepth r m) K y) := h 1
    have h2 : WittVector.truncate (m + 1)
        (WittVector.map (φ : CoordPolynomial K (constantDepth 3 (m + 1)) →+* CoordPolynomial K (auxVarDepth r m))
        (wittVariables p (constantDepth 3 (m + 1)) K 2)) = WittVector.truncate (m + 1) U := h 2
    show WittVector.truncate (m + 1) (WittVector.map (φ : CoordPolynomial K (constantDepth 3 (m + 1)) →+* CoordPolynomial K (auxVarDepth r m))
        (WittVector.map C θ * wittVariables p (constantDepth 3 (m + 1)) K 0 +
          wittVariables p (constantDepth 3 (m + 1)) K 1 ^ e * wittVariables p (constantDepth 3 (m + 1)) K 2)) =
      WittVector.truncate (m + 1) (WittVector.map C θ * L + wittVariables p (auxVarDepth r m) K y ^ e * U)
    simp only [map_add, map_mul, map_pow, hC, h0, h1, h2]

theorem lifted_pow_dvd_eval_of_support_bound (y : Constraint r) (L U : WittVector p (CoordPolynomial K (auxVarDepth r m))) {N : ℕ} {s : ℝ}
    {Q : CoordPolynomial K (constantDepth 3 (m + 1))} (hQ : Q ∈ supportLowerBound p K m s) (hs : (N : ℝ) ≤ s) :
    liftedVariable p K r m y ^ N ∣ ev K (constantDepth 3 (m + 1)) ![L, wittVariables p (auxVarDepth r m) K y, U] Q := by
  have hb : liftedVariable p K r m y ^ N = (wittVariables p (auxVarDepth r m) K y).coeff 0 ^ (p ^ m * N) := by
    rw [liftedVariable, wittFrobeniusSubstitution, aeval_X, pow_mul]
    rfl
  rw [hb, ← Q.support_sum_monomial_coeff, map_sum]
  refine Finset.dvd_sum fun a ha => ?_
  have hN : p ^ m * N ≤ a (parameterCoord m) := by
    have h : s ≤ (a (parameterCoord m) : ℝ) / (p : ℝ) ^ m := (mem_restrictSupport_iff K).1 hQ ha
    have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
    have h' : (N : ℝ) * (p : ℝ) ^ m ≤ a (parameterCoord m) := (le_div_iff₀ hp).1 (hs.trans h)
    rw [mul_comm]
    exact_mod_cast h'
  rw [ev, aeval_monomial]
  refine Dvd.dvd.mul_left ((pow_dvd_pow _ hN).trans ?_) _
  by_cases h0 : a (parameterCoord m) = 0
  · simp [h0]
  · exact Finset.dvd_prod_of_mem (fun v =>
        ((![L, wittVariables p (auxVarDepth r m) K y, U] v.1.1).coeff v.1.2) ^ a v)
      (Finsupp.mem_support_iff.2 h0)

end MovingDerivativeDivisibility

theorem moving_derivative_divisibility : MovingDerivativeDivisibility := by
  intro p _ K _ r m θ e g P I y L U N hP hN _
  have hQ : ev K _ (wittShear p K m θ e) (D p K I P) ∈ supportLowerBound p K m (g - (e + m + 1) * indexWeight p 1 I) :=
    (Submodule.mem_iInf _).1 hP I
  obtain ⟨R, hR⟩ := MovingDerivativeDivisibility.lifted_pow_dvd_eval_of_support_bound y L U hQ hN
  exact ⟨R, by rw [← MovingDerivativeDivisibility.eval_moving_coordinates, hR]⟩

end ArithmeticCore.NumberFields.CoordDual.MonicPolynomialData

end

noncomputable section
namespace ArithmeticCore.NumberFields.CoordDual.MonicPolynomialData
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.HeightElimination ArithmeticCore.NumberFields

namespace DistinctPowerProductDivisibility

theorem monomial_one_dvd_iff_le_support {σ K : Type} [Field K] (s : σ →₀ ℕ) (Q : MvPolynomial σ K) :
    monomial s (1 : K) ∣ Q ↔ ∀ a ∈ Q.support, s ≤ a := by
  rw [← Ideal.mem_span_singleton, ← Set.image_singleton (f := fun s => monomial s (1 : K)),
    mem_ideal_span_monomial_image_iff_dvd]
  refine forall₂_congr fun a ha => ?_
  simp only [Set.mem_singleton_iff, exists_eq_left, monomial_dvd_monomial, one_dvd, and_true]
  exact or_iff_right (mem_support_iff.1 ha)

def zeroCoordIndex7 (r m : ℕ) (y : Constraint r) : CoordIndex (auxVarDepth r m) := ⟨(y, 0), Nat.succ_pos m⟩

theorem liftedVariable_eq_X_pow (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (y : Constraint r) :
    liftedVariable p K r m y = X (zeroCoordIndex7 r m y) ^ p ^ m := by
  simp only [liftedVariable, wittFrobeniusSubstitution, aeval_X, wittVariables, WittVector.coeff_mk, zeroCoordIndex7, auxVarDepth, Nat.add_sub_cancel,
    Nat.succ_pos, ↓reduceDIte]

end DistinctPowerProductDivisibility

open DistinctPowerProductDivisibility in
theorem distinct_power_product_divisibility : DistinctPowerProductDivisibility := by
  intro p _ K _ r m n y N Q hy hQ
  have hIndexInjective : Function.Injective fun j => zeroCoordIndex7 r m (y j) := fun i j h =>
    hy (congrArg (fun v : CoordIndex (auxVarDepth r m) => v.1.1) h)
  have hPowBound8 : ∀ j, liftedVariable p K r m (y j) ^ N j =
      monomial (Finsupp.single (zeroCoordIndex7 r m (y j)) (p ^ m * N j)) 1 := by
    intro j
    rw [liftedVariable_eq_X_pow, ← pow_mul, X_pow_eq_monomial]
  have hProdBound : (∏ j, liftedVariable p K r m (y j) ^ N j) =
      monomial (∑ j, Finsupp.single (zeroCoordIndex7 r m (y j)) (p ^ m * N j)) 1 := by
    simp only [hPowBound8, monomial_sum_one]
  rw [← dvd_iff_exists_eq_mul_right, hProdBound, monomial_one_dvd_iff_le_support]
  intro a ha u
  rw [Finsupp.finsetSum_apply]
  by_cases hu : ∃ j, zeroCoordIndex7 r m (y j) = u
  · obtain ⟨j, rfl⟩ := hu
    rw [Finset.sum_eq_single j (fun i _ hij => Finsupp.single_eq_of_ne (fun h => hij (hIndexInjective h.symm)))
      (fun h => absurd (Finset.mem_univ j) h), Finsupp.single_eq_same]
    have hj := hQ j
    rw [← dvd_iff_exists_eq_mul_right, hPowBound8, monomial_one_dvd_iff_le_support] at hj
    simpa using hj a ha (zeroCoordIndex7 r m (y j))
  · simp only [not_exists] at hu
    rw [Finset.sum_eq_zero fun i _ => Finsupp.single_eq_of_ne (Ne.symm (hu i))]
    exact Nat.zero_le _

end ArithmeticCore.NumberFields.CoordDual.MonicPolynomialData

end
