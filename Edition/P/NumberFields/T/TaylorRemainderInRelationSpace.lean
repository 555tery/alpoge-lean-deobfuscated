/- Reading edition
Factors evaluated auxiliary monomials into relation and coefficient contributions to place
the Taylor remainder in the auxiliary relation space multiplied by a bounded weight space.
-/

import P.NumberFields.L.LocalWittApproximationConditions
import P.Arithmetic.G.GenericWittPairWeightBounds

noncomputable section
namespace ArithmeticCore.NumberFields.CoordDual.MonicPolynomialData
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.HeightElimination ArithmeticCore.NumberFields
open ArithmeticCore.Gadget.MonicPolynomialData (lowWeightTaylorSum)
open ArithmeticCore.Gadget.MonicPolynomialData.LowWeightTaylorRemainderBound (AuxVar3 auxVarWeight tailVarWeight genericRhoWitt genericTailWitt genericPair leftExponent genericPair_hasWittDegreeBound
  generic_pair_support_weight_bound indexWeight_leftExponent_eq mem_weight_le_of_le prod_mem_weightAtMost3 ev_mem_degreeSubmodule)

namespace LowWeightTaylorRemainderBound

section auxEvalHom
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ} {ρ : Fin 5 → MvPolynomial (Constraint r) (WittVector p K)}
  {w : WittVector p (CoordPolynomial K (auxVarDepth r m))} {c' : WittVector p K} {j₀ : Fin 5}

variable (p K m) in
def auxEvalHom (r : ℕ) (ρ : Fin 5 → MvPolynomial (Constraint r) (WittVector p K)) (w : WittVector p (CoordPolynomial K (auxVarDepth r m))) :
    MvPolynomial (AuxVar3 m) K →ₐ[K] CoordPolynomial K (auxVarDepth r m) :=
  aeval (Sum.elim (fun v => (evaluatedRelations p K r m ρ v.1.1).coeff v.1.2) fun j => w.coeff j)

theorem truncate_specialize_genericPair (l : Fin 2) :
    WittVector.truncate (m + 1)
        (CoordinateFamily.map (auxEvalHom p K m r ρ w : MvPolynomial (AuxVar3 m) K →+* CoordPolynomial K (auxVarDepth r m)) (genericPair p K m c' j₀) l) =
      WittVector.truncate (m + 1)
        ((![0, WittVector.map C c' * evaluatedRelations p K r m ρ j₀ * w] : CoordinateFamily p (Fin 2) (CoordPolynomial K (auxVarDepth r m))) l) := by
  fin_cases l
  · simp [CoordinateFamily.map, genericPair]
  · show WittVector.truncate (m + 1) (WittVector.map _ (WittVector.map C c' * genericRhoWitt p K m j₀ * genericTailWitt p K m)) =
      WittVector.truncate (m + 1) (WittVector.map C c' * evaluatedRelations p K r m ρ j₀ * w)
    rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_mul]
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_ <;> refine WittAuxiliary.truncate_eq_iff_coeff.2 fun j hj => ?_
    · simp [auxEvalHom]
    · simp only [genericRhoWitt, auxEvalHom, WittVector.map_coeff, WittVector.coeff_mk, Nat.lt_succ_of_le hj, ↓reduceDIte]
      exact (aeval_X _ _).trans rfl
    · simp [genericTailWitt, auxEvalHom, hj]

theorem ev_monomial_eq_auxEvalHom (I : WittMultiIndex (constantDepth 2 (m + 1))) :
    ev K (constantDepth 2 (m + 1)) (![0, WittVector.map C c' * evaluatedRelations p K r m ρ j₀ * w] : CoordinateFamily p (Fin 2) (CoordPolynomial K (auxVarDepth r m)))
        (monomial I 1) =
      auxEvalHom p K m r ρ w (ev K (constantDepth 2 (m + 1)) (genericPair p K m c' j₀) (monomial I 1)) := by
  rw [ev_map_eq, ev_eq_of_truncate_eq (fun l => (truncate_specialize_genericPair l).symm)]

theorem auxEvalHom_monomial (d : AuxVar3 m →₀ ℕ) :
    auxEvalHom p K m r ρ w (monomial d 1) =
      ev K (fun _ : Fin 5 => m + 1) (evaluatedRelations p K r m ρ) (monomial (leftExponent d) 1) *
        ∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j) := by
  rw [auxEvalHom, aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fintype.prod_sum_type, ev, aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp [leftExponent]

theorem prod_coeff_pow_mem_weight {Γ : ℝ} (hw : ∀ j ≤ m, w.coeff j ∈ weightAtMost p (auxVarDepth r m) K 1 (Γ * p ^ j / p ^ m))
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
  {ρ : Fin 5 → MvPolynomial (Constraint r) (WittVector p K)} {w : WittVector p (CoordPolynomial K (auxVarDepth r m))} {c' : WittVector p K}
  {j₀ : Fin 5}

theorem ev_monomial_mem_ideal_of_weight {d : AuxVar3 m →₀ ℕ} (h1 : 1 ≤ indexWeight p 1 (leftExponent d)) (hk : indexWeight p 1 (leftExponent d) ≤ k) :
    ev K (fun _ : Fin 5 => m + 1) (evaluatedRelations p K r m ρ) (monomial (leftExponent d) 1) ∈ relationSubmodule2 p K r m k ρ := by
  refine Submodule.mem_map_of_mem (Submodule.mem_inf.2 ⟨fun a ha => ?_, fun a ha => ?_⟩)
  · rw [Finset.mem_singleton.1 (support_monomial_subset ha)]; exact h1
  · rw [Finset.mem_singleton.1 (support_monomial_subset ha)]; exact hk

theorem ev_monomial_mem_relation_mul_weight {Λ Γ D' : ℝ} (hΛ : 0 ≤ Λ) (hΓ : 0 ≤ Γ)
    (hw : ∀ j ≤ m, w.coeff j ∈ weightAtMost p (auxVarDepth r m) K 1 (Γ * p ^ j / p ^ m)) (I : WittMultiIndex (constantDepth 2 (m + 1)))
    (h1 : 1 ≤ indexWeight p 1 I) (hID : indexWeight p 1 I ≤ D') (hD' : D' ≤ k) {Q : CoordPolynomial K (auxVarDepth r m)}
    (hQ : Q ∈ weightAtMost p (auxVarDepth r m) K 1 (Λ * (D' - indexWeight p 1 I))) :
    Q * ev K (constantDepth 2 (m + 1))
        (![0, WittVector.map C c' * evaluatedRelations p K r m ρ j₀ * w] : CoordinateFamily p (Fin 2) (CoordPolynomial K (auxVarDepth r m))) (monomial I 1) ∈
      relationSubmodule2 p K r m k ρ * weightAtMost p (auxVarDepth r m) K 1 ((Λ + Γ) * D') := by
  have hrel := genericPair_hasWittDegreeBound (K := K) (w := auxVarWeight p m) 1 0 (add_zero 1)
    (fun _ j _ => by rw [one_mul]; exact Nat.cast_pow p j) (fun _ _ => by rw [zero_mul]; exact Nat.cast_zero) c' j₀
  have hZeroOneAdd := genericPair_hasWittDegreeBound (K := K) (w := tailVarWeight p m) 0 1 (zero_add 1)
    (fun _ _ _ => by rw [zero_mul]; exact Nat.cast_zero) (fun j _ => by rw [one_mul]; exact Nat.cast_pow p j) c' j₀
  rw [ev_monomial_eq_auxEvalHom, (ev K (constantDepth 2 (m + 1)) (genericPair p K m c' j₀) (monomial I 1)).as_sum, map_sum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  have hm : monomial d ((ev K (constantDepth 2 (m + 1)) (genericPair p K m c' j₀) (monomial I 1)).coeff d) =
      (ev K (constantDepth 2 (m + 1)) (genericPair p K m c' j₀) (monomial I 1)).coeff d • monomial d (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  have hIndexWeightEq : indexWeight p 1 (leftExponent d) = indexWeight p 1 I := by rw [indexWeight_leftExponent_eq, generic_pair_support_weight_bound hrel I hd]
  have hWeightBound := prod_coeff_pow_mem_weight hw d
  rw [generic_pair_support_weight_bound hZeroOneAdd I hd] at hWeightBound
  rw [hm, map_smul, auxEvalHom_monomial, mul_smul_comm,
    show Q * (ev K (fun _ : Fin 5 => m + 1) (evaluatedRelations p K r m ρ) (monomial (leftExponent d) 1) *
        ∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j)) =
      ev K (fun _ : Fin 5 => m + 1) (evaluatedRelations p K r m ρ) (monomial (leftExponent d) 1) *
        ((∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j)) * Q) by ring]
  refine Submodule.smul_mem _ _ (Submodule.mul_mem_mul (ev_monomial_mem_ideal_of_weight (hIndexWeightEq ▸ h1) (hIndexWeightEq ▸ hID.trans hD'))
    (mem_weight_le_of_le ?_ (mul_mem_weightAtMost hWeightBound hQ)))
  nlinarith [indexWeight_nonneg (p := p) (ω := (1 : Fin 2 → ℝ)) (fun _ => zero_le_one) I]

end PrimeCharacteristic

end LowWeightTaylorRemainderBound

open LowWeightTaylorRemainderBound in
theorem low_weight_taylor_remainder_bound : LowWeightTaylorRemainderBound := by
  intro p _ K _ r m k ρ j₀ c' P x w D' Λ Γ hP hD' hΛ hΓ hx hw
  rw [ev_add_taylor x _ P (subset_refl _), lowWeightTaylorSum,
    ← Finset.sum_filter_add_sum_filter_not _ (fun I => indexWeight p 1 I < 1), add_sub_cancel_left]
  refine Submodule.sum_mem _ fun I hI => ?_
  have h1 : 1 ≤ indexWeight p 1 I := not_lt.1 (Finset.mem_filter.1 hI).2
  by_cases hID : indexWeight p 1 I ≤ D'
  · exact ev_monomial_mem_relation_mul_weight hΛ hΓ hw I h1 hID hD'
      (ev_mem_degreeSubmodule (fun _ => rfl) hΛ x (fun v => hx v.1.1 v.1.2 (Nat.lt_succ_iff.1 v.2)) (deriv_mem_weightedDegLe I hP))
  · have hDEqZero : D p K I P = 0 := by
      refine MvPolynomial.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun a ha => ?_)
      have h : indexWeight p 1 a ≤ D' - indexWeight p 1 I := deriv_mem_weightedDegLe I hP ha
      rw [not_le] at hID
      linarith [indexWeight_nonneg (p := p) (ω := (1 : Fin 2 → ℝ)) (fun _ => zero_le_one) a]
    rw [hDEqZero, map_zero, zero_mul]
    exact zero_mem _

end ArithmeticCore.NumberFields.CoordDual.MonicPolynomialData
