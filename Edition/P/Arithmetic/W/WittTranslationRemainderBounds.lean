/- Reading edition
Factors monomial evaluations into relation and coefficient terms to bound the remainder
from translating a Witt pair by a multiple of a relation symbol.
-/

import P.Arithmetic.F.FrobeniusLiftDivisibility
import P.Arithmetic.G.GenericWittPairWeightBounds

noncomputable section
namespace ArithmeticCore.Flat.One
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField HeightElimination ArithmeticCore.NumberFields
open ArithmeticCore.Gadget
open ArithmeticCore.Gadget.MonicPolynomialData (lowWeightTaylorSum)
open ArithmeticCore.Gadget.MonicPolynomialData.LowWeightTaylorRemainderBound (AuxVar3 auxVarWeight tailVarWeight genericRhoWitt genericTailWitt genericPair leftExponent genericPair_hasWittDegreeBound
  generic_pair_support_weight_bound indexWeight_leftExponent_eq mem_weight_le_of_le prod_mem_weightAtMost3 ev_mem_degreeSubmodule)
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

namespace RootConstraintExpansion

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ : Type} {m k : ℕ} {y w : WittVector p (CoordPolynomial K (constDepthSucc ι m))}

private def evalWittCoeffPair (y w : WittVector p (CoordPolynomial K (constDepthSucc ι m))) : MvPolynomial (AuxVar3 m) K →ₐ[K] CoordPolynomial K (constDepthSucc ι m) :=
  aeval (Sum.elim (fun v => y.coeff v.1.2) fun j => w.coeff j)

private theorem ev_zero_mul_eq_specialize_generic (I : WittMultiIndex (constantDepth 2 (m + 1))) :
    ev K (constantDepth 2 (m + 1)) (![0, y * w] : CoordinateFamily p (Fin 2) (CoordPolynomial K (constDepthSucc ι m))) (monomial I 1) =
      evalWittCoeffPair y w (ev K (constantDepth 2 (m + 1)) (genericPair p K m 1 0) (monomial I 1)) := by
  rw [ev_map_eq]
  refine DFunLike.congr_fun (ev_eq_of_truncate_eq fun l => ?_) _
  fin_cases l
  · simp [CoordinateFamily.map, genericPair]
  · show WittVector.truncate (m + 1) (y * w) =
      WittVector.truncate (m + 1) (WittVector.map _ (WittVector.map C 1 * genericRhoWitt p K m 0 * genericTailWitt p K m))
    rw [map_one, one_mul, map_mul, map_mul, map_mul]
    refine congrArg₂ (· * ·) ?_ ?_ <;> refine (WittAuxiliary.truncate_eq_iff_coeff.2 fun j hj => ?_).symm
    · simp only [genericRhoWitt, evalWittCoeffPair, WittVector.map_coeff, WittVector.coeff_mk, Nat.lt_succ_of_le hj, ↓reduceDIte]
      exact (aeval_X _ _).trans rfl
    · simp [genericTailWitt, evalWittCoeffPair, hj]

private theorem specialize_monomial_eq_mul_prod (d : AuxVar3 m →₀ ℕ) :
    evalWittCoeffPair y w (monomial d 1) = ev K (fun _ : Fin 5 => m + 1) (fun _ => y) (monomial (leftExponent d) 1) *
      ∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j) := by
  rw [evalWittCoeffPair, aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fintype.prod_sum_type, ev, aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp [leftExponent]

private theorem coeff_prod_mem_weight_bound {Γ : ℝ} (hw : ∀ j ≤ m, w.coeff j ∈ weightAtMost p (constDepthSucc ι m) K 1 (Γ * p ^ j / p ^ m))
    (d : AuxVar3 m →₀ ℕ) :
    ∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j) ∈
      weightAtMost p (constDepthSucc ι m) K 1 (Γ * ((Finsupp.weight (tailVarWeight p m) d : ℝ) / (p : ℝ) ^ m)) := by
  refine mem_weight_le_of_le (le_of_eq ?_)
    (prod_mem_weightAtMost3 Finset.univ _ _ fun j _ => pow_mem_weight_le (hw j (Nat.lt_succ_iff.1 j.2)) (d (Sum.inr j)))
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type]
  simp [tailVarWeight, Finset.sum_div, Finset.mul_sum, mul_div_assoc]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private theorem ev_const_monomial_mem_relation_space (ρ : CoordinateFamily p κ (CoordPolynomial K (constDepthSucc ι m))) (i₀ : κ) {a : WittMultiIndex fun _ : Fin 5 => m + 1}
    (h1 : 1 ≤ indexWeight p 1 a) (hk : indexWeight p 1 a ≤ k) :
    ev K (fun _ : Fin 5 => m + 1) (fun _ => ρ i₀) (monomial a 1) ∈ relationSpace p K (m + 1) k ρ := by
  let f : CoordIndex (fun _ : Fin 5 => m + 1) → CoordIndex fun _ : κ => m + 1 := fun v => ⟨(i₀, v.1.2), v.2⟩
  have hIndexWeightEq : indexWeight p 1 (a.mapDomain f) = indexWeight p 1 a := by
    rw [indexWeight, indexWeight, Finsupp.weight_apply, Finsupp.weight_apply]
    exact Finsupp.sum_mapDomain_index (h := fun v c => c • ((1 : κ → ℝ) v.1.1 * coordWeight p v)) (fun _ => zero_smul _ _)
      fun _ _ _ => add_smul _ _ _
  refine ⟨monomial (a.mapDomain f) 1, Submodule.mem_inf.2 ⟨fun b hb => ?_, fun b hb => ?_⟩, ?_⟩
  · rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
    exact h1.trans hIndexWeightEq.ge
  · rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
    exact hIndexWeightEq.le.trans hk
  · rw [AlgHom.toLinearMap_apply, ← rename_monomial, ev, ev, aeval_rename]
    rfl

private theorem ev_monomial_mul_mem_relation_space_mul (ρ : CoordinateFamily p κ (CoordPolynomial K (constDepthSucc ι m))) (i₀ : κ) {Λ Γ D' : ℝ} (hΛ : 0 ≤ Λ) (hΓ : 0 ≤ Γ)
    (hw : ∀ j ≤ m, w.coeff j ∈ weightAtMost p (constDepthSucc ι m) K 1 (Γ * p ^ j / p ^ m)) (I : WittMultiIndex (constantDepth 2 (m + 1)))
    (h1 : 1 ≤ indexWeight p 1 I) (hID : indexWeight p 1 I ≤ D') (hD' : D' ≤ k) {Q : CoordPolynomial K (constDepthSucc ι m)}
    (hQ : Q ∈ weightAtMost p (constDepthSucc ι m) K 1 (Λ * (D' - indexWeight p 1 I))) :
    Q * ev K (constantDepth 2 (m + 1)) (![0, ρ i₀ * w] : CoordinateFamily p (Fin 2) (CoordPolynomial K (constDepthSucc ι m))) (monomial I 1) ∈
      relationSpace p K (m + 1) k ρ * weightAtMost p (constDepthSucc ι m) K 1 ((Λ + Γ) * D') := by
  have hrel := genericPair_hasWittDegreeBound (K := K) (w := auxVarWeight p m) 1 0 (add_zero 1)
    (fun _ j _ => by rw [one_mul]; exact Nat.cast_pow p j) (fun _ _ => by rw [zero_mul]; exact Nat.cast_zero)
    (1 : WittVector p K) 0
  have hZeroOneAdd := genericPair_hasWittDegreeBound (K := K) (w := tailVarWeight p m) 0 1 (zero_add 1)
    (fun _ _ _ => by rw [zero_mul]; exact Nat.cast_zero) (fun j _ => by rw [one_mul]; exact Nat.cast_pow p j)
    (1 : WittVector p K) 0
  rw [ev_zero_mul_eq_specialize_generic, (ev K (constantDepth 2 (m + 1)) (genericPair p K m 1 0) (monomial I 1)).as_sum, map_sum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  have hm : monomial d ((ev K (constantDepth 2 (m + 1)) (genericPair p K m 1 0) (monomial I 1)).coeff d) =
      (ev K (constantDepth 2 (m + 1)) (genericPair p K m 1 0) (monomial I 1)).coeff d • monomial d (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  have hIndexWeightEq : indexWeight p 1 (leftExponent d) = indexWeight p 1 I := by rw [indexWeight_leftExponent_eq, generic_pair_support_weight_bound hrel I hd]
  have hWeightBound := coeff_prod_mem_weight_bound hw d
  rw [generic_pair_support_weight_bound hZeroOneAdd I hd] at hWeightBound
  rw [hm, map_smul, specialize_monomial_eq_mul_prod, mul_smul_comm, mul_comm Q, mul_assoc]
  refine Submodule.smul_mem _ _ (Submodule.mul_mem_mul
    (ev_const_monomial_mem_relation_space ρ i₀ (hIndexWeightEq ▸ h1) (hIndexWeightEq ▸ hID.trans hD')) (mem_weight_le_of_le ?_ (mul_mem_weightAtMost hWeightBound hQ)))
  nlinarith [indexWeight_nonneg (p := p) (ω := (1 : Fin 2 → ℝ)) (fun _ => zero_le_one) I]

end

theorem translation_remainder_mem_relation_mul {p : ℕ} [Fact p.Prime] {ι κ : Type} {m k : ℕ} (ρ : κ → MvPolynomial ι ℤ) (i₀ : κ)
    (P : CoordPolynomial (PrimeFieldClosure p) (constantDepth 2 (m + 1))) (x : CoordinateFamily p (Fin 2) (CombinationSystem p (m + 1) ι)) (w : WittVector p (CombinationSystem p (m + 1) ι))
    (D' Λ Γ : ℝ) (hP : P ∈ weightAtMost p _ (PrimeFieldClosure p) 1 D') (hD' : D' ≤ k) (hΛ : 0 ≤ Λ) (hΓ : 0 ≤ Γ)
    (hx : ∀ i, ∀ j ≤ m, (x i).coeff j ∈ weightAtMost p (constDepthSucc ι m) (PrimeFieldClosure p) 1 (Λ * p ^ j / p ^ m))
    (hw : ∀ j ≤ m, w.coeff j ∈ weightAtMost p (constDepthSucc ι m) (PrimeFieldClosure p) 1 (Γ * p ^ j / p ^ m)) :
    ev (PrimeFieldClosure p) _ (x + ![0, Flat.symbol p (m + 1) (ρ i₀) * w]) P -
        lowWeightTaylorSum p (PrimeFieldClosure p) m P x ![0, Flat.symbol p (m + 1) (ρ i₀) * w] ∈
      relationSpace p (PrimeFieldClosure p) (m + 1) k (fun i => Flat.symbol p (m + 1) (ρ i)) * weightAtMost p (constDepthSucc ι m) (PrimeFieldClosure p) 1 ((Λ + Γ) * D') := by
  rw [ev_add_taylor x _ P (subset_refl _), lowWeightTaylorSum,
    ← Finset.sum_filter_add_sum_filter_not _ (fun I => indexWeight p 1 I < 1), add_sub_cancel_left]
  refine Submodule.sum_mem _ fun I hI => ?_
  have h1 : 1 ≤ indexWeight p 1 I := not_lt.1 (Finset.mem_filter.1 hI).2
  by_cases hID : indexWeight p 1 I ≤ D'
  · exact ev_monomial_mul_mem_relation_space_mul (fun i => Flat.symbol p (m + 1) (ρ i)) i₀ hΛ hΓ hw I h1 hID hD'
      (ev_mem_degreeSubmodule (fun _ => rfl) hΛ x (fun v => hx v.1.1 v.1.2 (Nat.lt_succ_iff.1 v.2)) (deriv_mem_weightedDegLe I hP))
  · have hZeroTerm : D p (PrimeFieldClosure p) I P = 0 := by
      refine MvPolynomial.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun a ha => ?_)
      have h : indexWeight p 1 a ≤ D' - indexWeight p 1 I := deriv_mem_weightedDegLe I hP ha
      rw [not_le] at hID
      linarith [indexWeight_nonneg (p := p) (ω := (1 : Fin 2 → ℝ)) (fun _ => zero_le_one) a]
    rw [hZeroTerm, map_zero, zero_mul]
    exact zero_mem _

end RootConstraintExpansion
end ArithmeticCore.Flat.One
