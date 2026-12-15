/- Reading edition
Proves that coefficient absolute sums are subadditive under addition, subtraction and
finite sums, and preserved by renaming. Shows that adjoining quotient variables qₖuₖ = pₖ
preserves tangent vector conditions.
-/

import P.Arithmetic.M.MinorBoundQuotientStatements
import P.Vojta.H.HeightsUnderPolynomialMaps

noncomputable section
namespace ArithmeticCore.PointBounds2.QuotientMinorHeightBound
open StatementData NumberField Height MvPolynomial ArithmeticCore.V.Vojta
open ArithmeticCore.V.Bounded2 (homogenizeToDegree5 is_homogeneous_homogenize_to_degree2 eval_homogenize_at_one
  max_mul_height_bound_le_pow_finrank)
open Fintype (card)

section MainLemmas2

theorem bounded_mono148 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded2 g P) : Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

theorem sum_nat_abs_coeff_eq_of_support_subset2 {σ : Type} (P : MvPolynomial σ ℤ) {s : Finset (σ →₀ ℕ)}
    (hs : P.support ⊆ s) :
    ∑ a ∈ P.support, (P.coeff a).natAbs = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset hs fun a _ ha => by simp [notMem_support_iff.mp ha]

theorem sum_nat_abs_coeff_sub_le3 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    ∑ a ∈ (P - Q).support, ((P - Q).coeff a).natAbs ≤
      ∑ a ∈ P.support, (P.coeff a).natAbs + ∑ a ∈ Q.support, (Q.coeff a).natAbs := by
  classical
  rw [sum_nat_abs_coeff_eq_of_support_subset2 (P - Q) (support_sub σ P Q),
    sum_nat_abs_coeff_eq_of_support_subset2 P Finset.subset_union_left, sum_nat_abs_coeff_eq_of_support_subset2 Q Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa [coeff_sub] using Int.natAbs_sub_le _ _

theorem sum_nat_abs_coeff_add_le12 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    ∑ a ∈ (P + Q).support, ((P + Q).coeff a).natAbs ≤
      ∑ a ∈ P.support, (P.coeff a).natAbs + ∑ a ∈ Q.support, (Q.coeff a).natAbs := by
  classical
  rw [sum_nat_abs_coeff_eq_of_support_subset2 (P + Q) support_add,
    sum_nat_abs_coeff_eq_of_support_subset2 P Finset.subset_union_left, sum_nat_abs_coeff_eq_of_support_subset2 Q Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le _ _

theorem sum_nat_abs_coeff_sum_le2 {σ α : Type} (S : Finset α) (f : α → MvPolynomial σ ℤ) :
    ∑ a ∈ (∑ i ∈ S, f i).support, ((∑ i ∈ S, f i).coeff a).natAbs ≤
      ∑ i ∈ S, ∑ a ∈ (f i).support, ((f i).coeff a).natAbs := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (sum_nat_abs_coeff_add_le12 _ _).trans (Nat.add_le_add_left ih _)

theorem sum_nat_abs_coeff_mul_X {σ : Type} (P : MvPolynomial σ ℤ) (i : σ) :
    ∑ a ∈ (P * X i).support, ((P * X i).coeff a).natAbs =
      ∑ a ∈ P.support, (P.coeff a).natAbs := by
  rw [support_mul_X, Finset.sum_map]
  simp [coeff_mul_X]

theorem bounded_rename_of_injective27 {σ τ : Type} {f : σ → τ} (hf : Function.Injective f) {g : ℕ}
    {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) : Bounded2 g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
  simpa [coeff_rename_mapDomain f hf] using hP.2

theorem bounded_mul_X_sub {σ : Type} {g : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded2 g P)
    (hQ : Bounded2 g Q) (i : σ) : Bounded2 (g + 1) (Q * X i - P) := by
  refine ⟨(totalDegree_sub _ _).trans
    (max_le ((totalDegree_mul _ _).trans ?_) (hP.1.trans (by omega))),
    (sum_nat_abs_coeff_sub_le3 _ _).trans ?_⟩
  · rw [totalDegree_X]
    exact Nat.add_le_add_right hQ.1 1
  · rw [sum_nat_abs_coeff_mul_X, pow_succ]
    have := hP.2
    have := hQ.2
    omega

theorem sum_abs_coeff_homogenize_to_degree_le {τ : Type} {g : ℕ} {P : MvPolynomial τ ℤ}
    (hP : Bounded2 g P) :
    ∑ s ∈ (homogenizeToDegree5 g P).support, |((homogenizeToDegree5 g P).coeff s : ℝ)| ≤ 2 ^ g := by
  classical
  have hMonomialSum : ∀ s, ∑ a ∈ (monomial (Finsupp.single none (g - s.degree)) (P.coeff s) *
      rename some (monomial s (1 : ℤ))).support, ((monomial (Finsupp.single none (g - s.degree))
        (P.coeff s) * rename some (monomial s (1 : ℤ))).coeff a).natAbs = (P.coeff s).natAbs := by
    intro s
    rw [rename_monomial, monomial_mul_monomial, mul_one]
    by_cases hc : P.coeff s = 0
    · simp [hc]
    · simp [support_monomial, hc]
  have hHomogenizedCoeffSumLe : ∑ s ∈ (homogenizeToDegree5 g P).support, ((homogenizeToDegree5 g P).coeff s).natAbs ≤
      2 ^ g := by
    refine (sum_nat_abs_coeff_sum_le2 _ _).trans ?_
    simp only [hMonomialSum]
    exact hP.2
  calc ∑ s ∈ (homogenizeToDegree5 g P).support, |((homogenizeToDegree5 g P).coeff s : ℝ)|
      = ((∑ s ∈ (homogenizeToDegree5 g P).support, ((homogenizeToDegree5 g P).coeff s).natAbs : ℕ) :
          ℝ) := by
        push_cast [Nat.cast_sum, Nat.cast_natAbs, Int.cast_abs]
        rfl
    _ ≤ 2 ^ g := by exact_mod_cast hHomogenizedCoeffSumLe

end MainLemmas2

section Quotients

variable {σ ν κ F : Type} [Field F]

def includeVars : σ ⊕ ν → σ ⊕ (ν ⊕ κ) := Sum.map id Sum.inl

theorem include_vars_injective : Function.Injective (includeVars : σ ⊕ ν → σ ⊕ (ν ⊕ κ)) :=
  Sum.map_injective.2 ⟨Function.injective_id, Sum.inl_injective⟩

def extend2 {α : Type} (x : σ ⊕ ν → α) (u : κ → α) : σ ⊕ (ν ⊕ κ) → α :=
  Sum.elim (x ∘ Sum.inl) (Sum.elim (x ∘ Sum.inr) u)

theorem extend_comp_include_vars {α : Type} (x : σ ⊕ ν → α) (u : κ → α) :
    extend2 x u ∘ includeVars = x :=
  funext fun l => by cases l <;> rfl

theorem aeval_extend_rename_include_vars (x : σ ⊕ ν → F) (u : κ → F) (P : MvPolynomial (σ ⊕ ν) ℤ) :
    aeval (extend2 x u) (rename includeVars P) = aeval x P := by
  rw [aeval_rename, extend_comp_include_vars]

theorem aeval_extend_pderiv_rename_include_vars (x : σ ⊕ ν → F) (u : κ → F) (l : σ ⊕ ν)
    (P : MvPolynomial (σ ⊕ ν) ℤ) :
    aeval (extend2 x u) (pderiv (includeVars l) (rename includeVars P)) = aeval x (pderiv l P) := by
  rw [pderiv_rename include_vars_injective, aeval_extend_rename_include_vars]

theorem pderiv_new_var_rename_include_vars (k : κ) (P : MvPolynomial (σ ⊕ ν) ℤ) :
    pderiv (.inr (.inr k)) (rename (includeVars : σ ⊕ ν → σ ⊕ (ν ⊕ κ)) P) = 0 := by
  classical
  refine pderiv_eq_zero_of_notMem_vars fun h => ?_
  obtain ⟨l, -, hl⟩ := Finset.mem_image.1 (vars_rename _ P h)
  cases l <;> simp [includeVars] at hl

theorem directional_derivative_extend_rename [Fintype σ] [Fintype ν] [Fintype κ] (x : σ ⊕ ν → F) (u : κ → F)
    (v : σ ⊕ ν → F) (v' : κ → F) (P : MvPolynomial (σ ⊕ ν) ℤ) :
    ∑ l, extend2 v v' l * aeval (extend2 x u) (pderiv l (rename includeVars P)) =
      ∑ l, v l * aeval x (pderiv l P) := by
  simp only [Fintype.sum_sum_type, pderiv_new_var_rename_include_vars, map_zero, mul_zero, Finset.sum_const_zero,
    add_zero]
  exact congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun t _ => congrArg (v (.inl t) * ·) (aeval_extend_pderiv_rename_include_vars x u (.inl t) P))
    (Finset.sum_congr rfl fun j _ => congrArg (v (.inr j) * ·) (aeval_extend_pderiv_rename_include_vars x u (.inr j) P))

def adjoinQuotientEquations (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (p q : κ → MvPolynomial (σ ⊕ ν) ℤ) :
    ν ⊕ κ → MvPolynomial (σ ⊕ (ν ⊕ κ)) ℤ :=
  Sum.elim (fun i => rename includeVars (ρ i))
    fun k => rename includeVars (q k) * X (.inr (.inr k)) - rename includeVars (p k)

theorem tangent_adjoin_quotient_equations [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
    [Fintype κ] [DecidableEq κ] {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} {p q : κ → MvPolynomial (σ ⊕ ν) ℤ}
    {x : σ ⊕ ν → F} {v : σ → σ ⊕ ν → F} {u : κ → F} {v' : σ → κ → F} (hT : IsTangentData ρ x v)
    (hu : ∀ k, aeval x (q k) ≠ 0 ∧ aeval x (q k) * u k = aeval x (p k))
    (hv' : ∀ s k, aeval x (q k) * v' s k =
      ∑ l, v s l * (aeval x (pderiv l (p k)) - aeval x (pderiv l (q k)) * u k)) :
    IsTangentData (adjoinQuotientEquations ρ p q) (extend2 x u) fun s => extend2 (v s) (v' s) := by
  refine ⟨?_, ?_, fun s t => hT.2.2.1 s t, ?_⟩
  · rintro (i | k)
    · exact (aeval_extend_rename_include_vars x u _).trans (hT.1 i)
    · simp only [adjoinQuotientEquations, Sum.elim_inr, map_sub, map_mul, aeval_extend_rename_include_vars, aeval_X]
      exact sub_eq_zero.2 (hu k).2
  · set M : Matrix (ν ⊕ κ) (ν ⊕ κ) F :=
      Matrix.of fun i j => aeval (extend2 x u) (pderiv (.inr j) (adjoinQuotientEquations ρ p q i))
    have hTopLeftBlock : M.toBlocks₁₁ = Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i)) := by
      ext i j
      exact aeval_extend_pderiv_rename_include_vars x u (.inr j) (ρ i)
    have h12 : M.toBlocks₁₂ = 0 := by
      ext i k
      simp [M, Matrix.toBlocks₁₂, adjoinQuotientEquations, pderiv_new_var_rename_include_vars]
    have hBottomRightBlock : M.toBlocks₂₂ = Matrix.diagonal fun k => aeval x (q k) := by
      ext k k'
      simp [M, Matrix.toBlocks₂₂, adjoinQuotientEquations, pderiv_new_var_rename_include_vars, Derivation.leibniz, pderiv_X,
        Pi.single_apply, Matrix.diagonal_apply, eq_comm]
      split_ifs <;> simp [aeval_extend_rename_include_vars]
    rw [← Matrix.fromBlocks_toBlocks M, hTopLeftBlock, h12, hBottomRightBlock, Matrix.det_fromBlocks_zero₁₂,
      Matrix.det_diagonal]
    exact mul_ne_zero hT.2.1 (Finset.prod_ne_zero_iff.2 fun k _ => (hu k).1)
  · rintro s (i | k)
    · exact (directional_derivative_extend_rename x u (v s) (v' s) (ρ i)).trans (hT.2.2.2 s i)
    · have key : ∀ l, aeval (extend2 x u) (pderiv l (adjoinQuotientEquations ρ p q (.inr k))) =
          aeval (extend2 x u) (pderiv l (rename includeVars (q k))) * u k +
            (if l = .inr (.inr k) then aeval x (q k) else 0) -
            aeval (extend2 x u) (pderiv l (rename includeVars (p k))) := by
        intro l
        simp only [adjoinQuotientEquations, Sum.elim_inr, map_sub, Derivation.leibniz, pderiv_X,
          Pi.single_apply, smul_eq_mul, map_add, map_mul, apply_ite (aeval (extend2 x u)), map_zero,
          mul_ite, mul_one, mul_zero, aeval_extend_rename_include_vars, aeval_X,
          eq_comm (a := (Sum.inr (Sum.inr k) : σ ⊕ (ν ⊕ κ)))]
        split_ifs <;> simp only [extend2, Sum.elim_inr, add_zero] <;> ring
      have h := hv' s k
      simp only [mul_sub, Finset.sum_sub_distrib, ← mul_assoc, ← Finset.sum_mul] at h
      simp only [key, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_ite,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← mul_assoc, ← Finset.sum_mul,
        directional_derivative_extend_rename]
      simp only [extend2, Sum.elim_inr]
      linear_combination h

end Quotients

end ArithmeticCore.PointBounds2.QuotientMinorHeightBound
