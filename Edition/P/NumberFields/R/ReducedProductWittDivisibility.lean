/- Reading edition
Constructs bounded Witt inverse numerators preserving variable independence and combines
local Taylor divisibility estimates to obtain membership modulo relations and a reduced
product power.
-/

import P.NumberFields.B.BetaDiscountedWittApproximation
import P.Arithmetic.W.WittEvaluationWeightsAndScaling

noncomputable section
namespace ArithmeticCore.NumberFields.CoordDual.MonicPolynomialData
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.HeightElimination ArithmeticCore.NumberFields
open ArithmeticCore.SquarefreeHomogeneousForm (rootConstraintSpace initialNumeratorDegree betaWeightDiscount initialVanishingOrder numeratorPower auxiliaryDegreeAllowance annihilatingPolynomialDegreeBound depthScaledWeightBound stageVanishingOrder
  movingDerivativeSupportSpace HomogeneousFactorDecomposition)
open ArithmeticCore.SquarefreeHomogeneousForm.MonicPolynomialData (BoundedWittInverseNumerator WittArithmeticWeightBounds LowWeightTaylorWeightBound WittEvaluationWeightBound wittDegreeWeight stageDegreeBound
  lowWeightTaylorSum frobeniusRootMatrix
  low_weight_taylor_weight_bound witt_evaluation_weight_bound)
open AuxiliaryTheory.CoordinateModels.PrimeFactorGroups (ex ex_bounds)

namespace ReducedProductMembership
open RootTaylorWeightBounds BetaDiscountedApproximation

section Free
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

variable (p K r m) in
def wittVectorsAvoiding (u : CoordIndex (auxVarDepth r m)) : Subring (WittVector p (CoordPolynomial K (auxVarDepth r m))) :=
  (WittVector.map (supported K {v : CoordIndex (auxVarDepth r m) | v ≠ u}).val.toRingHom).range

theorem mem_wittVectorsAvoiding_iff {u : CoordIndex (auxVarDepth r m)} {x : WittVector p (CoordPolynomial K (auxVarDepth r m))} :
    x ∈ wittVectorsAvoiding p K r m u ↔ ∀ j, x.coeff j ∈ supported K {v : CoordIndex (auxVarDepth r m) | v ≠ u} := by
  constructor
  · rintro ⟨x', rfl⟩ j
    rw [WittVector.map_coeff]
    exact (x'.coeff j).2
  · intro h
    refine ⟨WittVector.mk p fun j => ⟨x.coeff j, h j⟩, ?_⟩
    ext j
    simp [WittVector.map_coeff]

theorem not_mem_coeff_vars_of_avoiding {u : CoordIndex (auxVarDepth r m)} {x : WittVector p (CoordPolynomial K (auxVarDepth r m))}
    (hx : x ∈ wittVectorsAvoiding p K r m u) (j : ℕ) : u ∉ (x.coeff j).vars := fun h => by
  have := mem_supported.1 (mem_wittVectorsAvoiding_iff.1 hx j) (Finset.mem_coe.2 h)
  exact this rfl

theorem map_C_mem_wittVectorsAvoiding (u : CoordIndex (auxVarDepth r m)) (c : WittVector p K) :
    WittVector.map (C : K →+* CoordPolynomial K (auxVarDepth r m)) c ∈ wittVectorsAvoiding p K r m u :=
  mem_wittVectorsAvoiding_iff.2 fun j => by
    rw [WittVector.map_coeff]
    exact Subalgebra.algebraMap_mem _ _

theorem witt_variable_mem_avoiding_of_ne {u : CoordIndex (auxVarDepth r m)} {l : Constraint r} (hl : l ≠ u.1.1) :
    wittVariables p (auxVarDepth r m) K l ∈ wittVectorsAvoiding p K r m u :=
  mem_wittVectorsAvoiding_iff.2 fun j => by
    simp only [wittVariables, WittVector.coeff_mk]
    split_ifs with h
    · exact (X_mem_supported (R := K)).2 fun he => hl (by rw [← he])
    · exact zero_mem _

theorem teichmuller_mem_wittVectorsAvoiding {u : CoordIndex (auxVarDepth r m)} {c : CoordPolynomial K (auxVarDepth r m)}
    (hc : c ∈ supported K {v : CoordIndex (auxVarDepth r m) | v ≠ u}) :
        WittVector.teichmuller p c ∈ wittVectorsAvoiding p K r m u :=
  ⟨WittVector.teichmuller p ⟨c, hc⟩, by rw [WittVector.map_teichmuller]; rfl⟩

theorem exists_bounded_inverse_avoiding [CharP K p] (hInv : BoundedWittInverseNumerator) (y : WittVector p (CoordPolynomial K (auxVarDepth r m))) :
    ∃ w : WittVector p (CoordPolynomial K (auxVarDepth r m)),
      WittVector.truncate (m + 1) (y * w) =
        WittVector.truncate (m + 1) (WittVector.teichmuller p (y.coeff 0 ^ (m + 1))) ∧
      (∀ lam : ℝ, 0 ≤ lam → CoeffWeightBounded3 p K r m 1 lam y → CoeffWeightBounded3 p K r m 1 (m * lam) w) ∧
      ∀ u, y ∈ wittVectorsAvoiding p K r m u → w ∈ wittVectorsAvoiding p K r m u := by
  classical
  obtain ⟨w, h1, h2, h3⟩ := hInv p K (auxVarDepth r m) m y
  refine ⟨WittVector.mk p fun j => if j ≤ m then w.coeff j else 0, ?_, ?_, ?_⟩
  · have ht : WittVector.truncate (m + 1)
        (WittVector.mk p fun j => if j ≤ m then w.coeff j else 0) =
        WittVector.truncate (m + 1) w := by
      ext i
      simp [WittVector.coeff_truncate, Nat.lt_succ_iff.mp i.2]
    rw [map_mul, ht, ← map_mul, h1]
  · intro lam hLam hy j hj
    simp only [WittVector.coeff_mk, hj, ↓reduceIte]
    exact h2 1 lam hLam (fun _ => zero_le_one) hy j hj
  · intro u hy
    refine mem_wittVectorsAvoiding_iff.2 fun j => ?_
    simp only [WittVector.coeff_mk]
    split_ifs with hj
    · refine mem_supported.2 fun v hvMemSupport => ?_
      intro he
      exact h3 u (fun i _ => not_mem_coeff_vars_of_avoiding hy i) j hj (he ▸ hvMemSupport)
    · exact zero_mem _

end Free

section Algebra
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

theorem C_mem_weight_zero (c : K) : (C c : CoordPolynomial K (auxVarDepth r m)) ∈ weightAtMost p (auxVarDepth r m) K 1 0 := by
  classical
  refine mem_weightAtMost_iff.2 fun a ha => ?_
  rw [mem_support_iff, coeff_C] at ha
  split_ifs at ha with h
  · rw [← h]
    exact (map_zero (Finsupp.weight fun v : CoordIndex (auxVarDepth r m) =>
        (1 : Constraint r → ℝ) v.1.1 * coordWeight p v)).le
  · exact absurd rfl ha

theorem eval_graph_product_relation {q : ℕ} (K' : ℕ) (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (s₀ n₀ M : WittVector p K) :
    evaluatedRelations p K r m (splitGraphRelations p K r K' g₀ θ s₀ n₀ M) 1 =
      WittVector.map C n₀ * evalAuxiliaryBinaryForm p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) -
        (∏ j, wittVariables p (auxVarDepth r m) K (Constraint.coordinateSubmodule j) ^ ex r j) * wittVariables p
            (auxVarDepth r m) K Constraint.combined_hypotheses := by
  rw [evalAuxiliaryBinaryForm_factored]
  simp [evaluatedRelations, splitGraphRelations, auxiliaryPolynomialSystem, eval₂_prod]

omit [Fact p.Prime] in
theorem lift_reduced_product_pow_eq_prod (G : ℕ) :
    wittFrobeniusSubstitution p (auxVarDepth r m) K (reducedExponentProduct K r) ^ G = ∏ j,
            liftedVariable p K r m (Constraint.coordinateSubmodule j) ^ ((ex r j - 1) * G) := by
  rw [reducedExponentProduct, map_prod, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [map_pow, ← pow_mul]
  rfl

theorem lift_graph_bezout_relation [CharP K p] {q : ℕ} (K' : ℕ) (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (s₀ n₀ M : WittVector p K) :
    wittFrobeniusSubstitution p (auxVarDepth r m) K (map (frobeniusRootMatrix p K m) (splitGraphRelations p K r K' g₀ θ s₀ n₀ M 4)) =
      liftedVariable p K r m Constraint.bezoutFirst * liftedVariable p K r m Constraint.denominatorVar +
        liftedVariable p K r m Constraint.bezoutSecond * liftedVariable p K r m Constraint.numeratorVar - C (frobeniusRootMatrix p K m M) := by
  simp [splitGraphRelations, auxiliaryPolynomialSystem, liftedVariable, MvPolynomial.algebraMap_eq]

theorem binary_lift_mem_weight_degree {h : MvPolynomial (Fin 2) K} {n : ℕ} (hh : h.IsHomogeneous n) :
    wittFrobeniusSubstitution p (auxVarDepth r m) K (aeval ![X Constraint.denominatorVar, X Constraint.numeratorVar] h) ∈ weightAtMost p
            (auxVarDepth r m) K 1 n := by
  rw [h.as_sum, map_sum, map_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  have hw : d 0 + d 1 = n := by
    have := hh (mem_support_iff.1 hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using this
  rw [aeval_monomial, map_mul, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two,
    AlgHom.commutes, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ ?_
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_mul, map_pow]
  refine mem_weight_le_of_le (mul_mem_weightAtMost (pow_mem_weight_le (lifted_variable_mem_weightAtMost 1 Constraint.denominatorVar) (d 0))
    (pow_mem_weight_le (lifted_variable_mem_weightAtMost 1 Constraint.numeratorVar) (d 1))) ?_
  rw [← hw]
  simp

theorem weight_bound_of_product_factor {n : ℕ} (y : Fin n → Constraint r) (N : Fin n → ℕ) (S : Finset (Fin n))
    {γ : ℝ} :
    ∀ {Q R : CoordPolynomial K (auxVarDepth r m)}, Q ∈ weightAtMost p (auxVarDepth r m) K 1 γ →
      Q = (∏ j ∈ S, liftedVariable p K r m (y j) ^ N j) * R → R ∈ weightAtMost p (auxVarDepth r m) K 1 γ := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro Q R hQ h
    rw [Finset.prod_empty, one_mul] at h
    rwa [← h]
  | insert a S ha ih =>
    intro Q R hQ h
    rw [Finset.prod_insert ha, mul_assoc] at h
    have h' := weight_bound_after_factor_removal p K r m (y a) (N a) Q _ 1 γ h hQ
    refine ih (mem_weight_le_of_le h' ?_) rfl
    simp only [Pi.one_apply, mul_one]
    linarith [(Nat.cast_nonneg (N a) : (0 : ℝ) ≤ N a)]

end Algebra

theorem scaled_order_le_vanishing_bound {s l m e : ℕ} (he : 2 ≤ e) (hl : 5 * s + 2 ≤ l) :
    (((e - 1) * initialVanishingOrder s l m : ℕ) : ℝ) ≤
      ((8 * (m + 1) ^ 2 : ℕ) : ℝ) * (((e : ℝ) - 1) * l - s * e) - (e + m + 1) := by
  obtain ⟨e, rfl⟩ : ∃ e', e = e' + 2 := ⟨e - 2, by omega⟩
  unfold initialVanishingOrder baseMultiplicity
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 2 * s + 1 ≤ l), show e + 2 - 1 =
      e + 1 by omega]
  push_cast
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  nlinarith [mul_nonneg (mul_nonneg hs he0) (sq_nonneg ((m : ℝ) + 1)),
      mul_nonneg he0 (sq_nonneg (m : ℝ)),
    mul_nonneg he0 hm, sq_nonneg (m : ℝ)]

theorem classIndex_hat_le {q r s l m κ : ℕ} (hq : 1 ≤ q) (hr : 2 ≤ r) :
    2 * initialNumeratorDegree q s l m + (8 * q + 2 * r ^ 4 + 2 * r ^ 2 + 2) * depthScaledWeightBound s l m ≤
        stageDegreeBound q r s l m κ := by
  unfold stageDegreeBound
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  unfold annihilatingPolynomialDegreeBound
  have hSixteenLeFourth : 16 ≤ r ^ 4 := by
    have := Nat.pow_le_pow_left hr 4
    simpa using this
  have hRSqLeRFour : r ^ 2 ≤ r ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hq4 : q * 16 ≤ q * r ^ 4 := Nat.mul_le_mul_left q hSixteenLeFourth
  have hFourthLeQMulFourth : r ^ 4 ≤ q * r ^ 4 := Nat.le_mul_of_pos_left _ hq
  have hA : 32 ≤ 100 * q * r ^ 4 := by nlinarith
  have hB : 16 * (8 * q + 2 * r ^ 4 + 2 * r ^ 2 + 2) ≤ 100 * q * r ^ 4 := by nlinarith
  have hle : depthScaledWeightBound s l m + initialNumeratorDegree q s l m ≤
      numeratorPower q m + depthScaledWeightBound s l m + initialNumeratorDegree q s l m + stageVanishingOrder 1 q s l m κ (1 + 1) := by omega
  calc (2 * initialNumeratorDegree q s l m + (8 * q + 2 * r ^ 4 + 2 * r ^ 2 + 2) * depthScaledWeightBound s l m) * 16
      = 32 * initialNumeratorDegree q s l m + 16 * (8 * q + 2 * r ^ 4 + 2 * r ^ 2 + 2) * depthScaledWeightBound s l m := by ring
    _ ≤ 100 * q * r ^ 4 * initialNumeratorDegree q s l m + 100 * q * r ^ 4 * depthScaledWeightBound s l m :=
        Nat.add_le_add (Nat.mul_le_mul_right _ hA) (Nat.mul_le_mul_right _ hB)
    _ = 100 * q * r ^ 4 * (depthScaledWeightBound s l m + initialNumeratorDegree q s l m) := by ring
    _ ≤ 100 * q * r ^ 4 * (numeratorPower q m + depthScaledWeightBound s l m + initialNumeratorDegree q s l m + stageVanishingOrder 1 q s l m κ
        (1 + 1)) :=
        Nat.mul_le_mul_left _ hle
    _ = 100 * 1 * q * r ^ 4 * (numeratorPower q m + depthScaledWeightBound s l m + initialNumeratorDegree q s l m + stageVanishingOrder 1 q s l m κ
        (1 + 1)) := by
        ring

def stageWeightConstant (q r m : ℕ) : ℝ := (m + 1) * q + q + ((r : ℝ) ^ 2 + 1) * r ^ 2 + 1 + m * q

end ReducedProductMembership

open ReducedProductMembership BetaDiscountedApproximation RootTaylorWeightBounds in
theorem reduced_product_membership : ReducedProductMembership := by
  intro hInv hW hRoot hSetAux hProductBound27 hPAux2 q s l m κ r k hq hr hl hk p _ K _ _ g₀ θ s₀ n₀ M hg₀ hθ hs₀
      hn₀ hM P N₀
    hP hhom
  classical
  by_cases hP0 : P = 0
  · simp [hP0]
  have hω : ∀ l : Constraint r, (0 : ℝ) ≤ (1 : Constraint r → ℝ) l := fun _ => zero_le_one
  have hU : ∀ l : Constraint r, CoeffWeightBounded3 p K r m 1 1 (wittVariables p (auxVarDepth r m) K l) :=
      fun l => CoeffWeightBounded3.wittVariables hW hω l
  have hPdeg : P ∈ weightAtMost p _ K 1 ((auxiliaryDegreeAllowance s l m : ℕ) : ℝ) := by
    have h := (Submodule.mem_inf.1 hP).1
    have he : (2 * (((8 * (m + 1) ^ 2 : ℕ) : ℝ) * ((l : ℝ) + s))) = ((auxiliaryDegreeAllowance s l m : ℕ) : ℝ) := by
      unfold auxiliaryDegreeAllowance baseMultiplicity
      push_cast
      ring
    rwa [he] at h
  have hframe : ∀ v (e : ℕ), 1 ≤ e → e ≤ r ^ 2 →
      P ∈ movingDerivativeSupportSpace p K m (θ v) e (((8 * (m + 1) ^ 2 : ℕ) : ℝ) * (((e : ℝ) - 1) * l - s * e)) := by
    intro v e h1 h2
    have h := (Submodule.mem_inf.1 hP).2
    simp only [Submodule.mem_iInf] at h
    exact h v e h1 h2
  have hN : N₀ ≤ p ^ m * auxiliaryDegreeAllowance s l m := (weighted_homogeneous_weight_bounds hhom).2 _ hP0 hPdeg
  have hModelDegreeLeK := model_degree_le_relation_bound hq hr hk
  have hRealModelDegreeLeK : (auxiliaryDegreeAllowance s l m : ℝ) ≤ k := by exact_mod_cast hModelDegreeLeK
  have hD1 : 1 ≤ auxiliaryDegreeAllowance s l m := by
    unfold auxiliaryDegreeAllowance baseMultiplicity
    exact Nat.mul_pos (Nat.mul_pos (by norm_num) (by positivity)) (by omega)
  have hOneLeK : 1 ≤ k := hD1.trans hModelDegreeLeK
  have hQNonneg : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hD0 : (0 : ℝ) ≤ auxiliaryDegreeAllowance s l m := Nat.cast_nonneg _
  have hS0 : (0 : ℝ) ≤ ((r : ℝ) ^ 2 + 1) * r ^ 2 := by positivity
  have hFinalBoundNonneg : 0 ≤ stageWeightConstant q r m := by unfold stageWeightConstant; positivity
  obtain ⟨c', hc'⟩ : ∃ c' : WittVector p K, c' * n₀ = 1 := ⟨↑hn₀.unit⁻¹, IsUnit.val_inv_mul hn₀⟩
  obtain ⟨polyWitt, hPp⟩ : ∃ polyWitt : WittVector p (CoordPolynomial K (auxVarDepth r m)),
      polyWitt = ∏ j, wittVariables p (auxVarDepth r m) K (Constraint.coordinateSubmodule j) ^ ex r j := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : WittVector p (CoordPolynomial K (auxVarDepth r m)),
      Y = WittVector.map C c' * polyWitt * wittVariables p (auxVarDepth r m) K Constraint.combined_hypotheses := ⟨_, rfl⟩
  have hsplit : evalAuxiliaryBinaryForm p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) =
      WittVector.map C c' * evaluatedRelations p K r m
          (splitGraphRelations p K r (numeratorPower q m) g₀ θ s₀ n₀ M) 1 + Y := by
    have h1 : WittVector.map (C : K →+* CoordPolynomial K (auxVarDepth r m)) c' * WittVector.map C n₀ = 1 := by
      rw [← map_mul, hc', map_one]
    rw [eval_graph_product_relation, hY, hPp]
    linear_combination (-evalAuxiliaryBinaryForm p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0))) * h1
  have hLin2 : ∀ t : WittVector p K, CoeffWeightBounded3 p K r m 1 1
      (wittVariables p (auxVarDepth r m) K Constraint.numeratorVar - WittVector.map C t * wittVariables p
          (auxVarDepth r m) K Constraint.denominatorVar) := fun t => by
    have h := (hU Constraint.numeratorVar).sub2 hW hω zero_le_one (by norm_num)
      ((CoeffWeightBounded3.const hW hω t).mul hW hω le_rfl zero_le_one (hU Constraint.denominatorVar))
    exact h.mono (by norm_num)
  have hy : ∀ v, CoeffWeightBounded3 p K r m 1 q (rootCofactor p K r m g₀ θ v) := fun v => by
    have h := (CoeffWeightBounded3.const (r := r) (m := m) hW hω g₀).mul hW hω le_rfl
      (mul_nonneg (Nat.cast_nonneg _) zero_le_one)
      (CoeffWeightBounded3.abelianProd hW hω zero_le_one (Finset.univ.erase v)
          (fun w => wittVariables p (auxVarDepth r m) K Constraint.numeratorVar -
        WittVector.map C (θ w) * wittVariables p (auxVarDepth r m) K Constraint.denominatorVar) fun w _ => hLin2 (θ w))
    unfold rootCofactor
    refine h.mono ?_
    rw [zero_add, mul_one, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ,
        Fintype.card_fin]
    exact_mod_cast Nat.sub_le q 1
  have hLinearProdHeight : CoeffWeightBounded3 p K r m 1 q (evalAuxiliaryBinaryForm p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0))) := by
    rw [evalAuxiliaryBinaryForm_factored]
    refine ((CoeffWeightBounded3.const hW hω g₀).mul hW hω le_rfl (mul_nonneg (Nat.cast_nonneg _) zero_le_one)
      (CoeffWeightBounded3.abelianProd hW hω zero_le_one Finset.univ (fun u => wittVariables p (auxVarDepth r m) K Constraint.numeratorVar -
        WittVector.map C (θ u) * wittVariables p (auxVarDepth r m) K Constraint.denominatorVar) fun u _ =>
            hLin2 (θ u))).mono (le_of_eq ?_)
    simp
  have hAuxHeight : CoeffWeightBounded3 p K r m 1 (((r : ℝ) ^ 2 + 1) * r ^ 2) polyWitt := by
    rw [hPp]
    have h := CoeffWeightBounded3.abelianProd (p := p) (K := K) (r := r) (m := m) hW hω
        (by positivity : (0 : ℝ) ≤ (r : ℝ) ^ 2)
      Finset.univ (fun j => wittVariables p (auxVarDepth r m) K (Constraint.coordinateSubmodule j) ^ ex r j) fun j _ =>
        ((hU _).pow hW hω zero_le_one (ex r j)).mono (by
          rw [mul_one]
          exact_mod_cast (ex_bounds (by omega) j).2)
    refine h.mono (le_of_eq ?_)
    simp
  have hYHeight : CoeffWeightBounded3 p K r m 1 (((r : ℝ) ^ 2 + 1) * r ^ 2 + 1) Y := by
    rw [hY]
    refine (((CoeffWeightBounded3.const hW hω c').mul hW hω le_rfl hS0 hAuxHeight).mul hW hω
        (by positivity) zero_le_one
      (hU Constraint.combined_hypotheses)).mono (le_of_eq ?_)
    ring
  have hrel : CoeffWeightBounded3 p K r m 1 (q + ((r : ℝ) ^ 2 + 1) * r ^ 2 + 1)
      (evaluatedRelations p K r m (splitGraphRelations p K r (numeratorPower q m) g₀ θ s₀ n₀ M) 1) := by
    rw [eval_graph_product_relation, ← hPp]
    refine (((CoeffWeightBounded3.const hW hω n₀).mul hW hω le_rfl hQNonneg hLinearProdHeight).sub2 hW hω (by positivity)
        (by positivity)
      (hAuxHeight.mul hW hω hS0 zero_le_one (hU Constraint.combined_hypotheses))).mono ?_
    exact max_le (by linarith) (by linarith)
  choose w hw1 hWeightAux4 hwSpec9 using fun v => exists_bounded_inverse_avoiding (r := r) (m := m) hInv
      (rootCofactor p K r m g₀ θ v)
  have hMemWeight2 : ∀ v j, rootCofactor p K r m g₀ θ v ∈ wittVectorsAvoiding p K r m
      (WeightBoundAfterFactorRemoval.baseIndex8 r m (Constraint.coordinateSubmodule j)) :=
    fun v j => Subring.mul_mem _ (map_C_mem_wittVectorsAvoiding _ g₀)
        (Subring.prod_mem _ fun u _ => Subring.sub_mem _
      (witt_variable_mem_avoiding_of_ne (by intro h; cases h))
          (Subring.mul_mem _ (map_C_mem_wittVectorsAvoiding _ _) (witt_variable_mem_avoiding_of_ne (by intro h; cases h))))
  have hRoot5 : ∀ v, ∃ R, R ∈ weightAtMost p (auxVarDepth r m) K 1
      ((((m : ℝ) + 1) * q + stageWeightConstant q r m) * auxiliaryDegreeAllowance s l m) ∧
      (rootCofactor p K r m g₀ θ v).coeff 0 ^ (p ^ m * ((m + 1) * auxiliaryDegreeAllowance s l m)) * ev K _
          (binaryWittVariables p K r m) P -
          wittFrobeniusSubstitution p (auxVarDepth r m) K (reducedExponentProduct K r) ^ initialVanishingOrder s l m * R ∈
        auxiliaryRelationSpace p K r m k (splitGraphRelations p K r (numeratorPower q m) g₀ θ s₀ n₀ M) *
          weightAtMost p (auxVarDepth r m) K 1 ((stageWeightConstant q r m + m * q + (m + 1) * q) * auxiliaryDegreeAllowance s l m) := by
    intro v
    have hSuccMulQNonneg : (0 : ℝ) ≤ ((m : ℝ) + 1) * q := by positivity
    have hc : (rootCofactor p K r m g₀ θ v).coeff 0 ^ (m + 1) ∈
        weightAtMost p (auxVarDepth r m) K 1 (((m : ℝ) + 1) * q / p ^ m) := by
      have := pow_mem_weight_le (hy v).coeff_zero_poly (m + 1)
      rw [mul_div_assoc]
      push_cast at this
      exact this
    have hL := ((CoeffWeightBounded3.teichmuller2 hW hω hSuccMulQNonneg hc).mul hW hω hSuccMulQNonneg zero_le_one (hU Constraint.denominatorVar)).mono
      (show ((m : ℝ) + 1) * q + 1 ≤ stageWeightConstant q r m by unfold stageWeightConstant; nlinarith)
    have hwc : CoeffWeightBounded3 p K r m 1 (m * q) (w v) := hWeightAux4 v q hQNonneg (hy v)
    have hMulHeight := hYHeight.mul hW hω (by positivity) (by positivity) hwc
    have hX2 := (((CoeffWeightBounded3.const hW hω (θ v)).mul hW hω le_rfl hFinalBoundNonneg hL).add hW hω (by linarith)
        (by positivity)
      hMulHeight).mono (max_le (by linarith) (by unfold stageWeightConstant; nlinarith))
    have hTwoLeE := (((CoeffWeightBounded3.const hW hω c').mul hW hω le_rfl (by positivity) hrel).mul hW hω
        (by positivity)
      (by positivity) hwc).mono (show 0 + (q + ((r : ℝ) ^ 2 + 1) * r ^ 2 + 1) + m * q ≤
          stageWeightConstant q r m by
        unfold stageWeightConstant; nlinarith)
    have h1 := hRoot p K r m k q g₀ θ v (splitGraphRelations p K r (numeratorPower q m) g₀ θ s₀ n₀ M) 1 c' Y
        (w v) P N₀
      (auxiliaryDegreeAllowance s l m) (stageWeightConstant q r m) (m * q) (hw1 v) hsplit hhom hN hRealModelDegreeLeK hFinalBoundNonneg
          (by positivity) hL hX2 hwc
    have hcF : ∀ j, (rootCofactor p K r m g₀ θ v).coeff 0 ^ (m + 1) ∈
        supported K {x : CoordIndex (auxVarDepth r m) | x ≠ WeightBoundAfterFactorRemoval.baseIndex8 r m (Constraint.coordinateSubmodule j)} := fun j =>
      Subalgebra.pow_mem _ (mem_wittVectorsAvoiding_iff.1 (hMemWeight2 v j) 0) _
    have hTeichmullerMul : ∀ j, WittVector.teichmuller p ((rootCofactor p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
        wittVariables p (auxVarDepth r m) K Constraint.denominatorVar ∈ wittVectorsAvoiding p K r m
                (WeightBoundAfterFactorRemoval.baseIndex8 r m (Constraint.coordinateSubmodule j)) := fun j =>
      Subring.mul_mem _ (teichmuller_mem_wittVectorsAvoiding (hcF j)) (witt_variable_mem_avoiding_of_ne (by intro h; cases h))
    generalize WittVector.teichmuller p ((rootCofactor p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
      wittVariables p (auxVarDepth r m) K Constraint.denominatorVar = L at h1 hL hX2 hTeichmullerMul
    generalize WittVector.map C c' * evaluatedRelations p K r m
        (splitGraphRelations p K r (numeratorPower q m) g₀ θ s₀ n₀ M) 1 *
      w v = E at h1 hTwoLeE
    have hEvalAux := low_weight_taylor_weight_bound p K (auxVarDepth r m) m 1 P
        ![L, WittVector.map C (θ v) * L + Y * w v] ![0, E]
      (stageWeightConstant q r m) (auxiliaryDegreeAllowance s l m) hFinalBoundNonneg hω (fun i j hj => by
        fin_cases i
        · exact ⟨hL j hj, by simp⟩
        · exact ⟨hX2 j hj, hTwoLeE j hj⟩) hPdeg
    have hExistsEvalFactor : ∀ j, ∃ R, lowWeightTaylorSum p K m P ![L, WittVector.map C (θ v) * L + Y * w v] ![0, E] =
        liftedVariable p K r m (Constraint.coordinateSubmodule j) ^ ((ex r j - 1) * initialVanishingOrder s l m) * R := by
      intro j
      by_cases he : ex r j ≤ 1
      · exact ⟨_, by rw [Nat.sub_eq_zero_of_le he, zero_mul, pow_zero, one_mul]⟩
      replace he : 2 ≤ ex r j := by omega
      have hYMulFactorization : Y * w v = wittVariables p (auxVarDepth r m) K (Constraint.coordinateSubmodule j) ^ ex r j *
          (WittVector.map C c' * (∏ j' ∈ Finset.univ.erase j,
              wittVariables p (auxVarDepth r m) K (Constraint.coordinateSubmodule j') ^ ex r j') *
            wittVariables p (auxVarDepth r m) K Constraint.combined_hypotheses * w v) := by
        rw [hY, hPp, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
        ring
      rw [hYMulFactorization]
      have hUAux4 : WittVector.map C c' * (∏ j' ∈ Finset.univ.erase j,
          wittVariables p (auxVarDepth r m) K (Constraint.coordinateSubmodule j') ^ ex r j') *
          wittVariables p (auxVarDepth r m) K Constraint.combined_hypotheses * w v ∈ wittVectorsAvoiding p K r m
                  (WeightBoundAfterFactorRemoval.baseIndex8 r m (Constraint.coordinateSubmodule j)) :=
        Subring.mul_mem _ (Subring.mul_mem _ (Subring.mul_mem _ (map_C_mem_wittVectorsAvoiding _ c')
        (Subring.prod_mem _ fun j' hj' => Subring.pow_mem _ (witt_variable_mem_avoiding_of_ne (by
          intro h
          exact Finset.ne_of_mem_erase hj' (Sum.inr_injective h))) _))
        (witt_variable_mem_avoiding_of_ne (by intro h; cases h))) (hwSpec9 v _ (hMemWeight2 v j))
      exact hSetAux p K r m (θ v) (ex r j) _ P (Constraint.coordinateSubmodule j) _ _ _ _
        (hframe v (ex r j) (ex_bounds (by omega) j).1 (ex_bounds (by omega) j).2) (scaled_order_le_vanishing_bound he hl)
        fun i _ => ⟨not_mem_coeff_vars_of_avoiding (hTeichmullerMul j) i, not_mem_coeff_vars_of_avoiding hUAux4 i⟩
    generalize lowWeightTaylorSum p K m P ![L, WittVector.map C (θ v) * L + Y * w v] ![0, E] = Q at h1 hEvalAux hExistsEvalFactor
    obtain ⟨R', hR'⟩ := hProductBound27 p K r m (r ^ 2 + 1) (fun j => Constraint.coordinateSubmodule j)
        (fun j => (ex r j - 1) * initialVanishingOrder s l m)
      Q (fun a b h => Sum.inr_injective h) hExistsEvalFactor
    have hUnivProdBound := weight_bound_of_product_factor _ _ Finset.univ hEvalAux hR'
    refine ⟨((rootCofactor p K r m g₀ θ v).coeff 0 ^ (m + 1)) ^ (p ^ m * auxiliaryDegreeAllowance s l m - N₀) * R',
      mem_weight_le_of_le (mul_mem_weightAtMost (pow_mem_weight_le hc _) hUnivProdBound) ?_, ?_⟩
    · have hp0 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
      have hE : ((p ^ m * auxiliaryDegreeAllowance s l m - N₀ : ℕ) : ℝ) ≤ (p : ℝ) ^ m * auxiliaryDegreeAllowance s l m := by
        exact_mod_cast Nat.sub_le _ _
      have h2 : ((p ^ m * auxiliaryDegreeAllowance s l m - N₀ : ℕ) : ℝ) * (((m : ℝ) + 1) * q / p ^ m) ≤
          ((m : ℝ) + 1) * q * auxiliaryDegreeAllowance s l m :=
        calc _ ≤ ((p : ℝ) ^ m * auxiliaryDegreeAllowance s l m) * (((m : ℝ) + 1) * q / p ^ m) :=
              mul_le_mul_of_nonneg_right hE (by positivity)
          _ = ((m : ℝ) + 1) * q * auxiliaryDegreeAllowance s l m := by field_simp
      nlinarith
    · rw [show wittFrobeniusSubstitution p (auxVarDepth r m) K (reducedExponentProduct K r) ^ initialVanishingOrder s l m *
          (((rootCofactor p K r m g₀ θ v).coeff 0 ^ (m + 1)) ^ (p ^ m * auxiliaryDegreeAllowance s l m - N₀) * R') =
          ((rootCofactor p K r m g₀ θ v).coeff 0 ^ (m + 1)) ^ (p ^ m * auxiliaryDegreeAllowance s l m - N₀) * Q by
        rw [hR', lift_reduced_product_pow_eq_prod]
        ring]
      exact h1
  choose R hDegR hMemR2 using hRoot5
  have hg' : frobeniusRootMatrix p K m g₀ ≠ 0 := (hg₀.map (frobeniusRootMatrix p K m)).ne_zero
  have hInt2 : Function.Injective fun v => frobeniusRootMatrix p K m (θ v) :=
      fun a b h => hθ (iterateFrobenius_inj K p m h)
  have hCombinedDegreeBound : 2 * (initialNumeratorDegree q s l m : ℝ) + 2 * (stageWeightConstant q r m + (m + 1) * q) * auxiliaryDegreeAllowance s l m ≤
      stageDegreeBound q r s l m κ := by
    have h : ((2 * initialNumeratorDegree q s l m + (8 * q + 2 * r ^ 4 + 2 * r ^ 2 + 2) * depthScaledWeightBound s l m : ℕ) : ℝ) ≤
        stageDegreeBound q r s l m κ := by exact_mod_cast classIndex_hat_le (s := s) (l := l) (m := m) (κ := κ) hq hr
    have hC : (depthScaledWeightBound s l m : ℝ) = (m + 1) * auxiliaryDegreeAllowance s l m := by
      unfold depthScaledWeightBound
      push_cast
      ring
    push_cast at h
    rw [hC] at h
    unfold stageWeightConstant
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    nlinarith [mul_nonneg (mul_nonneg hQNonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)) hD0,
      mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * (r : ℝ) ^ 4 + 2 * r ^ 2 + 2) hm0) hD0]
  have hOneLeFinalBound : 1 ≤ stageWeightConstant q r m := by
    unfold stageWeightConstant
    nlinarith [mul_nonneg hm0 hQNonneg]
  have hK0 : (0 : ℝ) ≤ initialNumeratorDegree q s l m := Nat.cast_nonneg _
  set Z := (Submodule.span K {wittFrobeniusSubstitution p (auxVarDepth r m) K (reducedExponentProduct K r) ^ initialVanishingOrder s l m} ⊔
    auxiliaryRelationSpace p K r m k (splitGraphRelations p K r (numeratorPower q m) g₀ θ s₀ n₀ M)) *
      weightAtMost p (auxVarDepth r m) K 1 (stageDegreeBound q r s l m κ : ℝ) with hDataZ
  have hWeightThreshold : ∀ {x : CoordPolynomial K (auxVarDepth r m)} {γ : ℝ}, γ ≤ stageDegreeBound q r s l m κ →
      x ∈ auxiliaryRelationSpace p K r m k (splitGraphRelations p K r (numeratorPower q m) g₀ θ s₀ n₀ M) * weightAtMost p
          (auxVarDepth r m) K 1 γ →
        x ∈ Z := fun hγ hx =>
    SetLike.le_def.1 (mul_le_mul' le_sup_right fun y hy => mem_weight_le_of_le hy hγ) hx
  have hWeightThreshold2 : ∀ {x : CoordPolynomial K (auxVarDepth r m)} {γ : ℝ}, γ ≤ stageDegreeBound q r s l m κ →
      x ∈ weightAtMost p (auxVarDepth r m) K 1 γ →
      wittFrobeniusSubstitution p (auxVarDepth r m) K (reducedExponentProduct K r) ^ initialVanishingOrder s l m * x ∈ Z := fun hγ hx =>
    Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
        (mem_weight_le_of_le hx hγ)
  have hEvalWeight : ev K _ (binaryWittVariables p K r m) P ∈ weightAtMost p (auxVarDepth r m) K 1 (auxiliaryDegreeAllowance s l m) := by
    have h := witt_evaluation_weight_bound p K (auxVarDepth r m) m 1 2 (binaryWittVariables p K r m) 1
        (auxiliaryDegreeAllowance s l m) P zero_le_one hω
      (fun i j hj => by
        fin_cases i
        · simpa [binaryWittVariables] using hU Constraint.denominatorVar j hj
        · simpa [binaryWittVariables] using hU Constraint.numeratorVar j hj) hPdeg
    rwa [one_mul] at h
  have hmono : ∀ i ≤ initialNumeratorDegree q s l m, (liftedVariable p K r m Constraint.bezoutFirst ^ i *
      liftedVariable p K r m Constraint.bezoutSecond ^ (initialNumeratorDegree q s l m - i)) *
        (liftedVariable p K r m Constraint.denominatorVar ^ i * liftedVariable p K r m Constraint.numeratorVar ^ (initialNumeratorDegree q s l m - i)) *
          ev K _ (binaryWittVariables p K r m) P ∈ Z := by
    intro i hi
    obtain ⟨hh, hSummandBound, hsum⟩ := hPAux2 K q (depthScaledWeightBound s l m) (initialNumeratorDegree q s l m) (frobeniusRootMatrix p K m g₀)
      (fun v => frobeniusRootMatrix p K m (θ v)) hq hg' hInt2 (scaled_weight_le_initial_degree hl)
          (X 0 ^ i * X 1 ^ (initialNumeratorDegree q s l m - i)) (by
        have := (isHomogeneous_X_pow (R := K) (0 : Fin 2) i).mul
            (isHomogeneous_X_pow (1 : Fin 2) (initialNumeratorDegree q s l m - i))
        rwa [Nat.add_sub_cancel' hi] at this)
    have hLiftedMonomialEq : liftedVariable p K r m Constraint.denominatorVar ^ i * liftedVariable p K r m Constraint.numeratorVar ^ (initialNumeratorDegree q s l m - i) =
        ∑ v, wittFrobeniusSubstitution p (auxVarDepth r m) K (aeval ![X Constraint.denominatorVar, X Constraint.numeratorVar] (hh v)) *
          (rootCofactor p K r m g₀ θ v).coeff 0 ^ (p ^ m * ((m + 1) * auxiliaryDegreeAllowance s l m)) := by
      have h := congrArg (fun f => wittFrobeniusSubstitution p (auxVarDepth r m) K
          (aeval ![X Constraint.denominatorVar, X Constraint.numeratorVar] f)) hsum
      simp only [map_pow, map_sum, map_mul, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
          frobenius_lift_root_cofactor] at h
      rw [liftedVariable, liftedVariable, h]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← pow_mul, depthScaledWeightBound]
    have hμ : liftedVariable p K r m Constraint.bezoutFirst ^ i * liftedVariable p K r m
        Constraint.bezoutSecond ^ (initialNumeratorDegree q s l m - i) ∈
        weightAtMost p (auxVarDepth r m) K 1 (initialNumeratorDegree q s l m) := by
      refine mem_weight_le_of_le (mul_mem_weightAtMost (pow_mem_weight_le (lifted_variable_mem_weightAtMost 1 Constraint.bezoutFirst) i)
        (pow_mem_weight_le (lifted_variable_mem_weightAtMost 1 Constraint.bezoutSecond) _)) (le_of_eq ?_)
      simp [Nat.cast_sub hi]
    rw [hLiftedMonomialEq, Finset.mul_sum, Finset.sum_mul]
    refine Z.sum_mem fun v _ => ?_
    have hComponentBound := binary_lift_mem_weight_degree (p := p) (r := r) (m := m) (hSummandBound v)
    have hMappedEvalMem : wittFrobeniusSubstitution p (auxVarDepth r m) K (aeval ![X Constraint.denominatorVar, X Constraint.numeratorVar] (hh v)) ∈
        weightAtMost p (auxVarDepth r m) K 1 (initialNumeratorDegree q s l m) :=
      mem_weight_le_of_le hComponentBound (by exact_mod_cast Nat.sub_le _ _)
    rw [show (liftedVariable p K r m Constraint.bezoutFirst ^ i * liftedVariable p K r m
        Constraint.bezoutSecond ^ (initialNumeratorDegree q s l m - i)) *
        (wittFrobeniusSubstitution p (auxVarDepth r m) K (aeval ![X Constraint.denominatorVar, X Constraint.numeratorVar] (hh v)) *
          (rootCofactor p K r m g₀ θ v).coeff 0 ^ (p ^ m * ((m + 1) * auxiliaryDegreeAllowance s l m))) *
            ev K _ (binaryWittVariables p K r m) P =
        wittFrobeniusSubstitution p (auxVarDepth r m) K (reducedExponentProduct K r) ^ initialVanishingOrder s l m *
          ((liftedVariable p K r m Constraint.bezoutFirst ^ i * liftedVariable p K r m
              Constraint.bezoutSecond ^ (initialNumeratorDegree q s l m - i)) *
            wittFrobeniusSubstitution p (auxVarDepth r m) K (aeval ![X Constraint.denominatorVar, X Constraint.numeratorVar] (hh v)) * R v) +
        (wittFrobeniusSubstitution p (auxVarDepth r m) K (aeval ![X Constraint.denominatorVar, X Constraint.numeratorVar] (hh v)) *
          (liftedVariable p K r m Constraint.bezoutFirst ^ i * liftedVariable p K r m
              Constraint.bezoutSecond ^ (initialNumeratorDegree q s l m - i))) *
          ((rootCofactor p K r m g₀ θ v).coeff 0 ^ (p ^ m * ((m + 1) * auxiliaryDegreeAllowance s l m)) *
              ev K _ (binaryWittVariables p K r m) P -
            wittFrobeniusSubstitution p (auxVarDepth r m) K (reducedExponentProduct K r) ^ initialVanishingOrder s l m * R v) by ring]
    refine Z.add_mem (hWeightThreshold2 ?_ (mul_mem_weightAtMost (mul_mem_weightAtMost hμ hMappedEvalMem) (hDegR v)))
        (hWeightThreshold ?_ (mul_mem_submodule_weight_sum (hMemR2 v) (mul_mem_weightAtMost hMappedEvalMem hμ)))
    · nlinarith [mul_nonneg (add_nonneg hFinalBoundNonneg (by positivity : (0 : ℝ) ≤ ((m : ℝ) + 1) * q)) hD0]
    · nlinarith [mul_nonneg (add_nonneg hFinalBoundNonneg (by positivity : (0 : ℝ) ≤ ((m : ℝ) + 1) * q)) hD0,
        mul_nonneg (by unfold stageWeightConstant; nlinarith : (0 : ℝ) ≤
                         stageWeightConstant q r m + q - m * q + (m + 1) * q) hD0]
  obtain ⟨ExtendedLabel, hLUpper⟩ : ∃ ExtendedLabel : CoordPolynomial K (auxVarDepth r m), ExtendedLabel =
      liftedVariable p K r m Constraint.bezoutFirst * liftedVariable p K r m Constraint.denominatorVar +
      liftedVariable p K r m Constraint.bezoutSecond * liftedVariable p K r m Constraint.numeratorVar := ⟨_, rfl⟩
  have hLK : ExtendedLabel ^ initialNumeratorDegree q s l m * ev K _ (binaryWittVariables p K r m) P ∈ Z := by
    rw [hLUpper, add_pow, Finset.sum_mul]
    refine Z.sum_mem fun i hi => ?_
    have hi' : i ≤ initialNumeratorDegree q s l m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [show (liftedVariable p K r m Constraint.bezoutFirst * liftedVariable p K r m Constraint.denominatorVar) ^ i *
        (liftedVariable p K r m Constraint.bezoutSecond * liftedVariable p K r m Constraint.numeratorVar) ^ (initialNumeratorDegree q s l m - i) *
          ((initialNumeratorDegree q s l m).choose i : CoordPolynomial K (auxVarDepth r m)) * ev K _ (binaryWittVariables p K r m) P =
        (initialNumeratorDegree q s l m).choose i • ((liftedVariable p K r m Constraint.bezoutFirst ^ i *
          liftedVariable p K r m Constraint.bezoutSecond ^ (initialNumeratorDegree q s l m - i)) *
            (liftedVariable p K r m Constraint.denominatorVar ^ i * liftedVariable p K r m Constraint.numeratorVar ^ (initialNumeratorDegree q s l m - i)) *
              ev K _ (binaryWittVariables p K r m) P) by rw [nsmul_eq_mul]; ring]
    exact nsmul_mem (hmono i hi') _
  have h4 : ExtendedLabel - C (frobeniusRootMatrix p K m M) ∈ auxiliaryRelationSpace p K r m k
      (splitGraphRelations p K r (numeratorPower q m) g₀ θ s₀ n₀ M) := by
    rw [hLUpper, ← lift_graph_bezout_relation]
    exact frobenius_relations_membership p K r m k _ 4 hOneLeK
  have hLiftedSumWeight : ExtendedLabel ∈ weightAtMost p (auxVarDepth r m) K 1 2 := by
    rw [hLUpper]
    refine add_mem (mem_weight_le_of_le (mul_mem_weightAtMost (lifted_variable_mem_weightAtMost 1 _) (lifted_variable_mem_weightAtMost 1 _)) ?_)
      (mem_weight_le_of_le (mul_mem_weightAtMost (lifted_variable_mem_weightAtMost 1 _) (lifted_variable_mem_weightAtMost 1 _)) ?_) <;> norm_num
  have hPowerSumMem : (∑ i ∈ Finset.range (initialNumeratorDegree q s l m),
      ExtendedLabel ^ i * C (frobeniusRootMatrix p K m M) ^ (initialNumeratorDegree q s l m - 1 - i)) ∈
      weightAtMost p (auxVarDepth r m) K 1 (2 * initialNumeratorDegree q s l m) := by
    refine Submodule.sum_mem _ fun i hi =>
        mem_weight_le_of_le (mul_mem_weightAtMost (pow_mem_weight_le hLiftedSumWeight i) (pow_mem_weight_le (C_mem_weight_zero _) _)) ?_
    have : (i : ℝ) ≤ initialNumeratorDegree q s l m := by exact_mod_cast (Finset.mem_range.1 hi).le
    rw [mul_zero, add_zero]
    linarith
  have hRootPowMulEvalMemZ : C (frobeniusRootMatrix p K m M) ^ initialNumeratorDegree q s l m * ev K _ (binaryWittVariables p K r m) P ∈ Z := by
    rw [show C (frobeniusRootMatrix p K m M) ^ initialNumeratorDegree q s l m * ev K _ (binaryWittVariables p K r m) P =
        ExtendedLabel ^ initialNumeratorDegree q s l m * ev K _ (binaryWittVariables p K r m) P - (ExtendedLabel - C (frobeniusRootMatrix p K m M)) *
          ((∑ i ∈ Finset.range (initialNumeratorDegree q s l m),
              ExtendedLabel ^ i * C (frobeniusRootMatrix p K m M) ^ (initialNumeratorDegree q s l m - 1 - i)) *
            ev K _ (binaryWittVariables p K r m) P) by
      linear_combination (ev K _ (binaryWittVariables p K r m) P) *
          (geom_sum₂_mul ExtendedLabel (C (frobeniusRootMatrix p K m M)) (initialNumeratorDegree q s l m))]
    refine Z.sub_mem hLK (hWeightThreshold ?_ (Submodule.mul_mem_mul h4 (mul_mem_weightAtMost hPowerSumMem hEvalWeight)))
    nlinarith [mul_le_mul_of_nonneg_right
        (show (1 : ℝ) ≤ 2 * (stageWeightConstant q r m + (m + 1) * q) by nlinarith) hD0]
  have hRootPowNeZero : frobeniusRootMatrix p K m M ^ initialNumeratorDegree q s l m ≠ 0 := pow_ne_zero _ (hM.map (frobeniusRootMatrix p K m)).ne_zero
  rw [show ev K _ (binaryWittVariables p K r m) P = (frobeniusRootMatrix p K m M ^ initialNumeratorDegree q s l m)⁻¹ •
      (C (frobeniusRootMatrix p K m M) ^ initialNumeratorDegree q s l m * ev K _ (binaryWittVariables p K r m) P) by
    rw [← C_pow, C_mul', inv_smul_smul₀ hRootPowNeZero]]
  exact Z.smul_mem _ hRootPowMulEvalMemZ

end ArithmeticCore.NumberFields.CoordDual.MonicPolynomialData
