/- Reading edition
Collects monotonicity, product and geometric-sum lemmas for weight-bounded submodules,
Frobenius-lift evaluation identities and a numeric parameter inequality, combining them to
prove the second-stage implication chain.
-/

module
public import P.Arithmetic.S.StageImplicationChains
import P.Arithmetic.W.WittPolynomialEvaluationWeight
import P.Arithmetic.I.InterpolatedProductDegreeBounds

public section

noncomputable section
namespace ArithmeticCore.Gadget.MonicPolynomialData
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.HeightElimination ArithmeticCore.Gadget

namespace AuxiliaryPolynomialReduction2

section ImportedGeneralCase
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem mem_weight_at_most_of_le24 {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') {Q : CoordPolynomial K dep} (hQ : Q ∈ weightAtMost p dep K ω γ) :
    Q ∈ weightAtMost p dep K ω γ' :=
  mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 hQ a ha).trans h

theorem algebra_map_mem_weight_zero (ω : ι → ℝ) (c : K) : algebraMap K (CoordPolynomial K dep) c ∈ weightAtMost p dep K ω 0 := by
  have h := pow_mem_weight_le (Submodule.zero_mem (weightAtMost p dep K ω 0)) 0
  rw [pow_zero, Nat.cast_zero, zero_mul] at h
  rw [Algebra.algebraMap_eq_smul_one]
  exact Submodule.smul_mem _ _ h

theorem relax_product_weight_bound (N : Submodule K (CoordPolynomial K dep)) {c c' : ℝ} (h : c ≤ c') {x : CoordPolynomial K dep}
    (hx : x ∈ N * weightAtMost p dep K 1 c) : x ∈ N * weightAtMost p dep K 1 c' :=
  Submodule.mul_le.2 (fun _ hu _ hWitness => Submodule.mul_mem_mul hu (mem_weight_at_most_of_le24 h hWitness)) hx

omit [Fact p.Prime] in
theorem mem_sup_mul_weightAtMost (N N' : Submodule K (CoordPolynomial K dep)) {c : ℝ} {x : CoordPolynomial K dep} (hx : x ∈ N * weightAtMost p dep K 1 c) :
    x ∈ (N' ⊔ N) * weightAtMost p dep K 1 c :=
  Submodule.mul_le.2 (fun _ hu _ hWitness => Submodule.mul_mem_mul (Submodule.mem_sup_right hu) hWitness) hx

theorem mul_mem_submodule_mul_weight_at_most4 (N : Submodule K (CoordPolynomial K dep)) {c c' : ℝ} {x y : CoordPolynomial K dep}
    (hx : x ∈ N * weightAtMost p dep K 1 c) (hy : y ∈ weightAtMost p dep K 1 c') : x * y ∈ N * weightAtMost p dep K 1 (c + c') := by
  have h : N * weightAtMost p dep K 1 c * weightAtMost p dep K 1 c' ≤ N * weightAtMost p dep K 1 (c + c') := by
    rw [mul_assoc]
    exact Submodule.mul_le.2 fun u hu v hWitness =>
      Submodule.mul_mem_mul hu (Submodule.mul_le.2 (fun f hf g hg => mul_mem_weightAtMost hf hg) hWitness)
  exact h (Submodule.mul_mem_mul hx hy)

theorem geometric_sum_mem_weightAtMost {x y : CoordPolynomial K dep} {c : ℝ} (hc : 0 ≤ c) (hx : x ∈ weightAtMost p dep K 1 c)
    (hy : y ∈ weightAtMost p dep K 1 c) (n : ℕ) :
    ∑ i ∈ Finset.range n, x ^ i * y ^ (n - 1 - i) ∈ weightAtMost p dep K 1 (n * c) := by
  refine Submodule.sum_mem _ fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  refine mem_weight_at_most_of_le24 ?_ (mul_mem_weightAtMost (pow_mem_weight_le hx i) (pow_mem_weight_le hy (n - 1 - i)))
  have h : (i : ℝ) + ((n - 1 - i : ℕ) : ℝ) ≤ n := by
    rw [← Nat.cast_add]
    exact Nat.cast_le.2 (by omega)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right h hc

end ImportedGeneralCase

section WeightedSpanSection
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem mem_span_pow_sup_mul_weight {N : Submodule K (CoordPolynomial K dep)} {a z b φ ψ CoordinateFamily E : CoordPolynomial K dep} {s : K} (hs : s ≠ 0)
    {K' G g : ℕ} {c Ψ : ℝ} (hΨ : 0 ≤ Ψ)
    (ha : a ∈ weightAtMost p dep K 1 1) (hz : z ∈ weightAtMost p dep K 1 1) (hb : b ∈ weightAtMost p dep K 1 1)
    (hφ : φ ∈ weightAtMost p dep K 1 1) (hψ : ψ ∈ weightAtMost p dep K 1 Ψ) (hWittWeight : CoordinateFamily ∈ weightAtMost p dep K 1 c)
    (hzb : z * b - algebraMap K (CoordPolynomial K dep) s ∈ N) (hφψ : φ - a ^ K' * ψ ∈ N)
    (hx : a ^ (K' * G) * E - b ^ g * CoordinateFamily ∈ N * weightAtMost p dep K 1 c)
    (hE : E ∈ (Submodule.span K {ψ ^ G} ⊔ N) * weightAtMost p dep K 1 c) :
    CoordinateFamily ∈ (Submodule.span K {φ ^ G} ⊔ N) * weightAtMost p dep K 1 (c + 2 * g + K' * G + G * (K' + Ψ + 1)) := by
  rw [Submodule.sup_mul] at hE
  obtain ⟨y, hy, e, he, rfl⟩ := Submodule.mem_sup.1 hE
  obtain ⟨d, hd, rfl⟩ := Submodule.mem_span_singleton_mul.1 hy
  set x := algebraMap K (CoordPolynomial K dep) s with hxs
  set B : ℝ := c + 2 * g + K' * G + G * (K' + Ψ + 1) with hB
  have hKMulGNonneg : (0 : ℝ) ≤ K' * G := by positivity
  have hGMulSumNonneg : (0 : ℝ) ≤ G * (K' + Ψ + 1) := by positivity
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hGeomX := geom_sum₂_mul x (z * b) g
  have hGeomA := geom_sum₂_mul (a ^ K' * ψ) φ G
  set S₁ := ∑ i ∈ Finset.range g, x ^ i * (z * b) ^ (g - 1 - i)
  set S₂ := ∑ i ∈ Finset.range G, (a ^ K' * ψ) ^ i * φ ^ (G - 1 - i)
  have hsplit : x ^ g * CoordinateFamily = (z * b - x) * -(S₁ * CoordinateFamily) + -((a ^ (K' * G) * (ψ ^ G * d + e) - b ^ g * CoordinateFamily) * z ^ g) +
      e * (z ^ g * a ^ (K' * G)) + (φ - a ^ K' * ψ) * -(S₂ * (z ^ g * d)) + φ ^ G * (z ^ g * d) := by
    rw [pow_mul]
    linear_combination (-CoordinateFamily) * hGeomX - (z ^ g * d) * hGeomA
  have hInvScale : CoordinateFamily = (s ^ g)⁻¹ • (x ^ g * CoordinateFamily) := by
    rw [Algebra.smul_def, ← mul_assoc, hxs, ← map_pow, ← map_mul, inv_mul_cancel₀ (pow_ne_zero g hs), map_one,
      one_mul]
  have hx0 : x ∈ weightAtMost p dep K 1 2 := mem_weight_at_most_of_le24 (by norm_num) (algebra_map_mem_weight_zero 1 s)
  have hMulMem5 : z * b ∈ weightAtMost p dep K 1 2 := by
    have := mul_mem_weightAtMost hz hb
    norm_num at this
    exact this
  have hzPowMem : z ^ g ∈ weightAtMost p dep K 1 g := by simpa using pow_mem_weight_le hz g
  have haK : a ^ (K' * G) ∈ weightAtMost p dep K 1 (K' * G) := by simpa using pow_mem_weight_le ha (K' * G)
  have hC : (0 : ℝ) ≤ K' + Ψ + 1 := by positivity
  have hAPowMem : a ^ K' * ψ ∈ weightAtMost p dep K 1 (K' + Ψ + 1) :=
    by
    have h1 : a ^ K' ∈ weightAtMost p dep K 1 K' := by simpa using pow_mem_weight_le ha K'
    exact mem_weight_at_most_of_le24 (by linarith) (mul_mem_weightAtMost h1 hψ)
  have hφ' : φ ∈ weightAtMost p dep K 1 (K' + Ψ + 1) := mem_weight_at_most_of_le24 (by linarith [Nat.cast_nonneg (α := ℝ) K']) hφ
  rw [hInvScale, hsplit]
  refine Submodule.smul_mem _ _ (add_mem (add_mem (add_mem (add_mem ?_ ?_) ?_) ?_) ?_)
  · refine mem_sup_mul_weightAtMost _ _ (Submodule.mul_mem_mul hzb (mem_weight_at_most_of_le24 ?_ (neg_mem (mul_mem_weightAtMost
      (geometric_sum_mem_weightAtMost (by norm_num) hx0 hMulMem5 g) hWittWeight))))
    linarith
  · exact mem_sup_mul_weightAtMost _ _ (neg_mem (relax_product_weight_bound _ (by linarith) (mul_mem_submodule_mul_weight_at_most4 _ hx hzPowMem)))
  · exact mem_sup_mul_weightAtMost _ _ (relax_product_weight_bound _ (by linarith) (mul_mem_submodule_mul_weight_at_most4 _ he (mul_mem_weightAtMost hzPowMem haK)))
  · refine mem_sup_mul_weightAtMost _ _ (Submodule.mul_mem_mul hφψ (mem_weight_at_most_of_le24 ?_ (neg_mem (mul_mem_weightAtMost
      (geometric_sum_mem_weightAtMost hC hAPowMem hφ' G) (mul_mem_weightAtMost hzPowMem hd)))))
    linarith
  · exact Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
      (mem_weight_at_most_of_le24 (by linarith) (mul_mem_weightAtMost hzPowMem hd))

end WeightedSpanSection

section WittWeightSection
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

omit [Fact p.Prime] in
theorem ev_wittVariablePair_frobeniusLift (h : MvPolynomial (Fin 2) K) :
    ev K _ (wittVariablePair p K r m) (wittFrobeniusSubstitution p (constantDepth 2 (m + 1)) K h) =
      wittFrobeniusSubstitution p (auxVarDepth r m) K (aeval ![X Constraint.denominatorVar, X Constraint.numeratorVar] h) := by
  have e : (ev K _ (wittVariablePair p K r m)).comp (wittFrobeniusSubstitution p (constantDepth 2 (m + 1)) K) =
      (wittFrobeniusSubstitution p (auxVarDepth r m) K).comp (aeval ![(X Constraint.denominatorVar : MvPolynomial (Constraint r) K), X Constraint.numeratorVar]) := by
    have hu : ∀ l : Fin 2, (wittVariables p (constantDepth 2 (m + 1)) K l).coeff 0 = X ⟨(l, 0), Nat.succ_pos m⟩ := fun l => by
      simp only [wittVariables, WittVector.coeff_mk, Nat.succ_pos, dite_true]
    refine algHom_ext fun i => ?_
    fin_cases i <;>
    · simp only [AlgHom.comp_apply, wittFrobeniusSubstitution, aeval_X, map_pow, hu]
      rw [ev]
      erw [aeval_X, aeval_X]
      rfl
  exact DFunLike.congr_fun e h

theorem wittVariablePair_coeff_mem_weight (i : Fin 2) {j : ℕ} (hj : j ≤ m) :
    (wittVariablePair p K r m i).coeff j ∈ weightAtMost p (auxVarDepth r m) K 1 (1 * (p : ℝ) ^ j / (p : ℝ) ^ m) := by
  have hWitness : j < m + 1 := Nat.lt_succ_of_le hj
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have e : (wittVariablePair p K r m i).coeff j =
      X (⟨(![Constraint.denominatorVar, Constraint.numeratorVar] i, j), hWitness⟩ : CoordIndex (auxVarDepth r m)) := by
    fin_cases i <;> simp [wittVariablePair, wittVariables, hj] <;> rfl
  rw [e]
  refine mem_weightAtMost_iff.2 fun a ha => ?_
  obtain rfl := Finset.mem_singleton.1 (support_monomial_subset ha)
  show indexWeight p 1 (Finsupp.single _ 1) ≤ _
  simp only [indexWeight, Finsupp.weight_apply, Pi.one_apply, one_mul]
  erw [Finsupp.sum_single_index (by simp)]
  simp only [coordWeight, one_smul, auxVarDepth, pow_succ]
  field_simp
  rfl

theorem ev_wittVariablePair_mem_weight {γ : ℝ} {Q : CoordPolynomial K (constantDepth 2 (m + 1))} (hQ : Q ∈ weightAtMost p _ K 1 γ) :
    ev K _ (wittVariablePair p K r m) Q ∈ weightAtMost p (auxVarDepth r m) K 1 γ := by
  simpa using witt_evaluation_weight_bound p K (auxVarDepth r m) m 1 2 (wittVariablePair p K r m) 1 γ Q zero_le_one (fun _ => zero_le_one)
    (fun i j hj => wittVariablePair_coeff_mem_weight i hj) hQ

theorem liftedVariable_mem_weight_one (y : Constraint r) : liftedVariable p K r m y ∈ weightAtMost p (auxVarDepth r m) K 1 1 := by
  have h := InterpolatedProductStep.frobenius_lift_mem_of_total_degree_le (p := p) (dep := auxVarDepth r m) (fun _ => Nat.succ_pos m)
    (X y : MvPolynomial (Constraint r) K) (n := 1) (totalDegree_X _).le
  rw [Nat.cast_one] at h
  exact h

theorem frobeniusLift_auxMonomial_mem_weight :
    wittFrobeniusSubstitution p (auxVarDepth r m) K (auxMonomialProduct K r) ∈ weightAtMost p (auxVarDepth r m) K 1 (((r ^ 2 + 1) * r ^ 2 : ℕ) : ℝ) := by
  refine InterpolatedProductStep.frobenius_lift_mem_of_total_degree_le (fun _ => Nat.succ_pos m) _ ?_
  refine (totalDegree_finsetProd _ _).trans ?_
  have h : ∀ j : Fin (r ^ 2 + 1), (X (Constraint.coordinateSubmodule j) ^ (AuxiliaryTheory.CoordinateModels.PrimeFactorGroups.ex r j - 1) :
      MvPolynomial (Constraint r) K).totalDegree ≤ r ^ 2 := by
    intro j
    rw [totalDegree_X_pow]
    have hj := j.2
    have hr : r ≤ r ^ 2 := Nat.le_self_pow (by norm_num) r
    unfold AuxiliaryTheory.CoordinateModels.PrimeFactorGroups.ex
    split_ifs <;> omega
  refine (Finset.sum_le_sum fun j _ => h j).trans ?_
  simp

end WittWeightSection

section Relations
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {r m q : ℕ}

theorem frobeniusLift_relationPoly_two (K' : ℕ) (g₀ : WittVector p K) (θ : Fin q → WittVector p K) (s₀ n₀ M : WittVector p K) :
    wittFrobeniusSubstitution p (auxVarDepth r m) K (map (frobeniusRootMatrix p K m) (wittRelationPolys p K r K' g₀ θ s₀ n₀ M 2)) =
      liftedVariable p K r m Constraint.zeta * liftedVariable p K r m Constraint.beta - algebraMap K _ (frobeniusRootMatrix p K m s₀) := by
  simp [wittRelationPolys, constraintPolynomial, liftedVariable]

theorem frobeniusLift_relationPoly_three (K' : ℕ) (g₀ : WittVector p K) (θ : Fin q → WittVector p K) (s₀ n₀ M : WittVector p K) :
    wittFrobeniusSubstitution p (auxVarDepth r m) K (map (frobeniusRootMatrix p K m) (wittRelationPolys p K r K' g₀ θ s₀ n₀ M 3)) =
      liftedVariable p K r m Constraint.lead - liftedVariable p K r m Constraint.denominatorVar ^ K' * wittFrobeniusSubstitution p (auxVarDepth r m) K (auxMonomialProduct K r) := by
  simp [wittRelationPolys, constraintPolynomial, liftedVariable, auxMonomialProduct]

end Relations

theorem combined_degree_le_stage_bound {q s l m κ r : ℕ} (hq : 1 ≤ q) (hr : 2 ≤ r) :
    2 * betaWeightDiscount r s l m + numeratorPower q m * initialVanishingOrder s l m +
        initialVanishingOrder s l m * (numeratorPower q m + (r ^ 2 + 1) * r ^ 2 + 1) + κ ≤ stageDegreeBound q r s l m κ := by
  unfold stageDegreeBound
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  have hg : betaWeightDiscount r s l m ≤ baseMultiplicity m * (r * l) :=
    Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _)))
  have hG : initialVanishingOrder s l m ≤ baseMultiplicity m * l := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have hC : 2 * (baseMultiplicity m * l) ≤ depthScaledWeightBound s l m := by
    unfold depthScaledWeightBound auxiliaryDegreeAllowance
    nlinarith [Nat.zero_le (baseMultiplicity m * s)]
  have hrLePow : r ≤ r ^ 4 := Nat.le_self_pow (by norm_num) r
  have hOneLePow : 1 ≤ r ^ 4 := Nat.one_le_pow _ _ (by omega)
  have hΨ : (r ^ 2 + 1) * r ^ 2 ≤ 2 * r ^ 4 := by nlinarith [Nat.one_le_pow 2 r (by omega)]
  have h1 : 2 * betaWeightDiscount r s l m ≤ r ^ 4 * depthScaledWeightBound s l m := by
    calc 2 * betaWeightDiscount r s l m ≤ r * (2 * (baseMultiplicity m * l)) := by nlinarith
      _ ≤ r ^ 4 * depthScaledWeightBound s l m := Nat.mul_le_mul hrLePow hC
  have h2 : initialVanishingOrder s l m * ((r ^ 2 + 1) * r ^ 2) ≤ r ^ 4 * depthScaledWeightBound s l m := by
    calc initialVanishingOrder s l m * ((r ^ 2 + 1) * r ^ 2) ≤ baseMultiplicity m * l * (2 * r ^ 4) := Nat.mul_le_mul hG hΨ
      _ = r ^ 4 * (2 * (baseMultiplicity m * l)) := by ring
      _ ≤ r ^ 4 * depthScaledWeightBound s l m := Nat.mul_le_mul_left _ hC
  have h3 : initialVanishingOrder s l m ≤ r ^ 4 * depthScaledWeightBound s l m :=
    (hG.trans (by omega)).trans (Nat.le_mul_of_pos_left _ hOneLePow)
  set Y := numeratorPower q m + depthScaledWeightBound s l m + initialNumeratorDegree q s l m + stageVanishingOrder 1 q s l m κ (1 + 1) with hY
  have hY' : stageVanishingOrder 1 q s l m κ (1 + 1) = 64 * (initialNumeratorDegree q s l m + κ + 1) := by
    simp [stageVanishingOrder, successorOrderBase]
  have hqr : 1 ≤ q * r ^ 4 := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have hScaledLe : r ^ 4 * depthScaledWeightBound s l m ≤ q * r ^ 4 * Y :=
    calc r ^ 4 * depthScaledWeightBound s l m ≤ q * r ^ 4 * depthScaledWeightBound s l m := by nlinarith
      _ ≤ q * r ^ 4 * Y := Nat.mul_le_mul_left _ (by omega)
  have hBudgetLe : initialNumeratorDegree q s l m + κ ≤ q * r ^ 4 * Y := (show initialNumeratorDegree q s l m + κ ≤ Y by omega).trans (Nat.le_mul_of_pos_left _ hqr)
  have hA : numeratorPower q m * initialVanishingOrder s l m = initialNumeratorDegree q s l m := rfl
  have e : initialVanishingOrder s l m * (numeratorPower q m + (r ^ 2 + 1) * r ^ 2 + 1) =
      initialNumeratorDegree q s l m + initialVanishingOrder s l m * ((r ^ 2 + 1) * r ^ 2) + initialVanishingOrder s l m := by
    rw [← hA]; ring
  rw [hA, e, show annihilatingPolynomialDegreeBound 1 q r s l m κ = 100 * (q * r ^ 4 * Y) by unfold annihilatingPolynomialDegreeBound; ring]
  omega

end AuxiliaryPolynomialReduction2

open AuxiliaryPolynomialReduction2 in
theorem second_stage_implication_proof : AuxiliaryPolynomialReduction2 := by
  intro hFirstInput hSecondArg hRoot hRootAux4 hFamilyAux17 hWittAux hSixthAux hPAux3 hSat hSecondInput hEvalEq hHeightEst q s l m κ r k hq hr hl hk
    p _ K _ _ g₀ θ s₀ n₀ M hg₀ hθ hs₀ hn₀ hM h δ _ hδ hO
  classical
  set I := relationSubmodule2 p K r m k (wittRelationPolys p K r (numeratorPower q m) g₀ θ s₀ n₀ M)
  set parameterBound := stageDegreeBound q r s l m κ
  set w := frobeniusWeight2 p (constantDepth 2 (m + 1))
  have hcap := combined_degree_le_stage_bound (s := s) (l := l) (m := m) (κ := κ) hq hr
  have hSumBound : (parameterBound : ℝ) + 2 * (betaWeightDiscount r s l m : ℕ) + (numeratorPower q m : ℕ) * (initialVanishingOrder s l m : ℕ) +
      (initialVanishingOrder s l m : ℕ) * ((numeratorPower q m : ℕ) + (((r ^ 2 + 1) * r ^ 2 : ℕ) : ℝ) + 1) + κ ≤ 2 * parameterBound := by
    have h := (Nat.cast_le (α := ℝ)).2 hcap
    push_cast at h ⊢
    linarith
  have hOneLeK : 1 ≤ k := by
    refine le_trans ?_ hk
    unfold annihilatingPolynomialDegreeBound numeratorPower
    exact Nat.one_le_iff_ne_zero.2 (by simp; omega)
  have hzb : liftedVariable p K r m Constraint.zeta * liftedVariable p K r m Constraint.beta - algebraMap K _ (frobeniusRootMatrix p K m s₀) ∈ I := by
    rw [← frobeniusLift_relationPoly_two (numeratorPower q m) g₀ θ s₀ n₀ M]
    exact hHeightEst p K r m k _ 2 hOneLeK
  have hφψ : liftedVariable p K r m Constraint.lead -
      liftedVariable p K r m Constraint.denominatorVar ^ numeratorPower q m * wittFrobeniusSubstitution p (auxVarDepth r m) K (auxMonomialProduct K r) ∈ I := by
    rw [← frobeniusLift_relationPoly_three (numeratorPower q m) g₀ θ s₀ n₀ M]
    exact hHeightEst p K r m k _ 3 hOneLeK
  have hs : frobeniusRootMatrix p K m s₀ ≠ 0 := (hs₀.map (frobeniusRootMatrix p K m)).ne_zero
  have hPolynomialEstimate : ∀ P' : CoordPolynomial K (constantDepth 2 (m + 1)), P' ∈ rootConstraintSpace p K m θ (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s →
      ∀ N₀, P'.IsWeightedHomogeneous w N₀ → ∃ CoordinateFamily : CoordPolynomial K (auxVarDepth r m),
        liftedVariable p K r m Constraint.denominatorVar ^ initialNumeratorDegree q s l m * ev K _ (wittVariablePair p K r m) P' -
            liftedVariable p K r m Constraint.beta ^ betaWeightDiscount r s l m * CoordinateFamily ∈ I * weightAtMost p (auxVarDepth r m) K 1 (parameterBound : ℝ) ∧
          CoordinateFamily ∈ weightAtMost p (auxVarDepth r m) K 1 (2 * parameterBound : ℝ) ∧
          (∀ τ : Constraint r → ℝ, (∀ x, 0 ≤ τ x) →
            CoordinateFamily ∈ weightAtMost p (auxVarDepth r m) K τ
              ((initialNumeratorDegree q s l m + auxiliaryDegreeAllowance s l m) * binaryWeightBound q r τ - betaWeightDiscount r s l m * τ Constraint.beta)) ∧
          CoordinateFamily ∈ (Submodule.span K {liftedVariable p K r m Constraint.lead ^ initialVanishingOrder s l m} ⊔ I) *
            weightAtMost p (auxVarDepth r m) K 1 (2 * parameterBound : ℝ) := by
    intro P' hP' N₀ hN₀
    obtain ⟨CoordinateFamily, hx, hWittWeight, hτ⟩ := hSecondInput hFirstInput hSecondArg hRoot hRootAux4 hFamilyAux17 hWittAux hPAux3 q s l m κ r k hq hr hl hk p K
      g₀ θ s₀ n₀ M hg₀ hθ hs₀ hn₀ hM P' N₀ hP' hN₀
    have hE := hEvalEq hFirstInput hSecondArg hRoot hRootAux4 hSixthAux hPAux3 q s l m κ r k hq hr hl hk p K g₀ θ s₀ n₀ M hg₀ hθ hs₀ hn₀
      hM P' N₀ hP' hN₀
    have hc0 : (0 : ℝ) ≤ parameterBound := Nat.cast_nonneg _
    refine ⟨CoordinateFamily, hx, mem_weight_at_most_of_le24 (by linarith) hWittWeight, hτ, ?_⟩
    exact relax_product_weight_bound _ (by linarith) (mem_span_pow_sup_mul_weight (K' := numeratorPower q m) (G := initialVanishingOrder s l m)
      (g := betaWeightDiscount r s l m) hs (Nat.cast_nonneg _) (liftedVariable_mem_weight_one _) (liftedVariable_mem_weight_one _) (liftedVariable_mem_weight_one _) (liftedVariable_mem_weight_one _)
      frobeniusLift_auxMonomial_mem_weight hWittWeight hzb hφψ hx hE)
  obtain ⟨n, f, hSpanTerms, hsum⟩ := Submodule.mem_span_set'.1 hO
  choose P hP A hA hA3 using fun i => (hSpanTerms i).2
  set S : Finset ℕ := Finset.univ.biUnion fun i => (P i).support.image (Finsupp.weight w)
  have hComponentSum : ∀ i, ∑ N ∈ S, weightedHomogeneousComponent w N (P i) = P i := by
    intro i
    conv_rhs => rw [← finsum_weightedHomogeneousComponent w (P i)]
    refine (finsum_eq_sum_of_support_subset _ fun N hN => ?_).symm
    by_contra hNotMem38
    refine hN (weightedHomogeneousComponent_eq_zero_of_notMem w (P i) N fun h' => hNotMem38 ?_)
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, h'⟩
  choose CoordinateFamily hWittWeight using fun x : Fin n × S => hPolynomialEstimate _ (hSat _ _ _ _ _ _ _ _ _ _ (x.2 : ℕ) (hP x.1)) _
    (weightedHomogeneousComponent_isWeightedHomogeneous (x.2 : ℕ) (P x.1))
  set A' : Fin n × S → CoordPolynomial K (auxVarDepth r m) := fun x => f x.1 • ev K _ (wittVariablePair p K r m) (A x.1) with hAPrimeDef2
  have hA' : ∀ x, A' x ∈ weightAtMost p (auxVarDepth r m) K 1 κ := fun x =>
    Submodule.smul_mem _ _ (ev_wittVariablePair_mem_weight (mem_weight_at_most_of_le24 (Nat.cast_le.2 hδ) (hA x.1)))
  have hPowerProductBound : liftedVariable p K r m Constraint.denominatorVar ^ initialNumeratorDegree q s l m *
      wittFrobeniusSubstitution p (auxVarDepth r m) K (aeval ![X Constraint.denominatorVar, X Constraint.numeratorVar] h) =
      ∑ x : Fin n × S, liftedVariable p K r m Constraint.denominatorVar ^ initialNumeratorDegree q s l m *
        ev K _ (wittVariablePair p K r m) (weightedHomogeneousComponent w (x.2 : ℕ) (P x.1)) * A' x := by
    rw [← ev_wittVariablePair_frobeniusLift, ← hsum, map_sum, Finset.mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, hA3 i, map_mul]
    conv_lhs => rw [← hComponentSum i]
    rw [map_sum, Finset.sum_mul, Finset.smul_sum, Finset.mul_sum, ← Finset.sum_coe_sort S]
    refine Finset.sum_congr rfl fun N _ => ?_
    simp only [hAPrimeDef2, Algebra.smul_def]
    ring
  have hdiff : liftedVariable p K r m Constraint.denominatorVar ^ initialNumeratorDegree q s l m *
      wittFrobeniusSubstitution p (auxVarDepth r m) K (aeval ![X Constraint.denominatorVar, X Constraint.numeratorVar] h) -
      ∑ x : Fin n × S, liftedVariable p K r m Constraint.beta ^ betaWeightDiscount r s l m * CoordinateFamily x * A' x ∈
        I * weightAtMost p (auxVarDepth r m) K 1 (2 * parameterBound : ℝ) := by
    rw [hPowerProductBound, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun x _ => ?_
    rw [← sub_mul]
    have hκ := (Nat.cast_le (α := ℝ)).2 (le_trans (Nat.le_add_left κ _) hcap)
    exact relax_product_weight_bound _ (by linarith) (mul_mem_submodule_mul_weight_at_most4 _ (hWittWeight x).1 (hA' x))
  set e := (Fintype.equivFin (Fin n × S)).symm
  refine ⟨Fintype.card (Fin n × S), fun j => CoordinateFamily (e j), fun j => A' (e j), ?_, fun j =>
    ⟨hA' (e j), (hWittWeight (e j)).2.1, (hWittWeight (e j)).2.2.1, (hWittWeight (e j)).2.2.2⟩⟩
  convert hdiff using 2
  exact Equiv.sum_comp e (fun x => liftedVariable p K r m Constraint.beta ^ betaWeightDiscount r s l m * CoordinateFamily x * A' x)

end ArithmeticCore.Gadget.MonicPolynomialData
