/- Reading edition
Defines auxiliary Witt evaluations and perturbations, proves weight bounds for ordinary
and truncated derivative evaluations, and establishes Teichmüller scaling for weighted
homogeneous polynomials.
-/

import P.Arithmetic.W.WittBinaryFormSplittingCriterion
import P.Arithmetic.B.BinaryFormOmittedFactorDecomposition

section

noncomputable section
namespace ArithmeticCore.SquarefreeHomogeneousForm.MonicPolynomialData
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.HeightElimination
    ArithmeticCore.SquarefreeHomogeneousForm

abbrev auxVarDepth (r m : ℕ) : Constraint r → ℕ := fun _ => m + 1

def frobeniusRootMatrix (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (m : ℕ) : WittVector p K →+* K :=
  (iterateFrobenius K p m).comp (WittVector.constantCoeff)

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d r m : ℕ)

def evaluatedRelations (ρ : Fin 5 → MvPolynomial (Constraint r) (WittVector p K)) :
    CoordinateFamily p (Fin 5) (CoordPolynomial K (auxVarDepth r m)) :=
  fun j => eval₂ (WittVector.map (C : K →+* CoordPolynomial K (auxVarDepth r m))) (wittVariables p (auxVarDepth r m) K) (ρ j)

end

section Approximation3
variable (K : Type) [Field K] (d r : ℕ)

def evalCopyForm (h : Fin d → MvPolynomial (Fin 2) K) (i : Fin d) :
    MvPolynomial (Constraint r × Fin d) K :=
  aeval ![X (Constraint.denominatorVar, i), X (Constraint.numeratorVar, i)] (h i)

def copiedBezoutRelation (c : K) (i : Fin d) : MvPolynomial (Constraint r × Fin d) K :=
  X (Constraint.bezoutFirst, i) * X (Constraint.denominatorVar, i) + X (Constraint.bezoutSecond, i) * X (Constraint.numeratorVar, i) - C c

end Approximation3

end ArithmeticCore.SquarefreeHomogeneousForm.MonicPolynomialData

end

end

section

noncomputable section
namespace ArithmeticCore.SquarefreeHomogeneousForm.MonicPolynomialData
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.HeightElimination
    ArithmeticCore.SquarefreeHomogeneousForm

def wittDegreeWeight (p : ℕ) {ι : Type} (dep : ι → ℕ) : CoordIndex dep → ℕ := fun v => p ^ v.1.2

def lowWeightTaylorSum (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {S : Type} [CommRing S] [Algebra K S] (m : ℕ)
    (P : CoordPolynomial K (constantDepth 2 (m + 1))) (x e : CoordinateFamily p (Fin 2) S) : S :=
  ∑ I ∈ (wittAdditionPullback p (constantDepth 2 (m + 1)) K P).support.filter (fun I => indexWeight p 1 I < 1),
    ev K (constantDepth 2 (m + 1)) x (D p K I P) * ev K (constantDepth 2 (m + 1)) e (monomial I 1)

def RootConstraintClosedUnderWeightedComponents : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m q : ℕ) (θ : Fin q → WittVector p K) (R : ℕ)
      (l T s : ℝ)
    (P : CoordPolynomial K (constantDepth 2 (m + 1))) (N : ℕ), P ∈ rootConstraintSpace p K m θ R l T s →
    weightedHomogeneousComponent (wittDegreeWeight p (constantDepth 2 (m + 1))) N P ∈ rootConstraintSpace p K m θ R l T s

def TeichmullerScaling : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] {ι : Type} (dep : ι → ℕ) (S : Type) [CommRing S]
      [Algebra K S]
    (x : CoordinateFamily p ι S) (c : S) (N : ℕ) (P : CoordPolynomial K dep), P.IsWeightedHomogeneous (wittDegreeWeight p dep) N →
    ev K dep (fun l => WittVector.teichmuller p c * x l) P = c ^ N * ev K dep x P

def BoundedWittInverseNumerator : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] {ι : Type} (dep : ι → ℕ) (m : ℕ)
    (y : WittVector p (CoordPolynomial K dep)), ∃ w : WittVector p (CoordPolynomial K dep),
    WittVector.truncate (m + 1) (y * w) =
        WittVector.truncate (m + 1) (WittVector.teichmuller p (y.coeff 0 ^ (m + 1))) ∧
    (∀ (ω : ι → ℝ) (lam : ℝ), 0 ≤ lam → (∀ l, 0 ≤ ω l) →
      (∀ j ≤ m, y.coeff j ∈ weightAtMost p dep K ω (lam * p ^ j / p ^ m)) →
      ∀ j ≤ m, w.coeff j ∈ weightAtMost p dep K ω (m * lam * p ^ j / p ^ m)) ∧
    ∀ u : CoordIndex dep, (∀ j ≤ m, u ∉ (y.coeff j).vars) → ∀ j ≤ m, u ∉ (w.coeff j).vars

def WittArithmeticWeightBounds : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} (dep : ι → ℕ) (m : ℕ) (ω : ι → ℝ),
      (∀ l, 0 ≤ ω l) →
    (∀ (x y : WittVector p (CoordPolynomial K dep)) (lam mu : ℝ), 0 ≤ lam → 0 ≤ mu →
      (∀ j ≤ m, x.coeff j ∈ weightAtMost p dep K ω (lam * p ^ j / p ^ m)) →
      (∀ j ≤ m, y.coeff j ∈ weightAtMost p dep K ω (mu * p ^ j / p ^ m)) → ∀ j ≤ m,
        (x * y).coeff j ∈ weightAtMost p dep K ω ((lam + mu) * p ^ j / p ^ m) ∧
        (x + y).coeff j ∈ weightAtMost p dep K ω (max lam mu * p ^ j / p ^ m) ∧
        (x - y).coeff j ∈ weightAtMost p dep K ω (max lam mu * p ^ j / p ^ m)) ∧
    (∀ (c : CoordPolynomial K dep) (lam : ℝ), 0 ≤ lam → c ∈ weightAtMost p dep K ω (lam / p ^ m) →
      ∀ j ≤ m, (WittVector.teichmuller p c).coeff j ∈ weightAtMost p dep K ω (lam * p ^ j / p ^ m)) ∧
    (∀ (c : WittVector p K) (j : ℕ), (WittVector.map (C : K →+* CoordPolynomial K dep) c).coeff j ∈ weightAtMost p dep
        K ω 0) ∧
    ∀ l, dep l = m + 1 → ∀ j ≤ m, (wittVariables p dep K l).coeff j ∈ weightAtMost p dep K ω (ω l * p ^ j / p ^ m)

def WittEvaluationWeightBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} (dep : ι → ℕ) (m : ℕ) (ω : ι → ℝ) (n : ℕ)
    (x : CoordinateFamily p (Fin n) (CoordPolynomial K dep)) (Λ D' : ℝ) (Q : CoordPolynomial K (constantDepth n (m + 1))),
        0 ≤ Λ → (∀ l, 0 ≤ ω l) →
    (∀ i, ∀ j ≤ m, (x i).coeff j ∈ weightAtMost p dep K ω (Λ * p ^ j / p ^ m)) → Q ∈ weightAtMost p _ K 1 D' →
    ev K (constantDepth n (m + 1)) x Q ∈ weightAtMost p dep K ω (Λ * D')

def LowWeightTaylorWeightBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} (dep : ι → ℕ) (m : ℕ) (ω : ι → ℝ)
    (P : CoordPolynomial K (constantDepth 2 (m + 1))) (x e : CoordinateFamily p (Fin 2) (CoordPolynomial K dep))
        (Λ D' : ℝ), 0 ≤ Λ → (∀ l, 0 ≤ ω l) →
    (∀ i, ∀ j ≤ m, (x i).coeff j ∈ weightAtMost p dep K ω (Λ * p ^ j / p ^ m) ∧
      (e i).coeff j ∈ weightAtMost p dep K ω (Λ * p ^ j / p ^ m)) →
    P ∈ weightAtMost p _ K 1 D' → lowWeightTaylorSum p K m P x e ∈ weightAtMost p dep K ω (Λ * D')

end ArithmeticCore.SquarefreeHomogeneousForm.MonicPolynomialData

end

end

section

noncomputable section
namespace ArithmeticCore.SquarefreeHomogeneousForm.MonicPolynomialData
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.HeightElimination
    ArithmeticCore.SquarefreeHomogeneousForm

def boundedMonomialDecomposition : Prop :=
  ∀ (K : Type) [Field K] (d r : ℕ) (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (G : ℕ)
      (c : K) (i : Fin d),
    h i ≠ 0 → (h i).IsHomogeneous (δ i) → c ≠ 0 →
    ∃ Q₁ Q₂ Q₃ : MvPolynomial (Constraint r × Fin d) K,
      Q₁.totalDegree ≤ 2 * G ∧ Q₂.totalDegree ≤ G + δ i ∧ Q₃.totalDegree ≤ 2 * G + δ i ∧
      C c ^ G * X (Constraint.denominatorVar, i) ^ δ i =
        evalCopyForm K d r h i * Q₁ + X (Constraint.denominatorVar, i) ^ G * Q₂ + copiedBezoutRelation K d r c i * Q₃

end ArithmeticCore.SquarefreeHomogeneousForm.MonicPolynomialData

end

end

section

noncomputable section
namespace ArithmeticCore.SquarefreeHomogeneousForm.MonicPolynomialData
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.HeightElimination
    ArithmeticCore.SquarefreeHomogeneousForm

def stageDegreeBound (q r s l m κ : ℕ) : ℕ := annihilatingPolynomialDegreeBound 1 q r s l m κ / 16

end ArithmeticCore.SquarefreeHomogeneousForm.MonicPolynomialData

end

end

section

noncomputable section
namespace ArithmeticCore.SquarefreeHomogeneousForm.MonicPolynomialData
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

namespace WittEvaluationWeightBound

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ}

theorem mem_weight_at_most_of_le23 {γ γ' : ℝ} (h : γ ≤ γ') {Q : CoordPolynomial K dep} (hQ : Q ∈ weightAtMost p dep K ω γ) :
    Q ∈ weightAtMost p dep K ω γ' :=
  mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 hQ a ha).trans h

theorem prod_pow_mem_weight_at_most {σ : Type} (s : Finset σ) (f : σ → CoordPolynomial K dep) (a : σ → ℕ) (c : σ → ℝ)
    (hf : ∀ v ∈ s, f v ∈ weightAtMost p dep K ω (c v)) :
    ∏ v ∈ s, f v ^ a v ∈ weightAtMost p dep K ω (∑ v ∈ s, (a v : ℝ) * c v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using pow_mem_weight_le (p := p) (ω := ω) (γ := 0) (Q := (0 : CoordPolynomial K dep)) (zero_mem _) 0
  | insert v s hWitness ih =>
    rw [Finset.prod_insert hWitness, Finset.sum_insert hWitness]
    exact mul_mem_weightAtMost (pow_mem_weight_le (hf v (Finset.mem_insert_self v s)) _)
      (ih fun w hw => hf w (Finset.mem_insert_of_mem hw))

theorem coord_weight_constant_depth {n m : ℕ} (v : CoordIndex (constantDepth n (m + 1))) : coordWeight p v =
    (p : ℝ) ^ v.1.2 / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [coordWeight]
  simp only [constantDepth]
  rw [pow_succ, pow_succ, mul_div_mul_right _ _ hp]

theorem monomial_weight_constant_depth {n m : ℕ} (a : WittMultiIndex (constantDepth n (m + 1))) :
    indexWeight p 1 a = ∑ v ∈ a.support, (a v : ℝ) * ((p : ℝ) ^ v.1.2 / (p : ℝ) ^ m) := by
  simp only [indexWeight, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, Pi.one_apply, one_mul, coord_weight_constant_depth]

end WittEvaluationWeightBound

open WittEvaluationWeightBound in
theorem witt_evaluation_weight_bound : WittEvaluationWeightBound := by
  intro p _ K _ ι dep m ω n x Λ D' Q hΛ _ hx hQ
  classical
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [ev, aeval_monomial, ← Algebra.smul_def, Finsupp.prod]
  refine Submodule.smul_mem _ _ (mem_weight_at_most_of_le23 ?_ (prod_pow_mem_weight_at_most a.support
    (fun v => (x v.1.1).coeff v.1.2) a (fun v => Λ * (p : ℝ) ^ v.1.2 / (p : ℝ) ^ m)
    fun v _ => hx v.1.1 v.1.2 (Nat.lt_succ_iff.1 v.2)))
  calc ∑ v ∈ a.support, (a v : ℝ) * (Λ * (p : ℝ) ^ v.1.2 / (p : ℝ) ^ m) = Λ * indexWeight p 1 a := by
        rw [monomial_weight_constant_depth, Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ => by ring
    _ ≤ Λ * D' := mul_le_mul_of_nonneg_left (mem_weightAtMost_iff.1 hQ a ha) hΛ

end ArithmeticCore.SquarefreeHomogeneousForm.MonicPolynomialData

end

end

noncomputable section
namespace ArithmeticCore.SquarefreeHomogeneousForm.MonicPolynomialData
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

namespace LowWeightTaylorWeightBound

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ}

theorem mem_weight_at_most_of_le24 {γ γ' : ℝ} (hγ : γ ≤ γ') {Q : CoordPolynomial K dep} (hQ : Q ∈ weightAtMost p dep K ω γ) :
    Q ∈ weightAtMost p dep K ω γ' :=
  mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 hQ a ha).trans hγ

theorem index_weight_single3 (m : ℕ) (v : CoordIndex (constantDepth 2 (m + 1))) (k : ℕ) :
    indexWeight p 1 (Finsupp.single v k) = k * ((p : ℝ) ^ v.1.2 / (p : ℝ) ^ m) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [indexWeight, Finsupp.weight_single, nsmul_eq_mul, Pi.one_apply, one_mul, coordWeight]
  congr 1
  simp only [constantDepth, pow_succ]
  field_simp

theorem ev_monomial_mem_weight_at_most (m : ℕ) (x : CoordinateFamily p (Fin 2) (CoordPolynomial K dep)) (Λ : ℝ)
    (hx : ∀ i, ∀ j ≤ m, (x i).coeff j ∈ weightAtMost p dep K ω (Λ * p ^ j / p ^ m))
    (a : WittMultiIndex (constantDepth 2 (m + 1))) :
    ev K (constantDepth 2 (m + 1)) x (monomial a 1) ∈ weightAtMost p dep K ω (Λ * indexWeight p 1 a) := by
  induction a using Finsupp.induction with
  | zero =>
    have h := pow_mem_weight_le (Submodule.zero_mem (weightAtMost p dep K ω 0)) 0
    rw [pow_zero, Nat.cast_zero, zero_mul] at h
    rw [monomial_zero', C_1, map_one, indexWeight, map_zero, mul_zero]
    exact h
  | single_add v k a _ _ ih =>
    have hWitness : ev K (constantDepth 2 (m + 1)) x (X v) ∈ weightAtMost p dep K ω (Λ * p ^ v.1.2 / p ^ m) := by
      rw [ev, aeval_X]
      exact hx _ _ (Nat.lt_succ_iff.1 v.2)
    have h := mul_mem_weightAtMost (pow_mem_weight_le hWitness k) ih
    rw [← mul_one (1 : K), ← monomial_mul_monomial, ← X_pow_eq_monomial, map_mul, map_pow]
    rw [multiIndexWeight_add, index_weight_single3]
    refine mem_weight_at_most_of_le24 (le_of_eq ?_) h
    ring

theorem ev_mem_weight_at_most_of_coeff_bounds (m : ℕ) (x : CoordinateFamily p (Fin 2) (CoordPolynomial K dep)) (Λ δ : ℝ) (hΛ : 0 ≤ Λ)
    (hx : ∀ i, ∀ j ≤ m, (x i).coeff j ∈ weightAtMost p dep K ω (Λ * p ^ j / p ^ m))
    (Q : CoordPolynomial K (constantDepth 2 (m + 1)))
    (hQ : Q ∈ weightAtMost p _ K 1 δ) : ev K (constantDepth 2 (m + 1)) x Q ∈ weightAtMost p dep K ω (Λ * δ) := by
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hm : monomial a (Q.coeff a) = Q.coeff a • monomial a (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hm, map_smul]
  exact Submodule.smul_mem _ _
    (mem_weight_at_most_of_le24 (mul_le_mul_of_nonneg_left (mem_weightAtMost_iff.1 hQ a ha) hΛ)
        (ev_monomial_mem_weight_at_most m x Λ hx a))

end LowWeightTaylorWeightBound

open LowWeightTaylorWeightBound in
theorem low_weight_taylor_weight_bound : LowWeightTaylorWeightBound := by
  intro p _ K _ ι dep m ω P x e Λ D' hΛ _ hxe hP
  refine Submodule.sum_mem _ fun I _ => ?_
  have h := mul_mem_weightAtMost
    (ev_mem_weight_at_most_of_coeff_bounds m x Λ _ hΛ (fun i j hj => (hxe i j hj).1) _ (deriv_mem_weightedDegLe I hP))
    (ev_mem_weight_at_most_of_coeff_bounds m e Λ _ hΛ (fun i j hj => (hxe i j hj).2) (monomial I 1)
      (mem_weightAtMost_iff.2 fun a ha => by rw [Finset.mem_singleton.1 (support_monomial_subset ha)]))
  rw [← mul_add, sub_add_cancel] at h
  exact h

end ArithmeticCore.SquarefreeHomogeneousForm.MonicPolynomialData

end

section

noncomputable section
namespace ArithmeticCore.SquarefreeHomogeneousForm.MonicPolynomialData
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

namespace TeichmullerScaling

variable (p : ℕ) [Fact p.Prime]

theorem teichmuller_mul_universal_rat :
    WittVector.teichmuller p (X none : MvPolynomial (Option ℕ) ℚ) * WittVector.mk p
        (fun i => X (some i)) =
      WittVector.mk p (fun i => X none ^ p ^ i * X (some i)) := by
  apply (WittVector.ghostMap.bijective_of_invertible p (MvPolynomial (Option ℕ) ℚ)).1
  ext1 n
  simp only [WittVector.ghostMap_apply, map_mul, WittVector.ghostComponent_teichmuller]
  simp only [WittVector.ghostComponent_apply, aeval_wittPolynomial, WittVector.coeff_mk,
      Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hILeN : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [mul_pow, ← pow_mul, ← pow_add, Nat.add_sub_cancel' hILeN]
  ring

theorem teichmuller_mul_universal_int :
    WittVector.teichmuller p (X none : MvPolynomial (Option ℕ) ℤ) * WittVector.mk p
        (fun i => X (some i)) =
      WittVector.mk p (fun i => X none ^ p ^ i * X (some i)) := by
  refine WittVector.map_injective (MvPolynomial.map (Int.castRingHom ℚ))
    (MvPolynomial.map_injective _ Int.cast_injective) ?_
  have hm : ∀ g : ℕ → MvPolynomial (Option ℕ) ℤ,
      WittVector.map (MvPolynomial.map (Int.castRingHom ℚ))
      (WittVector.mk p g) = WittVector.mk p fun i =>
          MvPolynomial.map (Int.castRingHom ℚ) (g i) := by
    intro g; ext i; simp [WittVector.map_coeff]
  rw [map_mul, WittVector.map_teichmuller, map_X, hm, hm]
  simpa using teichmuller_mul_universal_rat p

theorem teichmuller_mul_coeff3 {S : Type} [CommRing S] (c : S) (y : WittVector p S) (j : ℕ) :
    (WittVector.teichmuller p c * y).coeff j = c ^ p ^ j * y.coeff j := by
  let f : MvPolynomial (Option ℕ) ℤ →+* S := eval₂Hom (Int.castRingHom S) fun o => o.elim c y.coeff
  have hy : WittVector.map f (WittVector.mk p fun i => X (some i)) = y := by
    ext i; simp [f, WittVector.map_coeff]
  have h := congrArg (fun z => (WittVector.map f z).coeff j) (teichmuller_mul_universal_int p)
  simp only [map_mul, WittVector.map_teichmuller, hy] at h
  simpa [f, WittVector.map_coeff] using h

theorem aeval_weighted_homogeneous_scale2 {σ K S : Type} [CommRing K] [CommRing S]
    [Algebra K S]
    (w : σ → ℕ) (g : σ → S) (c : S) {N : ℕ} {P : MvPolynomial σ K}
    (hP : P.IsWeightedHomogeneous w N) :
    aeval (fun v => c ^ w v * g v) P = c ^ N * aeval g P := by
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hw : Finsupp.weight w d = N := hP (mem_support_iff.mp hd)
  rw [aeval_monomial, aeval_monomial, ← hw, Finsupp.weight_apply]
  simp only [mul_pow, Finsupp.prod, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum,
    Finsupp.sum, smul_eq_mul]
  simp only [mul_comm (w _) (d _)]
  ring

end TeichmullerScaling

open TeichmullerScaling in
theorem teichmuller_scaling : TeichmullerScaling := by
  intro p _ K _ ι dep S _ _ x c N P hP
  have h := aeval_weighted_homogeneous_scale2 (wittDegreeWeight p dep)
      (fun v : CoordIndex dep => (x v.1.1).coeff v.1.2) c hP
  simp only [ev, wittDegreeWeight] at h ⊢
  have hf : (fun v : CoordIndex dep => (WittVector.teichmuller p c * x v.1.1).coeff v.1.2) =
      fun v => c ^ p ^ v.1.2 * (x v.1.1).coeff v.1.2 :=
    funext fun v => teichmuller_mul_coeff3 p c (x v.1.1) v.1.2
  rw [hf]
  exact h

end ArithmeticCore.SquarefreeHomogeneousForm.MonicPolynomialData

end

end

section

noncomputable section
namespace ArithmeticCore.SquarefreeHomogeneousForm.MonicPolynomialData
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.HeightElimination
    ArithmeticCore.SquarefreeHomogeneousForm

namespace InterpolatedProductStep

theorem frobeniusLift_mem_weight_of_totalDegree_le2 {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ}
    (h0 : ∀ l, 1 ≤ dep l) {K : Type} [Field K] (f : MvPolynomial ι K) {n : ℕ}
    (hf : f.totalDegree ≤ n) :
    wittFrobeniusSubstitution p dep K f ∈ weightAtMost p dep K 1 (n : ℝ) := by
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  refine mem_weightAtMost_iff.2 fun b hb => ?_
  rw [mem_exactWeight_iff.1 (homogeneous_lift_exactWeight (p := p) h0 (isHomogeneous_monomial _ rfl)) b hb]
  exact Nat.cast_le.2 ((le_totalDegree ha).trans hf)

end InterpolatedProductStep

end ArithmeticCore.SquarefreeHomogeneousForm.MonicPolynomialData

end

end
