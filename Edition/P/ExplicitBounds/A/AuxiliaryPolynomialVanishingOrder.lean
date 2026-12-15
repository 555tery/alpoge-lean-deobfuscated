/- Reading edition
Shows matrix actions and twists on Witt variables respect weighted homogeneous components,
isolates a distinguished variable to measure vanishing order through divisibility by
powers of X, and derives existence of the auxiliary polynomial.
-/

import P.ExplicitBounds.A.AuxiliaryPolynomialVanishingSpecs
import P.CoordinateModels.S.SectorMatrixVanishingOrder
import Q.AdditionalResults.A.AuxiliaryPolynomialConstruction
import Q.AdditionalResults.P.PoleOrderFiltrationEstimate
import Q.AdditionalResults.T.TeichmullerScalingAndFilteredWitt
import P.CoordinateModels.W.WittAdditionPullbackVariables
import P.ExplicitBounds.E.ExceptionalMassParameterChoice
section

namespace ArithBounds.SubspaceTheorem2
open MvPolynomial WittAuxiliary WittAuxiliary.AuxPolyConstruction in
private theorem exists_auxPoly_vanishing {n q c m l : ℕ} (h : FiltrationMassBounds.exceptionalMassCondition n (q + 1) c m
    l) (p
    : ℕ) [Fact p.Prime]
    (T : ℕ) (hT : (m + 1) * (m + 2) * p ^ m ≤ T) (k : Type) [Field k] [CharP k p]
    (B' : Fin q → Matrix (Fin n) (Fin n) (WittVector p k)) :
    ∃ P, AuxVar B' m (l * T) ((l + c) * T) T P ∧
      ∀ b i, WeightedOrderAtLeast (copyWeight p i) (l * T) (WittAuxiliary.ev k (act2 (B' b) (WittAuxiliary.wittVariables p k)) P) := by
  classical
  obtain ⟨x, hx0, hx1, hx⟩ := h p (Fact.out : p.Prime).pos T hT
  obtain ⟨u, hu0, hu⟩ := exists_nonzero_solution_of_mass_lt (A := WittAuxiliary.WittMultiIndex n m) (C :=
      Option (Fin q) × Constraint2 p n m l c T)
    (k := k) (fun a => a.wt (linearSlotWeight p)) (fun cc => level2 p n m l c T cc.2) hx0 hx1
    (by rw [tsum_constraint_weights]; simpa [mass2] using hx)
    (fun cc a' => constraintMatrix p n m l c T (cc.1.elim 1 B') cc.2 a')
    (fun cc a' h => constraint_weight_le_of_ne_zero _ cc.2 a' h)
  have hnone : ∀ cc, (u.sum fun a t => t * constraintMatrix p n m l c T (1 : Matrix (Fin n) (Fin n)
      (WittVector p k)) cc a) = 0 := fun cc => hu (none, cc)
  have hsome : ∀ b cc, (u.sum fun a t => t * constraintMatrix p n m l c T (B' b) cc a) = 0 :=
    fun b cc => hu (some b, cc)
  refine ⟨doubleCoverPoly u, ⟨doubleCoverPoly_ne_zero hu0, doubleCoverPoly_supported u, ?_, fun b i =>
      upper_bound_of_constraints (hsome b) i,
    fun b e i0 i => chart_eval_slot_weight_ge (B' b) e i0 i (weighted_order_of_constraints_eq_zero (hsome b) i),
    fun b e i0 => pole_bound_of_constraints (hsome b) e i0⟩, fun b i => weighted_order_of_constraints_eq_zero (hsome b) i⟩
  intro d hd
  obtain ⟨a, rfl⟩ := exists_copyIndex_of_supported (doubleCoverPoly_supported u) hd
  have hWtBound : ∀ i, a.wt (copyWeight p i) ≤ (l + c) * T := fun i => by
    have := upper_bound_of_constraints hnone i (copyIndex a) (by rwa [arithmeticAction_one_apply, ev_witt_variables])
    rwa [weight_copyIndex] at this
  rw [weight_copyIndex, wt_slotVectorWeight_eq_sum]
  calc ∑ i, a.wt (copyWeight p i) ≤ ∑ _i : Fin n, (l + c) * T := Finset.sum_le_sum fun i _ => hWtBound i
    _ = n * ((l + c) * T) := by simp

end ArithBounds.SubspaceTheorem2

noncomputable section
namespace ArithBounds.SubspaceTheorem2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

section Grading
variable {σ τ K : Type} [CommRing K] {M : Type} [AddCommMonoid M]

private theorem aeval_is_weighted_homogeneous {w : σ → M} {w' : τ → M} {g : σ → MvPolynomial τ K}
    (hg : ∀ v, (g v).IsWeightedHomogeneous w' (w v)) {R : MvPolynomial σ K} {n : M}
    (hR : R.IsWeightedHomogeneous w n) : (aeval g R).IsWeightedHomogeneous w' n := by
  classical
  rw [R.as_sum, map_sum]
  refine IsWeightedHomogeneous.sum _ _ _ fun a ha => ?_
  rw [aeval_monomial, algebraMap_eq, ← hR (mem_support_iff.1 ha), Finsupp.weight_apply, Finsupp.sum]
  refine IsWeightedHomogeneous.C_mul ?_ _
  rw [Finsupp.prod]
  exact IsWeightedHomogeneous.prod _ _ _ fun v _ => (hg v).pow _

private theorem aeval_weightedHomogeneousComponent {w : σ → M} {w' : τ → M} {g : σ → MvPolynomial
    τ K}
    (hg : ∀ v, (g v).IsWeightedHomogeneous w' (w v)) (n : M) (R : MvPolynomial σ K) :
    aeval g (weightedHomogeneousComponent w n R) = weightedHomogeneousComponent w' n (aeval g
        R) := by
  classical
  refine MvPolynomial.induction_on' R (fun a c => ?_) (fun R S hR hS => ?_)
  · have h₁ := isWeightedHomogeneous_monomial w a c (rfl : Finsupp.weight w a = _)
    have h₂ := aeval_is_weighted_homogeneous hg h₁
    rw [weightedHomogeneousComponent_of_mem h₁, weightedHomogeneousComponent_of_mem h₂]
    split_ifs <;> simp
  · simp only [map_add, hR, hS]

private theorem weightedComponent_support_subset (w : σ → M) (n : M) (R : MvPolynomial
    σ K) :
    (weightedHomogeneousComponent w n R).support ⊆ R.support := by
  classical
  rw [support_weightedHomogeneousComponent]
  exact Finset.filter_subset _ _

variable (K) in
private def weightedHomogeneousFiltration (w : σ → ℤ) : WittAuxiliary.Filtration2 (MvPolynomial σ K) where
  F z := (weightedHomogeneousSubmodule K w z).toAddSubgroup
  one := isWeightedHomogeneous_one K w
  mul ha hb := IsWeightedHomogeneous.mul ha hb

private theorem mem_filtration_iff_weighted_homogeneous {w : σ → ℤ} {z : ℤ} {R : MvPolynomial σ K} :
    R ∈ (weightedHomogeneousFiltration K w).F z ↔ R.IsWeightedHomogeneous w z := Iff.rfl
end Grading

section Frames
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private def wittCoordDegree (p : ℕ) {ι : Type} {dep : ι → ℕ} : CoordIndex dep → ℤ := fun v => (p : ℤ) ^ v.1.2

private def shiftedCoordWeight (p : ℕ) {N : ℕ} {dep : Fin (N + 1) → ℕ} : CoordIndex dep → ℤ :=
  fun v => if v.1.1 = 0 then 0 else (p : ℤ) ^ v.1.2

private theorem transformed_family_eq_arithmetic_action (m N : ℕ) (matrix2 : Matrix (Fin N) (Fin N) (WittVector p K)) :
    matrixActionFamily p K m N matrix2 = WittAuxiliary.act2 matrix2 (wittVariables p (fun _ : Fin N => m + 1) K) := by
  funext i
  simp only [matrixActionFamily, WittAuxiliary.act2, Matrix.mulVec, dotProduct, Matrix.map_apply,
      WittAuxiliary.constantLift, algebraMap_eq]

omit [Fact (Nat.Prime p)] in
private theorem witt_variables_homogeneous_degree_bound (m N : ℕ) (l : Fin N) :
    WittAuxiliary.HasWittDegreeBound (weightedHomogeneousFiltration K (wittCoordDegree p (dep := fun _ : Fin N =>
        m + 1))) 1 m (wittVariables p (fun _ : Fin N => m
        + 1) K l) := by
  intro j hj
  simp only [wittVariables, WittVector.coeff_mk, dif_pos (Nat.lt_succ_of_le hj), mem_filtration_iff_weighted_homogeneous, one_mul]
  exact isWeightedHomogeneous_X K _ _

private theorem transformed_coeff_is_weighted_homogeneous (m N : ℕ) (matrix2 : Matrix (Fin N) (Fin N) (WittVector p
    K))
    (v : CoordIndex fun _ : Fin N => m + 1) :
    ((matrixActionFamily p K m N matrix2 v.1.1).coeff v.1.2).IsWeightedHomogeneous (wittCoordDegree p) (wittCoordDegree p v) := by
  have h := WittAuxiliary.HasWittDegreeBound.act2 (Φ := weightedHomogeneousFiltration K (wittCoordDegree p)) (k :=
      K) (fun c => isWeightedHomogeneous_C _
      c) matrix2
    (fun l => witt_variables_homogeneous_degree_bound m N l) v.1.1 v.1.2 (Nat.le_of_lt_succ v.2)
  rw [mem_filtration_iff_weighted_homogeneous, one_mul] at h
  rw [transformed_family_eq_arithmetic_action]
  exact h

omit [Fact (Nat.Prime p)] in
private theorem zeroVariable_degree_zero (m N : ℕ) :
    WittAuxiliary.HasWittDegreeBound (weightedHomogeneousFiltration K (shiftedCoordWeight p (dep := fun _ : Fin (N + 1) => m + 1))) 0 m
      (wittVariables p (fun _ : Fin (N + 1) => m + 1) K 0) := by
  intro j hj
  simp only [wittVariables, WittVector.coeff_mk, dif_pos (Nat.lt_succ_of_le hj), mem_filtration_iff_weighted_homogeneous, zero_mul]
  have h := isWeightedHomogeneous_X K (shiftedCoordWeight p (dep := fun _ : Fin (N + 1) => m + 1))
    ⟨(0, j), Nat.lt_succ_of_le hj⟩
  simpa [shiftedCoordWeight] using h

omit [Fact (Nat.Prime p)] in
private theorem succVariable_degree_one (m N : ℕ) (i : Fin N) :
    WittAuxiliary.HasWittDegreeBound (weightedHomogeneousFiltration K (shiftedCoordWeight p (dep := fun _ : Fin (N + 1) => m + 1))) 1 m
      (wittVariables p (fun _ : Fin (N + 1) => m + 1) K i.succ) := by
  intro j hj
  simp only [wittVariables, WittVector.coeff_mk, dif_pos (Nat.lt_succ_of_le hj), mem_filtration_iff_weighted_homogeneous, one_mul]
  have h := isWeightedHomogeneous_X K (shiftedCoordWeight p (dep := fun _ : Fin (N + 1) => m + 1))
    ⟨(i.succ, j), Nat.lt_succ_of_le hj⟩
  simpa [shiftedCoordWeight, Fin.succ_ne_zero] using h

private theorem twistCoeff_isWeightedHomogeneous (m N : ℕ) (e : Fin N → ℕ) (v : CoordIndex fun _ : Fin N =>
    m + 1) :
    ((twistFamily p K m N e v.1.1).coeff v.1.2).IsWeightedHomogeneous (shiftedCoordWeight p) (wittCoordDegree p v) := by
  have h := ((zeroVariable_degree_zero (K := K) (p := p) m N).pow (e v.1.1)).mul (succVariable_degree_one m N v.1.1)
    v.1.2 (Nat.le_of_lt_succ v.2)
  rw [mem_filtration_iff_weighted_homogeneous, mul_zero, zero_add, one_mul] at h
  exact h

private theorem matrixAction_commutes_component (m N : ℕ) (matrix2 : Matrix (Fin N) (Fin N) (WittVector p K)) (n :
    ℤ)
    (R : CoordPolynomial K fun _ : Fin N => m + 1) :
    ev K _ (matrixActionFamily p K m N matrix2) (weightedHomogeneousComponent (wittCoordDegree p) n R) =
      weightedHomogeneousComponent (wittCoordDegree p) n (ev K _ (matrixActionFamily p K m N matrix2) R) :=
  aeval_weightedHomogeneousComponent (transformed_coeff_is_weighted_homogeneous m N matrix2) n R

private theorem twist_commutes_component (m N : ℕ) (e : Fin N → ℕ) (n : ℤ) (R : CoordPolynomial K fun _ : Fin N => m
    + 1) :
    ev K _ (twistFamily p K m N e) (weightedHomogeneousComponent (wittCoordDegree p) n R) =
      weightedHomogeneousComponent (shiftedCoordWeight p) n (ev K _ (twistFamily p K m N e) R) :=
  aeval_weightedHomogeneousComponent (twistCoeff_isWeightedHomogeneous m N e) n R
end Frames

section Points
open scoped Polynomial
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m N : ℕ}

private theorem algHom_matrixAction_eval {S : Type} [CommRing S] [Algebra K S] (φ : (CoordPolynomial K fun _ : Fin N => m
    + 1) →ₐ[K] S)
    (z : Fin N → WittVector p S) (hz : ∀ i j (hj : j < m + 1), φ (X ⟨(i, j), hj⟩) = (z i).coeff j)
    (matrix2 : Matrix (Fin N) (Fin N) (WittVector p K)) (Q : CoordPolynomial K fun _ : Fin N => m + 1) :
    φ (ev K _ (matrixActionFamily p K m N matrix2) Q) =
      WittAuxiliary.ev K (WittAuxiliary.act2 matrix2 z) (rename (fun v : CoordIndex (fun _ : Fin N => m + 1) => v.1) Q) := by
  rw [ev_map_eq, SectorVanishing.ev_rename_fst]
  refine DFunLike.congr_fun (ev_eq_of_truncate_eq fun l => ?_) Q
  rw [transformed_family_eq_arithmetic_action]
  change WittVector.truncate (m + 1) (WittVector.map (φ : (CoordPolynomial K fun _ : Fin N => m + 1) →+* S)
    (WittAuxiliary.act2 matrix2 (wittVariables p (fun _ : Fin N => m + 1) K) l)) = _
  rw [WittAuxiliary.map_arithmeticAction φ matrix2 (wittVariables p (fun _ : Fin N => m + 1) K) l]
  refine WittAuxiliary.truncate_arithmeticAction_congr matrix2 (fun i => AdditionPullback.truncate_eq_iff_coeff.2 fun j hj => ?_) l
  rw [WittVector.map_coeff]
  simp only [wittVariables, WittVector.coeff_mk, dif_pos hj, AlgHom.coe_toRingHom]
  exact hz i j hj

private theorem X_pow_dvd_ev_of_aux [CharP K p] {k : Type} [Field k] [Algebra K k] {q μ₁ μ₂ T : ℕ}
    {B' : Fin q → Matrix (Fin N) (Fin N) (WittVector p K)} {P : MvPolynomial (WittAuxiliary.V N) K}
    (hP : WittAuxiliary.AuxVar B' m μ₁ μ₂ T P) (b : Fin q) {e : Fin N → ℕ} {i0 : Fin N} (he : ¬ p ∣ e i0)
    {u : WittVector p k[X]} {y : Fin N → WittVector p k[X]} (hu : u.coeff 0 = Polynomial.X)
    (hy : ∀ i, ((y i).coeff 0).eval 0 ≠ 0) :
    Polynomial.X ^ (μ₁ * ∑ i, e i - (μ₂ + 2 * T * ∑ i, e i)) ∣
      WittAuxiliary.ev K (WittAuxiliary.act2 (B' b) fun i => u ^ e i * y i) P := by
  by_cases hM : μ₂ + 2 * T * ∑ i, e i ≤ μ₁ * ∑ i, e i
  swap
  · rw [Nat.sub_eq_zero_of_le (by omega), pow_zero]; exact one_dvd _
  obtain ⟨Φ, hΦ, hPhiCoeff, hunit, hdvd⟩ := WittAuxiliary.exists_local_filtration_at (0 : k)
  simp only [map_zero, sub_zero] at hΦ hdvd
  apply hdvd
  have : CharP (RatFunc k) p := charP_of_injective_algebraMap (algebraMap K (RatFunc k)).injective p
  have hk : ∀ x : K, algebraMap K (RatFunc k) x ∈ Φ.F 0 := fun x => by
    rw [IsScalarTower.algebraMap_apply K k[X] (RatFunc k)]; exact hPhiCoeff _
  set φ : k[X] →ₐ[K] RatFunc k := IsScalarTower.toAlgHom K k[X] (RatFunc k) with hφ
  set W : WittVector p k[X] →+* WittVector p (RatFunc k) := WittVector.map (φ : k[X] →+* RatFunc
      k) with hW
  have hCoeffEq : ∀ a j, (W a).coeff j = algebraMap k[X] (RatFunc k) (a.coeff j) := fun a j => rfl
  have hFiltrationZero : ∀ a, WittAuxiliary.HasWittDegreeBound Φ 0 m (W a) := fun a j _ => by rw [hCoeffEq, zero_mul]; exact hPhiCoeff _
  have hE : ∀ i, e i + m + 1 ≤ ∑ i, e i + m + 1 := fun i => by
    have := Finset.single_le_sum (f := e) (fun j _ => Nat.zero_le (e j)) (Finset.mem_univ i)
    omega
  have key := WittAuxiliary.PoleOrderEstimate.change_support_weight_bound (Z := W u) (S := fun i => W (y i)) (η := fun _ =>
      0) hΦ hk hP b he hE (hFiltrationZero u)
    (by rw [hCoeffEq, hu]) (fun i => hFiltrationZero _) (fun i => hunit _ (hy i)) (fun _ => WittAuxiliary.HasWittDegreeBound.topPath) hM
  have hActionEq : (fun i => W (WittAuxiliary.act2 (B' b) (fun i => u ^ e i * y i) i)) =
      WittAuxiliary.act2 (B' b) (fun i => W u ^ e i * W (y i) + (fun _ => (0 : WittVector p (RatFunc k)))
          i) := by
    funext i
    rw [hW, WittAuxiliary.map_arithmeticAction]
    congr 2
    funext i
    simp
  rw [← hActionEq, ← WittAuxiliary.ev_map_eq φ] at key
  exact key

variable (m N) in
private def distinguishedVar : CoordIndex fun _ : Fin (N + 1) => m + 1 := ⟨(0, 0), Nat.succ_pos m⟩

variable (K m N) in
private def isolateVariable : (CoordPolynomial K fun _ : Fin (N + 1) => m + 1) →ₐ[K] (CoordPolynomial K fun _ :
    Fin (N + 1) => m + 1)[X] :=
  aeval fun v => if v = distinguishedVar m N then Polynomial.X else Polynomial.C (X v)

private theorem isolateVariable_eval (Q : CoordPolynomial K fun _ : Fin (N + 1) =>
    m + 1) : (isolateVariable K m N Q).eval (X (distinguishedVar m
    N)) = Q := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp [isolateVariable]
  | add Q R hQ hR => rw [map_add, Polynomial.eval_add, hQ, hR]
  | mul_X Q v hQ =>
    rw [map_mul, Polynomial.eval_mul, hQ, isolateVariable, aeval_X]
    split_ifs with h
    · rw [h, Polynomial.eval_X]
    · rw [Polynomial.eval_C]

private theorem le_exponent_of_X_pow_dvd3 {Q : CoordPolynomial K fun _ : Fin (N + 1) => m + 1} {M : ℕ} (h :
    Polynomial.X ^ M ∣ isolateVariable K m N Q)
    {a : WittMultiIndex fun _ : Fin (N + 1) => m + 1} (ha : a ∈ Q.support) : M ≤ a (distinguishedVar m N) := by
  obtain ⟨R, hR⟩ := h
  have hQ : Q = X (distinguishedVar m N) ^ M * R.eval (X (distinguishedVar m N)) := by
    rw [← isolateVariable_eval Q, hR, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
  rw [mem_support_iff, hQ, X_pow_eq_monomial, coeff_monomial_mul'] at ha
  have hle : Finsupp.single (distinguishedVar m N) M ≤ a := by
    by_contra hn
    exact ha (ite_eq_right hn)
  exact Finsupp.single_le_iff.1 hle

variable (K m N) in
private abbrev PolyFractionField : Type := FractionRing (CoordPolynomial K fun _ : Fin (N + 1) => m + 1)

variable (K m N) in
private def isolateVariableFrac : (CoordPolynomial K fun _ : Fin (N + 1) => m + 1) →ₐ[K] (PolyFractionField K m N)[X] :=
  (Polynomial.mapAlgHom (IsScalarTower.toAlgHom K (CoordPolynomial K fun _ : Fin (N + 1) => m + 1) (PolyFractionField K m
      N))).comp
    (isolateVariable K m N)

private theorem isolateVariableFrac_eq_map (Q : CoordPolynomial K fun _ : Fin (N + 1) => m + 1) :
    isolateVariableFrac K m N Q = (isolateVariable K m N Q).map (algebraMap _ (PolyFractionField K m N)) := rfl

private theorem le_exponent_of_X_pow_dvd_frac2 {Q : CoordPolynomial K fun _ : Fin (N + 1) => m + 1} {M : ℕ}
    (h : Polynomial.X ^ M ∣ isolateVariableFrac K m N Q) {a : WittMultiIndex fun _ : Fin (N + 1) => m + 1} (ha : a ∈
        Q.support) :
    M ≤ a (distinguishedVar m N) := by
  refine le_exponent_of_X_pow_dvd3 ?_ ha
  rw [← Polynomial.map_dvd_map (algebraMap _ (PolyFractionField K m N)) (IsFractionRing.injective _ _)
    (Polynomial.monic_X_pow M), Polynomial.map_pow, Polynomial.map_X]
  exact h

private theorem isolateVariableFrac_X : isolateVariableFrac K m N (X (distinguishedVar m N)) = Polynomial.X := by
  rw [isolateVariableFrac_eq_map, isolateVariable, aeval_X, ite_eq_left rfl, Polynomial.map_X]

private theorem isolateVariableFrac_eval_zero_ne {v : CoordIndex fun _ : Fin (N + 1) => m + 1} (hWitness : v ≠ distinguishedVar m N) :
    (isolateVariableFrac K m N (X v)).eval 0 ≠ 0 := by
  rw [isolateVariableFrac_eq_map, isolateVariable, aeval_X, ite_eq_right hWitness, Polynomial.map_C, Polynomial.eval_C]
  exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (X_ne_zero v)

private theorem map_wittVariable_coeff_zero {S : Type} [CommRing S] (φ : (CoordPolynomial K fun _ : Fin (N + 1) => m
    + 1) →+* S)
    (l : Fin (N + 1)) :
    (WittVector.map φ (wittVariables p (fun _ : Fin (N + 1) => m + 1) K l)).coeff 0 = φ (X ⟨(l, 0),
        Nat.succ_pos m⟩) := by
  rw [WittVector.map_coeff, wittVariables, WittVector.coeff_mk, dif_pos (Nat.succ_pos m)]

private theorem exponent_lower_bound_of_aux [CharP K p] {q μ₁ μ₂ T : ℕ} {B' : Fin q → Matrix (Fin N) (Fin N)
    (WittVector p K)}
    {Q : CoordPolynomial K fun _ : Fin N => m + 1}
    (hP : WittAuxiliary.AuxVar B' m μ₁ μ₂ T (rename (fun v : CoordIndex (fun _ : Fin N => m + 1) => v.1) Q)) (b : Fin q)
    {e : Fin N → ℕ} {i0 : Fin N} (he : ¬ p ∣ e i0) {a : WittMultiIndex fun _ : Fin (N + 1) => m + 1}
    (ha : a ∈ (ev K _ (twistFamily p K m N e) (ev K _ (matrixActionFamily p K m N (B' b)) Q)).support) :
    μ₁ * ∑ i, e i - (μ₂ + 2 * T * ∑ i, e i) ≤ a (distinguishedVar m N) := by
  refine le_exponent_of_X_pow_dvd_frac2 ?_ ha
  have h1 := algHom_matrixAction_eval ((isolateVariableFrac K m N).comp (ev K _ (twistFamily p K m N e)))
    (fun i => WittVector.map (isolateVariableFrac K m N : (CoordPolynomial K fun _ : Fin (N + 1) => m + 1) →+* (PolyFractionField K m
        N)[X]) (twistFamily p K m N e i))
    (fun i j hj => by erw [AlgHom.comp_apply, ev_X]; rfl) (B' b) Q
  rw [AlgHom.comp_apply] at h1
  have h2 : (fun i => WittVector.map (isolateVariableFrac K m N : (CoordPolynomial K fun _ : Fin (N + 1) =>
      m + 1) →+* (PolyFractionField K
      m N)[X]) (twistFamily p K m N e i)) =
      fun i => WittVector.map (isolateVariableFrac K m N : (CoordPolynomial K fun _ : Fin (N + 1) => m + 1) →+* (PolyFractionField K m
          N)[X]) (wittVariables p _ K 0) ^ e i *
        WittVector.map (isolateVariableFrac K m N : (CoordPolynomial K fun _ : Fin (N + 1) =>
            m + 1) →+* (PolyFractionField K m N)[X]) (wittVariables
            p _ K i.succ) := by
    funext i
    simp only [twistFamily, map_mul, map_pow]
  rw [h1, h2]
  refine X_pow_dvd_ev_of_aux hP b he ?_ fun i => ?_
  · rw [map_wittVariable_coeff_zero]; exact isolateVariableFrac_X
  · rw [map_wittVariable_coeff_zero]
    exact isolateVariableFrac_eval_zero_ne fun h => Fin.succ_ne_zero i (congrArg (fun w : CoordIndex (fun _ : Fin (N + 1) =>
        m + 1) => w.1.1) h)
end Points

section Main
variable {p : ℕ} [Fact p.Prime] {m N : ℕ}

omit [Fact (Nat.Prime p)] in
private theorem weight_coordWeight_eq_wt (a : WittMultiIndex fun _ : Fin N => m + 1) :
    Finsupp.weight (wittCoordDegree p) a = (SectorVanishing.wt p a : ℤ) := by
  simp only [Finsupp.weight_apply, Finsupp.sum, wittCoordDegree, SectorVanishing.wt, smul_eq_mul,
      nsmul_eq_mul, Nat.cast_sum,
    Nat.cast_mul, Nat.cast_pow]

private theorem indexWeight_eq_weight_div (a : WittMultiIndex fun _ : Fin N => m + 1) :
    indexWeight p 1 a = (Finsupp.weight (wittCoordDegree p) a : ℝ) / (p : ℝ) ^ m := by
  rw [SectorVanishing.indexWeight_constantDepth, weight_coordWeight_eq_wt, Int.cast_natCast]

omit [Fact (Nat.Prime p)] in
private theorem weight_slotVector_mapDomain (a : WittMultiIndex fun _ : Fin N => m + 1) :
    Finsupp.weight (WittAuxiliary.slotVectorWeight p) (a.mapDomain fun v => v.1) = SectorVanishing.wt p a := by
  rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul])]
  simp only [SectorVanishing.wt, Finsupp.weight_apply, WittAuxiliary.slotVectorWeight]

private theorem mapDomain_mem_rename_support {K : Type} [Field K] {R : CoordPolynomial K fun _ : Fin N => m + 1}
    {a : WittMultiIndex fun _ : Fin N => m + 1} (ha : a ∈ R.support) :
    a.mapDomain (fun v => v.1) ∈ (rename (fun v : CoordIndex (fun _ : Fin N => m + 1) => v.1)
        R).support := by
  have hinj : Function.Injective fun v : CoordIndex (fun _ : Fin N => m +
      1) => v.1 := Subtype.val_injective
  rw [support_rename_of_injective hinj]
  exact Finset.mem_image_of_mem _ ha
end Main

theorem auxiliary_polynomial_exists : AuxiliaryPolynomialExists := by
  classical
  intro p _ K _ _ N q r₁ b c' l m T matrix2 _ hr hb hc' hm hT
  have hA := FiltrationMassBounds.exceptional_mass_of_explicit_params N (q + 1) b c' (l + 3) hb hc'
  rw [← hm] at hA
  obtain ⟨P, hP, hlo⟩ := exists_auxPoly_vanishing hA p (T * p ^ m) (Nat.mul_le_mul_right _ hT) K matrix2
  obtain ⟨Q, rfl⟩ := SectorVanishing.exists_rename_eq_of_supported hP.supp
  have hQ : Q ≠ 0 := fun h => hP.ne (by rw [h, map_zero])
  obtain ⟨a₀, ha₀⟩ : Q.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, support_eq_empty]; exact hQ
  have hq : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  set n₀ : ℤ := Finsupp.weight (wittCoordDegree p) a₀ with hn₀
  refine ⟨weightedHomogeneousComponent (wittCoordDegree p) n₀ Q, indexWeight p 1 a₀, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h' : a₀ ∈ (weightedHomogeneousComponent (wittCoordDegree p) n₀ Q).support := by
      rw [support_weightedHomogeneousComponent, Finset.mem_filter]; exact ⟨ha₀, rfl⟩
    rw [h] at h'
    simp at h'
  · refine mem_exactWeight_iff.2 fun a ha => ?_
    rw [support_weightedHomogeneousComponent, Finset.mem_filter] at ha
    rw [indexWeight_eq_weight_div, indexWeight_eq_weight_div, ha.2]
  · have h := hP.deg _ (mapDomain_mem_rename_support ha₀)
    rw [weight_slotVector_mapDomain] at h
    rw [SectorVanishing.indexWeight_constantDepth, div_le_iff₀ hq]
    calc (SectorVanishing.wt p a₀ : ℝ) ≤ ((N * ((l + 3 + (b + 1 + 2 * c')) * (T * p ^ m)) : ℕ) :
           ℝ) :=
          Nat.cast_le.2 h
      _ = _ := by push_cast; ring
  · intro f i
    rw [matrixAction_commutes_component]
    refine mem_weightedDegGeOne.2 fun a ha => ?_
    have hmem := mapDomain_mem_rename_support (weightedComponent_support_subset _ _ _ ha)
    rw [algHom_matrixAction_eval (rename fun v : CoordIndex (fun _ : Fin N => m + 1) => v.1) (WittAuxiliary.wittVariables p K)
      (fun i j hj => by simp only [WittAuxiliary.wittVariables, WittVector.coeff_mk]; exact rename_X _ _) (matrix2
          f) Q] at hmem
    have h := hlo f i _ hmem
    rw [SectorVanishing.indexWeight_indicator_single, le_div_iff₀ hq]
    calc ((l : ℝ) + 3) * T * (p : ℝ) ^ m = (((l + 3) * (T * p ^ m) : ℕ) : ℝ) := by push_cast; ring
      _ ≤ _ := Nat.cast_le.2 h
  · intro f e he hMem
    rw [matrixAction_commutes_component, twist_commutes_component, vanishingOrderSubmodule, mem_restrictSupport_iff]
    intro a ha
    have ha' := weightedComponent_support_subset _ _ _ ha
    obtain ⟨i0, hEi0Ne⟩ := Function.ne_iff.1 he
    have hp : ¬ p ∣ e i0 := Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hEi0Ne) ((hMem i0).trans_lt hr)
    have h := tsub_le_iff_right.1 (exponent_lower_bound_of_aux hP f hp ha')
    have h' := (Nat.cast_le (α := ℝ)).2 h
    push_cast at h'
    show _ ≤ ((a (distinguishedVar m N) : ℕ) : ℝ) / (p : ℝ) ^ m
    rw [le_div_iff₀ hq]
    push_cast
    linarith

end ArithBounds.SubspaceTheorem2
