/- Reading edition
Proves weighted homogeneity of Witt matrix actions and twists, isolates a distinguished
variable to read off vanishing orders, and combines these to establish existence of an
auxiliary polynomial with prescribed vanishing.
-/

module
public import P.Roth.W.WittMatrixActionVanishingStatements
public import P.CoordinateModels.S.SectorMatrixVanishingOrder
public import Q.AdditionalResults.A.AuxiliaryPolynomialConstruction
public import Q.AdditionalResults.P.PoleOrderFiltrationEstimate
public import Q.AdditionalResults.T.TeichmullerScalingAndFilteredWitt
public import P.Roth.E.ExceptionalMassConditionCriterion
public import P.CoordinateModels.W.WittAdditionPullbackVariables

@[expose] public section

namespace ArithmeticCore.Roth2.Subspace2

open MvPolynomial WittAuxiliary WittAuxiliary.AuxPolyConstruction in
private theorem exists_aux_var_of_exceptional_mass {n q c m l : ℕ} (h : ArithmeticCore.Roth2.ExceptionalMassBound n (q +
    1) c m l) (p : ℕ) [Fact p.Prime]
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

end ArithmeticCore.Roth2.Subspace2

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

section Grading
variable {σ τ K : Type} [CommRing K] {M : Type} [AddCommMonoid M]

private theorem is_weighted_homogeneous_aeval3 {w : σ → M} {w' : τ → M} {g : σ → MvPolynomial τ K}
    (hg : ∀ v, (g v).IsWeightedHomogeneous w' (w v)) {R : MvPolynomial σ K} {n : M}
    (hR : R.IsWeightedHomogeneous w n) : (aeval g R).IsWeightedHomogeneous w' n := by
  classical
  rw [R.as_sum, map_sum]
  refine IsWeightedHomogeneous.sum _ _ _ fun a ha => ?_
  rw [aeval_monomial, algebraMap_eq, ← hR (mem_support_iff.1 ha), Finsupp.weight_apply, Finsupp.sum]
  refine IsWeightedHomogeneous.C_mul ?_ _
  rw [Finsupp.prod]
  exact IsWeightedHomogeneous.prod _ _ _ fun v _ => (hg v).pow _

private theorem aeval_weighted_homogeneous_component {w : σ → M} {w' : τ → M} {g : σ → MvPolynomial τ K}
    (hg : ∀ v, (g v).IsWeightedHomogeneous w' (w v)) (n : M) (R : MvPolynomial σ K) :
    aeval g (weightedHomogeneousComponent w n R) = weightedHomogeneousComponent w' n (aeval g R) := by
  classical
  refine MvPolynomial.induction_on' R (fun a c => ?_) (fun R S hR hS => ?_)
  · have h₁ := isWeightedHomogeneous_monomial w a c (rfl : Finsupp.weight w a = _)
    have h₂ := is_weighted_homogeneous_aeval3 hg h₁
    rw [weightedHomogeneousComponent_of_mem h₁, weightedHomogeneousComponent_of_mem h₂]
    split_ifs <;> simp
  · simp only [map_add, hR, hS]

private theorem support_weighted_homogeneous_component_subset (w : σ → M) (n : M) (R : MvPolynomial σ K) :
    (weightedHomogeneousComponent w n R).support ⊆ R.support := by
  classical
  rw [support_weightedHomogeneousComponent]
  exact Finset.filter_subset _ _

variable (K) in
private def weightedHomogeneousFiltration4 (w : σ → ℤ) : WittAuxiliary.Filtration2 (MvPolynomial σ K) where
  F z := (weightedHomogeneousSubmodule K w z).toAddSubgroup
  one := isWeightedHomogeneous_one K w
  mul ha hb := IsWeightedHomogeneous.mul ha hb

private theorem mem_filtration_iff_is_weighted_homogeneous {w : σ → ℤ} {z : ℤ} {R : MvPolynomial σ K} :
    R ∈ (weightedHomogeneousFiltration4 K w).F z ↔ R.IsWeightedHomogeneous w z := Iff.rfl
end Grading

section Frames
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private def wittCoordPowWeight (p : ℕ) {ι : Type} {dep : ι → ℕ} : CoordIndex dep → ℤ := fun v => (p : ℤ) ^ v.1.2

private def weightIgnoringZeroSlot (p : ℕ) {N : ℕ} {dep : Fin (N + 1) → ℕ} : CoordIndex dep → ℤ :=
  fun v => if v.1.1 = 0 then 0 else (p : ℤ) ^ v.1.2

private theorem matrix_action_family_eq_arithmetic_action (m N : ℕ) (squareSite : Matrix (Fin N) (Fin N) (WittVector p K)) :
    matrixWittFamily p K m N squareSite = WittAuxiliary.act2 squareSite (wittVariables p (fun _ : Fin N => m + 1) K) := by
  funext i
  simp only [matrixWittFamily, WittAuxiliary.act2, Matrix.mulVec, dotProduct, Matrix.map_apply, WittAuxiliary.constantLift, algebraMap_eq]

private theorem has_witt_degree_bound_variables (m N : ℕ) (l : Fin N) :
    WittAuxiliary.HasWittDegreeBound (weightedHomogeneousFiltration4 K (wittCoordPowWeight p (dep :=
        fun _ : Fin N => m + 1))) 1 m (wittVariables p (fun _ : Fin N => m + 1) K l) := by
  intro j hj
  simp only [wittVariables, WittVector.coeff_mk, dif_pos (Nat.lt_succ_of_le hj), mem_filtration_iff_is_weighted_homogeneous, one_mul]
  exact isWeightedHomogeneous_X K _ _

private theorem matrix_action_coeff_is_weighted_homogeneous (m N : ℕ) (squareSite : Matrix (Fin N) (Fin N) (WittVector p K))
    (v : CoordIndex fun _ : Fin N => m + 1) :
    ((matrixWittFamily p K m N squareSite v.1.1).coeff v.1.2).IsWeightedHomogeneous (wittCoordPowWeight p) (wittCoordPowWeight p v) := by
  have h := WittAuxiliary.HasWittDegreeBound.act2 (Φ := weightedHomogeneousFiltration4 K (wittCoordPowWeight p)) (k :=
      K) (fun c => isWeightedHomogeneous_C _ c) squareSite
    (fun l => has_witt_degree_bound_variables m N l) v.1.1 v.1.2 (Nat.le_of_lt_succ v.2)
  rw [mem_filtration_iff_is_weighted_homogeneous, one_mul] at h
  rw [matrix_action_family_eq_arithmetic_action]
  exact h

private theorem has_witt_degree_bound_zero_slot (m N : ℕ) :
    WittAuxiliary.HasWittDegreeBound (weightedHomogeneousFiltration4 K (weightIgnoringZeroSlot p (dep :=
        fun _ : Fin (N + 1) => m + 1))) 0 m
      (wittVariables p (fun _ : Fin (N + 1) => m + 1) K 0) := by
  intro j hj
  simp only [wittVariables, WittVector.coeff_mk, dif_pos (Nat.lt_succ_of_le hj), mem_filtration_iff_is_weighted_homogeneous, zero_mul]
  have h := isWeightedHomogeneous_X K (weightIgnoringZeroSlot p (dep := fun _ : Fin (N + 1) => m + 1))
    ⟨(0, j), Nat.lt_succ_of_le hj⟩
  simpa [weightIgnoringZeroSlot] using h

private theorem has_witt_degree_bound_succ_slot (m N : ℕ) (i : Fin N) :
    WittAuxiliary.HasWittDegreeBound (weightedHomogeneousFiltration4 K (weightIgnoringZeroSlot p (dep :=
        fun _ : Fin (N + 1) => m + 1))) 1 m
      (wittVariables p (fun _ : Fin (N + 1) => m + 1) K i.succ) := by
  intro j hj
  simp only [wittVariables, WittVector.coeff_mk, dif_pos (Nat.lt_succ_of_le hj), mem_filtration_iff_is_weighted_homogeneous, one_mul]
  have h := isWeightedHomogeneous_X K (weightIgnoringZeroSlot p (dep := fun _ : Fin (N + 1) => m + 1))
    ⟨(i.succ, j), Nat.lt_succ_of_le hj⟩
  simpa [weightIgnoringZeroSlot, Fin.succ_ne_zero] using h

private theorem twist_coeff_is_weighted_homogeneous (m N : ℕ) (e : Fin N → ℕ) (v : CoordIndex fun _ : Fin N => m + 1) :
    ((weightedHomogenizedWittFamily p K m N e v.1.1).coeff v.1.2).IsWeightedHomogeneous (weightIgnoringZeroSlot p)
        (wittCoordPowWeight p v) := by
  have h := ((has_witt_degree_bound_zero_slot (K := K) (p := p) m N).pow (e v.1.1)).mul (has_witt_degree_bound_succ_slot m N v.1.1)
    v.1.2 (Nat.le_of_lt_succ v.2)
  rw [mem_filtration_iff_is_weighted_homogeneous, mul_zero, zero_add, one_mul] at h
  exact h

private theorem ev_matrix_weighted_homogeneous_component (m N : ℕ) (squareSite : Matrix (Fin N) (Fin N) (WittVector p K)) (n : ℤ)
    (R : CoordPolynomial K fun _ : Fin N => m + 1) :
    ev K _ (matrixWittFamily p K m N squareSite) (weightedHomogeneousComponent (wittCoordPowWeight p) n R) =
      weightedHomogeneousComponent (wittCoordPowWeight p) n (ev K _ (matrixWittFamily p K m N squareSite) R) :=
  aeval_weighted_homogeneous_component (matrix_action_coeff_is_weighted_homogeneous m N squareSite) n R

private theorem ev_twist_weighted_homogeneous_component (m N : ℕ) (e : Fin N → ℕ) (n : ℤ) (R : CoordPolynomial K fun _ : Fin N => m + 1) :
    ev K _ (weightedHomogenizedWittFamily p K m N e) (weightedHomogeneousComponent (wittCoordPowWeight p) n R) =
      weightedHomogeneousComponent (weightIgnoringZeroSlot p) n (ev K _ (weightedHomogenizedWittFamily p K m N e) R) :=
  aeval_weighted_homogeneous_component (twist_coeff_is_weighted_homogeneous m N e) n R
end Frames

section Points
open scoped Polynomial
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m N : ℕ}

private theorem map_ev_matrix_action_family {S : Type} [CommRing S] [Algebra K S] (φ : (CoordPolynomial K fun _ : Fin N => m + 1) →ₐ[K] S)
    (z : Fin N → WittVector p S) (hz : ∀ i j (hj : j < m + 1), φ (X ⟨(i, j), hj⟩) = (z i).coeff j)
    (squareSite : Matrix (Fin N) (Fin N) (WittVector p K)) (Q : CoordPolynomial K fun _ : Fin N => m + 1) :
    φ (ev K _ (matrixWittFamily p K m N squareSite) Q) =
      WittAuxiliary.ev K (WittAuxiliary.act2 squareSite z) (rename (fun v : CoordIndex (fun _ : Fin N => m + 1) => v.1) Q) := by
  rw [ev_map_eq, SectorVanishing.ev_rename_fst]
  refine DFunLike.congr_fun (ev_eq_of_truncate_eq fun l => ?_) Q
  rw [matrix_action_family_eq_arithmetic_action]
  change WittVector.truncate (m + 1) (WittVector.map (φ : (CoordPolynomial K fun _ : Fin N => m + 1) →+* S)
    (WittAuxiliary.act2 squareSite (wittVariables p (fun _ : Fin N => m + 1) K) l)) = _
  rw [WittAuxiliary.map_arithmeticAction φ squareSite (wittVariables p (fun _ : Fin N => m + 1) K) l]
  refine WittAuxiliary.truncate_arithmeticAction_congr squareSite (fun i => AdditionPullback.truncate_eq_iff_coeff.2 fun j hj => ?_) l
  rw [WittVector.map_coeff]
  simp only [wittVariables, WittVector.coeff_mk, dif_pos hj, AlgHom.coe_toRingHom]
  exact hz i j hj

private theorem X_pow_dvd_ev_twisted_arithmetic_action [CharP K p] {k : Type} [Field k] [Algebra K k] {q μ₁ μ₂ T : ℕ}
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
  set W : WittVector p k[X] →+* WittVector p (RatFunc k) := WittVector.map (φ : k[X] →+* RatFunc k) with hW
  have hCoeffEq : ∀ a j, (W a).coeff j = algebraMap k[X] (RatFunc k) (a.coeff j) := fun a j => rfl
  have hFiltrationZero : ∀ a, WittAuxiliary.HasWittDegreeBound Φ 0 m (W a) := fun a j _ => by rw [hCoeffEq, zero_mul]; exact hPhiCoeff _
  have hE : ∀ i, e i + m + 1 ≤ ∑ i, e i + m + 1 := fun i => by
    have := Finset.single_le_sum (f := e) (fun j _ => Nat.zero_le (e j)) (Finset.mem_univ i)
    omega
  have key := WittAuxiliary.PoleOrderEstimate.change_support_weight_bound (Z := W u) (S := fun i => W (y i)) (η :=
      fun _ => 0) hΦ hk hP b he hE (hFiltrationZero u)
    (by rw [hCoeffEq, hu]) (fun i => hFiltrationZero _) (fun i => hunit _ (hy i)) (fun _ => WittAuxiliary.HasWittDegreeBound.topPath) hM
  have hActionEq : (fun i => W (WittAuxiliary.act2 (B' b) (fun i => u ^ e i * y i) i)) =
      WittAuxiliary.act2 (B' b) (fun i => W u ^ e i * W (y i) + (fun _ => (0 : WittVector p (RatFunc k))) i) := by
    funext i
    rw [hW, WittAuxiliary.map_arithmeticAction]
    congr 2
    funext i
    simp
  rw [← hActionEq, ← WittAuxiliary.ev_map_eq φ] at key
  exact key

variable (m N) in
private def originWittCoord : CoordIndex fun _ : Fin (N + 1) => m + 1 := ⟨(0, 0), Nat.succ_pos m⟩

variable (K m N) in
private def originSpecialization : (CoordPolynomial K fun _ : Fin (N + 1) => m + 1) →ₐ[K] (CoordPolynomial K fun _ :
    Fin (N + 1) => m + 1)[X] :=
  aeval fun v => if v = originWittCoord m N then Polynomial.X else Polynomial.C (X v)

private theorem eval_origin_specialization (Q : CoordPolynomial K fun _ : Fin (N + 1) =>
    m + 1) : (originSpecialization K m N Q).eval (X (originWittCoord m N)) = Q := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp [originSpecialization]
  | add Q R hQ hR => rw [map_add, Polynomial.eval_add, hQ, hR]
  | mul_X Q v hQ =>
    rw [map_mul, Polynomial.eval_mul, hQ, originSpecialization, aeval_X]
    split_ifs with h
    · rw [h, Polynomial.eval_X]
    · rw [Polynomial.eval_C]

private theorem le_origin_exponent_of_X_pow_dvd {Q : CoordPolynomial K fun _ : Fin (N + 1) =>
    m + 1} {M : ℕ} (h : Polynomial.X ^ M ∣ originSpecialization K m N Q)
    {a : WittMultiIndex fun _ : Fin (N + 1) => m + 1} (ha : a ∈ Q.support) : M ≤ a (originWittCoord m N) := by
  obtain ⟨R, hR⟩ := h
  have hQ : Q = X (originWittCoord m N) ^ M * R.eval (X (originWittCoord m N)) := by
    rw [← eval_origin_specialization Q, hR, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
  rw [mem_support_iff, hQ, X_pow_eq_monomial, coeff_monomial_mul'] at ha
  have hle : Finsupp.single (originWittCoord m N) M ≤ a := by
    by_contra hn
    exact ha (ite_eq_right hn)
  exact Finsupp.single_le_iff.1 hle

variable (K m N) in
private abbrev WittCoordinateFractionField : Type := FractionRing (CoordPolynomial K fun _ : Fin (N + 1) => m + 1)

variable (K m N) in
private def fractionOriginSpecialization : (CoordPolynomial K fun _ : Fin (N + 1) =>
    m + 1) →ₐ[K] (WittCoordinateFractionField K m N)[X] :=
  (Polynomial.mapAlgHom (IsScalarTower.toAlgHom K (CoordPolynomial K fun _ : Fin (N + 1) =>
      m + 1) (WittCoordinateFractionField K m N))).comp
    (originSpecialization K m N)

private theorem fraction_specialization_eq_map (Q : CoordPolynomial K fun _ : Fin (N + 1) => m + 1) :
    fractionOriginSpecialization K m N Q = (originSpecialization K m N Q).map (algebraMap _ (WittCoordinateFractionField K m N)) := rfl

private theorem le_origin_exponent_of_fraction_X_pow_dvd {Q : CoordPolynomial K fun _ : Fin (N + 1) => m + 1} {M : ℕ}
    (h : Polynomial.X ^ M ∣ fractionOriginSpecialization K m N Q) {a : WittMultiIndex fun _ : Fin (N + 1) => m + 1} (ha : a ∈ Q.support) :
    M ≤ a (originWittCoord m N) := by
  refine le_origin_exponent_of_X_pow_dvd ?_ ha
  rw [← Polynomial.map_dvd_map (algebraMap _ (WittCoordinateFractionField K m N)) (IsFractionRing.injective _ _)
    (Polynomial.monic_X_pow M), Polynomial.map_pow, Polynomial.map_X]
  exact h

private theorem fraction_specialization_X_origin : fractionOriginSpecialization K m N (X (originWittCoord m N)) = Polynomial.X := by
  rw [fraction_specialization_eq_map, originSpecialization, aeval_X, ite_eq_left rfl, Polynomial.map_X]

private theorem eval_zero_fraction_specialization_X_ne_zero {v : CoordIndex fun _ : Fin (N + 1) =>
    m + 1} (hWitness : v ≠ originWittCoord m N) :
    (fractionOriginSpecialization K m N (X v)).eval 0 ≠ 0 := by
  rw [fraction_specialization_eq_map, originSpecialization, aeval_X, ite_eq_right hWitness, Polynomial.map_C, Polynomial.eval_C]
  exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (X_ne_zero v)

private theorem map_witt_variables_coeff_zero {S : Type} [CommRing S] (φ : (CoordPolynomial K fun _ : Fin (N + 1) => m + 1) →+* S)
    (l : Fin (N + 1)) :
    (WittVector.map φ (wittVariables p (fun _ : Fin (N + 1) => m + 1) K l)).coeff 0 = φ (X ⟨(l, 0), Nat.succ_pos m⟩) := by
  rw [WittVector.map_coeff, wittVariables, WittVector.coeff_mk, dif_pos (Nat.succ_pos m)]

private theorem le_origin_exponent_of_twist_mem_support [CharP K p] {q μ₁ μ₂ T : ℕ} {B' : Fin q → Matrix (Fin N) (Fin N) (WittVector p K)}
    {Q : CoordPolynomial K fun _ : Fin N => m + 1}
    (hP : WittAuxiliary.AuxVar B' m μ₁ μ₂ T (rename (fun v : CoordIndex (fun _ : Fin N => m + 1) => v.1) Q)) (b : Fin q)
    {e : Fin N → ℕ} {i0 : Fin N} (he : ¬ p ∣ e i0) {a : WittMultiIndex fun _ : Fin (N + 1) => m + 1}
    (ha : a ∈ (ev K _ (weightedHomogenizedWittFamily p K m N e) (ev K _ (matrixWittFamily p K m N (B' b)) Q)).support) :
    μ₁ * ∑ i, e i - (μ₂ + 2 * T * ∑ i, e i) ≤ a (originWittCoord m N) := by
  refine le_origin_exponent_of_fraction_X_pow_dvd ?_ ha
  have h1 := map_ev_matrix_action_family ((fractionOriginSpecialization K m N).comp (ev K _ (weightedHomogenizedWittFamily p K m N e)))
    (fun i => WittVector.map (fractionOriginSpecialization K m N : (CoordPolynomial K fun _ : Fin (N + 1) =>
        m + 1) →+* (WittCoordinateFractionField K m N)[X]) (weightedHomogenizedWittFamily p K m N e i))
    (fun i j hj => by erw [AlgHom.comp_apply, ev_X]; rfl) (B' b) Q
  rw [AlgHom.comp_apply] at h1
  have h2 : (fun i => WittVector.map (fractionOriginSpecialization K m N : (CoordPolynomial K fun _ : Fin (N + 1) =>
      m + 1) →+* (WittCoordinateFractionField K m N)[X]) (weightedHomogenizedWittFamily p K m N e i)) =
      fun i => WittVector.map (fractionOriginSpecialization K m N : (CoordPolynomial K fun _ : Fin (N + 1) =>
          m + 1) →+* (WittCoordinateFractionField K m N)[X]) (wittVariables p _ K 0) ^ e i *
        WittVector.map (fractionOriginSpecialization K m N : (CoordPolynomial K fun _ : Fin (N + 1) =>
            m + 1) →+* (WittCoordinateFractionField K m N)[X]) (wittVariables p _ K i.succ) := by
    funext i
    simp only [weightedHomogenizedWittFamily, map_mul, map_pow]
  rw [h1, h2]
  refine X_pow_dvd_ev_twisted_arithmetic_action hP b he ?_ fun i => ?_
  · rw [map_witt_variables_coeff_zero]; exact fraction_specialization_X_origin
  · rw [map_witt_variables_coeff_zero]
    exact eval_zero_fraction_specialization_X_ne_zero fun h => Fin.succ_ne_zero i (congrArg (fun w :
        CoordIndex (fun _ : Fin (N + 1) => m + 1) => w.1.1) h)
end Points

section Main
variable {p : ℕ} [Fact p.Prime] {m N : ℕ}

private theorem weight_eq_int_sector_weight (a : WittMultiIndex fun _ : Fin N => m + 1) :
    Finsupp.weight (wittCoordPowWeight p) a = (SectorVanishing.wt p a : ℤ) := by
  simp only [Finsupp.weight_apply, Finsupp.sum, wittCoordPowWeight, SectorVanishing.wt, smul_eq_mul, nsmul_eq_mul, Nat.cast_sum,
    Nat.cast_mul, Nat.cast_pow]

private theorem index_weight_one_eq_weight_div_pow (a : WittMultiIndex fun _ : Fin N => m + 1) :
    indexWeight p 1 a = (Finsupp.weight (wittCoordPowWeight p) a : ℝ) / (p : ℝ) ^ m := by
  rw [SectorVanishing.indexWeight_constantDepth, weight_eq_int_sector_weight, Int.cast_natCast]

private theorem weight_map_domain_eq_sector_weight (a : WittMultiIndex fun _ : Fin N => m + 1) :
    Finsupp.weight (WittAuxiliary.slotVectorWeight p) (a.mapDomain fun v => v.1) = SectorVanishing.wt p a := by
  rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul])]
  simp only [SectorVanishing.wt, Finsupp.weight_apply, WittAuxiliary.slotVectorWeight]

private theorem map_domain_mem_support_rename {K : Type} [Field K] {R : CoordPolynomial K fun _ : Fin N => m + 1}
    {a : WittMultiIndex fun _ : Fin N => m + 1} (ha : a ∈ R.support) :
    a.mapDomain (fun v => v.1) ∈ (rename (fun v : CoordIndex (fun _ : Fin N => m + 1) => v.1) R).support := by
  have hinj : Function.Injective fun v : CoordIndex (fun _ : Fin N => m + 1) => v.1 := Subtype.val_injective
  rw [support_rename_of_injective hinj]
  exact Finset.mem_image_of_mem _ ha
end Main

theorem auxiliary_polynomial_existence2 : AuxiliaryPolynomialExistence3 := by
  classical
  intro p _ K _ _ N q r₁ b c' l m T squareSite _ hr hb hc' hm hT
  have hA := ArithmeticCore.Roth2.exceptional_mass_bound_of_pow_two_bounds N (q + 1) b c' (l + 3) hb hc'
  rw [← hm] at hA
  obtain ⟨P, hP, hlo⟩ := exists_aux_var_of_exceptional_mass hA p (T * p ^ m) (Nat.mul_le_mul_right _ hT) K squareSite
  obtain ⟨Q, rfl⟩ := SectorVanishing.exists_rename_eq_of_supported hP.supp
  have hQ : Q ≠ 0 := fun h => hP.ne (by rw [h, map_zero])
  obtain ⟨a₀, ha₀⟩ : Q.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, support_eq_empty]; exact hQ
  have hq : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  set n₀ : ℤ := Finsupp.weight (wittCoordPowWeight p) a₀ with hn₀
  refine ⟨weightedHomogeneousComponent (wittCoordPowWeight p) n₀ Q, indexWeight p 1 a₀, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h' : a₀ ∈ (weightedHomogeneousComponent (wittCoordPowWeight p) n₀ Q).support := by
      rw [support_weightedHomogeneousComponent, Finset.mem_filter]; exact ⟨ha₀, rfl⟩
    rw [h] at h'
    simp at h'
  · refine mem_exactWeight_iff.2 fun a ha => ?_
    rw [support_weightedHomogeneousComponent, Finset.mem_filter] at ha
    rw [index_weight_one_eq_weight_div_pow, index_weight_one_eq_weight_div_pow, ha.2]
  · have h := hP.deg _ (map_domain_mem_support_rename ha₀)
    rw [weight_map_domain_eq_sector_weight] at h
    rw [SectorVanishing.indexWeight_constantDepth, div_le_iff₀ hq]
    calc (SectorVanishing.wt p a₀ : ℝ) ≤ ((N * ((l + 3 + (b + 1 + 2 * c')) * (T * p ^ m)) : ℕ) : ℝ) :=
          Nat.cast_le.2 h
      _ = _ := by push_cast; ring
  · intro f i
    rw [ev_matrix_weighted_homogeneous_component]
    refine mem_weightedDegGeOne.2 fun a ha => ?_
    have hmem := map_domain_mem_support_rename (support_weighted_homogeneous_component_subset _ _ _ ha)
    rw [map_ev_matrix_action_family (rename fun v : CoordIndex (fun _ : Fin N => m + 1) => v.1) (WittAuxiliary.wittVariables p K)
      (fun i j hj => by simp only [WittAuxiliary.wittVariables, WittVector.coeff_mk]; exact rename_X _ _) (squareSite f) Q] at hmem
    have h := hlo f i _ hmem
    rw [SectorVanishing.indexWeight_indicator_single, le_div_iff₀ hq]
    calc ((l : ℝ) + 3) * T * (p : ℝ) ^ m = (((l + 3) * (T * p ^ m) : ℕ) : ℝ) := by push_cast; ring
      _ ≤ _ := Nat.cast_le.2 h
  · intro f e he hMem
    rw [ev_matrix_weighted_homogeneous_component, ev_twist_weighted_homogeneous_component, firstCoordinateWeightAtLeast,
        mem_restrictSupport_iff]
    intro a ha
    have ha' := support_weighted_homogeneous_component_subset _ _ _ ha
    obtain ⟨i0, hEi0Ne⟩ := Function.ne_iff.1 he
    have hp : ¬ p ∣ e i0 := Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hEi0Ne) ((hMem i0).trans_lt hr)
    have h := tsub_le_iff_right.1 (le_origin_exponent_of_twist_mem_support hP f hp ha')
    have h' := (Nat.cast_le (α := ℝ)).2 h
    push_cast at h'
    show _ ≤ ((a (originWittCoord m N) : ℕ) : ℝ) / (p : ℝ) ^ m
    rw [le_div_iff₀ hq]
    push_cast
    linarith

end ArithmeticCore.Roth2.Subspace2
