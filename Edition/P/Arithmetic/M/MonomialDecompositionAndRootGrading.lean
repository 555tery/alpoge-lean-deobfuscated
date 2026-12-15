/- Reading edition
Constructs a bounded degree monomial decomposition using a swapped binary form and proves
that weighted homogeneous components preserve the root constraints.
-/

import P.Arithmetic.W.WittEvaluationWeightsAndScaling
import P.CoordinateModels.B.BinaryHomogeneousIdealMembership

section

noncomputable section
namespace ArithmeticCore.SquarefreeHomogeneousForm.MonicPolynomialData
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.HeightElimination
    ArithmeticCore.SquarefreeHomogeneousForm
open AuxiliaryTheory.CoordinateModels.WittPolynomials.WeightBounds (X_pow_mul_mem_ideal_sup)

namespace boundedMonomialDecomposition

variable {K : Type} [Field K] {d r : ℕ}

theorem total_degree_le_of_is_homogeneous {σ : Type} {φ : MvPolynomial σ K} {n : ℕ}
    (hφ : φ.IsHomogeneous n) : φ.totalDegree ≤ n := by
  by_cases h0 : φ = 0
  · simp [h0]
  · exact (hφ.totalDegree h0).le

theorem total_degree_sum_le {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ K) (n : ℕ)
    (hf : ∀ j ∈ s, (f j).totalDegree ≤ n) : (∑ j ∈ s, f j).totalDegree ≤ n :=
  (totalDegree_finsetSum _ _).trans (Finset.sup_le hf)

theorem total_degree_nat_cast3 {σ : Type} (n : ℕ) : ((n : MvPolynomial σ K)).totalDegree = 0 := by
  rw [← map_natCast (C : K →+* MvPolynomial σ K) n]
  exact totalDegree_C _

def reversedCopyIndices (r : ℕ) (i : Fin d) : Fin 2 → Constraint r × Fin d :=
  ![(Constraint.numeratorVar, i), (Constraint.denominatorVar, i)]

def hFrameCancel (h : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K :=
  rename (Equiv.swap (0 : Fin 2) 1) h

theorem swap_binary_variables_ne_zero {h : MvPolynomial (Fin 2) K} (h0 : h ≠ 0) : hFrameCancel h ≠ 0 := by
  intro e
  apply h0
  exact rename_injective _ (Equiv.swap (0 : Fin 2) 1).injective (by rw [map_zero]; exact e)

theorem swap_binary_variables_homogeneous {h : MvPolynomial (Fin 2) K} {δ : ℕ} (hh : h.IsHomogeneous δ) :
    (hFrameCancel h).IsHomogeneous δ :=
  hh.rename_isHomogeneous

theorem rename_swap_eq_polynomial_copy (h : Fin d → MvPolynomial (Fin 2) K) (i : Fin d) :
    rename (reversedCopyIndices r i) (hFrameCancel (h i)) = evalCopyForm K d r h i := by
  have e : (rename (reversedCopyIndices r i) : MvPolynomial (Fin 2) K →ₐ[K] _).comp
      (rename (Equiv.swap (0 : Fin 2) 1)) = aeval ![X (Constraint.denominatorVar, i), X (Constraint.numeratorVar, i)] :=
    algHom_ext fun j => by fin_cases j <;> simp [reversedCopyIndices]
  exact DFunLike.congr_fun e (h i)

def copyBilinearForm (r : ℕ) (i : Fin d) : MvPolynomial (Constraint r × Fin d) K :=
  X (Constraint.bezoutFirst, i) * X (Constraint.denominatorVar, i) + X (Constraint.bezoutSecond, i) * X (Constraint.numeratorVar, i)

def binomialCoefficientMonomial (r : ℕ) (i : Fin d) (G k : ℕ) : MvPolynomial (Constraint r × Fin d) K :=
  X (Constraint.bezoutFirst, i) ^ k * X (Constraint.bezoutSecond, i) ^ (G - k) *
      (G.choose k : MvPolynomial (Constraint r × Fin d) K)

def linearFormGeometricSum (r : ℕ) (i : Fin d) (c : K) (G : ℕ) : MvPolynomial (Constraint r × Fin d) K :=
  ∑ j ∈ Finset.range G, copyBilinearForm r i ^ j * C c ^ (G - 1 - j)

theorem linear_form_total_degree_le_two (i : Fin d) :
    (copyBilinearForm (K := K) r i).totalDegree ≤ 2 := by
  unfold copyBilinearForm
  refine (totalDegree_add _ _).trans (max_le ?_ ?_) <;>
    refine (totalDegree_mul _ _).trans ?_ <;> simp

theorem binomial_monomial_total_degree_le (i : Fin d) {G k : ℕ} (hk : k ≤ G) :
    (binomialCoefficientMonomial (K := K) r i G k).totalDegree ≤ G := by
  unfold binomialCoefficientMonomial
  have h1 := totalDegree_mul (X (Constraint.bezoutFirst, i) ^ k * X (Constraint.bezoutSecond, i) ^ (G - k) :
    MvPolynomial (Constraint r × Fin d) K) (G.choose k : MvPolynomial (Constraint r × Fin d) K)
  have h2 := totalDegree_mul (X (Constraint.bezoutFirst, i) ^ k : MvPolynomial (Constraint r × Fin d) K)
    (X (Constraint.bezoutSecond, i) ^ (G - k))
  rw [total_degree_nat_cast3] at h1
  simp only [totalDegree_X_pow] at h2
  omega

theorem linear_geometric_sum_degree_le (i : Fin d) (c : K) (G : ℕ) :
    (linearFormGeometricSum r i c G).totalDegree ≤ 2 * G := by
  refine total_degree_sum_le _ _ _ fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  have h1 := totalDegree_mul (copyBilinearForm (K := K) r i ^ j) (C c ^ (G - 1 - j))
  have h2 := totalDegree_pow (copyBilinearForm (K := K) r i) j
  have h3 := Nat.mul_le_mul_left j (linear_form_total_degree_le_two (K := K) (r := r) i)
  have h4 : (C c ^ (G - 1 - j) : MvPolynomial (Constraint r × Fin d) K).totalDegree = 0 := by
    rw [← map_pow, totalDegree_C]
  omega

theorem exists_linear_power_decomposition (h : Fin d → MvPolynomial (Fin 2) K) (δ G : ℕ) (i : Fin d)
    (h0 : h i ≠ 0)
    (hh : (h i).IsHomogeneous δ) :
    ∃ Q₁ Q₂ : MvPolynomial (Constraint r × Fin d) K, Q₁.totalDegree ≤ 2 * G ∧ Q₂.totalDegree ≤ G + δ ∧
      evalCopyForm K d r h i * Q₁ + X (Constraint.denominatorVar, i) ^ G * Q₂ =
        X (Constraint.denominatorVar, i) ^ δ * copyBilinearForm r i ^ G := by
  have key : ∀ k : ℕ, ∃ q₁ q₂ : MvPolynomial (Fin 2) K, q₁.IsHomogeneous G ∧ q₂.IsHomogeneous δ ∧
      (k ≤ G → X 1 ^ δ * (X 1 ^ k * X 0 ^ (G - k)) = hFrameCancel (h i) * q₁ + X 1 ^ G * q₂) := by
    intro k
    by_cases hk : k ≤ G
    · have hF : (X 1 ^ k * X 0 ^ (G - k) : MvPolynomial (Fin 2) K).IsHomogeneous G := by
        have := (isHomogeneous_X_pow (R := K) (1 : Fin 2) k).mul
            (isHomogeneous_X_pow (R := K) (0 : Fin 2) (G - k))
        convert this using 1
        omega
      obtain ⟨q₁, q₂, h₁, h₂, e⟩ := X_pow_mul_mem_ideal_sup (swap_binary_variables_ne_zero h0) (swap_binary_variables_homogeneous hh) hF
          (G := G) le_rfl
      exact ⟨q₁, q₂, h₁, by convert h₂ using 1; omega, fun _ => e⟩
    · exact ⟨0, 0, isHomogeneous_zero _ _ _, isHomogeneous_zero _ _ _, fun h' => absurd h' hk⟩
  choose q₁ q₂ h₁ h₂ e using key
  refine ⟨∑ k ∈ Finset.range (G + 1), binomialCoefficientMonomial r i G k * rename (reversedCopyIndices r i) (q₁ k),
    ∑ k ∈ Finset.range (G + 1), binomialCoefficientMonomial r i G k * rename (reversedCopyIndices r i) (q₂ k), ?_, ?_, ?_⟩
  · refine total_degree_sum_le _ _ _ fun k hk => ?_
    have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact (totalDegree_mul _ _).trans ((add_le_add (binomial_monomial_total_degree_le i hk')
      ((totalDegree_rename_le _ _).trans (total_degree_le_of_is_homogeneous (h₁ k)))).trans
          (by omega))
  · refine total_degree_sum_le _ _ _ fun k hk => ?_
    have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact (totalDegree_mul _ _).trans ((add_le_add (binomial_monomial_total_degree_le i hk')
      ((totalDegree_rename_le _ _).trans (total_degree_le_of_is_homogeneous (h₂ k)))).trans
          (by omega))
  · rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, copyBilinearForm, add_pow,
        Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hRenameEq := congrArg (rename (reversedCopyIndices r i)) (e k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
    have hAssignZero : reversedCopyIndices r i 0 = (Constraint.numeratorVar, i) := rfl
    have f1 : reversedCopyIndices r i 1 = (Constraint.denominatorVar, i) := rfl
    simp only [map_mul, map_add, map_pow, rename_X, rename_swap_eq_polynomial_copy, hAssignZero, f1] at hRenameEq
    unfold binomialCoefficientMonomial
    simp only [mul_pow]
    linear_combination (-(X (Constraint.bezoutFirst, i) ^ k * X (Constraint.bezoutSecond, i) ^ (G - k) *
      (G.choose k : MvPolynomial (Constraint r × Fin d) K))) * hRenameEq

end boundedMonomialDecomposition

open boundedMonomialDecomposition in
theorem bounded_monomial_decomposition : boundedMonomialDecomposition := by
  intro K _ d r h δ G c i h0 hh _
  obtain ⟨Q₁, Q₂, hQ₁, hQ₂, hsum⟩ := exists_linear_power_decomposition (r := r) h (δ i) G i h0 hh
  refine ⟨Q₁, Q₂, -(X (Constraint.denominatorVar, i) ^ δ i * linearFormGeometricSum r i c G), hQ₁, hQ₂, ?_, ?_⟩
  · rw [totalDegree_neg]
    have := totalDegree_mul (X (Constraint.denominatorVar, i) ^ δ i : MvPolynomial (Constraint r × Fin d) K)
      (linearFormGeometricSum r i c G)
    have := linear_geometric_sum_degree_le (r := r) i c G
    simp only [totalDegree_X_pow] at *
    omega
  · have hg : linearFormGeometricSum r i c G * (copyBilinearForm r i - C c) = copyBilinearForm r i ^ G - C c ^ G :=
      geom_sum₂_mul _ _ _
    have hb : copiedBezoutRelation K d r c i = copyBilinearForm r i - C c := rfl
    rw [hb]
    linear_combination (-1 : MvPolynomial (Constraint r × Fin d) K) * hsum + X
        (Constraint.denominatorVar, i) ^ δ i * hg

end ArithmeticCore.SquarefreeHomogeneousForm.MonicPolynomialData

end

end

section

noncomputable section
namespace ArithmeticCore.SquarefreeHomogeneousForm.MonicPolynomialData
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.HeightElimination
    ArithmeticCore.SquarefreeHomogeneousForm

namespace RootConstraintClosedUnderWeightedComponents

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ}

variable (p m) in
private def outerSlotWeight (v : CoordIndex (constantDepth 3 (m + 1))) : ℤ := if v.1.1 = 1 then 0 else (p : ℤ) ^ v.1.2

omit [Fact p.Prime] in
private theorem witt_variables_has_witt_degree_bound2 (σ : ℤ) (t : Fin 3) :
    WittAuxiliary.HasWittDegreeBound (WittAuxiliary.weightFiltration2 K fun v => σ * outerSlotWeight p m v) (if t = 1 then 0 else σ) m
        (wittVariables p (constantDepth 3 (m + 1)) K t) := by
  intro j hj
  have hj' : j < constantDepth 3 (m + 1) t := Nat.lt_succ_of_le hj
  let w : CoordIndex (constantDepth 3 (m + 1)) := ⟨(t, j), hj'⟩
  have hc : (wittVariables p (constantDepth 3 (m + 1)) K t).coeff j = X w := by
    rw [wittVariables, WittVector.coeff_mk, dite_eq_left hj']
  have hw : (if t = 1 then 0 else σ) * (p : ℤ) ^ j = σ * outerSlotWeight p m w := by
    by_cases ht : t = 1 <;> simp [outerSlotWeight, w, ht]
  rw [hc, hw]
  exact WittAuxiliary.X_mem_weightFiltration (R := K) (fun v => σ * outerSlotWeight p m v) w

private theorem map_C_has_witt_degree_bound_zero (σ : ℤ) (θ : WittVector p K) :
    WittAuxiliary.HasWittDegreeBound (WittAuxiliary.weightFiltration2 K fun v => σ * outerSlotWeight p m v) 0 m
        (WittVector.map (C : K →+* CoordPolynomial K (constantDepth 3 (m + 1))) θ) := by
  intro j _
  rw [WittVector.map_coeff, zero_mul]
  exact WittAuxiliary.C_mem_weightFiltration _ _

private theorem moving_coordinates_has_witt_degree_bound (σ : ℤ) (θ : WittVector p K) (e : ℕ) (i : Fin 2) :
    WittAuxiliary.HasWittDegreeBound (WittAuxiliary.weightFiltration2 K fun v =>
        σ * outerSlotWeight p m v) σ m (wittShear p K m θ e i) := by
  have h0 := witt_variables_has_witt_degree_bound2 (p := p) (K := K) (m := m) σ 0
  have h1 := witt_variables_has_witt_degree_bound2 (p := p) (K := K) (m := m) σ 1
  have h2 := witt_variables_has_witt_degree_bound2 (p := p) (K := K) (m := m) σ 2
  rw [ite_eq_right (by decide)] at h0 h2
  rw [ite_eq_left rfl] at h1
  have hθ := ((map_C_has_witt_degree_bound_zero σ θ).mul h0).of_eq2 (zero_add σ)
  have hl := ((h1.pow e).mul h2).of_eq2 (δ := σ) (by ring)
  fin_cases i
  · exact h0
  · exact hθ.add hl

private theorem weight_ev_monomial_eq_sum_slot_degree {θ : WittVector p K} {e : ℕ} {a : WittMultiIndex (constantDepth 2 (m + 1))} {c : K}
    {b : WittMultiIndex (constantDepth 3 (m + 1))} (hb : b ∈ (ev K _ (wittShear p K m θ e) (monomial a c)).support) :
    Finsupp.weight (outerSlotWeight p m) b = ∑ i, (slotDegree p a i : ℤ) := by
  have key : ∀ σ : ℤ, σ * Finsupp.weight (outerSlotWeight p m) b ≤ σ * ∑ i, (slotDegree p a i : ℤ) := by
    intro σ
    have hMonomialEvalMem : ev K _ (wittShear p K m θ e) (monomial a c) ∈
        (WittAuxiliary.weightFiltration2 K fun v => σ * outerSlotWeight p m v).F (σ * ∑ i, (slotDegree p a i : ℤ)) := by
      refine ev_mem_filtration_of_slot_bound (K := K) (dep := constantDepth 2 (m + 1))
          (WittAuxiliary.weightFiltration2 K fun v => σ * outerSlotWeight p m v)
          (WittAuxiliary.weightFiltration_monotone _)
        (fun c => ?_) (z := wittShear p K m θ e) (g := fun _ => σ)
            (fun i j hj => ?_) fun a' ha' => ?_
      · rw [algebraMap_eq]; exact WittAuxiliary.C_mem_weightFiltration _ c
      · exact moving_coordinates_has_witt_degree_bound σ θ e i j (Nat.le_of_lt_succ hj)
      · rw [Finset.mem_singleton.1 (support_monomial_subset ha'), Finset.mul_sum]
    have hle := WittAuxiliary.mem_weightFiltration_iff.1 hMonomialEvalMem b hb
    have hσ : Finsupp.weight (fun v => σ * outerSlotWeight p m v) b = σ * Finsupp.weight (outerSlotWeight p m) b := by
      simp only [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, mul_smul_comm]
    rwa [hσ] at hle
  have h1 := key 1
  have h2 := key (-1)
  linarith

omit [Fact p.Prime] in
private theorem perturbation_weight_eq_slot_sum (a : WittMultiIndex (constantDepth 2 (m + 1))) :
    Finsupp.weight (wittDegreeWeight p (constantDepth 2 (m + 1))) a = ∑ i, slotDegree p a i := by
  induction a using Finsupp.induction_linear with
  | zero => simp [slotDegree]
  | add a b ha hb =>
    rw [map_add, ha, hb, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp [slotDegree]
  | single v k =>
    rw [Finsupp.weight_single, Finset.sum_eq_single v.1.1]
    · simp [slotDegree, wittDegreeWeight, Finsupp.weight_single]
    · intro i _ hi
      simp [slotDegree, Finsupp.weight_single, Ne.symm hi]
    · simp

private theorem weight_of_moving_derivative_support {θ : WittVector p K} {e : ℕ} {I : WittMultiIndex (constantDepth 2 (m + 1))}
    {P : CoordPolynomial K (constantDepth 2 (m + 1))} {b : WittMultiIndex (constantDepth 3 (m + 1))}
    (hb : b ∈ (ev K _ (wittShear p K m θ e) (D p K I P)).support) :
    ∃ a ∈ P.support, (Finsupp.weight (wittDegreeWeight p (constantDepth 2 (m + 1))) a : ℤ) =
      Finsupp.weight (outerSlotWeight p m) b + Finsupp.weight (wittDegreeWeight p (constantDepth 2 (m + 1))) I := by
  classical
  rw [(D p K I P).as_sum, map_sum] at hb
  obtain ⟨a', ha', hb'⟩ := Finset.mem_biUnion.1 (support_sum hb)
  obtain ⟨a, ha, hAuxA⟩ := slot_degree_of_mem_diff_support ha'
  refine ⟨a, ha, ?_⟩
  rw [weight_ev_monomial_eq_sum_slot_degree hb', perturbation_weight_eq_slot_sum, perturbation_weight_eq_slot_sum, hAuxA]
  simp [Finset.sum_add_distrib]

private theorem homogeneous_summand_mem_derivative_space {θ : WittVector p K} {e : ℕ} {g : ℝ}
    {P P' : CoordPolynomial K (constantDepth 2 (m + 1))} {N : ℕ}
    (h : P + P' ∈ movingDerivativeSupportSpace p K m θ e g)
    (hP : ∀ a ∈ P.support, Finsupp.weight (wittDegreeWeight p (constantDepth 2 (m + 1))) a = N)
    (hP' : ∀ a ∈ P'.support, Finsupp.weight (wittDegreeWeight p (constantDepth 2 (m + 1))) a ≠ N) :
    P ∈ movingDerivativeSupportSpace p K m θ e g := by
  simp only [movingDerivativeSupportSpace, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.coe_comp,
      Function.comp_apply,
    AlgHom.toLinearMap_apply] at h ⊢
  intro I
  have hI : ∀ b ∈ (ev K _ (wittShear p K m θ e) (D p K I (P + P'))).support,
      g - ((e : ℝ) + m + 1) * indexWeight p 1 I ≤ (b (parameterCoord m) : ℝ) / (p : ℝ) ^ m := h I
  show ∀ b ∈ (ev K _ (wittShear p K m θ e) (D p K I P)).support,
    g - ((e : ℝ) + m + 1) * indexWeight p 1 I ≤ (b (parameterCoord m) : ℝ) / (p : ℝ) ^ m
  intro b hb
  refine hI b ?_
  have hb' : b ∉ (ev K _ (wittShear p K m θ e) (D p K I P')).support := fun hb' => by
    obtain ⟨a, ha, hd⟩ := weight_of_moving_derivative_support hb
    obtain ⟨a', ha', hd'⟩ := weight_of_moving_derivative_support hb'
    refine hP' a' ha' ?_
    have := hP a ha
    omega
  rw [map_add, map_add, mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    notMem_support_iff.1 hb', add_zero]
  exact mem_support_iff.1 hb

end RootConstraintClosedUnderWeightedComponents

open RootConstraintClosedUnderWeightedComponents in
theorem moving_derivative_support_graded : RootConstraintClosedUnderWeightedComponents := by
  intro p _ K _ m q θ R l T s P N h
  classical
  set P₁ := weightedHomogeneousComponent (wittDegreeWeight p (constantDepth 2 (m + 1))) N P
  have hc : ∀ a, P₁.coeff a =
      if Finsupp.weight (wittDegreeWeight p (constantDepth 2 (m + 1))) a = N then P.coeff a else 0 := fun a =>
    coeff_weightedHomogeneousComponent _ _ _
  have hsupp : ∀ a ∈ P₁.support, Finsupp.weight (wittDegreeWeight p (constantDepth 2 (m + 1))) a = N ∧
      a ∈ P.support :=
    fun a ha => by
      rw [mem_support_iff, hc] at ha
      simpa using ha
  have hRest : ∀ a ∈ (P - P₁).support, Finsupp.weight (wittDegreeWeight p (constantDepth 2 (m + 1))) a ≠ N :=
      fun a ha hw => by
    rw [mem_support_iff, coeff_sub, hc, ite_eq_left hw, sub_self] at ha
    exact ha rfl
  simp only [rootConstraintSpace, Submodule.mem_inf, Submodule.mem_iInf] at h ⊢
  refine ⟨mem_weightAtMost_iff.2 fun a ha => mem_weightAtMost_iff.1 h.1 a (hsupp a ha).2, fun v e he hEval => ?_⟩
  refine homogeneous_summand_mem_derivative_space (P' := P - P₁) ?_ (fun a ha => (hsupp a ha).1) hRest
  rw [add_sub_cancel]
  exact h.2 v e he hEval

end ArithmeticCore.SquarefreeHomogeneousForm.MonicPolynomialData

end

end
