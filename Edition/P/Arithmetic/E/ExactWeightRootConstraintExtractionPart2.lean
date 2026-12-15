/- Reading edition
Tracks outer slot weights through moving coordinate substitutions and derivatives to
extract a nonzero component of exact weight satisfying the original root constraints.
-/

module
public import P.Arithmetic.R.RootConstraintReductionConditions

@[expose] public section

noncomputable section
namespace ArithmeticCore.Gadget.LocalCertificateExistence
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

namespace ExactWeightRootComponentExists

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ}

variable (p m) in
private def shearWeight (v : CoordIndex (constantDepth 3 (m + 1))) : ℤ := if v.1.1 = 1 then 0 else (p : ℤ) ^ v.1.2

omit [Fact p.Prime] in
private theorem witt_degree_bound_variable2 (σ : ℤ) (t : Fin 3) :
    WittAuxiliary.HasWittDegreeBound (WittAuxiliary.weightFiltration2 K fun v => σ * shearWeight p m v) (if t = 1 then 0 else σ) m (wittVariables p (constantDepth 3 (m + 1)) K t) := by
  intro j hj
  have hj' : j < constantDepth 3 (m + 1) t := Nat.lt_succ_of_le hj
  let w : CoordIndex (constantDepth 3 (m + 1)) := ⟨(t, j), hj'⟩
  have hc : (wittVariables p (constantDepth 3 (m + 1)) K t).coeff j = X w := by
    rw [wittVariables, WittVector.coeff_mk, dite_eq_left hj']
  have hw : (if t = 1 then 0 else σ) * (p : ℤ) ^ j = σ * shearWeight p m w := by
    by_cases ht : t = 1 <;> simp [shearWeight, w, ht]
  rw [hc, hw]
  exact WittAuxiliary.X_mem_weightFiltration (R := K) (fun v => σ * shearWeight p m v) w

private theorem witt_degree_bound_constant (σ : ℤ) (θ : WittVector p K) :
    WittAuxiliary.HasWittDegreeBound (WittAuxiliary.weightFiltration2 K fun v => σ * shearWeight p m v) 0 m (WittVector.map (C : K →+* CoordPolynomial K (constantDepth 3 (m + 1))) θ) := by
  intro j _
  rw [WittVector.map_coeff, zero_mul]
  exact WittAuxiliary.C_mem_weightFiltration _ _

private theorem moving_coordinates_degree_bound (σ : ℤ) (θ : WittVector p K) (e : ℕ) (i : Fin 2) :
    WittAuxiliary.HasWittDegreeBound (WittAuxiliary.weightFiltration2 K fun v => σ * shearWeight p m v) σ m (wittShear p K m θ e i) := by
  have h0 := witt_degree_bound_variable2 (p := p) (K := K) (m := m) σ 0
  have h1 := witt_degree_bound_variable2 (p := p) (K := K) (m := m) σ 1
  have h2 := witt_degree_bound_variable2 (p := p) (K := K) (m := m) σ 2
  rw [ite_eq_right (by decide)] at h0 h2
  rw [ite_eq_left rfl] at h1
  have hθ := ((witt_degree_bound_constant σ θ).mul h0).of_eq2 (zero_add σ)
  have hl := ((h1.pow e).mul h2).of_eq2 (δ := σ) (by ring)
  fin_cases i
  · exact h0
  · exact hθ.add hl

private theorem outer_weight_eq_sum_slot_degrees {θ : WittVector p K} {e : ℕ} {a : WittMultiIndex (constantDepth 2 (m + 1))} {c : K}
    {b : WittMultiIndex (constantDepth 3 (m + 1))} (hb : b ∈ (ev K _ (wittShear p K m θ e) (monomial a c)).support) :
    Finsupp.weight (shearWeight p m) b = ∑ i, (slotDegree p a i : ℤ) := by
  have key : ∀ σ : ℤ, σ * Finsupp.weight (shearWeight p m) b ≤ σ * ∑ i, (slotDegree p a i : ℤ) := by
    intro σ
    have hMonomialEvalMem : ev K _ (wittShear p K m θ e) (monomial a c) ∈
        (WittAuxiliary.weightFiltration2 K fun v => σ * shearWeight p m v).F (σ * ∑ i, (slotDegree p a i : ℤ)) := by
      refine ev_mem_filtration_of_slot_bound (K := K) (dep := constantDepth 2 (m + 1)) (WittAuxiliary.weightFiltration2 K fun v => σ * shearWeight p m v) (WittAuxiliary.weightFiltration_monotone _)
        (fun c => ?_) (z := wittShear p K m θ e) (g := fun _ => σ) (fun i j hj => ?_) fun a' ha' => ?_
      · rw [algebraMap_eq]; exact WittAuxiliary.C_mem_weightFiltration _ c
      · exact moving_coordinates_degree_bound σ θ e i j (Nat.le_of_lt_succ hj)
      · rw [Finset.mem_singleton.1 (support_monomial_subset ha'), Finset.mul_sum]
    have hle := WittAuxiliary.mem_weightFiltration_iff.1 hMonomialEvalMem b hb
    have hσ : Finsupp.weight (fun v => σ * shearWeight p m v) b = σ * Finsupp.weight (shearWeight p m) b := by
      simp only [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, mul_smul_comm]
    rwa [hσ] at hle
  have h1 := key 1
  have h2 := key (-1)
  linarith

private theorem exists_support_weight_of_sheared_derivative {θ : WittVector p K} {e : ℕ} {I : WittMultiIndex (constantDepth 2 (m + 1))}
    {P : CoordPolynomial K (constantDepth 2 (m + 1))} {b : WittMultiIndex (constantDepth 3 (m + 1))}
    (hb : b ∈ (ev K _ (wittShear p K m θ e) (D p K I P)).support) :
    ∃ a ∈ P.support,
      indexWeight p 1 a = (Finsupp.weight (shearWeight p m) b : ℤ) * ((p : ℝ) / (p : ℝ) ^ (m + 1)) + indexWeight p 1 I := by
  classical
  rw [(D p K I P).as_sum, map_sum] at hb
  obtain ⟨a', ha', hb'⟩ := Finset.mem_biUnion.1 (support_sum hb)
  obtain ⟨a, ha, hAuxA⟩ := slot_degree_of_mem_diff_support ha'
  refine ⟨a, ha, ?_⟩
  rw [outer_weight_eq_sum_slot_degrees hb']
  simp only [indexWeight_eq_sum, hAuxA, Pi.add_apply, Pi.one_apply, Fin.sum_univ_two]
  push_cast
  ring

private theorem exact_weight_part_mem_moving_space {θ : WittVector p K} {e : ℕ} {g γ : ℝ} {P P' : CoordPolynomial K (constantDepth 2 (m + 1))}
    (h : P + P' ∈ movingDerivativeSupportSpace p K m θ e g) (hP : ∀ a ∈ P.support, indexWeight p 1 a = γ)
    (hP' : ∀ a ∈ P'.support, indexWeight p 1 a ≠ γ) : P ∈ movingDerivativeSupportSpace p K m θ e g := by
  simp only [movingDerivativeSupportSpace, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.coe_comp, Function.comp_apply,
    AlgHom.toLinearMap_apply] at h ⊢
  intro I
  have hI : ∀ b ∈ (ev K _ (wittShear p K m θ e) (D p K I (P + P'))).support,
      g - ((e : ℝ) + m + 1) * indexWeight p 1 I ≤ (b (parameterCoord m) : ℝ) / (p : ℝ) ^ m := h I
  show ∀ b ∈ (ev K _ (wittShear p K m θ e) (D p K I P)).support,
    g - ((e : ℝ) + m + 1) * indexWeight p 1 I ≤ (b (parameterCoord m) : ℝ) / (p : ℝ) ^ m
  intro b hb
  refine hI b ?_
  have hb' : b ∉ (ev K _ (wittShear p K m θ e) (D p K I P')).support := fun hb' => by
    obtain ⟨a, ha, hd⟩ := exists_support_weight_of_sheared_derivative hb
    obtain ⟨a', ha', hd'⟩ := exists_support_weight_of_sheared_derivative hb'
    exact hP' a' ha' (by rw [hd', ← hd, hP a ha])
  rw [map_add, map_add, mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    notMem_support_iff.1 hb', add_zero]
  exact mem_support_iff.1 hb

end ExactWeightRootComponentExists

open ExactWeightRootComponentExists in
theorem exists_exact_weight_root_component : ExactWeightRootComponentExists := by
  intro p _ K _ m q θ r l T s P h h0
  classical
  obtain ⟨a₀, ha₀⟩ := support_nonempty.2 h0
  set P₁ := weightedHomogeneousComponent (fun v => (1 : Fin 2 → ℝ) v.1.1 * coordWeight p v) (indexWeight p 1 a₀) P
  have hc : ∀ a, P₁.coeff a = if indexWeight p 1 a = indexWeight p 1 a₀ then P.coeff a else 0 := fun a =>
    coeff_weightedHomogeneousComponent _ _ _
  have hsupp : ∀ a ∈ P₁.support, indexWeight p 1 a = indexWeight p 1 a₀ ∧ a ∈ P.support := fun a ha => by
    rw [mem_support_iff, hc] at ha
    simpa using ha
  have hIndexWeightNe : ∀ a ∈ (P - P₁).support, indexWeight p 1 a ≠ indexWeight p 1 a₀ := fun a ha hDegreeEq => by
    rw [mem_support_iff, coeff_sub, hc, ite_eq_left hDegreeEq, sub_self] at ha
    exact ha rfl
  refine ⟨P₁, indexWeight p 1 a₀, fun hz => ?_, ?_, mem_exactWeight_iff.2 fun a ha => (hsupp a ha).1⟩
  · have := hc a₀
    rw [hz, ite_eq_left rfl, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this
    exact mem_support_iff.1 ha₀ this.symm
  simp only [rootConstraintSpace, Submodule.mem_inf, Submodule.mem_iInf] at h ⊢
  refine ⟨mem_weightAtMost_iff.2 fun a ha => mem_weightAtMost_iff.1 h.1 a (hsupp a ha).2, fun v e he hEval => ?_⟩
  refine exact_weight_part_mem_moving_space (P' := P - P₁) ?_ (fun a ha => (hsupp a ha).1) hIndexWeightNe
  rw [add_sub_cancel]
  exact h.2 v e he hEval

end ArithmeticCore.Gadget.LocalCertificateExistence
