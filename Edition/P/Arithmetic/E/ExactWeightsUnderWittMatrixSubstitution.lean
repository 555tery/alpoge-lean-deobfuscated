/- Reading edition
Builds a filtration from exact weights and uses Witt degree bounds for linear combinations
to prove that matrix substitution preserves monomial weights.
-/

module
public import P.Arithmetic.W.WittSubstitutionAndScalarRestriction

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore
namespace WittSubstitutionWeights
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

section gen
variable {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] {σ : Type} {dep : σ → ℕ}

theorem one_mem_exact_weight_zero (ω : σ → ℝ) : (1 : CoordPolynomial K dep) ∈ exactWeight p dep K ω 0 := by
  have h := weightedHomog_pow_mem (zero_mem (exactWeight p dep K ω 0)) 0
  simpa using h

theorem prod_mem_exactWeight {ω : σ → ℝ} {α : Type} (s : Finset α) (g : α → CoordPolynomial K dep) (e : α → ℝ)
    (h : ∀ i ∈ s, g i ∈ exactWeight p dep K ω (e i)) : ∏ i ∈ s, g i ∈ exactWeight p dep K ω (∑ i ∈ s, e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_mem_exact_weight_zero (p := p) (K := K) (dep := dep) ω
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact weightedHomog_mul_mem (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem X_mem_exactWeight (ω : σ → ℝ) (v : CoordIndex dep) : (X v : CoordPolynomial K dep) ∈ exactWeight p dep K ω
    (ω v.1.1 * coordWeight p v) := by
  rw [mem_exactWeight_iff]
  intro a ha
  have ha' : a ∈ (monomial (Finsupp.single v 1) (1 : K)).support := ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha'), indexWeight, Finsupp.weight_single, one_smul]

theorem constant_mem_exact_weight_zero (ω : σ → ℝ) (x : K) : (C x : CoordPolynomial K dep) ∈ exactWeight p dep K ω 0 := by
  rw [mem_exactWeight_iff]
  intro a ha
  rw [C_apply] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), indexWeight, map_zero]

variable (p K dep) in
def scaledWeightFiltration3 (ω : σ → ℝ) (c : ℝ) : WittAuxiliary.Filtration2 (CoordPolynomial K dep) where
  F γ := (exactWeight p dep K ω (c * γ)).toAddSubgroup
  one := by
    rw [Submodule.mem_toAddSubgroup]
    simpa using one_mem_exact_weight_zero (p := p) (K := K) (dep := dep) ω
  mul := by
    intro x y a b ha hb
    rw [Submodule.mem_toAddSubgroup] at ha hb ⊢
    have h := weightedHomog_mul_mem ha hb
    rw [Int.cast_add, mul_add]
    exact h

theorem mem_exact_weight_filtration_iff2 {ω : σ → ℝ} {c : ℝ} {γ : ℤ} {x : CoordPolynomial K dep} :
    x ∈ (scaledWeightFiltration3 p K dep ω c).F γ ↔ x ∈ exactWeight p dep K ω (c * γ) := Iff.rfl
end gen

section lin
variable {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] {ι : Type} {d n : ℕ}

abbrev wittVariableFiltration (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] (ι : Type) (d n : ℕ) (ω : ι → ℝ) (l : ι) :
    WittAuxiliary.Filtration2 (CoordPolynomial K (fun _ : ι × Fin d => n)) :=
  scaledWeightFiltration3 p K (fun _ : ι × Fin d => n) (fun q => ω q.1) (ω l * ((p : ℝ) / (p : ℝ) ^ n))

omit [Fact p.Prime] in
theorem compatible_pairing_sum_formula (ω : ι → ℝ) (l : ι) (j : ℕ) :
    ω l * ((p : ℝ) / (p : ℝ) ^ n) * (((1 * (p : ℤ) ^ j : ℤ)) : ℝ) = ω l * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
  push_cast
  rw [pow_succ]
  ring

theorem witt_variable_degree_bound (ω : ι → ℝ) (l : ι) (a : Fin d) (m : ℕ) :
    WittAuxiliary.HasWittDegreeBound (wittVariableFiltration p K ι d n ω l) 1 m (wittVariables p (fun _ : ι × Fin d => n) K (l, a)) := by
  intro j _
  rw [mem_exact_weight_filtration_iff2]
  simp only [wittVariables, WittVector.coeff_mk]
  split_ifs with h
  · have hx := X_mem_exactWeight (p := p) (K := K) (dep := fun _ : ι × Fin d => n) (fun q : ι × Fin d =>
      ω q.1) (⟨((l, a), j), h⟩ : CoordIndex (fun _ : ι × Fin d => n))
    rw [compatible_pairing_sum_formula]
    exact hx
  · exact zero_mem _

theorem witt_constant_degree_bound (ω : ι → ℝ) (l : ι) (m : ℕ) (c : WittVector p K) :
    WittAuxiliary.HasWittDegreeBound (wittVariableFiltration p K ι d n ω l) 0 m (WittVector.map (C :
        K →+* CoordPolynomial K (fun _ : ι × Fin d => n)) c) := by
  intro j _
  rw [mem_exact_weight_filtration_iff2, WittVector.map_coeff]
  simpa using constant_mem_exact_weight_zero (p := p) (dep := fun _ : ι × Fin d => n) (fun q : ι × Fin d => ω q.1) (c.coeff j)

theorem witt_linear_combination_degree_bound (ω : ι → ℝ) (l : ι) (m : ℕ) (c : Fin d → WittVector p K) :
    WittAuxiliary.HasWittDegreeBound (wittVariableFiltration p K ι d n ω l) 1 m
      (∑ a : Fin d, WittVector.map (C : K →+* CoordPolynomial K (fun _ : ι × Fin d => n)) (c a) *
        wittVariables p (fun _ : ι × Fin d => n) K (l, a)) :=
  WittAuxiliary.HasWittDegreeBound.sum2 fun a _ => ((witt_constant_degree_bound ω l m (c a)).mul
      (witt_variable_degree_bound ω l a m)).of_eq2 (zero_add 1)

theorem witt_linear_coeff_mem_exact_weight (ω : ι → ℝ) (c : Fin d → Fin d → WittVector p K) (v : CoordIndex (fun _ : ι × Fin d => n)) :
    (∑ a : Fin d, WittVector.map (C : K →+* CoordPolynomial K (fun _ : ι × Fin d => n)) (c v.1.1.2 a) *
        wittVariables p (fun _ : ι × Fin d => n) K (v.1.1.1, a)).coeff v.1.2 ∈
      exactWeight p (fun _ : ι × Fin d => n) K (fun q => ω q.1) ((fun q : ι × Fin d => ω q.1) v.1.1 * coordWeight p v) := by
  have h := witt_linear_combination_degree_bound (n := n) ω v.1.1.1 v.1.2 (c v.1.1.2) v.1.2 le_rfl
  rw [mem_exact_weight_filtration_iff2, compatible_pairing_sum_formula] at h
  exact h
end lin
end WittSubstitutionWeights

open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial WittSubstitutionWeights in
theorem witt_subst_monomial_mem_exact_weight : SubstPreservesWeight := by
  intro p _ K _ ι d n c ω a
  simp only [wittLinearSubstitution, ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  have e : indexWeight p (fun q : ι × Fin d => ω q.1) a =
      ∑ v ∈ a.support, (a v : ℝ) * ((fun q : ι × Fin d => ω q.1) v.1.1 * coordWeight p v) := by
    simp only [indexWeight, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]
  rw [e]
  exact prod_mem_exactWeight _ _ _ fun v _ => weightedHomog_pow_mem (witt_linear_coeff_mem_exact_weight ω c v) (a v)

end ArithmeticCore
