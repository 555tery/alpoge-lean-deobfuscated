/- Reading edition
Constructs an invertible weighted shear preserving the maximal weight and first variable
degree while converting rational edge root multiplicity into trailing degree.
-/

module
public import P.Arithmetic.P.PolynomialValueSetsOnIntegerLattice

@[expose] public section

noncomputable section
namespace ArithmeticCore.Deduction2.BinaryValues2
open MvPolynomial
open scoped Polynomial

namespace WeightedShear

def shearWeights (n : ℕ) : Fin 2 → ℕ := ![n, 1]

theorem wt_eq_cast_finsupp_weight (n : ℕ) (m : Fin 2 →₀ ℕ) :
    wt (n : ℚ) m = ((Finsupp.weight (shearWeights n) m : ℕ) : ℚ) := by
  simp [wt, Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two, shearWeights]

def shearImages (n : ℕ) (a s : ℚ) : Fin 2 → BinaryPolynomial2 := ![C s * X 0 + C a * X 1 ^ n, X 1]

def weightedShearHom (n : ℕ) (a s : ℚ) : BinaryPolynomial2 →ₐ[ℚ] BinaryPolynomial2 := aeval (shearImages n a s)

def inverseWeightedShear (n : ℕ) (a s : ℚ) : BinaryPolynomial2 →ₐ[ℚ] BinaryPolynomial2 :=
  aeval ![C s⁻¹ * X 0 - C (s⁻¹ * a) * X 1 ^ n, X 1]

def weightedShearEquiv (n : ℕ) (a s : ℚ) (hs : s ≠ 0) : BinaryPolynomial2 ≃ₐ[ℚ] BinaryPolynomial2 :=
  AlgEquiv.ofAlgHom (weightedShearHom n a s) (inverseWeightedShear n a s)
    (by
      have h : C s * C s⁻¹ = (1 : BinaryPolynomial2) := by rw [← C_mul, mul_inv_cancel₀ hs, C_1]
      refine MvPolynomial.algHom_ext fun i => ?_
      fin_cases i
      · simp only [weightedShearHom, inverseWeightedShear, shearImages, AlgHom.comp_apply, aeval_X, map_sub, map_mul,
          Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one, AlgHom.coe_id, id_eq, aeval_C,
          algebraMap_eq, map_pow]
        linear_combination X 0 * h
      · simp [weightedShearHom, inverseWeightedShear, shearImages])
    (by
      have h : C s * C s⁻¹ = (1 : BinaryPolynomial2) := by rw [← C_mul, mul_inv_cancel₀ hs, C_1]
      refine MvPolynomial.algHom_ext fun i => ?_
      fin_cases i
      · simp only [weightedShearHom, inverseWeightedShear, shearImages, AlgHom.comp_apply, aeval_X, map_add, map_mul,
          Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one, AlgHom.coe_id, id_eq, aeval_C,
          algebraMap_eq, map_pow]
        linear_combination (X 0 - C a * X 1 ^ n) * h
      · simp [weightedShearHom, inverseWeightedShear, shearImages])

theorem shear_images_weighted_homogeneous (n : ℕ) (a s : ℚ) (i : Fin 2) :
    IsWeightedHomogeneous (shearWeights n) (shearImages n a s i) (shearWeights n i) := by
  fin_cases i
  · have h1 := ((isWeightedHomogeneous_X ℚ (shearWeights n) 1).pow n).C_mul a
    have h0 := (isWeightedHomogeneous_X ℚ (shearWeights n) 0).C_mul s
    simp only [shearWeights, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
      mul_one] at h0 h1
    exact h0.add h1
  · exact isWeightedHomogeneous_X ℚ (shearWeights n) 1

theorem weighted_homogeneous_aeval_monomial {w : Fin 2 → ℕ} (φ : Fin 2 → BinaryPolynomial2)
    (hφ : ∀ i, IsWeightedHomogeneous w (φ i) (w i)) (m : Fin 2 →₀ ℕ) (c : ℚ) :
    IsWeightedHomogeneous w (aeval φ (monomial m c)) (Finsupp.weight w m) := by
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two,
    algebraMap_eq]
  have hw : Finsupp.weight w m = 0 + (m 0 • w 0 + m 1 • w 1) := by
    simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two]
  rw [hw]
  exact (isWeightedHomogeneous_C w c).mul (((hφ 0).pow _).mul ((hφ 1).pow _))

theorem weighted_component_aeval {w : Fin 2 → ℕ} (φ : Fin 2 → BinaryPolynomial2)
    (hφ : ∀ i, IsWeightedHomogeneous w (φ i) (w i)) (d : ℕ) (g : BinaryPolynomial2) :
    weightedHomogeneousComponent w d (aeval φ g) =
      aeval φ (weightedHomogeneousComponent w d g) := by
  classical
  induction g using MvPolynomial.induction_on' with
  | monomial m c =>
    rw [weightedHomogeneousComponent_of_mem (n := Finsupp.weight w m)
        ((mem_weightedHomogeneousSubmodule _ _ _ _).2
          (weighted_homogeneous_aeval_monomial φ hφ m c)),
      weightedHomogeneousComponent_of_mem (n := Finsupp.weight w m)
        ((mem_weightedHomogeneousSubmodule _ _ _ _).2
          (isWeightedHomogeneous_monomial w m c rfl))]
    split_ifs <;> simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]

theorem edge_eq_eval_weighted_component (g : BinaryPolynomial2) (n d : ℕ) :
    edgePolynomial g n d = aeval ![(Polynomial.X : ℚ[X]), 1]
      (weightedHomogeneousComponent (shearWeights n) d g) := by
  classical
  rw [weightedHomogeneousComponent_apply, map_sum, edgePolynomial]
  refine Finset.sum_congr ?_ fun m _ => ?_
  · ext m
    simp only [Finset.mem_filter, wt_eq_cast_finsupp_weight, Nat.cast_inj]
  · rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two]
    simp [Polynomial.C_mul_X_pow_eq_monomial]

theorem top_weight_eq_nat_cast {g : BinaryPolynomial2} {n : ℕ} {μ : ℚ} (h : IsMaxWeight g n μ) : ∃ d : ℕ, μ = d := by
  obtain ⟨m, -, hm⟩ := h.2
  exact ⟨_, hm.symm.trans (wt_eq_cast_finsupp_weight n m)⟩

theorem exists_weight_of_component_ne_zero {w : Fin 2 → ℕ} {g : BinaryPolynomial2} {d : ℕ}
    (h : weightedHomogeneousComponent w d g ≠ 0) :
    ∃ m ∈ g.support, Finsupp.weight w m = d := by
  classical
  obtain ⟨m, hm⟩ := ne_zero_iff.1 h
  rw [coeff_weightedHomogeneousComponent] at hm
  split_ifs at hm with hw
  · exact ⟨m, mem_support_iff.2 hm, hw⟩
  · exact absurd rfl hm

theorem component_ne_zero_of_mem_support {w : Fin 2 → ℕ} {g : BinaryPolynomial2} {m : Fin 2 →₀ ℕ} (hm : m ∈ g.support) :
    weightedHomogeneousComponent w (Finsupp.weight w m) g ≠ 0 := by
  classical
  intro h
  have := congrArg (fun p : BinaryPolynomial2 => p.coeff m) h
  simp only [coeff_weightedHomogeneousComponent, ite_true] at this
  exact mem_support_iff.1 hm (by simpa using this)

theorem shear_support_weight_mem {n : ℕ} {a s : ℚ} {g : BinaryPolynomial2} {m : Fin 2 →₀ ℕ}
    (hm : m ∈ (weightedShearHom n a s g).support) :
    ∃ m' ∈ g.support, Finsupp.weight (shearWeights n) m' = Finsupp.weight (shearWeights n) m := by
  classical
  apply exists_weight_of_component_ne_zero
  intro h0
  have hc := congrArg (fun p : BinaryPolynomial2 => p.coeff m)
    (weighted_component_aeval (shearImages n a s) (shear_images_weighted_homogeneous n a s)
      (Finsupp.weight (shearWeights n) m) g)
  rw [coeff_weightedHomogeneousComponent, h0, map_zero] at hc
  exact mem_support_iff.1 hm (by simpa [weightedShearHom] using hc)

theorem weighted_shear_preserves_top_weight {g : BinaryPolynomial2} {n : ℕ} {μ a s : ℚ} (hs : s ≠ 0) (h : IsMaxWeight g n μ) :
    IsMaxWeight (weightedShearHom n a s g) n μ := by
  classical
  refine ⟨fun m hm => ?_, ?_⟩
  · obtain ⟨m', hm', hw⟩ := shear_support_weight_mem hm
    rw [wt_eq_cast_finsupp_weight, ← hw, ← wt_eq_cast_finsupp_weight]
    exact h.1 m' hm'
  · obtain ⟨m₀, hm₀, hμ⟩ := h.2
    set d := Finsupp.weight (shearWeights n) m₀
    have hNonzero : weightedShearHom n a s (weightedHomogeneousComponent (shearWeights n) d g) ≠ 0 := by
      intro h0
      apply component_ne_zero_of_mem_support (w := shearWeights n) hm₀
      exact (weightedShearEquiv n a s hs).injective (h0.trans (map_zero _).symm)
    rw [weightedShearHom, ← weighted_component_aeval _ (shear_images_weighted_homogeneous n a s)] at hNonzero
    obtain ⟨m, hm⟩ := ne_zero_iff.1 hNonzero
    rw [coeff_weightedHomogeneousComponent] at hm
    split_ifs at hm with hw
    · refine ⟨m, mem_support_iff.2 hm, ?_⟩
      rw [wt_eq_cast_finsupp_weight, hw, ← hμ, wt_eq_cast_finsupp_weight]
    · exact absurd rfl hm

theorem edge_weighted_shear (g : BinaryPolynomial2) (n d : ℕ) (a s : ℚ) :
    edgePolynomial (weightedShearHom n a s g) n d =
      (edgePolynomial g n d).comp (Polynomial.C s * Polynomial.X + Polynomial.C a) := by
  rw [edge_eq_eval_weighted_component, edge_eq_eval_weighted_component, weightedShearHom,
    weighted_component_aeval _ (shear_images_weighted_homogeneous n a s), Polynomial.comp_eq_aeval,
    ← AlgHom.comp_apply, comp_aeval, ← AlgHom.comp_apply, comp_aeval]
  congr 2
  funext i
  fin_cases i <;> simp [shearImages]

theorem trailing_degree_affine_comp (p : ℚ[X]) (a s : ℚ) (hs : s ≠ 0) :
    (p.comp (Polynomial.C s * Polynomial.X + Polynomial.C a)).natTrailingDegree =
      p.rootMultiplicity a := by
  rw [← Polynomial.rootMultiplicity_eq_natTrailingDegree',
    Polynomial.rootMultiplicity_comp_C_mul_X_add_C _ _ _ _ (isUnit_iff_ne_zero.2 hs)]
  simp

theorem edge_multiplicity_rat_cast (g : BinaryPolynomial2) (lam μ a : ℚ) :
    edgeRootMultiplicity g lam μ a = (edgePolynomial g lam μ).rootMultiplicity a := by
  rw [edgeRootMultiplicity, Polynomial.eq_rootMultiplicity_map (algebraMap ℚ ℝ).injective a]
  simp

theorem fin_succ_equiv_weighted_shear (n : ℕ) (a s : ℚ) (g : BinaryPolynomial2) :
    finSuccEquiv ℚ 1 (weightedShearHom n a s g) = (finSuccEquiv ℚ 1 g).comp
      (Polynomial.C (C s) * Polynomial.X + Polynomial.C (C a * X 0 ^ n)) := by
  have hX1 : finSuccEquiv ℚ 1 (X 1) = Polynomial.C (X 0) := by
    rw [show (1 : Fin 2) = Fin.succ 0 from rfl, finSuccEquiv_X_succ]
  have hC : ∀ r : ℚ, finSuccEquiv ℚ 1 (C r) = Polynomial.C (C r) := fun r => by
    rw [← algebraMap_eq, AlgEquiv.commutes, Polynomial.algebraMap_apply, algebraMap_eq]
  induction g using MvPolynomial.induction_on with
  | C r => rw [weightedShearHom, aeval_C, algebraMap_eq, hC, Polynomial.C_comp]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, Polynomial.add_comp]
  | mul_X p i hp =>
    rw [map_mul (weightedShearHom n a s), map_mul (finSuccEquiv ℚ 1), map_mul (finSuccEquiv ℚ 1) p, hp,
      Polynomial.mul_comp]
    refine congrArg (HMul.hMul _) ?_
    fin_cases i
    · simp [weightedShearHom, shearImages, hX1, hC, finSuccEquiv_X_zero]
    · simp [weightedShearHom, shearImages, hX1]

theorem weighted_shear_degree_zero (n : ℕ) (a s : ℚ) (hs : s ≠ 0) (g : BinaryPolynomial2) :
    (weightedShearHom n a s g).degreeOf 0 = g.degreeOf 0 := by
  rw [← natDegree_finSuccEquiv, ← natDegree_finSuccEquiv, fin_succ_equiv_weighted_shear,
    Polynomial.natDegree_comp, Polynomial.natDegree_linear (by simpa using hs), mul_one]

theorem total_degree_eq_top_weight_one {g : BinaryPolynomial2} {μ : ℚ} (h : IsMaxWeight g 1 μ) : (g.totalDegree : ℚ) = μ := by
  have hsum : ∀ m : Fin 2 →₀ ℕ, ((m.sum fun _ e => e : ℕ) : ℚ) = wt 1 m := by
    intro m
    simp [wt, Finsupp.sum_fintype, Fin.sum_univ_two]
  obtain ⟨m₀, hm₀, hμ⟩ := h.2
  apply le_antisymm
  · obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup g.support (support_nonempty.2
      (ne_zero_iff.2 ⟨m₀, mem_support_iff.1 hm₀⟩)) (fun m => m.sum fun _ e => e)
    rw [totalDegree, hmax, hsum]
    exact h.1 m hm
  · rw [← hμ, ← hsum]
    exact_mod_cast le_totalDegree hm₀

end WeightedShear

open WeightedShear in
theorem exists_shear_with_trailing_degree : ShearCentersRoot := by
  intro f n μ a s hf hn hs
  obtain ⟨d, rfl⟩ := top_weight_eq_nat_cast hf
  refine ⟨weightedShearEquiv n a s hs, fun z => ?_, weighted_shear_preserves_top_weight hs hf, ?_, weighted_shear_degree_zero n a s hs f,
    fun h1 => ?_⟩
  · simp [automorphismPointMap, ev, weightedShearEquiv, weightedShearHom, shearImages]
  · change (edgePolynomial (weightedShearHom n a s f) n d).natTrailingDegree = _
    rw [edge_weighted_shear, trailing_degree_affine_comp _ _ _ hs, edge_multiplicity_rat_cast]
  · subst h1
    have h1 := weighted_shear_preserves_top_weight (a := a) hs hf
    rw [Nat.cast_one] at hf h1
    change (weightedShearHom 1 a s f).totalDegree = _
    exact_mod_cast (total_degree_eq_top_weight_one h1).trans (total_degree_eq_top_weight_one hf).symm

end ArithmeticCore.Deduction2.BinaryValues2
