/- Reading edition
Relates integral generation to spanning after reduction for divisors of degree at least 2g
− 1 and constructs bases whose reductions are independent and spanning.
-/

module
public import P.Arithmetic.D.DivisorSpecializationAndReduction
public import P.Arithmetic.I.IndependentReductionAndDimension

@[expose] public section

noncomputable section

namespace ArithmeticCore.FrobeniusProjectiveFiltration

open coordinateData.V FunctionFields IntermediateField Module Polynomial

namespace FrobeniusPointReduction

variable {k L residueField6 boundedField : Type} [Field k] [Field L] [Algebra k L] [Field residueField6] [Field boundedField] [Algebra residueField6 boundedField]
  {R : FrobeniusPointReduction k L residueField6 boundedField}
variable {F K : Type} [Field F] [Field K] [Algebra F K] [Algebra F k] [Algebra K L] [Algebra F L]
  [IsScalarTower F K L] [IsScalarTower F k L]

private theorem algebra_map_smul_tower (c : F) (x : K) :
    algebraMap K L (c • x) = algebraMap F k c • algebraMap K L x := by
  rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply, Algebra.smul_def,
    ← IsScalarTower.algebraMap_apply]

theorem HasIndependentReductions.sum_mem_iff_coeffs_mem {ι : Type} [Fintype ι] {u : ι → K}
    (hu : R.HasIndependentReductions fun i => algebraMap K L (u i)) (c : ι → F) :
    algebraMap K L (∑ i, c i • u i) ∈ R.W ↔ ∀ i, algebraMap F L (c i) ∈ R.W := by
  rw [map_sum]
  simp only [algebra_map_smul_tower (k := k)]
  rw [hu.sum_mem_iff Finset.univ fun i => algebraMap F k (c i)]
  simp only [Finset.mem_univ, true_implies, ValuationSubring.mem_comap,
    ← IsScalarTower.algebraMap_apply]

variable [Algebra.IsPushout F K k L] [IsAlgClosed k] [hasGraphSizeBound k L] [IsAlgClosed residueField6] [hasGraphSizeBound residueField6 boundedField]
  {sp : Place2 k L → Place2 residueField6 boundedField} {D : Divisor3 k L}

variable (F) in
theorem preservesStageValues.exists_integral_finsupp_of_red_span (homogeneous_eq_span_variable_pow : R.preservesStageValues sp) (h : R.IsGoodReduction)
    (hD : 2 * (genus2 k L : ℤ) - 1 ≤ D.degree) {ι : Type} {u : ι → K} (hu : ∀ i, algebraMap K L (u i) ∈ combinedStageValue D)
    (hW : ∀ i, algebraMap K L (u i) ∈ R.W)
    (hs : combinedStageValue (D.mapDomain sp) ≤ Submodule.span residueField6 (Set.range fun i => R.residueMap8 (algebraMap K L (u i))))
    {f : K} (hf : algebraMap K L f ∈ combinedStageValue D) (hResult3 : algebraMap K L f ∈ R.W) :
    ∃ c : ι →₀ F, (∀ i, algebraMap F L (c i) ∈ R.W) ∧ f = c.sum fun i a => a • u i := by
  classical
  obtain ⟨κ, a, ha, hSpan, hli⟩ :=
    exists_linearIndependent' residueField6 fun i => R.residueMap8 (algebraMap K L (u i))
  have hon : R.HasIndependentReductions fun j => algebraMap K L (u (a j)) := ⟨fun j => hW (a j), hli⟩
  have hSumBound2 : Submodule.span k (Set.range fun j => algebraMap K L (u (a j))) ≤ combinedStageValue D :=
    Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hu (a j))
  have : FiniteDimensional k (Submodule.span k (Set.range fun j => algebraMap K L (u (a j)))) :=
    Submodule.finiteDimensional_of_le hSumBound2
  have hres : R.reducedSubmodule (Submodule.span k (Set.range fun j => algebraMap K L (u (a j)))) =
      combinedStageValue (D.mapDomain sp) := by
    rw [hon.residue_span_eq]
    refine le_antisymm (Submodule.span_le.mpr ?_) (hs.trans_eq hSpan.symm)
    rintro _ ⟨j, rfl⟩
    exact homogeneous_eq_span_variable_pow D _ (hu (a j))
  have hS : Submodule.span k (Set.range fun j => algebraMap K L (u (a j))) = combinedStageValue D := by
    refine Submodule.eq_of_le_of_finrank_eq hSumBound2 ?_
    obtain ⟨t, ht⟩ := h.exists_base_element
    rw [← (ht.finite_and_finrank_reduced_submodule _).2, hres]
    exact h.riemann_roch_dim_map_domain_eq hD
  have hFSpec : f ∈ Submodule.span F (Set.range fun j => u (a j)) :=
    mem_span_of_base_change (k := k) (L := L) (u := fun j => u (a j)) (hS ▸ hf)
  obtain ⟨d, hd⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hFSpec
  have hMapEq12 : algebraMap K L f =
      ∑ j ∈ d.support, algebraMap F k (d j) • algebraMap K L (u (a j)) := by
    rw [← hd, Finsupp.sum, map_sum]
    exact Finset.sum_congr rfl fun j _ => algebra_map_smul_tower _ _
  have hint : ∀ j ∈ d.support, algebraMap F k (d j) ∈ R.baseValuationSubring :=
    (hon.sum_mem_iff _ _).mp (hMapEq12 ▸ hResult3)
  refine ⟨Finsupp.embDomain ⟨a, ha⟩ d, fun i => ?_, ?_⟩
  · by_cases h0 : Finsupp.embDomain ⟨a, ha⟩ d i = 0
    · rw [h0, map_zero]
      exact R.W.zero_mem
    rw [← Ne, ← Finsupp.mem_support_iff, Finsupp.support_embDomain, Finset.mem_map] at h0
    obtain ⟨j, hj, rfl⟩ := h0
    have := hint j hj
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply] at this
    rwa [Finsupp.embDomain_apply_self]
  · rw [Finsupp.sum_embDomain]
    exact hd.symm

variable (F) in
theorem preservesStageValues.exists_integral_coeffs_of_red_span (homogeneous_eq_span_variable_pow : R.preservesStageValues sp) (h : R.IsGoodReduction)
    (hD : 2 * (genus2 k L : ℤ) - 1 ≤ D.degree) {ι : Type} [Fintype ι] {u : ι → K}
    (hu : ∀ i, algebraMap K L (u i) ∈ combinedStageValue D) (hW : ∀ i, algebraMap K L (u i) ∈ R.W)
    (hs : combinedStageValue (D.mapDomain sp) ≤ Submodule.span residueField6 (Set.range fun i => R.residueMap8 (algebraMap K L (u i))))
    {f : K} (hf : algebraMap K L f ∈ combinedStageValue D) (hResult3 : algebraMap K L f ∈ R.W) :
    ∃ c : ι → F, (∀ i, algebraMap F L (c i) ∈ R.W) ∧ f = ∑ i, c i • u i := by
  obtain ⟨c, hc, hfc⟩ := homogeneous_eq_span_variable_pow.exists_integral_finsupp_of_red_span F h hD hu hW hs hf hResult3
  exact ⟨c, hc, by rw [hfc, Finsupp.sum_fintype _ _ fun i => zero_smul F (u i)]⟩

theorem preservesStageValues.exists_basis_with_reduced_span (homogeneous_eq_span_variable_pow : R.preservesStageValues sp) (h : R.IsGoodReductionOver K)
    (hD : 2 * (genus2 k L : ℤ) - 1 ≤ D.degree) {E : Submodule F K}
    (hE : Submodule.span k (algebraMap K L '' (E : Set K)) = combinedStageValue D) :
    ∃ e : Basis (Fin (finrank F E)) F E, (R.HasIndependentReductions fun a => algebraMap K L (e a)) ∧
      Submodule.span residueField6 (Set.range fun a => R.residueMap8 (algebraMap K L (e a))) = combinedStageValue (D.mapDomain sp) := by
  have hmem : ∀ x ∈ E, algebraMap K L x ∈ combinedStageValue D := fun x hx =>
    hE ▸ Submodule.subset_span ⟨x, hx, rfl⟩
  have : FiniteDimensional F E := by
    let b := Basis.ofVectorSpace F E
    have hli : LinearIndependent k fun i => algebraMap K L ((b i : E) : K) :=
      linear_independent_base_change k L
        (b.linearIndependent.map' E.subtype (Submodule.ker_subtype E))
    have hLinIndep : LinearIndependent k fun i => (⟨_, hmem _ (b i).2⟩ : combinedStageValue D) :=
      LinearIndependent.of_comp (combinedStageValue D).subtype hli
    have := hLinIndep.finite_of_isNoetherian
    exact Module.Finite.of_basis b
  obtain ⟨e, he⟩ := h.exists_basis_independent_reduction E
  have hSpan : Submodule.span k (Set.range fun a => algebraMap K L (e a : K)) = combinedStageValue D := by
    rw [← hE]
    refine le_antisymm (Submodule.span_mono ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨a, rfl⟩
      exact ⟨_, (e a).2, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      have hx' : x = ∑ a, e.repr ⟨x, hx⟩ a • (e a : K) := by
        have hsum := congrArg Subtype.val (e.sum_repr ⟨x, hx⟩)
        rw [Submodule.coe_sum] at hsum
        simp only [Submodule.coe_smul] at hsum
        exact hsum.symm
      rw [hx', map_sum]
      refine Submodule.sum_mem _ fun a _ => ?_
      rw [algebra_map_smul_tower (k := k)]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  refine ⟨e, he, ?_⟩
  rw [← he.residue_span_eq, hSpan, homogeneous_eq_span_variable_pow.reduced_riemann_roch_eq h.is_good_reduction hD]

theorem preservesStageValues.reduced_span_eq_of_integral_generators (homogeneous_eq_span_variable_pow : R.preservesStageValues sp) (h : R.IsGoodReductionOver K)
    (hD : 2 * (genus2 k L : ℤ) - 1 ≤ D.degree) {E : Submodule F K}
    (hE : Submodule.span k (algebraMap K L '' (E : Set K)) = combinedStageValue D) {ι : Type} [Fintype ι] {u : ι → K}
    (hu : ∀ i, u i ∈ E) (hW : ∀ i, algebraMap K L (u i) ∈ R.W)
    (hgen : ∀ f ∈ E, algebraMap K L f ∈ R.W →
      ∃ c : ι → F, (∀ i, algebraMap F L (c i) ∈ R.W) ∧ f = ∑ i, c i • u i) :
    Submodule.span residueField6 (Set.range fun i => R.residueMap8 (algebraMap K L (u i))) = combinedStageValue (D.mapDomain sp) := by
  obtain ⟨e, he, hSpan⟩ := homogeneous_eq_span_variable_pow.exists_basis_with_reduced_span h hD hE
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨i, rfl⟩
    exact homogeneous_eq_span_variable_pow D _ (hE ▸ Submodule.subset_span ⟨u i, hu i, rfl⟩)
  rw [← hSpan, Submodule.span_le]
  rintro _ ⟨a, rfl⟩
  obtain ⟨c, hc, hce⟩ := hgen (e a) (e a).2 (he.mem a)
  have hm : ∀ i ∈ Finset.univ, algebraMap K L (c i • u i) ∈ R.W ∧
      R.residueMap8 (algebraMap K L (c i • u i)) =
        R.reduceBase (algebraMap F k (c i)) • R.residueMap8 (algebraMap K L (u i)) := by
    intro i _
    rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply]
    exact mul_mem_and_reduce_base_smul (mem_iff_valuation_le_one.mp (hc i)) (hW i)
  simp only [SetLike.mem_coe]
  rw [hce, map_sum, reduce_sum2 fun i hi => (hm i hi).1]
  refine Submodule.sum_mem _ fun i hi => ?_
  rw [(hm i hi).2]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

end FrobeniusPointReduction

end ArithmeticCore.FrobeniusProjectiveFiltration
