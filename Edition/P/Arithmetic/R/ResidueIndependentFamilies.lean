/- Reading edition
Studies families in a valuation ring with linearly independent residues. Combinations have
valuation equal to their largest coefficient, the family is linearly independent, and
powers of residually transcendental elements form such a family.
-/

module
public import P.Arithmetic.R.ResidueMapAlgebraicProperties

@[expose] public section

noncomputable section

namespace ArithmeticCore.FrobeniusProjectiveFiltration

open coordinateData.V FunctionFields IntermediateField Module Polynomial

namespace FrobeniusPointReduction

variable {k L residueField6 boundedField : Type} [Field k] [Field L] [Algebra k L] [Field residueField6] [Field boundedField] [Algebra residueField6 boundedField]
  {R : FrobeniusPointReduction k L residueField6 boundedField}

theorem valuation_coeff_le_of_residue_indep {M ι : Type} [Field M] [Algebra M L] {u : ι → L} (hu : ∀ i, u i ∈ R.W)
    (h : ∀ (s : Finset ι) (c : ι → M), ∑ i ∈ s, R.residueMap8 (algebraMap M L (c i)) * R.residueMap8 (u i) = 0 →
      ∀ i ∈ s, R.residueMap8 (algebraMap M L (c i)) = 0)
    (s : Finset ι) (c : ι → M) {i : ι} (hi : i ∈ s) :
    R.valuation4 (algebraMap M L (c i)) ≤ R.valuation4 (∑ j ∈ s, c j • u j) := by
  classical
  obtain ⟨i0, hiBound3, hmax⟩ := s.exists_max_image (fun j => R.valuation4 (algebraMap M L (c j))) ⟨i, hi⟩
  refine (hmax i hi).trans ?_
  by_cases h0 : c i0 = 0
  · simp [h0]
  have hNz2 : 0 < R.valuation4 (algebraMap M L (c i0)) := by
    rw [zero_lt_iff, Ne, Valuation.zero_iff, map_eq_zero]
    exact h0
  by_contra hlt
  rw [not_le] at hlt
  set a : ι → M := fun j => c j / c i0 with haDef
  have hva : ∀ j, R.valuation4 (algebraMap M L (a j)) =
      R.valuation4 (algebraMap M L (c j)) / R.valuation4 (algebraMap M L (c i0)) := by
    intro j
    simp only [haDef, map_div₀]
  have haCondition : ∀ j ∈ s, algebraMap M L (a j) ∈ R.W := by
    intro j hj
    rw [mem_iff_valuation_le_one, hva j, div_le_one₀ hNz2]
    exact hmax j hj
  have hS : ∑ j ∈ s, c j • u j = c i0 • ∑ j ∈ s, a j • u j := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_smul, haDef, mul_div_cancel₀ _ h0]
  have hlt' : R.valuation4 (∑ j ∈ s, a j • u j) < 1 := by
    rw [hS, Algebra.smul_def, map_mul] at hlt
    have := hlt
    rw [← mul_one (R.valuation4 (algebraMap M L (c i0))), mul_assoc, one_mul] at this
    exact (mul_lt_mul_iff_right₀ hNz2).mp this
  have hmem : ∀ j ∈ s, a j • u j ∈ R.W := fun j hj => by
    rw [Algebra.smul_def]
    exact mul_mem (haCondition j hj) (hu j)
  have hRootSum : ∑ j ∈ s, a j • u j ∈ R.W := R.W.sum_mem hmem
  have hres : ∑ j ∈ s, R.residueMap8 (algebraMap M L (a j)) * R.residueMap8 (u j) = 0 := by
    rw [← (reduce_eq_zero_iff_valuation_lt_one2 hRootSum).mpr hlt', reduce_sum2 hmem]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Algebra.smul_def, reduce_mul3 (haCondition j hj) (hu j)]
  have := h s a hres i0 hiBound3
  simp [haDef, div_self h0] at this

variable {ι : Type} {u : ι → L}

theorem HasIndependentReductions.valuation_eq_one2 (hu : R.HasIndependentReductions u) (i : ι) : R.valuation4 (u i) = 1 :=
  reduce_ne_zero_iff_valuation_eq_one.mp (hu.linearIndependent.ne_zero i)

theorem HasIndependentReductions.valuation_coeff_le_sum (hu : R.HasIndependentReductions u) (s : Finset ι) (c : ι → k) {i : ι}
    (hi : i ∈ s) : R.valuation4 (algebraMap k L (c i)) ≤ R.valuation4 (∑ j ∈ s, c j • u j) := by
  refine valuation_coeff_le_of_residue_indep hu.mem (fun t d hd j hj => ?_) s c hi
  simp only [reduce_algebraMap, ← Algebra.smul_def] at hd ⊢
  rw [linearIndependent_iff'.mp hu.linearIndependent t (fun j => R.reduceBase (d j)) hd j hj, map_zero]

theorem HasIndependentReductions.sum_mem_iff (hu : R.HasIndependentReductions u) (s : Finset ι) (c : ι → k) :
    ∑ j ∈ s, c j • u j ∈ R.W ↔ ∀ i ∈ s, c i ∈ R.baseValuationSubring := by
  constructor
  · intro h i hi
    rw [ValuationSubring.mem_comap, mem_iff_valuation_le_one]
    exact (hu.valuation_coeff_le_sum s c hi).trans (mem_iff_valuation_le_one.mp h)
  · intro h
    exact R.W.sum_mem fun j hj => (smul_mem_and_reduce_smul (h j hj) (hu.mem j)).1

theorem HasIndependentReductions.exists_valuation_eq (hu : R.HasIndependentReductions u) {s : Finset ι} (hs : s.Nonempty)
    (c : ι → k) : ∃ i ∈ s, R.valuation4 (∑ j ∈ s, c j • u j) = R.valuation4 (algebraMap k L (c i)) := by
  obtain ⟨i0, hiBound3, hmax⟩ := s.exists_max_image (fun j => R.valuation4 (algebraMap k L (c j))) hs
  refine ⟨i0, hiBound3, le_antisymm ?_ (hu.valuation_coeff_le_sum s c hiBound3)⟩
  refine Valuation.map_sum_le _ fun j hj => ?_
  rw [Algebra.smul_def, map_mul, hu.valuation_eq_one2, mul_one]
  exact hmax j hj

theorem HasIndependentReductions.linearIndependent2 (hu : R.HasIndependentReductions u) : LinearIndependent k u := by
  refine linearIndependent_iff'.mpr fun s g hg i hi => ?_
  have := hu.valuation_coeff_le_sum s g hi
  rw [hg, map_zero, le_zero_iff, Valuation.zero_iff] at this
  exact (FaithfulSMul.algebraMap_injective k L) (by rw [this, map_zero])

theorem HasIndependentReductions.comp {κ : Type} (hu : R.HasIndependentReductions u) {e : κ → ι} (he : Function.Injective e) :
    R.HasIndependentReductions (u ∘ e) :=
  ⟨fun i => hu.mem (e i), hu.linearIndependent.comp e he⟩

theorem HasIndependentReductions.residue_span_eq (hu : R.HasIndependentReductions u) :
    R.reducedSubmodule (Submodule.span k (Set.range u)) =
      Submodule.span residueField6 (Set.range fun i => R.residueMap8 (u i)) := by
  classical
  apply le_antisymm
  · rw [reducedSubmodule_le_iff]
    intro f hf
    obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hf
    by_cases hW : (c.sum fun i a => a • u i) ∈ R.W
    · have hc := (hu.sum_mem_iff c.support c).mp hW
      have hmem : ∀ j ∈ c.support, c j • u j ∈ R.W := fun j hj => (smul_mem_and_reduce_smul (hc j hj) (hu.mem j)).1
      rw [Finsupp.sum, reduce_sum2 hmem]
      refine Submodule.sum_mem _ fun j hj => ?_
      rw [(smul_mem_and_reduce_smul (hc j hj) (hu.mem j)).2]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    · rw [reduce_of_not_mem hW]
      exact Submodule.zero_mem _
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact mem_reducedSubmodule_iff.mpr ⟨u i, Submodule.subset_span ⟨i, rfl⟩, hu.mem i, rfl⟩

theorem residueIndep_powers {x : L} (hx : Transcendental residueField6 (R.residueMap8 x)) :
    R.HasIndependentReductions fun i : ℕ => x ^ i := by
  have hxW : x ∈ R.W := mem_iff_valuation_le_one.mpr (valuation_eq_one_of_transcendental hx).le
  refine ⟨fun i => pow_mem hxW i, ?_⟩
  simp only [reduce_pow2]
  have hinj : LinearMap.ker (aeval (R := residueField6) (R.residueMap8 x)).toLinearMap = ⊥ :=
    LinearMap.ker_eq_bot.mpr (transcendental_iff_injective.mp hx)
  have := (Polynomial.basisMonomials residueField6).linearIndependent.map' _ hinj
  convert this using 1
  ext i
  simp

theorem transcendental_of_residue_transcendental {x : L} (hx : Transcendental residueField6 (R.residueMap8 x)) : Transcendental k x := by
  have hli := (residueIndep_powers (R := R) hx).linearIndependent2
  refine transcendental_iff.mpr fun p hp => ?_
  rw [aeval_eq_sum_range] at hp
  have h0 := linearIndependent_iff'.mp hli _ (fun i => p.coeff i) hp
  ext n
  rw [coeff_zero]
  by_cases hn : n ≤ p.natDegree
  · exact h0 n (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
  · exact coeff_eq_zero_of_natDegree_lt (not_le.mp hn)

end FrobeniusPointReduction

end ArithmeticCore.FrobeniusProjectiveFiltration
