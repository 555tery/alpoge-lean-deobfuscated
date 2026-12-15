/- Reading edition
Shows that monomials in a residually transcendental element times residually independent
elements stay residually independent. It deduces linear independence, spanning, finiteness
and exact valuation formulas for polynomial combinations.
-/

module
public import P.Arithmetic.R.ResidueIndependentFamilies

@[expose] public section

noncomputable section

namespace ArithmeticCore.FrobeniusProjectiveFiltration

open coordinateData.V FunctionFields IntermediateField Module Polynomial

namespace FrobeniusPointReduction

variable {k L residueField6 boundedField : Type} [Field k] [Field L] [Algebra k L] [Field residueField6] [Field boundedField] [Algebra residueField6 boundedField]
  {R : FrobeniusPointReduction k L residueField6 boundedField}

variable {ι : Type} {x : L} {y : ι → L}

theorem residueIndep_pow_mul_of_transcendental (hx : Transcendental residueField6 (R.residueMap8 x)) (hy : ∀ j, y j ∈ R.W)
    (hli : LinearIndependent residueField6⟮R.residueMap8 x⟯ fun j => R.residueMap8 (y j)) :
    R.HasIndependentReductions fun q : ℕ × ι => x ^ q.1 * y q.2 := by
  have hxo := residueIndep_powers (R := R) hx
  refine ⟨fun q => mul_mem (hxo.mem q.1) (hy q.2), ?_⟩
  have hg : LinearIndependent residueField6 fun i : ℕ => AdjoinSimple.gen residueField6 (R.residueMap8 x) ^ i := by
    refine LinearIndependent.of_comp (residueField6⟮R.residueMap8 x⟯.val.toLinearMap) ?_
    convert hxo.linearIndependent using 1
    ext i
    simp [reduce_pow2]
  convert linearIndependent_smul hg hli using 1
  ext q
  simp [reduce_mul3 (hxo.mem q.1) (hy q.2), reduce_pow2, Algebra.smul_def]

private theorem sum_aeval_mul_eq_sum_coeff (s : Finset ι) (c : ι → k[X]) {N : ℕ} (hN : ∀ j ∈ s, (c j).natDegree < N) :
    ∑ j ∈ s, aeval x (c j) * y j = ∑ q ∈ Finset.range N ×ˢ s, (c q.2).coeff q.1 • (x ^ q.1 * y q.2) := by
  rw [Finset.sum_product_right]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [aeval_eq_sum_range' (hN j hj), Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => smul_mul_assoc _ _ _

private theorem natDegree_lt_sup_succ (s : Finset ι) (c : ι → k[X]) :
    ∀ j ∈ s, (c j).natDegree < s.sup (fun j => (c j).natDegree) + 1 :=
  fun _ hj => Nat.lt_succ_of_le (Finset.le_sup (f := fun j => (c j).natDegree) hj)

private theorem valuation_coeff_le_finset_sum (hx : Transcendental residueField6 (R.residueMap8 x)) (hy : ∀ j, y j ∈ R.W)
    (hli : LinearIndependent residueField6⟮R.residueMap8 x⟯ fun j => R.residueMap8 (y j)) (s : Finset ι) (c : ι → k[X]) {j : ι}
    (hj : j ∈ s) (i : ℕ) :
    R.valuation4 (algebraMap k L ((c j).coeff i)) ≤ R.valuation4 (∑ j ∈ s, aeval x (c j) * y j) := by
  have hN := natDegree_lt_sup_succ s c
  by_cases hi : i < s.sup (fun j => (c j).natDegree) + 1
  · rw [sum_aeval_mul_eq_sum_coeff s c hN]
    exact (residueIndep_pow_mul_of_transcendental hx hy hli).valuation_coeff_le_sum _ (fun q => (c q.2).coeff q.1) (i := (i, j))
      (Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi, hj⟩)
  · rw [coeff_eq_zero_of_natDegree_lt ((hN j hj).trans_le (not_lt.mp hi)), map_zero, map_zero]
    exact zero_le

private theorem exists_coeff_valuation_eq_finset_sum (hx : Transcendental residueField6 (R.residueMap8 x)) (hy : ∀ j, y j ∈ R.W)
    (hli : LinearIndependent residueField6⟮R.residueMap8 x⟯ fun j => R.residueMap8 (y j)) {s : Finset ι} (hs : s.Nonempty)
    (c : ι → k[X]) :
    ∃ j ∈ s, ∃ i, R.valuation4 (∑ j ∈ s, aeval x (c j) * y j) = R.valuation4 (algebraMap k L ((c j).coeff i)) := by
  rw [sum_aeval_mul_eq_sum_coeff s c (natDegree_lt_sup_succ s c)]
  obtain ⟨q, hq, e⟩ := (residueIndep_pow_mul_of_transcendental hx hy hli).exists_valuation_eq
    ((Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _)).product hs) (fun q => (c q.2).coeff q.1)
  exact ⟨q.2, (Finset.mem_product.mp hq).2, q.1, e⟩

private theorem coeff_eq_zero_of_sum_eq_zero (hx : Transcendental residueField6 (R.residueMap8 x)) (hy : ∀ j, y j ∈ R.W)
    (hli : LinearIndependent residueField6⟮R.residueMap8 x⟯ fun j => R.residueMap8 (y j)) {s : Finset ι} {c : ι → k[X]}
    (h : ∑ j ∈ s, aeval x (c j) * y j = 0) {j : ι} (hj : j ∈ s) : c j = 0 := by
  ext i
  have := valuation_coeff_le_finset_sum hx hy hli s c hj i
  rw [h, map_zero, le_zero_iff, Valuation.zero_iff] at this
  rw [coeff_zero]
  exact FaithfulSMul.algebraMap_injective k L (by rw [this, map_zero])

private theorem exists_denominator_of_mem_simple_field {g : L} (hg : g ∈ k⟮x⟯) :
    ∃ r q : k[X], aeval x q ≠ 0 ∧ g * aeval x q = aeval x r := by
  obtain ⟨r, q, rfl⟩ := (mem_adjoin_simple_iff (F := k) g).mp hg
  by_cases hq : aeval x q = 0
  · exact ⟨0, 1, by simp, by simp [hq]⟩
  · exact ⟨r, q, hq, div_mul_cancel₀ _ hq⟩

theorem linear_independent (hx : Transcendental residueField6 (R.residueMap8 x)) (hy : ∀ j, y j ∈ R.W)
    (hli : LinearIndependent residueField6⟮R.residueMap8 x⟯ fun j => R.residueMap8 (y j)) : LinearIndependent k⟮x⟯ y := by
  classical
  refine linearIndependent_iff'.mpr fun s g hg j hj => ?_
  choose r q hq hrq using fun l => exists_denominator_of_mem_simple_field (x := x) (g l).2
  have hQ : ∏ l ∈ s, aeval x (q l) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun l _ => hq l
  have key : ∀ l ∈ s, (g l : L) * ∏ m ∈ s, aeval x (q m) = aeval x (r l * ∏ m ∈ s.erase l, q m) := by
    intro l hl
    rw [← Finset.mul_prod_erase s _ hl, ← mul_assoc, hrq l, map_mul, map_prod]
  have hg' : ∑ l ∈ s, (g l : L) * y l = 0 := by simpa only [Algebra.smul_def, IntermediateField.algebraMap_apply] using hg
  have hsum : ∑ l ∈ s, aeval x (r l * ∏ m ∈ s.erase l, q m) * y l = 0 := by
    calc _ = ∑ l ∈ s, ((g l : L) * ∏ m ∈ s, aeval x (q m)) * y l :=
          Finset.sum_congr rfl fun l hl => by rw [← key l hl]
      _ = (∏ m ∈ s, aeval x (q m)) * ∑ l ∈ s, (g l : L) * y l := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ => by ring
      _ = 0 := by rw [hg', mul_zero]
  have h0 : (g j : L) * ∏ m ∈ s, aeval x (q m) = 0 := by
    rw [key j hj, coeff_eq_zero_of_sum_eq_zero hx hy hli hsum hj, map_zero]
  exact_mod_cast (mul_eq_zero.mp h0).resolve_right hQ

theorem finrank_residue_le_finrank [hasGraphSizeBound k L] (hx : Transcendental residueField6 (R.residueMap8 x)) :
    finrank residueField6⟮R.residueMap8 x⟯ boundedField ≤ finrank k⟮x⟯ L := by
  have := finite_dimensional_over_parameter (transcendental_of_residue_transcendental (R := R) hx)
  let b := Basis.ofVectorSpace residueField6⟮R.residueMap8 x⟯ boundedField
  choose y hy hyr using fun j => reduce_surjective (R := R) (b j)
  have hli : LinearIndependent residueField6⟮R.residueMap8 x⟯ fun j => R.residueMap8 (y j) := by
    simpa only [hyr] using b.linearIndependent
  have hind := linear_independent hx hy hli
  have := hind.finite
  cases nonempty_fintype (Basis.ofVectorSpaceIndex residueField6⟮R.residueMap8 x⟯ boundedField)
  rw [finrank_eq_card_basis b]
  exact hind.fintype_card_le_finrank

theorem IsFrame2.residueIndep_monomials (h : R.IsFrame2 x y) : R.HasIndependentReductions fun q : ℕ × ι => x ^ q.1 * y q.2 :=
  residueIndep_pow_mul_of_transcendental h.regular4.transcendental h.mem h.linearIndependent

theorem IsFrame2.linear_independent (h : R.IsFrame2 x y) : LinearIndependent k⟮x⟯ y :=
  FrobeniusPointReduction.linear_independent h.regular4.transcendental h.mem h.linearIndependent

theorem IsFrame2.finite_pairs [hasGraphSizeBound k L] (h : R.IsFrame2 x y) : Finite ι := by
  have := finite_dimensional_over_parameter (transcendental_of_residue_transcendental (R := R) h.regular4.transcendental)
  exact h.linear_independent.finite

theorem IsFrame2.card_eq_finrank2 [Fintype ι] (h : R.IsFrame2 x y) : Fintype.card ι = finrank k⟮x⟯ L := by
  rw [← h.regular4.finrank_eq, finrank_eq_card_basis (Basis.mk h.linearIndependent h.span_eq_top.ge)]

theorem IsFrame2.span_eq_top3 [hasGraphSizeBound k L] (h : R.IsFrame2 x y) :
    Submodule.span k⟮x⟯ (Set.range y) = ⊤ := by
  have := finite_dimensional_over_parameter (transcendental_of_residue_transcendental (R := R) h.regular4.transcendental)
  have := h.finite_pairs
  cases nonempty_fintype ι
  exact h.linear_independent.span_eq_top_of_card_eq_finrank' h.card_eq_finrank2

theorem IsFrame2.valuation_coeff_le_sum [Fintype ι] (h : R.IsFrame2 x y) (c : ι → k[X]) (j : ι) (i : ℕ) :
    R.valuation4 (algebraMap k L ((c j).coeff i)) ≤ R.valuation4 (∑ j, aeval x (c j) * y j) :=
  valuation_coeff_le_finset_sum h.regular4.transcendental h.mem h.linearIndependent Finset.univ c
    (Finset.mem_univ j) i

theorem IsFrame2.exists_coeff_valuation_eq_sum [Fintype ι] [Nonempty ι] (h : R.IsFrame2 x y) (c : ι → k[X]) :
    ∃ j i, R.valuation4 (∑ j, aeval x (c j) * y j) = R.valuation4 (algebraMap k L ((c j).coeff i)) := by
  obtain ⟨j, -, i, e⟩ := exists_coeff_valuation_eq_finset_sum h.regular4.transcendental h.mem h.linearIndependent
    Finset.univ_nonempty c
  exact ⟨j, i, e⟩

theorem valuation_aeval_eq_max_coeff (hx : Transcendental residueField6 (R.residueMap8 x)) (p : k[X]) :
    (∀ i, R.valuation4 (algebraMap k L (p.coeff i)) ≤ R.valuation4 (aeval x p)) ∧
      ∃ i, R.valuation4 (aeval x p) = R.valuation4 (algebraMap k L (p.coeff i)) := by
  have hy : ∀ _ : Unit, (1 : L) ∈ R.W := fun _ => R.W.one_mem
  have hli : LinearIndependent residueField6⟮R.residueMap8 x⟯ fun _ : Unit => R.residueMap8 (1 : L) := by
    simp only [reduce_one2]
    exact (linearIndependent_subsingleton_index_iff _).mpr fun _ => one_ne_zero
  have e : aeval x p = ∑ j : Unit, aeval x ((fun _ => p) j) * (fun _ => (1 : L)) j := by simp
  refine ⟨fun i => ?_, ?_⟩
  · rw [e]
    exact valuation_coeff_le_finset_sum (y := fun _ => (1 : L)) hx hy hli Finset.univ (fun _ => p) (Finset.mem_univ ()) i
  · obtain ⟨_, _, i, h⟩ := exists_coeff_valuation_eq_finset_sum (y := fun _ => (1 : L)) hx hy hli Finset.univ_nonempty
      (fun _ => p)
    exact ⟨i, by rw [e]; exact h⟩

end FrobeniusPointReduction

end ArithmeticCore.FrobeniusProjectiveFiltration
