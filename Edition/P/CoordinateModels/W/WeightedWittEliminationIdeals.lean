/- Reading edition
Establishes weight bounds for iterated Witt differential operators and expresses
homogeneous components of elimination ideal products using derivatives with bounded
weights.
-/

module
public import P.CoordinateModels.T.TopWittCoordinateElimination

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.CoordinateModels.WittPolynomials.PolynomialElimination
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type} [Field K]

omit [Fintype ι] [DecidableEq ι] in
theorem eliminationSpace_mono {c c' : ℝ} (h : c ≤ c') (Q : CoordPolynomial K dep) : derivativeIdeal p c Q ≤ derivativeIdeal p c' Q :=
  Ideal.span_mono fun _ ⟨I, hI, hx⟩ => ⟨I, hI.trans h, hx⟩

omit [Fintype ι] [DecidableEq ι] in
theorem D_mem_eliminationSpace {c : ℝ} {I : WittMultiIndex dep} (h : indexWeight p 1 I ≤ c) (Q :
    CoordPolynomial K dep) : D p K I Q ∈ derivativeIdeal p c Q :=
  Ideal.subset_span ⟨I, h, rfl⟩

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem indexWeight_zero (ω : ι → ℝ) : indexWeight p ω (0 : WittMultiIndex dep) = 0 := map_zero _

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem multiIndexWeight_single (v : CoordIndex dep) (k : ℕ) : indexWeight p 1 (Finsupp.single v k) = k * coordWeight p v :=
  (Finsupp.weight_single _ v k).trans (by rw [nsmul_eq_mul, Pi.one_apply, one_mul])

omit [Fintype ι] [DecidableEq ι] in
theorem self_mem_eliminationSpace {c : ℝ} (h : 0 ≤ c) (Q : CoordPolynomial K dep) : Q ∈ derivativeIdeal p c Q := by
  have h0 : D p K (0 : WittMultiIndex dep) Q ∈ derivativeIdeal p c Q := D_mem_eliminationSpace (by rw [indexWeight_zero]; exact h) Q
  rwa [D_zero] at h0

omit [Fintype ι] [DecidableEq ι] in
theorem unit_index_weight_nonneg (a : WittMultiIndex dep) : 0 ≤ indexWeight p 1 a := indexWeight_nonneg (fun _ => zero_le_one) a

theorem weight_add_of_slotDegree_add {I J L : WittMultiIndex dep} (h : slotDegree p L = slotDegree p I +
    slotDegree p J) : indexWeight p 1 L = indexWeight p 1 I + indexWeight p 1 J := by
  rw [indexWeight_eq_sum, indexWeight_eq_sum, indexWeight_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [h, Pi.add_apply, Nat.cast_add]
  ring

theorem D_D_mem_eliminationSpace (I J : WittMultiIndex dep) (Q : CoordPolynomial K dep) : D p K I (D p K J Q) ∈
    derivativeIdeal p (indexWeight p 1 J + indexWeight p 1 I) Q := by
  rw [← Module.End.mul_apply, diff_mul_diff_eq_sum, LinearMap.sum_apply]
  refine Ideal.sum_mem _ fun L hL => ?_
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hL
  rw [LinearMap.smul_apply, smul_eq_C_mul]
  exact Ideal.mul_mem_left _ _ (D_mem_eliminationSpace (by rw [weight_add_of_slotDegree_add hL, add_comm]) Q)

theorem D_mem_of_mem_eliminationSpace {c : ℝ} {Q R : CoordPolynomial K dep} (h : R ∈ derivativeIdeal p c Q) (I : WittMultiIndex dep) :
    D p K I R ∈ derivativeIdeal p (c + indexWeight p 1 I) Q := by
  induction h using Submodule.span_induction generalizing I with
  | mem x hx =>
    obtain ⟨J, hJ, rfl⟩ := hx
    exact eliminationSpace_mono (by linarith) Q (D_D_mem_eliminationSpace I J Q)
  | zero => rw [map_zero]; exact Ideal.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Ideal.add_mem _ (hx I) (hy I)
  | smul A x _ hx =>
    rw [smul_eq_mul, diff_mul]
    refine Ideal.sum_mem _ fun q hq => Ideal.mul_mem_left _ _ (eliminationSpace_mono ?_ Q (hx q.2))
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hq, multiIndexWeight_add]
    linarith [unit_index_weight_nonneg (p := p) q.1]

theorem D_pow_mem_eliminationSpace (I : WittMultiIndex dep) (k : ℕ) (Q : CoordPolynomial K dep) :
    (D p K I ^ k) Q ∈ derivativeIdeal p (k * indexWeight p 1 I) Q := by
  induction k with
  | zero => simpa using self_mem_eliminationSpace le_rfl Q
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, Nat.cast_succ, add_mul, one_mul]
    exact D_mem_of_mem_eliminationSpace ih I

theorem D_pow_mem_exactWeight (I : WittMultiIndex dep) (k : ℕ) {Q : CoordPolynomial K dep} {γ : ℝ} (h : Q ∈ exactWeight p dep K 1 γ) :
    (D p K I ^ k) Q ∈ exactWeight p dep K 1 (γ - k * indexWeight p 1 I) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, Nat.cast_succ, add_mul, one_mul, ← sub_sub]
    exact diff_mem_weight_eq I ih

omit [Fintype ι] [DecidableEq ι] in
theorem weight_nonneg_of_ne_zero {Q : CoordPolynomial K dep} {γ : ℝ} (hQ : Q ≠ 0) (h : Q ∈ exactWeight p dep K 1 γ) : 0 ≤ γ := by
  obtain ⟨a, ha⟩ := support_nonempty.2 hQ
  rw [← mem_exactWeight_iff.1 h a ha]
  exact unit_index_weight_nonneg a

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem monomial_mem_exactWeight (ω : ι → ℝ) (a : WittMultiIndex dep) (c : K) : monomial a c ∈
    exactWeight p dep K ω (indexWeight p ω a) := by
  classical
  intro b hb
  rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
  rfl

section blockOfSubmodules
open Classical in
variable (p dep K) in
def comp (δ : ℝ) : CoordPolynomial K dep →ₗ[K] CoordPolynomial K dep :=
  weightedHomogeneousComponent (fun v : CoordIndex dep => (1 : ι → ℝ) v.1.1 * coordWeight p v) δ

omit [Fintype ι] [DecidableEq ι] in
theorem isWeightedHomogeneous_of_exactWeight {Q : CoordPolynomial K dep} {γ : ℝ} (h : Q ∈ exactWeight p dep K 1 γ) :
    IsWeightedHomogeneous (fun v : CoordIndex dep => (1 : ι → ℝ) v.1.1 * coordWeight p v) Q γ :=
  fun a ha => mem_exactWeight_iff.1 h a (mem_support_iff.2 ha)

omit [Fintype ι] [DecidableEq ι] in
theorem comp_same_of_exactWeight {Q : CoordPolynomial K dep} {γ : ℝ} (h : Q ∈ exactWeight p dep K 1 γ) : comp p dep K γ Q = Q :=
  (isWeightedHomogeneous_of_exactWeight h).weightedHomogeneousComponent_same

omit [Fintype ι] [DecidableEq ι] in
theorem comp_eq_zero_of_ne_weight {Q : CoordPolynomial K dep} {γ δ : ℝ} (h : Q ∈ exactWeight p dep K 1 γ) (hδ :
    δ ≠ γ) : comp p dep K δ Q = 0 :=
  (isWeightedHomogeneous_of_exactWeight h).weightedHomogeneousComponent_ne δ hδ

theorem comp_mul_mem_span_of_elimination {c γ δ : ℝ} {Q R : CoordPolynomial K dep} (hQ : Q ∈ exactWeight p dep K 1 γ)
    (h : R ∈ derivativeIdeal p c Q) (B : CoordPolynomial K dep) :
    comp p dep K δ (R * B) ∈
      Submodule.span K {x | ∃ I : WittMultiIndex dep, indexWeight p 1 I ≤ c ∧ ∃ A ∈ weightAtMost p dep K 1 δ, x = D p K I Q * A} := by
  induction h using Submodule.span_induction generalizing B with
  | mem x hx =>
    obtain ⟨I, hI, rfl⟩ := hx
    induction B using MvPolynomial.induction_on' with
    | add B B' hB hB' => rw [mul_add, map_add]; exact Submodule.add_mem _ hB hB'
    | monomial a b =>
      by_cases h0 : D p K I Q = 0
      · rw [h0, zero_mul, map_zero]; exact Submodule.zero_mem _
      have hD := diff_mem_weight_eq I hQ
      have hx := weightedHomog_mul_mem hD (monomial_mem_exactWeight 1 a b)
      by_cases hδ : δ = γ - indexWeight p 1 I + indexWeight p 1 a
      · rw [← hδ] at hx
        rw [comp_same_of_exactWeight hx]
        refine Submodule.subset_span ⟨I, hI, _, mem_weightAtMost_iff.2 fun a' ha' => ?_, rfl⟩
        linarith [mem_exactWeight_iff.1 (monomial_mem_exactWeight (p := p) 1 a b) a' ha', weight_nonneg_of_ne_zero h0 hD]
      · rw [comp_eq_zero_of_ne_weight hx hδ]; exact Submodule.zero_mem _
  | zero => rw [zero_mul, map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [add_mul, map_add]; exact Submodule.add_mem _ (hx B) (hy B)
  | smul A x _ hx =>
    rw [smul_eq_mul, mul_comm A, mul_assoc]
    exact hx _
end blockOfSubmodules

end AuxiliaryTheory.CoordinateModels.WittPolynomials.PolynomialElimination
