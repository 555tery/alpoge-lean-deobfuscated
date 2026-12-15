/- Reading edition
Identifies weighted coordinate bounds with Witt degree bounds for a rescaled filtration
and establishes closure under arithmetic operations and bounded substitution.
-/

module
public import P.Vojta.U.UnramifiedPeriodReductionFramework
public import Q.AdditionalResults.T.TeichmullerScalingAndFilteredWitt

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.PeriodRepresentation
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

section additionLawsExistIff
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {η S : Type} [CommRing S] [Algebra K S]
  (x : η → WittVector p S)

theorem eval_space_monotone : Monotone (evalSpace p K n x) := fun _ _ hab =>
  Submodule.map_mono fun _ hQ => mem_weightAtMost_iff.2 fun d hd => (mem_weightAtMost_iff.1 hQ d hd).trans hab

theorem algebraMap_mem_filtration (c : K) : algebraMap K S c ∈ evalSpace p K n x 0 := by
  classical
  refine ⟨C c, mem_weightAtMost_iff.2 fun d hd => ?_, ?_⟩
  · rw [mem_support_iff, coeff_C] at hd
    split_ifs at hd with h
    · subst h
      simp [indexWeight]
    · exact absurd rfl hd
  · simp

theorem one_mem_degree_zero : (1 : S) ∈ evalSpace p K n x 0 := by
  simpa using algebraMap_mem_filtration p K n x 1

theorem mul_mem_filtration {a b : ℝ} {y z : S} (hy : y ∈ evalSpace p K n x a) (hz : z ∈ evalSpace p K n x b) :
    y * z ∈ evalSpace p K n x (a + b) := by
  obtain ⟨Q, hQ, rfl⟩ := hy
  obtain ⟨R, hR, rfl⟩ := hz
  exact ⟨Q * R, mul_mem_weightAtMost hQ hR, by simp⟩

theorem pow_mem_evaluated_filtration {a : ℝ} {y : S} (hy : y ∈ evalSpace p K n x a) (e : ℕ) :
    y ^ e ∈ evalSpace p K n x (e * a) := by
  induction e with
  | zero => simpa using one_mem_degree_zero p K n x
  | succ e ih =>
    have h := mul_mem_filtration p K n x ih hy
    rw [pow_succ]
    convert h using 2
    push_cast
    ring

theorem sum_mem_filtration {σ : Type} (g : σ → S) (u : σ → ℝ) (hg : ∀ v, g v ∈ evalSpace p K n x (u v))
    (P : MvPolynomial σ K) {k : ℝ} (hP : ∀ d ∈ P.support, Finsupp.weight u d ≤ k) :
    aeval g P ∈ evalSpace p K n x k := by
  classical
  rw [aeval_def, eval₂_eq]
  refine Submodule.sum_mem _ fun d hd => ?_
  rw [← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (eval_space_monotone p K n x (hP d hd) ?_)
  have ht : ∀ t : Finset σ, ∏ i ∈ t, g i ^ d i ∈ evalSpace p K n x (∑ i ∈ t, (d i : ℝ) * u i) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using one_mem_degree_zero p K n x
    | insert i t hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      exact mul_mem_filtration p K n x (pow_mem_evaluated_filtration p K n x (hg i) _) ih
  simpa [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul] using ht d.support

omit [Algebra K S] in
theorem variable_mem_weight_at_most_coord_weight (v : CoordIndex fun _ : η => n) : (X v : CoordPolynomial K fun _ : η =>
    n) ∈ weightAtMost p (fun _ : η => n) K 1 (coordWeight p v) :=
  mem_weightAtMost_iff.2 fun d hd => by
    rw [support_X, Finset.mem_singleton] at hd
    subst hd
    simp [indexWeight, Finsupp.weight_single]

theorem weightedSpanBound_generator (l : η) : WittWeightBound p K n x 1 (x l) := fun j hj => by
  rw [one_mul]
  exact ⟨X ⟨(l, j), hj⟩, variable_mem_weight_at_most_coord_weight p K n ⟨(l, j), hj⟩, aeval_X _ _⟩

theorem weightedSpanBound_intCast (m : ℤ) : WittWeightBound p K n x 0 (m : WittVector p S) := fun j _ => by
  rw [← map_intCast (WittVector.map (p := p) (algebraMap K S)) m, WittVector.map_coeff, zero_mul, zero_div]
  exact algebraMap_mem_filtration p K n x _

def rescaledEvaluatedFiltration : WittAuxiliary.Filtration2 S where
  F z := (evalSpace p K n x ((z : ℝ) / (p : ℝ) ^ (n - 1))).toAddSubgroup
  one := by simpa using one_mem_degree_zero p K n x
  mul := fun ha hb => by
    have h := mul_mem_filtration p K n x ha hb
    rwa [← add_div, ← Int.cast_add] at h

theorem weightedSpanBound_iff_wittDegreeBound {c : ℕ} {a : WittVector p S} (hn : 0 < n) :
    WittWeightBound p K n x c a ↔ WittAuxiliary.HasWittDegreeBound (rescaledEvaluatedFiltration p K n x) (c : ℤ) (n - 1) a := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have key : ∀ j : ℕ, (c : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n =
      (((c : ℤ) * (p : ℤ) ^ j : ℤ) : ℝ) / (p : ℝ) ^ (n - 1) := by
    intro j
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    push_cast
    rw [div_eq_div_iff (pow_ne_zero _ hp) (pow_ne_zero _ hp)]
    ring
  constructor
  · intro h j hj
    have h' := h j (by omega)
    rw [key] at h'
    exact h'
  · intro h j hj
    rw [key]
    exact h j (by omega)

end additionLawsExistIff

theorem weighted_span_laws : weightedSpanLawsStatement := by
  intro p _ K _ _ n η S _ _ x
  refine ⟨eval_space_monotone p K n x, one_mem_degree_zero p K n x, fun a b y z => mul_mem_filtration p K n x,
    weightedSpanBound_generator p K n x, weightedSpanBound_intCast p K n x, fun c a b ha hb => ?_, fun c c' a b ha hb => ?_,
    fun η' y c k hy => ?_⟩
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨fun j hj => absurd hj (Nat.not_lt_zero _), fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    · have ha' := (weightedSpanBound_iff_wittDegreeBound p K n x hn).1 ha
      have hb' := (weightedSpanBound_iff_wittDegreeBound p K n x hn).1 hb
      exact ⟨(weightedSpanBound_iff_wittDegreeBound p K n x hn).2 (ha'.add hb'),
          (weightedSpanBound_iff_wittDegreeBound p K n x hn).2 ha'.neg2⟩
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact fun j hj => absurd hj (Nat.not_lt_zero _)
    · have ha' := (weightedSpanBound_iff_wittDegreeBound p K n x hn).1 ha
      have hb' := (weightedSpanBound_iff_wittDegreeBound p K n x hn).1 hb
      exact (weightedSpanBound_iff_wittDegreeBound p K n x hn).2 ((ha'.mul hb').of_eq2 (Nat.cast_add c c').symm)
  · rintro _ ⟨Q, hQ, rfl⟩
    rw [AlgHom.toLinearMap_apply]
    refine sum_mem_filtration p K n x (fun v : CoordIndex fun _ : η' => n => (y v.1.1).coeff v.1.2)
      (fun v => c * coordWeight p v) (fun v => ?_) Q fun d hd => ?_
    · have h := hy v.1.1 v.1.2 v.2
      rw [mul_div_assoc] at h
      exact h
    · have hw : Finsupp.weight (fun v : CoordIndex fun _ : η' => n => (c : ℝ) * coordWeight p v) d = c * indexWeight p 1 d := by
        rw [indexWeight, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        simp only [nsmul_eq_mul, Pi.one_apply, one_mul]
        ring
      rw [hw]
      exact mul_le_mul_of_nonneg_left (mem_weightAtMost_iff.1 hQ d hd) (Nat.cast_nonneg c)

end ArithmeticCore.V.PeriodRepresentation
