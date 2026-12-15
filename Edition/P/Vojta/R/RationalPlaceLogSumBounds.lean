/- Reading edition
Evaluates local entropy factors and combines local inequalities with the rational product
formula to bound a global sum of logarithms.
-/

module
public import P.Vojta.R.RationalPlacesVolumeExcessReduction

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AbcCriteria.stages2
open Filter ArithmeticCore.V.AbcCriteria

namespace LimitInequalityTransfer

theorem component_entropy_stage_factor (slot_optional_label_card_le : ProductFormulaProperties) (N : ℝ) (w : Option Nat.Primes) :
    archimedeanFactor2 (stageFactor w) N = w.elim N fun _ => 1 := by
  obtain ⟨hValEq14, hna, -⟩ := slot_optional_label_card_le
  cases w with
  | some q => simp [archimedeanFactor2, hna q]
  | none =>
    unfold archimedeanFactor2
    split_ifs with h
    · have h2 := h 1 1
      simp only [hValEq14, placeNorm, Option.elim] at h2
      norm_num at h2
    · rfl

theorem bound_pos (𝒮 : ProductCompatibility) (μ : ℝ) (i : ℕ) (w : Option Nat.Primes) : 0 < bound 𝒮 μ i w := by
  cases w <;> simp [bound, Real.exp_pos]

theorem log_bound_eq2 (𝒮 : ProductCompatibility) (μ : ℝ) (i : ℕ) (w : Option Nat.Primes) :
    Real.log (bound 𝒮 μ i w) = w.elim (-μ * 𝒮.J i) fun _ => 0 := by
  cases w <;> simp [bound]

theorem factor_log_sum_le (slot_optional_label_card_le : ProductFormulaProperties) (𝒮 : ProductCompatibility) (a a' : Option Nat.Primes → ℝ) (μ N : ℝ) (n : ℕ)
    (i : ℕ) (z : ℚ) (hz : z ≠ 0) (ha : (Function.support fun w => Real.log (a w)).Finite)
    (ha' : (Function.support fun w => Real.log (a' w)).Finite)
    (h : ∀ w, 0 < a w ∧ 0 < a' w ∧ placeNorm w z * a w ≤ archimedeanFactor2 (stageFactor w) N * bound 𝒮 μ i w ^ n * a' w) :
    ∑ᶠ w, Real.log (a w) ≤ Real.log N + n * (-μ * 𝒮.J i) + ∑ᶠ w, Real.log (a' w) := by
  have hListSpec := slot_optional_label_card_le
  obtain ⟨hValEq14, -, hProdBound⟩ := slot_optional_label_card_le
  obtain ⟨hLt, hz2, -⟩ := hProdBound z hz
  classical
  set S : Finset (Option Nat.Primes) := insert none (ha.toFinset ∪ ha'.toFinset ∪ hLt.toFinset) with hS
  have sub : ∀ {g : Option Nat.Primes → ℝ} (hg : (Function.support g).Finite),
      (Function.support g) ⊆ ↑(hg.toFinset) := fun hg w hw => by simpa using hw
  have s1 : ha.toFinset ⊆ S :=
    (Finset.subset_union_left.trans Finset.subset_union_left).trans (Finset.subset_insert _ _)
  have s2 : ha'.toFinset ⊆ S :=
    (Finset.subset_union_right.trans Finset.subset_union_left).trans (Finset.subset_insert _ _)
  have hSumEstimate3 : hLt.toFinset ⊆ S := Finset.subset_union_right.trans (Finset.subset_insert _ _)
  have e1 : ∑ᶠ w, Real.log (a w) = ∑ w ∈ S, Real.log (a w) :=
    finsum_eq_sum_of_support_subset _ ((sub ha).trans (Finset.coe_subset.2 s1))
  have e2 : ∑ᶠ w, Real.log (a' w) = ∑ w ∈ S, Real.log (a' w) :=
    finsum_eq_sum_of_support_subset _ ((sub ha').trans (Finset.coe_subset.2 s2))
  have e3 : ∑ w ∈ S, Real.log (placeNorm w z) = 0 := by
    rw [← hz2]; exact (finsum_eq_sum_of_support_subset _ ((sub hLt).trans (Finset.coe_subset.2 hSumEstimate3))).symm
  have hnone : none ∈ S := Finset.mem_insert_self _ _
  have hEstimate12 : ∑ w ∈ S, Real.log (archimedeanFactor2 (stageFactor w) N) = Real.log N := by
    rw [Finset.sum_eq_single_of_mem none hnone]
    · simp [component_entropy_stage_factor hListSpec]
    · intro w _ hw
      cases w with
      | none => exact absurd rfl hw
      | some q => simp [component_entropy_stage_factor hListSpec]
  have hRelBound : ∑ w ∈ S, (n : ℝ) * Real.log (bound 𝒮 μ i w) = n * (-μ * 𝒮.J i) := by
    rw [Finset.sum_eq_single_of_mem none hnone]
    · simp [log_bound_eq2]
    · intro w _ hw
      cases w with
      | none => exact absurd rfl hw
      | some q => simp [log_bound_eq2]
  have loc : ∀ w, Real.log (placeNorm w z) + Real.log (a w) ≤
      Real.log (archimedeanFactor2 (stageFactor w) N) + n * Real.log (bound 𝒮 μ i w) + Real.log (a' w) := by
    intro w
    obtain ⟨h1, h2, h3⟩ := h w
    have hy : 0 < placeNorm w z := by rw [← hValEq14]; exact (stageFactor w).pos hz
    have hb := bound_pos 𝒮 μ i w
    have hl : 0 < placeNorm w z * a w := mul_pos hy h1
    have hr := lt_of_lt_of_le hl h3
    have hs : archimedeanFactor2 (stageFactor w) N ≠ 0 := by
      intro h0; rw [h0] at hr; simp at hr
    have := Real.log_le_log hl h3
    rw [Real.log_mul hy.ne' h1.ne', Real.log_mul (mul_ne_zero hs (pow_ne_zero _ hb.ne')) h2.ne',
      Real.log_mul hs (pow_ne_zero _ hb.ne'), Real.log_pow] at this
    exact this
  have hsum := Finset.sum_le_sum fun w (_ : w ∈ S) => loc w
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, e3, hEstimate12, hRelBound] at hsum
  rw [e1, e2]
  linarith

end LimitInequalityTransfer

open LimitInequalityTransfer in
theorem product_formula_sum : LimitInequalityStep := by
  intro values slot_optional_label_card_le 𝒮 a a' x x' μ N n y hy hloc ha ha'
  have hNonzero := (values 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸).2.2.2.1 y hy
  have hIndexJ : ∀ᶠ i in (𝒮.U : Filter ℕ), 0 < 𝒮.J i := 𝒮.tendsto.eventually_gt_atTop 0
  have key : ∀ᶠ i in (𝒮.U : Filter ℕ), (∑ᶠ w, Real.log (a i w)) / 𝒮.J i ≤
      Real.log N / 𝒮.J i - n * μ + (∑ᶠ w, Real.log (a' i w)) / 𝒮.J i := by
    filter_upwards [hloc, hNonzero, hIndexJ] with i ⟨h1, h2, h3⟩ hi hJi
    have := factor_log_sum_le slot_optional_label_card_le 𝒮 (a i) (a' i) μ N n i _ hi h1 h2 h3
    have e : Real.log N / 𝒮.J i - n * μ + (∑ᶠ w, Real.log (a' i w)) / 𝒮.J i =
        (Real.log N + n * (-μ * 𝒮.J i) + ∑ᶠ w, Real.log (a' i w)) / 𝒮.J i := by
      field_simp
      ring
    rw [e]
    exact div_le_div_of_nonneg_right this hJi.le
  have hlim : Tendsto (fun i => Real.log N / 𝒮.J i - n * μ + (∑ᶠ w, Real.log (a' i w)) / 𝒮.J i)
      (𝒮.U : Filter ℕ) (nhds (0 - n * μ + x')) :=
    ((tendsto_const_nhds.div_atTop 𝒮.tendsto).sub tendsto_const_nhds).add ha'
  have := le_of_tendsto_of_tendsto ha hlim key
  linarith

end ArithmeticCore.V.AbcCriteria.stages2
