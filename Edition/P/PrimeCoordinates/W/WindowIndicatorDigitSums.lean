/- Reading edition
Studies disjoint window indicators and their complement, shows they partition unity and
stay admissible, and computes Gram values of the corresponding weighted digit sums against
each other and the top element.
-/

module

public import P.PrimeCoordinates.W.WeightedGeneratorLevelFunctions
public import P.PrimeCoordinates.F.FlatSubconeBoxSumAlgebra

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.DigitCombination
open MetricCone
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {D : WeightedSupportSystem W} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}

def prefixWindowWeight (η l : ℝ) (j : ℕ) : ℕ → ℝ → ℝ≥0 := fun i => if i < j then windowIndicator η l else 0
def complementWindow (η : ℝ) (Λ : Finset ℝ) : ℝ → ℝ≥0 := 1 - ∑ l ∈ Λ, windowIndicator η l

theorem zero_weight_admissible : isAdmissibleWeight p 0 := isAdmissibleWeight.const 0
theorem is_admissible_weight_one : isAdmissibleWeight p 1 := isAdmissibleWeight.const 1
theorem admissible_sum {ι : Type} {s : Finset ι} {γ : ι → ℝ → ℝ≥0} (h : ∀ i ∈ s, isAdmissibleWeight p (γ i)) :
    isAdmissibleWeight p (∑ i ∈ s, γ i) := Finset.sum_induction γ _ (fun _ _ => isAdmissibleWeight.add) zero_weight_admissible h
theorem is_admissible_weight_prefix_window (l : ℝ) (j i : ℕ) : isAdmissibleWeight p (prefixWindowWeight η l j i) := by
  unfold prefixWindowWeight
  split_ifs
  exacts [window_indicator_admissible η l, zero_weight_admissible]
theorem complementWindow_admissible : isAdmissibleWeight p (complementWindow η Λ) :=
  is_admissible_weight_one.sub2 (admissible_sum (p := p) fun l _ => window_indicator_admissible η l).1

theorem window_indicator_mul_self (l μ : ℝ) : windowIndicator η l μ * windowIndicator η l μ = windowIndicator η l μ := by
  by_cases hμ : μ ∈ joinShiftedUnit η l <;> simp [windowIndicator, hμ]
theorem window_mul_complement_eq_zero {l : ℝ} (hl : l ∈ Λ) (μ : ℝ) : windowIndicator η l μ * complementWindow η Λ μ = 0 := by
  by_cases hμ : μ ∈ joinShiftedUnit η l
  · have : windowIndicator η l μ ≤ ∑ l ∈ Λ, windowIndicator η l μ :=
      Finset.single_le_sum (f := (windowIndicator η · μ)) (fun _ _ => zero_le) hl
    rw [windowIndicator, Set.indicator_of_mem hμ, Pi.one_apply] at this
    rw [complementWindow, Pi.sub_apply, Finset.sum_apply, Pi.one_apply, tsub_eq_zero_of_le this, mul_zero]
  · rw [windowIndicator, Set.indicator_of_notMem hμ, zero_mul]

section Disjoint
variable (hd : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → upperWindow η l ≤ lo η l')
include hd
theorem window_eq_of_mem_both {l l' μ : ℝ} (hl : l ∈ Λ) (hl' : l' ∈ Λ) (hμ : μ ∈ joinShiftedUnit η l) (hμ' : μ ∈ joinShiftedUnit η l') : l = l' := by
  rcases lt_trichotomy l l' with h | h | h
  exacts [absurd ((hμ.2.trans_le (hd l hl l' hl' h)).trans hμ'.1) (lt_irrefl μ), h,
    absurd ((hμ'.2.trans_le (hd l' hl' l hl h)).trans hμ.1) (lt_irrefl μ)]
theorem window_mul_window_eq_zero {l l' : ℝ} (hl : l ∈ Λ) (hl' : l' ∈ Λ) (e : l ≠ l') (μ : ℝ) : windowIndicator η l μ * windowIndicator η l' μ = 0 := by
  by_cases hμ : μ ∈ joinShiftedUnit η l
  · rw [windowIndicator, windowIndicator, Set.indicator_of_notMem fun hμ' => e (window_eq_of_mem_both hd hl hl' hμ hμ'), mul_zero]
  · rw [windowIndicator, Set.indicator_of_notMem hμ, zero_mul]
theorem windows_add_complement_eq_one : ∑ l ∈ Λ, windowIndicator η l + complementWindow η Λ = 1 := by
  funext μ
  rw [complementWindow, Pi.add_apply, Pi.sub_apply, Finset.sum_apply]
  refine add_tsub_cancel_of_le ?_
  by_cases hμ : ∃ l ∈ Λ, μ ∈ joinShiftedUnit η l
  · obtain ⟨l, hl, hμ⟩ := hμ
    rw [Finset.sum_eq_single_of_mem (f := (windowIndicator η · μ)) l hl fun l' hl' e =>
      Set.indicator_of_notMem (fun hμ' => e (window_eq_of_mem_both hd hl' hl hμ' hμ)) _]
    exact (Set.indicator_of_mem hμ _).le
  · rw [Finset.sum_eq_zero (f := (windowIndicator η · μ)) fun l hl =>
      Set.indicator_of_notMem (fun hμ' => hμ ⟨l, hl, hμ'⟩) _]
    exact zero_le
end Disjoint

theorem nondegenerate_digit_family {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → SampleDomain → ZMod (p ^ n)}
    (hE : Uniform2 fun ω α => E α ω) : Uniform2 fun ω (q : σ × Fin n) => slotCompression p q.2 (E q.1 ω) :=
  hE.comp (uniform_fibers_equiv ((Equiv.piCongrRight fun _ => Equiv.ofBijective _ (digits_bijective (p := p) n)).trans
    (Equiv.curry σ (Fin n) (ZMod p)).symm))

variable (D) in
def digitSumSet (E : SampleDomain → ZMod (p ^ n)) : Set W.M.F := {y | ∃ γ, (∀ i, isAdmissibleWeight p (γ i)) ∧ y = weightedDigitConeSum D n γ E}

theorem complementWindowLevel_eq : complementWindowLevel D n η Λ = weightedDigitConeSum D n fun _ => complementWindow η Λ := rfl
theorem weighted_digit_sum_congr {γ γ' : ℕ → ℝ → ℝ≥0} (h : ∀ i < n, γ i = γ' i) (E : SampleDomain → ZMod (p ^ n)) :
    weightedDigitConeSum D n γ E = weightedDigitConeSum D n γ' E := finsetBoxSum_congr fun i hi => by rw [h i (Finset.mem_range.1 hi)]

variable [W.IsDense] {E : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 E)
include hE
theorem weighted_digit_sum_smul {γ : ℕ → ℝ → ℝ≥0} (h : ∀ i, isAdmissibleWeight p (γ i)) (c : ℝ≥0) :
    weightedDigitConeSum D n (c • γ) E = c • weightedDigitConeSum D n γ E := (weighted_digit_sum_linear_and_gram h h c hE).2.1
theorem weighted_digit_sum_zero : weightedDigitConeSum D n 0 E = 0 := by
  simpa using weighted_digit_sum_smul (D := D) hE (γ := 0) (fun _ => zero_weight_admissible) 0

theorem digitSumSet_flat : FlatSubcone (digitSumSet D E) := by
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat (E := fun i : Fin n => slotCompression p i ∘ E)
    (hE.comp (uniform_fibers_equiv (Equiv.ofBijective _ (digits_bijective (p := p) n))))
  refine flat.of_subset2 ⟨⟨0, fun _ => zero_weight_admissible, (weighted_digit_sum_zero hE).symm⟩, ?_, ?_⟩ ?_
  · rintro c _ ⟨γ, hγ, rfl⟩
    exact ⟨c • γ, fun i => (hγ i).smul c, (weighted_digit_sum_smul hE hγ c).symm⟩
  · rintro _ ⟨γ, hγ, rfl⟩ _ ⟨γ', hγ', rfl⟩
    exact ⟨γ + γ', fun i => (hγ i).add (hγ' i), (weighted_digit_sum_linear_and_gram hγ hγ' 1 hE).1.symm⟩
  · rintro _ ⟨γ, hγ, rfl⟩
    exact flat.finsetBoxSum_mem fun i hi => mem _ ⟨i, Finset.mem_range.1 hi⟩ (hγ i)

theorem box_sum_weighted_digit_sums {ι : Type} (s : Finset ι) {γ : ι → ℕ → ℝ → ℝ≥0} (h : ∀ q i, isAdmissibleWeight p (γ q i)) :
    coneSum s (fun q => weightedDigitConeSum D n (γ q) E) = weightedDigitConeSum D n (∑ q ∈ s, γ q) E := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [finsetBoxSum_empty, Finset.sum_empty, weighted_digit_sum_zero hE]
  | insert a s ha ih =>
    rw [finset_box_sum_insert_of_flat (digitSumSet_flat hE) ha fun q _ => ⟨γ q, h q, rfl⟩, ih, Finset.sum_insert ha,
      (weighted_digit_sum_linear_and_gram (h a) (fun i => Finset.sum_apply i s γ ▸ admissible_sum fun q _ => h q i) 1 hE).1]

theorem gram_image_translated_image {l : ℝ} {j : ℕ} (hj : j ≤ n) {γ : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, isAdmissibleWeight p (γ i)) :
    pairing2 (weightedDigitConeSum D n (prefixWindowWeight η l j) E) (weightedDigitConeSum D n γ E) =
      ∑ i ∈ Finset.range j, ∫ μ, ((windowIndicator η l μ * γ i μ : ℝ≥0) : ℝ) ∂D.m := by
  rw [(weighted_digit_sum_linear_and_gram (is_admissible_weight_prefix_window l j) hγ 1 hE).2.2, ← Finset.sum_subset (Finset.range_mono hj) fun i _ hi => by
    simp [prefixWindowWeight, Finset.mem_range.not.1 hi]]
  exact Finset.sum_congr rfl fun i hi => by simp [prefixWindowWeight, Finset.mem_range.1 hi]

omit hE in
theorem window_indicator_moments {l : ℝ} (h : Orthogonal2 p η l) : ∫ μ, (windowIndicator η l μ : ℝ) ∂D.m = dyadicScale η := by
  rw [D.measure_eq_canonical (le_trans (by norm_num) h.hScaledBound8), h.window_indicator_moments.1]

theorem gram_lowWindow_top {l : ℝ} (h : Orthogonal2 p η l) {j : ℕ} (hj : j ≤ n) :
    pairing2 (weightedDigitConeSum D n (prefixWindowWeight η l j) E) (partitionValue W E) = j * dyadicScale η := by
  rw [← weighted_digit_sum_one (D := D) hE, gram_image_translated_image hE hj fun _ => is_admissible_weight_one]
  simp [window_indicator_moments h]
theorem gram_lowWindow_nested {l : ℝ} (h : Orthogonal2 p η l) {j j' : ℕ} (hj : j ≤ j') (hj' : j' ≤ n) :
    pairing2 (weightedDigitConeSum D n (prefixWindowWeight η l j) E) (weightedDigitConeSum D n (prefixWindowWeight η l j') E) = j * dyadicScale η := by
  rw [gram_image_translated_image hE (hj.trans hj') (is_admissible_weight_prefix_window l j'), Finset.sum_congr rfl fun i hi => by
    rw [prefixWindowWeight, ite_eq_left ((Finset.mem_range.1 hi).trans_le hj)]]
  simp only [window_indicator_mul_self, window_indicator_moments h, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
theorem gram_lowWindow_complement {l : ℝ} (hl : l ∈ Λ) {j : ℕ} (hj : j ≤ n) :
    pairing2 (weightedDigitConeSum D n (prefixWindowWeight η l j) E) (complementWindowLevel D n η Λ E) = 0 := by
  rw [complementWindowLevel_eq, gram_image_translated_image hE hj fun _ => complementWindow_admissible]
  simp [window_mul_complement_eq_zero hl]
theorem gram_translated_images (hd : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → upperWindow η l ≤ lo η l') {l l' : ℝ} (hl : l ∈ Λ) (hl' : l' ∈ Λ)
    (e : l ≠ l') {j : ℕ} (hj : j ≤ n) (j' : ℕ) :
    pairing2 (weightedDigitConeSum D n (prefixWindowWeight η l j) E) (weightedDigitConeSum D n (prefixWindowWeight η l' j') E) = 0 := by
  rw [gram_image_translated_image hE hj (is_admissible_weight_prefix_window l' j')]
  refine Finset.sum_eq_zero fun i _ => ?_
  unfold prefixWindowWeight
  split_ifs <;> simp [window_mul_window_eq_zero hd hl hl' e]

theorem box_lowWindows_complement_eq_top (hd : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → upperWindow η l ≤ lo η l') :
    coneSum Finset.univ (fun l : Λ => weightedDigitConeSum D n (prefixWindowWeight η l n) E) ⊞₂ complementWindowLevel D n η Λ E = partitionValue W E := by
  rw [box_sum_weighted_digit_sums hE _ fun (l : Λ) => is_admissible_weight_prefix_window l n, complementWindowLevel_eq, ← (weighted_digit_sum_linear_and_gram (fun i => Finset.sum_apply i _
    (fun l : Λ => prefixWindowWeight η l n) ▸ admissible_sum fun l _ => is_admissible_weight_prefix_window l n i) (fun _ => complementWindow_admissible) 1 hE).1,
    ← weighted_digit_sum_one (D := D) hE]
  refine weighted_digit_sum_congr (fun i hi => ?_) E
  rw [Pi.add_apply, Finset.sum_apply, ← windows_add_complement_eq_one hd, ← Finset.sum_coe_sort Λ]
  simp only [prefixWindowWeight, ite_eq_left hi]

end AuxiliaryTheory.PrimeCoordinates.DigitCombination
