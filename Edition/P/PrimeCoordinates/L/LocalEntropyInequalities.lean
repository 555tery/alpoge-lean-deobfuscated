/- Reading edition
Develops entropy for locally determined random variables, reducing to finite
configurations, proving nonnegativity, uniform entropy, monotonicity under determination,
subadditivity, independence additivity and Fano-type bounds.
-/

module

public import P.PrimeCoordinates.U.UniformCoordinatesAndIndependentLaws

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
variable {Γ Δ Θ : Type}

namespace Locality
theorem prob_eq_local_prob {Z : SampleDomain → Γ} {I : Finset CoordSlot} (h : DependsOn Z (I : Set CoordSlot)) (P : Γ → Prop) :
    prob (fun ω => P (Z ω)) = FiniteEntropy.prob fun x : localConfig I => P (Z (extend2 I x)) :=
  prob_eq_local (dependsOn_of_determined h (determined_comp Z P))

theorem entropy_eq_local_entropy {Z : SampleDomain → Γ} {I : Finset CoordSlot} (h : DependsOn Z (I : Set CoordSlot)) :
    H Z = FiniteEntropy.H fun x : localConfig I => Z (extend2 I x) := by
  classical
  rw [H, FiniteEntropy.H, finsum_eq_sum_of_support_subset (s := Finset.univ.image fun x : localConfig I => Z (extend2 I x))]
  · exact Finset.sum_congr (by congr) fun c _ => congrArg _ (prob_eq_local_prob h (· = c))
  · intro c hc
    by_contra hc'
    refine hc ((congrArg _ (prob_eq_zero fun ω e => hc' ?_)).trans Real.negMulLog_zero)
    exact Finset.mem_image.2 ⟨restrictTo I ω, Finset.mem_univ _, (apply_extend_restrict h ω).trans e⟩

theorem pair_dependsOn {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} {S : Set CoordSlot} (h : DependsOn Z S) (h' : DependsOn Z' S) :
    DependsOn (pair2 Z Z') S := fun _ _ e => Prod.ext (h e) (h' e)
end Locality

theorem entropy_eq_partitionEntropy {Z : SampleDomain → Γ} {I : Finset CoordSlot} (h : DependsOn Z (I :
    Set CoordSlot)) : H Z = partitionEntropy I (Setoid.ker Z) := by
  rw [Locality.entropy_eq_local_entropy h, entropy_eq_quotient_entropy]
  exact FiniteEntropy.entropy_eq_of_same_fibers fun _ _ => Quotient.eq
theorem entropy_nonneg (Z : SampleDomain → Γ) : 0 ≤ H Z :=
  finsum_nonneg fun _ => Real.negMulLog_nonneg (Locality.prob_nonneg _) (Locality.prob_le_one2 _)
theorem Uniform2.H [Fintype Γ] {E : SampleDomain → Γ} (h : Uniform2 E) : H E = Real.log (Fintype.card Γ) := by
  obtain ⟨I, hI⟩ := h.1
  rw [Locality.entropy_eq_local_entropy hI]
  exact FiniteEntropy.entropy_eq_log_card_of_uniform fun c => (Locality.prob_eq_local_prob hI (· = c)).symm.trans (h.2 c)
theorem entropy_le_of_measurable {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} (h : Loc Z) (h' : determinedBy Z' Z) : H Z' ≤ H Z := by
  obtain ⟨I, hI⟩ := h
  rw [Locality.entropy_eq_local_entropy hI, Locality.entropy_eq_local_entropy (Locality.dependsOn_of_determined hI h')]
  exact FiniteEntropy.entropy_le_of_determined fun _ _ => h' _ _
theorem joint_entropy_le_add {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} (h : Loc Z) (h' : Loc Z') : H (pair2 Z Z') ≤ H Z + H Z' := by
  obtain ⟨I, hI, hI'⟩ := Locality.exists_common_dependence h h'
  rw [Locality.entropy_eq_local_entropy hI, Locality.entropy_eq_local_entropy hI',
      Locality.entropy_eq_local_entropy (Locality.pair_dependsOn hI hI')]
  exact FiniteEntropy.joint_entropy_le_add _ _
theorem Indep.H {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} (h : Indep Z Z') : H (pair2 Z Z') = H Z + H Z' := by
  obtain ⟨I, hI, hI'⟩ := Locality.exists_common_dependence h.1 h.2.1
  rw [Locality.entropy_eq_local_entropy hI, Locality.entropy_eq_local_entropy hI',
      Locality.entropy_eq_local_entropy (Locality.pair_dependsOn hI hI')]
  refine FiniteEntropy.joint_entropy_eq_add_of_independent fun a b => ?_
  rw [← Locality.prob_eq_local_prob hI (· = a), ← Locality.prob_eq_local_prob hI' (· = b), ← h.2.2]
  exact (Locality.prob_eq_local_prob (Locality.pair_dependsOn hI hI') fun x => x.1 = a ∧ x.2 = b).symm
theorem entropy_pair_sub_le_fano {Z Z' : SampleDomain → Γ} (h : Loc Z) (h' : Loc Z') {N : ℕ} (hN : (Set.range Z).ncard ≤ N) :
    H (pair2 Z Z') - H Z' ≤ Real.binEntropy (prob fun ω => Z ω ≠ Z' ω) + (prob fun ω => Z ω ≠ Z' ω) * Real.log N := by
  obtain ⟨I, hI, hI'⟩ := Locality.exists_common_dependence h h'
  have conditionalEntropy_le_error_bound := FiniteEntropy.prediction_error_bound_on_support (fun x :
      Locality.localConfig I => Z (extend2 I x)) (fun x => Z' (extend2 I x)) id h.finite_range2.toFinset
    fun x => by simp
  have log : Real.log h.finite_range2.toFinset.card ≤ Real.log N :=
    Real.log_le_log (Nat.cast_pos.2 (Finset.card_pos.2 ⟨Z 0, by simp⟩))
      (Nat.cast_le.2 (Set.ncard_eq_toFinset_card _ h.finite_range2 ▸ hN))
  rw [Locality.entropy_eq_local_entropy hI', Locality.entropy_eq_local_entropy (Locality.pair_dependsOn hI hI'),
    Locality.prob_eq_local_prob (Locality.pair_dependsOn hI hI') fun x => x.1 ≠ x.2]
  exact conditionalEntropy_le_error_bound.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left log (FiniteEntropy.prob_nonneg _)))
theorem entropy_le_fano_const [Fintype Γ] {Z : SampleDomain → Γ} (h : Loc Z) (c₀ : Γ) : H Z ≤ Real.binEntropy (prob fun ω => Z ω ≠ c₀) +
    (prob fun ω => Z ω ≠ c₀) * Real.log (Fintype.card Γ) := by
  obtain ⟨I, hI⟩ := h
  have conditionalEntropy_le_error_bound := FiniteEntropy.conditionalEntropy_le_error_bound (fun x :
      Locality.localConfig I => Z (extend2 I x)) (fun _ => ()) fun _ => c₀
  have unit : FiniteEntropy.H (fun _ : Locality.localConfig I =>
      ()) ≤ 0 := by simpa using FiniteEntropy.entropy_le_log_card fun _ : Locality.localConfig I => ()
  have mono : FiniteEntropy.H (fun x : Locality.localConfig I => Z (extend2 I x)) ≤ FiniteEntropy.H fun x :
      Locality.localConfig I => (Z (extend2 I x), ()) :=
    FiniteEntropy.entropy_le_of_determined fun _ _ => congrArg Prod.fst
  rw [Locality.entropy_eq_local_entropy hI, Locality.prob_eq_local_prob hI (· ≠ c₀)]
  rw [FiniteEntropy.conditionalEntropy] at conditionalEntropy_le_error_bound
  linarith

end AuxiliaryTheory.PrimeCoordinates
