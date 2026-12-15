/- Reading edition
Shows locally integral sets are subgroups with entries of transformed matrices integral,
that finite index passes to subgroups, and bounds integral-vector subgroup indices below
by exponentials of local minor bounds.
-/

import P.Arithmetic.L.LatticeMinimaAndCovolumeReductions

noncomputable section
namespace ArithmeticCore.FixedDegree2
open NumberField Module Matrix
open scoped Classical

namespace LocalMinorCovolumeReduction

variable {F ι : Type} [Field F] [NumberField F] [Fintype ι] {n : ℕ}

theorem place_entry_le_one_of_unit_mem {M : Matrix ι (Fin n) F} {Φ : FinitePlace F → Matrix ι ι F}
    (hunit : ∀ k, Pi.single k 1 ∈ integralLattice2 M Φ) (w : FinitePlace F) (i : ι)
    (l : Fin n) : w ((Φ w * M) i l) ≤ 1 := by
  have h := hunit l w i
  simpa [mulVec_single_one] using h

variable [DecidableEq ι]

omit [NumberField F] in
theorem relative_index_ne_zero_of_le {G G' : AddSubgroup (Fin n → F)} (hle : G' ≤ G)
    (hNonzero : ((integralVectorSubgroup F n).addSubgroupOf G).index ≠ 0) :
    ((integralVectorSubgroup F n).addSubgroupOf G').index ≠ 0 :=
  fun h => hNonzero (AddSubgroup.relIndex_eq_zero_of_le_right hle h)

theorem exp_neg_sum_le_local_index (hExistsBound5 : AdmissibleSetsAreSubgroups) (hfin : AdmissibleSubgroupIndexProperties)
    (hLocalStep3 : SinglePlaceIndexLowerBound) (hCombine13 : IndexProductBoundOnInsert) {M : Matrix ι (Fin n) F}
    {Φ : FinitePlace F → Matrix ι ι F} {S : Finset (FinitePlace F)} (hst : isAdmissibleLocalData M Φ S)
    (hunit : ∀ k, Pi.single k 1 ∈ integralLattice2 M Φ) (G : AddSubgroup (Fin n → F))
    (hG : (G : Set (Fin n → F)) = integralLattice2 M Φ) (o : FinitePlace F → ℝ) :
    ∀ T : Finset (FinitePlace F),
      (∀ w ∈ T, ∀ τ : Fin n → ι, w ((Φ w * M).submatrix τ id).det ≤ Real.exp (o w)) →
      ∀ G' : AddSubgroup (Fin n → F), (G' : Set (Fin n → F)) = restrictedAdmissibleVectors M Φ T →
        Real.exp (-∑ w ∈ T, o w) ≤ ((integralVectorSubgroup F n).addSubgroupOf G').index := by
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _ G' hG'
    obtain ⟨_, hle', hNonzero⟩ := hfin F ι n M Φ S ∅ G G' hst hunit hG hG'
    have h1 : (1 : ℝ) ≤ ((integralVectorSubgroup F n).addSubgroupOf G').index := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (relative_index_ne_zero_of_le hle' hNonzero)
    simpa using h1
  | insert w T hw ih =>
    intro ho G₃ hOneLeG
    obtain ⟨G₁, hG₁⟩ := (hExistsBound5 F ι n M Φ T).2
    obtain ⟨G₂, hG₂⟩ := (hExistsBound5 F ι n M Φ {w}).2
    have h₁ := ih (fun v hWitness => ho v (Finset.mem_insert_of_mem hWitness)) G₁ hG₁
    have h₂ := hLocalStep3 F ι n M Φ G₂ w (o w) hG₂ hst.1 (hst.2 w).1 (place_entry_le_one_of_unit_mem hunit w)
      (ho w (Finset.mem_insert_self w T))
    obtain ⟨_, hle', hNonzero⟩ := hfin F ι n M Φ S (insert w T) G G₃ hst hunit hG hOneLeG
    have h₃ := hCombine13 F ι n M Φ T w G₁ G₂ G₃ hw (fun v _ => place_entry_le_one_of_unit_mem hunit v) hG₁ hG₂
      hOneLeG (relative_index_ne_zero_of_le hle' hNonzero)
    have h₃' : (((integralVectorSubgroup F n).addSubgroupOf G₁).index : ℝ) *
        ((integralVectorSubgroup F n).addSubgroupOf G₂).index ≤ ((integralVectorSubgroup F n).addSubgroupOf G₃).index := by
      exact_mod_cast h₃
    rw [Finset.sum_insert hw, neg_add, Real.exp_add, mul_comm]
    exact (mul_le_mul h₁ h₂ (Real.exp_pos _).le (Nat.cast_nonneg _)).trans h₃'

end LocalMinorCovolumeReduction

open LocalMinorCovolumeReduction in
theorem local_minor_covolume_reduction : LocalMinorCovolumeReduction := by
  intro hden hExistsBound5 hfin hLocalStep3 hCombine13 hcov F ι _ _ _ _ n M Φ S hst hunit T o ho
  obtain ⟨⟨G, hG⟩, G', hG'⟩ := hExistsBound5 F ι n M Φ T
  obtain ⟨N, hN, hIsIntegral3⟩ := hden F ι n M Φ S hst
  obtain ⟨hint, hle', hNonzero⟩ := hfin F ι n M Φ S T G G' hst hunit hG hG'
  obtain ⟨L, hdisc, hM4, hmem, hvol⟩ := hcov F n G N hN (hint.trans hle')
    (fun a ha k => hIsIntegral3 a (hG ▸ ha) k)
  refine ⟨L, hdisc, hM4, fun y hy => ?_, ?_⟩
  · obtain ⟨z, hz, rfl⟩ := hmem y hy
    exact ⟨z, hG ▸ hz, rfl⟩
  · have hloc := exp_neg_sum_le_local_index hExistsBound5 hfin hLocalStep3 hCombine13 hst hunit G hG o T ho G' hG'
    have hmono : (((integralVectorSubgroup F n).addSubgroupOf G').index : ℝ) ≤
        ((integralVectorSubgroup F n).addSubgroupOf G).index := by
      exact_mod_cast AddSubgroup.relIndex_le_of_le_right hle' hNonzero
    have hpos := ZLattice.covolume_pos L
    have hs := Real.exp_pos (∑ w ∈ T, o w)
    have key : ZLattice.covolume L * Real.exp (-∑ w ∈ T, o w) ≤
        Real.sqrt |(NumberField.discr F : ℝ)| ^ n :=
      (mul_le_mul_of_nonneg_left (hloc.trans hmono) hpos.le).trans hvol
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ hs] at key
    exact key

end ArithmeticCore.FixedDegree2
