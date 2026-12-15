/- Reading edition
Develops locality of random variables on finite digit sequences, showing closure under
composition, pairing and renaming, and computing probabilities of local events including
invariance, total mass and disjoint independence.
-/

module

public import P.PrimeCoordinates.F.FiniteSampleProbabilityAndBlocks
import P.Auxiliary.P.PartitionPathRenamingInvariance

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
variable {Γ Δ Θ : Type}

namespace Locality
abbrev localConfig (I : Finset CoordSlot) : Type := (n : I) → Fin (SizedIndex.size (n : CoordSlot))

theorem restrict_extend (I : Finset CoordSlot) (x : localConfig I) : restrictTo I (extend2 I x) = x :=
  funext fun n => dite_eq_left n.2

theorem apply_extend_restrict {Z : SampleDomain → Γ} {I : Finset CoordSlot} (h : DependsOn Z (I : Set CoordSlot)) (ω : SampleDomain) :
    Z (extend2 I (restrictTo I ω)) = Z ω :=
  h fun _ hn => dite_eq_left hn

theorem restrict_dependsOn (I : Finset CoordSlot) : DependsOn (restrictTo I) (I : Set CoordSlot) :=
  fun _ _ h => funext fun n => h n n.2

theorem loc_restrict (I : Finset CoordSlot) : Loc (restrictTo I) := ⟨I, restrict_dependsOn I⟩

theorem dependsOn_of_determined {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} {S : Set CoordSlot} (h :
    DependsOn Z S) (h' : determinedBy Z' Z) :
    DependsOn Z' S := fun _ _ e => h' _ _ (h e)

theorem pair_dependsOn_support {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} {I I' : Finset CoordSlot} (h :
    DependsOn Z (I : Set CoordSlot))
    (h' : DependsOn Z' (I' : Set CoordSlot)) : DependsOn (pair2 Z Z') ((I ∪ I' : Finset CoordSlot) : Set CoordSlot) :=
  fun _ _ e => Prod.ext (h fun n hn => e n (by simp [show n ∈ I from hn]))
    (h' fun n hn => e n (by simp [show n ∈ I' from hn]))

theorem determined_comp (Z : SampleDomain → Γ) (f : Γ → Δ) : determinedBy (fun ω => f (Z ω)) Z := fun _ _ e => congrArg f e

theorem exists_pred_of_determined {Z : SampleDomain → Γ} {A : SampleDomain → Prop} (h : determinedBy A Z) : ∃ P : Γ →
    Prop, A = fun ω => P (Z ω) :=
  ⟨fun c => ∃ ω, Z ω = c ∧ A ω, funext fun ω => propext
    ⟨fun a => ⟨ω, rfl, a⟩, fun ⟨ω', e, a⟩ => h ω' ω e ▸ a⟩⟩
end Locality

theorem dependsOn_iff_kerOn {Z : SampleDomain → Γ} {I : Finset CoordSlot} :
    DependsOn Z (I : Set CoordSlot) ↔ CoordIndex.On2 (Setoid.ker Z) I :=
  ⟨fun h _ _ e => h (PartitionPathRenaming.agree_on_iff.1 e), fun h _ _ e => h (PartitionPathRenaming.agree_on_iff.2 e)⟩

theorem Loc.of_determined {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} (h : Loc Z) (h' : determinedBy Z' Z) : Loc Z' :=
  h.imp fun _ hI => Locality.dependsOn_of_determined hI h'
theorem Loc.comp {Z : SampleDomain → Γ} (h : Loc Z) (f : Γ → Δ) : Loc (f ∘ Z) := h.of_determined (Locality.determined_comp Z f)
theorem Loc.pair2 {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} (h : Loc Z) (h' : Loc Z') : Loc (pair2 Z Z') :=
  let ⟨_, hI⟩ := h
  let ⟨_, hI'⟩ := h'
  ⟨_, Locality.pair_dependsOn_support hI hI'⟩
theorem Loc.stack {σ : Type} [Finite σ] {Γ : σ → Type} {Z : ∀ α, SampleDomain → Γ α} (h : ∀ α, Loc (Z α)) :
    Loc fun ω α => Z α ω := by
  have := Fintype.ofFinite σ
  choose I hI using h
  refine ⟨Finset.univ.biUnion I, fun ω ω' e => funext fun α => hI α fun n hn => e n ?_⟩
  exact Finset.mem_biUnion.2 ⟨α, Finset.mem_univ α, hn⟩
theorem Loc.finite_range2 {Z : SampleDomain → Γ} (h : Loc Z) : (Set.range Z).Finite := by
  obtain ⟨I, hI⟩ := h
  refine (Set.finite_range fun x => Z (extend2 I x)).subset ?_
  rintro _ ⟨ω, rfl⟩
  exact ⟨restrictTo I ω, Locality.apply_extend_restrict hI ω⟩

theorem ker_rename (g : RenamingGroup) (Z : SampleDomain → Γ) : Setoid.ker (rename2 g Z) = CoordIndex.move g.1 (Setoid.ker Z) := rfl
theorem ker_restrict (I : Finset CoordSlot) : Setoid.ker (restrictTo I) = agreeOn I := rfl
theorem rename_eq_self_iff {g : RenamingGroup} {Z : SampleDomain → Γ} : rename2 g Z = Z ↔
    g ∈ diagonal_equalizer_stable (Setoid.ker Z) := by
  refine ⟨fun h ω => ?_, fun h => funext fun ω => ?_⟩
  · simpa using (congrFun h (g.1 ω)).symm
  · simpa using (h (g.1.symm ω)).symm

namespace Locality
theorem rename_mul (g h : RenamingGroup) (Z : SampleDomain → Γ) : rename2 (g * h) Z = rename2 g (rename2 h Z) := rfl
theorem rename_rename_inv (g : RenamingGroup) (Z : SampleDomain → Γ) : rename2 g (rename2 g⁻¹ Z) = Z :=
  funext fun ω => congrArg Z (g.1.apply_symm_apply ω)

theorem dependsOn_rename {g : RenamingGroup} {I : Finset CoordSlot} (hg : Renaming g.1 I) {Z : SampleDomain → Γ}
    (h : DependsOn Z (I : Set CoordSlot)) : DependsOn (rename2 g Z) (I : Set CoordSlot) :=
  fun _ _ e => h (PartitionPathRenaming.agree_on_iff.1 (hg.inv2.2 _ _ (PartitionPathRenaming.agree_on_iff.2 e)))

theorem exists_common_support {Z : SampleDomain → Γ} (h : Loc Z) (g : RenamingGroup) :
    ∃ I : Finset CoordSlot, DependsOn Z (I : Set CoordSlot) ∧ Renaming g.1 I := by
  obtain ⟨I, hI⟩ := h
  obtain ⟨J, hJSpec⟩ := g.2
  exact ⟨I ∪ J, hI.mono (by simp), hJSpec.mono Finset.subset_union_right⟩

theorem exists_common_dependence {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} (h : Loc Z) (h' : Loc Z') :
    ∃ I : Finset CoordSlot, DependsOn Z (I : Set CoordSlot) ∧ DependsOn Z' (I : Set CoordSlot) :=
  let ⟨I, hI⟩ := h.pair2 h'
  ⟨I, fun _ _ e => congrArg Prod.fst (hI e), fun _ _ e => congrArg Prod.snd (hI e)⟩

theorem measurable_restrict (I : Finset CoordSlot) : Measurable (restrictTo I) :=
  Measurable.of_eval fun n => measurable_pi_apply n.1

theorem map_restrict_singleton (I : Finset CoordSlot) (x : localConfig I) :
    (pairConsistencyIndicator.map (restrictTo I)).real {x} = 1 / Fintype.card (localConfig I) := by
  have h : pairConsistencyIndicator.map (restrictTo I) = _ := Measure.infinitePi_map_restrict _
  rw [h, measureReal_def, Measure.pi_singleton]
  simp [ENNReal.toReal_prod]

theorem uniform_prob_equiv {X Y : Type} [Fintype X] [Fintype Y] (e : X ≃ Y) (p : Y → Prop) :
    FiniteEntropy.prob (fun x => p (e x)) = FiniteEntropy.prob p := by
  classical
  unfold FiniteEntropy.prob
  rw [Fintype.card_congr e]
  congr 2
  exact Finset.card_equiv e fun x => by simp
end Locality

theorem Loc.rename2 {Z : SampleDomain → Γ} (h : Loc Z) (g : RenamingGroup) : Loc (rename2 g Z) :=
  let ⟨I, hI, hg⟩ := Locality.exists_common_support h g
  ⟨I, Locality.dependsOn_rename hg hI⟩

theorem prob_eq_local {A : SampleDomain → Prop} {I : Finset CoordSlot} (h : DependsOn A (I : Set CoordSlot)) :
    prob A = finiteProb I A := by
  classical
  have e : {ω | A ω} = restrictTo I ⁻¹' (Finset.univ.filter fun x => A (extend2 I x) : Finset (Locality.localConfig I)) := by
    ext ω
    simp [Locality.apply_extend_restrict h]
  rw [prob, e, ← map_measureReal_apply (Locality.measurable_restrict I) MeasurableSet.of_discrete, ← sum_measureReal_singleton]
  simp only [Locality.map_restrict_singleton, Finset.sum_const, nsmul_eq_mul, mul_one_div]
  unfold finiteProb FiniteEntropy.prob
  congr

theorem prob_rename (g : RenamingGroup) {A : SampleDomain → Prop} (h : Loc A) : prob (rename2 g A) = prob A := by
  obtain ⟨I, hI, hg⟩ := Locality.exists_common_support h g
  let f : Locality.localConfig I → Locality.localConfig I := fun x => restrictTo I (g.1.symm (extend2 I x))
  have inj : Function.Injective f := fun x y e => by
    have := hg.2 _ _ e
    rw [g.1.apply_symm_apply, g.1.apply_symm_apply] at this
    exact (Locality.restrict_extend I x).symm.trans (Eq.trans this (Locality.restrict_extend I y))
  rw [prob_eq_local hI, prob_eq_local (Locality.dependsOn_rename hg hI), finiteProb, finiteProb,
    ← Locality.uniform_prob_equiv (Equiv.ofBijective f inj.bijective_of_finite) fun x => A (extend2 I x)]
  exact congrArg FiniteEntropy.prob (funext fun x => (Locality.apply_extend_restrict hI _).symm)

namespace Locality
theorem prob_nonneg (A : SampleDomain → Prop) : 0 ≤ prob A := measureReal_nonneg
theorem prob_le_one2 (A : SampleDomain → Prop) : prob A ≤ 1 := measureReal_le_one
theorem prob_congr {A B : SampleDomain → Prop} (h : ∀ ω, A ω ↔ B ω) : prob A = prob B :=
  congrArg prob (funext fun ω => propext (h ω))
theorem prob_eq_one {A : SampleDomain → Prop} (h : ∀ ω, A ω) : prob A = 1 := by
  rw [prob, Set.eq_univ_of_forall (s := {ω | A ω}) h, probReal_univ]
theorem prob_eq_zero {A : SampleDomain → Prop} (h : ∀ ω, ¬ A ω) : prob A = 0 := by
  rw [prob, Set.eq_empty_of_forall_notMem (s := {ω | A ω}) h, measureReal_empty]

theorem measurableSet_of_loc {A : SampleDomain → Prop} (h : Loc A) : MeasurableSet {ω | A ω} := by
  obtain ⟨I, hI⟩ := h
  have e : {ω | A ω} = restrictTo I ⁻¹' {x | A (extend2 I x)} := by
    ext ω
    simp [apply_extend_restrict hI]
  exact e ▸ measurable_restrict I MeasurableSet.of_discrete

theorem prob_pos_of_mem {A : SampleDomain → Prop} (h : Loc A) {ω : SampleDomain} (hω : A ω) : 0 < prob A := by
  classical
  obtain ⟨I, hI⟩ := h
  rw [prob_eq_local hI, finiteProb, FiniteEntropy.prob]
  refine div_pos (Nat.cast_pos.2 (Finset.card_pos.2 ⟨restrictTo I ω, ?_⟩)) (Nat.cast_pos.2 Fintype.card_pos)
  simpa [apply_extend_restrict hI] using hω

theorem sum_prob_eq_and_eq_prob {Z : SampleDomain → Γ} {A : SampleDomain → Prop} (hDataZ : Loc Z) (hA : Loc A) {s : Finset Γ}
    (hs : ∀ ω, A ω → Z ω ∈ s) : ∑ c ∈ s, prob (fun ω => Z ω = c ∧ A ω) = prob A := by
  have e : {ω | A ω} = ⋃ c ∈ s, {ω | Z ω = c ∧ A ω} := by
    ext ω
    simpa using hs ω
  rw [prob, e, measureReal_biUnion_finset]
  · rfl
  · exact fun c _ c' _ ne => Set.disjoint_left.2 fun ω h h' => ne (h.1.symm.trans h'.1)
  · exact fun c _ => measurableSet_of_loc ((hDataZ.pair2 hA).comp fun x => x.1 = c ∧ x.2)

open Classical in
theorem prob_pred_eq_sum {Z : SampleDomain → Γ} (hDataZ : Loc Z) (P : Γ → Prop) {s : Finset Γ} (hs : ∀ ω, Z ω ∈ s) :
    prob (fun ω => P (Z ω)) = ∑ c ∈ s.filter P, prob fun ω => Z ω = c := by
  rw [← sum_prob_eq_and_eq_prob (A := fun ω => P (Z ω)) hDataZ (hDataZ.comp P) (s := s.filter P) fun ω h => Finset.mem_filter.2 ⟨hs ω, h⟩]
  refine Finset.sum_congr rfl fun c hc => prob_congr fun ω => ⟨And.left, fun e => ⟨e, ?_⟩⟩
  exact (e ▸ (Finset.mem_filter.1 hc).2 : P (Z ω))

theorem exists_finset_range {Z : SampleDomain → Γ} (h : Loc Z) : ∃ s : Finset Γ, ∀ ω, Z ω ∈ s :=
  ⟨h.finite_range2.toFinset, fun ω => by simp⟩

theorem sum_projections_eq_self {Z : SampleDomain → Γ} (hDataZ : Loc Z) {s : Finset Γ} (hs : ∀ ω, Z ω ∈ s) :
    ∑ c ∈ s, prob (fun ω => Z ω = c) = 1 := by
  have h := sum_prob_eq_and_eq_prob (A := fun _ => True) hDataZ (hDataZ.comp fun _ => True) (s := s) fun ω _ => hs ω
  rw [prob_eq_one fun _ => trivial] at h
  simpa using h

theorem prob_uniform_pred [Fintype Γ] {E : SampleDomain → Γ} (h : Uniform2 E) (P : Γ → Prop) : prob (fun ω =>
    P (E ω)) = FiniteEntropy.prob P := by
  rw [prob_pred_eq_sum h.1 P (s := Finset.univ) fun _ => Finset.mem_univ _, FiniteEntropy.prob]
  simp [h.2, div_eq_mul_inv]

theorem prob_and_of_disjoint {A A' : SampleDomain → Prop} {I I' : Finset CoordSlot} (h : DependsOn A (I : Set CoordSlot))
    (h' : DependsOn A' (I' : Set CoordSlot)) (hd : Disjoint I I') : prob (fun ω => A ω ∧ A' ω) = prob A * prob A' := by
  have coords : ProbabilityTheory.iIndepFun (fun n (ω : SampleDomain) => ω n) pairConsistencyIndicator :=
    ProbabilityTheory.iIndepFun_infinitePi (X := fun _ x => x) fun _ => measurable_id
  have ind := (coords.indepFun_finset I I' hd measurable_pi_apply).measure_inter_preimage_eq_mul
    {x | A (extend2 I x)} {x | A' (extend2 I' x)} MeasurableSet.of_discrete MeasurableSet.of_discrete
  have e : (fun (ω : SampleDomain) (n : I) => ω n) ⁻¹' {x | A (extend2 I x)} = {ω | A ω} :=
    Set.ext fun ω => (apply_extend_restrict h ω).to_iff
  have e' : (fun (ω : SampleDomain) (n : I') => ω n) ⁻¹' {x | A' (extend2 I' x)} = {ω | A' ω} :=
    Set.ext fun ω => (apply_extend_restrict h' ω).to_iff
  rw [e, e'] at ind
  exact (congrArg ENNReal.toReal ind).trans ENNReal.toReal_mul
end Locality

end AuxiliaryTheory.PrimeCoordinates
