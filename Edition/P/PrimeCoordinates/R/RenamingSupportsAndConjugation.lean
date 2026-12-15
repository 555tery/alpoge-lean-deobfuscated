/- Reading edition
Characterizes renamings by coordinate agreement, establishes how they interact with
dependent observables, and tracks their supports under conjugation by coordinate swaps.
-/

module

public import P.AdditionalResults.S.SevenModuleAggregateImport

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.RenamingInvariance

variable {Γ Δ : Type}

theorem agree_on_iff {I : Finset CoordSlot} {ω ω' : SampleDomain} : agreeOn I ω ω' ↔ ∀ n ∈ I, ω n = ω' n :=
  ⟨fun h n hn => congrFun h ⟨n, hn⟩, fun h => funext fun n => h n.1 n.2⟩

theorem agree_off_iff {I : Finset CoordSlot} {ω ω' : SampleDomain} : agreeOff I ω ω' ↔ ∀ n ∉ I, ω n = ω' n :=
  ⟨fun h n hn => congrFun h ⟨n, hn⟩, fun h => funext fun n => h n.1 n.2⟩

theorem renaming_iff_coord_agreement {g : Equiv.Perm SampleDomain} {I : Finset CoordSlot} : Renaming g I ↔
    (∀ ω, ∀ n ∉ I, g ω n = ω n) ∧ ∀ ω ω', (∀ n ∈ I, ω n = ω' n) → ∀ n ∈ I, g ω n = g ω' n := by
  simp only [Renaming, agree_on_iff, agree_off_iff]

theorem rename_mul (g h : RenamingGroup) (Z : SampleDomain → Γ) : rename2 (g * h) Z = rename2 g (rename2 h Z) := rfl

theorem rename_one (Z : SampleDomain → Γ) : rename2 1 Z = Z := rfl

theorem rename_inv_rename (g : RenamingGroup) (Z : SampleDomain → Γ) : rename2 g⁻¹ (rename2 g Z) = Z := by
  rw [← rename_mul, inv_mul_cancel, rename_one]

theorem rename_pair (g : RenamingGroup) (Z : SampleDomain → Γ) (Z' : SampleDomain → Δ) : rename2 g (pair2 Z Z') =
    pair2 (rename2 g Z) (rename2 g Z') := rfl

theorem rename_eq_of_determinedBy {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} (hDataZ : determinedBy Z Z')
    {g : RenamingGroup} (hg : rename2 g Z' = Z') :
    rename2 g Z = Z := funext fun ω => hDataZ _ _ (congrFun hg ω)

theorem pair_index_mutual_dependence {Z : SampleDomain → Γ} {I : Finset CoordSlot} (hDataZ : DependsOn Z (I :
    Set CoordSlot)) : determinedBy Z (restrictTo I) :=
  fun _ _ h => hDataZ fun n hn => congrFun h ⟨n, hn⟩

theorem restrict_dependsOn (I : Finset CoordSlot) : DependsOn (restrictTo I) (I : Set CoordSlot) :=
  fun _ _ h => funext fun n => h n.1 n.2

theorem dependsOn_of_determinedBy {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} (hDataZ : determinedBy Z Z')
    {I : Set CoordSlot} (h : DependsOn Z' I) :
    DependsOn Z I := fun _ _ e => hDataZ _ _ (h e)

theorem pair_dependsOn_support {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} {I I' : Finset CoordSlot} (h :
    DependsOn Z (I : Set CoordSlot))
    (h' : DependsOn Z' (I' : Set CoordSlot)) : DependsOn (pair2 Z Z') ((I ∪ I' : Finset CoordSlot) : Set CoordSlot) :=
  fun _ _ e => Prod.ext (h fun n hn => e n (by simp [Finset.mem_coe.1 hn]))
    (h' fun n hn => e n (by simp [Finset.mem_coe.1 hn]))

theorem disjoint_renamings_commute {g h : RenamingGroup} {I I' : Finset CoordSlot} (hg : Renaming g.1 I) (hh : Renaming h.1 I')
    (hd : Disjoint I I') : g * h = h * g := by
  obtain ⟨g₁, g₂⟩ := renaming_iff_coord_agreement.1 hg
  obtain ⟨h₁, h₂⟩ := renaming_iff_coord_agreement.1 hh
  refine Subtype.ext (Equiv.ext fun ω => funext fun n => ?_)
  change g.1 (h.1 ω) n = h.1 (g.1 ω) n
  by_cases hn : n ∈ I
  · rw [h₁ _ n (Finset.disjoint_left.1 hd hn)]
    exact g₂ _ _ (fun m hm => h₁ _ m (Finset.disjoint_left.1 hd hm)) n hn
  · rw [g₁ _ n hn]
    by_cases hn' : n ∈ I'
    · exact (h₂ _ _ (fun m hm => g₁ _ m (Finset.disjoint_right.1 hd hm)) n hn').symm
    · rw [h₁ _ n hn', h₁ _ n hn', g₁ _ n hn]

def FixesAndPreserves (Y Y' : CoordIndex CoordSlot) (g : RenamingGroup) : Prop :=
  (∀ ω, Y (g.1 ω) ω) ∧ ∀ ω ω', Y' ω ω' → Y' (g.1 ω) (g.1 ω')

theorem fixesAndPreserves_iff_disjoint {I : Finset CoordSlot} {g : RenamingGroup} :
    FixesAndPreserves (agreeOn I) (agreeOff I) g ↔ ∃ I', Renaming g.1 I' ∧ Disjoint I I' := by
  simp only [FixesAndPreserves, agree_on_iff, agree_off_iff]
  constructor
  · rintro ⟨k₁, k₂⟩
    obtain ⟨J, hIndexJ⟩ := g.2
    obtain ⟨g₁, g₂⟩ := renaming_iff_coord_agreement.1 hIndexJ
    refine ⟨J \ I, renaming_iff_coord_agreement.2 ⟨fun ω n hn => ?_, fun ω ω' e n hn => ?_⟩, Finset.disjoint_sdiff⟩
    · by_cases hI : n ∈ I
      · exact k₁ ω n hI
      · exact g₁ ω n fun hJ' => hn (Finset.mem_sdiff.2 ⟨hJ', hI⟩)
    · obtain ⟨hNMem, hnI⟩ := Finset.mem_sdiff.1 hn
      let ω₁ : SampleDomain := fun m => if m ∈ I then ω' m else ω m
      have e₁ : g.1 ω n = g.1 ω₁ n := k₂ ω ω₁ (fun m hm => by simp [ω₁, hm]) n hnI
      have e₂ : g.1 ω₁ n = g.1 ω' n := g₂ ω₁ ω' (fun m hm => by
        by_cases hI : m ∈ I
        · simp [ω₁, hI]
        · simpa [ω₁, hI] using e m (Finset.mem_sdiff.2 ⟨hm, hI⟩)) n hNMem
      exact e₁.trans e₂
  · rintro ⟨I', hI', hd⟩
    obtain ⟨g₁, g₂⟩ := renaming_iff_coord_agreement.1 hI'
    refine ⟨fun ω n hn => g₁ ω n (Finset.disjoint_left.1 hd hn), fun ω ω' e n hn => ?_⟩
    by_cases hn' : n ∈ I'
    · exact g₂ ω ω' (fun m hm => e m (Finset.disjoint_right.1 hd hm)) n hn'
    · rw [g₁ ω n hn', g₁ ω' n hn', e n hn]

theorem fixesAndPreserves_move_iff_conj {Y Y' : CoordIndex CoordSlot} (k g : RenamingGroup) :
    FixesAndPreserves (Y.move k.1) (Y'.move k.1) g ↔ FixesAndPreserves Y Y' (k⁻¹ * g * k) := by
  constructor
  · rintro ⟨k₁, k₂⟩
    refine ⟨fun ω => ?_, fun ω ω' e => k₂ (k.1 ω) (k.1 ω') ?_⟩
    · have : Y (k.1.symm (g.1 (k.1 ω))) (k.1.symm (k.1 ω)) := k₁ (k.1 ω)
      rwa [Equiv.symm_apply_apply] at this
    · change Y' (k.1.symm (k.1 ω)) (k.1.symm (k.1 ω'))
      rwa [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  · rintro ⟨k₁, k₂⟩
    refine ⟨fun ω => ?_, fun ω ω' e => ?_⟩
    · have : Y (k.1.symm (g.1 (k.1 (k.1.symm ω)))) (k.1.symm ω) := k₁ (k.1.symm ω)
      rwa [Equiv.apply_symm_apply] at this
    · have : Y' (k.1.symm (g.1 (k.1 (k.1.symm ω)))) (k.1.symm (g.1 (k.1 (k.1.symm ω')))) := k₂ _ _ e
      rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this

theorem renaming_conj_of_move_agreement {σ g : RenamingGroup} {τ : ℕ → Equiv.Perm ℕ} (hσ : σ.1 =
    permuteSample τ) {I' I'' : Finset CoordSlot}
    (hI : ∀ n, n ∈ I'' ↔ permuteIndex τ n ∈ I') (hg : Renaming g.1 I') : Renaming (σ⁻¹ * g * σ).1 I'' := by
  obtain ⟨g₁, g₂⟩ := renaming_iff_coord_agreement.1 hg
  have val : ∀ ω n, (σ⁻¹ * g * σ).1 ω n = g.1 (permuteSample τ ω) (permuteIndex τ n) := fun ω n => by
    change σ.1.symm (g.1 (σ.1 ω)) n = _
    rw [hσ]; rfl
  refine renaming_iff_coord_agreement.2 ⟨fun ω n hn => ?_, fun ω ω' e n hn => ?_⟩
  · rw [val, g₁ _ _ (mt (hI n).2 hn)]
    exact congrFun ((permuteSample τ).symm_apply_apply ω) n
  · rw [val, val]
    refine g₂ _ _ (fun m hm => e (m.1, (τ m.1).symm m.2) ((hI _).2 ?_)) _ ((hI n).1 hn)
    have back : permuteIndex τ (m.1, (τ m.1).symm m.2) = m := Prod.ext rfl ((τ m.1).apply_symm_apply m.2)
    exact back.symm ▸ hm

theorem exists_conj_support_of_swap {σ g : RenamingGroup} {J J' : Finset CoordSlot} (hσ : isInvolutiveSwap σ J J')
    {I' : Finset CoordSlot} (hg : Renaming g.1 I') :
    ∃ I'', Renaming (σ⁻¹ * g * σ).1 I'' ∧ (Disjoint I' J' → Disjoint I'' J) ∧
      ∀ A, Disjoint A (J ∪ J') → Disjoint A I' → Disjoint A I'' := by
  obtain ⟨τ, hτ, inv, im, out⟩ := hσ
  have mem : ∀ n, n ∈ I'.image (permuteIndex τ) ↔ permuteIndex τ n ∈ I' := fun n => by
    rw [Finset.mem_image]
    exact ⟨fun ⟨m, hm, e⟩ => by rwa [← e, inv], fun h => ⟨_, h, inv n⟩⟩
  refine ⟨_, renaming_conj_of_move_agreement hτ mem hg, fun hd => ?_, fun A hA hd => ?_⟩
  · refine Finset.disjoint_left.2 fun n hn hIndexJ => Finset.disjoint_left.1 hd ((mem n).1 hn) ?_
    exact im ▸ Finset.mem_image_of_mem _ hIndexJ
  · refine Finset.disjoint_left.2 fun n hn hn' => Finset.disjoint_left.1 hd hn ?_
    have hIndexJ := Finset.notMem_union.1 (Finset.disjoint_left.1 hA hn)
    exact out n hIndexJ.1 hIndexJ.2 ▸ (mem n).1 hn'

end AuxiliaryTheory.PrimeCoordinates.RenamingInvariance
