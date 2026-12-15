/- Reading edition
Defines limits of functionals along lifted schemes, proves eventual independence of the
chosen support, and transfers box estimates and prime defect laws to adapted paths.
-/

module

public import P.Auxiliary.L.LimitConstructionInterface
import P.Auxiliary.H.HeightComparisonsAndIdentityAugmentation

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PathLiftLimits
open PartitionPath
set_option linter.unusedSectionVars false

variable {N : Type} [SizedIndex N] [DecidableEq N] {ρ κ ρ' κ' : Type} {I I' : Finset N}

abbrev up (ϱ : ℝ) (I : Finset N) (s : Scheme2 N ρ κ) : Scheme2 N ρ κ := s.mapPaths (lift ϱ I)

theorem up_glue (ϱ : ℝ) (s : Scheme2 N ρ κ) (u : Matrix ρ κ' ℤ) (s' : Scheme2 N ρ' κ') :
    up ϱ I (s.glue2 u s') = (up ϱ I s).glue2 u (up ϱ I s') := by
  simp only [Scheme2.glue2, Scheme2.mapPaths, Scheme2.mk.injEq, true_and, and_true]
  funext i
  cases i <;> rfl

theorem up_pair (ϱ : ℝ) (x x' : PartitionPath N) (ϑ : ℝ) :
    up ϱ I (Scheme2.pair2 x x' ϑ) = Scheme2.pair2 (x.lift ϱ I) (x'.lift ϱ I) ϑ := by
  simp only [Scheme2.pair2, Scheme2.mapPaths, apply_ite (lift ϱ I)]

theorem on_mono {s : Scheme2 N ρ κ} (h : s.On2 I) (le : I ⊆ I') : s.On2 I' := fun i => (h i).mono2 le

theorem on_glue {s : Scheme2 N ρ κ} {s' : Scheme2 N ρ' κ'} (h : s.On2 I) (h' : s'.On2 I) (u : Matrix ρ κ' ℤ) :
    (s.glue2 u s').On2 I := by
  rintro (i | i)
  exacts [h i, h' i]

theorem on_pair {x x' : PartitionPath N} (h : x.Adapted2 I) (h' : x'.Adapted2 I) (ϑ : ℝ) : (Scheme2.pair2 x x' ϑ).On2 I := by
  rintro (_ | _)
  exacts [h, h']

theorem isStandard_pair {Q : PartitionPath N → Prop} {x x' : PartitionPath N} (h : Q x) (h' : Q x') (ϑ : ℝ) :
    (Scheme2.pair2 x x' ϑ).IsStandard Q := Scheme2.admissible_weighted_pair h h' 0 ϑ

variable [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ']
  {s : Scheme2 N ρ κ} {s' : Scheme2 N ρ' κ'}

theorem exists_on (hs : s.IsStandard IsAdapted2) : ∃ I, s.On2 I := exists_common_support s.x hs.1

theorem exists_common_scheme_support (hs : s.IsStandard IsAdapted2) (hs' : s'.IsStandard IsAdapted2) : ∃ I, s.On2 I ∧ s'.On2 I :=
  let ⟨I, h⟩ := exists_on hs
  let ⟨I', h'⟩ := exists_on hs'
  ⟨I ∪ I', on_mono h Finset.subset_union_left, on_mono h' Finset.subset_union_right⟩

theorem eventually_standard_up (hs : s.IsStandard IsAdapted2) (on : s.On2 I) : ∀ᶠ ϱ : ℝ in atTop,
    (up ϱ I s).IsStandard PartitionPath.ImportedChain :=
  (eventually_all.2 fun i => (on i).eventually_admissible_lift).mono fun _ h => ⟨h, hs.2⟩

variable {f f' : Functional N}

theorem eventually_up_add_disjoint_eq (hf : BoxEstimates PartitionPath.ImportedChain f) (hs : s.IsStandard IsAdapted2)
    (on : s.On2 I) {x' : PartitionPath N} (hOnOther : x'.Adapted2 I')
    (hd : Disjoint I I') :
    ∀ᶠ ϱ : ℝ in atTop, f (up ϱ (I ∪ I') (s.mapPaths fun x => x.add x')) = f (up ϱ I s) := by
  filter_upwards [eventually_standard_up hs on, hOnOther.eventually_admissible_lift, eventually_ge_atTop 0] with ϱ valid chain hGammaLe10
  rw [← hf.context _ I I' _ valid (fun i => (on i).lift hGammaLe10) chain (hOnOther.lift hGammaLe10) hd]
  simp only [Scheme2.mapPaths, fun i => lift_add_of_disjoint (on i) hOnOther hd hGammaLe10]

theorem eventually_up_eq_of_on (hf : BoxEstimates PartitionPath.ImportedChain f) (hs : s.IsStandard IsAdapted2)
    (on : s.On2 I) (hOnOther : s.On2 I') :
    ∀ᶠ ϱ : ℝ in atTop, f (up ϱ I s) = f (up ϱ I' s) := by
  have hEventuallyUnionEq : ∀ {A B : Finset N}, s.On2 A → ∀ᶠ ϱ : ℝ in atTop, f (up ϱ (A ∪ B) s) = f (up ϱ A s) := fun {A B} h => by
    simpa only [add_zero2, Finset.union_sdiff_self_eq_union] using!
      eventually_up_add_disjoint_eq hf hs h (supported_zero (I := B \ A)) Finset.disjoint_sdiff
  filter_upwards [hEventuallyUnionEq (B := I') on, hEventuallyUnionEq (B := I) hOnOther] with ϱ e e'
  rw [← e, ← e', Finset.union_comm]

structure IsLiftLimit (l : Filter ℝ) (f f' : Functional N) : Prop where
  tendsto : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s : Scheme2 N ρ κ} {I : Finset N},
    s.IsStandard IsAdapted2 → s.On2 I → Tendsto (fun ϱ => f (up ϱ I s)) l (𝓝 (f' s))

def liftLimit (l : Filter ℝ) (f : Functional N) : Functional N :=
  fun s => limUnder l fun ϱ => f (up ϱ (Classical.epsilon s.On2) s)

variable {l : Filter ℝ}

theorem isLiftLimit_of_exists_tendsto (hl : l ≤ atTop) (hf : BoxEstimates PartitionPath.ImportedChain f)
    (conv : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s : Scheme2 N ρ κ} {I : Finset N},
      s.IsStandard IsAdapted2 → s.On2 I → ∃ a, Tendsto (fun ϱ => f (up ϱ I s)) l (𝓝 a)) : IsLiftLimit l f (liftLimit l f) where
  tendsto hs on :=
    have hGenSpec := Classical.epsilon_spec (exists_on hs)
    (tendsto_nhds_limUnder (conv hs hGenSpec)).congr' (hl (eventually_up_eq_of_on hf hs hGenSpec on))

namespace IsLiftLimit
variable [l.NeBot] (lim : IsLiftLimit l f f') (hl : l ≤ atTop)
include lim hl

theorem eq (hs : s.IsStandard IsAdapted2) (hs' : s'.IsStandard IsAdapted2) (on : s.On2 I) (hOnOther : s'.On2 I')
    (h : ∀ᶠ ϱ : ℝ in atTop, f (up ϱ I s) = f (up ϱ I' s')) : f' s = f' s' :=
  tendsto_nhds_unique ((lim.tendsto hs on).congr' (hl h)) (lim.tendsto hs' hOnOther)

theorem le (hs : s.IsStandard IsAdapted2) (hs' : s'.IsStandard IsAdapted2) (on : s.On2 I) (hOnOther : s'.On2 I')
    (h : ∀ᶠ ϱ : ℝ in atTop, f (up ϱ I s) ≤ f (up ϱ I' s')) : f' s ≤ f' s' :=
  le_of_tendsto_of_tendsto (lim.tendsto hs on) (lim.tendsto hs' hOnOther) (hl h)

theorem move (hf : BoxEstimates PartitionPath.ImportedChain f) (s : Scheme2 N ρ κ) (g : Equiv.Perm (Config N))
    (hs : s.IsStandard IsAdapted2)
    (hg : IsLocalRenaming g) : f' (s.mapPaths (PartitionPath.move g)) = f' s := by
  obtain ⟨A, hAG⟩ := hg
  obtain ⟨B, on⟩ := exists_on hs
  replace hAG := hAG.mono (Finset.subset_union_left (s₂ := B))
  replace on := on_mono on (Finset.subset_union_right (s₁ := A))
  refine lim.eq hl ⟨fun i => (hs.1 i).move ⟨_, hAG⟩, hs.2⟩ hs
    (fun i => (on i).move hAG.move_coordinate_relations.1 hAG.move_coordinate_relations.2) on
        ((eventually_standard_up hs on).mono fun ϱ valid => ?_)
  rw [← hf.move _ g valid ⟨_, hAG⟩]
  simp only [Scheme2.mapPaths, move_lift hAG]

theorem additionLawsExistIff (hf : BoxEstimates PartitionPath.ImportedChain f) : BoxEstimates IsAdapted2 f' where
  add s s' hs hs' := by
    obtain ⟨I, on, hOnOther⟩ := exists_common_scheme_support hs hs'
    refine tendsto_nhds_unique ((lim.tendsto (hs.sum2 hs') (on_glue on hOnOther 0)).congr' (hl ?_))
      ((lim.tendsto hs on).add (lim.tendsto hs' hOnOther))
    filter_upwards [eventually_standard_up hs on, eventually_standard_up hs' hOnOther] with ϱ valid valid'
    rw [Scheme2.sum2, up_glue]
    exact hf.add _ _ valid valid'
  diag x β hx := by
    have hs := Scheme2.isStandard_diagonal hx β
    obtain ⟨I, on⟩ := exists_on hs
    exact tendsto_nhds_unique ((lim.tendsto hs on).congr'
      (hl ((eventually_standard_up hs on).mono fun ϱ valid => hf.diag _ β valid.1))) tendsto_const_nhds
  mono s s' p p' q hs hs' e e' hWitness hq := by
    obtain ⟨I, on, hOnOther⟩ := exists_common_scheme_support hs hs'
    refine lim.le hl hs' hs hOnOther on ?_
    filter_upwards [eventually_standard_up hs on, eventually_standard_up hs' hOnOther] with ϱ valid valid'
    exact hf.mono _ _ p p' q valid valid' e e' hWitness fun i i' hi => ⟨congrArg (lift ϱ I) (hq i i' hi).1, (hq i i' hi).2⟩
  degree_blockSum_ge s u s' hs hs' hb := by
    obtain ⟨I, on, hOnOther⟩ := exists_common_scheme_support hs hs'
    refine lim.le hl (hs.sum2 hs') hb (on_glue on hOnOther 0) (on_glue on hOnOther u) ?_
    filter_upwards [eventually_standard_up hs on, eventually_standard_up hs' hOnOther, eventually_standard_up hb (on_glue on hOnOther u)]
      with ϱ valid valid' block
    rw [up_glue] at block
    rw [Scheme2.sum2, up_glue, up_glue]
    exact hf.degree_blockSum_ge _ u _ valid valid' block
  move s g hs hg := lim.move hl hf s g hs hg
  context s I I' x' hs on _ hOnOther hd :=
    lim.eq hl ⟨fun i => ⟨_, (on i).add hOnOther hd⟩, hs.2⟩ hs (fun i => (on i).add hOnOther hd) on
      (eventually_up_add_disjoint_eq hf hs on hOnOther hd)
  raise s c hs := by
    obtain ⟨I, on⟩ := exists_on hs
    exact tendsto_nhds_unique ((lim.tendsto (s := s.withShifts fun i => s.β i + c) hs on).congr'
      (hl ((eventually_standard_up hs on).mono fun ϱ valid => hf.raise _ c valid))) ((lim.tendsto hs on).add_const _)

theorem scaleColumn [DecidableEq κ] {i : κ} {q : ℤ} {c : ℝ}
    (hf : ∀ s : Scheme2 N ρ κ, s.IsStandard PartitionPath.ImportedChain →
        (s.scaleColumn i q c).IsStandard PartitionPath.ImportedChain → f (s.scaleColumn i q c) = f s)
    (hs : s.IsStandard IsAdapted2) (hs' : (s.scaleColumn i q c).IsStandard IsAdapted2) : f' (s.scaleColumn i q c) = f' s :=
  let ⟨_, on⟩ := exists_on hs
  lim.eq hl hs' hs on on ((eventually_standard_up hs on).mono fun _ valid => hf _ valid ⟨valid.1, hs'.2⟩)

theorem transfer_prime_family_laws {Δ Δ' : ℕ → Functional N} (h : PrimeDefects PartitionPath.ImportedChain f Δ)
    (hPrimeComparison3 : ∀ ℓ : ℕ, ℓ.Prime → IsLiftLimit l (Δ ℓ) (Δ' ℓ)) : PrimeDefects IsAdapted2 f' Δ' where
  additionLawsExistIff ℓ hℓ := (hPrimeComparison3 ℓ hℓ).additionLawsExistIff hl (h.additionLawsExistIff ℓ hℓ)
  prime ℓ hℓ _ _ _ _ _ _ _ i := (hPrimeComparison3 ℓ hℓ).scaleColumn hl fun s => h.prime ℓ hℓ s i
  le ℓ hℓ _ _ _ _ _ _ hs :=
    let ⟨_, on⟩ := exists_on hs
    le_of_tendsto_of_tendsto ((hPrimeComparison3 ℓ hℓ).tendsto hs on) (lim.tendsto hs on)
      (hl ((eventually_standard_up hs on).mono fun _ valid => h.le ℓ hℓ _ valid))
  star s hs P hP ε hε := by
    obtain ⟨I, on⟩ := exists_on hs
    obtain ⟨sh, w, share, hShare, hShareAux⟩ := exists_support_of_tendsto l s.v s.β
      (fun ϱ β => f (up ϱ I (s.withShifts β))) (fun β => f' (s.withShifts β))
      (fun ϱ => ∑ ℓ ∈ P, Real.log ℓ * (f (up ϱ I s) - Δ ℓ (up ϱ I s)))
      (∑ ℓ ∈ P, Real.log ℓ * (f' s - Δ' ℓ s)) (fun β => lim.tendsto (s := s.withShifts β) hs on)
      (tendsto_finsetSum _ fun ℓ hℓ => ((lim.tendsto hs on).sub ((hPrimeComparison3 ℓ (hP ℓ hℓ)).tendsto hs on)).const_mul _)
      (hl ((eventually_standard_up hs on).mono fun _ valid => h.star _ valid P hP))
    exact ⟨sh, w, share, hShare, hShareAux.trans (le_add_of_nonneg_right hε.le)⟩
end IsLiftLimit

end AuxiliaryTheory.PathLiftLimits
