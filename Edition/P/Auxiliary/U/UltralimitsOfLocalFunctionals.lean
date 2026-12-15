/- Reading edition
Takes ultralimits of functionals valid on exhausting local index and level sets, showing
the limit inherits additivity, monotonicity, box estimates, scaling invariance, an upper
bound and prime defect properties.
-/

module

public import P.Auxiliary.S.SchemeUltralimitsAndPrimeAxioms
import P.Auxiliary.S.SchemeClassesUnderReindexing
import P.Auxiliary.L.LocalPartitionPathClosure

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.FunctionalUltralimits
open SchemeFunctionalExtension

variable {ι ρ κ ρ' κ' : Type} {U : Ultrafilter ι} {I : ι → Finset BinaryIndex} {E : ι → Finset ℝ}

variable (U I E) in
structure ExhaustiveFamily : Prop where
  names : ∀ I₀, ∀ᶠ a in (U : Filter ι), I₀ ⊆ I a
  levels : ∀ E₀ : Finset ℝ, (∀ e ∈ E₀, 0 < e) → ∀ᶠ a in (U : Filter ι), E₀ ⊆ E a
  pos : ∀ a, ∀ e ∈ E a, 0 < e

namespace ExhaustiveFamily
variable (ex : ExhaustiveFamily U I E)
include ex

theorem eventually_local {x : PartitionPath BinaryIndex} (hx : x.ImportedChain) : ∀ᶠ a in (U : Filter ι), Local2 (I a) (E a) x := by
  obtain ⟨I₀, hI⟩ := hx.1
  obtain ⟨E₀, hE⟩ := exists_breakpoint_set hx.1
  filter_upwards [ex.names I₀, ex.levels E₀ hE.1] with a h₁ h₂
  exact ⟨hx, PartitionPathRenaming.adapted_mono hI h₁, hE.mono h₂ (ex.pos a)⟩

theorem valid [DecidableEq ρ] [Finite κ] {s : Scheme2 BinaryIndex ρ κ} (hs : s.IsStandard PartitionPath.ImportedChain) :
    ∀ᶠ a in (U : Filter ι), s.IsStandard (Local2 (I a) (E a)) :=
  (eventually_all.2 fun i => ex.eventually_local (hs.1 i)).mono fun _ h => ⟨h, hs.2⟩

theorem rename {g : Equiv.Perm (Config BinaryIndex)} (hg : IsLocalRenaming g) : ∀ᶠ a in (U : Filter ι), Renaming g (I a) :=
  hg.elim fun I₀ h => (ex.names I₀).mono fun _ => PartitionPathRenaming.renaming_mono h

end ExhaustiveFamily

def admissibleDefect (I : Finset BinaryIndex) (E : Finset ℝ) (f J : Functional BinaryIndex) (ℓ : ℕ) : Prop :=
  LocalPrimeAxioms I E f J ℓ ∧ IsSumAdditive I E f ∧ IsDiagonalNormalized I E f

variable [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] {J : Functional BinaryIndex} {ℓ : ℕ}

namespace admissibleDefect
variable {I : Finset BinaryIndex} {E : Finset ℝ} {f : Functional BinaryIndex} (h : admissibleDefect I E f J ℓ)
    {s : Scheme2 BinaryIndex ρ κ}
  (hs : s.IsStandard (Local2 I E))
include h hs

theorem val_sum_le_log_card {c : ρ → κ} (hc : ∀ j j', s.v j' (c j) = if j' = j then 1 else 0) : ∑ j, s.β (c j) ≤ f s := by
  have hEquivProp : PreservesSchemeData (Scheme2.diagonal2 (fun j => s.x (c j)) fun j => s.β (c j)) s (Equiv.refl ρ) c :=
    ⟨fun j i => (Matrix.one_apply (α := ℤ)).trans (hc i j).symm, fun _ => rfl, fun _ => rfl⟩
  exact (h.2.2 _ _ fun j => hs.1 (c j)).ge.trans (hEquivProp.le h.1.mono (is_standard_diagonal (fun _ => hs.1 _) _) hs)

theorem field_point_ext_of_base_change {t : Scheme2 BinaryIndex ρ' κ'} (ht : t.IsStandard (Local2 I E)) {c :
    ℝ} (e : f (t.sum2 s) = f (s.sum2 s) + c) :
    f t = f s + c := by
  have e₁ : f (t.sum2 s) = f t + f s := h.2.1 t s ht hs
  have e₂ : f (s.sum2 s) = f s + f s := h.2.1 s s hs hs
  linarith

end admissibleDefect

def ultralimitFunctional (U : Ultrafilter ι) (f : ι → Functional BinaryIndex) : Functional BinaryIndex :=
    fun s => exists_ultrafilter_limit U fun a => f a s

variable {f : ι → Functional BinaryIndex} (h : ∀ᶠ a in (U : Filter ι), admissibleDefect (I a) (E a) (f a) J ℓ)
include h

theorem tendsto_ultralimitFunctional {s : Scheme2 BinaryIndex ρ κ} (hs : ∀ᶠ a in (U : Filter ι), s.IsStandard (Local2 (I a) (E a))) :
    Tendsto (fun a => f a s) U (𝓝 (ultralimitFunctional U f s)) := by
  obtain ⟨_, h₀⟩ := hs.exists
  choose c hc using h₀.2
  refine tendsto_ultrafilterLimit_of_bounded U (C := max |∑ j, s.β (c j)| |J s|) ?_
  filter_upwards [h, hs] with a ha hWitness
  exact abs_le_max_abs_abs (ha.val_sum_le_log_card hWitness hc) (ha.1.le s hWitness)

omit [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] in
theorem ultralimit_eq_add_of_eventually {s : Scheme2 BinaryIndex ρ κ} {t : Scheme2 BinaryIndex ρ' κ'} (hs :
    ∀ᶠ a in (U : Filter ι), s.IsStandard (Local2 (I a) (E a)))
    {c : ℝ} (e : ∀ᶠ a in (U : Filter ι), f a t = f a s + c) : ultralimitFunctional U f t = ultralimitFunctional U f s + c :=
  ultrafilterLimit_eq_of_tendsto (((tendsto_ultralimitFunctional h hs).add_const c).congr' (e.mono fun _ => Eq.symm))

theorem ultralimit_mono_of_eventually {s : Scheme2 BinaryIndex ρ κ} {t : Scheme2 BinaryIndex ρ' κ'} (hs :
    ∀ᶠ a in (U : Filter ι), s.IsStandard (Local2 (I a) (E a)))
    (ht : ∀ᶠ a in (U : Filter ι), t.IsStandard (Local2 (I a) (E a))) (e : ∀ᶠ a in (U : Filter ι), f a s ≤ f a t) :
    ultralimitFunctional U f s ≤ ultralimitFunctional U f t :=
  le_of_tendsto_of_tendsto (tendsto_ultralimitFunctional h hs) (tendsto_ultralimitFunctional h ht) e

variable (ex : ExhaustiveFamily U I E)
include ex

theorem ultralimit_boxEstimates : BoxEstimates PartitionPath.ImportedChain (ultralimitFunctional U f) where
  add s s' hs hs' := by
    refine ultrafilterLimit_eq_of_tendsto (((tendsto_ultralimitFunctional h (ex.valid hs)).add
        (tendsto_ultralimitFunctional h (ex.valid hs'))).congr' ?_)
    filter_upwards [h, ex.valid hs, ex.valid hs'] with a ha hWitness hv'
    exact (ha.2.1 s s' hWitness hv').symm
  diag x β hx := by
    refine ultrafilterLimit_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
    filter_upwards [h, ex.valid (is_standard_diagonal hx β)] with a ha hWitness
    exact (ha.2.2 x β hWitness.1).symm
  mono s s' p p' q hs hs' e e' hWitness hq := by
    refine ultralimit_mono_of_eventually h (ex.valid hs') (ex.valid hs) ?_
    filter_upwards [h, ex.valid hs, ex.valid hs'] with a ha h₁ h₂
    exact ha.1.mono s s' p p' q h₁ h₂ e e' hWitness hq
  degree_blockSum_ge s u s' hs hs' hu := by
    refine ultralimit_mono_of_eventually h (ex.valid (is_standard_sum4 hs hs')) (ex.valid hu) ?_
    filter_upwards [h, ex.valid hs, ex.valid hs', ex.valid hu] with a ha h₁ h₂ h₃
    exact ha.1.degree_blockSum_ge s u s' h₁ h₂ h₃
  move s g hs hg := by
    refine (ultralimit_eq_add_of_eventually h (ex.valid hs) ?_).trans (add_zero _)
    filter_upwards [h, ex.valid hs, ex.rename hg] with a ha hWitness reindex2
    exact ha.field_point_ext_of_base_change (t := s.mapPaths (PartitionPath.move g)) hWitness ⟨fun i =>
        local_move (hWitness.1 i) reindex2, hWitness.2⟩
      ((ha.1.move s s g hWitness hWitness reindex2).trans (add_zero _).symm)
  context s I₁ I₂ x' hs on hx' hGenerated hd := by
    refine (ultralimit_eq_add_of_eventually h (ex.valid hs) ?_).trans (add_zero _)
    filter_upwards [h, ex.valid hs, ex.eventually_local hx', ex.names I₁, ex.names I₂] with a ha hWitness loc h₁ h₂
    exact ha.field_point_ext_of_base_change (t := s.mapPaths fun x => x.add x') hWitness ⟨fun i =>
        local_add (hWitness.1 i) loc, hWitness.2⟩
      ((ha.1.context s s I₁ I₂ x' hWitness hWitness on loc hGenerated hd h₁ h₂).trans (add_zero _).symm)
  raise s c hs := by
    refine ultralimit_eq_add_of_eventually h (ex.valid hs) ?_
    filter_upwards [h, ex.valid hs] with a ha hWitness
    exact ha.field_point_ext_of_base_change (t := s.withShifts fun i => s.β i + c) hWitness hWitness (ha.1.raise s s c hWitness hWitness)

theorem ultralimit_scaleColumn_eq [DecidableEq κ] {s : Scheme2 BinaryIndex ρ κ} {i : κ} (hs : s.IsStandard PartitionPath.ImportedChain)
    (hi : (s.scaleColumn i ℓ 1).IsStandard PartitionPath.ImportedChain) : ultralimitFunctional U f (s.scaleColumn i ℓ 1) =
        ultralimitFunctional U f s := by
  refine (ultralimit_eq_add_of_eventually h (ex.valid hs) ?_).trans (add_zero _)
  filter_upwards [h, ex.valid hs, ex.valid hi] with a ha h₁ h₂
  exact (ha.1.prime s i h₁ h₂).trans (add_zero _).symm

theorem ultralimit_le_bound {s : Scheme2 BinaryIndex ρ κ} (hs : s.IsStandard PartitionPath.ImportedChain) :
    ultralimitFunctional U f s ≤ J s := by
  refine le_of_tendsto (tendsto_ultralimitFunctional h (ex.valid hs)) ?_
  filter_upwards [h, ex.valid hs] with a ha hWitness
  exact ha.1.le s hWitness

omit h in
theorem ultralimit_primeDefects {P : ι → Finset ℕ} (primeDivisors : ∀ ℓ : ℕ, ℓ.Prime → ∀ᶠ a in (U : Filter ι), ℓ ∈ P a)
    {Δ : ι → ℕ → Functional BinaryIndex} (scaledGermValuation : ∀ a, ∀ ℓ ∈ P a, admissibleDefect (I a) (E a) (Δ a ℓ) J ℓ)
    (star : ∀ a, HasDefectEntropyBound (I a) (E a) J (P a) (Δ a)) :
    PrimeDefects PartitionPath.ImportedChain J fun ℓ => ultralimitFunctional U fun a => Δ a ℓ :=
  have h : ∀ {ℓ : ℕ}, ℓ.Prime → ∀ᶠ a in (U : Filter ι), admissibleDefect (I a) (E a) (Δ a ℓ) J ℓ :=
    fun hℓ => (primeDivisors _ hℓ).mono fun a => scaledGermValuation a _
  { additionLawsExistIff := fun _ hℓ => ultralimit_boxEstimates (h hℓ) ex
    prime := fun _ hℓ _ _ _ _ _ _ _ _ hs hi => ultralimit_scaleColumn_eq (h hℓ) ex hs hi
    le := fun _ hℓ _ _ _ _ _ _ hs => ultralimit_le_bound (h hℓ) ex hs
    star := fun s hs P₀ hP ε hε => by
      have lim : Tendsto (fun a => ∑ ℓ ∈ P₀, Real.log ℓ * (J s - Δ a ℓ s)) U
          (𝓝 (∑ ℓ ∈ P₀, Real.log ℓ * (J s - ultralimitFunctional U (fun a => Δ a ℓ) s))) :=
        tendsto_finsetSum _ fun ℓ hℓ => ((tendsto_ultralimitFunctional (h (hP ℓ hℓ)) (ex.valid hs)).const_sub _).const_mul _
      have sub : ∀ᶠ a in (U : Filter ι), ∀ ℓ ∈ P₀, ℓ ∈ P a :=
        (eventually_all_finset P₀).2 fun ℓ hℓ => primeDivisors ℓ (hP ℓ hℓ)
      obtain ⟨a, hLt, hWitness, hsub⟩ :=
        ((lim.eventually (lt_mem_nhds (sub_lt_self _ (half_pos hε)))).and ((ex.valid hs).and sub)).exists
      obtain ⟨sh, w, share, hStarBound, hStarProp⟩ := star a s hWitness (ε / 2) (half_pos hε)
      have more : ∑ ℓ ∈ P₀, Real.log ℓ * (J s - Δ a ℓ s) ≤ ∑ ℓ ∈ P a, Real.log ℓ * (J s - Δ a ℓ s) :=
        sum_le_sum_of_subset_of_nonneg hsub fun ℓ hℓ _ =>
          mul_nonneg (Real.log_natCast_nonneg ℓ) (sub_nonneg.2 ((scaledGermValuation a ℓ hℓ).1.le s hWitness))
      exact ⟨sh, w, share, hStarBound, by linarith⟩ }

end AuxiliaryTheory.PlanarValuation.FunctionalUltralimits
