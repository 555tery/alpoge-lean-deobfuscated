/- Reading edition
Defines recursive coordinate generators and depth-ordered constraint families, then proves
elimination of unused maximal generators and closure properties of derivable constraints.
-/

module

public import P.Auxiliary.F.FiniteSupportSubmoduleSubstitutions

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.SubmoduleOrderRealization
open SubmoduleModel Function Set
universe u
set_option linter.unusedSectionVars false

variable {R : Type} [CommRing R]

inductive CoordIndex (M : SubmoduleModel.{u} R) : Type u
  | output (n m : ℕ) (T : M.Sub (Fin n ⊕ Fin m)) (x : Fin n → CoordIndex M) (j : Fin m) : CoordIndex M

structure CoordinateGenerator (M : SubmoduleModel.{u} R) : Type u where
  n : ℕ
  m : ℕ
  T : M.Sub (Fin n ⊕ Fin m)
  x : Fin n → CoordIndex M

variable {M : SubmoduleModel.{u} R}

def CoordIndex.depth : CoordIndex M → ℕ
  | .output _ _ _ x _ => (Finset.univ.sup fun i => (x i).depth) + 1

def CoordIndex.generator2 : CoordIndex M → CoordinateGenerator M
  | .output n m T x _ => ⟨n, m, T, x⟩

namespace CoordinateGenerator
variable (g : CoordinateGenerator M)

def output (j : Fin g.m) : CoordIndex M := .output g.n g.m g.T g.x j

def depth : ℕ := Finset.univ.sup fun i => (g.x i).depth

def tripleForm : Submodule R (CoordIndex M → M.W) := pull (Sum.elim g.x g.output) g.T

def pre : Submodule R (CoordIndex M → M.W) := pull g.x (g.T.map (selectionMatrix R Sum.inl))

@[simp] theorem generator_output (j : Fin g.m) : (g.output j).generator2 = g := rfl

theorem output_injective : Injective g.output := fun _ _ h => by simpa [output] using h

theorem input_generator_depth_lt (i : Fin g.n) : (g.x i).generator2.depth < g.depth := by
  have h : (g.x i).depth = (g.x i).generator2.depth + 1 := by cases g.x i; rfl
  exact Nat.lt_of_add_one_le (h ▸ Finset.le_sup (f := fun i => (g.x i).depth) (Finset.mem_univ i))

def outsideOutputs : Set (CoordIndex M) := {a | a.generator2 ≠ g}

variable {g} {h : CoordinateGenerator M}

theorem range_inputs_subset_outside (hd : h.depth ≤ g.depth) : range h.x ⊆ g.outsideOutputs := by
  rintro _ ⟨i, rfl⟩ e
  exact absurd (e ▸ h.input_generator_depth_lt i) (not_lt.2 hd)

theorem constraint_on_outside (hd : h.depth ≤ g.depth) (hNonzero : h ≠ g) : On2 M g.outsideOutputs h.tripleForm :=
  on_pull (by rw [Sum.range_eq]; exact union_subset (range_inputs_subset_outside hd) (range_subset_iff.2 fun _ => hNonzero)) _

end CoordinateGenerator

variable (c : M.CompatibleOrder)

def conj (G : Finset (CoordinateGenerator M)) : Submodule R (CoordIndex M → M.W) := G.inf CoordinateGenerator.tripleForm

theorem conj_antitone {G H : Finset (CoordinateGenerator M)} (h : G ⊆ H) : conj H ≤ conj G := Finset.inf_mono h

def Good (G : Finset (CoordinateGenerator M)) : Prop := ∀ g ∈ G, Le c (conj (G.filter fun h => h.depth < g.depth)) g.pre

variable {c} {G H : Finset (CoordinateGenerator M)} {A B : Submodule R (CoordIndex M → M.W)}

theorem Good.union2 [DecidableEq (CoordinateGenerator M)] (hG : Good c G) (hH : Good c H) : Good c (G ∪ H) := by
  intro g hg
  rcases Finset.mem_union.1 hg with h | h
  · exact (hG g h).mono_left2 (conj_antitone (Finset.filter_subset_filter _ Finset.subset_union_left))
  · exact (hH g h).mono_left2 (conj_antitone (Finset.filter_subset_filter _ Finset.subset_union_right))

theorem Good.insert2 [DecidableEq (CoordinateGenerator M)] (hG : Good c G) {g : CoordinateGenerator M}
    (hg : Le c (conj (G.filter fun h => h.depth < g.depth)) g.pre) : Good c (insert g G) := by
  intro h hh
  refine Le.mono_left2 ?_ (conj_antitone (Finset.filter_subset_filter _ (Finset.subset_insert g G)))
  rcases Finset.mem_insert.1 hh with rfl | hh
  · exact hg
  · exact hG h hh

theorem Good.of_depth_closed_subset (hG : Good c G) (hHG : H ⊆ G) (hd : ∀ g ∈ G, g ∉ H → ∀ h ∈ H, h.depth ≤ g.depth) : Good c H := by
  refine fun h hh => (hG h (hHG hh)).mono_left2 (conj_antitone fun g hg => ?_)
  obtain ⟨hg, hlt⟩ := Finset.mem_filter.1 hg
  exact Finset.mem_filter.2 ⟨by_contra fun hn => absurd hlt (not_lt.2 (hd g hg hn h hh)), hlt⟩

theorem Good.erase_maximal [DecidableEq (CoordinateGenerator M)] (hG : Good c G) {g : CoordinateGenerator M} (hg : g ∈ G)
    (hd : ∀ h ∈ G, h.depth ≤ g.depth) (hA : On2 M g.outsideOutputs A) (h : Le c (conj G) A) : Le c (conj (G.erase g)) A := by
  have hC : On2 M g.outsideOutputs (conj (G.erase g)) := on_finset_inf _ fun h hh =>
    CoordinateGenerator.constraint_on_outside (hd h (Finset.mem_of_mem_erase hh)) (Finset.ne_of_mem_erase hh)
  have e : conj G = conj (G.erase g) ⊓ g.tripleForm := by
    rw [inf_comm, conj, conj, ← Finset.inf_insert, Finset.insert_erase hg]
  have hpre : Le c (conj (G.erase g)) g.pre := (hG g hg).mono_left2 <| conj_antitone fun h hh => by
    obtain ⟨hh, hlt⟩ := Finset.mem_filter.1 hh
    exact Finset.mem_erase.2 ⟨fun e => absurd (e ▸ hlt) (lt_irrefl _), hh⟩
  have key := Le.elim hC hA (CoordinateGenerator.range_inputs_subset_outside le_rfl) g.output_injective (fun j h => h rfl) (e ▸ h)
  exact (hC.le_refl2.inf2 hpre).trans key

theorem Good.eliminate_unused (hG : Good c G) (hHG : H ⊆ G) (hd : ∀ g ∈ G, g ∉ H → ∀ h ∈ H, h.depth ≤ g.depth)
    (hA : ∀ g ∈ G, g ∉ H → On2 M g.outsideOutputs A) (h : Le c (conj G) A) : Le c (conj H) A := by
  classical
  induction G using Finset.strongInduction with
  | H G ih =>
    rcases (G \ H).eq_empty_or_nonempty with e | hNonzero
    · exact h.mono_left2 (conj_antitone (Finset.sdiff_eq_empty_iff_subset.1 e))
    · obtain ⟨g, hg, hmax⟩ := (G \ H).exists_max_image CoordinateGenerator.depth hNonzero
      obtain ⟨hg, hgNotMem⟩ := Finset.mem_sdiff.1 hg
      have hDepthLe : ∀ k ∈ G, k.depth ≤ g.depth := fun k hk => by
        by_cases hKLeH : k ∈ H
        · exact hd g hg hgNotMem k hKLeH
        · exact hmax k (Finset.mem_sdiff.2 ⟨hk, hKLeH⟩)
      have hsub := Finset.erase_subset g G
      have hErase : Good c (G.erase g) := hG.of_depth_closed_subset hsub fun k hk hn l hl => by
        obtain rfl : k = g := by_contra fun hNonzero => hn (Finset.mem_erase.2 ⟨hNonzero, hk⟩)
        exact hDepthLe l (hsub hl)
      exact ih _ (Finset.erase_ssubset hg) hErase (Finset.subset_erase.2 ⟨hHG, hgNotMem⟩)
        (fun k hk => hd k (hsub hk)) (fun k hk => hA k (hsub hk)) (hG.erase_maximal hg hDepthLe (hA g hg hgNotMem) h)

def IsGradeExposed (c : M.CompatibleOrder) (A : Submodule R (CoordIndex M → M.W)) : Prop := ∃ G, Good c G ∧ Le c (conj G) A

theorem derivable_top : IsGradeExposed c ⊤ := ⟨∅, fun _ h => absurd h (Finset.notMem_empty _), le_top2⟩

theorem IsGradeExposed.of_le3 (h : IsGradeExposed c A) (hAB : Le c A B) : IsGradeExposed c B :=
  let ⟨G, hG, h⟩ := h
  ⟨G, hG, h.trans hAB⟩

theorem IsGradeExposed.mono (h : IsGradeExposed c A) (hAB : A ≤ B) : IsGradeExposed c B :=
  let ⟨G, hG, h⟩ := h
  ⟨G, hG, h.mono_right2 hAB⟩

theorem IsGradeExposed.inf2 (hA : IsGradeExposed c A) (hB : IsGradeExposed c B) : IsGradeExposed c (A ⊓ B) := by
  classical
  obtain ⟨G, hG, hA⟩ := hA
  obtain ⟨H, hH, hB⟩ := hB
  exact ⟨G ∪ H, hG.union2 hH, (hA.mono_left2 (conj_antitone Finset.subset_union_left)).inf2
    (hB.mono_left2 (conj_antitone Finset.subset_union_right))⟩

theorem conj_le_constraint {g : CoordinateGenerator M} (hg : g ∈ G) : Le c (conj G) g.tripleForm :=
  (on_pull (subset_univ _) g.T).le_refl2.mono_left2 (Finset.inf_le hg)

theorem IsGradeExposed.tripleForm {g : CoordinateGenerator M} (h : IsGradeExposed c g.pre) : IsGradeExposed c g.tripleForm := by
  classical
  obtain ⟨G, hG, h⟩ := h
  refine ⟨insert g G, hG.insert2 (hG.eliminate_unused (Finset.filter_subset _ _) ?_ ?_ h),
    conj_le_constraint (Finset.mem_insert_self g G)⟩
  · intro k hk hn l hl
    have hNotLt : ¬k.depth < g.depth := fun hlt => hn (Finset.mem_filter.2 ⟨hk, hlt⟩)
    exact (Finset.mem_filter.1 hl).2.le.trans (not_lt.1 hNotLt)
  · intro k hk hn
    exact on_pull (CoordinateGenerator.range_inputs_subset_outside (not_lt.1 fun hlt => hn (Finset.mem_filter.2 ⟨hk, hlt⟩))) _

theorem IsGradeExposed.le_tripleForm_of_degree_zero {g : CoordinateGenerator M} (hg : g.n = 0) (hA :
    On2 M (range g.output) A) (h : IsGradeExposed c A) : Le c g.tripleForm A := by
  classical
  have : IsEmpty (Fin g.n) := hg ▸ Fin.isEmpty'
  have hd : g.depth = 0 := by simp [CoordinateGenerator.depth]
  have hpre : g.pre = ⊤ := top_unique fun ω _ => by
    rw [CoordinateGenerator.pre, mem_pull_iff, Subsingleton.elim (ω ∘ g.x) 0]
    exact zero_mem _
  obtain ⟨G, hG, h⟩ := h
  have hG' : Good c (insert g G) := hG.insert2 (hpre ▸ le_top2)
  have key := hG'.eliminate_unused (H := {g}) (by simp) (by simp [hd]) ?_ (h.mono_left2 (conj_antitone (G.subset_insert g)))
  · simpa [conj] using key
  · intro k _ hk
    exact hA.mono (range_subset_iff.2 fun j e => hk (Finset.mem_singleton.2 e.symm))

end AuxiliaryTheory.SubmoduleOrderRealization
