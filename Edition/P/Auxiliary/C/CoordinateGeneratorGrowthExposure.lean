/- Reading edition
Defines recursive coordinate indices with generators and depths, growth-ordered generator
families, and grade exposure of submodules, proving closure under intersection and
elimination of deepest generators.
-/

module

public import P.Auxiliary.P.PullbackSubmoduleOrderCalculus

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.ModuleTheory
open SubmoduleModel Function Set
universe u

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

private theorem generator_depth_add_one (v : CoordIndex M) : v.generator2.depth + 1 = v.depth := by
  cases v; rfl

def tripleForm : Submodule R (CoordIndex M → M.W) := pull (Sum.elim g.x g.output) g.T

def pre : Submodule R (CoordIndex M → M.W) := pull g.x (g.T.map (selectionMatrix R Sum.inl))

@[simp] theorem generator_output (j : Fin g.m) : (g.output j).generator2 = g := rfl

theorem output_injective : Injective g.output := by
  intro a b hab
  simpa [output] using hab

theorem input_generator_depth_lt (i : Fin g.n) : (g.x i).generator2.depth < g.depth :=
  (generator_depth_add_one (g.x i)).trans_le (Finset.le_sup (f := fun i => (g.x i).depth) (Finset.mem_univ i))

def outsideOutputs : Set (CoordIndex M) := {a | a.generator2 ≠ g}

variable {g} {h : CoordinateGenerator M}

theorem range_inputs_subset_outside (hd : h.depth ≤ g.depth) : range h.x ⊆ g.outsideOutputs := by
  rintro _ ⟨i, rfl⟩ (e : _ = g)
  exact (hd.trans_lt (e ▸ input_generator_depth_lt h i)).false

theorem constraint_on_outside (hd : h.depth ≤ g.depth) (hNonzero : h ≠ g) : On2 M g.outsideOutputs h.tripleForm :=
  on_pull (by rintro _ ⟨i | j, rfl⟩; exacts [range_inputs_subset_outside hd ⟨i, rfl⟩, hNonzero]) _

end CoordinateGenerator

variable (c : M.CompatibleOrder)

def conj (G : Finset (CoordinateGenerator M)) : Submodule R (CoordIndex M → M.W) := G.inf CoordinateGenerator.tripleForm

theorem conj_antitone {G H : Finset (CoordinateGenerator M)} (h : G ⊆ H) : conj H ≤ conj G :=
  Finset.inf_mono h

def Good (G : Finset (CoordinateGenerator M)) : Prop :=
  ∀ g ∈ G, Le c (conj (G.filter fun h => h.depth < g.depth)) g.pre

variable {c} {G H : Finset (CoordinateGenerator M)} {A B : Submodule R (CoordIndex M → M.W)}

theorem Good.union2 [DecidableEq (CoordinateGenerator M)] (hG : Good c G) (hH : Good c H) :
    Good c (G ∪ H) := fun g hg => (Finset.mem_union.1 hg).elim
  (fun hg => (hG g hg).mono_left2
    (conj_antitone (Finset.filter_subset_filter _ Finset.subset_union_left)))
  fun hg => (hH g hg).mono_left2
    (conj_antitone (Finset.filter_subset_filter _ Finset.subset_union_right))

theorem Good.insert2 [DecidableEq (CoordinateGenerator M)] (hG : Good c G) {g : CoordinateGenerator M}
    (hg : Le c (conj (G.filter fun h => h.depth < g.depth)) g.pre) : Good c (insert g G) := by
  intro k hk
  have hs := conj_antitone (Finset.filter_subset_filter (·.depth < k.depth) (Finset.subset_insert g G))
  rcases Finset.mem_insert.1 hk with rfl | hk
  exacts [hg.mono_left2 hs, (hG k hk).mono_left2 hs]

theorem Good.of_depth_closed_subset (hG : Good c G) (hHG : H ⊆ G)
    (hd : ∀ g ∈ G, g ∉ H → ∀ h ∈ H, h.depth ≤ g.depth) : Good c H := by
  intro g hg
  refine (hG g (hHG hg)).mono_left2 (conj_antitone fun k hk => ?_)
  obtain ⟨hk, hlt⟩ := Finset.mem_filter.1 hk
  exact Finset.mem_filter.2 ⟨by_contra fun hKLeH2 => not_le.2 hlt (hd k hk hKLeH2 g hg), hlt⟩

theorem Good.erase_maximal [DecidableEq (CoordinateGenerator M)] (hG : Good c G) {g : CoordinateGenerator M} (hg : g ∈ G)
    (hd : ∀ h ∈ G, h.depth ≤ g.depth) (hA : On2 M g.outsideOutputs A) (h : Le c (conj G) A) :
    Le c (conj (G.erase g)) A := by
  have hC : On2 M g.outsideOutputs (conj (G.erase g)) :=
    on_finset_inf _ fun k hk => CoordinateGenerator.constraint_on_outside (hd k (Finset.mem_of_mem_erase hk))
      (Finset.ne_of_mem_erase hk)
  have he := Le.elim hC hA (CoordinateGenerator.range_inputs_subset_outside le_rfl) g.output_injective
    (fun j (hj : (g.output j).generator2 ≠ g) => hj rfl) (h.mono_left2 (by
      rw [inf_comm, conj, conj, ← Finset.inf_insert, Finset.insert_erase hg]) :
        Le c (conj (G.erase g) ⊓ g.tripleForm) A)
  have hpre : Le c (conj (G.erase g)) g.pre := (hG g hg).mono_left2 (conj_antitone fun k hk =>
    let ⟨hk, hlt⟩ := Finset.mem_filter.1 hk; Finset.mem_erase.2 ⟨ne_of_apply_ne _ hlt.ne, hk⟩)
  exact (hC.le_refl2.inf2 hpre).trans he

theorem Good.eliminate_unused (hG : Good c G) (hHG : H ⊆ G)
    (hd : ∀ g ∈ G, g ∉ H → ∀ h ∈ H, h.depth ≤ g.depth)
    (hA : ∀ g ∈ G, g ∉ H → On2 M g.outsideOutputs A) (h : Le c (conj G) A) : Le c (conj H) A := by
  classical
  induction hn : (G \ H).card generalizing G with
  | zero =>
    rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at hn
    exact h.mono_left2 (conj_antitone hn)
  | succ n ih =>
    obtain ⟨g, hgMemDiff, hmax⟩ :=
      Finset.exists_max_image (G \ H) CoordinateGenerator.depth (Finset.card_pos.1 (by omega))
    obtain ⟨hgMemG, hgNotMemH⟩ := Finset.mem_sdiff.1 hgMemDiff
    have hgMaxDepth : ∀ k ∈ G, k.depth ≤ g.depth := fun k hk =>
      if hKLeH2 : k ∈ H then hd g hgMemG hgNotMemH k hKLeH2 else hmax k (Finset.mem_sdiff.2 ⟨hk, hKLeH2⟩)
    have hE : Good c (G.erase g) := hG.of_depth_closed_subset (Finset.erase_subset _ _) fun k hk hk' l hl => by
      obtain rfl : k = g := by_contra fun e => hk' (Finset.mem_erase_of_ne_of_mem e hk)
      exact hgMaxDepth l (Finset.mem_of_mem_erase hl)
    refine ih hE (Finset.subset_erase.2 ⟨hHG, hgNotMemH⟩) (fun k hk => hd k (Finset.mem_of_mem_erase hk))
      (fun k hk => hA k (Finset.mem_of_mem_erase hk))
      (hG.erase_maximal hgMemG hgMaxDepth (hA g hgMemG hgNotMemH) h) ?_
    simp [Finset.erase_sdiff_comm, Finset.card_erase_of_mem hgMemDiff, hn]

def IsGradeExposed (c : M.CompatibleOrder) (A : Submodule R (CoordIndex M → M.W)) : Prop :=
  ∃ G, Good c G ∧ Le c (conj G) A

theorem derivable_top : IsGradeExposed c ⊤ :=
  ⟨∅, fun g hg => by simp at hg, le_top2⟩

theorem IsGradeExposed.of_le3 (h : IsGradeExposed c A) (hAB : Le c A B) : IsGradeExposed c B :=
  h.imp fun _ ⟨hG, hle⟩ => ⟨hG, hle.trans hAB⟩

theorem IsGradeExposed.mono (h : IsGradeExposed c A) (hAB : A ≤ B) : IsGradeExposed c B :=
  h.imp fun _ ⟨hG, hle⟩ => ⟨hG, hle.mono_right2 hAB⟩

theorem IsGradeExposed.inf2 (hA : IsGradeExposed c A) (hB : IsGradeExposed c B) : IsGradeExposed c (A ⊓ B) := by
  classical
  obtain ⟨G, hG, hGWitness⟩ := hA
  obtain ⟨H, hH, hHWitness⟩ := hB
  exact ⟨G ∪ H, hG.union2 hH, (hGWitness.mono_left2 (conj_antitone Finset.subset_union_left)).inf2
    (hHWitness.mono_left2 (conj_antitone Finset.subset_union_right))⟩

theorem conj_le_constraint {g : CoordinateGenerator M} (hg : g ∈ G) : Le c (conj G) g.tripleForm :=
  (On2.le_refl2 (on_pull (s := range (Sum.elim g.x g.output)) subset_rfl g.T)).mono_left2
    (Finset.inf_le hg)

theorem IsGradeExposed.tripleForm {g : CoordinateGenerator M} (h : IsGradeExposed c g.pre) : IsGradeExposed c g.tripleForm := by
  classical
  obtain ⟨G, hG, hle⟩ := h
  set F := G.filter fun k => k.depth < g.depth
  have hgMinDepthOutsideF : ∀ k ∈ G, k ∉ F → g.depth ≤ k.depth := fun k hk hKLeH2 =>
    not_lt.1 fun e => hKLeH2 (Finset.mem_filter.2 ⟨hk, e⟩)
  have hd : ∀ k ∈ G, k ∉ F → ∀ l ∈ F, l.depth ≤ k.depth := fun k hk hKLeH2 l hl =>
    (Finset.mem_filter.1 hl).2.le.trans (hgMinDepthOutsideF k hk hKLeH2)
  refine ⟨insert g F, (hG.of_depth_closed_subset (Finset.filter_subset _ _) hd).insert2 ?_,
    conj_le_constraint (Finset.mem_insert_self _ _)⟩
  simpa only [F, Finset.filter_filter, and_self, CoordinateGenerator.pre] using
    hG.eliminate_unused (Finset.filter_subset _ _) hd
      (fun k hk hKLeH2 => on_pull (CoordinateGenerator.range_inputs_subset_outside (hgMinDepthOutsideF k hk hKLeH2)) _) hle

theorem IsGradeExposed.le_tripleForm_of_degree_zero {g : CoordinateGenerator M} (hg : g.n = 0) (hA : On2 M (range g.output) A) (h : IsGradeExposed c A) :
    Le c g.tripleForm A := by
  classical
  obtain ⟨G, hG, hle⟩ := h
  have h0 : g.depth = 0 :=
    Nat.le_zero.1 (Finset.sup_le fun i _ => (Fin.cast hg i).elim0)
  have hpre : g.pre = ⊤ := eq_top_iff.2 fun ω _ => by
    rw [CoordinateGenerator.pre, mem_pull_iff, show ω ∘ g.x = 0 from funext fun i => (Fin.cast hg i).elim0]
    exact Submodule.zero_mem _
  have := (hG.insert2 (hpre ▸ le_top2)).eliminate_unused
    (Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _))
    (fun _ _ _ l hl => Finset.mem_singleton.1 hl ▸ h0 ▸ Nat.zero_le _)
    (fun k _ hk => hA.mono (by rintro _ ⟨j, rfl⟩ e; exact hk (Finset.mem_singleton.2 e.symm)))
    (hle.mono_left2 (conj_antitone (Finset.subset_insert _ _)))
  rwa [conj, Finset.inf_singleton] at this

end AuxiliaryTheory.ModuleTheory
