/- Reading edition
Extends a compatible order to submodules described by finite coordinate constraints and
proves transitivity, elimination of fresh coordinates and compatibility with linear
substitutions.
-/

module

public import P.Auxiliary.S.SubmoduleLatticesAndMatrixActions

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.SubmoduleOrderRealization
open SubmoduleModel Function Set
universe u v
set_option linter.unusedSectionVars false

variable {R : Type} [CommRing R] {M : SubmoduleModel.{u} R} {X : Type v} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem exists_injective_enum {t : Set X} (ht : t.Finite) : ∃ (n : ℕ) (w : Fin n → X), Injective w ∧ range w = t := by
  obtain ⟨n, w, hw⟩ := ht.fin_embedding
  exact ⟨n, w, w.injective, hw⟩

theorem exists_triangular_factorization {α β : Type} {x : α → X} {w : β → X} (h : range x ⊆ range w) : ∃ f : α → β, x = w ∘ f := by
  choose f hf using fun i => h (mem_range_self i)
  exact ⟨f, funext fun i => (hf i).symm⟩

theorem exists_common_support (x : ι → X) (y : κ → X) :
    ∃ (n : ℕ) (w : Fin n → X) (f : ι → Fin n) (g : κ → Fin n), Injective w ∧ x = w ∘ f ∧ y = w ∘ g := by
  obtain ⟨n, w, hw, e⟩ := exists_injective_enum ((finite_range x).union (finite_range y))
  obtain ⟨f, hf⟩ := exists_triangular_factorization (x := x) (w := w) (e ▸ subset_union_left)
  obtain ⟨g, hg⟩ := exists_triangular_factorization (x := y) (w := w) (e ▸ subset_union_right)
  exact ⟨n, w, f, g, hw, hf, hg⟩

theorem map_comap_selection_of_injective {f : ι → κ} (hf : Injective f) (S : M.Sub ι) :
    (S.comap2 (selectionMatrix R f)).map (selectionMatrix R f) = S := by
  refine Sub.ext fun y => ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := Sub.mem_map_reindex.1 h
    exact Sub.mem_comap_reindex.1 hx
  · have e : extend f y 0 ∘ f = y := extend_comp hf y 0
    exact Sub.mem_map_reindex.2 ⟨_, Sub.mem_comap_reindex.2 (e.symm ▸ h), e⟩

theorem map_inl_comap_sum_map (f : ι → κ) (T : M.Sub (ι ⊕ μ)) :
    (T.comap2 (selectionMatrix R (Sum.map f id))).map (selectionMatrix R Sum.inl) =
        (T.map (selectionMatrix R Sum.inl)).comap2 (selectionMatrix R f) := by
  refine Sub.ext fun y => ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := Sub.mem_map_reindex.1 h
    exact Sub.mem_comap_reindex.2 (Sub.mem_map_reindex.2 ⟨_, Sub.mem_comap_reindex.1 hx, rfl⟩)
  · obtain ⟨x, hx, e⟩ := Sub.mem_map_reindex.1 (Sub.mem_comap_reindex.1 h)
    refine Sub.mem_map_reindex.2 ⟨Sum.elim y (x ∘ Sum.inr), Sub.mem_comap_reindex.2 ?_, rfl⟩
    convert hx using 1
    funext k
    cases k with
    | inl i => exact (congrFun e i).symm
    | inr j => rfl

theorem compatible_inf_mono (c : M.CompatibleOrder) {S T S' T' : M.Sub ι} (h : c.le S T) (h' : c.le S' T') : c.le (S ⊓ S') (T ⊓ T') := by
  refine c.trans (c.inf S' h) ?_
  rw [inf_comm T S', inf_comm T T']
  exact c.inf T h'

def pull {α : Type} (x : α → X) (S : M.Sub α) : Submodule R (X → M.W) := S.1.comap (LinearMap.funLeft R M.W x)

theorem mem_pull_iff {α : Type} {x : α → X} {S : M.Sub α} {ω : X → M.W} : ω ∈ pull x S ↔ ω ∘ x ∈ S.1 := Iff.rfl

theorem pull_comp (z : κ → X) (f : ι → κ) (S : M.Sub ι) : pull (z ∘ f) S = pull z (S.comap2 (selectionMatrix R f)) :=
  Submodule.ext fun _ => by rw [mem_pull_iff, mem_pull_iff, Sub.mem_comap_reindex]; rfl

theorem pull_inf (x : ι → X) (S T : M.Sub ι) : pull x (S ⊓ T) = pull x S ⊓ pull x T := rfl

theorem le_of_pull_le_of_injective {z : ι → X} (hz : Injective z) {S T : M.Sub ι} (h : pull z S ≤ pull z T) : S ≤ T := by
  intro y hy
  have e : extend z y 0 ∘ z = y := extend_comp hz y 0
  have := mem_pull_iff.1 (h (mem_pull_iff.2 (e.symm ▸ hy)))
  rwa [e] at this

def On2 (M : SubmoduleModel.{u} R) (s : Set X) (A : Submodule R (X → M.W)) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (x : ι → X) (S : M.Sub ι), range x ⊆ s ∧ A = pull x S

theorem on_pull {s : Set X} {x : ι → X} (h : range x ⊆ s) (S : M.Sub ι) : On2 M s (pull x S) :=
  ⟨ι, inferInstance, x, S, h, rfl⟩

theorem On2.mono {s t : Set X} {A} (h : On2 M s A) (hst : s ⊆ t) : On2 M t A := by
  obtain ⟨ι, _, x, S, hx, rfl⟩ := h
  exact on_pull (hx.trans hst) S

theorem on_top (s : Set X) : On2 M s ⊤ := ⟨Empty, inferInstance, Empty.elim, ⊤, fun _ ⟨e, _⟩ => e.elim, rfl⟩

theorem On2.inf2 {s : Set X} {A B} (hA : On2 M s A) (hB : On2 M s B) : On2 M s (A ⊓ B) := by
  obtain ⟨ι, _, x, S, hx, rfl⟩ := hA
  obtain ⟨κ, _, y, T, hy, rfl⟩ := hB
  exact ⟨ι ⊕ κ, inferInstance, Sum.elim x y, S.blockSum T, by simp [hx, hy], rfl⟩

theorem on_finset_inf {J : Type*} {s : Set X} (G : Finset J) {A : J → Submodule R (X → M.W)}
    (h : ∀ j ∈ G, On2 M s (A j)) : On2 M s (G.inf A) :=
  Finset.inf_induction (on_top s) (fun _ a _ b => a.inf2 b) h

def Le (c : M.CompatibleOrder) (A B : Submodule R (X → M.W)) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (x : ι → X) (S T : M.Sub ι), A ≤ pull x S ∧ c.le S T ∧ pull x T ≤ B

variable {c : M.CompatibleOrder} {A B C : Submodule R (X → M.W)}

theorem le_pull_of_map_extractResidue_le (x : ι → X) {S T : M.Sub ι} (h : c.le S T) : Le c (pull x S) (pull x T) :=
  ⟨ι, _, x, S, T, le_rfl, h, le_rfl⟩

theorem Le.mono_left2 (h : Le c B C) (hAB : A ≤ B) : Le c A C := by
  obtain ⟨ι, _, x, S, T, h₁, h₂, h₃⟩ := h
  exact ⟨ι, _, x, S, T, hAB.trans h₁, h₂, h₃⟩

theorem Le.mono_right2 (h : Le c A B) (hBC : B ≤ C) : Le c A C := by
  obtain ⟨ι, _, x, S, T, h₁, h₂, h₃⟩ := h
  exact ⟨ι, _, x, S, T, h₁, h₂, h₃.trans hBC⟩

theorem On2.le_refl2 {s : Set X} (h : On2 M s A) : Le c A A := by
  obtain ⟨ι, _, x, S, -, rfl⟩ := h
  exact le_pull_of_map_extractResidue_le x (c.of_le le_rfl)

theorem le_top2 : Le c A ⊤ := (on_top univ).le_refl2.mono_left2 le_top

theorem Le.trans (h : Le c A B) (h' : Le c B C) : Le c A C := by
  obtain ⟨ι, _, x, S, T, h₁, h₂, h₃⟩ := h
  obtain ⟨κ, _, y, S', T', h₁', h₂', h₃'⟩ := h'
  obtain ⟨n, w, f, g, hw, rfl, rfl⟩ := exists_common_support x y
  simp only [pull_comp] at h₁ h₃ h₁' h₃'
  have mid := c.of_le (le_of_pull_le_of_injective hw (h₃.trans h₁'))
  exact ⟨_, _, w, _, _, h₁, c.trans (c.comap _ h₂) (c.trans mid (c.comap _ h₂')), h₃'⟩

theorem Le.inf2 (h : Le c A B) (h' : Le c A C) : Le c A (B ⊓ C) := by
  obtain ⟨ι, _, x, S, T, h₁, h₂, h₃⟩ := h
  obtain ⟨κ, _, y, S', T', h₁', h₂', h₃'⟩ := h'
  obtain ⟨n, w, f, g, -, rfl, rfl⟩ := exists_common_support x y
  simp only [pull_comp] at h₁ h₃ h₁' h₃'
  exact ((le_pull_of_map_extractResidue_le w (compatible_inf_mono c (c.comap _ h₂) (c.comap _ h₂'))).mono_left2
      (le_inf h₁ h₁')).mono_right2
    (inf_le_inf h₃ h₃')

theorem Le.congr {z : ι → X} (hz : Injective z) {S T : M.Sub ι} (h : Le c (pull z S) (pull z T)) : c.le S T := by
  obtain ⟨κ, _, y, S', T', h₁, h₂, h₃⟩ := h
  obtain ⟨n, w, f, g, hw, rfl, rfl⟩ := exists_common_support z y
  simp only [pull_comp] at h₁ h₃
  have h := c.trans (c.of_le (le_of_pull_le_of_injective hw h₁)) (c.trans (c.comap _ h₂) (c.of_le (le_of_pull_le_of_injective hw h₃)))
  simpa only [map_comap_selection_of_injective hz.of_comp] using c.map (selectionMatrix R f) h

theorem Le.elim {s : Set X} (hC : On2 M s C) (hA : On2 M s A) {x : ι → X} (hx : range x ⊆ s) {y : μ → X}
    (hy : Injective y) (hBoundE2 : ∀ j, y j ∉ s) {T : M.Sub (ι ⊕ μ)} (h : Le c (C ⊓ pull (Sum.elim x y) T) A) :
    Le c (C ⊓ pull x (T.map (selectionMatrix R Sum.inl))) A := by
  obtain ⟨α, _, a, C', ha, rfl⟩ := hC
  obtain ⟨β, _, b, A', hb, rfl⟩ := hA
  obtain ⟨n, w, hw, e⟩ := exists_injective_enum (((finite_range a).union (finite_range b)).union (finite_range x))
  have hws : range w ⊆ s := e ▸ union_subset (union_subset ha hb) hx
  obtain ⟨fa, rfl⟩ := exists_triangular_factorization (x := a) (w := w) (e ▸ subset_union_left.trans subset_union_left)
  obtain ⟨fb, rfl⟩ := exists_triangular_factorization (x := b) (w := w) (e ▸ subset_union_right.trans subset_union_left)
  obtain ⟨f, rfl⟩ := exists_triangular_factorization (x := x) (w := w) (e ▸ subset_union_right)
  have hwy : Injective (Sum.elim w y) := hw.sumElim hy fun i j h => hBoundE2 j (hws ⟨i, h⟩)
  have e₁ : ∀ S : M.Sub (Fin n), pull w S = pull (Sum.elim w y) (S.comap2 (selectionMatrix R Sum.inl)) := fun S =>
    pull_comp (Sum.elim w y) Sum.inl S
  have e₂ : Sum.elim (w ∘ f) y = Sum.elim w y ∘ Sum.map f id := by rw [Sum.elim_comp_map]; rfl
  rw [e₂] at h
  simp only [pull_comp] at h ⊢
  rw [e₁, e₁, ← pull_inf] at h
  have h' := c.map (selectionMatrix R Sum.inl) (h.congr hwy)
  rw [map_comap_selection_of_injective Sum.inl_injective, inf_comm, Sub.map_inf_comap, map_inl_comap_sum_map, inf_comm] at h'
  exact le_pull_of_map_extractResidue_le w h'

def ev (M : SubmoduleModel.{u} R) {α : Type} (v : α → X →₀ R) : (X → M.W) →ₗ[R] (α → M.W) where
  toFun ω i := Finsupp.linearCombination R ω (v i)
  map_add' ω ω' := by funext i; simp [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_add_distrib]
  map_smul' r ω := by funext i; simp [Finsupp.linearCombination_apply, Finsupp.sum, Finset.smul_sum, smul_comm r]

theorem ev_apply {α : Type} (v : α → X →₀ R) (ω : X → M.W) (i : α) :
    ev M v ω i = Finsupp.linearCombination R ω (v i) := rfl

def coordinateVectors (R : Type) [CommRing R] {α : Type} (x : α → X) : α → X →₀ R := fun i => Finsupp.single (x i) 1

theorem ev_coordinate_vectors {α : Type} (x : α → X) (ω : X → M.W) : ev M (coordinateVectors R x) ω = ω ∘ x := by
  funext i; simp [ev_apply, coordinateVectors]

theorem ev_matrix_action (t : Matrix κ ι R) (v : ι → X →₀ R) (ω : X → M.W) :
    ev M (act2 (X →₀ R) t v) ω = act2 M.W t (ev M v ω) := by
  funext k; simp [ev_apply, arithmeticAction_apply]

theorem ev_add {α : Type} (v v' : α → X →₀ R) (ω : X → M.W) : ev M (v + v') ω = ev M v ω + ev M v' ω := by
  funext i; simp [ev_apply]

theorem ev_sub {α : Type} (v v' : α → X →₀ R) (ω : X → M.W) : ev M (v - v') ω = ev M v ω - ev M v' ω := by
  funext i; simp [ev_apply]

theorem ev_smul {α : Type} (r : R) (v : α → X →₀ R) (ω : X → M.W) : ev M (r • v) ω = r • ev M v ω := by
  funext i; simp [ev_apply]

theorem ev_zero2 {α : Type} (ω : X → M.W) : ev M (0 : α → X →₀ R) ω = 0 := by
  funext i; simp [ev_apply]

theorem exists_matrix_coordinate_vectors (v : ι → X →₀ R) :
    ∃ (n : ℕ) (x : Fin n → X) (V : Matrix ι (Fin n) R), v = act2 (X →₀ R) V (coordinateVectors R x) := by
  classical
  obtain ⟨n, x, hx, e⟩ := exists_injective_enum (finite_iUnion fun i => (v i).support.finite_toSet)
  refine ⟨n, x, Matrix.of fun i k => v i (x k), funext fun i => Finsupp.ext fun a => ?_⟩
  simp only [arithmeticAction_apply, coordinateVectors, Matrix.of_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply,
      Finsupp.single_apply]
  by_cases ha : a ∈ range x
  · obtain ⟨k, rfl⟩ := ha
    simp [hx.eq_iff]
  · have h0 : v i a = 0 := by
      by_contra h
      exact ha (e ▸ mem_iUnion.2 ⟨i, Finsupp.mem_support_iff.2 h⟩)
    have : ∀ k, x k ≠ a := fun k h => ha ⟨k, h⟩
    simp [h0, this]

def sub2 {α : Type} (v : α → X →₀ R) (S : M.Sub α) : Submodule R (X → M.W) := S.1.comap (ev M v)

theorem mem_sub_iff {α : Type} {v : α → X →₀ R} {S : M.Sub α} {ω : X → M.W} : ω ∈ sub2 v S ↔ ev M v ω ∈ S.1 := Iff.rfl

theorem sub_coordinate_vectors {α : Type} (x : α → X) (S : M.Sub α) : sub2 (coordinateVectors R x) S = pull x S :=
  Submodule.ext fun ω => by rw [mem_sub_iff, ev_coordinate_vectors, mem_pull_iff]

theorem sub_matrix_action (t : Matrix κ ι R) (v : ι → X →₀ R) (S : M.Sub κ) :
    sub2 (act2 (X →₀ R) t v) S = sub2 v (S.comap2 t) :=
  Submodule.ext fun ω => by rw [mem_sub_iff, ev_matrix_action, mem_sub_iff, Sub.mem_comap2]

theorem sub_le_of_compatible_le (v : ι → X →₀ R) {S T : M.Sub ι} (h : c.le S T) : Le c (sub2 v S) (sub2 v T) := by
  obtain ⟨n, x, V, rfl⟩ := exists_matrix_coordinate_vectors v
  rw [sub_matrix_action, sub_matrix_action, sub_coordinate_vectors, sub_coordinate_vectors]
  exact le_pull_of_map_extractResidue_le x (c.comap V h)

end AuxiliaryTheory.SubmoduleOrderRealization
