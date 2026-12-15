/- Reading edition
Develops pullback submodules along coordinate maps, locality on index sets, a relative
comparison order induced by a compatible order, and evaluation maps through finitely
supported linear combinations.
-/

module

public import P.Auxiliary.L.LatticeOperationsOnSubmoduleSystems

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.ModuleTheory
open SubmoduleModel Function Set
universe u v

variable {R : Type} [CommRing R] {M : SubmoduleModel.{u} R} {X : Type v} {ι κ μ : Type} [Fintype ι] [Fintype κ]
  [Fintype μ]

theorem exists_injective_enum {t : Set X} (ht : t.Finite) :
    ∃ (n : ℕ) (w : Fin n → X), Injective w ∧ range w = t := by
  obtain ⟨n, f, hf⟩ := ht.fin_embedding
  exact ⟨n, f, f.injective, hf⟩

theorem exists_triangular_factorization {α β : Type} {x : α → X} {w : β → X} (h : range x ⊆ range w) :
    ∃ f : α → β, x = w ∘ f := by
  exact ⟨fun a => (h ⟨a, rfl⟩).choose, funext fun a => (h ⟨a, rfl⟩).choose_spec.symm⟩

theorem exists_common_support (x : ι → X) (y : κ → X) :
    ∃ (n : ℕ) (w : Fin n → X) (f : ι → Fin n) (g : κ → Fin n),
      Injective w ∧ x = w ∘ f ∧ y = w ∘ g := by
  obtain ⟨n, w, hw, hr⟩ := exists_injective_enum ((finite_range x).union (finite_range y))
  obtain ⟨f, hf⟩ := exists_triangular_factorization (x := x) (w := w) (hr ▸ subset_union_left)
  obtain ⟨g, hg⟩ := exists_triangular_factorization (x := y) (w := w) (hr ▸ subset_union_right)
  exact ⟨n, w, f, g, hw, hf, hg⟩

theorem map_comap_selection_of_injective {f : ι → κ} (hf : Injective f) (S : M.Sub ι) :
    (S.comap2 (selectionMatrix R f)).map (selectionMatrix R f) = S := by
  ext z
  rw [Sub.mem_map_reindex]
  exact ⟨fun ⟨x, hx, e⟩ => e ▸ Sub.mem_comap_reindex.1 hx,
    fun hz => ⟨extend f z 0, Sub.mem_comap_reindex.2 (by rwa [extend_comp hf]), extend_comp hf z 0⟩⟩

private theorem comap_sum_map_map_inl {ν : Type} [Fintype ν] (f : ι → κ) {g : μ → ν} (hg : Injective g)
    (T : M.Sub (ι ⊕ μ)) :
    (T.comap2 (selectionMatrix R (Sum.map f g))).map (selectionMatrix R Sum.inl) =
      (T.map (selectionMatrix R Sum.inl)).comap2 (selectionMatrix R f) := by
  ext y
  simp only [Sub.mem_map_reindex, Sub.mem_comap_reindex]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨_, hz, rfl⟩
  · rintro ⟨x, hx, hxy⟩
    refine ⟨Sum.elim y (extend g (x ∘ Sum.inr) 0), ?_, rfl⟩
    rwa [Sum.elim_comp_map, extend_comp hg, ← hxy, Sum.elim_comp_inl_inr]

theorem map_inl_comap_sum_map (f : ι → κ) (T : M.Sub (ι ⊕ μ)) :
    (T.comap2 (selectionMatrix R (Sum.map f id))).map (selectionMatrix R Sum.inl) =
      (T.map (selectionMatrix R Sum.inl)).comap2 (selectionMatrix R f) :=
  comap_sum_map_map_inl f injective_id T

theorem compatible_inf_mono (c : M.CompatibleOrder) {S T S' T' : M.Sub ι} (h : c.le S T) (h' : c.le S' T') :
    c.le (S ⊓ S') (T ⊓ T') := by
  refine c.trans (c.inf S' h) ?_
  rw [inf_comm T, inf_comm T]
  exact c.inf T h'

def pull {α : Type} (x : α → X) (S : M.Sub α) : Submodule R (X → M.W) :=
  S.1.comap (LinearMap.funLeft R M.W x)

theorem mem_pull_iff {α : Type} {x : α → X} {S : M.Sub α} {ω : X → M.W} : ω ∈ pull x S ↔ ω ∘ x ∈ S.1 :=
  Iff.rfl

theorem pull_comp (z : κ → X) (f : ι → κ) (S : M.Sub ι) :
    pull (z ∘ f) S = pull z (S.comap2 (selectionMatrix R f)) :=
  Submodule.ext fun ω => (Sub.mem_comap_reindex (x := ω ∘ z)).symm

theorem pull_inf (x : ι → X) (S T : M.Sub ι) : pull x (S ⊓ T) = pull x S ⊓ pull x T := rfl

private theorem pull_top {α : Type} [Fintype α] (x : α → X) : pull x (⊤ : M.Sub α) = ⊤ :=
  Submodule.comap_top _

theorem le_of_pull_le_of_injective {z : ι → X} (hz : Injective z) {S T : M.Sub ι} (h : pull z S ≤ pull z T) :
    S ≤ T := by
  rw [Sub.le_iff_pointwise]
  intro x hx
  have hm := h (x := extend z x 0) (by rwa [mem_pull_iff, extend_comp hz])
  rwa [mem_pull_iff, extend_comp hz] at hm

def On2 (M : SubmoduleModel.{u} R) (s : Set X) (A : Submodule R (X → M.W)) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (x : ι → X) (S : M.Sub ι), range x ⊆ s ∧ A = pull x S

theorem on_pull {s : Set X} {x : ι → X} (h : range x ⊆ s) (S : M.Sub ι) : On2 M s (pull x S) :=
  ⟨ι, inferInstance, x, S, h, rfl⟩

theorem On2.mono {s t : Set X} {A} (h : On2 M s A) (hst : s ⊆ t) : On2 M t A := by
  obtain ⟨ι', _, x, S, hx, rfl⟩ := h
  exact ⟨ι', inferInstance, x, S, hx.trans hst, rfl⟩

theorem on_top (s : Set X) : On2 M s ⊤ := by
  exact ⟨Empty, inferInstance, Empty.elim, ⊤, fun _ ⟨i, _⟩ => i.elim, (pull_top _).symm⟩

theorem On2.inf2 {s : Set X} {A B} (hA : On2 M s A) (hB : On2 M s B) : On2 M s (A ⊓ B) := by
  obtain ⟨ι', _, x, S, hx, rfl⟩ := hA
  obtain ⟨κ', _, y, T, hy, rfl⟩ := hB
  refine ⟨ι' ⊕ κ', inferInstance, Sum.elim x y,
    S.comap2 (selectionMatrix R Sum.inl) ⊓ T.comap2 (selectionMatrix R Sum.inr), Sum.elim_range x y ▸ union_subset hx hy,
    by rw [pull_inf, ← pull_comp, ← pull_comp]; rfl⟩

theorem on_finset_inf {J : Type*} {s : Set X} (G : Finset J) {A : J → Submodule R (X → M.W)}
    (h : ∀ j ∈ G, On2 M s (A j)) : On2 M s (G.inf A) := by
  exact Finset.inf_induction (p := On2 M s) (on_top s) (fun _ ha _ hb => ha.inf2 hb) h

def Le (c : M.CompatibleOrder) (A B : Submodule R (X → M.W)) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (x : ι → X) (S T : M.Sub ι), A ≤ pull x S ∧ c.le S T ∧ pull x T ≤ B

variable {c : M.CompatibleOrder} {A B C : Submodule R (X → M.W)}

theorem le_pull_of_map_extractResidue_le (x : ι → X) {S T : M.Sub ι} (h : c.le S T) : Le c (pull x S) (pull x T) :=
  ⟨ι, inferInstance, x, S, T, le_rfl, h, le_rfl⟩

theorem Le.mono_left2 (h : Le c B C) (hAB : A ≤ B) : Le c A C := by
  obtain ⟨ι', _, x, S, T, h1, h2, h3⟩ := h
  exact ⟨ι', inferInstance, x, S, T, hAB.trans h1, h2, h3⟩

theorem Le.mono_right2 (h : Le c A B) (hBC : B ≤ C) : Le c A C := by
  obtain ⟨ι', _, x, S, T, h1, h2, h3⟩ := h
  exact ⟨ι', inferInstance, x, S, T, h1, h2, h3.trans hBC⟩

theorem On2.le_refl2 {s : Set X} (h : On2 M s A) : Le c A A := by
  obtain ⟨ι', _, x, S, _, rfl⟩ := h
  exact le_pull_of_map_extractResidue_le x (c.of_le le_rfl)

theorem le_top2 : Le c A ⊤ :=
  ⟨Empty, inferInstance, Empty.elim, ⊤, ⊤, by rw [pull_top]; exact le_top, c.of_le le_rfl, le_top⟩

theorem Le.trans (h : Le c A B) (h' : Le c B C) : Le c A C := by
  obtain ⟨ι', _, x, S, T, h1, h2, h3⟩ := h
  obtain ⟨κ', _, y, S', T', h4, h5, h6⟩ := h'
  obtain ⟨n, w, f, g, hw, rfl, rfl⟩ := exists_common_support x y
  rw [pull_comp] at h1 h3 h4 h6
  refine ⟨Fin n, inferInstance, w, S.comap2 (selectionMatrix R f), T'.comap2 (selectionMatrix R g), h1, ?_, h6⟩
  exact c.trans (c.comap _ h2) (c.trans (c.of_le (le_of_pull_le_of_injective hw (h3.trans h4))) (c.comap _ h5))

theorem Le.inf2 (h : Le c A B) (h' : Le c A C) : Le c A (B ⊓ C) := by
  obtain ⟨ι', _, x, S, T, h1, h2, h3⟩ := h
  obtain ⟨κ', _, y, S', T', h4, h5, h6⟩ := h'
  obtain ⟨n, w, f, g, hw, rfl, rfl⟩ := exists_common_support x y
  rw [pull_comp] at h1 h3 h4 h6
  refine ⟨Fin n, inferInstance, w, S.comap2 (selectionMatrix R f) ⊓ S'.comap2 (selectionMatrix R g),
    T.comap2 (selectionMatrix R f) ⊓ T'.comap2 (selectionMatrix R g), ?_, compatible_inf_mono c (c.comap _ h2) (c.comap _ h5), ?_⟩
  · rw [pull_inf]
    exact le_inf h1 h4
  · rw [pull_inf]
    exact inf_le_inf h3 h6

theorem Le.congr {z : ι → X} (hz : Injective z) {S T : M.Sub ι} (h : Le c (pull z S) (pull z T)) :
    c.le S T := by
  obtain ⟨κ', _, x, S', T', h1, h2, h3⟩ := h
  obtain ⟨n, w, f, g, hw, rfl, rfl⟩ := exists_common_support z x
  have hf : Injective f := hz.of_comp
  rw [pull_comp, pull_comp] at h1 h3
  simpa only [map_comap_selection_of_injective hf] using c.map (selectionMatrix R f) <|
    c.trans (c.of_le (le_of_pull_le_of_injective hw h1)) (c.trans (c.comap _ h2) (c.of_le (le_of_pull_le_of_injective hw h3)))

theorem Le.elim {s : Set X} (hC : On2 M s C) (hA : On2 M s A) {x : ι → X} (hx : range x ⊆ s)
    {y : μ → X} (hy : Injective y) (hBoundE2 : ∀ j, y j ∉ s) {T : M.Sub (ι ⊕ μ)}
    (h : Le c (C ⊓ pull (Sum.elim x y) T) A) :
    Le c (C ⊓ pull x (T.map (selectionMatrix R Sum.inl))) A := by
  obtain ⟨α, _, a, P, ha, rfl⟩ := hC
  obtain ⟨β, _, b, Q, hb, rfl⟩ := hA
  obtain ⟨κ', _, u, S', T', h1, h2, h3⟩ := h
  have tfin := (((((finite_range a).union (finite_range b)).union (finite_range x)).union
    (finite_range u)).union (finite_range y))
  obtain ⟨k, d, hd, hdr⟩ := exists_injective_enum (tfin.inter_of_left s)
  obtain ⟨m, e, he, hMinimal⟩ := exists_injective_enum (tfin.sdiff (t := s))
  have hz : Injective (Sum.elim d e) :=
    hd.sumElim he fun i j hij => (hMinimal.le ⟨j, rfl⟩).2 (hij ▸ (hdr.le ⟨i, rfl⟩).2)
  obtain ⟨fa, rfl⟩ := exists_triangular_factorization (w := d) (hdr ▸ subset_inter (fun _ h => by simp_all) ha)
  obtain ⟨fb, rfl⟩ := exists_triangular_factorization (w := d) (hdr ▸ subset_inter (fun _ h => by simp_all) hb)
  obtain ⟨fx, rfl⟩ := exists_triangular_factorization (w := d) (hdr ▸ subset_inter (fun _ h => by simp_all) hx)
  obtain ⟨gy, rfl⟩ := exists_triangular_factorization (x := y) (w := e) (by
    rw [hMinimal]
    rintro _ ⟨j, rfl⟩
    exact ⟨subset_union_right ⟨j, rfl⟩, hBoundE2 j⟩)
  obtain ⟨hu, rfl⟩ := exists_triangular_factorization (x := u) (w := Sum.elim d e) (by
    rw [Sum.elim_range, hdr, hMinimal, inter_union_sdiff]
    exact subset_union_right.trans subset_union_left)
  have hg : Injective gy := hy.of_comp
  rw [← Sum.elim_comp_map] at h1
  have hPullLe : pull (Sum.elim d e ∘ (Sum.inl ∘ fa)) P ⊓ pull (Sum.elim d e ∘ Sum.map fx gy) T ≤
      pull (Sum.elim d e ∘ hu) S' := h1
  have hPullTQ : pull (Sum.elim d e ∘ hu) T' ≤ pull (Sum.elim d e ∘ (Sum.inl ∘ fb)) Q := h3
  rw [pull_comp, pull_comp, pull_comp, ← pull_inf] at hPullLe
  rw [pull_comp, pull_comp] at hPullTQ
  rw [← selection_mul_selection, ← Sub.comap_comap2] at hPullLe hPullTQ
  have key := c.map (selectionMatrix R Sum.inl) (c.trans (c.of_le (le_of_pull_le_of_injective hz hPullLe))
    (c.trans (c.comap (selectionMatrix R hu) h2) (c.of_le (le_of_pull_le_of_injective hz hPullTQ))))
  rw [map_comap_selection_of_injective Sum.inl_injective, inf_comm, Sub.map_inf_comap,
    comap_sum_map_map_inl fx hg] at key
  refine ⟨Fin k, inferInstance, d, (T.map (selectionMatrix R Sum.inl)).comap2 (selectionMatrix R fx) ⊓ P.comap2 (selectionMatrix R fa),
    Q.comap2 (selectionMatrix R fb), ?_, key, ?_⟩
  · rw [pull_inf, ← pull_comp, ← pull_comp, inf_comm]
  · rw [← pull_comp]

def ev (M : SubmoduleModel.{u} R) {α : Type} (v : α → X →₀ R) : (X → M.W) →ₗ[R] (α → M.W) where
  toFun ω i := Finsupp.linearCombination R ω (v i)
  map_add' ω ω' := funext fun i => by simp [Finsupp.linearCombination_apply, Finsupp.sum_add]
  map_smul' r ω := funext fun i => by
    simp [Finsupp.linearCombination_apply, Finsupp.smul_sum, smul_smul, mul_comm]

theorem ev_apply {α : Type} (v : α → X →₀ R) (ω : X → M.W) (i : α) :
    ev M v ω i = Finsupp.linearCombination R ω (v i) := rfl

def coordinateVectors (R : Type) [CommRing R] {α : Type} (x : α → X) : α → X →₀ R :=
  fun i => Finsupp.single (x i) 1

theorem ev_coordinate_vectors {α : Type} (x : α → X) (ω : X → M.W) : ev M (coordinateVectors R x) ω = ω ∘ x :=
  funext fun i => by simp [ev_apply, coordinateVectors]

theorem ev_matrix_action (t : Matrix κ ι R) (v : ι → X →₀ R) (ω : X → M.W) :
    ev M (act2 (X →₀ R) t v) ω = act2 M.W t (ev M v ω) :=
  funext fun k => by simp [ev_apply, arithmeticAction_apply, map_sum, map_smul]

theorem ev_add {α : Type} (v v' : α → X →₀ R) (ω : X → M.W) :
    ev M (v + v') ω = ev M v ω + ev M v' ω :=
  funext fun i => by simp [ev_apply]

theorem ev_sub {α : Type} (v v' : α → X →₀ R) (ω : X → M.W) :
    ev M (v - v') ω = ev M v ω - ev M v' ω :=
  funext fun i => by simp [ev_apply]

theorem ev_smul {α : Type} (r : R) (v : α → X →₀ R) (ω : X → M.W) :
    ev M (r • v) ω = r • ev M v ω :=
  funext fun i => by simp [ev_apply]

theorem ev_zero4 {α : Type} (ω : X → M.W) : ev M (0 : α → X →₀ R) ω = 0 :=
  funext fun i => by simp [ev_apply]

theorem exists_matrix_coordinate_vectors (v : ι → X →₀ R) :
    ∃ (n : ℕ) (x : Fin n → X) (V : Matrix ι (Fin n) R), v = act2 (X →₀ R) V (coordinateVectors R x) := by
  classical
  obtain ⟨n, w, hw, hr⟩ := exists_injective_enum (t := ⋃ i, ((v i).support : Set X))
    (finite_iUnion fun i => (v i).support.finite_toSet)
  refine ⟨n, w, Matrix.of fun i j => v i (w j), funext fun i => ?_⟩
  conv_lhs => rw [← (v i).sum_single]
  rw [arithmeticAction_apply, Finsupp.sum_of_support_subset (v i) (s := Finset.univ.map ⟨w, hw⟩) ?_ _ (by simp),
    Finset.sum_map]
  · simp [coordinateVectors]
  · intro a ha
    have : a ∈ range w := hr ▸ mem_iUnion.2 ⟨i, ha⟩
    simpa using this

def sub2 {α : Type} (v : α → X →₀ R) (S : M.Sub α) : Submodule R (X → M.W) := S.1.comap (ev M v)

theorem mem_sub_iff {α : Type} {v : α → X →₀ R} {S : M.Sub α} {ω : X → M.W} :
    ω ∈ sub2 v S ↔ ev M v ω ∈ S.1 := Iff.rfl

theorem sub_coordinate_vectors {α : Type} (x : α → X) (S : M.Sub α) : sub2 (coordinateVectors R x) S = pull x S :=
  Submodule.ext fun ω => by rw [mem_sub_iff, mem_pull_iff, ev_coordinate_vectors]

theorem sub_matrix_action (t : Matrix κ ι R) (v : ι → X →₀ R) (S : M.Sub κ) :
    sub2 (act2 (X →₀ R) t v) S = sub2 v (S.comap2 t) :=
  Submodule.ext fun ω => by rw [mem_sub_iff, mem_sub_iff, ev_matrix_action, Sub.mem_comap2]

theorem sub_le_of_compatible_le (v : ι → X →₀ R) {S T : M.Sub ι} (h : c.le S T) : Le c (sub2 v S) (sub2 v T) := by
  obtain ⟨n, x, V, rfl⟩ := exists_matrix_coordinate_vectors v
  rw [sub_matrix_action, sub_matrix_action, sub_coordinate_vectors, sub_coordinate_vectors]
  exact le_pull_of_map_extractResidue_le x (c.comap V h)

end AuxiliaryTheory.ModuleTheory
