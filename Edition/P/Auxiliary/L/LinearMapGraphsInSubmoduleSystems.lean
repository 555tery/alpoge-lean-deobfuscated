/- Reading edition
Characterizes graphs of linear endomorphisms by totality and single-valuedness, constructs
graph operations and proves compatibility of images and preimages with submodule system
morphisms.
-/

module

public import P.Auxiliary.S.SubmoduleLatticesAndMatrixActions

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory.SubmoduleGraphs
open SubmoduleModel
universe u
variable {R : Type} [CommRing R] {M N : SubmoduleModel.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

def IsGraph (Γ : M.Sub (Unit ⊕ Unit)) (f : M.W →ₗ[R] M.W) : Prop := ∀ x, x ∈ Γ.1 ↔ x (.inr ()) = f (x (.inl ()))

theorem IsGraph.graph_unique {Γ Δ : M.Sub (Unit ⊕ Unit)} {f} (h : IsGraph Γ f) (h' : IsGraph Δ f) : Γ = Δ :=
  Sub.ext fun x => (h x).trans (h' x).symm

theorem IsGraph.map_unique {Γ : M.Sub (Unit ⊕ Unit)} {f g} (h : IsGraph Γ f) (h' : IsGraph Γ g) : f = g :=
  LinearMap.ext fun w => (h' (Sum.elim (fun _ => w) fun _ => f w)).1 ((h _).2 rfl)

theorem IsGraph.total_layout_size_le {Γ : M.Sub (Unit ⊕ Unit)} {f} (h : IsGraph Γ f) : Γ.map (selectionMatrix R Sum.inl) = ⊤ :=
  top_unique fun y _ => Sub.mem_map_reindex.2 ⟨Sum.elim y fun _ => f (y ()), (h _).2 rfl, rfl⟩

theorem IsGraph.of_single {Γ : M.Sub (Unit ⊕ Unit)} {f} (h : IsGraph Γ f) :
    Γ ⊓ Sub.comap2 (selectionMatrix R Sum.inl) ⊥ = ⊥ := bot_unique fun x hx => by
  have left : x (.inl ()) = 0 := congrFun (Sub.mem_comap_reindex.1 hx.2) ()
  have right : x (.inr ()) = 0 := by rw [(h x).1 hx.1, left, map_zero]
  funext k
  cases k
  exacts [left, right]

theorem exists_graph_of_total_single {Γ : M.Sub (Unit ⊕ Unit)} (total : Γ.map (selectionMatrix R Sum.inl) = ⊤)
    (single : Γ ⊓ Sub.comap2 (selectionMatrix R Sum.inl) ⊥ = ⊥) : ∃ f, IsGraph Γ f := by
  let p : Γ.1 →ₗ[R] M.W := LinearMap.proj (Sum.inl ()) ∘ₗ Γ.1.subtype
  have inj : Function.Injective p := (injective_iff_map_eq_zero p).2 fun x hx =>
    Subtype.ext (single.le ⟨x.2, Sub.mem_comap_reindex.2 (funext fun _ => hx)⟩)
  have surj : Function.Surjective p := fun w => by
    have mem : (fun _ => w) ∈ (Γ.map (selectionMatrix R Sum.inl)).1 := total.ge trivial
    obtain ⟨x, hx, e⟩ := Sub.mem_map_reindex.1 mem
    exact ⟨⟨x, hx⟩, congrFun e ()⟩
  let e := LinearEquiv.ofBijective p ⟨inj, surj⟩
  refine ⟨LinearMap.proj (Sum.inr ()) ∘ₗ Γ.1.subtype ∘ₗ e.symm.toLinearMap, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · exact congrArg (fun y : Γ.1 => y.1 (.inr ())) (e.symm_apply_apply ⟨x, hx⟩).symm
  · refine Set.mem_of_eq_of_mem (funext fun k => ?_) (e.symm (x (.inl ()))).2
    cases k
    exacts [(e.apply_symm_apply _).symm, hx]

theorem IsGraph.map_mem2 {Γ : M.Sub (Unit ⊕ Unit)} {f} (h : IsGraph Γ f) (φ : M.Hom N) : ∃ g, IsGraph (φ.app _ Γ) g :=
  exists_graph_of_total_single (by rw [← φ.mapComm, h.total_layout_size_le, φ.app_top])
    (by rw [← φ.app_bot, ← φ.comapComm, ← φ.app_inf, h.of_single, φ.app_bot])

def pair2 (Γ : M.Sub (Unit ⊕ Unit)) (a b : μ) : M.Sub μ := Γ.comap2 (selectionMatrix R (Sum.elim (fun _ => a) fun _ => b))

theorem IsGraph.mem_pair_iff {Γ : M.Sub (Unit ⊕ Unit)} {f} (h : IsGraph Γ f) {a b : μ} {x} :
    x ∈ (pair2 Γ a b).1 ↔ x b = f (x a) := Sub.mem_comap_reindex.trans (h _)

theorem app_pair (φ : M.Hom N) (Γ : M.Sub (Unit ⊕ Unit)) (a b : μ) :
    φ.app μ (pair2 Γ a b) = pair2 (φ.app _ Γ) a b := φ.comapComm _ Γ

def scalarGraph (M : SubmoduleModel.{u} R) (r : R) : M.Sub (Unit ⊕ Unit) :=
  Sub.comap2 (selectionMatrix R Sum.inr - r • selectionMatrix R Sum.inl) (⊥ : M.Sub Unit)

theorem isGraph_scalarGraph (r : R) : IsGraph (scalarGraph M r) (algebraMap R (Module.End R M.W) r) := fun x => by
  rw [scalarGraph, Sub.mem_comap2, arithmeticAction_sub_apply, arithmeticAction_smul_apply,
      arithmeticAction_selection_apply, arithmeticAction_selection_apply, Sub.val_bot2, Submodule.mem_bot,
    sub_eq_zero]
  exact ⟨fun h => congrFun h (), fun h => funext fun _ => h⟩

theorem app_scalarGraph (φ : M.Hom N) (r : R) : φ.app _ (scalarGraph M r) = scalarGraph N r := by
  rw [scalarGraph, φ.comapComm, φ.app_bot, scalarGraph]

def graphMul (Γ Δ : M.Sub (Unit ⊕ Unit)) : M.Sub (Unit ⊕ Unit) :=
  (pair2 Δ (0 : Fin 3) 1 ⊓ pair2 Γ 1 2).map (selectionMatrix R (Sum.elim (fun _ => 0) fun _ => 2))

theorem IsGraph.mul {Γ Δ : M.Sub (Unit ⊕ Unit)} {f g : Module.End R M.W} (hf : IsGraph Γ f) (hg : IsGraph Δ g) :
    IsGraph (graphMul Γ Δ) (f * g) := fun x => Sub.mem_map_reindex.trans <| by
  constructor
  · rintro ⟨y, ⟨h₁, h₂⟩, rfl⟩
    exact (hf.mem_pair_iff.1 h₂).trans (congrArg f (hg.mem_pair_iff.1 h₁))
  · intro hx
    refine ⟨![x (.inl ()), g (x (.inl ())), x (.inr ())], ⟨hg.mem_pair_iff.2 rfl, hf.mem_pair_iff.2 hx⟩, funext fun k => ?_⟩
    cases k <;> rfl

theorem app_graphMul (φ : M.Hom N) (Γ Δ : M.Sub (Unit ⊕ Unit)) :
    φ.app _ (graphMul Γ Δ) = graphMul (φ.app _ Γ) (φ.app _ Δ) := by
  rw [graphMul, φ.mapComm, φ.app_inf, app_pair, app_pair, graphMul]

def graphAdd (Γ Δ : M.Sub (Unit ⊕ Unit)) : M.Sub (Unit ⊕ Unit) :=
  (pair2 Γ (0 : Fin 3) 1 ⊓ pair2 Δ 0 2).map
    (Matrix.fromRows (selectionMatrix R fun _ => 0) (selectionMatrix R (fun _ => 1) + selectionMatrix R fun _ => 2))

theorem IsGraph.add {Γ Δ : M.Sub (Unit ⊕ Unit)} {f g : Module.End R M.W} (hf : IsGraph Γ f) (hg : IsGraph Δ g) :
    IsGraph (graphAdd Γ Δ) (f + g) := fun x => Sub.mem_map2.trans <| by
  simp only [arithmeticAction_fromRows, arithmeticAction_add_apply, arithmeticAction_selection_apply]
  constructor
  · rintro ⟨y, ⟨h₁, h₂⟩, rfl⟩
    exact congrArg₂ (· + ·) (hf.mem_pair_iff.1 h₁) (hg.mem_pair_iff.1 h₂)
  · intro hx
    refine ⟨![x (.inl ()), f (x (.inl ())), g (x (.inl ()))], ⟨hf.mem_pair_iff.2 rfl, hg.mem_pair_iff.2 rfl⟩,
      funext fun k => ?_⟩
    cases k
    exacts [rfl, hx.symm]

theorem app_graphAdd (φ : M.Hom N) (Γ Δ : M.Sub (Unit ⊕ Unit)) :
    φ.app _ (graphAdd Γ Δ) = graphAdd (φ.app _ Γ) (φ.app _ Δ) := by
  rw [graphAdd, φ.mapComm, φ.app_inf, app_pair, app_pair, graphAdd]

def graphImage (G : M.Sub (ι ⊕ κ)) (A : M.Sub ι) : M.Sub κ := (G ⊓ A.comap2 (selectionMatrix R Sum.inl)).map (selectionMatrix R Sum.inr)
def graphPreimage (G : M.Sub (ι ⊕ κ)) (B : M.Sub κ) : M.Sub ι := (G ⊓ B.comap2 (selectionMatrix R Sum.inr)).map
    (selectionMatrix R Sum.inl)

section
variable {G : M.Sub (ι ⊕ κ)} {F : (ι → M.W) →ₗ[R] (κ → M.W)}
  (hG : ∀ x, x ∈ G.1 ↔ (fun k => x (.inr k)) = F fun i => x (.inl i))
include hG

theorem graphImage_eq_map (A : M.Sub ι) : (graphImage G A).1 = A.1.map F := Submodule.ext fun y => Sub.mem_map_reindex.trans
  ⟨fun ⟨x, hx, e⟩ => ⟨_, Sub.mem_comap_reindex.1 hx.2, ((hG x).1 hx.1).symm.trans e⟩,
    fun ⟨x, hx, e⟩ => ⟨Sum.elim x y, ⟨(hG _).2 e.symm, Sub.mem_comap_reindex.2 hx⟩, rfl⟩⟩

theorem graphPreimage_eq_comap (B : M.Sub κ) : (graphPreimage G B).1 = B.1.comap F :=
  Submodule.ext fun y => Sub.mem_map_reindex.trans
    ⟨by rintro ⟨x, hx, rfl⟩
        exact Submodule.mem_comap.2 (Set.mem_of_eq_of_mem ((hG x).1 hx.1).symm (Sub.mem_comap_reindex.1 hx.2)),
      fun hy => ⟨Sum.elim y (F y), ⟨(hG _).2 rfl, Sub.mem_comap_reindex.2 hy⟩, rfl⟩⟩
end

theorem app_graphImage (φ : M.Hom N) (G : M.Sub (ι ⊕ κ)) (A : M.Sub ι) :
    φ.app κ (graphImage G A) = graphImage (φ.app _ G) (φ.app ι A) := by
  rw [graphImage, φ.mapComm, φ.app_inf, φ.comapComm, graphImage]

theorem app_graphPreimage (φ : M.Hom N) (G : M.Sub (ι ⊕ κ)) (B : M.Sub κ) :
    φ.app ι (graphPreimage G B) = graphPreimage (φ.app _ G) (φ.app κ B) := by
  rw [graphPreimage, φ.mapComm, φ.app_inf, φ.comapComm, graphPreimage]

def coordinateGraph (ι : Type) [Fintype ι] (Γ : M.Sub (Unit ⊕ Unit)) : M.Sub (ι ⊕ ι) :=
  Finset.univ.inf fun i => pair2 Γ (.inl i) (.inr i)

theorem IsGraph.mem_coordinateGraph_iff {Γ : M.Sub (Unit ⊕ Unit)} {f} (h : IsGraph Γ f) (x) :
    x ∈ (coordinateGraph ι Γ).1 ↔ (fun i => x (.inr i)) = f.compLeft ι fun i => x (.inl i) := by
  simp only [coordinateGraph, Sub.val_finset_inf, Submodule.mem_finsetInf, Finset.mem_univ, forall_const, h.mem_pair_iff]
  exact funext_iff.symm

theorem app_coordinateGraph (φ : M.Hom N) (Γ : M.Sub (Unit ⊕ Unit)) : φ.app _ (coordinateGraph ι Γ) = coordinateGraph ι (φ.app _ Γ) := by
  simp only [coordinateGraph, φ.app_finset_inf, app_pair]

def matrixGraph (Γ : κ → ι → M.Sub (Unit ⊕ Unit)) : M.Sub (ι ⊕ κ) :=
  (Finset.univ.inf fun p : κ × ι => pair2 (Γ p.1 p.2) (Sum.inl p.2 : ι ⊕ κ × ι) (.inr p)).map
    (Matrix.fromRows (selectionMatrix R Sum.inl) (Matrix.fromCols 0 (selectionMatrix R Prod.fst).transpose))

theorem mem_matrixGraph_iff {Γ : κ → ι → M.Sub (Unit ⊕ Unit)} {f : κ → ι → M.W →ₗ[R] M.W}
    (h : ∀ k i, IsGraph (Γ k i) (f k i)) (x) :
    x ∈ (matrixGraph Γ).1 ↔ ∀ k, x (.inr k) = ∑ i, f k i (x (.inl i)) := by
  have fibre : ∀ (z : κ × ι → M.W) k, act2 M.W (selectionMatrix R Prod.fst).transpose z k = ∑ i, z (k, i) := fun z k => by
    classical
    simp [arithmeticAction_apply, selectionMatrix, Fintype.sum_prod_type_right]
  simp only [matrixGraph, Sub.mem_map2, Sub.val_finset_inf, Submodule.mem_finsetInf, Finset.mem_univ, forall_const,
    (h _ _).mem_pair_iff, arithmeticAction_fromRows, arithmeticAction_fromCols, arithmeticAction_zero_apply,
        zero_add, arithmeticAction_selection_apply]
  constructor
  · rintro ⟨y, hy, rfl⟩ k
    exact (fibre _ k).trans (Finset.sum_congr rfl fun i _ => hy (k, i))
  · intro hx
    refine ⟨Sum.elim (fun i => x (.inl i)) fun p => f p.1 p.2 (x (.inl p.2)), fun _ => rfl, funext fun k => ?_⟩
    cases k with
    | inl i => rfl
    | inr k => exact (fibre _ k).trans (hx k).symm

theorem exists_projection_graph_of_isCompl {A B : M.Sub Unit} (h : IsCompl A B) : ∃ (Γ : M.Sub (Unit ⊕ Unit)) (e : M.W →ₗ[R] M.W),
    IsGraph Γ e ∧ ∀ w v, v = e w ↔ (fun _ => v) ∈ A.1 ∧ (fun _ => w - v) ∈ B.1 := by
  let Γ : M.Sub (Unit ⊕ Unit) := A.comap2 (selectionMatrix R Sum.inr) ⊓ B.comap2 (selectionMatrix R Sum.inl - selectionMatrix R Sum.inr)
  have mem : ∀ x, x ∈ Γ.1 ↔ x ∘ Sum.inr ∈ A.1 ∧ x ∘ Sum.inl - x ∘ Sum.inr ∈ B.1 := fun x =>
    and_congr Sub.mem_comap_reindex (by rw [SetLike.mem_coe, Sub.mem_comap2, arithmeticAction_sub_apply,
        arithmeticAction_selection_apply, arithmeticAction_selection_apply])
  have total : Γ.map (selectionMatrix R Sum.inl) = ⊤ := top_unique fun y hy => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (h.sup_eq_top.ge hy)
    exact Sub.mem_map_reindex.2 ⟨Sum.elim (a + b) a, (mem _).2 ⟨ha, by simpa using hb⟩, rfl⟩
  have single : Γ ⊓ Sub.comap2 (selectionMatrix R Sum.inl) ⊥ = ⊥ := bot_unique fun x hx => by
    have left : x ∘ Sum.inl = 0 := Sub.mem_comap_reindex.1 hx.2
    obtain ⟨ha, hb⟩ := (mem x).1 hx.1
    have right : x ∘ Sum.inr = 0 := h.inf_eq_bot.le ⟨ha, by simpa [left] using hb⟩
    funext k
    cases k
    exacts [congrFun left _, congrFun right _]
  obtain ⟨e, he⟩ := exists_graph_of_total_single total single
  exact ⟨Γ, e, he, fun w v => (he (Sum.elim (fun _ => w) fun _ => v)).symm.trans (mem _)⟩

end AuxiliaryTheory.SubmoduleGraphs
