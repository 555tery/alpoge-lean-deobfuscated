/- Reading edition
Relates endomorphism images and graphs to dimension, computes graph distance from the rank
of the difference and establishes completeness for rank-Cauchy sequences.
-/

module

public import P.Auxiliary.R.RelativeMeasureAndDimensionIdentities

@[expose] public section

open Filter Topology
noncomputable section
namespace AuxiliaryTheory.EndomorphismTheory
universe u
open SubmoduleModel SubmoduleModel.Sub FiniteRankModel

section Elements
variable {R : Type} [CommRing R] {M : SubmoduleModel.{u} R} {ι : Type} [Fintype ι]

theorem map_end_mono (f : M.endomorphismAlgebra) {A B : M.Sub ι} (h : A ≤ B) : A.mapEnd f ≤ B.mapEnd f :=
  (gc_mapEnd_comapEnd f).monotone_l h

theorem endoMap_neg (f : M.endomorphismAlgebra) (A : M.Sub ι) : A.mapEnd (-f) = A.mapEnd f := by
  have le : ∀ g : M.endomorphismAlgebra, A.mapEnd (-g) ≤ A.mapEnd g := by
    rintro g _ ⟨x, hx, rfl⟩
    exact (A.mapEnd g).1.neg_mem ⟨x, hx, rfl⟩
  exact le_antisymm (le f) (by simpa using le (-f))

theorem endoMap_mul_top_le (f g : M.endomorphismAlgebra) : (⊤ : M.Sub ι).mapEnd (f * g) ≤ (⊤ : M.Sub ι).mapEnd f := by
  rw [mapEnd_mul]
  exact map_end_mono f le_top

theorem endoMap_top_eq_bot_iff {f : M.endomorphismAlgebra} : (⊤ : M.Sub Unit).mapEnd f = ⊥ ↔ f = 0 := by
  refine ⟨fun h => Subtype.ext (LinearMap.ext fun w => ?_), fun h => h ▸ mapEnd_zero ⊤⟩
  exact congrFun (mem_bot2.1 (h.le ⟨fun _ => w, trivial, rfl⟩)) ()

theorem endo_map_top_eq_pow (f : M.endomorphismAlgebra) : (⊤ : M.Sub ι).mapEnd f = ((⊤ : M.Sub Unit).mapEnd f).pow ι := by
  rw [← mapEnd_pow, pow_top]

theorem idempotent_fixes_image_coord {e : M.endomorphismAlgebra} (he : e * e = e) {x : ι → M.W} (hx : x ∈ ((⊤ : M.Sub ι).mapEnd e).1)
    (i : ι) : e.1 (x i) = x i := by
  obtain ⟨y, -, rfl⟩ := hx
  exact LinearMap.congr_fun (congrArg Subtype.val he) (y i)

theorem mul_zero_annihilates_image_coord {e e' : M.endomorphismAlgebra} (h : e * e' = 0) {x : ι → M.W}
    (hx : x ∈ ((⊤ : M.Sub ι).mapEnd e').1) (i : ι) : e.1 (x i) = 0 := by
  obtain ⟨y, -, rfl⟩ := hx
  exact LinearMap.congr_fun (congrArg Subtype.val h) (y i)

theorem orthogonal_idempotent_images {e e' : M.endomorphismAlgebra} (he : e * e = e) (hOneLeE4 : e' * e' = e') (h : e * e' = 0)
    (h' : e' * e = 0) : (⊤ : M.Sub ι).mapEnd (e + e') = (⊤ : M.Sub ι).mapEnd e ⊔ (⊤ : M.Sub ι).mapEnd e' ∧
      (⊤ : M.Sub ι).mapEnd e ⊓ (⊤ : M.Sub ι).mapEnd e' = ⊥ := by
  refine ⟨le_antisymm (mapEnd_add_le e e' ⊤) (sup_le ?_ ?_), bot_unique fun x hx => mem_bot2.2 (funext fun i => ?_)⟩
  · simpa only [add_mul, he, h', add_zero] using endoMap_mul_top_le (ι := ι) (e + e') e
  · simpa only [add_mul, hOneLeE4, h, zero_add] using endoMap_mul_top_le (ι := ι) (e + e') e'
  · exact (idempotent_fixes_image_coord he hx.1 i).symm.trans (mul_zero_annihilates_image_coord h hx.2 i)

theorem inf_endo_ker_eq_bot_of_injective {f : M.endomorphismAlgebra} (hf : Function.Injective f.1) (A : M.Sub ι) :
    A ⊓ comapEnd f ⊥ = ⊥ :=
  bot_unique fun _ hx => mem_bot2.2 <| funext fun i =>
    hf ((congrFun (mem_bot2.1 (mem_comapEnd.1 hx.2)) i).trans (map_zero f.1).symm)

theorem exists_endo_of_total_single_valued (Γ : M.Sub (Unit ⊕ Unit)) (total : ∀ w, ∃ x ∈ Γ.1, x (.inl ()) = w)
    (single : ∀ x ∈ Γ.1, x (.inl ()) = 0 → x (.inr ()) = 0) :
    ∃ f : M.endomorphismAlgebra, ∀ x, x ∈ Γ.1 ↔ x (.inr ()) = f.1 (x (.inl ())) := by
  choose p mem fst using total
  have value : ∀ x ∈ Γ.1, x (.inr ()) = p (x (.inl ())) (.inr ()) := fun x hx =>
    sub_eq_zero.1 (single _ (Γ.1.sub_mem hx (mem _)) (sub_eq_zero.2 (fst _).symm))
  let f : M.W →ₗ[R] M.W :=
    { toFun w := p w (.inr ())
      map_add' v w := by
        have := value _ (Γ.1.add_mem (mem v) (mem w))
        rw [Pi.add_apply, Pi.add_apply, fst, fst] at this
        exact this.symm
      map_smul' c w := by
        have := value _ (Γ.1.smul_mem c (mem w))
        rw [Pi.smul_apply, Pi.smul_apply, fst] at this
        exact this.symm }
  have graph : ∀ x, x ∈ Γ.1 ↔ x (.inr ()) = f (x (.inl ())) := fun x => ⟨value x, fun h => by
    have hXEqParam : x = p (x (.inl ())) := funext fun
      | .inl () => (fst _).symm
      | .inr () => h
    exact hXEqParam ▸ mem _⟩
  exact ⟨⟨f, Γ.1, Γ.2, graph⟩, graph⟩

theorem map_fst_graph (f : M.endomorphismAlgebra) : (evalGraphClosure f).map (selectionMatrix R Sum.inl) = (⊤ : M.Sub Unit) :=
  top_unique fun y _ => mem_map_reindex.2 ⟨Sum.elim y fun _ => f.1 (y ()), mem_endGraph.2 rfl, rfl⟩

theorem map_graph_inf_eq_ker_sub (f g : M.endomorphismAlgebra) :
    (evalGraphClosure f ⊓ evalGraphClosure g).map (selectionMatrix R Sum.inl) = (⊥ : M.Sub Unit).comapEnd (f - g) := by
  refine Sub.ext fun y => mem_map_reindex.trans ⟨?_, fun hy => ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact mem_bot2.2 (funext fun _ => sub_eq_zero.2 ((mem_endGraph.1 hx.1).symm.trans (mem_endGraph.1 hx.2)))
  · exact ⟨Sum.elim y fun _ => f.1 (y ()), ⟨mem_endGraph.2 rfl, mem_endGraph.2
      (sub_eq_zero.1 (congrFun (mem_bot2.1 (mem_comapEnd.1 hy)) ()))⟩, rfl⟩
end Elements

section DimensionTheory2
variable {R : Type} [CommRing R] {M : FiniteRankModel.{u} R} {ι : Type} [Fintype ι]

theorem dim_sup_le_add (A B : M.Sub ι) : size2 (A ⊔ B) ≤ size2 A + size2 B := by
  linarith [dim_sup_add_dim_inf A B, dim_nonneg (A ⊓ B)]

theorem dim_endoMap_le (f : M.toSubmoduleModel.endomorphismAlgebra) (S : M.Sub ι) : size2 (M := M) (S.mapEnd f) ≤ size2 S := by
  linarith [dim_eq_endo_add_ker f S, dim_nonneg (M := M) (S ⊓ comapEnd f ⊥)]

theorem dim_endo_map_of_injective {f : M.toSubmoduleModel.endomorphismAlgebra} (hf : Function.Injective f.1) (S : M.Sub ι) :
    size2 (M := M) (S.mapEnd f) = size2 S := by
  rw [dim_eq_endo_add_ker f S, inf_endo_ker_eq_bot_of_injective hf, dim_bot, add_zero]

theorem exists_endo_of_graph_dimensions (Γ : M.Sub (Unit ⊕ Unit)) (h₁ : size2 (Γ.map (selectionMatrix R Sum.inl) : M.Sub Unit) = M.mass2)
    (h₂ : size2 Γ = M.mass2) : ∃ f : M.toSubmoduleModel.endomorphismAlgebra, ∀ x, x ∈ Γ.1 ↔ x (.inr ()) = f.1 (x (.inl ())) := by
  have jet_block_map_eq_top : (Γ.map (selectionMatrix R Sum.inl) : M.Sub Unit) = ⊤ :=
      CompleteValuedLattice.eq_top_of_total_le (L := M.Sub Unit) h₁.ge
  have split := dim_eq_map_add_ker (selectionMatrix R (Sum.inl : Unit → Unit ⊕ Unit)) Γ
  have ker : Γ ⊓ Sub.comap2 (selectionMatrix R Sum.inl) (⊥ : M.Sub Unit) = ⊥ :=
    CompleteValuedLattice.eq_bot_of_val_nonpos (L := M.Sub (Unit ⊕ Unit)) (by rw [val_eq_dim]; linarith)
  refine exists_endo_of_total_single_valued Γ (fun w => ?_) fun x hx h => ?_
  · obtain ⟨x, hx, e⟩ := mem_map_reindex.1 (jet_block_map_eq_top.ge (mem_top2 fun _ => w))
    exact ⟨x, hx, congrFun e ()⟩
  · exact congrFun (mem_bot2.1 (ker.le ⟨hx, mem_comap_reindex.2 (mem_bot2.2 (funext fun _ => h))⟩)) _

theorem dim_map_fst_of_le_graph {f : M.toSubmoduleModel.endomorphismAlgebra} {G : M.Sub (Unit ⊕ Unit)} (h : G ≤ evalGraphClosure f) :
    size2 (G.map (selectionMatrix R Sum.inl) : M.Sub Unit) = size2 G := by
  have ker : G ⊓ Sub.comap2 (selectionMatrix R Sum.inl) (⊥ : M.Sub Unit) = ⊥ := bot_unique fun x hx => by
    have fst : x (.inl ()) = 0 := congrFun (mem_bot2.1 (mem_comap_reindex.1 hx.2)) ()
    refine mem_bot2.2 (funext fun
      | .inl () => fst
      | .inr () => by rw [mem_endGraph.1 (h hx.1), fst, map_zero]; rfl)
  rw [dim_eq_map_add_ker (selectionMatrix R (Sum.inl : Unit → Unit ⊕ Unit)) G, ker, dim_bot, add_zero]

theorem dim_graph_eq_dim_comap (f : M.toSubmoduleModel.endomorphismAlgebra) : size2 (M := M) (evalGraphClosure f) = M.mass2 := by
  rw [← dim_map_fst_of_le_graph le_rfl, map_fst_graph, FiniteRankModel.mass2]

theorem dist_graph_eq_twice_rank_sub (f g : M.toSubmoduleModel.endomorphismAlgebra) : ValuedLattice.dist2 (L :=
    M.Sub (Unit ⊕ Unit)) (evalGraphClosure f) (evalGraphClosure g) =
    2 * size2 ((⊤ : M.Sub Unit).mapEnd (f - g) : M.Sub Unit) := by
  have meet := dim_map_fst_of_le_graph (M := M) (inf_le_left : evalGraphClosure f ⊓ evalGraphClosure g ≤ evalGraphClosure f)
  have hGraphDimSupInf := dim_sup_add_dim_inf (M := M) (evalGraphClosure f) (evalGraphClosure g)
  have rank := dim_eq_endo_add_ker (f - g) (⊤ : M.Sub Unit)
  rw [map_graph_inf_eq_ker_sub] at meet
  rw [dim_graph_eq_dim_comap, dim_graph_eq_dim_comap, FiniteRankModel.mass2] at hGraphDimSupInf
  rw [top_inf_eq] at rank
  rw [ValuedLattice.dist2, val_eq_dim, val_eq_dim]
  linarith

theorem rel_map_le_dim_sub_add (f g : M.toSubmoduleModel.endomorphismAlgebra) (S : M.Sub ι) :
    ValuedLattice.rel (S.mapEnd f : M.Sub ι) (S.mapEnd g) ≤
    Fintype.card ι * size2 ((⊤ : M.Sub Unit).mapEnd (f - g) : M.Sub Unit) := by
  have le : S.mapEnd f ≤ S.mapEnd g ⊔ (⊤ : M.Sub ι).mapEnd (f - g) := by
    have := mapEnd_add_le g (f - g) S
    rw [add_sub_cancel] at this
    exact this.trans (sup_le_sup_left (map_end_mono _ le_top) _)
  have := (dim_mono (M := M) (sup_le le le_sup_left)).trans (dim_sup_le_add _ _)
  rw [endo_map_top_eq_pow, dim_pow] at this
  rw [ValuedLattice.rel_eq_val_sup_sub, val_eq_dim, val_eq_dim]
  linarith

theorem exists_limit_of_cauchy (f : ℕ → M.toSubmoduleModel.endomorphismAlgebra)
    (h : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, size2 (Sub.mapEnd (f m - f n) (⊤ : M.Sub Unit)) < ε) :
    ∃ g : M.toSubmoduleModel.endomorphismAlgebra, Tendsto (fun n => size2 (Sub.mapEnd (f n - g) (⊤ : M.Sub Unit))) atTop (𝓝 0) := by
  obtain ⟨Γ, lim⟩ := ValuedLattice.exists_limit_of_cauchy (L := M.Sub (Unit ⊕ Unit)) (fun n => evalGraphClosure (f n)) fun ε hε =>
    (h _ (half_pos hε)).imp fun N hN m hm n hn => by linarith [dist_graph_eq_twice_rank_sub (f m) (f n), hN m hm n hn]
  have length : size2 Γ = M.mass2 := by
    refine (abs_sub_nonpos.1 (ge_of_tendsto' lim fun n => ?_)).symm
    simpa only [val_eq_dim, dim_graph_eq_dim_comap] using ValuedLattice.abs_val_sub_le_valDist (L := M.Sub _) (evalGraphClosure (f n)) Γ
  have jet_block_map_eq_top : size2 (Γ.map (selectionMatrix R Sum.inl) : M.Sub Unit) = M.mass2 := by
    refine (abs_sub_nonpos.1 (ge_of_tendsto' lim fun n => le_trans ?_ (dist_map_le2 (selectionMatrix R Sum.inl) _ Γ))).symm
    rw [map_fst_graph]
    exact ValuedLattice.abs_val_sub_le_valDist (L := M.Sub Unit) ⊤ (Γ.map (selectionMatrix R Sum.inl))
  obtain ⟨g, hg⟩ := exists_endo_of_graph_dimensions Γ jet_block_map_eq_top length
  obtain rfl : Γ = evalGraphClosure g := Sub.ext fun x => (hg x).trans mem_endGraph.symm
  simp only [dist_graph_eq_twice_rank_sub] at lim
  exact ⟨g, by simpa using lim.const_mul 2⁻¹⟩
end DimensionTheory2

end AuxiliaryTheory.EndomorphismTheory
