/- Reading edition
Uses dimension preservation to transfer norms, Gaussian laws, cone membership and
projective limit equalities, then pulls back block filtration axioms under equal mass.
-/

module
public import P.CoordinateModels.M.ModularEmbeddingConsequences
public import P.Auxiliary.D.DimensionPreservingMapsAndGenerators

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels
open MetricCone PrimeCoordinates FiniteRankModel
variable {p m : ℕ} [Fact p.Prime] {Ω M : FiniteRankModel.{0} (PrimeFieldClosure p)} (φ : Ω.toSubmoduleModel.Hom M.toSubmoduleModel)
  (h : ∀ A : Ω.Sub Unit, size2 (M := M) (φ.app Unit A) = size2 A)

theorem norm_map_filtration (x : Ω.F) : norm2 (mapFiltration φ h x) = norm2 x := by
  rw [norm2, ← FiniteRankModel.isoTransfer_zero φ h, (isometry_isoTransfer φ h).dist_eq, norm2]

theorem gaussian_map_filtration_iff {x : Ω.F} : MatchedGenerated (mapFiltration φ h x) ↔ MatchedGenerated x := by
  rw [MatchedGenerated, MatchedGenerated, FiniteRankModel.isoTransfer_preserves_total, norm_map_filtration]

theorem Cone.mapFiltration {gen : Set Ω.F} {gens4 : Set M.F} (e : ∀ y ∈ gen, mapFiltration φ h y ∈ gens4) {y : Ω.F} (hy : Cone gen y) :
    Cone gens4 (mapFiltration φ h y) := by
  induction hy with
  | gen hy => exact .gen (e _ hy)
  | zero => rw [FiniteRankModel.isoTransfer_zero]; exact .zero
  | box _ _ a b => rw [FiniteRankModel.isoTransfer_add]; exact .box a b
  | smul c _ a => rw [FiniteRankModel.isoTransfer_smul]; exact .smul c a

theorem map_filtration_three_point_family (a b c : Ω.F) :
    (fun v => mapFiltration φ h (threePointFun a b c v)) = threePointFun (mapFiltration φ h a) (mapFiltration φ h b)
        (mapFiltration φ h c) := by
  funext v
  simp only [threePointFun, apply_ite (mapFiltration φ h)]

theorem projective_limit_eq_of_map_eq {N : Finset (OnePoint (PrimeFieldClosure p))} {z z' : OnePoint (PrimeFieldClosure p) → Ω.F}
    (e : projectiveLimit p N (fun v => mapFiltration φ h (z v)) = projectiveLimit p N fun v =>
        mapFiltration φ h (z' v)) : projectiveLimit p N z = projectiveLimit p N z' :=
  LocalModels.ProjectiveFiltration.ext_genericFiber _ _ fun s => (isometry_isoTransfer φ h).injective <| by
    rw [generic_fiber_projective_limit, generic_fiber_projective_limit, ← supportFiberLimit_map,
        ← supportFiberLimit_map, ← generic_fiber_projective_limit, ← generic_fiber_projective_limit, e]

omit [Fact p.Prime] in
theorem admissible_span_of_finite {s : Set (LevelVector p m)} (hs : s.Finite) : isTame (Submodule.span _ s : Condition p m) :=
  .inl (Submodule.fg_span hs)

omit [Fact p.Prime] in
theorem admissible_sheared_block (g : LinearGroup p m) (s : ZMod (p ^ (m + 1))) : isTame (skewLattice g s) :=
    admissible_span_of_finite (Set.toFinite _)

variable {κ : ℝ} {gens3 : Condition p m → Ω.F} {ζ : Condition p m → M.F} (e : ∀ N, isTame N → mapFiltration φ h (gens3 N) = ζ N)
include e

theorem IsModularEmbedding.pull (mass : Ω.mass2 = M.mass2) (z : IsModularEmbedding m κ ζ) : IsModularEmbedding m κ gens3 where
  mass := mass.trans z.mass
  pos := z.pos
  bot := (isometry_isoTransfer φ h).injective (by rw [e _ (.inl Submodule.fg_bot), z.bot, FiniteRankModel.isoTransfer_zero])
  top := (isometry_isoTransfer φ h).injective (by rw [e _ (.inr cofinite_top), z.top, FiniteRankModel.isoTransfer_zero])
  mod N N' a b := (isometry_isoTransfer φ h).injective <| by
    rw [FiniteRankModel.isoTransfer_add, FiniteRankModel.isoTransfer_add, e _ a, e _ b, e _ (a.sup2 b), e _ (a.inf2 b), z.mod N N' a b]
  gram_fg_fg N N' a b := by rw [← FiniteRankModel.gram_mapFiltration φ h, e _ (.inl a), e _ (.inl b), z.gram_fg_fg N N' a b]
  gram_fg_cofinite N N' a b := by rw [← FiniteRankModel.gram_mapFiltration φ h, e _ (.inl a), e _ (.inr b), z.gram_fg_cofinite N N' a b]
  gram_cofinite_cofinite N N' a b := by rw [← FiniteRankModel.gram_mapFiltration φ h, e _ (.inr a), e _ (.inr b),
      z.gram_cofinite_cofinite N N' a b]

theorem map_cone (g : LinearGroup p m) {y : Ω.F} (hy : Cone (gens3 '' {N | Split2 g N}) y) :
    Cone (ζ '' {N | Split2 g N}) (mapFiltration φ h y) :=
  hy.mapFiltration φ h (by rintro _ ⟨N, hN, rfl⟩; exact ⟨N, hN, (e N hN.is_tame).symm⟩)

theorem IsGaussianEmbedding.pull (mass : Ω.mass2 = M.mass2) (z : IsGaussianEmbedding m κ ζ) : IsGaussianEmbedding m κ gens3 where
  toIsModularEmbedding := z.toIsModularEmbedding.pull φ h e mass
  flat g :=
    { zero := .zero
      smul := fun a _ hx => .smul a hx
      box := fun _ hx _ hy => .box hx hy
      add := fun x hx y hy w hw => by
        rw [← FiniteRankModel.gram_mapFiltration φ h, ← FiniteRankModel.gram_mapFiltration φ h w x,
            ← FiniteRankModel.gram_mapFiltration φ h w y, FiniteRankModel.isoTransfer_add]
        exact (z.flat g).add _ (map_cone φ h e g hx) _ (map_cone φ h e g hy) _ (map_cone φ h e g hw) }
  normal g y hy := (gaussian_map_filtration_iff φ h).1 (z.normal g _ (map_cone φ h e g hy))
  base g := by
    refine projective_limit_eq_of_map_eq φ h ?_
    rw [map_filtration_three_point_family, map_filtration_three_point_family, e _ (admissible_sheared_block g 0),
        e _ (admissible_sheared_block g 1), e _ (admissible_span_of_finite (Set.finite_singleton _)),
      e _ (admissible_span_of_finite (Set.finite_singleton _)), e _ (admissible_span_of_finite (Set.finite_singleton _))]
    exact z.base g
  fibre_property g s := by
    refine (isometry_isoTransfer φ h).injective ?_
    rw [← supportFiberLimit_map, map_filtration_three_point_family, FiniteRankModel.isoTransfer_add,
        e _ (admissible_sheared_block g _), e _ (admissible_sheared_block g _),
      e _ (admissible_span_of_finite (Set.finite_singleton _)), e _ (admissible_span_of_finite (Set.finite_singleton _)),
      e _ (admissible_span_of_finite (Set.toFinite _))]
    exact z.fibre_property g s

end AuxiliaryTheory.CoordinateModels
