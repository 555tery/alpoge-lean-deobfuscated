/- Reading edition
Constructs ultraproducts carrying compatible group actions and lifts families of
equivariant dimension maps and embeddings defined on ultrafilter-large sets.
-/

module

public import P.PrimeCoordinates.D.DimensionUltraproductsAndExtensions

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.EquivariantLimits
open MetricCone CompleteCATZeroSpace
variable {K : Type} [Field K] {G : Type} [Group G]
variable {I : Type} {𝒰 : Ultrafilter I}

theorem cls_eq_of_eventually_eq_mass_one {N : I → FiniteRankModel.{0} K} {Ω : FiniteRankModel.{0} K} (U :
    DimensionUltraproduct 𝒰 N Ω) (h : ∀ i, (N i).mass2 = 1) {ι : Type} [Fintype ι]
    {S T : ∀ i, (N i).Sub ι} (e : ∀ᶠ i in (𝒰 : Filter I), S i = T i) : U.cls ι S = U.cls ι T := by
  obtain ⟨V, cls, -⟩ := U.exists_compatible_ultralimit h
  rw [← cls, ← cls]
  exact V.class_eq_of_eventually_eq e

structure EquivariantUltraproduct (𝒰 : Ultrafilter I) (O : I → AdmissibleData K G) (P :
    AdmissibleData K G) extends DimensionUltraproduct 𝒰 (fun i => (O i).M) P.M where
  act : ∀ g ι [Fintype ι] A, (P.a.hom g).app ι (cls ι A) = cls ι fun i => ((O i).a.hom g).app ι (A i)

theorem exists_equivariant_ultraproduct (𝒰 : Ultrafilter I) (O : I → AdmissibleData K G) : ∃ P,
    Nonempty (EquivariantUltraproduct 𝒰 O P) := by
  have one : ∀ i, (O i).M.mass2 = 1 := fun i => (O i).one
  obtain ⟨Ω, ⟨U⟩⟩ := exists_dimension_ultraproduct 𝒰 (fun i => (O i).M) one
  obtain ⟨a, ha⟩ := U.exists_lifted_group_action one (fun _ => ⊤) (fun _ => .of_forall fun _ => trivial)
    fun i => (O i).a.comp (Subgroup.subtype ⊤)
  exact ⟨⟨Ω, a, U.mass2 one⟩, ⟨⟨U, fun g ι _ A => (ha g ι A _ (.of_forall fun _ => ⟨trivial, rfl⟩)).symm⟩⟩⟩

theorem reduction_baseChange {α : I → Type*} [∀ i, Nonempty (α i)] (s : Set I) (f : ∀ i ∈ s, α i) :
    ∃ F : ∀ i, α i, ∀ i (hi : i ∈ s), F i = f i hi := by
  classical exact ⟨fun i => if hi : i ∈ s then f i hi else Classical.arbitrary _, fun i hi => dite_eq_left hi⟩

namespace EquivariantUltraproduct
variable {O : I → AdmissibleData K G} {P : AdmissibleData K G} (U : EquivariantUltraproduct 𝒰 O P)

theorem class_eq_of_eventually_eq {ι : Type} [Fintype ι] {S T : ∀ i, (O i).M.Sub ι} (e : ∀ᶠ i in (𝒰 : Filter I), S i = T i) :
    U.cls ι S = U.cls ι T := cls_eq_of_eventually_eq_mass_one U.toDimensionUltraproduct (fun i => (O i).one) e

theorem equivariant_of_class_representatives {Q : AdmissibleData K G} {s : Set I} {ι : Type} [Fintype ι]
    (f : ∀ i ∈ s, Q.M.Sub ι → (O i).M.Sub ι) (Φ : Q.M.Sub ι → P.M.Sub ι)
    (hΦ : ∀ A (T : ∀ i, (O i).M.Sub ι), (∀ i (hi : i ∈ s), T i = f i hi A) → Φ A = U.cls ι T) (g : G)
    (hf : ∀ i hi A, f i hi ((Q.a.hom g).app ι A) = ((O i).a.hom g).app ι (f i hi A)) (A : Q.M.Sub ι) :
    Φ ((Q.a.hom g).app ι A) = (P.a.hom g).app ι (Φ A) := by
  obtain ⟨T, hT⟩ := reduction_baseChange (α := fun i => (O i).M.Sub ι) s fun i hi => f i hi A
  rw [hΦ A T hT, U.act]
  exact hΦ _ _ fun i hi => by rw [hT i hi, hf]

theorem exists_equivariant_dimension_map {Q : AdmissibleData K G} {s : Set I} (hs : s ∈ 𝒰) (d : ∀ i ∈ s,
    EquivariantDimensionMap Q.a (O i).a) :
    ∃ D : EquivariantDimensionMap Q.a P.a, ∀ (x : Q.M.F) (y : ∀ i, (O i).M.F), (∀ i (hi : i ∈ s), y i = (d i hi).toFiltration3 x) →
      IsFlatAt 𝒰 y ∧ D.toFiltration3 x = U.lim y := by
  obtain ⟨D, inducedMap, toFiltration3⟩ := U.toDimensionUltraproduct.exists_pushforward (fun i =>
      (O i).one) s hs fun i hi => (d i hi).toDimensionPreservingMap
  exact ⟨⟨D, fun g ι _ => U.equivariant_of_class_representatives (fun i hi => (d i hi).inducedMap ι) (D.inducedMap ι) (inducedMap ι) g
    fun i hi => (d i hi).hEquivariant g ι⟩, toFiltration3⟩
end EquivariantUltraproduct

theorem lift_dimension_preserving_homs {M Ω : FiniteRankModel.{0} K} {N : I → FiniteRankModel.{0} K} (U :
    DimensionUltraproduct 𝒰 N Ω) (h : ∀ i, (N i).mass2 = 1) {s : Set I}
    (hs : s ∈ 𝒰) (φ : ∀ i ∈ s, M.toSubmoduleModel.Hom (N i).toSubmoduleModel)
    (hφ : ∀ i hi ι [Fintype ι] (S : M.Sub ι), FiniteRankModel.size2 (M := N i) ((φ i hi).app ι S) = FiniteRankModel.size2 S) :
    ∃ (Φ : M.toSubmoduleModel.Hom Ω.toSubmoduleModel) (hΦ : ∀ ι [Fintype ι] (S : M.Sub ι), FiniteRankModel.size2 (M :=
        Ω) (Φ.app ι S) = FiniteRankModel.size2 S),
      (∀ ι [Fintype ι] (S : M.Sub ι) (T : ∀ i, (N i).Sub ι), (∀ i (hi : i ∈ s), T i = (φ i hi).app ι S) →
        Φ.app ι S = U.cls ι T) ∧
      ∀ (x : M.F) (y : ∀ i, (N i).F), (∀ i (hi : i ∈ s), y i = FiniteRankModel.mapFiltration (φ i hi) (hφ i hi Unit) x) →
        IsFlatAt 𝒰 y ∧ FiniteRankModel.mapFiltration Φ (hΦ Unit) x = U.lim y := by
  obtain ⟨Φ, hΦ⟩ := U.exists_complex_curve_evaluation h s hs φ hφ
  refine ⟨Φ, fun ι _ S => (hΦ ι S).1, fun ι _ S => (hΦ ι S).2, fun x y e => ?_⟩
  have hyFilter : IsFlatAt 𝒰 y := Filtration2.uniformlyApproximableAlong.of_eventually_const_measure (μ :=
      x.extendedGroupLaw) (mem_of_superset hs fun i hi => by
    rw [Set.mem_ofPred_eq, e i hi, FiniteRankModel.isoTransfer_preserves_total])
  refine ⟨hyFilter, Filtration2.ext (funext fun t => ?_)⟩
  rw [U.ultraproduct_step y hyFilter, Filtration2.left]
  exact biInf_congr fun r _ => (hΦ Unit (x.step r)).2 _ fun i hi => by rw [e i hi]; rfl

theorem EquivariantUltraproduct.exists_equivariant_embedding {O : I → AdmissibleData K G} {P Q : AdmissibleData K G}
    (U : EquivariantUltraproduct 𝒰 O P) {s : Set I} (hs : s ∈ 𝒰)
    (j : ∀ i ∈ s, EquivariantEmbedding Q.a (O i).a) : ∃ J : EquivariantEmbedding Q.a P.a,
      (∀ ι [Fintype ι] (S : Q.M.Sub ι) (T : ∀ i, (O i).M.Sub ι), (∀ i (hi : i ∈ s), T i = (j i hi).hom.app ι S) →
        J.hom.app ι S = U.cls ι T) ∧
      ∀ (x : Q.M.F) (y : ∀ i, (O i).M.F), (∀ i (hi : i ∈ s), y i = (j i hi).toFiltration3 x) →
        IsFlatAt 𝒰 y ∧ J.toFiltration3 x = U.lim y := by
  obtain ⟨Φ, size2, app, toFiltration3⟩ := lift_dimension_preserving_homs U.toDimensionUltraproduct (fun i =>
      (O i).one) hs (fun i hi => (j i hi).hom)
    fun i hi => (j i hi).size2
  exact ⟨⟨Φ, size2, fun g ι _ => U.equivariant_of_class_representatives (fun i hi => (j i hi).hom.app ι) (Φ.app ι) (app ι) g
    fun i hi => (j i hi).hEquivariant g ι⟩, app, toFiltration3⟩

theorem exists_flat_map_of_eventually_conjugate {O P : AdmissibleData K G} (U : EquivariantUltraproduct 𝒰 (fun _ =>
    O) P) (c : I → G) (ρ : G →* G)
    (hc : ∀ g, ∀ᶠ n in (𝒰 : Filter I), c n * g * (c n)⁻¹ = ρ g) :
    ∃ j : EquivariantEmbedding O.a (P.a.comp ρ), ∀ x, IsFlatAt 𝒰 (N := fun _ => O.M) (fun n => O.a.toFiltration3 (c n) x) ∧
      j.toFiltration3 x = U.lim fun n => O.a.toFiltration3 (c n) x := by
  obtain ⟨Φ, size2, app, toFiltration3⟩ := lift_dimension_preserving_homs U.toDimensionUltraproduct (fun _ =>
      O.one) univ_mem (fun n _ => O.a.hom (c n))
    fun n _ => O.a.size2 (c n)
  refine ⟨⟨Φ, size2, fun g ι _ A => ?_⟩, fun x => toFiltration3 x _ fun _ _ => rfl⟩
  rw [app ι _ _ fun _ _ => rfl, app ι A _ fun _ _ => rfl]
  refine (U.class_eq_of_eventually_eq ?_).trans (U.act (ρ g) ι _).symm
  filter_upwards [hc g] with n hn
  rw [← O.a.mul, ← O.a.mul, ← hn, inv_mul_cancel_right]

end AuxiliaryTheory.PrimeCoordinates.EquivariantLimits
