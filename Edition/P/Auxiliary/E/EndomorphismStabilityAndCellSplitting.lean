/- Reading edition
Characterizes splitting by idempotent endomorphisms, extends invariance from generators to
their metric closure, and establishes a projection compatibility result for filtrations.
-/

module

public import P.Auxiliary.E.EndomorphismRankAndFiltrationSplittings
public import P.Auxiliary.S.SubsystemGeneratedByClosure
public import P.AdditionalResults.P.PairedImportBundleE
public import P.Auxiliary.F.FiltrationInnerProductLayerCake

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u

namespace SubmoduleModel
variable {R : Type} [CommRing R] {M : SubmoduleModel.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem Sub.map_end_mono (f : M.endomorphismAlgebra) {A B : M.Sub ι} (h : A ≤ B) : A.mapEnd f ≤ B.mapEnd f :=
  Submodule.map_mono h

def Sub.BoundedTensorSublattice (f : Module.End R M.W) (S : M.Sub ι) : Prop := ∀ x ∈ S.1, (fun i => f (x i)) ∈ S.1

omit [Fintype κ] in
theorem arithmetic_action_map_end (f : Module.End R M.W) (t : Matrix κ ι R) (x : ι → M.W) :
    act2 M.W t (fun i => f (x i)) = fun k => f (act2 M.W t x k) := by
  funext k
  simp [arithmeticAction_apply]

theorem Generated.bounded_images_form_sublattice {𝒰 : Set (M.Sub Unit)} {f : Module.End R M.W} (h : ∀ U ∈ 𝒰,
    U.BoundedTensorSublattice f) {S : M.Sub ι}
    (hS : Generated 𝒰 ι S) : S.BoundedTensorSublattice f := by
  induction hS with
  | gen hU => exact h _ hU
  | bot =>
    intro x hx
    rw [Sub.mem_bot2.1 hx, Sub.mem_bot2]
    exact funext fun _ => map_zero f
  | inf _ _ a b => exact fun x hx => ⟨a x hx.1, b x hx.2⟩
  | sup _ _ a b =>
    intro x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Sub.mem_sup2.1 hx
    exact Sub.mem_sup2.2 ⟨_, a y hy, _, b z hz, funext fun _ => (map_add f _ _).symm⟩
  | map t _ a =>
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, a x hx, arithmetic_action_map_end f t x⟩
  | comap t _ a =>
    intro x hx
    rw [Sub.mem_comap2, arithmetic_action_map_end]
    exact a _ hx

theorem Sub.split_iff_stable_of_idempotent {e : M.endomorphismAlgebra} (he : e * e = e) (S : M.Sub ι) :
    S = (S ⊓ Sub.mapEnd e ⊤) ⊔ (S ⊓ Sub.mapEnd (1 - e) ⊤) ↔ S.BoundedTensorSublattice e.1 := by
  have idem : ∀ w, e.1 (e.1 w) = e.1 w := fun w => LinearMap.congr_fun (congrArg Subtype.val he) w
  constructor
  · intro h x hx
    rw [h] at hx
    obtain ⟨_, ⟨hy, y, -, rfl⟩, _, ⟨-, z, -, rfl⟩, rfl⟩ := Sub.mem_sup2.1 hx
    exact Set.mem_of_eq_of_mem (funext fun i => by simp [idem]) hy
  · intro h
    refine le_antisymm (fun x hx => ?_) (sup_le inf_le_left inf_le_left)
    exact Sub.mem_sup2.2 ⟨fun i => e.1 (x i), ⟨h x hx, x, trivial, rfl⟩,
      fun i => (1 - e).1 (x i), ⟨S.1.sub_mem hx (h x hx), x, trivial, rfl⟩, funext fun i => by simp⟩
end SubmoduleModel

namespace FiniteRankModel
open MetricCone SubmoduleModel
variable {R : Type} [CommRing R] {M N : FiniteRankModel.{u} R} {ι : Type} [Fintype ι]

theorem dimension_map_end_of_injective {f : M.toSubmoduleModel.endomorphismAlgebra} (hf : Function.Injective f.1) (S : M.Sub Unit) :
    size2 (S.mapEnd f : M.Sub Unit) = size2 S := by
  obtain ⟨Γ, hΓ, mem⟩ := f.2
  let G : M.Sub (Unit ⊕ Unit) := ⟨Γ, hΓ⟩ ⊓ S.comap2 (selectionMatrix R Sum.inl)
  have hG : ∀ x, x ∈ G.1 ↔ x (.inr ()) = f.1 (x (.inl ())) ∧ (fun _ : Unit => x (.inl ())) ∈ S.1 := fun x =>
    and_congr (mem x) Sub.mem_comap_reindex
  have left : G.map (selectionMatrix R Sum.inl) = S := Sub.ext fun y => Sub.mem_map_reindex.trans
    ⟨fun ⟨x, hx, e⟩ => e ▸ ((hG x).1 hx).2, fun hy => ⟨Sum.elim y fun _ => f.1 (y ()), (hG _).2 ⟨rfl, hy⟩, rfl⟩⟩
  have right : G.map (selectionMatrix R Sum.inr) = S.mapEnd f := Sub.ext fun y => Sub.mem_map_reindex.trans
    ⟨fun ⟨x, hx, e⟩ => ⟨_, ((hG x).1 hx).2, e ▸ funext fun _ => ((hG x).1 hx).1.symm⟩,
      fun ⟨z, hz, e⟩ => ⟨Sum.elim z y, (hG _).2 ⟨(congrFun e ()).symm, hz⟩, rfl⟩⟩
  have zero : ∀ x ∈ G.1, x (.inl ()) = 0 → x = 0 := fun x hx h => funext fun
    | .inl () => h
    | .inr () => by rw [((hG x).1 hx).1, h, map_zero]; rfl
  have hInfLeft : G ⊓ Sub.comap2 (selectionMatrix R Sum.inl) (⊥ : M.Sub Unit) = ⊥ := le_bot_iff.1 fun x hx =>
    zero x hx.1 (congrFun (Sub.mem_bot2.1 (Sub.mem_comap_reindex.1 hx.2)) ())
  have hInfRight : G ⊓ Sub.comap2 (selectionMatrix R Sum.inr) (⊥ : M.Sub Unit) = ⊥ := le_bot_iff.1 fun x hx =>
    zero x hx.1 (hf (((hG x).1 hx.1).1.symm.trans
      ((congrFun (Sub.mem_bot2.1 (Sub.mem_comap_reindex.1 hx.2)) ()).trans (map_zero f.1).symm)))
  have h₁ := dim_eq_map_add_ker (selectionMatrix R Sum.inl) G
  have h₂ := dim_eq_map_add_ker (selectionMatrix R Sum.inr) G
  rw [left, hInfLeft] at h₁
  rw [right, hInfRight] at h₂
  linarith

theorem exists_isometry_fixed_iff_stable {f : M.toSubmoduleModel.endomorphismAlgebra} (hf : Function.Bijective f.1) :
    ∃ φ : M.F → M.F, Isometry φ ∧
    ∀ y, φ y = y ↔ ∀ a, (y.step a).BoundedTensorSublattice f.1 := by
  have top : Sub.mapEnd f (⊤ : M.Sub Unit) = ⊤ := top_le_iff.1 fun y _ => by
    obtain ⟨w, hw⟩ := hf.2 (y ())
    exact ⟨fun _ => w, trivial, funext fun _ => hw⟩
  have inf : ∀ A B : M.Sub Unit, Sub.mapEnd f (A ⊓ B) = A.mapEnd f ⊓ B.mapEnd f := fun A B =>
    Subtype.ext (Submodule.map_inf _ fun x y e => funext fun i => hf.1 (congrFun e i))
  let F : M.Sub Unit →o M.Sub Unit := ⟨Sub.mapEnd f, fun _ _ => Sub.map_end_mono f⟩
  refine ⟨Filtration2.map2 F (dimension_map_end_of_injective hf.1) top,
      Isometry.of_dist_eq (Filtration2.dist_map_of_preserves_inf F _ top inf), fun y => ⟨?_, ?_⟩⟩
  · intro h a x hx
    rw [← h]
    exact ⟨x, hx, rfl⟩
  · intro h
    refine Filtration2.ext (funext fun a => eq_of_le_of_dim_le ?_ (dimension_map_end_of_injective hf.1 _).ge)
    rintro _ ⟨x, hx, rfl⟩
    exact h a x hx

section approxClosure
variable {𝒰 𝒰' : Set (M.Sub Unit)} {𝒱 : Set (N.Sub Unit)}

theorem generated_mem_closure {S : M.Sub ι} (h : Generated 𝒰 ι S) : S ∈ M.approxClosure 𝒰 ι := fun ε hε =>
    ⟨S, h, by rwa [ValuedLattice.valDist_self]⟩

theorem mem_closure_of_approx {S : M.Sub ι} (h : ∀ ε > 0, ∃ T ∈ M.approxClosure 𝒰 ι, ValuedLattice.dist2 S T < ε) :
    S ∈ M.approxClosure 𝒰 ι := fun ε hε => by
  obtain ⟨T, hT, h₁⟩ := h _ (half_pos hε)
  obtain ⟨B, hB, h₂⟩ := hT _ (half_pos hε)
  exact ⟨B, hB, by linarith [ValuedLattice.valDist_triangle S T B]⟩

theorem generated_closure_mono (h : 𝒰 ⊆ 𝒰') : M.approxClosure 𝒰 ι ⊆ M.approxClosure 𝒰' ι := fun _ hS ε hε =>
  (hS ε hε).imp fun _ hB => ⟨hB.1.mono fun _ hU => .gen (h hU), hB.2⟩

variable {φ : M.toSubmoduleModel.Hom N.toSubmoduleModel} (hφ : ∀ S : M.Sub ι, size2 (M := N) (φ.app ι S) = size2 S)
include hφ

theorem dist_app_le (S T : M.Sub ι) : ValuedLattice.dist2 (L := N.Sub ι) (φ.app ι S) (φ.app ι T) ≤ ValuedLattice.dist2 S T :=
  ValuedLattice.valDist_map_le (L := M.Sub ι) (L' := N.Sub ι) (fun _ _ => φ.mono) hφ S T

theorem app_mem_generated_closure (h : ∀ U ∈ 𝒰, φ.app Unit U ∈ 𝒱) {S : M.Sub ι} (hS : S ∈ M.approxClosure 𝒰 ι) :
    φ.app ι S ∈ N.approxClosure 𝒱 ι :=
  fun ε hε => (hS ε hε).elim fun B hB =>
    ⟨_, φ.generated_app (fun U hU => .gen (h U hU)) hB.1, (dist_app_le hφ S B).trans_lt hB.2⟩
end approxClosure

theorem app_eq_of_fix_generators {𝒰 : Set (M.Sub Unit)} {φ : M.toSubmoduleModel.Hom M.toSubmoduleModel} (hφ :
    ∀ S : M.Sub ι, size2 (φ.app ι S) = size2 S)
    (h : ∀ U ∈ 𝒰, φ.app Unit U = U) {S : M.Sub ι} (hS : S ∈ M.approxClosure 𝒰 ι) : φ.app ι S = S := by
  refine ValuedLattice.eq_of_valDist_eq_zero (L := M.Sub ι) (le_antisymm (le_of_forall_pos_le_add fun ε hε =>
      ?_) (ValuedLattice.valDist_nonneg _ _))
  obtain ⟨B, hB, hd⟩ := hS _ (half_pos hε)
  have fix : φ.app ι B = B := φ.app_eq_of_eq_on_generators (ψ := Hom.id2 _) h hB
  have h₁ := dist_app_le hφ S B
  have h₂ := ValuedLattice.valDist_triangle (L := M.Sub ι) (φ.app ι S) B S
  rw [fix] at h₁
  rw [ValuedLattice.valDist_comm B S] at h₂
  linarith

section CancelsOnSteps
variable {x x' : M.F} (h : Filtration2.IsOpposite x x') (hm : x.mean2 = 0)
include h hm

theorem exists_idempotents_cell_split_iff : ∃ E : Set M.toSubmoduleModel.endomorphismAlgebra, (∀ e ∈ E, e * e = e) ∧
    ∀ S : M.Sub Unit, Filtration2.IsCellSplit x x' S ↔ ∀ e ∈ E, S.BoundedTensorSublattice e.1 := by
  choose e he h₁ h₂ using exists_idempotent_of_opposite h
  refine ⟨{f | ∃ a ha, e a ha = f}, ?_, fun S => ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact he a ha
  · rw [compatible_iff_inner_add_eq_zero h hm]
    constructor
    · rintro hS _ ⟨a, ha, rfl⟩
      rw [← Sub.split_iff_stable_of_idempotent (he a ha), h₁, h₂]
      exact hS a ha
    · intro hS a ha
      rw [← h₁ a ha, ← h₂ a ha]
      exact (Sub.split_iff_stable_of_idempotent (he a ha) S).2 (hS _ ⟨a, ha, rfl⟩)

theorem cell_split_of_mem_generated_closure {𝒰 : Set (M.Sub Unit)} (h𝒰 : ∀ U ∈ 𝒰, Filtration2.IsCellSplit x x' U) {S : M.Sub Unit}
    (hS : S ∈ M.approxClosure 𝒰 Unit) : Filtration2.IsCellSplit x x' S := by
  obtain ⟨E, -, hE⟩ := exists_idempotents_cell_split_iff h hm
  refine (isClosed_compatible x x').closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨B, hB, hd⟩ := hS (ε ^ 2) (by positivity)
  refine ⟨Filtration2.indicator2 B, (hE B).2 fun e he => hB.bounded_images_form_sublattice fun U hU => (hE U).1 (h𝒰 U hU) e he, ?_⟩
  rw [← Filtration2.dist_indicator_sq] at hd
  exact lt_of_pow_lt_pow_left₀ 2 hε.le hd
end CancelsOnSteps

theorem compatible_proj_of_opposite_pairs {K : Type} [Field K] {M : FiniteRankModel.{u} K} {α : K} (h₀ :
    α ≠ 0) (h₁ : α ≠ 1) {n n' m m' y : M.F}
    (h : Filtration2.IsOpposite n n') (hn : n.mean2 = 0) (hm : Filtration2.IsOpposite m m') (km :
        Filtration2.CancelsOnSteps n n' m) (hCancelsPrime : Filtration2.CancelsOnSteps n n' m')
    (eventually_frobenius_lift_bound : Filtration2.CancelsOnSteps n n' y) : Filtration2.CancelsOnSteps n n'
        (CompleteCATZeroSpace.proj {z | Orthogonal2 m m' z} y) := by
  obtain ⟨E, idem, hE⟩ := exists_idempotents_cell_split_iff h hn
  refine fun a => (hE _).2 fun e he => ?_
  have hIdem : ∀ w, e.1 (e.1 w) = e.1 w := fun w => LinearMap.congr_fun (congrArg Subtype.val (idem e he)) w
  let f : M.toSubmoduleModel.endomorphismAlgebra := 1 + (α - 1) • e
  have hf : ∀ w, f.1 w = w + (α - 1) • e.1 w := fun _ => rfl
  have bij : Function.Bijective f.1 := by
    refine Function.bijective_iff_has_inverse.2 ⟨fun w => w + (α⁻¹ - 1) • e.1 w, fun w => ?_, fun w => ?_⟩ <;>
      simp only [hf, map_add, _root_.map_smul, hIdem] <;> match_scalars <;> field_simp <;> ring
  have bounded_images_form_sublattice : ∀ S : M.Sub Unit, S.BoundedTensorSublattice f.1 ↔ S.BoundedTensorSublattice e.1 := fun S => by
    refine ⟨fun hS x hx => ?_, fun hS x hx => S.1.add_mem hx (S.1.smul_mem (α - 1) (hS x hx))⟩
    convert S.1.smul_mem (α - 1)⁻¹ (S.1.sub_mem (hS x hx) hx) using 1
    funext i
    simp [hf, smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 h₁)]
  obtain ⟨φ, iso, fix⟩ := exists_isometry_fixed_iff_stable bij
  have hFix : ∀ z, Filtration2.CancelsOnSteps n n' z → φ z = z := fun z hz =>
    (fix z).2 fun b => (bounded_images_form_sublattice _).2 ((hE _).1 (hz b) e he)
  have zero : φ 0 = 0 := hFix 0 ((h.compatible_iff_inner_add_eq_zero 0).2 (compatible_zero n n'))
  have cc := isClosedCone_compatible hm
  have hp : Orthogonal2 m m' (CompleteCATZeroSpace.proj {z | Orthogonal2 m m' z} y) := CompleteCATZeroSpace.proj_mem cc y
  refine (bounded_images_form_sublattice _).1 ((fix _).1 (CompleteCATZeroSpace.eq_proj_of_dist_le cc ?_ ?_) a)
  · rwa [Set.mem_ofPred_eq, Orthogonal2, ← hFix m km, ← hFix m' hCancelsPrime, inner_isometry_of_map_zero iso zero,
      inner_isometry_of_map_zero iso zero, hFix m km,
      hFix m' hCancelsPrime]
  · nth_rw 1 [← hFix y eventually_frobenius_lift_bound]
    exact (iso.dist_eq _ _).le
end FiniteRankModel

end AuxiliaryTheory
