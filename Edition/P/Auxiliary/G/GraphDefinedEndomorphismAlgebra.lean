/- Reading edition
Constructs the algebra of endomorphisms whose graphs belong to a submodule system,
develops their images and preimages, and proves functoriality under system homomorphisms.
-/

module

public import P.Auxiliary.S.SubmoduleLatticesAndMatrixActions
import P.Auxiliary.L.LinearMapGraphsInSubmoduleSystems
import P.Auxiliary.S.SubmoduleLiftsAndCoordinateActions

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u

namespace SubmoduleModel
variable {R : Type} [CommRing R] {M : SubmoduleModel.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
def HasAdmissibleGraph (M : SubmoduleModel.{u} R) (f : M.W →ₗ[R] M.W) : Prop :=
  ∃ Γ ∈ M.D (Unit ⊕ Unit), ∀ x, x ∈ Γ ↔ x (.inr ()) = f (x (.inl ()))
private theorem hasAdmissibleGraph_iff_exists_graph {f : M.W →ₗ[R] M.W} : M.HasAdmissibleGraph f ↔ ∃ Γ, SubmoduleGraphs.IsGraph Γ f :=
  ⟨fun ⟨Γ, hΓ, h⟩ => ⟨⟨Γ, hΓ⟩, h⟩, fun ⟨Γ, h⟩ => ⟨Γ.1, Γ.2, h⟩⟩
theorem HasAdmissibleGraph.mul {f g : Module.End R M.W} (hf : M.HasAdmissibleGraph f) (hg : M.HasAdmissibleGraph g) :
    M.HasAdmissibleGraph (f * g) := by
  obtain ⟨Γ, hΓ⟩ := hasAdmissibleGraph_iff_exists_graph.1 hf
  obtain ⟨Δ, hΔ⟩ := hasAdmissibleGraph_iff_exists_graph.1 hg
  exact hasAdmissibleGraph_iff_exists_graph.2 ⟨_, hΓ.mul hΔ⟩
theorem HasAdmissibleGraph.add {f g : Module.End R M.W} (hf : M.HasAdmissibleGraph f) (hg : M.HasAdmissibleGraph g) :
    M.HasAdmissibleGraph (f + g) := by
  obtain ⟨Γ, hΓ⟩ := hasAdmissibleGraph_iff_exists_graph.1 hf
  obtain ⟨Δ, hΔ⟩ := hasAdmissibleGraph_iff_exists_graph.1 hg
  exact hasAdmissibleGraph_iff_exists_graph.2 ⟨_, hΓ.add hΔ⟩
theorem hasAdmissibleGraph_algebraMap (r : R) : M.HasAdmissibleGraph (algebraMap R (Module.End R M.W) r) :=
  hasAdmissibleGraph_iff_exists_graph.2 ⟨_, SubmoduleGraphs.isGraph_scalarGraph r⟩
def endomorphismAlgebra (M : SubmoduleModel.{u} R) : Subalgebra R (Module.End R M.W) where
  carrier := {f | M.HasAdmissibleGraph f}
  mul_mem' := HasAdmissibleGraph.mul
  add_mem' := HasAdmissibleGraph.add
  algebraMap_mem' := hasAdmissibleGraph_algebraMap
theorem map_end_mem (f : M.endomorphismAlgebra) (A : M.Sub ι) : A.1.map (LinearMap.compLeft f.1 ι) ∈ M.D ι := by
  obtain ⟨Γ, hΓ⟩ := hasAdmissibleGraph_iff_exists_graph.1 f.2
  exact SubmoduleGraphs.graphImage_eq_map hΓ.mem_coordinateGraph_iff A ▸ Subtype.prop _
def Sub.mapEnd (f : M.endomorphismAlgebra) (A : M.Sub ι) : M.Sub ι := ⟨A.1.map (LinearMap.compLeft f.1 ι), map_end_mem f A⟩
theorem comap_end_mem (f : M.endomorphismAlgebra) (A : M.Sub ι) : A.1.comap (LinearMap.compLeft f.1 ι) ∈ M.D ι := by
  obtain ⟨Γ, hΓ⟩ := hasAdmissibleGraph_iff_exists_graph.1 f.2
  exact SubmoduleGraphs.graphPreimage_eq_comap hΓ.mem_coordinateGraph_iff A ▸ Subtype.prop _
def Sub.comapEnd (f : M.endomorphismAlgebra) (A : M.Sub ι) : M.Sub ι := ⟨A.1.comap (LinearMap.compLeft f.1 ι), comap_end_mem f A⟩
theorem Sub.mem_mapEnd {f : M.endomorphismAlgebra} {A : M.Sub ι} {y} :
    y ∈ (A.mapEnd f).1 ↔ ∃ x ∈ A.1, (fun i => f.1 (x i)) = y := Iff.rfl
theorem Sub.mem_comapEnd {f : M.endomorphismAlgebra} {A : M.Sub ι} {x} :
    x ∈ (A.comapEnd f).1 ↔ (fun i => f.1 (x i)) ∈ A.1 := Iff.rfl
theorem Sub.gc_mapEnd_comapEnd (f : M.endomorphismAlgebra) : GaloisConnection (Sub.mapEnd (ι := ι) f) (Sub.comapEnd f) :=
  fun _ _ => Submodule.map_le_iff_le_comap
theorem Sub.mapEnd_mul (f g : M.endomorphismAlgebra) (A : M.Sub ι) : A.mapEnd (f * g) = (A.mapEnd g).mapEnd f :=
  Sub.ext fun _ => ⟨fun ⟨x, hx, e⟩ => ⟨_, ⟨x, hx, rfl⟩, e⟩, fun ⟨_, ⟨x, hx, e'⟩, e⟩ => ⟨x, hx, by subst e' e; rfl⟩⟩
theorem Sub.mapEnd_one (A : M.Sub ι) : A.mapEnd 1 = A :=
  Sub.ext fun x => ⟨fun ⟨_, hy, e⟩ => e ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
theorem Sub.mapEnd_zero (A : M.Sub ι) : A.mapEnd 0 = ⊥ := bot_unique fun _ ⟨_, _, e⟩ => e.symm
theorem Sub.mapEnd_add_le (f g : M.endomorphismAlgebra) (A : M.Sub ι) : A.mapEnd (f + g) ≤ A.mapEnd f ⊔ A.mapEnd g := by
  rintro _ ⟨x, hx, rfl⟩
  exact Submodule.mem_sup.2 ⟨_, ⟨x, hx, rfl⟩, _, ⟨x, hx, rfl⟩, rfl⟩
theorem Sub.mapEnd_map (f : M.endomorphismAlgebra) (t : Matrix κ ι R) (A : M.Sub ι) :
    (A.map t).mapEnd f = (A.mapEnd f).map t := Subtype.ext <| by
  change (A.1.map _).map _ = (A.1.map _).map _
  rw [← Submodule.map_comp, ← SubmoduleGraphs.arithmetic_action_comp_left, Submodule.map_comp]
theorem Sub.mapEnd_pow (f : M.endomorphismAlgebra) (U : M.Sub Unit) : (U.pow ι).mapEnd f = (U.mapEnd f).pow ι := by
  refine Sub.ext fun y => ⟨?_, fun hy => ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact Sub.mem_step_iff_fixed.2 fun i => ⟨_, Sub.mem_step_iff_fixed.1 hx i, rfl⟩
  · choose x hx e using Sub.mem_step_iff_fixed.1 hy
    exact ⟨fun i => x i (), Sub.mem_step_iff_fixed.2 hx, funext fun i => congrFun (e i) ()⟩
def endMatrixAction (t : Matrix κ ι M.endomorphismAlgebra) : (ι → M.W) →ₗ[R] (κ → M.W) :=
  LinearMap.pi fun k => ∑ i, (t k i).1 ∘ₗ LinearMap.proj i
theorem endMatrixAction_apply (t : Matrix κ ι M.endomorphismAlgebra) (x : ι → M.W) (k : κ) : endMatrixAction t x k =
    ∑ i, (t k i).1 (x i) := by
  simp [endMatrixAction]
theorem exists_endMatrixAction_graph (t : Matrix κ ι M.endomorphismAlgebra) :
    ∃ Γ ∈ M.D (ι ⊕ κ), ∀ x, x ∈ Γ ↔ (fun k => x (.inr k)) = endMatrixAction t fun i => x (.inl i) := by
  choose Γ hΓ using fun k i => hasAdmissibleGraph_iff_exists_graph.1 (t k i).2
  refine ⟨_, (SubmoduleGraphs.matrixGraph Γ).2, fun x => (SubmoduleGraphs.mem_matrixGraph_iff hΓ x).trans ?_⟩
  simp only [funext_iff, endMatrixAction_apply]
theorem map_endMatrixAction_mem (t : Matrix κ ι M.endomorphismAlgebra) (A : M.Sub ι) : A.1.map (endMatrixAction t) ∈ M.D κ := by
  obtain ⟨Γ, hΓ, mem⟩ := exists_endMatrixAction_graph t
  exact SubmoduleGraphs.graphImage_eq_map (G := ⟨Γ, hΓ⟩) mem A ▸ Subtype.prop _
theorem comap_endMatrixAction_mem (t : Matrix κ ι M.endomorphismAlgebra) (B : M.Sub κ) : B.1.comap (endMatrixAction t) ∈ M.D ι := by
  obtain ⟨Γ, hΓ, mem⟩ := exists_endMatrixAction_graph t
  exact SubmoduleGraphs.graphPreimage_eq_comap (G := ⟨Γ, hΓ⟩) mem B ▸ Subtype.prop _
def Sub.mapEndMatrix (t : Matrix κ ι M.endomorphismAlgebra) (A : M.Sub ι) : M.Sub κ := ⟨A.1.map (endMatrixAction t),
    map_endMatrixAction_mem t A⟩
def Sub.comapEndMatrix (t : Matrix κ ι M.endomorphismAlgebra) (B : M.Sub κ) : M.Sub ι := ⟨B.1.comap (endMatrixAction t),
    comap_endMatrixAction_mem t B⟩
def evalGraphClosure (f : M.endomorphismAlgebra) : M.Sub (Unit ⊕ Unit) := ⟨f.2.choose, f.2.choose_spec.1⟩
theorem mem_endGraph {f : M.endomorphismAlgebra} {x} : x ∈ (evalGraphClosure f).1 ↔ x (.inr ()) = f.1 (x (.inl ())) := f.2.choose_spec.2 x
theorem exists_projector_of_isCompl {A B : M.Sub Unit} (h : IsCompl A B) :
    ∃ e : M.endomorphismAlgebra, e * e = e ∧ Sub.mapEnd e ⊤ = A ∧ Sub.mapEnd (1 - e) ⊤ = B := by
  obtain ⟨Γ, e, hΓ, he⟩ := SubmoduleGraphs.exists_projection_graph_of_isCompl h
  have fix : ∀ w, (fun _ => w) ∈ A.1 → w = e w := fun w hw => (he w w).2 ⟨hw, by rw [sub_self]; exact B.1.zero_mem⟩
  have kill : ∀ w, (fun _ => w) ∈ B.1 → 0 = e w := fun w hw => (he w 0).2 ⟨A.1.zero_mem, by rwa [sub_zero]⟩
  refine ⟨⟨e, hasAdmissibleGraph_iff_exists_graph.2 ⟨Γ, hΓ⟩⟩, Subtype.ext (LinearMap.ext fun w => (fix _ ((he w _).1 rfl).1).symm),
    Sub.ext fun y => ⟨?_, fun hy => ⟨y, trivial, funext fun _ => (fix _ hy).symm⟩⟩,
    Sub.ext fun y => ⟨?_, fun hy => ⟨y, trivial, funext fun _ => sub_eq_self.2 (kill _ hy).symm⟩⟩⟩
  · rintro ⟨x, -, rfl⟩
    exact ((he (x ()) _).1 rfl).1
  · rintro ⟨x, -, rfl⟩
    exact ((he (x ()) _).1 rfl).2
private theorem apply_apply_of_idempotent {e : M.endomorphismAlgebra} (he : e * e = e) (w : M.W) : e.1 (e.1 w) = e.1 w :=
  LinearMap.congr_fun (congrArg Subtype.val he) w
theorem projector_eq_of_ranges_eq {e e' : M.endomorphismAlgebra} (he : e * e = e) (hOneLeE4 : e' * e' = e')
    (h₁ : Sub.mapEnd e (⊤ : M.Sub Unit) = Sub.mapEnd e' ⊤)
    (h₂ : Sub.mapEnd (1 - e) (⊤ : M.Sub Unit) = Sub.mapEnd (1 - e') ⊤) : e = e' := by
  refine Subtype.ext (LinearMap.ext fun w => ?_)
  obtain ⟨a, -, ha⟩ := h₁.le (Sub.mem_mapEnd.2 ⟨fun _ => w, trivial, rfl⟩)
  obtain ⟨b, -, hb⟩ := h₂.le (Sub.mem_mapEnd.2 ⟨fun _ => w, trivial, rfl⟩)
  have ha : e'.1 (a ()) = e.1 w := congrFun ha ()
  have hb : b () - e'.1 (b ()) = w - e.1 w := congrFun hb ()
  have fix : e'.1 (e.1 w) = e.1 w := by rw [← ha, apply_apply_of_idempotent hOneLeE4]
  have kill : e'.1 (w - e.1 w) = 0 := by rw [← hb, map_sub, apply_apply_of_idempotent hOneLeE4, sub_self]
  rw [map_sub, fix, sub_eq_zero] at kill
  exact kill.symm
theorem mapEnd_le_iff_split {e : M.endomorphismAlgebra} (he : e * e = e) (S : M.Sub ι) :
    S.mapEnd e ≤ S ↔ S = S ⊓ Sub.mapEnd e ⊤ ⊔ S ⊓ Sub.mapEnd (1 - e) ⊤ := by
  constructor
  · intro h
    refine le_antisymm (fun x hx => ?_) (sup_le inf_le_left inf_le_left)
    have hex : (fun i => e.1 (x i)) ∈ S.1 := h ⟨x, hx, rfl⟩
    exact Submodule.mem_sup.2 ⟨_, ⟨hex, x, trivial, rfl⟩, _, ⟨S.1.sub_mem hx hex, x, trivial, rfl⟩,
      add_sub_cancel _ x⟩
  · rintro h _ ⟨x, hx, rfl⟩
    obtain ⟨_, ⟨hy, y, -, rfl⟩, _, ⟨-, z, -, rfl⟩, rfl⟩ := Submodule.mem_sup.1 (h.le hx)
    exact Set.mem_of_eq_of_mem (funext fun i => by simp [apply_apply_of_idempotent he]) hy
private theorem Sub.mapEnd_unit_eq_comapEnd_inv (f : M.endomorphismAlgebraˣ) (A : M.Sub ι) : A.mapEnd f.1 = A.comapEnd f⁻¹.1 := by
  refine le_antisymm ((Sub.gc_mapEnd_comapEnd _ _ _).1 ?_) fun x hx => ⟨_, hx, funext fun i => ?_⟩
  · rw [← Sub.mapEnd_mul, Units.inv_mul, Sub.mapEnd_one]
  · exact LinearMap.congr_fun (congrArg Subtype.val f.mul_inv) (x i)
private theorem Sub.comapEnd_comap (f : M.endomorphismAlgebra) (t : Matrix κ ι R) (B : M.Sub κ) :
    (B.comap2 t).comapEnd f = (B.comapEnd f).comap2 t := Subtype.ext <| by
  change (B.1.comap _).comap _ = (B.1.comap _).comap _
  rw [← Submodule.comap_comp, SubmoduleGraphs.arithmetic_action_comp_left, Submodule.comap_comp]
theorem exists_hom_of_unit (f : M.endomorphismAlgebraˣ) : ∃ φ : M.Hom M, ∀ ι [Fintype ι] A, φ.app ι A = A.mapEnd f.1 := by
  refine ⟨⟨fun ι _ => ⟨⟨⟨Sub.mapEnd f.1, fun _ _ => (Sub.gc_mapEnd_comapEnd _).l_sup⟩, fun A B => ?_⟩, ?_,
    (Sub.gc_mapEnd_comapEnd _).l_bot⟩, fun t A => Sub.mapEnd_map _ t A, fun t B => ?_⟩, fun _ _ _ => rfl⟩
  · simp only [Sub.mapEnd_unit_eq_comapEnd_inv]
    exact (Sub.gc_mapEnd_comapEnd _).u_inf
  · exact (Sub.mapEnd_unit_eq_comapEnd_inv f ⊤).trans (Sub.gc_mapEnd_comapEnd _).u_top
  · change (B.comap2 t).mapEnd f.1 = (B.mapEnd f.1).comap2 t
    simp only [Sub.mapEnd_unit_eq_comapEnd_inv, Sub.comapEnd_comap]
private theorem endGraph_isGraph (f : M.endomorphismAlgebra) : SubmoduleGraphs.IsGraph (evalGraphClosure f) f.1 := fun _ => mem_endGraph
private theorem mapEnd_eq_graph_image (f : M.endomorphismAlgebra) (A : M.Sub ι) : A.mapEnd f =
    SubmoduleGraphs.graphImage (SubmoduleGraphs.coordinateGraph ι (evalGraphClosure f)) A :=
  Subtype.ext (SubmoduleGraphs.graphImage_eq_map (endGraph_isGraph f).mem_coordinateGraph_iff A).symm
private theorem comapEnd_eq_graph_preimage (f : M.endomorphismAlgebra) (A : M.Sub ι) :
    A.comapEnd f = SubmoduleGraphs.graphPreimage (SubmoduleGraphs.coordinateGraph ι (evalGraphClosure f)) A :=
  Subtype.ext (SubmoduleGraphs.graphPreimage_eq_comap (endGraph_isGraph f).mem_coordinateGraph_iff A).symm
theorem Hom.exists_endomorphismAlgebraHom {N : SubmoduleModel.{u} R} (φ : M.Hom N) : ∃ ψ :
    M.endomorphismAlgebra →ₐ[R] N.endomorphismAlgebra,
    (∀ f, φ.app _ (evalGraphClosure f) = evalGraphClosure (ψ f)) ∧
    (∀ f ι [Fintype ι] (A : M.Sub ι), φ.app ι (A.mapEnd f) = (φ.app ι A).mapEnd (ψ f)) ∧
    ∀ f ι [Fintype ι] (A : M.Sub ι), φ.app ι (A.comapEnd f) = (φ.app ι A).comapEnd (ψ f) := by
  choose g hg using fun f : M.endomorphismAlgebra => (endGraph_isGraph f).map_mem2 φ
  let ψ : M.endomorphismAlgebra → N.endomorphismAlgebra := fun f => ⟨g f, hasAdmissibleGraph_iff_exists_graph.2 ⟨_, hg f⟩⟩
  have spec : ∀ {f : M.endomorphismAlgebra} {f' : N.endomorphismAlgebra} {Γ}, SubmoduleGraphs.IsGraph Γ f.1 →
      SubmoduleGraphs.IsGraph (φ.app _ Γ) f'.1 → ψ f = f' :=
    fun hΓ h => Subtype.ext ((hg _).map_unique ((endGraph_isGraph _).graph_unique hΓ ▸ h))
  have scalar : ∀ r, ψ (algebraMap R _ r) = algebraMap R _ r := fun r =>
    spec (SubmoduleGraphs.isGraph_scalarGraph r) (SubmoduleGraphs.app_scalarGraph φ r ▸ SubmoduleGraphs.isGraph_scalarGraph r)
  have hMapGen : ∀ f, φ.app _ (evalGraphClosure f) = evalGraphClosure (ψ f) := fun f => (hg f).graph_unique (endGraph_isGraph (ψ f))
  refine ⟨{ toFun := ψ
            map_one' := by simpa using scalar 1
            map_zero' := by simpa using scalar 0
            map_mul' f f' := spec ((endGraph_isGraph f).mul (endGraph_isGraph f'))
              (SubmoduleGraphs.app_graphMul φ _ _ ▸ (hg f).mul (hg f'))
            map_add' f f' := spec ((endGraph_isGraph f).add (endGraph_isGraph f'))
              (SubmoduleGraphs.app_graphAdd φ _ _ ▸ (hg f).add (hg f'))
            commutes' := scalar }, hMapGen, fun f ι _ A => ?_, fun f ι _ A => ?_⟩
  · rw [mapEnd_eq_graph_image, mapEnd_eq_graph_image, SubmoduleGraphs.app_graphImage, SubmoduleGraphs.app_coordinateGraph, hMapGen]
    rfl
  · rw [comapEnd_eq_graph_preimage, comapEnd_eq_graph_preimage, SubmoduleGraphs.app_graphPreimage,
      SubmoduleGraphs.app_coordinateGraph, hMapGen]
    rfl
end SubmoduleModel

end AuxiliaryTheory
