/- Reading edition
Shows how product filtrations, saturated families, generic fibers and support filtrations
of grid data behave under index embeddings, GL2 coordinate changes, dimension-preserving
homomorphisms and endomorphisms. It also defines the endomorphism image family.
-/

module

public import P.Auxiliary.S.SupportBoundIndependence
public import P.Auxiliary.E.EndomorphismImagesAndDimensionBounds
import P.Auxiliary.G.GradedSaturationAndSymmetricPowers

@[expose] public section

open Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone
namespace LocalModels
namespace BoundIndependence
open SubmoduleModel SubmoduleModel.Sub
variable {K : Type} [Field K] {M N : FiniteRankModel.{0} K} {k k' : ℕ}

theorem product_embed_eq {D : Data2 M k} {D' : Data2 M k'} {e : Fin k ↪ Fin k'} {q : Fin k → ℤ}
    (hg : ∀ v, ∃ c : K, D'.g (e v) 0 = c • D.g v 0) (hz : ∀ v, D'.z (e v) = (D.z v).translate2 (q v))
    (h0 : ∀ w ∉ Set.range e, D'.z w = 0) (hR : ∀ v, (D'.R (e v) : ℤ) = D.R v + q v)
    (hSizePos2 : ∀ w ∉ Set.range e, D'.R w = 0) (n : ℕ) : D'.product_le_sections n = D.product_le_sections n := by
  have node : ∀ v, filteredWindow (D'.g (e v)) (component2 D' (e v)) n = filteredWindow (D.g v) (component2 D v) n := fun v => by
    obtain ⟨c, hc⟩ := hg v
    have cast : (D'.R (e v) : ℝ) = D.R v + q v := by exact_mod_cast hR v
    have steps : component2 D' (e v) = component2 D v := funext fun j => by
      rw [component2, component2, hz, Filtration2.step_translate, cast, sub_right_comm, add_sub_cancel_right]
    rw [steps, symPowFamily_eq_of_row_smul (D.det v) (D'.det _) hc (monotone_shifted_step D v)]
  have free : ∀ w ∉ Set.range e, filteredWindow (D'.g w) (component2 D' w) n = ⊤ := fun w hw =>
    symPowFamily_top (D'.det w) (fun j => by rw [component2, h0 w hw, hSizePos2 w hw]; exact Filtration2.step_const_of_le (by simp)) n
  refine le_antisymm (le_iInf fun v => iInf_le_of_le (e v) (node v).le) (le_iInf fun w => ?_)
  by_cases hw : w ∈ Set.range e
  · obtain ⟨v, rfl⟩ := hw
    exact iInf_le_of_le v (node v).ge
  · exact le_top.trans (free w hw).ge

theorem product_changeCoordinates {D D' : Data2 M k} (γ : GL (Fin 2) K) (hg : ∀ v, D'.g v = D.g v * γ) (hz : D'.z = D.z)
    (hR : D'.R = D.R) (n : ℕ) : D'.product_le_sections n = (D.product_le_sections n).map (symPowMatrix (γ :
        Matrix (Fin 2) (Fin 2) K) n) := by
  rw [GradedSaturation.map_symPow_eq_comap_inv2, Data2.product_le_sections, Data2.product_le_sections, FiniteRankModel.comap_iInf2]
  refine iInf_congr fun v => ?_
  rw [← GradedSaturation.map_symPow_eq_comap_inv2, Sub.map_map2, hg, hz, hR, symPowMatrix_mul]

theorem saturatedFamily_hom_map {φ : M.toSubmoduleModel.Hom N.toSubmoduleModel} (hφ : FiniteRankModel.PreservesDim φ)
    {D : Data2 M k} {D' : Data2 N k} (hg : D'.g = D.g)
    (hz : ∀ v a, (D'.z v).step a = φ.app Unit ((D.z v).step a)) (hR : D'.R = D.R) (e e' : ℕ) :
    D'.product_le_saturatedFamily e e' = φ.app _ (D.product_le_saturatedFamily e e') := by
  have hProductSectionsMap : ∀ n, D'.product_le_sections n = φ.app _ (D.product_le_sections n) := fun n => by
    rw [Data2.product_le_sections, Data2.product_le_sections, hφ.app_iInf]
    refine iInf_congr fun v => ?_
    rw [φ.mapComm, hg, hR, productSub, productSub, hφ.app_iInf]
    exact congrArg _ (iInf_congr fun j => by rw [hz]; exact (φ.comapComm _ _).symm)
  have hProductShiftSpanMap : ∀ n n', D'.product_le_shiftSpan n n' = φ.app _ (D.product_le_shiftSpan n n') := fun n n' => by
    rw [Data2.product_le_shiftSpan, Data2.product_le_shiftSpan, hφ.app_iSup]
    exact iSup_congr fun i => by rw [φ.mapComm, hProductSectionsMap]
  have range : D'.degree2 = D.degree2 := by rw [Data2.degree2, hR, Data2.degree2]
  have productPolynomial_mul : D'.productPolynomial_mul = D.productPolynomial_mul := by rw [Data2.productPolynomial_mul,
      hg, hR, Data2.productPolynomial_mul]
  rw [Data2.product_le_saturatedFamily, Data2.product_le_saturatedFamily, φ.comapComm, ← hProductShiftSpanMap,
      range, productPolynomial_mul]

theorem product_endo_le {f : M.toSubmoduleModel.endomorphismAlgebra} {D D' : Data2 M k} (hg : D'.g = D.g) (hR : D'.R = D.R)
    (hz : ∀ v a, ((D.z v).step a).mapEnd f ≤ (D'.z v).step a) (n : ℕ) : (D.product_le_sections n).mapEnd f ≤
        D'.product_le_sections n := by
  refine endoMap_le_iff.2 fun x hx => mem_iff_forall_shifted_step.2 fun v => ?_
  obtain ⟨y, hy, rfl⟩ := mem_iff_forall_shifted_step.1 hx v
  refine ⟨fun j => f.1 (y j), (mem_sigmaTensor_iff _ _).2 fun j => ?_, by rw [hg, arithmetic_action_map_end]⟩
  rw [component2, hR]
  exact hz v _ ⟨_, (mem_sigmaTensor_iff _ _).1 hy j, rfl⟩

def endoMap (f : M.toSubmoduleModel.endomorphismAlgebra) (𝔟 : SaturatedFamily M) : SaturatedFamily M :=
  ⟨fun e => (𝔟.b e).comapEnd f, fun α β e h => Sub.ext fun x => by
    rw [mem_comap2, mem_comapEnd, mem_comapEnd, ← 𝔟.sat α β e h, mem_comap2, arithmetic_action_map_end]⟩

theorem genericFiber_endo_le {f : M.toSubmoduleModel.endomorphismAlgebra} {𝔟 otherFamily2 : SaturatedFamily M} (h : ∀ e,
    (𝔟.b e).mapEnd f ≤ otherFamily2.b e) (p : K × K) :
    (𝔟.eval2 p).mapEnd f ≤ otherFamily2.eval2 p := by
  rw [SaturatedFamily.eval2, FiniteRankModel.endoMap_iSup]
  exact iSup_mono fun e => (mapEnd_map f _ _).trans_le (Sub.map_mono2 _ (h e))

theorem changeCoordinates_le_iff (γ : GL (Fin 2) K) {𝔟 otherFamily2 : SaturatedFamily M} : 𝔟.changeCoordinates γ ≤
    otherFamily2 ↔ 𝔟 ≤ otherFamily2.changeCoordinates γ⁻¹ :=
  forall_congr' fun e => map_le_iff_le_comap2.trans (by
    change _ ↔ _ ≤ (otherFamily2.b e).map _
    rw [GradedSaturation.map_symPow_eq_comap_inv2, inv_inv])

variable [Infinite K]

theorem supportFiltration_shift {D : Data2 M k} {D' : Data2 M k'} {q : ℤ} (hG : ∀ n, D'.product_le_sections n = D.product_le_sections n)
    (hR : (D'.degree2 : ℤ) = D.degree2 + q) (a : ℝ) : D'.supportFiltration.step (a + q) = D.supportFiltration.step a := by
  have idx : D'.stepIndex (a + q) = D.stepIndex a := by
    rw [Data2.stepIndex, Data2.stepIndex, hR, Int.ceil_add_intCast, add_sub_add_right_eq_sub]
  change D'.generatedFamily (D'.stepIndex (a + q)) = D.generatedFamily (D.stepIndex a)
  rw [idx, generated_eq_of_sub_eq (hG _)]

theorem generatedFamily_changeCoordinates {D D' : Data2 M k} (γ : GL (Fin 2) K) (hg : ∀ v, D'.g v = D.g v * γ) (hz : D'.z = D.z)
    (hR : D'.R = D.R) (e : ℕ) : D'.generatedFamily e = (D.generatedFamily e).changeCoordinates γ := by
  refine eq_of_forall_ge_iff fun 𝔟 => ?_
  rw [changeCoordinates_le_iff, generated_le_iff_sub_le, generated_le_iff_sub_le, product_changeCoordinates γ hg hz hR,
      map_le_iff_le_comap2]
  change _ ↔ _ ≤ (𝔟.b e).map _
  rw [GradedSaturation.map_symPow_eq_comap_inv2, inv_inv]

theorem saturatedFamily_endo_le {f : M.toSubmoduleModel.endomorphismAlgebra} {D D' : Data2 M k} (hg : D'.g = D.g) (hR : D'.R = D.R)
    (hz : ∀ v a, ((D.z v).step a).mapEnd f ≤ (D'.z v).step a) (e e' : ℕ) :
    (D.product_le_saturatedFamily e e').mapEnd f ≤ D'.product_le_saturatedFamily e e' :=
  (gc_mapEnd_comapEnd f).l_le (D.generatedFamily_le_of_sections_le (𝔟 := endoMap f (D'.generatedFamily e))
    ((gc_mapEnd_comapEnd f).le_u ((product_endo_le hg hR hz e).trans (D'.sections_le_saturatedFamily le_rfl))) e')

theorem supportFiltration_endo_le {f : M.toSubmoduleModel.endomorphismAlgebra} {D D' : Data2 M k} (hg : D'.g = D.g)
    (hz : ∀ v a, ((D.z v).step a).mapEnd f ≤ (D'.z v).step a) (a : ℝ) (e : ℕ) :
    ((D.supportFiltration.step a).b e).mapEnd f ≤ (D'.supportFiltration.step a).b e := by
  obtain ⟨R, h, h'⟩ := exists_common_bounds D D'
  rw [← step_with_bounds D R h, ← step_with_bounds D' R h']
  exact saturatedFamily_endo_le (D := withBounds D R h) (D' := withBounds D' R h') hg rfl hz _ e

end BoundIndependence
end LocalModels
end AuxiliaryTheory
