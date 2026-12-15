/- Reading edition
Enumerates distinct roots of a split monic polynomial and applies this factorization in
the splitting field of a separable monic polynomial over a number field.
-/

module
public import P.Arithmetic.F.FrameHeightReductionStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.ReciprocalDifferenceHeights.Frame.EffectiveMixedShimuraModelForm
open Polynomial

namespace separableSplittingFieldFactorization

theorem exists_injective_roots_factorization {L : Type} [Field L] (g : L[X]) (hm : g.Monic) (hs : g.Splits)
    (hn : g.roots.Nodup) :
    ∃ e : Fin g.natDegree → L, Function.Injective e ∧ g = ∏ j, (X - C (e j)) := by
  classical
  have hcard : g.roots.toFinset.card = g.natDegree := by
    rw [Multiset.toFinset_card_of_nodup hn, hs.natDegree_eq_card_roots]
  let σ : Fin g.natDegree ≃ g.roots.toFinset := (finCongr hcard.symm).trans g.roots.toFinset.equivFin.symm
  refine ⟨fun j => (σ j : L), Subtype.val_injective.comp σ.injective, ?_⟩
  have hProductSqBound : ∏ j, (X - C ((σ j : L))) = ∏ a ∈ g.roots.toFinset, (X - C a) := by
    rw [← Finset.prod_coe_sort g.roots.toFinset]
    exact Fintype.prod_equiv σ _ _ (fun _ => rfl)
  rw [hProductSqBound, Finset.prod_eq_multiset_prod, Multiset.toFinset_val, hn.dedup]
  exact hs.eq_prod_roots_of_monic hm

end separableSplittingFieldFactorization

theorem separable_splitting_factorization : separableSplittingFieldFactorization := by
  intro F _ _ f hm hs
  let L := SplittingField f
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap F L).injective
  have : FiniteDimensional ℚ L := Module.Finite.trans F L
  have : NumberField L := ⟨⟩
  have hNatDegreeMap : (f.map (algebraMap F L)).natDegree = f.natDegree :=
    natDegree_map_eq_of_injective (algebraMap F L).injective f
  obtain ⟨e, he, hProductSqBound⟩ := separableSplittingFieldFactorization.exists_injective_roots_factorization (f.map (algebraMap F L)) (hm.map _)
    (SplittingField.splits f) (nodup_roots (hs.map))
  exact ⟨L, inferInstance, inferInstance, inferInstance, e ∘ Fin.cast hNatDegreeMap.symm,
    he.comp (Fin.cast_injective _), by
      refine hProductSqBound.trans ?_
      exact (Fintype.prod_equiv (finCongr hNatDegreeMap.symm) _ _ (fun _ => rfl)).symm⟩

end ArithmeticCore.ReciprocalDifferenceHeights.Frame.EffectiveMixedShimuraModelForm
