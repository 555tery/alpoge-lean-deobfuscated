/- Reading edition
Transfers local realizability from a rational germ to a germ over a characteristic zero
field when the induced coordinate map is surjective.
-/

import P.Vojta.L.LogJacobianPlaceSumBoundStatements

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly
open MvPolynomial
open ArithmeticCore.UniformSelection.PolyNorms (Small2 coeffNatAbsSum5)

namespace RealizabilityTransfer

theorem small_rename_of_injective {σ τ : Type} {X b : ℕ} {P : MvPolynomial σ ℤ} (h : Small2 X b P) {f : σ → τ}
    (hf : Function.Injective f) : Small2 X b (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans h.1, ?_⟩
  have : coeffNatAbsSum5 (rename f P) = coeffNatAbsSum5 P := by
    unfold coeffNatAbsSum5
    rw [support_rename_of_injective hf, Finset.sum_image fun x _ y _ hxy => Finsupp.mapDomain_injective hf hxy]
    exact Finset.sum_congr rfl fun m _ => by rw [coeff_rename_mapDomain f hf]
  exact this ▸ h.2

end RealizabilityTransfer

theorem locally_realizable_of_surjective : RealizabilityTransfer := by
  intro F _ _ 𝒢 𝒢' ε a X L k he h
  classical
  let σ : Fin 𝒢.s ≃ Fin 𝒢'.s := Equiv.ofBijective ε.e ⟨ε.e.injective, he⟩
  have hs : 𝒢'.s = 𝒢.s := by simpa using (Fintype.card_congr σ).symm
  have hVal2 : ∀ i, 𝒢'.z.val (𝒢'.T (σ i)) = algebraMap ℚ F (𝒢.z.val (𝒢.T i)) := fun i => by
    change 𝒢'.z.val (𝒢'.T (ε.e i)) = _
    rw [ε.coord]
    exact (ε.val _ (𝒢.mem i)).2
  have hcomp : 𝒢'.z.val ∘ 𝒢'.T = algebraMap ℚ F ∘ ((𝒢.z.val ∘ 𝒢.T) ∘ σ.symm) := by
    funext i'
    obtain ⟨i, rfl⟩ := σ.surjective i'
    simp [hVal2]
  refine ⟨hs ▸ h.1, h.2.1, h.2.2.1, fun H hH hOff2 h0 => ?_⟩
  have hHReal : rename σ.symm H ≠ 0 := fun h' =>
    hH (rename_injective _ σ.symm.injective (by rw [h', map_zero]))
  refine h.2.2.2 _ hHReal (RealizabilityTransfer.small_rename_of_injective hOff2 σ.symm.injective) ?_
  apply (algebraMap ℚ F).injective
  rw [map_zero, aeval_rename, ← h0, hcomp]
  exact MvPolynomial.comp_aeval_apply _ (algebraMap ℚ F).toIntAlgHom H

end ArithmeticCore.V.AtlasAssembly
