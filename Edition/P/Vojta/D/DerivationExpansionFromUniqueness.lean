/- Reading edition
Uses uniqueness of derivations on a transcendence basis to derive the dual basis expansion
and compatibility of derivations with field embeddings.
-/

module
public import P.Vojta.P.PrimeSelectionArithmeticFoundations

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AbcCriteria.Assumptions2
open LogJacobianBounds

private lemma basis_expansion_of_uniqueness (ext : DerivationBasisExtensionality) : DerivationBasisExpansion := by
  intro K _ _ κ s T D hT hD E hE
  have h := ext K κ K (Fin s) T hT (E - ∑ j, E (T j) • D j)
    (fun x hx => by simp [hE x hx, hD.1 _ x hx])
    (fun i => by simp [hD.2, Finset.sum_ite_eq'])
  exact sub_eq_zero.mp h

private lemma embedding_compatibility_of_uniqueness (ext : DerivationBasisExtensionality) : DualDerivationEmbeddingCompatibility := by
  intro K₀ K _ _ _ _ j kappa κ s T₀ D₀ D hT hj hDAux hD a x
  let _ : Algebra K₀ K := j.toAlgebra
  let d : Derivation ℚ K₀ K :=
    (D a).compAlgebraMap K₀ - (Algebra.linearMap K₀ K).compDer (D₀ a)
  have hd : ∀ y, d y = D a (j y) - j (D₀ a y) := fun y => rfl
  have h := ext K₀ kappa K (Fin s) T₀ hT d
    (fun y hy => by rw [hd, hD.1 a _ (hj y hy), hDAux.1 a y hy, map_zero, sub_zero])
    (fun i => by
      have h1 := hD.2 a i
      simp only [Function.comp_apply] at h1
      rw [hd, h1, hDAux.2 a i]
      split_ifs <;> simp)
  have hx := congrArg (fun e : Derivation ℚ K₀ K => e x) h
  simp only [hd, Derivation.zero_apply] at hx
  exact (sub_eq_zero.mp hx).symm

theorem derivation_consequences_of_uniqueness : ArithmeticTransferStatement := fun ext => ⟨basis_expansion_of_uniqueness ext, embedding_compatibility_of_uniqueness ext⟩

end ArithmeticCore.V.AbcCriteria.Assumptions2
