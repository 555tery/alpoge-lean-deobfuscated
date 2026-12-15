/- Reading edition
Derives the volume excess subset bound from the general transfer bound by applying it to
the identity extension, whose span condition for a family and itself is verified directly.
-/

module
public import P.Vojta.E.ExplicitIntermediateStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Main7.stages2
open ArithmeticCore.V.Main7 ArithmeticCore.V.Main7.GaussianRayAgreement

private def identityExtension (X : GaussianRayAgreement) : GaussianRayAgreement.Extension3 X X where
  j := RingHom.id X.K
  e := Function.Embedding.refl _
  coord _ := rfl
  const _ hx := hx
  size _ _ hx := hx
  val _ hx := ⟨hx, rfl⟩

private theorem span_vanish_on_set {K ι : Type} [Field K] [CharZero K] {S : Set K}
    {v : ι → Derivation ℚ K K} (hWitness : ∀ a, ∀ x ∈ S, v a x = 0) {u : Derivation ℚ K K}
    (hu : u ∈ Submodule.span K (Set.range v)) : ∀ x ∈ S, u x = 0 := by
  intro x hx
  induction hu using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, rfl⟩ := hy
    exact hWitness a x hx
  | zero => exact Derivation.zero_apply x
  | add y z _ _ hy hz => rw [Derivation.add_apply, hy, hz, add_zero]
  | smul c y _ hy => rw [Derivation.smul_apply, hy, smul_zero]

private theorem identity_extension_span (X : GaussianRayAgreement) (g r : ℕ) (v : Fin r → Derivation ℚ X.K X.K)
    (hWitness : X.IndependentVerticalDerivations g v) : DerivationExtensionCompatible (identityExtension X) v v := by
  intro u
  constructor
  · intro hu
    refine ⟨span_vanish_on_set (S := (X.κ : Set X.K)) hWitness.1 hu, ?_⟩
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun X.K).1 hu
    exact ⟨c, fun x => by simp [identityExtension]⟩
  · rintro ⟨-, c, hc⟩
    have hu : u = ∑ a, c a • v a := by
      ext x
      have hx := hc x
      simp only [identityExtension, RingHom.id_apply] at hx
      simp [hx]
    rw [hu]
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

theorem volume_excess_subset_holds : SubsetBoundFromExtension := by
  intro G tagCoordMap X E Φ Φ' r g v J hX hΦ hPhiAux hsub hWitness
  exact tagCoordMap X X (identityExtension X) E Φ Φ' r r g g v v J le_rfl hX hX hΦ hPhiAux
    (fun f hf => hsub hf) hWitness hWitness (identity_extension_span X g r v hWitness)

end ArithmeticCore.V.Main7.stages2
