/- Reading edition
Develops Galois symmetry of invariant frames, showing invariance persists under enlarging
the intermediate field, automorphisms preserve fields, and orthonormal coordinates
transport along symmetric points.
-/

import P.Arithmetic.A.AdelicGeometryStatementsOverScaledPoints

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.GaloisSymmetricFrames

open IntermediateField
open scoped NNReal

variable {L Ω V : Type} [Field L] [Field Ω] [Algebra L Ω] [AddCommGroup V] [Module Ω V] {t : Ω} {r : ℕ}

theorem independent_sections_mono {N N' : FiniteIntermediateField L t} (hle : N.1 ≤ N'.1) {ν : NormalizedPlace L t → V → ℝ≥0} {e : Fin r → V}
    (hR : IsGaloisEquivariantNormFamily N ν e) : IsGaloisEquivariantNormFamily N' ν e := fun γ b b' hm a =>
  hR (AlgEquiv.ofRingEquiv (f := γ.toRingEquiv) fun x => γ.commutes ⟨x, hle x.2⟩) b b' hm a

theorem map_mem_of_is_galois {N N' : FiniteIntermediateField L t} (hG : IsGalois L⟮t⟯ N'.1) (γ : Ω ≃ₐ[N.1] Ω) {x : Ω}
    (hx : x ∈ N'.1) : γ x ∈ N'.1 := by
  have : Normal L⟮t⟯ N'.1 := hG.to_normal
  let σ : Ω ≃ₐ[L⟮t⟯] Ω := AlgEquiv.ofRingEquiv (f := γ.toRingEquiv) fun y =>
    γ.commutes ⟨algebraMap L⟮t⟯ Ω y, N.1.algebraMap_mem y⟩
  rw [← AlgHom.fieldRange_of_normal (E := N'.1) ((σ : Ω →ₐ[L⟮t⟯] Ω).comp N'.1.val)]
  exact ⟨⟨x, hx⟩, rfl⟩

theorem sum_smul_sum_smul (a : Fin r → Ω) (G : Fin r → Fin r → Ω) (e : Fin r → V) :
    ∑ i, a i • ∑ j, G i j • e j = ∑ j, (∑ i, a i * G i j) • e j := by
  simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
  exact Finset.sum_comm

theorem orthonormal_of_conjugate_coeffs {N : FiniteIntermediateField L t} {ν : NormalizedPlace L t → V → ℝ≥0} {e : Fin r → V} (hR : IsGaloisEquivariantNormFamily N ν e)
    (γ : Ω ≃ₐ[N.1] Ω) {b b' : NormalizedPlace L t} (hm : b.IsPullbackBy γ b') (G : Fin r → Fin r → Ω)
    (hNear : IsOrthonormal2 b'.1 (ν b') fun i => ∑ j, G i j • e j) :
    IsOrthonormal2 b.1 (ν b) fun i => ∑ j, γ (G i j) • e j := by
  intro a
  have hsum : ∀ j, (∑ i, a i * γ (G i j)) = γ (∑ i, γ.symm (a i) * G i j) := fun j => by
    simp [map_sum, map_mul]
  rw [sum_smul_sum_smul]
  simp only [hsum]
  rw [← hR γ b b' hm, ← sum_smul_sum_smul, hNear]
  congr 1
  funext i
  rw [hm, AlgEquiv.apply_symm_apply]

end ArithmeticCore.ValuedFunctionFields.GaloisSymmetricFrames

namespace ArithmeticCore.ValuedFunctionFields

open IntermediateField

theorem uniform_adaptation_step_holds : UniformAdaptationStep := by
  intro _ hBlockBound _ hTorsionProd bound_of_input L Ω _ _ _ t hB V _ _ _ _ _ _ _ _ N ν r e he hR hA
  classical
  have hM := hBlockBound L Ω t hB
  obtain ⟨-, -, -, hlBound⟩ := hTorsionProd L Ω t hB V V V ν r e hA he
  obtain ⟨s, hs⟩ := hM.finite N _ hlBound
  have hD : ∀ b : NormalizedPlace L t, ∃ (g : Matrix (Fin r) (Fin r) Ω) (c : Fin r → Ω), (∀ i j, g i j ∈ N.1) ∧
      IsOrthonormal2 b.1 (ν b) fun i => c i • ∑ j, g i j • e j :=
    fun b => bound_of_input L Ω t hB V V V N ν r e b he hR (hA.1 b)
  choose g c hg hNear using hD
  obtain ⟨N', hle, hmem, hGalois⟩ := hM.level N (s.biUnion fun b => Finset.univ.image (c b))
  refine ⟨N', hle, GaloisSymmetricFrames.independent_sections_mono hle hR, fun b => ?_⟩
  rcases hs b with hb | ⟨b', hb', hAgreement⟩
  · refine ⟨1, fun i j => ?_, ?_⟩
    · by_cases h : i = j <;> simp [Matrix.one_apply, h, N'.1.one_mem, N'.1.zero_mem]
    · simpa [Matrix.one_apply] using hb
  · obtain ⟨γ, hγ⟩ := hM.conj N b b' hAgreement
    have hc : ∀ i, c b' i ∈ N'.1 := fun i =>
      hmem _ (Finset.mem_biUnion.2 ⟨b', hb', Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
    refine ⟨fun i j => γ (c b' i * g b' i j),
      fun i j => GaloisSymmetricFrames.map_mem_of_is_galois hGalois γ (N'.1.mul_mem (hc i) (hle (hg b' i j))), ?_⟩
    refine GaloisSymmetricFrames.orthonormal_of_conjugate_coeffs hR γ hγ _ ?_
    simpa [Finset.smul_sum, smul_smul] using hNear b'

end ArithmeticCore.ValuedFunctionFields
