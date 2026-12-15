/- Reading edition
Combines substitution and derivation identities with a choice of coordinates over an
algebraic closure and derivative control to establish the base condition.
-/

import P.Hypersurfaces.H.HypersurfaceReductionFrames
import P.Hypersurfaces.D.DescentOfDerivationAnnihilators

set_option autoImplicit false
namespace SmoothHypersurfaces2
open MvPolynomial

theorem base_of_substitution_and_derivatives : SubstitutionLaws → DerivationCriteria → NormalizedFrameExists → FrameDerivationRigidity → Base := by
  intro hbStep shiftDerivation isFormula_set_eq sl n d k K _ _ _ _ F hd hF hs
  obtain ⟨g, I, hg⟩ := isFormula_set_eq n d k (AlgebraicClosure K) ⊤ (map (algebraMap K _) F) hd
    (fun _ => ValuationSubring.mem_top _) (hF.map _)
    ⟨map ((algebraMap K (AlgebraicClosure K)).codRestrict (⊤ : ValuationSubring (AlgebraicClosure K))
      fun _ => ValuationSubring.mem_top _) F, by rw [map_map]; rfl, ((hbStep n K F).2.2.2.2.2.1 _ _).2.2.2.2 hs⟩
  have hfix : ∀ σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K,
      map (σ : AlgebraicClosure K →+* AlgebraicClosure K) (map (algebraMap K (AlgebraicClosure K)) F) =
        map (algebraMap K (AlgebraicClosure K)) F := fun σ => by
    rw [map_map]
    congr 2
    ext x
    exact σ.commutes x
  generalize map (algebraMap K (AlgebraicClosure K)) F = F' at hg hfix ⊢
  have hSelection : ∀ (D : Derivation k (AlgebraicClosure K) (AlgebraicClosure K)) α,
      (coeffDerivation2 D (subst g.val F')).coeff α = D ((subst g.val F').coeff α) :=
    fun D => ((hbStep n _ (subst g.val F')).2.2.2.2.2.2.2.2.2 k D).1
  obtain ⟨p, τ, h1, h2⟩ := DerivationAnnihilatorDescent.exists_independent_annihilator_tuple (k := k) (K := K) (L := AlgebraicClosure K)
    (fun D y hy => ((shiftDerivation k _).1 _ y).1 hy D fun s hs => hs) (subst g.val F').support
    (fun α => (subst g.val F').coeff α) (fun D hD α _ σ => by
      have e : subst (g⁻¹ * Matrix.GeneralLinearGroup.map (σ : AlgebraicClosure K →+* AlgebraicClosure K) g).val
          (subst g.val F') = map (σ : AlgebraicClosure K →+* AlgebraicClosure K) (subst g.val F') := by
        rw [(hbStep n _ F').2.1, ← Units.val_mul, mul_inv_cancel_left, ((hbStep n _ F').2.2.2.2.2.1 _ _).1, hfix]
        rfl
      have hsAux7 : NormalizedFrame k ⊤ (subst g.val F')
          (g⁻¹ * Matrix.GeneralLinearGroup.map (σ : AlgebraicClosure K →+* AlgebraicClosure K) g) I := by
        refine ⟨fun _ _ => ⟨ValuationSubring.mem_top _, ValuationSubring.mem_top _⟩, fun q => ?_, ?_⟩
        · obtain ⟨a, ha⟩ := hg.2.1 q
          refine ⟨a, ?_⟩
          rw [e, coeff_map, ← ha, IsScalarTower.algebraMap_apply k K (AlgebraicClosure K)]
          exact (σ.commutes _).symm
        · rw [e, ((hbStep n _ (subst g.val F')).2.2.2.2.2.1 _ _).2.2.1]
          apply DerivationAnnihilatorDescent.top_valuation_eq_one
          rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, _root_.map_ne_zero]
          intro h0
          have h3 := hg.2.2
          rw [h0, map_zero] at h3
          exact zero_ne_one h3
      obtain ⟨c, -, hc⟩ := (sl n k _ ⊤ _ _ I hsAux7 fun _ => ValuationSubring.mem_top _).1 α
      have h4 := hc D
      rw [e, coeff_map] at h4
      refine Eq.trans h4 (Finset.sum_eq_zero fun β hβ => ?_)
      rw [hD β hβ, mul_zero])
  have z : ∀ α, (0 : MvPolynomial (Fin n) (AlgebraicClosure K)).coeff α = 0 := fun _ => by simp
  refine ⟨p, τ, g, I, h1, hg, fun D => (h2 D).trans ⟨fun h => ?_, fun h α _ => ?_⟩⟩
  · refine MvPolynomial.ext _ _ fun α => (hSelection D α).trans (Eq.trans ?_ (z α).symm)
    by_cases hα : α ∈ (subst g.val F').support
    · exact h α hα
    · rw [notMem_support_iff.1 hα, map_zero]
  · rw [← hSelection, h, z]

end SmoothHypersurfaces2
