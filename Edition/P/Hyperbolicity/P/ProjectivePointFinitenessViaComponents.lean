/- Reading edition
Recognises points of a projective variety by vanishing of homogeneous ideal elements and
assembles a finiteness statement for rational points from component extraction and
valuative form inputs.
-/

import P.Hyperbolicity.A.AlgebraicImplicationsForValuativeBounds

noncomputable section

open MvPolynomial ArithmeticCore.V.SchemeSetting2

namespace ArithmeticCore.Hyperbolic2

namespace ProjectivePointFiniteness2

theorem isPoint_of_homogeneous_vanishing {F : Type} [Field F] (V : ImportedProjVariety F)
    {x : Fin (V.M + 1) → F} (hx : x ≠ 0)
    (h : ∀ (g : MvPolynomial (Fin (V.M + 1)) F) (e : ℕ), g.IsHomogeneous e → g ∈ V.ideal →
      aeval x g = 0) : V.IsPoint2 x := by
  refine ⟨hx, fun p hp => ?_⟩
  rw [← sum_homogeneousComponent p, map_sum]
  exact Finset.sum_eq_zero fun i _ =>
    h _ i (homogeneousComponent_isHomogeneous i p) (V.homogeneous p hp i)

theorem rename_cast_self {F : Type} [Field F] {m : ℕ} (h : m = m) (g : MvPolynomial (Fin m) F) :
    rename (Fin.cast h) g = g := by
  have hc : (Fin.cast h : Fin m → Fin m) = id := funext fun i => Fin.ext rfl
  rw [hc, rename_id]
  rfl

end ProjectivePointFiniteness2

open ProjectivePointFiniteness2 in
theorem finite_points_of_component_extraction : ConstantCurveValuativeConclusionStep := by
  intro hB hC hHG k _ _ _ N G hGAux hG F _ _ _
  rcases N with _ | M
  · refine Set.Finite.subset Set.finite_empty fun x _ => ?_
    exact x.rep_nonzero (Subsingleton.elim _ _)
  by_contra hinf
  obtain ⟨V, hM, n, Q, hn, hQSpec, hQP, hQ⟩ := hC F M _ hinf
  subst hM
  have key : ∀ (g : MvPolynomial (Fin (V.M + 1)) F) (e : ℕ), g.IsHomogeneous e →
      ((∀ x ∈ Q, aeval x.rep g = 0) ↔ g ∈ V.ideal) := by
    intro g e hg
    have h := (hQ g e hg).1
    rwa [rename_cast_self] at h
  let φ : F →ₐ[k] ℂ := IsAlgClosed.lift
  let _ : Algebra F ℂ := φ.toRingHom.toAlgebra
  have : IsScalarTower k F ℂ := IsScalarTower.of_algebraMap_eq fun a => (φ.commutes a).symm
  have hGMapMem : ∀ g ∈ G, map (algebraMap k F) g ∈ V.ideal := by
    intro g hg
    obtain ⟨e, he⟩ := hGAux g hg
    refine (key _ e (he.map _)).1 fun x hx => ?_
    rw [aeval_map_algebraMap]
    exact hQP hx g hg
  have hZeroSetProp : NoEntireCurve2 {y : ComplexVec (V.M + 1) | V.IsPoint2 y} := by
    intro f hf hzSpec
    refine hG f hf fun z => ⟨(hzSpec z).1, fun g hg => ?_⟩
    have h := (hzSpec z).2 _ (hGMapMem g hg)
    rwa [aeval_map_algebraMap] at h
  obtain ⟨hRegBase, m, ω, hω, hreg⟩ := hHG F V n hn hQSpec hZeroSetProp
  have hCriterion : IsGeneralType2 F V.functionField2 n := ⟨hRegBase, m, ω, hω, fun i O hO => hreg i O hO.1⟩
  obtain ⟨G', e, hGEquiv, hGPrime3, hG9⟩ := hB F V n hn hCriterion F
  refine hGPrime3 ((key G' e hGEquiv).1 fun x hx => hG9 x.rep ?_)
  exact isPoint_of_homogeneous_vanishing V x.rep_nonzero fun g e' hg hgV => (key g e' hg).2 hgV x hx

end ArithmeticCore.Hyperbolic2
