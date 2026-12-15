/- Reading edition
Combines a finite generation lemma for field extensions with chain monotonicity to
assemble finiteness of rational points on projective sets without entire curves, and of
those off a hyperbolic exceptional locus.
-/

import P.Hyperbolicity.F.FinitenessStatementsForProjectiveSets
import P.Hyperbolicity.P.ProjectivePointFinitenessViaComponents

noncomputable section

open MvPolynomial ArithmeticCore.V.SchemeSetting2

namespace ArithmeticCore.Hyperbolic2

namespace ArithmeticFiniteness

theorem fg_top_of_finiteDimensional (k F : Type) [Field k] [CharZero k] [Field F] [CharZero F]
    [Algebra k F] [FiniteDimensional k F] (hk : (⊤ : IntermediateField ℚ k).FG) :
    (⊤ : IntermediateField ℚ F).FG := by
  rw [IntermediateField.fg_top_iff] at hk ⊢
  exact Algebra.EssFiniteType.comp ℚ k F

theorem ImportedChain.mono {N : ℕ} {S T : Set (ComplexVec N)} (hST : S ⊆ T) {L : ℝ} {p q : ComplexVec N}
    (h : ImportedChain S L p q) : ImportedChain T L p q := by
  induction h with
  | refl p c hc => exact ImportedChain.refl p c hc
  | step L p X a c hX hSubset52 ha hc _ ih =>
    exact ImportedChain.step L p X a c hX (fun z hz => hST (hSubset52 z hz)) ha hc ih

end ArithmeticFiniteness

open ProjectivePointFiniteness2 ArithmeticFiniteness

theorem finite_points_of_no_entire_curve : noEntireCurveFinitenessReduction := by
  intro hFinitenessAux hC hHG k _ _ _ N G hk hIntegral79 hG F _ _ _
  rcases N with _ | M
  · refine Set.Finite.subset Set.finite_empty fun x _ => ?_
    exact x.rep_nonzero (Subsingleton.elim _ _)
  by_contra hinf
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨V, hM, n, Q, hn, hQNe9, hQP, hQ⟩ := hC F M _ hinf
  subst hM
  have key : ∀ (g : MvPolynomial (Fin (V.M + 1)) F) (e : ℕ), g.IsHomogeneous e →
      ((∀ x ∈ Q, aeval x.rep g = 0) ↔ g ∈ V.ideal) := by
    intro g e hg
    have h := (hQ g e hg).1
    rwa [rename_cast_self] at h
  let φ : F →ₐ[k] ℂ := IsAlgClosed.lift
  let _ : Algebra F ℂ := φ.toRingHom.toAlgebra
  have : IsScalarTower k F ℂ := IsScalarTower.of_algebraMap_eq fun a => (φ.commutes a).symm
  have hMapMem2 : ∀ g ∈ G, map (algebraMap k F) g ∈ V.ideal := by
    intro g hg
    obtain ⟨e, he⟩ := hIntegral79 g hg
    refine (key _ e (he.map _)).1 fun x hx => ?_
    rw [aeval_map_algebraMap]
    exact hQP hx g hg
  have hZeroSetProp : NoEntireCurve2 {y : ComplexVec (V.M + 1) | V.IsPoint2 y} := by
    intro f hf hzSpec
    refine hG f hf fun z => ⟨(hzSpec z).1, fun g hg => ?_⟩
    have h := (hzSpec z).2 _ (hMapMem2 g hg)
    rwa [aeval_map_algebraMap] at h
  have hHeightBound51 := hHG F V n hn hQNe9 hZeroSetProp
  have hF : (⊤ : IntermediateField ℚ F).FG := fg_top_of_finiteDimensional k F hk
  obtain ⟨G', e, hHomog3, hGPrime3, hfin⟩ := hFinitenessAux F V n hn hF hHeightBound51
  have hRelNeTop4 := hfin F (IntermediateField.fg_top F F)
  have hInfiniteZeros2 : {x ∈ Q | aeval x.rep G' = 0}.Infinite := by
    intro hfz
    refine (hQ G' e hHomog3).2.2 ((hfz.union hRelNeTop4).subset fun x hx => ?_)
    by_cases h : aeval x.rep G' = 0
    · exact Or.inl ⟨hx, h⟩
    · refine Or.inr ⟨isPoint_of_homogeneous_vanishing V x.rep_nonzero fun g e' hg hgV => ?_, h⟩
      exact (key g e' hg).2 hgV x hx
  exact hGPrime3 ((key G' e hHomog3).1 ((hQ G' e hHomog3).2.1 hInfiniteZeros2))

theorem finite_points_off_hyperbolic_locus : hyperbolicModuloFinitenessReduction := by
  intro hFinitenessAux hC hMLe7 k _ _ _ N G H hk hIntegral79 hG F _ _ _
  rcases N with _ | M
  · refine Set.Finite.subset Set.finite_empty fun x _ => ?_
    exact x.rep_nonzero (Subsingleton.elim _ _)
  by_contra hinf
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨V, hM, n, Q, hn, hQNe9, hQP, hQ⟩ := hC F M _ hinf
  subst hM
  have key : ∀ (g : MvPolynomial (Fin (V.M + 1)) F) (e : ℕ), g.IsHomogeneous e →
      ((∀ x ∈ Q, aeval x.rep g = 0) ↔ g ∈ V.ideal) := by
    intro g e hg
    have h := (hQ g e hg).1
    rwa [rename_cast_self] at h
  let φ : F →ₐ[k] ℂ := IsAlgClosed.lift
  let _ : Algebra F ℂ := φ.toRingHom.toAlgebra
  have : IsScalarTower k F ℂ := IsScalarTower.of_algebraMap_eq fun a => (φ.commutes a).symm
  have hMapMem2 : ∀ g ∈ G, map (algebraMap k F) g ∈ V.ideal := by
    intro g hg
    obtain ⟨e, he⟩ := hIntegral79 g (Or.inl hg)
    refine (key _ e (he.map _)).1 fun x hx => ?_
    rw [aeval_map_algebraMap]
    exact (hQP hx).1 g hg
  obtain ⟨x₀, hx₀⟩ := (hQ 0 0 (isHomogeneous_zero _ _ _)).2.2.nonempty
  obtain ⟨h, hH, hEvalNeZero10⟩ := (hQP hx₀).2
  obtain ⟨e, he⟩ := hIntegral79 h (Or.inr hH)
  have hRegularH : map (algebraMap k F) h ∉ V.ideal := fun hm => hEvalNeZero10 (by
    rw [← aeval_map_algebraMap F]
    exact (key _ e (he.map _)).2 hm x₀ hx₀)
  have hsub : {y : ComplexVec (V.M + 1) | V.IsPoint2 y} ⊆ {y | y ≠ 0 ∧ ∀ g ∈ G, aeval y g = 0} := by
    intro y hy
    refine ⟨hy.1, fun g hg => ?_⟩
    have h := hy.2 _ (hMapMem2 g hg)
    rwa [aeval_map_algebraMap] at h
  have hCongr3 : importedHyperbolicModulo {y : ComplexVec (V.M + 1) | V.IsPoint2 y}
      {y | aeval y (map (algebraMap k F) h) = 0} := by
    intro p hp q hq hch
    rcases hG p (hsub hp) q (hsub hq) fun ε hε => (hch ε hε).imp fun L hL =>
        ⟨hL.1, ArithmeticFiniteness.ImportedChain.mono hsub hL.2⟩ with hc | ⟨hRootAux14, hDeltaNe7⟩
    · exact Or.inl hc
    · refine Or.inr ⟨?_, ?_⟩
      · change aeval p (map (algebraMap k F) h) = 0
        rw [aeval_map_algebraMap]
        exact hRootAux14 h hH
      · change aeval q (map (algebraMap k F) h) = 0
        rw [aeval_map_algebraMap]
        exact hDeltaNe7 h hH
  have hHeightBound51 := hMLe7 F V n e _ hn hQNe9 (he.map _) hRegularH hCongr3
  have hF : (⊤ : IntermediateField ℚ F).FG := fg_top_of_finiteDimensional k F hk
  obtain ⟨G', e, hHomog3, hGPrime3, hfin⟩ := hFinitenessAux F V n hn hF hHeightBound51
  have hRelNeTop4 := hfin F (IntermediateField.fg_top F F)
  have hInfiniteZeros2 : {x ∈ Q | aeval x.rep G' = 0}.Infinite := by
    intro hfz
    refine (hQ G' e hHomog3).2.2 ((hfz.union hRelNeTop4).subset fun x hx => ?_)
    by_cases h : aeval x.rep G' = 0
    · exact Or.inl ⟨hx, h⟩
    · refine Or.inr ⟨isPoint_of_homogeneous_vanishing V x.rep_nonzero fun g e' hg hgV => ?_, h⟩
      exact (key g e' hg).2 hgV x hx
  exact hGPrime3 ((key G' e hHomog3).1 ((hQ G' e hHomog3).2.1 hInfiniteZeros2))

end ArithmeticCore.Hyperbolic2
