/- Reading edition
Shows the whole field is finitely generated over a finite extension and that points over a
fixed finite extension lie on a homogeneous hypersurface, concluding non-density of such
points.
-/

import P.Arithmetic.F.FinitenessOverFinitelyGeneratedFields
import P.Arithmetic.D.DensityObstructionViaEmptyEquationSystem
import P.Arithmetic.N.NonDensityFromProjectiveHeightBounds

noncomputable section

open MvPolynomial ArithmeticCore.V ArithmeticCore.V.SchemeSetting2

namespace ArithmeticCore.ImportedLogarithmicSpecialAck.PointNonDensity

open EmptySystemReduction HeightToNonDensity

theorem intermediateField_fg_top (k F : Type) [Field k] [Field F] [Algebra k F]
    [FiniteDimensional k F] : (⊤ : IntermediateField k F).FG :=
  IntermediateField.fg_of_fg_toSubalgebra _ (by
    rw [IntermediateField.top_toSubalgebra]
    exact Algebra.FiniteType.out)

theorem exists_homogeneous_vanishing_on_points (hFI : FiniteIntegralRatioImage) {k K : Type} [Field k] [CharZero k] [Field K]
    [Algebra k K] (hk : (⊤ : IntermediateField ℚ k).FG) (Y : ImportedModel k K) {p m : ℕ} (τ : Fin p → K)
    (f : Fin (p + 1) → K) (hf : (emptyEquationSystem Y).HasIndependentRegularPowers m τ f) (F : Type) [Field F]
    [Algebra k F] [FiniteDimensional k F] :
    ∃ (H : MvPolynomial (Fin (Y.M + 1)) k) (d : ℕ), H.IsHomogeneous d ∧ aeval Y.x H ≠ 0 ∧
      ∀ y : Fin (Y.M + 1) → F, IsPointOf2 Y y → aeval y H = 0 := by
  obtain ⟨hp, ⟨hOmega2, g, hg, hGenusLe⟩, -⟩ := id hf
  let i₀ : Fin p := ⟨0, hp⟩
  let j : Fin (p + 1) := i₀.succ
  have hfNeZero2 : f 0 ≠ 0 := by
    rintro h
    apply hOmega2
    simp [power2, h]
  have hT : (PiTensorProduct.tprod K fun _ => wedgeD2 k p τ : PluriForm2 k K p m) ≠ 0 := by
    rintro h
    apply hOmega2
    simp [power2, h]
  have hfEq : f j = g i₀ * f 0 := by
    have h := hGenusLe i₀
    simp only [power2, smul_smul] at h
    exact smul_left_injective K hT h
  obtain ⟨e, q, c, hc, hq⟩ := exists_dual_of_linearIndependent Y f
  obtain ⟨G, hRelation3, hG, hGAtX, hfin⟩ := hFI k K Y (emptyEquationSystem Y) p m e τ f q c hk hf hc hq
  have hS := hfin F ∅ (intermediateField_fg_top k F)
  let T := (hS.image fun v => v i₀).toFinset
  refine ⟨G * q 0 * ∏ a ∈ T, homogeneousSubstitution6 (minpoly k a) (q j) (q 0),
    hRelation3 + e + ∑ a ∈ T, e * (minpoly k a).natDegree, ?_, ?_, ?_⟩
  · exact (hG.mul (hq 0).1).mul (IsHomogeneous.prod _ _ _ fun a _ => homogeneous_substitution_is_homogeneous _ (hq j).1 (hq 0).1)
  · have h0 : aeval Y.x (q 0) ≠ 0 := by
      rw [(hq 0).2]
      exact mul_ne_zero hc hfNeZero2
    simp only [map_mul, map_prod]
    refine mul_ne_zero (mul_ne_zero hGAtX h0) (Finset.prod_ne_zero_iff.mpr fun a _ => ?_)
    rw [aeval_homogeneous_substitution2 Y.x _ _ _ h0]
    refine mul_ne_zero (pow_ne_zero _ h0) fun h => ?_
    have ha : IsIntegral k a := Algebra.IsIntegral.isIntegral a
    have hDivBound : aeval Y.x (q j) / aeval Y.x (q 0) = g i₀ := by
      rw [(hq j).2, (hq 0).2, hfEq]
      field_simp
    rw [hDivBound] at h
    exact hg.transcendental i₀ ⟨minpoly k a, minpoly.ne_zero ha, h⟩
  · intro y hy
    by_contra hNonzero
    simp only [map_mul, map_prod] at hNonzero
    have hyEq3 : aeval y G ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hNonzero)
    have h0 : aeval y (q 0) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hNonzero)
    have hProdBound := right_ne_zero_of_mul hNonzero
    let v : Fin p → F := fun i => aeval y (q i.succ) / aeval y (q 0)
    have hWitness : ∃ y, IsPointOf2 Y y ∧ aeval y G ≠ 0 ∧ (emptyEquationSystem Y).IsValuativelyIntegral ∅ y ∧
        ∀ i, v i * aeval y (q 0) = aeval y (q i.succ) :=
      ⟨y, hy, hyEq3, fun _ _ l => l.elim0, fun i => div_mul_cancel₀ _ h0⟩
    have ha : v i₀ ∈ T := (Set.Finite.mem_toFinset _).mpr ⟨v, hWitness, rfl⟩
    apply Finset.prod_ne_zero_iff.mp hProdBound (v i₀) ha
    rw [aeval_homogeneous_substitution2 y _ _ _ h0, minpoly.aeval, mul_zero]

end ArithmeticCore.ImportedLogarithmicSpecialAck.PointNonDensity

namespace ArithmeticCore.ImportedLogarithmicSpecialAck

open EmptySystemReduction PointNonDensity in
theorem non_density_assembly : RatioFinitenessToDensityStep := by
  intro hFI k _ _ V F _ _ _ hk hDense2 hspec
  apply hDense2
  obtain ⟨p, m, τ, f, hp, hind, hreg⟩ := hspec
  obtain ⟨Y, ι, hx, hι, hsurj⟩ := exists_model_of_nonzero_coords V
  have hc : V.coord2 (ι 0) ≠ 0 := (coord_eq_zero_iff V _).not.2 (hι 0)
  have hFiberSum : (emptyEquationSystem Y).HasIndependentRegularPowers m τ f :=
    ⟨hp, hind, fun i O hO => regular_empty_system_of_regular_on Y O (hreg i O hO)⟩
  obtain ⟨H, d, hH, hHx, hHeightEq3⟩ := exists_homogeneous_vanishing_on_points hFI hk Y τ f hFiberSum F
  refine ⟨rename ι H, d, hH.rename_isHomogeneous,
    fun hmem => hHx ((aeval_model_eq_zero_iff_rename_mem V Y ι hx hc hH).2 hmem), fun y hy => ?_⟩
  have hPoint4 : IsPointOf2 Y (y ∘ ι) := by
    refine ⟨fun h0 => ?_, fun P e hP hPx => ?_⟩
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 hy.1
      have hXNotMem2 : X i ∉ V.ideal := fun hXNotMem2 => hi (by simpa using hy.2 _ hXNotMem2)
      obtain ⟨j, rfl⟩ := hsurj i hXNotMem2
      exact hi (congrFun h0 j)
    · rw [← aeval_rename]
      exact hy.2 _ ((aeval_model_eq_zero_iff_rename_mem V Y ι hx hc hP).1 hPx)
  rw [aeval_rename]
  exact hHeightEq3 (y ∘ ι) hPoint4

end ArithmeticCore.ImportedLogarithmicSpecialAck
