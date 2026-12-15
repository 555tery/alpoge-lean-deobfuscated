/- Reading edition
Computes the volume of a single vector as its norm and proves the line degree step by
spanning arguments over subspaces with torsion product bounds.
-/

import P.Arithmetic.A.AdelicGeometryStatementsOverScaledPoints

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.LineDegreeVolume

open scoped NNReal

theorem volume_singleton2 {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] (μ : V → ℝ≥0) (v : V) :
    determinantNorm Ω μ ![v] = μ v := by
  have hg : ∀ g : Matrix.SpecialLinearGroup (Fin 1) Ω, g.1 0 0 = 1 := fun g => by
    have h := g.2
    rwa [Matrix.det_fin_one] at h
  have hc : ∀ g : Matrix.SpecialLinearGroup (Fin 1) Ω,
      ∏ i, μ (∑ j, g.1 i j • (![v] : Fin 1 → V) j) = μ v := fun g => by
    simp [hg g]
  unfold determinantNorm
  simp only [hc, ciInf_const]

end ArithmeticCore.ValuedFunctionFields.LineDegreeVolume

namespace ArithmeticCore.ValuedFunctionFields

open LineDegreeVolume

theorem line_degree_step_holds : LineDegreeStep := by
  intro _ _ hSub hTorsionProd L Ω _ _ _ t hb V V' V'' _ _ _ _ _ _ ν W v hW hWitness hNz2
  have hSpan : Submodule.span Ω (Set.range ![v]) = Ω ∙ v := by
    rw [Set.range_unique]; rfl
  have hSAux : HasGaloisOrthonormalBasis ν (Ω ∙ v) :=
    hSub L Ω t hb V V' V'' ν W _ hW ((Submodule.span_singleton_le_iff_mem v W).2 hWitness)
  have hli : LinearIndependent Ω ![v] := linearIndependent_unique_iff.2 hNz2
  obtain ⟨hs, hdeg, -, -⟩ := hTorsionProd L Ω t hb V V' V'' ν 1 ![v] (hSpan ▸ hSAux) hli
  simp only [volume_singleton2] at hs hdeg
  exact ⟨hs, hSpan ▸ hdeg⟩

end ArithmeticCore.ValuedFunctionFields
