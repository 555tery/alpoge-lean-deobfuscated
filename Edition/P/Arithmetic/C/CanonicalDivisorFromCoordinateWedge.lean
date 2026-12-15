/- Reading edition
Combines rank, matrix selection and differential form hypotheses to represent a canonical
divisor by a scalar multiple of the wedge of algebraically independent coordinates.
-/

module
public import P.Arithmetic.A.ArithmeticReductionStatements
public import P.Arithmetic.L.LocalRingsAndPointEvaluation

@[expose] public section

noncomputable section
namespace ArithmeticCore.Complete2.AtlasMainInequalityReduction
open NumberField Module TopologicalSpace ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.SchemeSetting2
    ArithmeticCore.Complete2 Variety2

theorem exists_smul_wedge_of_canonical (hR : KaehlerRankEqDim) (hD : DualBasisAndAlgebraicRelations) (hE : DetPairingExists) {k : Type}
    [Field k] [NumberField k] {V : Variety2 k} (K : V.Divisor2) (hK : K.IsCanonical2) (τ : Fin V.dim → V.K)
    (hτ : AlgebraicIndependent ℚ τ) : ∃ φ : V.K, K.IsDivisorOf2 (φ • wedge2 τ) := by
  obtain ⟨ω, hω⟩ := hK
  obtain ⟨-, shiftDerivation, hDerivative⟩ := hD k V τ hτ
  obtain ⟨E, hEAux, hEIndep⟩ := hE k V.K V.dim (hR k V) shiftDerivation
  have h1 : E (wedge2 τ) = 1 := by
    have hm : (Matrix.of fun i j => shiftDerivation j (τ i)) = 1 := by
      ext i j
      simp [hDerivative, Matrix.one_apply]
    rw [wedge2, hEAux, hm, Matrix.det_one]
  refine ⟨E ω, ?_⟩
  have hOmega : ω = E ω • wedge2 τ := by
    apply hEIndep
    rw [map_smul, h1, smul_eq_mul, mul_one]
  rwa [← hOmega]

end ArithmeticCore.Complete2.AtlasMainInequalityReduction
