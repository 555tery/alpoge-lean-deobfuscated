/- Reading edition
Shows big divisor sections times powers of local equations lie in valuation rings
containing chart coordinates, and their ratios are algebraically independent over ℚ.
-/

module
public import P.Arithmetic.P.PairToAtlasTransferStatements
import P.Arithmetic.L.LocalRingsAndPointEvaluation

@[expose] public section

noncomputable section
namespace ArithmeticCore.Complete2.AtlasInequalityTransfer
open StatementData NumberField Height Module ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Main7 ArithmeticCore.V.Main7.HeightTransfer2
  ArithmeticCore.V.SchemeSetting2 Variety2

variable {k : Type} [Field k] [NumberField k] {V : Variety2 k} {q s : ℕ}

omit [NumberField k] in
theorem ne_zero_of_isEquationOn {D : V.Divisor2} {U : V.X.affineOpens} {f : V.K} (hU : ∃ x, x ∈ U.1)
    (hf : D.IsEquationOn2 U f) : f ≠ 0 := by
  obtain ⟨x, hx⟩ := hU
  rintro rfl
  exact (hf x hx).1 (zero_div _)

theorem section_mul_pow_mem_valuation {A : V.Divisor2} {m : ℕ} {σ : Fin (V.dim + 1) → V.K}
    (hA : A.IsBigBy2 m σ) (𝒜 : V.Atlas2 q s) {i : Fin (q + 1)} {a : V.K}
    (ha : A.IsEquationOn2 (𝒜.U i) a) (O : ValuationSubring V.K)
    (hO : ContainsCoords O (𝒜.t i)) (l : Fin (V.dim + 1)) : σ l * a ^ m ∈ O := by
  refine hO.mem_of_mem_adjoin (((𝒜.embedCoordVars i) _).1 fun x hx => ?_)
  have hx0 : A.eqn x ≠ 0 := A.eqn_ne_zero x
  have hsplit : σ l * a ^ m = σ l * A.eqn x ^ m * (a / A.eqn x) ^ m := by
    rw [div_pow, mul_assoc, mul_div_assoc', mul_div_cancel_left₀ _ (pow_ne_zero m hx0)]
  rw [hsplit]
  exact (localRing2 x).mul_mem (hA.2.2.1 l x) ((localRing2 x).pow_mem (ha x hx).2.1 m)

theorem section_ratios_independent {A : V.Divisor2} {m : ℕ} {σ : Fin (V.dim + 1) → V.K}
    (hA : A.IsBigBy2 m σ) : AlgebraicIndependent ℚ fun l : Fin V.dim => σ l.succ / σ 0 := by
  exact hA.2.2.2.restrictScalars (algebraMap ℚ k).injective

end ArithmeticCore.Complete2.AtlasInequalityTransfer
