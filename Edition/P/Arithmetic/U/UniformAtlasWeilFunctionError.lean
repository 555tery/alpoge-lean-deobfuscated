/- Reading edition
Combines local bounds across finitely many atlas charts to control the error between a
Weil function and the negative logarithm of a local equation norm.
-/

module
public import P.Arithmetic.A.ArithmeticReductionStatements
public import P.Arithmetic.L.LocalRingsAndPointEvaluation

@[expose] public section

noncomputable section
namespace ArithmeticCore.Complete2.AtlasMainInequalityReduction
open NumberField Module TopologicalSpace ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.SchemeSetting2
    ArithmeticCore.Complete2 Variety2

private theorem place_bound_le_bound_prod (hL : ProductFormulaProperties) {F : Type} [Field F] [NumberField F] (w : IndexSet F) {ι : Type}
    [Fintype ι] [DecidableEq ι] (M : ι → ℕ+) (i : ι) : w.bound (M i) ≤ w.bound (∏ j, M j) := by
  have hB := (hL F).2.1 w
  rw [← Finset.mul_prod_erase Finset.univ M (Finset.mem_univ i), (hB _ _).2.1]
  have h1 := (hB (M i) 1).1
  have h2 := (hB (∏ j ∈ Finset.univ.erase i, M j) 1).1
  nlinarith

theorem uniform_atlas_weil_function_error (hL : ProductFormulaProperties) (hW : LocalWeilEquationBound) {k :
    Type} [Field k] [NumberField k] {V : Variety2 k}
    {q s : ℕ} (𝒜 : V.Atlas2 q s) (D : V.Divisor2) (l : V.LocalHeight2) (f : Fin (q + 1) → V.K)
    (hl : D.IsWeilFunction2 l) (hf : ∀ i, D.IsEquationOn2 (𝒜.U i) (f i)) (N : ℕ+) :
    ∃ N' : ℕ+, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.RationalPoint2 F) (w : IndexSet F) (i : Fin (q + 1)),
      P.pt ∈ (𝒜.U i).1 → P.pt ∉ D.support2 → (∀ j, w.norm (P.value2 (𝒜.t i j)) ≤ w.bound N) →
        |l F P w + Real.log (w.norm (P.value2 (f i)))| ≤ Real.log (w.bound N') := by
  classical
  choose M hM using fun i => hW k V D l (𝒜.U i) (f i) s (𝒜.t i) hl (hf i) (𝒜.embedCoordVars i) N
  refine ⟨∏ i, M i, fun F _ _ _ P w i hU hD hb => ?_⟩
  refine (hM i F P w hU hD hb).trans (Real.log_le_log ?_ (place_bound_le_bound_prod hL w M i))
  exact lt_of_lt_of_le one_pos ((hL F).2.1 w (M i) 1).1

end ArithmeticCore.Complete2.AtlasMainInequalityReduction
