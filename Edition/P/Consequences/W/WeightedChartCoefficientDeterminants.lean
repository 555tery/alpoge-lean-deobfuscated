/- Reading edition
Defines normalized weighted chart coefficients in the generated field and forms
determinants by pairing these coefficients with coordinate derivatives.
-/

module
public import P.Consequences.C.CombinedParameterAndCoordinateTuple
public import P.Consequences.N.NonzeroGeneratingCoordinates
public import P.Consequences.L.LogFormSpecialisationContradiction

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.CoordinateHeightReduction
open MvPolynomial Module ArithmeticCore.V.Vojta

variable (S : ProductCompatibility) {C : Type} [Field C] [CharZero C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C]
  {N p : ℕ} (θ : S.k) (lam : Fin p × Fin S.ω.g → S.E) (y : Fin N × Fin (S.r + 1) → C)

theorem coord_mem_gen (idx34 : Fin N × Fin (S.r + 1)) : y idx34 ∈ gen (coordinateGenerators θ lam y) :=
  IntermediateField.subset_adjoin _ _ ⟨some (.inr idx34), rfl⟩

theorem lambda_mem_gen (ia : Fin p × Fin S.ω.g) : algebraMap S.E C (lam ia) ∈ gen (coordinateGenerators θ lam y) :=
  IntermediateField.subset_adjoin _ _ ⟨some (.inl ia), rfl⟩

theorem algebra_map_mem_gen_of_primitive_element (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (t : S.k) :
    algebraMap S.k C t ∈ gen (coordinateGenerators θ lam y) := by
  have hThetaMem15 : algebraMap S.k C θ ∈ gen (coordinateGenerators θ lam y) := IntermediateField.subset_adjoin _ _ ⟨none, rfl⟩
  have ht : t ∈ IntermediateField.adjoin ℚ {θ} := hθ ▸ IntermediateField.mem_top
  have hMapEq12 : (IntermediateField.adjoin ℚ {θ}).map (IsScalarTower.toAlgHom ℚ S.k C) ≤ gen (coordinateGenerators θ lam y) := by
    rw [IntermediateField.adjoin_map, Set.image_singleton]
    exact IntermediateField.adjoin_le_iff.2 (Set.singleton_subset_iff.2 hThetaMem15)
  exact hMapEq12 ⟨t, ht, rfl⟩

def trivialAbelianVariety (j : Fin N) (l : Fin (S.r + 1)) : gen (coordinateGenerators θ lam y) := ⟨y (j, l), coord_mem_gen S θ lam y (j, l)⟩

def normalizedCoeffValue (n : Fin N → ℕ) (o : Fin N → Fin (S.r + 1)) (j : Fin N) (i : Fin p) (l : Fin (S.r + 1)) : C :=
  (n j : C)⁻¹ * ∑ a, algebraMap S.E C (lam (i, a)) * aeval (fun m => y (j, m)) (S.ω.c a (o j) l)

theorem normalized_coeff_value_mem_gen (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (n : Fin N → ℕ) (o : Fin N → Fin (S.r + 1))
    (j : Fin N) (i : Fin p) (l : Fin (S.r + 1)) : normalizedCoeffValue S lam y n o j i l ∈ gen (coordinateGenerators θ lam y) := by
  refine mul_mem (inv_mem (natCast_mem _ _)) (sum_mem fun a _ => mul_mem (lambda_mem_gen S θ lam y _) ?_)
  exact NoNumberFieldSpecialisation.aeval_mem_subalgebra (gen (coordinateGenerators θ lam y)).toSubalgebra (algebra_map_mem_gen_of_primitive_element S θ lam y hθ)
    (fun m => coord_mem_gen S θ lam y (j, m)) _

def coeff (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (n : Fin N → ℕ) (o : Fin N → Fin (S.r + 1)) (j : Fin N)
    (i : Fin p) (l : Fin (S.r + 1)) : gen (coordinateGenerators θ lam y) :=
  ⟨normalizedCoeffValue S lam y n o j i l, normalized_coeff_value_mem_gen S θ lam y hθ n o j i l⟩

def selectedRowDet (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (n : Fin N → ℕ) (o : Fin N → Fin (S.r + 1)) (j₀ : Fin N) {d : ℕ}
    (shiftDerivation : Basis (Fin d) (gen (coordinateGenerators θ lam y)) (Derivation ℚ (gen (coordinateGenerators θ lam y)) (gen (coordinateGenerators θ lam y))))
    (J : Fin d → Fin p) : gen (coordinateGenerators θ lam y) :=
  (Matrix.of fun i t => ∑ l, coeff S θ lam y hθ n o j₀ (J i) l * shiftDerivation t (trivialAbelianVariety S θ lam y j₀ l)).det

end ArithmeticResults.LogCotangent2.CoordinateHeightReduction
