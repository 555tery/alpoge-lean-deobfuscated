/- Reading edition
Defines auxiliary coordinates from shifted ratios, chart coefficients and logarithmic
Jacobians, and expands a determinant as a weighted sum over coordinate choices.
-/

module
public import P.Consequences.W.WeightedChartCoefficientDeterminants
public import P.Consequences.N.NormalizedChartDerivativeFormula
public import P.Consequences.L.LogDerivativeDeterminantExpansion

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.CoordinateHeightReduction
open MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Vojta

variable (S : ProductCompatibility) {C : Type} [Field C] [CharZero C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C]
  {N p : ℕ} (θ : S.k) (lam : Fin p × Fin S.ω.g → S.E) (y : Fin N × Fin (S.r + 1) → C)

def shiftedChartRatio2 (j : Fin N) (b l : Fin (S.r + 1)) (ε : Fin 2) : gen (coordinateGenerators θ lam y) :=
  trivialAbelianVariety S θ lam y j l / trivialAbelianVariety S θ lam y j b + ((ε : ℕ) : gen (coordinateGenerators θ lam y))

theorem chart_coeff_value_mem_gen (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (j : Fin N) (b : Fin (S.r + 1)) (i : Fin p)
    (l : Fin (S.r + 1)) :
    ∑ a, algebraMap S.E C (lam (i, a)) * aeval (fun m => y (j, m) / y (j, b)) (S.ω.c a b l) ∈
      gen (coordinateGenerators θ lam y) :=
  sum_mem fun a _ => mul_mem (lambda_mem_gen S θ lam y _)
    (NoNumberFieldSpecialisation.aeval_mem_subalgebra (gen (coordinateGenerators θ lam y)).toSubalgebra
        (algebra_map_mem_gen_of_primitive_element S θ lam y hθ)
      (fun m => (div_mem (coord_mem_gen S θ lam y _) (coord_mem_gen S θ lam y _) : _ ∈ gen (coordinateGenerators θ lam y))) _)

def chartCoeff (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (j : Fin N) (b : Fin (S.r + 1)) (i : Fin p)
    (l : Fin (S.r + 1)) : gen (coordinateGenerators θ lam y) :=
  ⟨_, chart_coeff_value_mem_gen S θ lam y hθ j b i l⟩

def thetaInGen (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) : gen (coordinateGenerators θ lam y) :=
  ⟨algebraMap S.k C θ, algebra_map_mem_gen_of_primitive_element S θ lam y hθ θ⟩

def lambdaInGen (ia : Fin p × Fin S.ω.g) : gen (coordinateGenerators θ lam y) :=
  ⟨algebraMap S.E C (lam ia), lambda_mem_gen S θ lam y ia⟩

open Classical in
def shiftedChartRatios : Finset (gen (coordinateGenerators θ lam y)) :=
  Finset.univ.image fun q : Fin N × Fin (S.r + 1) × Fin (S.r + 1) × Fin 2 => shiftedChartRatio2 S θ lam y q.1 q.2.1 q.2.2.1 q.2.2.2

def frameLogJacobian3 {d : ℕ}
    (shiftDerivation : Basis (Fin d) (gen (coordinateGenerators θ lam y)) (Derivation ℚ (gen
        (coordinateGenerators θ lam y)) (gen (coordinateGenerators θ lam y))))
    (u : Fin d → gen (coordinateGenerators θ lam y)) : gen (coordinateGenerators θ lam y) :=
  (pairOfGenerators (coordinateGenerators θ lam y) shiftDerivation).logJacobian2 u

open Classical in
def frames {d : ℕ} (shiftDerivation : Basis (Fin d) (gen (coordinateGenerators θ lam y)) (Derivation ℚ (gen
    (coordinateGenerators θ lam y)) (gen (coordinateGenerators θ lam y)))) :
    Finset (Fin d → gen (coordinateGenerators θ lam y)) :=
  (Fintype.piFinset fun _ => shiftedChartRatios S θ lam y).filter fun β =>
      (pairOfGenerators (coordinateGenerators θ lam y) shiftDerivation).logJacobian2 β ≠ 0

open Classical in
def specialisationGenerators (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (n : Fin N → ℕ) {d : ℕ}
    (shiftDerivation : Basis (Fin d) (gen (coordinateGenerators θ lam y)) (Derivation ℚ (gen
        (coordinateGenerators θ lam y)) (gen (coordinateGenerators θ lam y)))) :
    Finset (gen (coordinateGenerators θ lam y)) :=
  shiftedChartRatios S θ lam y ∪
    (Finset.univ.image fun q : Fin N × Fin (S.r + 1) × Fin p × Fin (S.r + 1) =>
      chartCoeff S θ lam y hθ q.1 q.2.1 q.2.2.1 q.2.2.2) ∪
    (Finset.univ.image fun j => ((n j : gen (coordinateGenerators θ lam y)))⁻¹) ∪ {thetaInGen S θ lam y hθ} ∪
    (Finset.univ.image (lambdaInGen S θ lam y)) ∪
    (frames S θ lam y shiftDerivation).image (pairOfGenerators (coordinateGenerators θ lam y) shiftDerivation).logJacobian2

def specialisedParameters {F : Type} [Field F] (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (z : RationalPoint2
    (gen (coordinateGenerators θ lam y)) F) :
    Option (Fin p × Fin S.ω.g) → F :=
  fun q => q.elim (z.val (thetaInGen S θ lam y hθ)) fun ia => z.val (lambdaInGen S θ lam y ia)

def weightProduct {F κ : Type} [Fintype κ] (f : F → ℝ) (g : ℕ) (t : κ → F) : ℝ := ∏ q, max 1 (f (t q)) ^ g

theorem shifted_determinant_expansion2 (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (n : Fin N → ℕ) (o : Fin N → Fin (S.r + 1))
    (w : Derivation S.E C C → Fin p → C)
    (hy : ∀ j, 0 < n j ∧ S.ω.InChart2 (o j) (fun l => y (j, l)) ∧ ∀ (D : Derivation S.E C C) i,
      ∑ b, lam (i, b) • S.ω.value2 b (o j) (fun l => y (j, l)) D = n j • w D i)
    (j₀ : Fin N) {d : ℕ}
    (shiftDerivation : Basis (Fin d) (gen (coordinateGenerators θ lam y)) (Derivation ℚ (gen
        (coordinateGenerators θ lam y)) (gen (coordinateGenerators θ lam y))))
    (J : Fin d → Fin p) (j : Fin N) (b : Fin (S.r + 1)) (hb : y (j, b) ≠ 0) (ε : Fin (S.r + 1) → Fin 2)
    (hε0 : ∀ l ∈ S.ω.Λ b, ε l = 0) (hε : ∀ l ∉ S.ω.Λ b, shiftedChartRatio2 S θ lam y j b l (ε l) ≠ 0) :
    selectedRowDet S θ lam y hθ n o j₀ shiftDerivation J = ((n j : gen (coordinateGenerators θ lam y))⁻¹) ^ d *
      ∑ τ : Fin d → Fin (S.r + 1), (∏ i, chartCoeff S θ lam y hθ j b (J i) (τ i) *
        (if τ i ∈ S.ω.Λ b then 1 else shiftedChartRatio2 S θ lam y j b (τ i) (ε (τ i)))) *
        frameLogJacobian3 S θ lam y shiftDerivation fun i => shiftedChartRatio2 S θ lam y j b (τ i) (ε (τ i)) := by
  classical
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  haveI : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  have hE : ∀ e : S.E, IsAlgebraic ℚ (algebraMap S.E C e) := fun e =>
    (Algebra.IsAlgebraic.isAlgebraic e).algebraMap
  let h : Fin p → Derivation ℚ (gen (coordinateGenerators θ lam y)) (gen (coordinateGenerators θ lam y)) →
      gen (coordinateGenerators θ lam y) :=
    fun i D => ∑ l, coeff S θ lam y hθ n o j₀ i l * D (trivialAbelianVariety S θ lam y j₀ l)
  have hnNonneg : (n j₀ : C) ≠ 0 := Nat.cast_ne_zero.2 (hy j₀).1.ne'
  have hHtBound : ∀ (Δ : Derivation S.E C C) (D : Derivation ℚ (gen (coordinateGenerators θ lam y)) (gen (coordinateGenerators θ lam y))),
      (∀ t : gen (coordinateGenerators θ lam y), Δ (t : C) = (D t : C)) → ∀ i, w Δ i = (h i D : C) := by
    intro Δ D hΔ i
    have h1 := (hy j₀).2.2 Δ i
    rw [nsmul_eq_mul] at h1
    have h2 : w Δ i = (n j₀ : C)⁻¹ * ∑ a, lam (i, a) • S.ω.value2 a (o j₀) (fun l => y (j₀, l)) Δ := by
      rw [h1, inv_mul_cancel_left₀ hnNonneg]
    rw [h2]
    simp only [h, IntermediateField.coe_sum, IntermediateField.coe_mul, ← hΔ]
    simp only [coeff, normalizedCoeffValue, trivialAbelianVariety, importedLogForms.value2, Algebra.smul_def,
        Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => by ring
  have hx : ∀ l, y (j, l) / y (j, b) ∈ gen (coordinateGenerators θ lam y) := fun l =>
    div_mem (coord_mem_gen S θ lam y _) (coord_mem_gen S θ lam y _)
  have hPoint4 : ∀ l, (⟨_, hx l⟩ : gen (coordinateGenerators θ lam y)) = trivialAbelianVariety S θ lam y j l /
      trivialAbelianVariety S θ lam y j b := fun l =>
    Subtype.ext (by simp [trivialAbelianVariety])
  let ℓ : Fin (S.r + 1) → gen (coordinateGenerators θ lam y) := fun l => shiftedChartRatio2 S θ lam y j b l (ε l)
  let scaledCoeffs : Fin p → Fin (S.r + 1) → gen (coordinateGenerators θ lam y) := fun i l =>
    chartCoeff S θ lam y hθ j b i l * (if l ∈ S.ω.Λ b then 1 else ℓ l)
  have hK : ∀ i D, h i D = (n j : gen (coordinateGenerators θ lam y))⁻¹ * ∑ l, chartCoeff S θ lam y hθ j b i l *
      (if l ∈ S.ω.Λ b then D ⟨_, hx l⟩ / ⟨_, hx l⟩ else D ⟨_, hx l⟩) := by
    intro i D
    apply Subtype.val_injective
    rw [SimultaneousNonintegrality.weighted_forms_normalized_chart_eq S.homogeneous S.ω n o y (fun i a => lam (i, a)) w hy
      (gen (coordinateGenerators θ lam y)) hE h hHtBound j b hb hx D i]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs <;> push_cast <;> rfl
  have hPointwise : ∀ i (D : Derivation ℚ (gen (coordinateGenerators θ lam y)) (gen (coordinateGenerators θ lam y))) l,
      scaledCoeffs i l * (D (ℓ l) / ℓ l) = chartCoeff S θ lam y hθ j b i l *
        (if l ∈ S.ω.Λ b then D ⟨_, hx l⟩ / ⟨_, hx l⟩ else D ⟨_, hx l⟩) := by
    intro i D l
    by_cases hl : l ∈ S.ω.Λ b
    · have h0 : ℓ l = ⟨_, hx l⟩ := by simp [ℓ, shiftedChartRatio2, hε0 l hl, hPoint4]
      simp only [scaledCoeffs, hl, if_true, mul_one, h0]
    · have hD : D (ℓ l) = D ⟨_, hx l⟩ := by simp [ℓ, shiftedChartRatio2, hPoint4]
      simp only [scaledCoeffs, hl, if_false]
      rw [hD, mul_assoc, mul_div_cancel₀ _ (hε l hl)]
  have hh : ∀ i D, h i D = (n j : gen (coordinateGenerators θ lam y))⁻¹ * ∑ l, scaledCoeffs i l * (D (ℓ l) / ℓ l) := fun i D => by
    rw [hK]; exact congrArg _ (Finset.sum_congr rfl fun l _ => (hPointwise i D l).symm)
  exact SimultaneousNonintegrality.det_log_derivative_expansion shiftDerivation h _ scaledCoeffs ℓ hh J

end ArithmeticResults.LogCotangent2.CoordinateHeightReduction
