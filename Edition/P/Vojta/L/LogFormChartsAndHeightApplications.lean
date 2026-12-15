/- Reading edition
Defines chart representations and local estimates for logarithmic forms and assembles
conditional reductions to specialization height bounds, radical inequalities and
hypersurface non-density.
-/

module
public import P.Vojta.P.PairHeightConjectureReduction

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.importedCharts
open StatementData NumberField Height Real Module MvPolynomial

def chartEval2 (P : Pair) (b : Fin (P.M + 1)) (p : MvPolynomial (Fin (P.M + 1)) ℤ) : P.K :=
  aeval (fun i => P.x i / P.x b) p

structure PeriodRepresentation (P : Pair) (m k : ℕ) {N : ℕ} (f : Fin N → P.K) where
  hPair6 : ℕ
  pairing_radical_bound : ℕ
  chart2 : Fin hPair6 → Fin (P.M + 1)
  s : Fin hPair6 → MvPolynomial (Fin (P.M + 1)) ℤ
  r : Fin hPair6 → MvPolynomial (Fin (P.M + 1)) ℤ
  den : ℕ
  den_pos : 0 < den
  partition : ∀ b, ∑ t with chart2 t = b, chartEval2 P b (r t * s t) = den
  c : Fin hPair6 → Fin N → Fin pairing_radical_bound → MvPolynomial (Fin (P.M + 1)) ℤ
  u : Fin hPair6 → Fin pairing_radical_bound → Fin m → Fin P.n → P.K
  expand : ∀ t i, chartEval2 P (chart2 t) (s t) * (f i / P.x (chart2 t) ^ k) =
    ∑ a, chartEval2 P (chart2 t) (c t i a) * ∏ l, P.logJacobian2 (u t a l)
  unit : ∀ t a l i, u t a l i ≠ 0 ∧ ∀ j, ∃ (n : ℕ) (p p' : MvPolynomial (Fin (P.M + 1)) ℤ),
    chartEval2 P (chart2 t) (s t * P.g j ^ n) * u t a l i = chartEval2 P (chart2 t) p ∧
    chartEval2 P (chart2 t) (s t * P.g j ^ n) * (u t a l i)⁻¹ = chartEval2 P (chart2 t) p'

def logNorm2 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) : ℝ :=
  log (Ideal.absNorm w.maximalIdeal.asIdeal)

def IsBadFinitePlace (P : Pair) {F : Type} [Field F] [NumberField F] (y : Fin (P.M + 1) → F) (w : FinitePlace F) : Prop :=
  ∀ j, ∃ b, w (aeval y (P.g j)) < w (y b) ^ P.deg j

structure LocalChartBounds {F B ι κ μ : Type} [Field F] [NumberField F] {m : ℕ} (k R : ℕ) (y : κ → F) (x : μ → F)
    (J : B → F) (U : B → ι → F) (badLocus : FinitePlace F → Prop) (infiniteIdx : Fin m → InfinitePlace F → B)
    (finiteIdx : Fin m → FinitePlace F → B) : Prop where
  infinite : ∀ (w : InfinitePlace F) i, w (y i) ≤ R * (⨆ b, w (x b)) ^ k * ∏ l, w (J (infiniteIdx l w))
  finite : ∀ (w : FinitePlace F) i, w (R : F) * w (y i) ≤ (⨆ b, w (x b)) ^ k * ∏ l, w (J (finiteIdx l w))
  unit : ∀ w : FinitePlace F, w (R : F) = 1 → ¬ badLocus w → ∀ l i, w (U (finiteIdx l w) i) = 1

def PreservesHomogeneousRelations (P : Pair) {F : Type} [Field F] [CharZero F] (y : Fin (P.M + 1) → F) : Prop :=
  ∀ (e : ℕ) (p : MvPolynomial (Fin (P.M + 1)) ℚ), p.IsHomogeneous e → aeval P.x p = 0 → aeval y p = 0

def LogFormChartCover : Prop := ∀ (P : Pair) (m k N : ℕ) (f : Fin N → P.K),
  (∀ i, P.IsLogForm2 m k (f i)) → Nonempty (PeriodRepresentation P m k f)

def LocalBoundsFromChartCover : Prop := ∀ (P : Pair) (m k N : ℕ) (f : Fin N → P.K), f ≠ 0 → PeriodRepresentation P m k f →
  ∃ (n R : ℕ) (u : Fin n → Fin P.n → P.K) (G : Finset P.K), 0 < R ∧ (∀ a i, u a i ≠ 0) ∧
    (∀ a, P.logJacobian2 (u a) ≠ 0) ∧ ∀ (F : Type) [Field F] [NumberField F] (z : RationalPoint2 P.K F), (∀ g ∈ G, g ∈ z.A) →
      (fun i => z.val (f i)) ≠ 0 ∧ (∀ a, z.val (P.logJacobian2 (u a)) ≠ 0) ∧ (∀ a i, z.val (u a i) ≠ 0) ∧
      (∃ j, aeval (fun b => z.val (P.x b)) (P.g j) ≠ 0) ∧
      ∃ (infiniteIdx : Fin m → InfinitePlace F → Fin n) (finiteIdx : Fin m → FinitePlace F → Fin n),
        LocalChartBounds k R (fun i => z.val (f i)) (fun b => z.val (P.x b)) (fun a => z.val (P.logJacobian2 (u a)))
          (fun a i => z.val (u a i)) (IsBadFinitePlace P fun b => z.val (P.x b)) infiniteIdx finiteIdx

def HeightBoundFromLocalEstimates : Prop := ∀ (F B ι κ μ : Type) [Field F] [NumberField F] [Fintype B] [Fintype ι] [Fintype κ]
  [Fintype μ] (m k R : ℕ) (y : κ → F) (x : μ → F) (J : B → F) (U : B → ι → F) (badLocus : FinitePlace F → Prop)
  (infiniteIdx : Fin m → InfinitePlace F → B) (finiteIdx : Fin m → FinitePlace F → B), 0 < R → y ≠ 0 → x ≠ 0 →
  (∀ a, J a ≠ 0) → (∀ a i, U a i ≠ 0) → {w | badLocus w}.Finite → LocalChartBounds k R y x J U badLocus infiniteIdx finiteIdx →
  logHeight y ≤ k * logHeight x + ∑ l, placeLogSum J U (infiniteIdx l) (finiteIdx l) + m * (∑ᶠ (w) (_ : badLocus w), logNorm2 w) +
    (m + 2) * finrank ℚ F * log R

def TruncatedCountProperties : Prop := ∀ (P : Pair) (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F),
  P.truncCount2 y = (∑ᶠ (w) (_ : IsBadFinitePlace P y w), logNorm2 w) / finrank ℚ F ∧ 0 ≤ P.truncCount2 y ∧
    ((∃ j, aeval y (P.g j) ≠ 0) → {w | IsBadFinitePlace P y w}.Finite)

def LogFormSpecializationEstimate : Prop := ∀ (𝒟 : Set ℕ) (err : ℝ → ℝ → ℝ), LogJacobianHeightBound3 𝒟 err →
  ∀ (P : Pair) (m k N : ℕ) (f : Fin N → P.K), (∀ i, P.IsLogForm2 m k (f i)) → f ≠ 0 → ∀ ε > (0 : ℝ),
    ∃ U : P.SpecializationModel f, ∀ d ∈ 𝒟, ∃ C C' : ℝ, P.SpecializationHeightBound m k U d ε fun L => m * (err C L / d) + C'

def SpecializationFromChartEstimates : Prop := LogFormChartCover → LocalBoundsFromChartCover → HeightBoundFromLocalEstimates → TruncatedCountProperties → LogFormSpecializationEstimate

def HeightConsequencesFromSpecialization : Prop := TruncatedCountProperties → LogFormSpecializationEstimate → HeightToPairBoundStep ∧ AdditiveErrorToSharpBound

def RadicalInequalityPair : Prop := ∃ (P : Pair) (f : Fin 2 → P.K), (∀ i, P.IsLogForm2 1 0 (f i)) ∧ ∀ U : P.SpecializationModel f, ∃ B : ℝ,
  ∀ (d : ℕ) (ε : ℝ) (err : ℝ → ℝ), P.SpecializationHeightBound 1 0 U d ε err →
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : F, x ≠ 0 → x ≠ 1 →
      ht x ≤ B ∨ (1 - ε) * ht x ≤ logarithmicRadical2 x + err (log |(discr F : ℝ)|)

def RadicalReductionFromPair : Prop := RadicalInequalityPair → CombinedConsequences

def ExtensionOfHomogeneousPoints : Prop := ∀ (P : Pair) (A : Subalgebra ℚ P.K) (hx : ∀ b, P.x b ∈ A), A.FG →
  ∃ (e : ℕ) (G : MvPolynomial (Fin (P.M + 1)) ℤ), G.IsHomogeneous e ∧ aeval P.x G ≠ 0 ∧
    ∀ (F : Type) [Field F] [CharZero F] (y : Fin (P.M + 1) → F), y 0 = 1 → PreservesHomogeneousRelations P y → aeval y G ≠ 0 →
      ∃ φ : A →ₐ[ℚ] F, ∀ b, φ ⟨P.x b, hx b⟩ = y b

def SmoothHomogeneousPolynomialPrime : Prop := ∀ (K : Type) [Field K] [NumberField K] (n N : ℕ) (F : MvPolynomial (Fin n) K),
  3 ≤ n → 0 < N → F.IsHomogeneous N →
  (∀ x : Fin n → AlgebraicClosure K, (∀ i, aeval x (pderiv i F) = 0) → x = 0) → Prime F

structure ImportedModel {K : Type} [Field K] (P : Pair) (F : MvPolynomial (Fin (P.n + 2)) K) where
  ι : K →+* P.K
  z : Fin (P.n + 2) → P.K
  z_zero : z 0 = 1
  e : Fin (P.M + 1) → Fin (P.n + 2)
  γ : Fin (P.M + 1) → K
  aeval_sum_eq_zero_iff_coeffs_eq_zero : e 0 = 0
  hXOneOrVar : ∀ b, P.x b = ι (γ b) * z (e b)
  jet_block_map_eq_top : ∀ i, ∃ b, e b = i
  algebra_map_mem_gen_of_primitive_element : ∀ b c, ι c ∈ P.chart2 b
  empty : ∀ j, P.g j = 1
  generic2 : ∀ (d : ℕ) (p : MvPolynomial (Fin (P.n + 2)) K), p.IsHomogeneous d → (eval₂ ι z p = 0 ↔ F ∣ p)
  dual : ∀ i j : Fin P.n, P.shiftDerivation j (z i.succ.castSucc) = if i = j then 1 else 0

def HypersurfaceModelExistence : Prop := ∀ (K : Type) [Field K] [NumberField K] (n N : ℕ) (F : MvPolynomial (Fin (n + 2)) K),
  2 ≤ N → F.IsHomogeneous N → Prime F → pderiv (Fin.last _) F ≠ 0 →
  ∃ (P : Pair) (h : n = P.n), Nonempty (ImportedModel P (rename (Fin.cast (congrArg (· + 2) h)) F))

def HypersurfaceResidueLogForms : Prop := ∀ (K : Type) [Field K] [NumberField K] (P : Pair) (N : ℕ)
  (F : MvPolynomial (Fin (P.n + 2)) K) (X : ImportedModel P F), P.n + 2 < N → F.IsHomogeneous N →
  (∀ x : Fin (P.n + 2) → AlgebraicClosure K, (∀ i, aeval x (pderiv i F) = 0) → x = 0) →
  ∀ i, P.IsLogForm2 1 0 (X.z i / eval₂ X.ι X.z (pderiv (Fin.last _) F))

def NonDensityFromHypersurfaceModel : Prop := ExtensionOfHomogeneousPoints → SmoothHomogeneousPolynomialPrime → HypersurfaceModelExistence → HypersurfaceResidueLogForms → ConductorConsequence

theorem height_consequences_of_chart_bounds (cover : LogFormChartCover) (bounds2 : LocalBoundsFromChartCover) (sum : HeightBoundFromLocalEstimates) (count : TruncatedCountProperties)
    (forms2 : SpecializationFromChartEstimates) (hCount7 : HeightConsequencesFromSpecialization) : HeightToPairBoundStep ∧ AdditiveErrorToSharpBound :=
  hCount7 count (forms2 cover bounds2 sum count)

theorem radical_reduction_of_pair (pair : RadicalInequalityPair) (glue : RadicalReductionFromPair) : CombinedConsequences := glue pair

theorem non_density_of_hypersurface_inputs (points : ExtensionOfHomogeneousPoints) (prime : SmoothHomogeneousPolynomialPrime) (model : HypersurfaceModelExistence)
    (residue : HypersurfaceResidueLogForms) (glue : NonDensityFromHypersurfaceModel) : ConductorConsequence := glue points prime model residue

end ArithmeticCore.V.importedCharts
