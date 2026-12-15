/- Reading edition
Defines generalized abc and hypersurface non-density conjectures alongside several height
and conductor bounds for specializations of logarithmic differential data.
-/

module
public import P.AdditionalResults.A.AbcAndEffectiveNumberFieldVariants

@[expose] public section

namespace StatementData

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def GeneralizedAbcConjecture : Prop := ∀ n : ℕ, 3 ≤ n → ∀ ε > (0 : ℝ), ∃ (G : MvPolynomial (Fin n) ℤ) (e : ℕ) (C : ℝ),
  G.IsHomogeneous e ∧ ¬ (∑ i, X i) ∣ G ∧
  ∀ a : Fin n → ℤ, ∑ i, a i = 0 → Finset.univ.gcd a = 1 → (∀ i, a i ≠ 0) → eval a G ≠ 0 →
    ∀ i, |(a i : ℝ)| ≤ C * (abcRadical (∏ j, a j).natAbs : ℝ) ^ (1 + ε)

def HypersurfaceNonDensity : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n N : ℕ) (F : MvPolynomial (Fin n) K),
  3 ≤ n → n < N → F.IsHomogeneous N →
  (∀ x : Fin n → AlgebraicClosure K, (∀ i, aeval x (pderiv i F) = 0) → x = 0) →
  ∃ G : MvPolynomial (Fin n) K, ¬ F ∣ G ∧ ∀ x : Fin n → K, eval x F = 0 → eval x G = 0

structure Pair : Type 1 where
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  M : ℕ
  x : Fin (M + 1) → K
  x_zero : x 0 = 1
  x_ne : ∀ b, x b ≠ 0
  auxProof : IntermediateField.adjoin ℚ (Set.range x) = ⊤
  n : ℕ
  shiftDerivation : Basis (Fin n) K (Derivation ℚ K K)
  r : ℕ
  g : Fin r → MvPolynomial (Fin (M + 1)) ℤ
  deg : Fin r → ℕ
  homogeneous : ∀ j, (g j).IsHomogeneous (deg j)
  proper : ∃ j, aeval x (g j) ≠ 0

attribute [instance] Pair.field Pair.charZero

namespace Pair
variable (P : Pair)

def chart2 (b : Fin (P.M + 1)) : Subalgebra ℚ P.K := Algebra.adjoin ℚ (Set.range fun i => P.x i / P.x b)

def RegularAt2 (b : Fin (P.M + 1)) (q : PrimeSpectrum (P.chart2 b)) (y : P.K) : Prop :=
  ∃ s : P.chart2 b, s ∉ q.asIdeal ∧ (s : P.K) * y ∈ P.chart2 b

def UnitOff2 (b : Fin (P.M + 1)) (q : PrimeSpectrum (P.chart2 b)) (u : P.K) : Prop :=
  u ≠ 0 ∧ ∀ j, ∃ N : ℕ, P.RegularAt2 b q (aeval (fun i => P.x i / P.x b) (P.g j) ^ N * u) ∧
    P.RegularAt2 b q (aeval (fun i => P.x i / P.x b) (P.g j) ^ N * u⁻¹)

noncomputable def logJacobian2 (u : Fin P.n → P.K) : P.K := (Matrix.of fun i j => P.shiftDerivation j (u i) / u i).det

def IsLogForm2 (m k : ℕ) (f : P.K) : Prop :=
  ∀ b q, ∃ (t : ℕ) (c : Fin t → P.K) (u : Fin t → Fin m → Fin P.n → P.K),
    (∀ a, P.RegularAt2 b q (c a)) ∧ (∀ a e i, P.UnitOff2 b q (u a e i)) ∧
      f / P.x b ^ k = ∑ a, c a * ∏ e, P.logJacobian2 (u a e)

noncomputable def truncCount2 {F : Type} [Field F] [NumberField F] (y : Fin (P.M + 1) → F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F))
    (_ : ∀ j, ∃ b, v.valuation F (aeval y (P.g j)) < v.valuation F (y b) ^ P.deg j),
      log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

structure SpecializationModel {N : ℕ} (f : Fin N → P.K) where
  A : Subalgebra ℚ P.K
  fg : A.FG
  mapped_mem_singleton_field : ∀ i, P.x i ∈ A
  adjoinMem : ∀ i, f i ∈ A

def SpecializationHeightBound (m k : ℕ) {N : ℕ} {f : Fin N → P.K} (U : P.SpecializationModel f) (d : ℕ) (ε : ℝ) (err : ℝ → ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ φ : U.A →ₐ[ℚ] F,
    logHeight (fun i => φ ⟨f i, U.adjoinMem i⟩) / d ≤ m * P.truncCount2 (fun i => φ ⟨P.x i, U.mapped_mem_singleton_field i⟩) +
      (k + ε) * (logHeight (fun i => φ ⟨P.x i, U.mapped_mem_singleton_field i⟩) / d) + err (log |(discr F : ℝ)|)
end Pair

def PairHeightConjecture : Prop := ∀ (P : Pair) (m k N : ℕ) (f : Fin N → P.K), (∀ i, P.IsLogForm2 m k (f i)) →
  ∀ d, ∀ ε > 0, ∃ (U : P.SpecializationModel f) (C : ℝ), P.SpecializationHeightBound m k U d ε fun L => C * (1 + L)

def UniformModelPairHeightConjecture : Prop := ∀ (P : Pair) (m k N : ℕ) (f : Fin N → P.K), (∀ i, P.IsLogForm2 m k (f i)) →
  ∀ ε > 0, ∃ U : P.SpecializationModel f, ∀ d, ∃ C : ℝ, P.SpecializationHeightBound m k U d ε fun L => C * (1 + L)

def SharpDiscriminantPairHeightBound : Prop := ∀ (P : Pair) (m k N : ℕ) (f : Fin N → P.K), (∀ i, P.IsLogForm2 m k (f i)) →
  ∀ d, ∀ ε > 0, ∃ (U : P.SpecializationModel f) (C : ℝ), P.SpecializationHeightBound m k U d ε fun L => m * (L / d) + C

def UnboundedSpecializationConductor : Prop := ∀ (P : Pair) (m : ℕ) (f : Fin (P.n + 1) → P.K), 0 < P.n → (∀ i, P.IsLogForm2 m 0 (f i)) →
  AlgebraicIndependent ℚ (fun i : Fin P.n => f i.succ / f 0) →
  ∀ (F : Type) [Field F] [NumberField F] (B : ℝ), ∃ U : P.SpecializationModel f,
    ∀ φ : U.A →ₐ[ℚ] F, B < P.truncCount2 fun i => φ ⟨P.x i, U.mapped_mem_singleton_field i⟩

end StatementData
