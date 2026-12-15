/- Reading edition
Defines exceptional primes using orders of j and j − 1728, together with inertia
conditions, matrix relations and torsion bases compatible with complex periods and
cyclotomic action.
-/

module
public import P.Consequences.T.TruncatedPrimeSumsAndJHeightStatements

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

section PrimeUnder

variable {F : Type} [Field F] [NumberField F]

def exceptionalJPrimes (M p : ℕ) (j : F) : Set (HeightOneSpectrum (𝓞 F)) :=
  {v | projectiveVanishingOrder v (6 * p : F) = 0 ∧
    ((0 < -projectiveVanishingOrder v j ∧ -projectiveVanishingOrder v j < M) ∨ (0 < projectiveVanishingOrder v j ∧
        ¬ (3 : ℤ) ∣ projectiveVanishingOrder v j) ∨
      (0 < projectiveVanishingOrder v (j - 1728) ∧ ¬ (2 : ℤ) ∣ projectiveVanishingOrder v (j - 1728)))}

variable {L : Type} [Field L] [NumberField L] [Algebra F L]

def LiesAbovePrime2 (w : HeightOneSpectrum (𝓞 L)) (v : HeightOneSpectrum (𝓞 F)) : Prop :=
  w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 L)) = v.asIdeal

noncomputable def relativeRamificationIndex (w : HeightOneSpectrum (𝓞 L)) : ℕ :=
  w.asIdeal.ramificationIdx (𝓞 F)

def IsInertiaAt2 (w : HeightOneSpectrum (𝓞 L)) (σ : L ≃ₐ[F] L) : Prop :=
  ∀ x : L, w.valuation L x ≤ 1 → w.valuation L (σ x - x) < 1

end PrimeUnder

section Torsion

variable {F L : Type} [Field F] [Field L] [Algebra F L]

open Classical in
def RepresentsTorsionAction {W : WeierstrassCurve F} {p : ℕ}
    (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point) (σ : L ≃ₐ[F] L)
    (M : Matrix (Fin 2) (Fin 2) (ZMod p)) : Prop :=
  ∀ v, WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[F] L) (e v) = e (M.mulVec v)

open Classical in
def torsionGaloisImage {W : WeierstrassCurve F} {p : ℕ}
    (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point) :
    Subgroup (GL (Fin 2) (ZMod p)) :=
  Subgroup.closure {g | ∃ σ : L ≃ₐ[F] L, RepresentsTorsionAction e σ (g : Matrix (Fin 2) (Fin 2) (ZMod p))}

end Torsion

open Classical in
structure CompatibleTorsionBasis (F L : Type) [Field F] [Field L] [Algebra F L] (W : WeierstrassCurve F) (p : ℕ)
    (ι : L →+* ℂ) (ζ : L) where
  e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point
  embed_injective2 : Function.Injective e
  torsionMemRange : ∀ T, p • T = 0 → T ∈ e.range
  τ : ℍ
  lattice : ∃ Λ : PeriodPair, IsCompatiblePeriodPair (W.map (ι.comp (algebraMap F L))) Λ ∧
    (τ : ℂ) = Λ.ω₁ / Λ.ω₂ ∧ ∀ v, v ≠ 0 → ι ((e v).xRep 0) =
      Λ.weierstrassP (((v 0).val * Λ.ω₂ - (v 1).val * Λ.ω₁) / p) - ι (algebraMap F L W.b₂) / 12
  cyclotomic : ∀ (σ : L ≃ₐ[F] L) (M : Matrix (Fin 2) (Fin 2) (ZMod p)),
    RepresentsTorsionAction e σ M → σ ζ = ζ ^ M.det.val

def IntertwinesOrScalesTracelessPart {p : ℕ} (ψ M₁ M₂ : Matrix (Fin 2) (Fin 2) (ZMod p)) : Prop :=
  ψ * M₁ = M₂ * ψ ∨ (M₁ = M₂ ∧ ∃ c : ZMod p,
    M₁ * ((2 : ZMod p) • ψ - ψ.trace • 1) = c • (((2 : ZMod p) • ψ - ψ.trace • 1) * M₁))

def exceptionalJPairPrimes {F : Type} [Field F] [NumberField F] (M p : ℕ) (j₁ j₂ : F) :
    Set (HeightOneSpectrum (𝓞 F)) :=
  {v | projectiveVanishingOrder v (6 * p : F) = 0 ∧ -(M : ℤ) < projectiveVanishingOrder v j₁ ∧ -(M : ℤ) < projectiveVanishingOrder v j₂ ∧
    (IsExceptionalJOrder v j₁ ∨ IsExceptionalJOrder v j₂)}

noncomputable def fourthRootThreshold (p : ℕ) : ℝ := ⌊(p : ℝ) ^ (1 / 4 : ℝ) / 3⌋₊ / 3

noncomputable def squareRootThreshold (p : ℕ) : ℝ := (p : ℝ) ^ (1 / 2 : ℝ) / 10

end ArithmeticResults
