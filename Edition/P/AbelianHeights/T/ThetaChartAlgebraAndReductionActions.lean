/- Reading edition
Defines a rational theta chart algebra closed under normalized Jacobians, compatible chart
transformations, and a uniform reduction condition for positive levels divisible by four.
-/

module
public import P.AbelianHeights.S.SiegelChartThetaJacobians

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex

variable {g : ℕ}

open scoped ContDiff
open ArithmeticCore.HeightUnderFieldExtension

def thetaRootOfUnity (M : ℕ) : ℂ := exp (2 * Real.pi * I / (8 * M ^ 2))

def thetaJacobianAlgebra (g M : ℕ) : Subalgebra ℚ (SiegelChartAlgebra g) :=
  sInf {S | algebraMap ℂ (SiegelChartAlgebra g) (thetaRootOfUnity M) ∈ S ∧ (∀ c, thetaGenerator M c ∈ S) ∧ (∀ E, scaledGradientDet M E ∈ S) ∧
    ∀ F ∈ S, ∀ (f : Frame g M) (i : ExtendedSymmetricIndex g),
      normalizedJacobian (Function.update (fun s => thetaGenerator M (f s)) i F) ∈ S}

def sameCharacteristicParity {M : ℕ} (a b : ThetaCharacteristic g M) : Prop :=
  ∀ j, (a.1 j : ℕ) % 2 = (b.1 j : ℕ) % 2 ∧ (a.2 j : ℕ) % 2 = (b.2 j : ℕ) % 2

structure ThetaChartTransformation (g M : ℕ) where
  map : (ExtendedSymmetricIndex g → ℂ) → ExtendedSymmetricIndex g → ℂ
  contDiffOn : ContDiffOn ℂ ∞ map (siegelChartOpen g)
  mapsTo : Set.MapsTo map (siegelChartOpen g) (siegelChartOpen g)
  surjOn : Set.SurjOn map (siegelChartOpen g) (siegelChartOpen g)
  act : Matrix (Fin g) (Fin g) ℂ → Matrix (Fin g) (Fin g) ℂ
  factor : Matrix (Fin g) (Fin g) ℂ → ℂ
  map_eq2 : ∀ x : siegelChartOpen g, symmetricMatrixOfCoordinates (map x) = act (symmetricMatrixOfCoordinates x.1)
  map_none : ∀ x : siegelChartOpen g, map x none = x.1 none * factor (symmetricMatrixOfCoordinates x.1)
  hNeZero40 : ∀ τ, sourceSiegel τ → factor τ ≠ 0
  perm : Equiv.Perm (ThetaCharacteristic g M)
  perm3 : Equiv.Perm (ThetaCharacteristic g 2)
  exponent : ThetaCharacteristic g M → ℕ
  slope2 : ℕ
  offset3 : ℕ
  preservesMembership : ∀ a s, MatchesHalfLevelResidue a s → MatchesHalfLevelResidue (perm a) (perm3 s)
  preservesRelation : ∀ a b, sameCharacteristicParity a b → sameCharacteristicParity (perm a) (perm b)
  hPerm3 : ∀ τ, sourceSiegel τ → ∀ a,
    thetaConstant M τ a = thetaRootOfUnity M ^ exponent a * factor τ * thetaConstant M (act τ) (perm a)
  gradientDet_eq_det_mul : ∀ τ, sourceSiegel τ → ∀ E : Fin g → ThetaCharacteristic g M,
    gradientThetaDet M τ E = thetaRootOfUnity M ^ (offset3 + ∑ i, exponent (E i)) * factor τ ^ (g + 2) *
      gradientThetaDet M (act τ) (perm ∘ E)
  fderiv_eq2 : ∀ x : siegelChartOpen g, LinearMap.det (fderiv ℂ map x : (ExtendedSymmetricIndex g → ℂ) →ₗ[ℂ] ExtendedSymmetricIndex g → ℂ) =
    thetaRootOfUnity M ^ slope2 * factor (symmetricMatrixOfCoordinates x.1) ^ (2 * g + 3)

def ThetaChartTransformation.comap7 {M : ℕ} (Γ : ThetaChartTransformation g M) : SiegelChartAlgebra g →ₐ[ℂ] SiegelChartAlgebra g :=
  holomorphicAlgebra.comap7 Γ.map Γ.contDiffOn Γ.mapsTo

def hasReducedChartRepresentative (g M : ℕ) (c : ℝ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ → ∃ Γ : ThetaChartTransformation g M, IsReducedSiegel c (Γ.act τ)

def UniformThetaChartReduction : Prop :=
  ∀ g : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ M : ℕ, 0 < M → 4 ∣ M → hasReducedChartRepresentative g M c

end ArithmeticCore.AbelianHeights2
