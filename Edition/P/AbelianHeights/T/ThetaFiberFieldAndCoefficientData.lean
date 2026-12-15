/- Reading edition
Embeds the base fraction field into a larger function field, extends fiber derivations and
specifies coefficient rings containing theta constants, roots and scaled minors.
-/

module
public import P.AbelianHeights.E.ExtendedSiegelThetaDerivations
public import P.AbelianHeights.T.ThetaChartAlgebraAndReductionActions
public import P.Arithmetic.D.DerivationsOnFractionRings
public import P.Arithmetic.F.FractionFieldScalarAlgebra
public import P.Arithmetic.G.GradedChartAndDifferentialConditions

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex

variable {g : ℕ}

open ArithmeticCore.HeightUnderFieldExtension

abbrev ThetaFiberFractionField (g : ℕ) : Type := FractionRingAlias (ExtendedChartAlgebra g)

instance : Algebra ℂ (ThetaFiberFractionField g) := FractionRingAlias.scalarAlgebra ℂ (ExtendedChartAlgebra g)

instance : IsScalarTower ℂ (ExtendedChartAlgebra g) (ThetaFiberFractionField g) := IsScalarTower.of_algebraMap_eq fun _ => rfl

instance : CharZero (ThetaFiberFractionField g) := charZero_of_injective_algebraMap (algebraMap ℂ (ThetaFiberFractionField g)).injective

def baseToFiberField (g : ℕ) : SiegelChartAlgebra g →ₐ[ℂ] ThetaFiberFractionField g :=
  (IsScalarTower.toAlgHom ℂ (ExtendedChartAlgebra g) (ThetaFiberFractionField g)).comp (basePullback g)

theorem base_to_fiber_field_injective : Function.Injective (baseToFiberField g) :=
  (IsFractionRing.injective (ExtendedChartAlgebra g) (ThetaFiberFractionField g)).comp basePullback_injective

def baseFractionToFiberField (g : ℕ) : FractionRing (SiegelChartAlgebra g) →+* ThetaFiberFractionField g :=
  IsFractionRing.lift (g := (baseToFiberField g).toRingHom) base_to_fiber_field_injective

def fiberTheta (M : ℕ) (c : ThetaCharacteristic g M) : ThetaFiberFractionField g :=
  algebraMap (ExtendedChartAlgebra g) (ThetaFiberFractionField g) (scaledThetaGenerator M c)

theorem fiber_theta_ne_zero (M : ℕ) (c : ThetaCharacteristic g M) : fiberTheta M c ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (scaled_theta_ne_zero M c)

def fiberFieldDerivation (j : Fin g) : Derivation ℂ (ThetaFiberFractionField g) (ThetaFiberFractionField g) :=
  (exists_derivation_localization_extend (nonZeroDivisors (ExtendedChartAlgebra g)) (normalizedCoordinateDerivation j)).choose

@[simp]
theorem fiber_field_derivation_algebraMap (j : Fin g) (F : ExtendedChartAlgebra g) :
    fiberFieldDerivation j (algebraMap (ExtendedChartAlgebra g) (ThetaFiberFractionField g) F) =
      algebraMap (ExtendedChartAlgebra g) (ThetaFiberFractionField g) (normalizedCoordinateDerivation j F) :=
  (exists_derivation_localization_extend (nonZeroDivisors (ExtendedChartAlgebra g)) (normalizedCoordinateDerivation j)).choose_spec F

def scaledThetaGradientEntry (M : ℕ) (e : ThetaCharacteristic g M) (j : Fin g) : ThetaFiberFractionField g :=
  baseToFiberField g (scaleCoordinate2 g * derivedThetaFunction {j} M e)

def scaledBaseCoordinateSquare (g c : ℕ) : ThetaFiberFractionField g := c * baseToFiberField g (scaleCoordinate2 g ^ 2)

structure ThetaCoefficientRingData (g M c : ℕ) (B : Type) [CommRing B] [Algebra B (ThetaFiberFractionField g)] where
  injective : Function.Injective (algebraMap B (ThetaFiberFractionField g))
  mem_range : ∀ b : B, algebraMap B (ThetaFiberFractionField g) b ∈ (baseFractionToFiberField g).range
  isIntegral2 : IsUnit (2 : B)
  root : B
  mapRoot : algebraMap B (ThetaFiberFractionField g) root = algebraMap ℂ (ThetaFiberFractionField g) (thetaRootOfUnity M)
  null : ThetaCharacteristic g M → B
  mapNull : ∀ a, algebraMap B (ThetaFiberFractionField g) (null a) = baseToFiberField g (thetaGenerator M a)
  minor : (Fin g → ThetaCharacteristic g M) → B
  rootSpec : ∀ E, algebraMap B (ThetaFiberFractionField g) (minor E) = c * baseToFiberField g (scaledGradientDet M E)
  minorsSpanTop : Ideal.span (Set.range minor) = ⊤
  nullSpanTop : ∀ s, Ideal.span (null '' {a | sameCharacteristicParity a s}) = ⊤

end ArithmeticCore.AbelianHeights2
