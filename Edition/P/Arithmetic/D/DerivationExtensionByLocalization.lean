/- Reading edition
Extends a derivation to the fraction field by lifting its square-zero extension
homomorphism and verifies agreement on the original ring.
-/

module
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Localization.FractionRing

@[expose] public section

noncomputable section

namespace ArithmeticCore.HeightUnderFieldExtension

variable {R A K : Type*} [CommRing R] [CommRing A] [IsDomain A] [Algebra R A] [Field K] [Algebra A K]
  [IsFractionRing A K] [Algebra R K] [IsScalarTower R A K]

open TrivSqZeroExt

def Derivation.toSquareZeroHom (D : Derivation R A A) : A →+* TrivSqZeroExt K K where
  toFun a := inl (algebraMap A K a) + inr (algebraMap A K (D a))
  map_one' := by ext <;> simp
  map_mul' a b := by
    ext
    · simp
    · simp [D.leibniz]
      ring
  map_zero' := by ext <;> simp
  map_add' a b := by
    ext
    · simp
    · simp

omit [Algebra R K] [IsScalarTower R A K] in
theorem Derivation.is_unit_to_square_zero_hom (D : Derivation R A A) (y : nonZeroDivisors A) :
    IsUnit (Derivation.toSquareZeroHom (K := K) D y) := by
  rw [isUnit_iff_isUnit_fst]
  simp [Derivation.toSquareZeroHom, IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := K) y.2]

def Derivation.localizedSquareZeroHom (D : Derivation R A A) : K →+* TrivSqZeroExt K K :=
  IsLocalization.lift (M := nonZeroDivisors A) (Derivation.is_unit_to_square_zero_hom (K := K) D)

omit [Algebra R K] [IsScalarTower R A K] in
private theorem localized_hom_algebra_map (D : Derivation R A A) (a : A) :
    Derivation.localizedSquareZeroHom (K := K) D (algebraMap A K a) =
      inl (algebraMap A K a) + inr (algebraMap A K (D a)) :=
  IsLocalization.lift_eq _ _

omit [Algebra R K] [IsScalarTower R A K] in
private theorem localized_hom_fst (D : Derivation R A A) (x : K) :
    (Derivation.localizedSquareZeroHom (K := K) D x).fst = x := by
  have h : (fstHom K K K).toRingHom.comp (Derivation.localizedSquareZeroHom (K := K) D) = RingHom.id K :=
    IsLocalization.ringHom_ext (nonZeroDivisors A) (RingHom.ext fun a => by
      simp [localized_hom_algebra_map])
  exact RingHom.congr_fun h x

def Derivation.evalCoordinateRatio (D : Derivation R A A) : Derivation R K K where
  toFun x := (Derivation.localizedSquareZeroHom (K := K) D x).snd
  map_add' x y := by simp
  map_smul' r x := by
    rw [Algebra.smul_def, map_mul, snd_mul, localized_hom_fst, IsScalarTower.algebraMap_apply R A K,
      localized_hom_algebra_map]
    simp [D.map_algebraMap, Algebra.smul_def, ← IsScalarTower.algebraMap_apply]
  map_one_eq_zero' := by simp
  leibniz' x y := by
    simp [snd_mul, localized_hom_fst]
    ring

theorem Derivation.extend_to_fraction_field_algebra_map (D : Derivation R A A) (a : A) :
    Derivation.evalCoordinateRatio (K := K) D (algebraMap A K a) = algebraMap A K (D a) := by
  change (Derivation.localizedSquareZeroHom (K := K) D (algebraMap A K a)).snd = _
  simp [localized_hom_algebra_map]

end ArithmeticCore.HeightUnderFieldExtension
