/- Reading edition
Constructs integer-linear derivations on finite extensions of the rational function field
that take the coordinate variables to the corresponding Kronecker delta values.
-/

module
public import P.Arithmetic.I.IntegralSizeAndDerivationStatements
public import Mathlib.RingTheory.Etale.Field

@[expose] public section

namespace ArithmeticCore.UniformSelection.PolyNorms
open TrivSqZeroExt

theorem exists_coordinate_derivation {s : ℕ} {K : Type} [Field K] [Algebra (RationalFunctionField4 s) K] [FiniteDimensional (RationalFunctionField4 s) K]
    (i : Fin s) : ∃ D : Derivation ℤ K K, ∀ j,
      D (algebraMap (RationalFunctionField4 s) K (algebraMap (IntegerPolynomialRing s) (RationalFunctionField4 s) (MvPolynomial.X j))) = if i = j then 1 else 0 := by
  classical
  let ι : IntegerPolynomialRing s →+* K := (algebraMap (RationalFunctionField4 s) K).comp (algebraMap (IntegerPolynomialRing s) (RationalFunctionField4 s))
  let hSigmaNonneg : IntegerPolynomialRing s →ₐ[ℤ] TrivSqZeroExt K K :=
    MvPolynomial.aeval fun j => inl (algebraMap (RationalFunctionField4 s) K (algebraMap (IntegerPolynomialRing s) (RationalFunctionField4 s) (MvPolynomial.X j))) + inr (if i = j then (1 : K) else 0)
  have h0 : ∀ p, (hSigmaNonneg p).fst = ι p := by
    have key : (fstHom ℤ K K).toRingHom.comp hSigmaNonneg.toRingHom = ι := by
      refine MvPolynomial.ringHom_ext (fun r => ?_) (fun j => ?_)
      · exact RingHom.congr_fun (RingHom.ext_int
          (((fstHom ℤ K K).toRingHom.comp hSigmaNonneg.toRingHom).comp MvPolynomial.C) (ι.comp MvPolynomial.C)) r
      · simp [hSigmaNonneg, ι]
        split_ifs <;> simp
    intro p
    exact RingHom.congr_fun key p
  have hinj : Function.Injective ι :=
    (algebraMap (RationalFunctionField4 s) K).injective.comp (IsFractionRing.injective (IntegerPolynomialRing s) (RationalFunctionField4 s))
  have hunit : ∀ y : nonZeroDivisors (IntegerPolynomialRing s), IsUnit (hSigmaNonneg y) := by
    intro y
    rw [isUnit_iff_isUnit_fst, h0, isUnit_iff_ne_zero]
    intro h
    exact nonZeroDivisors.coe_ne_zero y (hinj (by rw [h, map_zero]))
  let σ1 : RationalFunctionField4 s →+* TrivSqZeroExt K K :=
    IsLocalization.lift (M := nonZeroDivisors (IntegerPolynomialRing s)) (g := hSigmaNonneg.toRingHom) hunit
  have hσ1 : ∀ p, σ1 (algebraMap (IntegerPolynomialRing s) (RationalFunctionField4 s) p) = hSigmaNonneg p := fun p => IsLocalization.lift_eq _ _
  have hfst : ∀ f : RationalFunctionField4 s, (σ1 f).fst = algebraMap (RationalFunctionField4 s) K f := by
    have key : (fstHom ℤ K K).toRingHom.comp σ1 = algebraMap (RationalFunctionField4 s) K := by
      refine IsLocalization.ringHom_ext (nonZeroDivisors (IntegerPolynomialRing s)) (RingHom.ext fun p => ?_)
      show (σ1 (algebraMap _ _ p)).fst = algebraMap (RationalFunctionField4 s) K (algebraMap (IntegerPolynomialRing s) (RationalFunctionField4 s) p)
      rw [hσ1, h0]
      rfl
    intro f
    exact RingHom.congr_fun key f
  haveI : CharZero (RationalFunctionField4 s) :=
    charZero_of_injective_algebraMap (IsFractionRing.injective (IntegerPolynomialRing s) (RationalFunctionField4 s))
  haveI : Algebra.IsAlgebraic (RationalFunctionField4 s) K := Algebra.IsAlgebraic.of_finite (RationalFunctionField4 s) K
  haveI : Algebra.IsSeparable (RationalFunctionField4 s) K := Algebra.IsAlgebraic.isSeparable_of_perfectField
  haveI : Algebra.FormallyEtale (RationalFunctionField4 s) K := Algebra.FormallyEtale.of_isSeparable (RationalFunctionField4 s) K
  letI : Algebra (RationalFunctionField4 s) (TrivSqZeroExt K K) := σ1.toAlgebra
  let π : TrivSqZeroExt K K →ₐ[RationalFunctionField4 s] K :=
    { (fstHom ℤ K K).toRingHom with commutes' := fun f => hfst f }
  have hπ : Function.Surjective π := fun y => ⟨inl y, rfl⟩
  have hKerNilpotent : IsNilpotent (RingHom.ker π) := by
    refine ⟨2, ?_⟩
    rw [pow_two, Ideal.zero_eq_bot, eq_bot_iff, Ideal.mul_le]
    intro a ha b hb
    rw [RingHom.mem_ker] at ha hb
    change a.fst = 0 at ha
    change b.fst = 0 at hb
    rw [Ideal.mem_bot]
    ext <;> simp [ha, hb]
  let σ : K →ₐ[RationalFunctionField4 s] TrivSqZeroExt K K :=
    Algebra.FormallySmooth.liftOfSurjective (AlgHom.id (RationalFunctionField4 s) K) π hπ hKerNilpotent
  have hσ : ∀ y, (σ y).fst = y := fun y => Algebra.FormallySmooth.liftOfSurjective_apply _ π hπ hKerNilpotent y
  let f : K →+ K :=
    { toFun := fun y => (σ y).snd
      map_zero' := by simp
      map_add' := fun a b => by simp }
  refine ⟨Derivation.mk' f.toIntLinearMap fun a b => ?_, fun j => ?_⟩
  · simp [f, snd_mul, hσ, smul_eq_mul]
    ring
  · show (σ (algebraMap (RationalFunctionField4 s) K (algebraMap (IntegerPolynomialRing s) (RationalFunctionField4 s) (MvPolynomial.X j)))).snd = _
    have h : σ (algebraMap (RationalFunctionField4 s) K (algebraMap (IntegerPolynomialRing s) (RationalFunctionField4 s) (MvPolynomial.X j))) =
        σ1 (algebraMap (IntegerPolynomialRing s) (RationalFunctionField4 s) (MvPolynomial.X j)) :=
      σ.commutes (algebraMap (IntegerPolynomialRing s) (RationalFunctionField4 s) (MvPolynomial.X j))
    rw [h, hσ1]
    simp [hSigmaNonneg]
    split_ifs <;> simp

theorem coordinate_derivations_exist : CoordinateDerivationsExist := by
  intro s K _
  choose D hD using fun i => exists_coordinate_derivation (s := s) (K := K) i
  exact ⟨⟨D, hD⟩⟩

end ArithmeticCore.UniformSelection.PolyNorms
