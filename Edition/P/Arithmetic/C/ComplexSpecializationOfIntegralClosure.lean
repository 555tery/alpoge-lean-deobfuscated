/- Reading edition
Establishes injectivity and torsion freedom for the polynomial ring inclusion and extends
prescribed complex values of the variables to the integral closure.
-/

module
public import P.Arithmetic.I.IntegralSizeAndDerivationStatements
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.Ideal.GoingUp

@[expose] public section

noncomputable section
namespace ArithmeticCore.UniformSelection.PolyNorms
open MvPolynomial

theorem algebra_map_int_poly_injective (s : ℕ) : Function.Injective (algebraMap (IntegerPolynomialRing s) (IntegralFunctionRing s)) := by
  intro x y h
  have h' := congrArg Subtype.val h
  have e : ∀ z, ((algebraMap (IntegerPolynomialRing s) (IntegralFunctionRing s) z : IntegralFunctionRing s) : FunctionFieldAlgebraicClosure s) =
      algebraMap (RationalFunctionField4 s) (FunctionFieldAlgebraicClosure s) (algebraMap (IntegerPolynomialRing s) (RationalFunctionField4 s) z) := fun z => by
    rw [← IsScalarTower.algebraMap_apply]
    rfl
  rw [e, e] at h'
  exact IsFractionRing.injective (IntegerPolynomialRing s) (RationalFunctionField4 s) ((algebraMap (RationalFunctionField4 s) (FunctionFieldAlgebraicClosure s)).injective h')

theorem torsion_free_of_injective_algebra_map {R A : Type} [CommRing R] [Nontrivial R] [CommRing A] [IsDomain A]
    [Algebra R A] (h : Function.Injective (algebraMap R A)) : Module.IsTorsionFree R A :=
  ⟨fun r hr x y hxy => by
    have h0 : algebraMap R A r ≠ 0 := fun h0 => hr.ne_zero (h (h0.trans (map_zero _).symm))
    simp only [Algebra.smul_def] at hxy
    exact mul_left_cancel₀ h0 hxy⟩

end ArithmeticCore.UniformSelection.PolyNorms

open ArithmeticCore.UniformSelection.PolyNorms MvPolynomial in
theorem ArithmeticCore.UniformSelection.PolyNorms.specialization_exists : ArithmeticCore.UniformSelection.PolyNorms.ComplexSpecializationExists := by
  intro s t
  classical
  let f : IntegerPolynomialRing s →+* ℂ := eval₂Hom (Int.castRingHom ℂ) t
  haveI : (RingHom.ker f).IsPrime := RingHom.ker_isPrime f
  haveI : Algebra.IsIntegral (IntegerPolynomialRing s) (IntegralFunctionRing s) := ⟨fun x => integralClosure.isIntegral x⟩
  obtain ⟨Q, -, hQp, hQ⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := IntegralFunctionRing s) (RingHom.ker f) ⊥
    (fun a ha => by
      change algebraMap (IntegerPolynomialRing s) (IntegralFunctionRing s) a ∈ (⊥ : Ideal (IntegralFunctionRing s)) at ha
      rw [Ideal.mem_bot, ← map_zero (algebraMap (IntegerPolynomialRing s) (IntegralFunctionRing s))] at ha
      rw [algebra_map_int_poly_injective s ha]
      exact zero_mem _)
  have hQ' : Q.comap (algebraMap (IntegerPolynomialRing s) (IntegralFunctionRing s)) = RingHom.ker f := hQ
  haveI := hQp
  haveI : IsDomain (IntegralFunctionRing s ⧸ Q) := Ideal.Quotient.isDomain Q
  letI : Algebra (IntegerPolynomialRing s ⧸ Q.comap (algebraMap (IntegerPolynomialRing s) (IntegralFunctionRing s))) (IntegralFunctionRing s ⧸ Q) :=
    (Ideal.quotientMap Q (algebraMap (IntegerPolynomialRing s) (IntegralFunctionRing s)) le_rfl).toAlgebra
  haveI : Algebra.IsIntegral (IntegerPolynomialRing s ⧸ Q.comap (algebraMap (IntegerPolynomialRing s) (IntegralFunctionRing s))) (IntegralFunctionRing s ⧸ Q) := ⟨fun z => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨q, hqm, hqBound2⟩ := integralClosure.isIntegral x
    refine ⟨q.map (Ideal.Quotient.mk _), hqm.map _, ?_⟩
    rw [Polynomial.eval₂_map, RingHom.algebraMap_toAlgebra, Ideal.quotientMap_comp_mk, ← Polynomial.hom_eval₂,
      hqBound2, map_zero]⟩
  haveI : Module.IsTorsionFree (IntegerPolynomialRing s ⧸ Q.comap (algebraMap (IntegerPolynomialRing s) (IntegralFunctionRing s))) (IntegralFunctionRing s ⧸ Q) :=
    torsion_free_of_injective_algebra_map Ideal.quotientMap_injective
  haveI : Algebra.IsAlgebraic (IntegerPolynomialRing s ⧸ Q.comap (algebraMap (IntegerPolynomialRing s) (IntegralFunctionRing s))) (IntegralFunctionRing s ⧸ Q) :=
    Algebra.IsIntegral.isAlgebraic
  have H : ∀ a ∈ Q.comap (algebraMap (IntegerPolynomialRing s) (IntegralFunctionRing s)), f a = 0 := fun a ha => by
    rw [hQ'] at ha
    exact (RingHom.mem_ker).1 ha
  letI : Algebra (IntegerPolynomialRing s ⧸ Q.comap (algebraMap (IntegerPolynomialRing s) (IntegralFunctionRing s))) ℂ :=
    (Ideal.Quotient.lift (Q.comap (algebraMap (IntegerPolynomialRing s) (IntegralFunctionRing s))) f H).toAlgebra
  haveI : Module.IsTorsionFree (IntegerPolynomialRing s ⧸ Q.comap (algebraMap (IntegerPolynomialRing s) (IntegralFunctionRing s))) ℂ :=
    torsion_free_of_injective_algebra_map (RingHom.lift_injective_of_ker_le_ideal _ H hQ'.ge)
  let φ : (IntegralFunctionRing s ⧸ Q) →ₐ[IntegerPolynomialRing s ⧸ Q.comap (algebraMap (IntegerPolynomialRing s) (IntegralFunctionRing s))] ℂ := IsAlgClosed.lift
  refine ⟨φ.toRingHom.comp (Ideal.Quotient.mk Q), fun i => ?_⟩
  have e : Ideal.Quotient.mk Q (algebraMap (IntegerPolynomialRing s) (IntegralFunctionRing s) (X i)) =
      algebraMap (IntegerPolynomialRing s ⧸ Q.comap (algebraMap (IntegerPolynomialRing s) (IntegralFunctionRing s))) (IntegralFunctionRing s ⧸ Q)
        (Ideal.Quotient.mk _ (X i)) := by
    rw [RingHom.algebraMap_toAlgebra, Ideal.quotientMap_mk]
  change φ (Ideal.Quotient.mk Q (algebraMap (IntegerPolynomialRing s) (IntegralFunctionRing s) (X i))) = t i
  rw [e, φ.commutes, RingHom.algebraMap_toAlgebra, Ideal.Quotient.lift_mk]
  simp [f]
