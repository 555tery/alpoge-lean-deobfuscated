/- Reading edition
Constructs differentiation on ℚ(X) by the quotient rule, proves independence of the
fraction representation and shows that differentiation forms a basis of rational
derivations.
-/

module
public import P.AdditionalResults.G.GeneralizedAbcAndLogarithmicPairBounds

@[expose] public section

noncomputable section

namespace ArithmeticCore.V.importedCharts.ThreePointLine
open Polynomial

theorem algebra_map_C_eq_algebra_map (a : ℚ) :
    algebraMap ℚ[X] (RatFunc ℚ) (C a) = algebraMap ℚ (RatFunc ℚ) a := by
  rw [IsScalarTower.algebraMap_apply ℚ ℚ[X] (RatFunc ℚ), Polynomial.algebraMap_eq]

theorem algebra_map_rat_func_ne_zero {p : ℚ[X]} (hp : p ≠ 0) : algebraMap ℚ[X] (RatFunc ℚ) p ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective ℚ[X] (RatFunc ℚ))).mpr hp

theorem X_sub_one_ne_zero : (RatFunc.X : RatFunc ℚ) - 1 ≠ 0 := by
  rw [← RatFunc.algebraMap_X, ← map_one (algebraMap ℚ[X] (RatFunc ℚ)), ← map_sub]
  exact algebra_map_rat_func_ne_zero (by simpa using X_sub_C_ne_zero (1 : ℚ))

def quotientDerivative (p q : ℚ[X]) : RatFunc ℚ :=
  (algebraMap ℚ[X] (RatFunc ℚ) (derivative p) * algebraMap ℚ[X] (RatFunc ℚ) q -
    algebraMap ℚ[X] (RatFunc ℚ) p * algebraMap ℚ[X] (RatFunc ℚ) (derivative q)) /
    algebraMap ℚ[X] (RatFunc ℚ) q ^ 2

def ratFuncDerivative2 (f : RatFunc ℚ) : RatFunc ℚ := quotientDerivative f.num f.denom

theorem quotient_derivative_congr {p q p₁ q₁ : ℚ[X]} (hq : q ≠ 0) (hq₁ : q₁ ≠ 0) (h : p * q₁ = p₁ * q) :
    quotientDerivative p q = quotientDerivative p₁ q₁ := by
  have e2 : derivative p * q₁ + p * derivative q₁ = derivative p₁ * q + p₁ * derivative q := by
    have := congrArg derivative h
    rwa [derivative_mul, derivative_mul] at this
  have hMapEq := congrArg (algebraMap ℚ[X] (RatFunc ℚ)) h
  have E2 := congrArg (algebraMap ℚ[X] (RatFunc ℚ)) e2
  simp only [map_mul, map_add] at hMapEq E2
  unfold quotientDerivative
  rw [div_eq_div_iff (pow_ne_zero _ (algebra_map_rat_func_ne_zero hq)) (pow_ne_zero _ (algebra_map_rat_func_ne_zero hq₁))]
  linear_combination (algebraMap ℚ[X] (RatFunc ℚ) q * algebraMap ℚ[X] (RatFunc ℚ) q₁) * E2 -
    (algebraMap ℚ[X] (RatFunc ℚ) (derivative q₁) * algebraMap ℚ[X] (RatFunc ℚ) q +
      algebraMap ℚ[X] (RatFunc ℚ) (derivative q) * algebraMap ℚ[X] (RatFunc ℚ) q₁) * hMapEq

theorem rat_func_derivative_div (p : ℚ[X]) {q : ℚ[X]} (hq : q ≠ 0) :
    ratFuncDerivative2 (algebraMap ℚ[X] (RatFunc ℚ) p / algebraMap ℚ[X] (RatFunc ℚ) q) = quotientDerivative p q := by
  apply quotient_derivative_congr (RatFunc.denom_ne_zero _) hq
  apply IsFractionRing.injective ℚ[X] (RatFunc ℚ)
  have h1 := RatFunc.num_div_denom (algebraMap ℚ[X] (RatFunc ℚ) p / algebraMap ℚ[X] (RatFunc ℚ) q)
  rw [div_eq_div_iff (algebra_map_rat_func_ne_zero (RatFunc.denom_ne_zero _)) (algebra_map_rat_func_ne_zero hq)] at h1
  rw [map_mul, map_mul]
  exact h1

theorem rat_func_derivative_eq_num_denom (f : RatFunc ℚ) :
    ratFuncDerivative2 f = quotientDerivative f.num f.denom := rfl

theorem quotient_derivative_add (a b c e : ℚ[X]) (hb : b ≠ 0) (he : e ≠ 0) :
    quotientDerivative (a * e + b * c) (b * e) = quotientDerivative a b + quotientDerivative c e := by
  have hb' := algebra_map_rat_func_ne_zero hb
  have hAux64 := algebra_map_rat_func_ne_zero he
  unfold quotientDerivative
  simp only [map_mul, map_add, derivative_mul, derivative_add]
  field_simp
  ring

theorem quotient_derivative_mul (a b c e : ℚ[X]) (hb : b ≠ 0) (he : e ≠ 0) :
    quotientDerivative (a * c) (b * e) =
      algebraMap ℚ[X] (RatFunc ℚ) a / algebraMap ℚ[X] (RatFunc ℚ) b * quotientDerivative c e +
        algebraMap ℚ[X] (RatFunc ℚ) c / algebraMap ℚ[X] (RatFunc ℚ) e * quotientDerivative a b := by
  have hb' := algebra_map_rat_func_ne_zero hb
  have hAux64 := algebra_map_rat_func_ne_zero he
  unfold quotientDerivative
  simp only [map_mul, map_add, derivative_mul]
  field_simp
  ring

theorem rat_func_derivative_add (f g : RatFunc ℚ) : ratFuncDerivative2 (f + g) = ratFuncDerivative2 f + ratFuncDerivative2 g := by
  have hf := RatFunc.num_div_denom f
  have hg := RatFunc.num_div_denom g
  have hb := algebra_map_rat_func_ne_zero (RatFunc.denom_ne_zero f)
  have he := algebra_map_rat_func_ne_zero (RatFunc.denom_ne_zero g)
  have hsum : f + g = algebraMap ℚ[X] (RatFunc ℚ) (f.num * g.denom + f.denom * g.num) /
      algebraMap ℚ[X] (RatFunc ℚ) (f.denom * g.denom) := by
    conv_lhs => rw [← hf, ← hg]
    rw [div_add_div _ _ hb he, map_add, map_mul, map_mul, map_mul]
  rw [hsum, rat_func_derivative_div _ (mul_ne_zero (RatFunc.denom_ne_zero f) (RatFunc.denom_ne_zero g)),
    quotient_derivative_add _ _ _ _ (RatFunc.denom_ne_zero f) (RatFunc.denom_ne_zero g)]
  rfl

theorem rat_func_derivative_mul (f g : RatFunc ℚ) :
    ratFuncDerivative2 (f * g) = f * ratFuncDerivative2 g + g * ratFuncDerivative2 f := by
  have hf := RatFunc.num_div_denom f
  have hg := RatFunc.num_div_denom g
  have hMulEq : f * g = algebraMap ℚ[X] (RatFunc ℚ) (f.num * g.num) /
      algebraMap ℚ[X] (RatFunc ℚ) (f.denom * g.denom) := by
    conv_lhs => rw [← hf, ← hg]
    rw [div_mul_div_comm, map_mul, map_mul]
  rw [hMulEq, rat_func_derivative_div _ (mul_ne_zero (RatFunc.denom_ne_zero f) (RatFunc.denom_ne_zero g)),
    quotient_derivative_mul _ _ _ _ (RatFunc.denom_ne_zero f) (RatFunc.denom_ne_zero g), hf, hg]
  rfl

theorem rat_func_derivative_algebra_map (r : ℚ) : ratFuncDerivative2 (algebraMap ℚ (RatFunc ℚ) r) = 0 := by
  have h : algebraMap ℚ (RatFunc ℚ) r = algebraMap ℚ[X] (RatFunc ℚ) (C r) / algebraMap ℚ[X] (RatFunc ℚ) 1 := by
    rw [map_one, div_one, algebra_map_C_eq_algebra_map]
  rw [h, rat_func_derivative_div _ one_ne_zero]
  simp [quotientDerivative]

def ratFuncDerivation : Derivation ℚ (RatFunc ℚ) (RatFunc ℚ) :=
  Derivation.mk'
    { toFun := ratFuncDerivative2
      map_add' := rat_func_derivative_add
      map_smul' := fun r f => by
        rw [Algebra.smul_def, rat_func_derivative_mul, rat_func_derivative_algebra_map, mul_zero, add_zero,
          RingHom.id_apply, Algebra.smul_def] }
    (fun f g => by
      show ratFuncDerivative2 (f * g) = f • ratFuncDerivative2 g + g • ratFuncDerivative2 f
      rw [rat_func_derivative_mul, smul_eq_mul, smul_eq_mul])

theorem deriv_with_respect_to_apply (f : RatFunc ℚ) : ratFuncDerivation f = ratFuncDerivative2 f := rfl

theorem deriv_with_respect_to_X : ratFuncDerivation RatFunc.X = 1 := by
  have h : (RatFunc.X : RatFunc ℚ) = algebraMap ℚ[X] (RatFunc ℚ) X / algebraMap ℚ[X] (RatFunc ℚ) 1 := by
    rw [map_one, div_one, RatFunc.algebraMap_X]
  rw [deriv_with_respect_to_apply, h, rat_func_derivative_div _ one_ne_zero]
  simp [quotientDerivative]

theorem derivation_algebra_map_eq_zero_of_x (D : Derivation ℚ (RatFunc ℚ) (RatFunc ℚ)) (hD : D RatFunc.X = 0)
    (p : ℚ[X]) : D (algebraMap ℚ[X] (RatFunc ℚ) p) = 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_X, algebra_map_C_eq_algebra_map,
      Derivation.leibniz, Derivation.leibniz_pow, hD, Derivation.map_algebraMap]
    simp

theorem derivation_eq_zero_of_apply_x_eq_zero (D : Derivation ℚ (RatFunc ℚ) (RatFunc ℚ)) (hD : D RatFunc.X = 0)
    (f : RatFunc ℚ) : D f = 0 := by
  have hb := algebra_map_rat_func_ne_zero (RatFunc.denom_ne_zero f)
  have h1 := (div_eq_iff hb).mp (RatFunc.num_div_denom f)
  have h2 := congrArg D h1
  rw [Derivation.leibniz, derivation_algebra_map_eq_zero_of_x D hD, derivation_algebra_map_eq_zero_of_x D hD,
    smul_zero, zero_add, smul_eq_mul] at h2
  exact (mul_eq_zero.mp h2.symm).resolve_left hb

theorem deriv_with_respect_to_ne_zero : ratFuncDerivation ≠ 0 := by
  intro h
  have := deriv_with_respect_to_X
  rw [h, Derivation.zero_apply] at this
  exact zero_ne_one this

def derivationBasis : Module.Basis (Fin 1) (RatFunc ℚ) (Derivation ℚ (RatFunc ℚ) (RatFunc ℚ)) :=
  Module.Basis.mk (v := fun _ => ratFuncDerivation) (linearIndependent_unique_iff.mpr deriv_with_respect_to_ne_zero) (by
    intro D _
    have hD : D = D RatFunc.X • ratFuncDerivation := by
      have h := derivation_eq_zero_of_apply_x_eq_zero (D - D RatFunc.X • ratFuncDerivation) (by
        rw [Derivation.sub_apply, Derivation.smul_apply, deriv_with_respect_to_X, smul_eq_mul, mul_one, sub_self])
      ext f
      have hf := h f
      rw [Derivation.sub_apply, sub_eq_zero] at hf
      exact hf
    rw [hD]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))

theorem derivation_basis_apply (i : Fin 1) : derivationBasis i = ratFuncDerivation := by
  simp [derivationBasis]

end ArithmeticCore.V.importedCharts.ThreePointLine
