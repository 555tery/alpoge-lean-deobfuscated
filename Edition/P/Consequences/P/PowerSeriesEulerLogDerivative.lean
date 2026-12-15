/- Reading edition
Defines the logarithmic derivative Xu′/u of a formal power series unit and proves its
product, integer power, and finite weighted product formulas.
-/

module
public import Mathlib.RingTheory.PowerSeries.Derivative

@[expose] public section

namespace ArithmeticResults

open PowerSeries

variable {A : Type*} [CommRing A]

noncomputable def eulerLogDerivative (u : (PowerSeries A)ˣ) : PowerSeries A :=
  X * derivative (R := A) (u : PowerSeries A) * ((u⁻¹ : (PowerSeries A)ˣ) : PowerSeries A)

theorem X_mul_derivative_eq_mul_euler_log (u : (PowerSeries A)ˣ) :
    X * derivative (R := A) (u : PowerSeries A) = (u : PowerSeries A) * eulerLogDerivative u := by
  have h := u.mul_inv
  rw [eulerLogDerivative]
  rw [mul_comm (u : PowerSeries A), mul_assoc, u.inv_mul, mul_one]

theorem euler_log_derivative_mul (u v : (PowerSeries A)ˣ) : eulerLogDerivative (u * v) = eulerLogDerivative u + eulerLogDerivative v := by
  have hu := u.mul_inv
  have hWitness := v.mul_inv
  simp only [eulerLogDerivative, mul_inv_rev, Units.val_mul, Derivation.leibniz, smul_eq_mul]
  calc
    _ = X * derivative (R := A) (v : PowerSeries A) * ((v⁻¹ : (PowerSeries A)ˣ) : PowerSeries A) *
          ((u : PowerSeries A) * ((u⁻¹ : (PowerSeries A)ˣ) : PowerSeries A)) +
        X * derivative (R := A) (u : PowerSeries A) * ((u⁻¹ : (PowerSeries A)ˣ) : PowerSeries A) *
          ((v : PowerSeries A) * ((v⁻¹ : (PowerSeries A)ˣ) : PowerSeries A)) := by ring
    _ = _ := by rw [hu, hWitness, mul_one, mul_one, add_comm]

private theorem euler_log_derivative_one : eulerLogDerivative (1 : (PowerSeries A)ˣ) = 0 := by
  simp [eulerLogDerivative]

private noncomputable def eulerLogDerivativeHom : (PowerSeries A)ˣ →* Multiplicative (PowerSeries A) where
  toFun u := Multiplicative.ofAdd (eulerLogDerivative u)
  map_one' := by rw [euler_log_derivative_one, ofAdd_zero]
  map_mul' u v := by rw [euler_log_derivative_mul, ofAdd_add]

theorem euler_log_derivative_zpow (u : (PowerSeries A)ˣ) (e : ℤ) :
    eulerLogDerivative (u ^ e) = C (e : A) * eulerLogDerivative u := by
  have h := map_zpow (eulerLogDerivativeHom (A := A)) u e
  change Multiplicative.ofAdd (eulerLogDerivative (u ^ e)) = Multiplicative.ofAdd (eulerLogDerivative u) ^ e at h
  rw [← ofAdd_zsmul] at h
  rw [Multiplicative.ofAdd.injective h, zsmul_eq_mul, map_intCast]

theorem euler_log_derivative_prod_zpow {ι : Type*} (s : Finset ι) (u : ι → (PowerSeries A)ˣ) (e : ι → ℤ) :
    eulerLogDerivative (∏ i ∈ s, u i ^ e i) = ∑ i ∈ s, C (e i : A) * eulerLogDerivative (u i) := by
  have h := map_prod (eulerLogDerivativeHom (A := A)) (fun i => u i ^ e i) s
  change Multiplicative.ofAdd (eulerLogDerivative (∏ i ∈ s, u i ^ e i)) =
    ∏ i ∈ s, Multiplicative.ofAdd (eulerLogDerivative (u i ^ e i)) at h
  rw [← ofAdd_sum] at h
  rw [Multiplicative.ofAdd.injective h]
  exact Finset.sum_congr rfl fun i _ => euler_log_derivative_zpow (u i) (e i)

end ArithmeticResults
