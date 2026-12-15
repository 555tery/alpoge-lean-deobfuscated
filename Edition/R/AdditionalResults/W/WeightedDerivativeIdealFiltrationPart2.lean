/- Reading edition
Proves that weighted derivative ideals decrease with weight and multiply into the ideal of
summed weight, then derives containments for positive powers.
-/

import Mathlib
import R.AdditionalResults.R.RelativeDerivativeIdealSheaves
import R.AdditionalResults.W.WeightedDerivativeIdealFiltration

universe u v w

open AlgebraicGeometry CategoryTheory

namespace SchemeGeometry

private theorem prod_powers_mul_eq_prod_add {M : Type u} [CommMonoid M] (f : ℕ → M) (c d : ℕ → ℕ) :
    ∀ L : List ℕ, ((L.map fun j => f j ^ c j).prod * (L.map fun j => f j ^ d j).prod)
      = (L.map fun j => f j ^ (c j + d j)).prod := by
  intro L
  rw [← List.prod_map_mul]
  simp [pow_add]

private theorem ideal_iSup_eq_iSup_ideal {X : Scheme.{u}} {ι : Type v} (f : ι → X.IdealSheafData)
    (U : X.affineOpens) : (⨆ i, f i).ideal U = ⨆ i, (f i).ideal U := by simp

private theorem iSup_mul_iSup_le_of_forall {X : Scheme.{u}} {ι : Type v} {κ : Type w}
    (f : ι → X.IdealSheafData) (g : κ → X.IdealSheafData) (h : X.IdealSheafData)
    (H : ∀ i j, f i * g j ≤ h) : (⨆ i, f i) * (⨆ j, g j) ≤ h := by
  refine Scheme.IdealSheafData.le_def.mpr fun U => ?_
  show (⨆ i, f i).ideal U * (⨆ j, g j).ideal U ≤ h.ideal U
  rw [ideal_iSup_eq_iSup_ideal, ideal_iSup_eq_iSup_ideal, Submodule.iSup_mul]
  refine iSup_le fun i => ?_
  rw [Submodule.mul_iSup]
  refine iSup_le fun j => ?_
  exact Scheme.IdealSheafData.le_def.mp (H i j) U

private theorem ideal_sheaf_mul_mono {X : Scheme.{u}} {a b c d : X.IdealSheafData}
    (h1 : a ≤ b) (h2 : c ≤ d) : a * c ≤ b * d := by
  refine Scheme.IdealSheafData.le_def.mpr fun U => ?_
  show a.ideal U * c.ideal U ≤ b.ideal U * d.ideal U
  exact Ideal.mul_mono (Scheme.IdealSheafData.le_def.mp h1 U)
    (Scheme.IdealSheafData.le_def.mp h2 U)

theorem weighted_derivative_succ_le : WeightedIdealDecreasing.{u} := by
  intro k _ _ _ X p _ _ I m _ _ s
  rw [weighted_derivative_ideal_def, weighted_derivative_ideal_def]
  refine iSup_le fun c => ?_
  exact le_iSup_of_le ⟨c.1, le_trans (Nat.le_succ s) c.2⟩ le_rfl

theorem weighted_derivative_mul_le : WeightedIdealMultiplicative.{u} := by
  intro k _ _ _ X p _ _ I m _ _ s t
  rw [weighted_derivative_ideal_def, weighted_derivative_ideal_def, weighted_derivative_ideal_def]
  refine iSup_mul_iSup_le_of_forall _ _ _ fun c d => ?_
  refine le_iSup_of_le ⟨fun j => c.1 j + d.1 j, ?_⟩ (le_of_eq ?_)
  · show s + t ≤ ∑ j ∈ Finset.range m, (m - j) * (c.1 j + d.1 j)
    have hsum : ∑ j ∈ Finset.range m, (m - j) * (c.1 j + d.1 j)
        = (∑ j ∈ Finset.range m, (m - j) * c.1 j) + ∑ j ∈ Finset.range m, (m - j) * d.1 j := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => Nat.mul_add _ _ _
    have h1 := c.2
    have h2 := d.2
    omega
  · exact prod_powers_mul_eq_prod_add (fun j => iteratedDerivIdealSheaf k p j I) c.1 d.1 (List.range m)

theorem weighted_derivative_pow_le (k : Type u) [Field k] [CharZero k] [IsNoetherianRing k]
    (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [LocallyOfFiniteType p] (I : X.IdealSheafData) (m : ℕ) (hm : 1 ≤ m)
    (hI : HasMaximalOrder I m) (s j : ℕ) (hj : 1 ≤ j) :
    weightedDerivativeIdeal k p I m s ^ j ≤ weightedDerivativeIdeal k p I m (j * s) := by
  induction j, hj using Nat.le_induction with
  | base => exact le_of_eq (by rw [pow_one, one_mul])
  | succ n _ ih =>
      calc weightedDerivativeIdeal k p I m s ^ (n + 1)
          = weightedDerivativeIdeal k p I m s ^ n * weightedDerivativeIdeal k p I m s := pow_succ _ _
        _ ≤ weightedDerivativeIdeal k p I m (n * s) * weightedDerivativeIdeal k p I m s :=
            ideal_sheaf_mul_mono ih le_rfl
        _ ≤ weightedDerivativeIdeal k p I m (n * s + s) := weighted_derivative_mul_le k X p I m hm hI (n * s) s
        _ = weightedDerivativeIdeal k p I m ((n + 1) * s) := by rw [Nat.succ_mul]

theorem weighted_derivative_lcm_pow_le (k : Type u) [Field k] [CharZero k] [IsNoetherianRing k]
    (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [LocallyOfFiniteType p] (I : X.IdealSheafData) (m : ℕ) (hm : 1 ≤ m)
    (hI : HasMaximalOrder I m) (r j : ℕ) (hj : 1 ≤ j) :
    weightedDerivativeIdeal k p I m (r * weightLcm m) ^ j ≤ weightedDerivativeIdeal k p I m (j * (r * weightLcm m)) :=
  weighted_derivative_pow_le k X p I m hm hI (r * weightLcm m) j hj

end SchemeGeometry
