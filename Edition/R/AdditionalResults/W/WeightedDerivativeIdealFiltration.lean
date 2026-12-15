/- Reading edition
Defines maximal order and a weighted filtration of derivative ideals, then packages
proposed multiplication, differentiation, order locus, and transformation properties.
-/

import Mathlib
import R.AdditionalResults.R.RelativeDerivativeIdealSheaves
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.A.AffineOpenNeighborhoods
import R.AdditionalResults.P.PrimeSpanProductRadicality
import R.AdditionalResults.E.ExplicitBlowupSequenceConversions
import R.AdditionalResults.M.MarkedBlowupSequencesFromControlledTransforms
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open AlgebraicGeometry CategoryTheory

namespace SchemeGeometry

variable {X : Scheme.{u}}

def orderBoundedBy (I : X.IdealSheafData) (m : ℕ) : Prop :=
  ∀ x : X, orderAt I x ≤ (m : ℕ∞)

theorem order_bounded_by_iff (I : X.IdealSheafData) (m : ℕ) :
    orderBoundedBy I m ↔ ∀ x : X, orderAt I x ≤ (m : ℕ∞) := Iff.rfl

structure HasMaximalOrder (I : X.IdealSheafData) (m : ℕ) : Prop where
  order_bound : orderBoundedBy I m
  locusNonempty : (orderLocus I m).Nonempty

def weightLcm (m : ℕ) : ℕ := (List.range' 1 m).foldr Nat.lcm 1

theorem weight_lcm_def (m : ℕ) : weightLcm m = (List.range' 1 m).foldr Nat.lcm 1 := rfl

theorem weight_lcm_one : weightLcm 1 = 1 := rfl

def coefficientWeight2 (m : ℕ) : ℕ := if m ≤ 1 then 1 else (m - 1) * weightLcm m

theorem coefficient_weight_of_le_one {m : ℕ} (h : m ≤ 1) : coefficientWeight2 m = 1 := by
  show (if m ≤ 1 then 1 else (m - 1) * weightLcm m) = 1
  exact if_pos h

theorem coefficient_weight_of_two_le {m : ℕ} (h : 2 ≤ m) : coefficientWeight2 m = (m - 1) * weightLcm m := by
  show (if m ≤ 1 then 1 else (m - 1) * weightLcm m) = (m - 1) * weightLcm m
  exact if_neg (by omega)

theorem coefficient_weight_one : coefficientWeight2 1 = 1 := coefficient_weight_of_le_one le_rfl

noncomputable def weightedDerivativeIdeal (k : Type u) [CommRing k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (I : X.IdealSheafData)
    (m s : ℕ) : X.IdealSheafData :=
  ⨆ c : {c : ℕ → ℕ // s ≤ ∑ j ∈ Finset.range m, (m - j) * c j},
    ((List.range m).map (fun j => iteratedDerivIdealSheaf k p j I ^ (c.1 j))).prod

theorem weighted_derivative_ideal_def (k : Type u) [CommRing k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (I : X.IdealSheafData)
    (m s : ℕ) :
    weightedDerivativeIdeal k p I m s =
      ⨆ c : {c : ℕ → ℕ // s ≤ ∑ j ∈ Finset.range m, (m - j) * c j},
        ((List.range m).map (fun j => iteratedDerivIdealSheaf k p j I ^ (c.1 j))).prod := rfl

noncomputable def coefficientIdeal (k : Type u) [CommRing k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (I : X.IdealSheafData)
    (m : ℕ) : X.IdealSheafData :=
  weightedDerivativeIdeal k p I m (coefficientWeight2 m)

theorem coefficient_ideal_def (k : Type u) [CommRing k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (I : X.IdealSheafData)
    (m : ℕ) : coefficientIdeal k p I m = weightedDerivativeIdeal k p I m (coefficientWeight2 m) := rfl

def WeightedIdealDecreasing : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsNoetherianRing k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ), 1 ≤ m → HasMaximalOrder I m →
    ∀ s : ℕ, weightedDerivativeIdeal k p I m (s + 1) ≤ weightedDerivativeIdeal k p I m s

def WeightedIdealMultiplicative : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsNoetherianRing k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ), 1 ≤ m → HasMaximalOrder I m →
    ∀ s t : ℕ, weightedDerivativeIdeal k p I m s * weightedDerivativeIdeal k p I m t ≤ weightedDerivativeIdeal k p I m (s + t)

def WeightedIdealDerivativeStep : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsNoetherianRing k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ), 1 ≤ m → HasMaximalOrder I m →
    ∀ s : ℕ, derivIdealSheaf k p (weightedDerivativeIdeal k p I m (s + 1)) = weightedDerivativeIdeal k p I m s

def WeightedIdealTopDerivative : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsNoetherianRing k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ), 1 ≤ m → HasMaximalOrder I m →
    ∀ s : ℕ, 1 ≤ s →
      iteratedDerivIdealSheaf k p (s - 1) (weightedDerivativeIdeal k p I m s) =
        iteratedDerivIdealSheaf k p (m - 1) I

def WeightedIdealDerivativeAbsorption : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsNoetherianRing k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ), 1 ≤ m → HasMaximalOrder I m →
    ∀ s : ℕ, 1 ≤ s →
      iteratedDerivIdealSheaf k p (s - 1) (weightedDerivativeIdeal k p I m s) *
          derivIdealSheaf k p (weightedDerivativeIdeal k p I m s) ≤ weightedDerivativeIdeal k p I m s

def WeightedIdealLcmProductEquality : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsNoetherianRing k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ), 1 ≤ m → HasMaximalOrder I m →
    ∀ r t : ℕ, (m - 1) * weightLcm m ≤ t →
      weightedDerivativeIdeal k p I m (r * weightLcm m) * weightedDerivativeIdeal k p I m t =
        weightedDerivativeIdeal k p I m (r * weightLcm m + t)

def WeightedIdealLcmPowerEquality : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsNoetherianRing k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ), 1 ≤ m → HasMaximalOrder I m →
    ∀ r : ℕ, m - 1 ≤ r → ∀ j : ℕ, 1 ≤ j →
      weightedDerivativeIdeal k p I m (r * weightLcm m) ^ j = weightedDerivativeIdeal k p I m (j * (r * weightLcm m))

def WeightedIdealDerivativePowerBound : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsNoetherianRing k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ), 1 ≤ m → HasMaximalOrder I m →
    ∀ r : ℕ, m - 1 ≤ r → ∀ i : ℕ, i < r * weightLcm m →
      iteratedDerivIdealSheaf k p i (weightedDerivativeIdeal k p I m (r * weightLcm m)) ^ (r * weightLcm m) ≤
        weightedDerivativeIdeal k p I m (r * weightLcm m) ^ (r * weightLcm m - i)

def WeightedIdealOrderProperties : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsNoetherianRing k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ), 1 ≤ m → HasMaximalOrder I m →
    ∀ s : ℕ, 1 ≤ s →
      orderLocus (weightedDerivativeIdeal k p I m s) s = orderLocus I m ∧ orderBoundedBy (weightedDerivativeIdeal k p I m s) s

theorem WeightedIdealOrderProperties.apply (h : WeightedIdealOrderProperties.{u}) (k : Type u) [Field k]
    [CharZero k] [IsNoetherianRing k] (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p] (I : X.IdealSheafData) (m : ℕ)
    (hm : 1 ≤ m) (hmax : HasMaximalOrder I m) (s : ℕ) (hs : 1 ≤ s) :
    orderLocus (weightedDerivativeIdeal k p I m s) s = orderLocus I m ∧ orderBoundedBy (weightedDerivativeIdeal k p I m s) s :=
  h k X p I m hm hmax s hs

theorem WeightedIdealOrderProperties.order_locus_eq (h : WeightedIdealOrderProperties.{u}) (k : Type u)
    [Field k] [CharZero k] [IsNoetherianRing k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ) (hm : 1 ≤ m) (hmax : HasMaximalOrder I m) (s : ℕ) (hs : 1 ≤ s) :
    orderLocus (weightedDerivativeIdeal k p I m s) s = orderLocus I m :=
  (h k X p I m hm hmax s hs).1

theorem WeightedIdealOrderProperties.order_bound (h : WeightedIdealOrderProperties.{u}) (k : Type u) [Field k]
    [CharZero k] [IsNoetherianRing k] (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p] (I : X.IdealSheafData) (m : ℕ)
    (hm : 1 ≤ m) (hmax : HasMaximalOrder I m) (s : ℕ) (hs : 1 ≤ s) :
    orderBoundedBy (weightedDerivativeIdeal k p I m s) s :=
  (h k X p I m hm hmax s hs).2

def IntermediateIdealSequenceEquivalence : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsNoetherianRing k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ), 1 ≤ m → HasMaximalOrder I m →
    ∀ s : ℕ, 1 ≤ s → ∀ J : X.IdealSheafData, I ^ s ≤ J → J ≤ weightedDerivativeIdeal k p I m (m * s) →
      ∀ (E : List X.IdealSheafData) (d : BlowupSequenceData X),
        (d.MarkedAdmissible p I m E ↔ d.MarkedAdmissible p J (m * s) E) ∧
        (d.MarkedAdmissible p I m E → ∀ i : ℕ, i ≤ d.length →
          orderLocus (d.controlledIdeal J (m * s) i) (m * s) = orderLocus (d.controlledIdeal I m i) m)

def CoefficientIdealProperties : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsNoetherianRing k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ), 1 ≤ m → HasMaximalOrder I m →
    ∀ (E : List X.IdealSheafData) (d : BlowupSequenceData X),
      (d.MarkedAdmissible p I m E ↔ d.MarkedAdmissible p (coefficientIdeal k p I m) (coefficientWeight2 m) E) ∧
      (d.MarkedAdmissible p I m E → ∀ i : ℕ, i ≤ d.length →
        orderLocus (d.controlledIdeal (coefficientIdeal k p I m) (coefficientWeight2 m) i) (coefficientWeight2 m) =
          orderLocus (d.controlledIdeal I m i) m) ∧
      (iteratedDerivIdealSheaf k p (coefficientWeight2 m - 1) (coefficientIdeal k p I m) *
          derivIdealSheaf k p (coefficientIdeal k p I m) ≤ coefficientIdeal k p I m) ∧
      (∀ i : ℕ, i < coefficientWeight2 m →
        iteratedDerivIdealSheaf k p i (coefficientIdeal k p I m) ^ coefficientWeight2 m ≤
          coefficientIdeal k p I m ^ (coefficientWeight2 m - i))

structure WeightedDerivativeIdealTheory : Prop where
  coefficient_ideal_properties : CoefficientIdealProperties.{u}
  weighted_derivative_succ_le : WeightedIdealDecreasing.{u}
  weighted_derivative_mul_le : WeightedIdealMultiplicative.{u}
  weighted_ideal_derivative_step : WeightedIdealDerivativeStep.{u}
  weighted_ideal_top_derivative : WeightedIdealTopDerivative.{u}
  weighted_ideal_derivative_absorption : WeightedIdealDerivativeAbsorption.{u}
  weighted_ideal_lcm_product_equality : WeightedIdealLcmProductEquality.{u}
  weighted_ideal_lcm_power_equality : WeightedIdealLcmPowerEquality.{u}
  weighted_ideal_derivative_power_bound : WeightedIdealDerivativePowerBound.{u}
  weighted_ideal_order_properties : WeightedIdealOrderProperties.{u}
  intermediate_ideal_sequence_equiv : IntermediateIdealSequenceEquivalence.{u}

end SchemeGeometry
