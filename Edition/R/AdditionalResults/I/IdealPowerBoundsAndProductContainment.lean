/- Reading edition
Defines power bounds for iterated ideal operations, establishes the bounds for
multiplicities zero and one, and introduces a product containment condition using the
penultimate iterate.
-/

import Mathlib
import R.AdditionalResults.D.DerivativeIdealsOfCommutativeAlgebras
import R.AdditionalResults.R.RelativeDerivativeIdealSheaves

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace SchemeGeometry

variable (k : Type u) [CommRing k] [IsNoetherianRing k] {X : Scheme.{u}}
  (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]

def IteratedIdealPowerBound (I : X.IdealSheafData) (m : ℕ) : Prop :=
  ∀ i < m, iteratedDerivIdealSheaf k p i I ^ m ≤ I ^ (m - i)

theorem iteratedIdealPowerBound_iff (I : X.IdealSheafData) (m : ℕ) :
    IteratedIdealPowerBound k p I m ↔ ∀ i < m, iteratedDerivIdealSheaf k p i I ^ m ≤ I ^ (m - i) :=
  Iff.rfl

theorem IteratedIdealPowerBound.twice_pow_le {I : X.IdealSheafData} {m : ℕ} (h : IteratedIdealPowerBound k p I m)
    {i : ℕ} (hi : i < m) : iteratedDerivIdealSheaf k p i I ^ m ≤ I ^ (m - i) :=
  h i hi

theorem iteratedIdealPowerBound_of_pow_le {I : X.IdealSheafData} {m : ℕ}
    (h : ∀ i < m, iteratedDerivIdealSheaf k p i I ^ m ≤ I ^ (m - i)) : IteratedIdealPowerBound k p I m :=
  h

theorem iteratedIdealPowerBound_one (I : X.IdealSheafData) : IteratedIdealPowerBound k p I 1 := by
  intro i hi
  obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
  have h : iteratedDerivIdealSheaf k p 0 I = I := iteratedDerivIdealSheaf_zero k p I
  exact le_of_eq (by rw [h, Nat.sub_zero])

theorem iteratedIdealPowerBound_zero (I : X.IdealSheafData) : IteratedIdealPowerBound k p I 0 := by
  intro i hi
  exact absurd hi (Nat.not_lt_zero i)

noncomputable def penultimateIdeal (I : X.IdealSheafData) (m : ℕ) : X.IdealSheafData :=
  iteratedDerivIdealSheaf k p (m - 1) I

@[simp] theorem penultimateIdeal_eq_iterate (I : X.IdealSheafData) (m : ℕ) :
    penultimateIdeal k p I m = iteratedDerivIdealSheaf k p (m - 1) I :=
  rfl

theorem penultimateIdeal_one (I : X.IdealSheafData) : penultimateIdeal k p I 1 = I :=
  rfl

theorem penultimateIdeal_on_affine (I : X.IdealSheafData) (m : ℕ) (U : X.affineOpens) :
    (penultimateIdeal k p I m).ideal U =
      @iteratedDerivIdeal k _ _ _ (sectionAlgebra k p U.1) (m - 1) (I.ideal U) :=
  iteratedDerivIdealSheaf_ideal k p (m - 1) I U

theorem penultimateIdeal_mono {I J : X.IdealSheafData} (m : ℕ) (h : I ≤ J) :
    penultimateIdeal k p I m ≤ penultimateIdeal k p J m :=
  iteratedDerivIdealSheaf_monotone k p (m - 1) h

theorem le_penultimateIdeal (I : X.IdealSheafData) (m : ℕ) : I ≤ penultimateIdeal k p I m :=
  le_iteratedDerivIdealSheaf k p (m - 1) I

def PenultimateProductContainment (I : X.IdealSheafData) (m : ℕ) : Prop :=
  penultimateIdeal k p I m * derivIdealSheaf k p I ≤ I

theorem penultimateProductContainment_iff (I : X.IdealSheafData) (m : ℕ) :
    PenultimateProductContainment k p I m ↔ penultimateIdeal k p I m * derivIdealSheaf k p I ≤ I :=
  Iff.rfl

theorem PenultimateProductContainment.val_prod_le_add {I : X.IdealSheafData} {m : ℕ}
    (h : PenultimateProductContainment k p I m) : penultimateIdeal k p I m * derivIdealSheaf k p I ≤ I :=
  h

theorem penultimateProductContainment_of_le {I : X.IdealSheafData} {m : ℕ}
    (h : penultimateIdeal k p I m * derivIdealSheaf k p I ≤ I) : PenultimateProductContainment k p I m :=
  h

end SchemeGeometry
