/- Reading edition
Constructs relative derivative ideal sheaves from affine sections and proves monotonicity,
iteration formulas, and containment in the corresponding ordinary derivative ideal
sheaves.
-/

import Mathlib
import R.AdditionalResults.R.RelativeDerivativeIdealSheaves
import R.AdditionalResults.L.LogarithmicDerivativeIdeals
import R.AdditionalResults.L.LocalizationOfLogDerivativeIdeals

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace SchemeGeometry

private theorem relative_deriv_ideal_map_basic_open (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (P I : X.IdealSheafData) :
    ∀ (U : X.affineOpens) (f : Γ(X, U.1)),
      Ideal.map (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom
          (@logDerivIdeal k _ _ _ (sectionAlgebra k p U.1) (P.ideal U) (I.ideal U)) =
        @logDerivIdeal k _ _ _ (sectionAlgebra k p (X.affineBasicOpen f).1)
          (P.ideal (X.affineBasicOpen f)) (I.ideal (X.affineBasicOpen f)) := by
  intro U f
  have hAffine2 : IsAffineOpen U.1 := U.2
  let isAlgebraic_of_derivation_det_ne_zero : Algebra k Γ(X, U.1) := sectionAlgebra k p U.1
  let algBasic : Algebra k Γ(X, X.basicOpen f) := sectionAlgebra k p (X.basicOpen f)
  let basicOpenAlgebra : Algebra Γ(X, U.1) Γ(X, X.basicOpen f) :=
    (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom.toAlgebra
  have expTower : IsScalarTower k Γ(X, U.1) Γ(X, X.basicOpen f) :=
    sections_function_field_scalar_tower k p U.1 f rfl rfl rfl
  have loc : IsLocalization.Away f Γ(X, X.basicOpen f) := hAffine2.isLocalization_basicOpen f
  have hSumMul2 : Module.FinitePresentation Γ(X, U.1) (KaehlerDifferential k Γ(X, U.1)) :=
    kaehler_finitePresentation_sections k p U rfl
  have coordForms_noetherian : IsNoetherianRing Γ(X, U.1) := isNoetherianRing_sections_of_affine k p U rfl
  have hP : (P.ideal U).FG := IsNoetherian.noetherian _
  have key := map_log_deriv_ideal_away (S' := Γ(X, X.basicOpen f)) k f hP (I.ideal U)
  rw [← P.map_ideal_basicOpen U f, ← I.map_ideal_basicOpen U f]
  exact key

noncomputable def relativeDerivIdealSheaf (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (P I : X.IdealSheafData) : X.IdealSheafData where
  ideal U := @logDerivIdeal k _ _ _ (sectionAlgebra k p U.1) (P.ideal U) (I.ideal U)
  map_ideal_basicOpen := relative_deriv_ideal_map_basic_open k p P I

@[simp] theorem relative_deriv_ideal_sheaf_ideal (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (P I : X.IdealSheafData) (U : X.affineOpens) :
    (relativeDerivIdealSheaf k p P I).ideal U =
      @logDerivIdeal k _ _ _ (sectionAlgebra k p U.1) (P.ideal U) (I.ideal U) :=
  rfl

theorem le_relative_deriv_ideal_sheaf (k : Type u) [CommRing k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (P I : X.IdealSheafData) :
    I ≤ relativeDerivIdealSheaf k p P I := by
  intro U
  exact @le_logDerivIdeal k _ _ _ (sectionAlgebra k p U.1) (P.ideal U) (I.ideal U)

theorem relative_deriv_ideal_sheaf_monotone (k : Type u) [CommRing k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (P : X.IdealSheafData) :
    Monotone (relativeDerivIdealSheaf k p P) := by
  intro I J h U
  exact @logDerivIdeal_mono k _ _ _ (sectionAlgebra k p U.1) (P.ideal U)
    (I.ideal U) (J.ideal U) (h U)

theorem relative_deriv_sheaf_le_deriv_sheaf (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (P I : X.IdealSheafData) :
    relativeDerivIdealSheaf k p P I ≤ derivIdealSheaf k p I := by
  intro U
  exact @logDerivIdeal_le_derivIdeal k _ _ _ (sectionAlgebra k p U.1) (P.ideal U) (I.ideal U)

noncomputable def iteratedRelativeDerivIdealSheaf (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (P : X.IdealSheafData) : ℕ → X.IdealSheafData → X.IdealSheafData
  | 0, I => I
  | (r + 1), I => relativeDerivIdealSheaf k p P (iteratedRelativeDerivIdealSheaf k p P r I)

@[simp] theorem iterated_relative_deriv_sheaf_zero (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (P I : X.IdealSheafData) : iteratedRelativeDerivIdealSheaf k p P 0 I = I :=
  rfl

theorem iterated_relative_deriv_sheaf_succ (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (P : X.IdealSheafData) (r : ℕ) (I : X.IdealSheafData) :
    iteratedRelativeDerivIdealSheaf k p P (r + 1) I =
      relativeDerivIdealSheaf k p P (iteratedRelativeDerivIdealSheaf k p P r I) :=
  rfl

theorem iterated_relative_deriv_sheaf_one (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (P I : X.IdealSheafData) :
    iteratedRelativeDerivIdealSheaf k p P 1 I = relativeDerivIdealSheaf k p P I :=
  rfl

theorem iterated_relative_deriv_sheaf_add (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (P : X.IdealSheafData) (r s : ℕ) (I : X.IdealSheafData) :
    iteratedRelativeDerivIdealSheaf k p P (r + s) I =
      iteratedRelativeDerivIdealSheaf k p P r (iteratedRelativeDerivIdealSheaf k p P s I) := by
  induction r with
  | zero =>
      rw [Nat.zero_add, iterated_relative_deriv_sheaf_zero]
  | succ r ih =>
      have hrs : r + 1 + s = (r + s) + 1 := by omega
      rw [hrs, iterated_relative_deriv_sheaf_succ, iterated_relative_deriv_sheaf_succ, ih]

@[simp] theorem iterated_relative_deriv_sheaf_ideal (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (P : X.IdealSheafData) (r : ℕ) (I : X.IdealSheafData) (U : X.affineOpens) :
    (iteratedRelativeDerivIdealSheaf k p P r I).ideal U =
      @iteratedLogDerivIdeal k _ _ _ (sectionAlgebra k p U.1) (P.ideal U) r (I.ideal U) := by
  induction r with
  | zero =>
      rw [iterated_relative_deriv_sheaf_zero,
        @iteratedLogDerivIdeal_zero k _ _ _ (sectionAlgebra k p U.1) (P.ideal U) (I.ideal U)]
  | succ r ih =>
      rw [iterated_relative_deriv_sheaf_succ, relative_deriv_ideal_sheaf_ideal, ih,
        @iteratedLogDerivIdeal_succ k _ _ _ (sectionAlgebra k p U.1) (P.ideal U) r (I.ideal U)]

theorem le_iterated_relative_deriv_sheaf (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (P : X.IdealSheafData) (r : ℕ) (I : X.IdealSheafData) :
    I ≤ iteratedRelativeDerivIdealSheaf k p P r I := by
  induction r with
  | zero => exact le_of_eq (iterated_relative_deriv_sheaf_zero k p P I).symm
  | succ r ih =>
      rw [iterated_relative_deriv_sheaf_succ]
      exact le_trans ih (le_relative_deriv_ideal_sheaf k p P (iteratedRelativeDerivIdealSheaf k p P r I))

theorem iterated_relative_deriv_sheaf_mono (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (P : X.IdealSheafData) (r : ℕ) :
    Monotone (iteratedRelativeDerivIdealSheaf k p P r) := by
  induction r with
  | zero =>
      intro I J h
      rw [iterated_relative_deriv_sheaf_zero, iterated_relative_deriv_sheaf_zero]
      exact h
  | succ r ih =>
      intro I J h
      rw [iterated_relative_deriv_sheaf_succ, iterated_relative_deriv_sheaf_succ]
      exact relative_deriv_ideal_sheaf_monotone k p P (ih h)

theorem iterated_relative_deriv_mono_steps (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (P : X.IdealSheafData) {r r' : ℕ} (h : r ≤ r') (I : X.IdealSheafData) :
    iteratedRelativeDerivIdealSheaf k p P r I ≤ iteratedRelativeDerivIdealSheaf k p P r' I := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [iterated_relative_deriv_sheaf_add k p P r s I]
  exact iterated_relative_deriv_sheaf_mono k p P r (le_iterated_relative_deriv_sheaf k p P s I)

theorem iterated_relative_le_iterated_deriv (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (P : X.IdealSheafData) (r : ℕ) (I : X.IdealSheafData) :
    iteratedRelativeDerivIdealSheaf k p P r I ≤ iteratedDerivIdealSheaf k p r I := by
  induction r with
  | zero =>
      exact le_of_eq
        ((iterated_relative_deriv_sheaf_zero k p P I).trans (iteratedDerivIdealSheaf_zero k p I).symm)
  | succ r ih =>
      rw [iterated_relative_deriv_sheaf_succ, iteratedDerivIdealSheaf_succ]
      exact le_trans
        (relative_deriv_sheaf_le_deriv_sheaf k p P (iteratedRelativeDerivIdealSheaf k p P r I))
        (derivIdealSheaf_monotone k p ih)

end SchemeGeometry
