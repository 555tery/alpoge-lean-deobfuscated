/- Reading edition
Defines smooth effective Cartier divisors, simple normal crossings boundaries, and centers
locally cut out by coordinate subsets in étale charts adapted to the boundary.
-/

import Mathlib
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry

abbrev restrictIdeal2 {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.Opens) :
    U.toScheme.IdealSheafData :=
  I.comap U.ι

theorem restrict_ideal_eq_comap {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.Opens) :
    restrictIdeal2 I U = I.comap U.ι := rfl

theorem restrict_ideal_eq_top_iff {X : Scheme.{u}} (I : X.IdealSheafData)
    (U : X.Opens) :
    restrictIdeal2 I U = ⊤ ↔ ∀ x : X, x ∈ U → x ∉ I.support := by
  have hbot : ((⊥ : TopologicalSpace.Closeds U.toScheme) : Set U.toScheme) = ∅ := rfl
  have hClosedAll : ∀ A : TopologicalSpace.Closeds U.toScheme,
      (A = ⊥ ↔ ∀ y : U.toScheme, y ∉ A) := by
    intro A
    constructor
    · rintro rfl y hy
      have hy' : y ∈ ((⊥ : TopologicalSpace.Closeds U.toScheme) : Set U.toScheme) := hy
      rw [hbot] at hy'
      exact hy'
    · intro imported_bound_spec
      have hA : (A : Set U.toScheme) = ∅ :=
        Set.Subset.antisymm (fun y hy => absurd hy (imported_bound_spec y)) (Set.empty_subset _)
      exact SetLike.coe_injective (hA.trans hbot.symm)
  have key : ∀ (x : X) (hx : x ∈ U),
      ((⟨x, hx⟩ : U.toScheme) ∈ (I.comap U.ι).support ↔ x ∈ I.support) := by
    intro x hx
    simp only [Scheme.IdealSheafData.support_comap]
    rfl
  rw [restrict_ideal_eq_comap]
  rw [← Scheme.IdealSheafData.support_eq_bot_iff, hClosedAll]
  constructor
  · intro h x hx hmem
    exact h ⟨x, hx⟩ ((key x hx).mpr hmem)
  · rintro h ⟨x, hx⟩ hy
    exact h x hx ((key x hx).mp hy)

theorem restrict_ideal_of_le {X : Scheme.{u}} (I : X.IdealSheafData)
    {U V : X.Opens} (h : V ≤ U) :
    restrictIdeal2 I V = (restrictIdeal2 I U).comap (X.homOfLE h) := by
  have hcomp : X.homOfLE h ≫ U.ι = V.ι := by simp
  show I.comap V.ι = (I.comap U.ι).comap (X.homOfLE h)
  rw [← Scheme.IdealSheafData.comap_comp, hcomp]

theorem restrict_ideal_eq_of_le {X : Scheme.{u}} {I J : X.IdealSheafData} {U V : X.Opens}
    (h : V ≤ U) (hU : restrictIdeal2 I U = restrictIdeal2 J U) :
    restrictIdeal2 I V = restrictIdeal2 J V := by
  rw [restrict_ideal_of_le I h,
    restrict_ideal_of_le J h, hU]

theorem restrict_ideal_comap {X Y : Scheme.{u}} (f : X ⟶ Y)
    (I : Y.IdealSheafData) (U : Y.Opens) (V : X.Opens) (h : V ≤ f ⁻¹ᵁ U) :
    restrictIdeal2 (I.comap f) V = (restrictIdeal2 I U).comap (f.resLE U V h) := by
  have hcomp : f.resLE U V h ≫ U.ι = V.ι ≫ f := by simp
  show (I.comap f).comap V.ι = (I.comap U.ι).comap (f.resLE U V h)
  rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, hcomp]

abbrev idealSupport {X : Scheme.{u}} (I : X.IdealSheafData) : TopologicalSpace.Closeds X :=
  I.support

theorem ideal_support_eq {X : Scheme.{u}} (I : X.IdealSheafData) :
    idealSupport I = I.support := rfl

def IdealContainedIn {X : Scheme.{u}} (I J : X.IdealSheafData) : Prop := I ≤ J

theorem ideal_contained_in_iff {X : Scheme.{u}} (I J : X.IdealSheafData) :
    IdealContainedIn I J ↔ I ≤ J := Iff.rfl

theorem ideal_contained_in_refl {X : Scheme.{u}} (I : X.IdealSheafData) : IdealContainedIn I I :=
  le_refl I

theorem ideal_contained_in_top {X : Scheme.{u}} (I : X.IdealSheafData) : IdealContainedIn I ⊤ :=
  le_top

def SupportContainsNoComponent {X : Scheme.{u}} (I : X.IdealSheafData) : Prop :=
  ∀ T ∈ irreducibleComponents (↥X), ¬ T ⊆ (I.support : Set ↥X)

theorem support_contains_no_component_iff {X : Scheme.{u}} (I : X.IdealSheafData) :
    SupportContainsNoComponent I ↔ ∀ T ∈ irreducibleComponents (↥X), ¬ T ⊆ (I.support : Set ↥X) :=
  Iff.rfl

def IsSmoothEffectiveCartierDivisor {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (D : X.IdealSheafData) : Prop :=
  isEffectiveCartierIdeal D ∧ AlgebraicGeometry.Smooth (D.subschemeι ≫ p)

theorem smooth_effective_cartier_divisor_iff {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (D : X.IdealSheafData) :
    IsSmoothEffectiveCartierDivisor p D ↔
      isEffectiveCartierIdeal D ∧ AlgebraicGeometry.Smooth (D.subschemeι ≫ p) :=
  Iff.rfl

abbrev affineCoordinateSpace (k : Type u) [Field k] (m : ℕ) : Scheme.{u} :=
  AffineSpace (ULift.{u} (Fin m)) (Spec (CommRingCat.of k))

abbrev affineSpaceProjection2 (k : Type u) [Field k] (m : ℕ) :
    affineCoordinateSpace k m ⟶ Spec (CommRingCat.of k) :=
  (affineCoordinateSpace k m ↘ Spec (CommRingCat.of k))

structure JacobianChart {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (U : X.Opens) (m : ℕ) : Type u where
  map : U.toScheme ⟶ affineCoordinateSpace k m
  map_comp2 : map ≫ affineSpaceProjection2 k m = U.ι ≫ p
  etale2 : AlgebraicGeometry.Etale map

def coordinateSubspaceIdeal (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) :
    (affineCoordinateSpace k m).IdealSheafData :=
  Scheme.IdealSheafData.ofIdealTop
    (Ideal.span
      ((fun i : Fin m => AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i)) ''
        (S : Set (Fin m))))

theorem coordinate_subspace_ideal_eq (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) :
    coordinateSubspaceIdeal k m S =
      Scheme.IdealSheafData.ofIdealTop
        (Ideal.span
          ((fun i : Fin m => AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i)) ''
            (S : Set (Fin m)))) := rfl

def JacobianChart.coordinateIdeal {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ}
    (c : JacobianChart p U m) (S : Finset (Fin m)) : U.toScheme.IdealSheafData :=
  (coordinateSubspaceIdeal k m S).comap c.map

theorem JacobianChart.coordinate_ideal_eq_comap {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ}
    (c : JacobianChart p U m) (S : Finset (Fin m)) :
    c.coordinateIdeal S = (coordinateSubspaceIdeal k m S).comap c.map := rfl

def HasNormalCrossingsAt {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (E : List X.IdealSheafData) (x : X) : Prop :=
  ∃ (U : X.Opens) (_ : x ∈ U) (m : ℕ) (c : JacobianChart p U m) (a : ℕ → Option (Fin m)),
    (∀ i < E.length, ∀ j < E.length, ∀ t : Fin m, a i = some t → a j = some t → i = j) ∧
    (∀ i, ∀ h : i < E.length, a i = none → restrictIdeal2 (E[i]'h) U = ⊤) ∧
    (∀ i, ∀ h : i < E.length, ∀ t : Fin m, a i = some t →
      restrictIdeal2 (E[i]'h) U = c.coordinateIdeal {t})

def IsSimpleNormalCrossings {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (E : List X.IdealSheafData) : Prop :=
  (∀ D ∈ E, IsSmoothEffectiveCartierDivisor p D) ∧ ∀ x : X, HasNormalCrossingsAt p E x

theorem simple_normal_crossings_iff {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (E : List X.IdealSheafData) :
    IsSimpleNormalCrossings p E ↔
      (∀ D ∈ E, IsSmoothEffectiveCartierDivisor p D) ∧ ∀ x : X, HasNormalCrossingsAt p E x :=
  Iff.rfl

def CenterHasNormalCrossings {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (Z : X.IdealSheafData)
    (E : List X.IdealSheafData) : Prop :=
  ∀ x ∈ Z.support,
    ∃ (U : X.Opens) (_ : x ∈ U) (m : ℕ) (c : JacobianChart p U m) (a : ℕ → Option (Fin m))
      (S : Finset (Fin m)),
      (∀ i < E.length, ∀ j < E.length, ∀ t : Fin m, a i = some t → a j = some t → i = j) ∧
      (∀ i, ∀ h : i < E.length, a i = none → restrictIdeal2 (E[i]'h) U = ⊤) ∧
      (∀ i, ∀ h : i < E.length, ∀ t : Fin m, a i = some t →
        restrictIdeal2 (E[i]'h) U = c.coordinateIdeal {t}) ∧
      restrictIdeal2 Z U = c.coordinateIdeal S

theorem center_has_normal_crossings_iff {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (Z : X.IdealSheafData)
    (E : List X.IdealSheafData) :
    CenterHasNormalCrossings p Z E ↔
      ∀ x ∈ Z.support,
        ∃ (U : X.Opens) (_ : x ∈ U) (m : ℕ) (c : JacobianChart p U m) (a : ℕ → Option (Fin m))
          (S : Finset (Fin m)),
          (∀ i < E.length, ∀ j < E.length, ∀ t : Fin m, a i = some t → a j = some t → i = j) ∧
          (∀ i, ∀ h : i < E.length, a i = none → restrictIdeal2 (E[i]'h) U = ⊤) ∧
          (∀ i, ∀ h : i < E.length, ∀ t : Fin m, a i = some t →
            restrictIdeal2 (E[i]'h) U = c.coordinateIdeal {t}) ∧
          restrictIdeal2 Z U = c.coordinateIdeal S :=
  Iff.rfl

theorem CenterHasNormalCrossings.local_model_log_estimate {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {Z : X.IdealSheafData}
    {E : List X.IdealSheafData} (h : CenterHasNormalCrossings p Z E) {x : X} (hx : x ∈ Z.support) :
    ∃ (U : X.Opens) (_ : x ∈ U) (m : ℕ) (c : JacobianChart p U m) (a : ℕ → Option (Fin m))
      (S : Finset (Fin m)),
      (∀ i < E.length, ∀ j < E.length, ∀ t : Fin m, a i = some t → a j = some t → i = j) ∧
      (∀ i, ∀ h : i < E.length, a i = none → restrictIdeal2 (E[i]'h) U = ⊤) ∧
      (∀ i, ∀ h : i < E.length, ∀ t : Fin m, a i = some t →
        restrictIdeal2 (E[i]'h) U = c.coordinateIdeal {t}) ∧
      restrictIdeal2 Z U = c.coordinateIdeal S :=
  h x hx

theorem center_normal_crossings_iff_coords {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (Z : X.IdealSheafData)
    (E : List X.IdealSheafData) :
    CenterHasNormalCrossings p Z E ↔
      ∀ x ∈ Z.support,
        ∃ (U : X.Opens) (_ : x ∈ U) (m : ℕ) (c : JacobianChart p U m) (S : Finset (Fin m)),
          restrictIdeal2 Z U = c.coordinateIdeal S ∧
          ∃ a : ℕ → Option (Fin m),
            (∀ i < E.length, ∀ j < E.length, ∀ t : Fin m, a i = some t → a j = some t → i = j) ∧
            (∀ i, ∀ h : i < E.length, a i = none → restrictIdeal2 (E[i]'h) U = ⊤) ∧
            (∀ i, ∀ h : i < E.length, ∀ t : Fin m, a i = some t →
              restrictIdeal2 (E[i]'h) U = c.coordinateIdeal {t}) := by
  constructor
  · intro h x hx
    obtain ⟨U, hU, m, c, a, S, h1, h2, h3, h4⟩ := h x hx
    exact ⟨U, hU, m, c, S, h4, a, h1, h2, h3⟩
  · intro h x hx
    obtain ⟨U, hU, m, c, S, h4, a, h1, h2, h3⟩ := h x hx
    exact ⟨U, hU, m, c, a, S, h1, h2, h3, h4⟩

theorem center_normal_crossings_of_charts {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {Z : X.IdealSheafData}
    {E : List X.IdealSheafData}
    (h : ∀ x ∈ Z.support,
      ∃ (U : X.Opens) (_ : x ∈ U) (m : ℕ) (c : JacobianChart p U m) (a : ℕ → Option (Fin m))
        (S : Finset (Fin m)),
        (∀ i < E.length, ∀ j < E.length, ∀ t : Fin m, a i = some t → a j = some t → i = j) ∧
        (∀ i, ∀ h : i < E.length, a i = none → restrictIdeal2 (E[i]'h) U = ⊤) ∧
        (∀ i, ∀ h : i < E.length, ∀ t : Fin m, a i = some t →
          restrictIdeal2 (E[i]'h) U = c.coordinateIdeal {t}) ∧
        restrictIdeal2 Z U = c.coordinateIdeal S) :
    CenterHasNormalCrossings p Z E :=
  h

theorem normal_crossings_at_of_chart {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {E : List X.IdealSheafData} {x : X}
    (h : ∃ (U : X.Opens) (_ : x ∈ U) (m : ℕ) (c : JacobianChart p U m) (a : ℕ → Option (Fin m)),
      (∀ i < E.length, ∀ j < E.length, ∀ t : Fin m, a i = some t → a j = some t → i = j) ∧
      (∀ i, ∀ h : i < E.length, a i = none → restrictIdeal2 (E[i]'h) U = ⊤) ∧
      (∀ i, ∀ h : i < E.length, ∀ t : Fin m, a i = some t →
        restrictIdeal2 (E[i]'h) U = c.coordinateIdeal {t})) :
    HasNormalCrossingsAt p E x :=
  h

theorem HasNormalCrossingsAt.local_model_log_estimate {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {E : List X.IdealSheafData} {x : X}
    (h : HasNormalCrossingsAt p E x) :
    ∃ (U : X.Opens) (_ : x ∈ U) (m : ℕ) (c : JacobianChart p U m) (a : ℕ → Option (Fin m)),
      (∀ i < E.length, ∀ j < E.length, ∀ t : Fin m, a i = some t → a j = some t → i = j) ∧
      (∀ i, ∀ h : i < E.length, a i = none → restrictIdeal2 (E[i]'h) U = ⊤) ∧
      (∀ i, ∀ h : i < E.length, ∀ t : Fin m, a i = some t →
        restrictIdeal2 (E[i]'h) U = c.coordinateIdeal {t}) :=
  h

theorem CenterHasNormalCrossings.exists_chart_of_cons {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {Z : X.IdealSheafData}
    {H : X.IdealSheafData} {E : List X.IdealSheafData}
    (h : CenterHasNormalCrossings p Z (H :: E)) {x : X} (hx : x ∈ Z.support) :
    ∃ (U : X.Opens) (_ : x ∈ U) (m : ℕ) (c : JacobianChart p U m) (S : Finset (Fin m))
      (aH : Option (Fin m)) (a : ℕ → Option (Fin m)),
      restrictIdeal2 Z U = c.coordinateIdeal S ∧
      (aH = none → restrictIdeal2 H U = ⊤) ∧
      (∀ t : Fin m, aH = some t → restrictIdeal2 H U = c.coordinateIdeal {t}) ∧
      (∀ i, ∀ h : i < E.length, a i = none → restrictIdeal2 (E[i]'h) U = ⊤) ∧
      (∀ i, ∀ h : i < E.length, ∀ t : Fin m, a i = some t →
        restrictIdeal2 (E[i]'h) U = c.coordinateIdeal {t}) ∧
      (∀ i < E.length, ∀ t : Fin m, a i = some t → aH ≠ some t) ∧
      (∀ i < E.length, ∀ j < E.length, ∀ t : Fin m, a i = some t → a j = some t → i = j) := by
  obtain ⟨U, hU, m, c, a, S, h1, h2, h3, h4⟩ := h x hx
  have hResidualZero : 0 < (H :: E).length := by simp
  refine ⟨U, hU, m, c, S, a 0, fun i => a (i + 1), h4, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0
    have hres := h2 0 hResidualZero h0
    simpa using hres
  · intro t ht
    have hres := h3 0 hResidualZero t ht
    simpa using hres
  · intro i hi hni
    have hi' : i + 1 < (H :: E).length := by
      simp only [List.length_cons]; omega
    have hres := h2 (i + 1) hi' hni
    simpa using hres
  · intro i hi t ht
    have hi' : i + 1 < (H :: E).length := by
      simp only [List.length_cons]; omega
    have hres := h3 (i + 1) hi' t ht
    simpa using hres
  · intro i hi t ht hc
    have hi' : i + 1 < (H :: E).length := by
      simp only [List.length_cons]; omega
    have := h1 (i + 1) hi' 0 hResidualZero t ht hc
    omega
  · intro i hi j hj t hti htNe6
    have hi' : i + 1 < (H :: E).length := by
      simp only [List.length_cons]; omega
    have hj' : j + 1 < (H :: E).length := by
      simp only [List.length_cons]; omega
    have := h1 (i + 1) hi' (j + 1) hj' t hti htNe6
    omega

theorem HasNormalCrossingsAt.galois_image_input_of_components {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {D : X.IdealSheafData} {L : List X.IdealSheafData}
    {x : X} (h : HasNormalCrossingsAt p (D :: L) x) : HasNormalCrossingsAt p [D] x := by
  obtain ⟨U, hU, m, c, a, h1, h2, h3⟩ := h
  have hResidualZero : 0 < (D :: L).length := by simp
  refine ⟨U, hU, m, c, a, ?_, ?_, ?_⟩
  · intro i hi j hj t hti htNe6
    simp only [List.length_singleton] at hi hj
    omega
  · intro i hi hni
    simp only [List.length_singleton] at hi
    have hIndexZero2 : i = 0 := by omega
    subst hIndexZero2
    have := h2 0 hResidualZero hni
    simpa using this
  · intro i hi t ht
    simp only [List.length_singleton] at hi
    have hIndexZero2 : i = 0 := by omega
    subst hIndexZero2
    have := h3 0 hResidualZero t ht
    simpa using this

theorem IsSimpleNormalCrossings.galois_image_input_of_components {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {D : X.IdealSheafData} {L : List X.IdealSheafData}
    (h : IsSimpleNormalCrossings p (D :: L)) : IsSimpleNormalCrossings p [D] := by
  refine ⟨?_, fun x => (h.2 x).galois_image_input_of_components⟩
  intro D' hD'
  simp only [List.mem_singleton] at hD'
  subst hD'
  exact h.1 D' (by simp)

end SchemeGeometry
