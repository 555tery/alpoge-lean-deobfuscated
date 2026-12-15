/- Reading edition
Defines locally monomial boundary ideals and orders invariants by increasing rank,
decreasing value, and lexicographic position lists, then states smooth pullback and
reindexing conditions.
-/

import Mathlib
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.B.BoundaryIntersectionCenterAlgorithm
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

namespace MonomialInvariant

def isLocallyMonomial {X : Scheme.{u}} (E : List X.IdealSheafData) (M : X.IdealSheafData) : Prop :=
  ∀ x : ↥X, ∃ U : X.Opens, x ∈ U ∧ ∃ a : Fin E.length → ℕ,
    M.comap U.ι =
      (List.ofFn (fun i : Fin E.length => (E.get i).comap U.ι ^ a i)).foldr (· * ·) ⊤

structure MonomialInput (T : ResolutionProblem.{u}) : Prop where
  valid : T.IsStandard
  monomial : isLocallyMonomial T.boundary T.ideal

def sortedPositions {n : ℕ} (J : Finset (Fin n)) : List ℕ :=
  (J.sort (· ≤ ·)).map Fin.val

theorem sorted_positions_def {n : ℕ} (J : Finset (Fin n)) :
    sortedPositions J = (J.sort (· ≤ ·)).map Fin.val := rfl

theorem mem_sorted_positions_iff {n : ℕ} (J : Finset (Fin n)) (a : ℕ) :
    a ∈ sortedPositions J ↔ ∃ j ∈ J, (j : ℕ) = a := by
  simp [sortedPositions, List.mem_map, Finset.mem_sort]

structure RestrictedHomComposition (n : ℕ) : Type where
  positions : Finset (Fin n)
  rank : ℕ
  value : ℕ∞

def RestrictedHomComposition.sortedPositions {n : ℕ} (K : RestrictedHomComposition n) : List ℕ :=
  _root_.SchemeGeometry.MonomialInvariant.sortedPositions K.positions

def RestrictedHomComposition.AuxVar2 {n n' : ℕ} (K : RestrictedHomComposition n) (K' : RestrictedHomComposition n') : Prop :=
  K.rank < K'.rank ∨
    (K.rank = K'.rank ∧
      (K'.value < K.value ∨
        (K.value = K'.value ∧
          List.Lex (· < ·) K.sortedPositions K'.sortedPositions)))

def RestrictedHomComposition.Le {n n' : ℕ} (K : RestrictedHomComposition n) (K' : RestrictedHomComposition n') : Prop :=
  K.AuxVar2 K' ∨
    (K.rank = K'.rank ∧ K.value = K'.value ∧ K.sortedPositions = K'.sortedPositions)

def RestrictedHomComposition.extend2 {n : ℕ} (K : RestrictedHomComposition n) : RestrictedHomComposition (n + 1) where
  positions := K.positions.image Fin.castSucc
  rank := K.rank
  value := K.value

def change_support_weight_bound {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ) (L : List Y.IdealSheafData) :
    RestrictedHomComposition L.length where
  positions := selectedBoundaryIndices I m L
  rank := minBoundaryCardinality I m L
  value := exponentR2 I m L

@[simp] theorem invariant_positions {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) : (change_support_weight_bound I m L).positions = selectedBoundaryIndices I m L := rfl

@[simp] theorem invariant_rank {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) : (change_support_weight_bound I m L).rank = minBoundaryCardinality I m L := rfl

@[simp] theorem invariant_value {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) : (change_support_weight_bound I m L).value = exponentR2 I m L := rfl

@[simp] theorem invariant_sorted_positions {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) :
    (change_support_weight_bound I m L).sortedPositions = sortedPositions (selectedBoundaryIndices I m L) := rfl

def smoothPullbackInvariantComparison : Prop :=
  ∀ (T : ResolutionProblem.{u}), MonomialInput T →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h], h ≫ T.structureMap2 = q →
      MonomialInput (T.pullbackAlong Y q h) →
      ((minBoundaryCardinality (T.ideal.comap h) T.mult (T.boundary.map fun D => D.comap h) = 0 ∨
          (change_support_weight_bound T.ideal T.mult T.boundary).Le
            (change_support_weight_bound (T.ideal.comap h) T.mult (T.boundary.map fun D => D.comap h))) ∧
        (((change_support_weight_bound T.ideal T.mult T.boundary).rank =
              (change_support_weight_bound (T.ideal.comap h) T.mult (T.boundary.map fun D => D.comap h)).rank ∧
            (change_support_weight_bound T.ideal T.mult T.boundary).value =
              (change_support_weight_bound (T.ideal.comap h) T.mult (T.boundary.map fun D => D.comap h)).value ∧
            (change_support_weight_bound T.ideal T.mult T.boundary).sortedPositions =
              (change_support_weight_bound (T.ideal.comap h) T.mult
                (T.boundary.map fun D => D.comap h)).sortedPositions) →
          selectedBoundaryCenter (T.ideal.comap h) T.mult (T.boundary.map fun D => D.comap h) =
            (selectedBoundaryCenter T.ideal T.mult T.boundary).comap h) ∧
        ((selectedBoundaryCenter T.ideal T.mult T.boundary).comap h = ⊤ →
          (change_support_weight_bound T.ideal T.mult T.boundary).AuxVar2
              (change_support_weight_bound (T.ideal.comap h) T.mult (T.boundary.map fun D => D.comap h)) ∨
            minBoundaryCardinality (T.ideal.comap h) T.mult (T.boundary.map fun D => D.comap h) = 0))

def sortedPositionsLexReindexing : Prop :=
  ∀ (n n' : ℕ) (f : Fin n → Fin n'), StrictMono f →
    ∀ J J' : Finset (Fin n), J.card = J'.card →
      (List.Lex (· < ·) (sortedPositions J) (sortedPositions J') ↔
        List.Lex (· < ·) (sortedPositions (J.image f)) (sortedPositions (J'.image f)))

end MonomialInvariant

end SchemeGeometry

end
