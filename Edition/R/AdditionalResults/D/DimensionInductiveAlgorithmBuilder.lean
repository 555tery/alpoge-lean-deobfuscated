/- Reading edition
Iterates a builder that extends resolution algorithms from lower dimensional problems,
shows the iterates stabilize on problems of bounded dimension, and propagates validity
certificates through each stage by induction.
-/

import Mathlib
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences

universe u

noncomputable section

namespace SchemeGeometry

structure InductiveBuilder where
  powerSeriesCorrection : ∀ T : ResolutionProblem.{u},
    (∀ S : ResolutionProblem.{u}, S.dim < T.dim → S.Resolution3) → ℕ → T.Resolution3
  nodeData : ∀ T : ResolutionProblem.{u},
    (∀ S : ResolutionProblem.{u}, S.dim ≤ T.dim → S.Resolution3) → T.Resolution3
  nodePositions2 : ∀ T : ResolutionProblem.{u},
    (∀ S : ResolutionProblem.{u}, S.dim ≤ T.dim → ℕ → S.Resolution3) → T.Resolution3

namespace InductiveBuilder

def stepAlgorithm (B : InductiveBuilder.{u}) (L : ResolutionAlgorithm.{u}) (j : ℕ) :
    ResolutionAlgorithm.{u} :=
  fun T => B.powerSeriesCorrection T (fun S _ => L S) j

theorem stepAlgorithm_apply (B : InductiveBuilder.{u}) (L : ResolutionAlgorithm.{u}) (j : ℕ)
    (T : ResolutionProblem.{u}) :
    B.stepAlgorithm L j T = B.powerSeriesCorrection T (fun S _ => L S) j := rfl

def combineAlgorithm (B : InductiveBuilder.{u}) (D : ℕ → ResolutionAlgorithm.{u}) :
    ResolutionAlgorithm.{u} :=
  fun T => B.nodePositions2 T (fun S _ j => D j S)

theorem combineAlgorithm_apply (B : InductiveBuilder.{u}) (D : ℕ → ResolutionAlgorithm.{u})
    (T : ResolutionProblem.{u}) :
    B.combineAlgorithm D T = B.nodePositions2 T (fun S _ j => D j S) := rfl

def refineAlgorithm (B : InductiveBuilder.{u}) (A : ResolutionAlgorithm.{u}) :
    ResolutionAlgorithm.{u} :=
  fun T => B.nodeData T (fun S _ => A S)

theorem refineAlgorithm_apply (B : InductiveBuilder.{u}) (A : ResolutionAlgorithm.{u})
    (T : ResolutionProblem.{u}) :
    B.refineAlgorithm A T = B.nodeData T (fun S _ => A S) := rfl

def exists_power_series_correction (B : InductiveBuilder.{u}) (L : AlgorithmPair.{u}) : AlgorithmPair.{u} where
  nodeData := B.refineAlgorithm (B.combineAlgorithm (fun j => B.stepAlgorithm L.nodeData j))
  nodePositions2 := B.combineAlgorithm (fun j => B.stepAlgorithm L.nodeData j)

@[simp] theorem inductStep_nodePositions (B : InductiveBuilder.{u}) (L : AlgorithmPair.{u}) :
    (B.exists_power_series_correction L).nodePositions2 = B.combineAlgorithm (fun j => B.stepAlgorithm L.nodeData j) := rfl

@[simp] theorem inductStep_nodeData (B : InductiveBuilder.{u}) (L : AlgorithmPair.{u}) :
    (B.exists_power_series_correction L).nodeData =
      B.refineAlgorithm (B.combineAlgorithm (fun j => B.stepAlgorithm L.nodeData j)) := rfl

def iterate5 (B : InductiveBuilder.{u}) : ℕ → AlgorithmPair.{u}
  | 0 => trivialAlgorithmPair.{u}
  | n + 1 => B.exists_power_series_correction (B.iterate5 n)

def iterateSucc (B : InductiveBuilder.{u}) (n : ℕ) : AlgorithmPair.{u} := B.exists_power_series_correction (B.iterate5 n)

@[simp] theorem iterate_zero2 (B : InductiveBuilder.{u}) :
    B.iterate5 0 = trivialAlgorithmPair.{u} := rfl

theorem iterateSucc_eq (B : InductiveBuilder.{u}) (n : ℕ) :
    B.iterateSucc n = B.exists_power_series_correction (B.iterate5 n) := rfl

@[simp] theorem iterate_succ2 (B : InductiveBuilder.{u}) (n : ℕ) :
    B.iterate5 (n + 1) = B.iterateSucc n := rfl

def stageAlgorithm (B : InductiveBuilder.{u}) (n : ℕ) (j : ℕ) : ResolutionAlgorithm.{u} :=
  B.stepAlgorithm (B.iterate5 n).nodeData j

theorem iterateSucc_nodePositions (B : InductiveBuilder.{u}) (n : ℕ) :
    (B.iterateSucc n).nodePositions2 = B.combineAlgorithm (fun j => B.stageAlgorithm n j) := rfl

theorem iterateSucc_nodeData (B : InductiveBuilder.{u}) (n : ℕ) :
    (B.iterateSucc n).nodeData = B.refineAlgorithm (B.iterateSucc n).nodePositions2 := rfl

structure IsValid (B : InductiveBuilder.{u}) : Prop where
  lowerStep2 : ∀ (n : ℕ) (L O : ResolutionAlgorithm.{u}),
    TowerCompatibility (fun d => d < n) L O →
    ∀ j : ℕ, BoundaryPrefixCompatibility (fun d => d ≤ n) j (B.stepAlgorithm L j) L
  lowerStepAux : ∀ (n : ℕ) (L O : ResolutionAlgorithm.{u}),
    TowerCompatibility (fun d => d < n) L O →
    BoundaryIndexShiftCompatibility (fun d => d ≤ n) (fun j => B.stepAlgorithm L j)
  upperStep : ∀ (n : ℕ) (A L : ResolutionAlgorithm.{u}),
    BoundedOrderTowerCompatibility (fun d => d ≤ n) A L →
    TowerCompatibility (fun d => d ≤ n) (B.refineAlgorithm A) A
  chainStep : ∀ (n : ℕ) (D : ℕ → ResolutionAlgorithm.{u}) (L O : ResolutionAlgorithm.{u}),
    TowerCompatibility (fun d => d < n) L O →
    (∀ j : ℕ, BoundaryPrefixCompatibility (fun d => d ≤ n) j (D j) L) →
    BoundaryIndexShiftCompatibility (fun d => d ≤ n) D →
    BoundedOrderTowerCompatibility (fun d => d ≤ n) (B.combineAlgorithm D) L

private theorem inductStep_nodePositions_congr (B : InductiveBuilder.{u}) (L L' : AlgorithmPair.{u})
    (T : ResolutionProblem.{u})
    (h : ∀ S : ResolutionProblem.{u}, S.dim < T.dim → L.nodeData S = L'.nodeData S) :
    (B.exists_power_series_correction L).nodePositions2 T = (B.exists_power_series_correction L').nodePositions2 T := by
  have hFunEq10 : (fun (S : ResolutionProblem.{u}) (_ : S.dim ≤ T.dim) (j : ℕ) =>
        B.stepAlgorithm L.nodeData j S)
      = (fun (S : ResolutionProblem.{u}) (_ : S.dim ≤ T.dim) (j : ℕ) =>
        B.stepAlgorithm L'.nodeData j S) := by
    funext S hS j
    have hinner : (fun (S' : ResolutionProblem.{u}) (_ : S'.dim < S.dim) => L.nodeData S')
        = (fun (S' : ResolutionProblem.{u}) (_ : S'.dim < S.dim) => L'.nodeData S') := by
      funext S' h'
      exact h S' (lt_of_lt_of_le h' hS)
    show B.powerSeriesCorrection S (fun S' _ => L.nodeData S') j
        = B.powerSeriesCorrection S (fun S' _ => L'.nodeData S') j
    exact congrArg (fun f => B.powerSeriesCorrection S f j) hinner
  show B.nodePositions2 T (fun S _ j => B.stepAlgorithm L.nodeData j S)
      = B.nodePositions2 T (fun S _ j => B.stepAlgorithm L'.nodeData j S)
  exact congrArg (B.nodePositions2 T) hFunEq10

private theorem inductStep_nodeData_congr (B : InductiveBuilder.{u}) (L L' : AlgorithmPair.{u})
    (T : ResolutionProblem.{u})
    (h : ∀ S : ResolutionProblem.{u}, S.dim < T.dim → L.nodeData S = L'.nodeData S) :
    (B.exists_power_series_correction L).nodeData T = (B.exists_power_series_correction L').nodeData T := by
  have hFunEq10 : (fun (S : ResolutionProblem.{u}) (_ : S.dim ≤ T.dim) => (B.exists_power_series_correction L).nodePositions2 S)
      = (fun (S : ResolutionProblem.{u}) (_ : S.dim ≤ T.dim) => (B.exists_power_series_correction L').nodePositions2 S) := by
    funext S hS
    exact inductStep_nodePositions_congr B L L' S (fun S' h' => h S' (lt_of_lt_of_le h' hS))
  show B.nodeData T (fun S _ => (B.exists_power_series_correction L).nodePositions2 S)
      = B.nodeData T (fun S _ => (B.exists_power_series_correction L').nodePositions2 S)
  exact congrArg (B.nodeData T) hFunEq10

private theorem iterate_stable_of_dim_lt (B : InductiveBuilder.{u}) :
    ∀ (d : ℕ) (T : ResolutionProblem.{u}), T.dim ≤ d → ∀ m M : ℕ, d < m → m ≤ M →
      (B.iterate5 m).nodeData T = (B.iterate5 M).nodeData T ∧
        (B.iterate5 m).nodePositions2 T = (B.iterate5 M).nodePositions2 T := by
  intro d
  induction d with
  | zero =>
      intro T hT m M hm hmM
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
      have h0 : ∀ S : ResolutionProblem.{u}, S.dim < T.dim →
          (B.iterate5 m').nodeData S = (B.iterate5 M').nodeData S := by
        intro S hS
        exact absurd (lt_of_lt_of_le hS hT) (Nat.not_lt_zero _)
      exact ⟨inductStep_nodeData_congr B (B.iterate5 m') (B.iterate5 M') T h0,
        inductStep_nodePositions_congr B (B.iterate5 m') (B.iterate5 M') T h0⟩
  | succ d ih =>
      intro T hT m M hm hmM
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
      have h0 : ∀ S : ResolutionProblem.{u}, S.dim < T.dim →
          (B.iterate5 m').nodeData S = (B.iterate5 M').nodeData S := by
        intro S hS
        exact (ih S (by omega) m' M' (by omega) (by omega)).1
      exact ⟨inductStep_nodeData_congr B (B.iterate5 m') (B.iterate5 M') T h0,
        inductStep_nodePositions_congr B (B.iterate5 m') (B.iterate5 M') T h0⟩

private theorem iterate_certified (B : InductiveBuilder.{u}) (hB : B.IsValid)
    (n : ℕ) :
    TowerCompatibility (fun d => d < n) (B.iterate5 n).nodeData (B.iterate5 n).nodePositions2 := by
  induction n with
  | zero => exact tower_compatibility_of_no_dimension _ (fun m => Nat.not_lt_zero m) _ _
  | succ n ih =>
      have hValEq : BoundedOrderTowerCompatibility (fun d => d ≤ n) (B.iterateSucc n).nodePositions2
          (B.iterate5 n).nodeData :=
        hB.chainStep n (fun j => B.stepAlgorithm (B.iterate5 n).nodeData j)
          (B.iterate5 n).nodeData (B.iterate5 n).nodePositions2 ih
          (fun j => hB.lowerStep2 n (B.iterate5 n).nodeData (B.iterate5 n).nodePositions2 ih j)
          (hB.lowerStepAux n (B.iterate5 n).nodeData (B.iterate5 n).nodePositions2 ih)
      have hmax : TowerCompatibility (fun d => d ≤ n) (B.iterateSucc n).nodeData
          (B.iterateSucc n).nodePositions2 :=
        hB.upperStep n (B.iterateSucc n).nodePositions2 (B.iterate5 n).nodeData hValEq
      exact hmax.mono (fun d => d < n + 1) (fun m hm => Nat.lt_succ_iff.mp hm)

theorem iterateSucc_positions_certified (B : InductiveBuilder.{u}) (hB : B.IsValid) (n : ℕ) :
    BoundedOrderTowerCompatibility (fun d => d ≤ n) (B.iterateSucc n).nodePositions2 (B.iterate5 n).nodeData :=
  hB.chainStep n (fun j => B.stepAlgorithm (B.iterate5 n).nodeData j)
    (B.iterate5 n).nodeData (B.iterate5 n).nodePositions2
    (iterate_certified B hB n)
    (fun j => hB.lowerStep2 n (B.iterate5 n).nodeData (B.iterate5 n).nodePositions2
      (iterate_certified B hB n) j)
    (hB.lowerStepAux n (B.iterate5 n).nodeData (B.iterate5 n).nodePositions2
      (iterate_certified B hB n))

theorem iterateSucc_data_certified (B : InductiveBuilder.{u}) (hB : B.IsValid) (n : ℕ) :
    TowerCompatibility (fun d => d ≤ n) (B.iterateSucc n).nodeData (B.iterateSucc n).nodePositions2 :=
  hB.upperStep n (B.iterateSucc n).nodePositions2 (B.iterate5 n).nodeData
    (iterateSucc_positions_certified B hB n)

theorem iterateSucc_nodeData_stable (B : InductiveBuilder.{u}) {n N : ℕ} (hnN : n ≤ N)
    (T : ResolutionProblem.{u}) (hT : T.dim ≤ n) :
    (B.iterateSucc N).nodeData T = (B.iterateSucc n).nodeData T :=
  (iterate_stable_of_dim_lt B n T hT (n + 1) (N + 1) (Nat.lt_succ_self n)
    (Nat.succ_le_succ hnN)).1.symm

theorem iterateSucc_nodeData_eq_at_dim (B : InductiveBuilder.{u}) (T : ResolutionProblem.{u}) {N : ℕ}
    (hT : T.dim ≤ N) :
    (B.iterateSucc N).nodeData T = (B.iterateSucc T.dim).nodeData T :=
  iterateSucc_nodeData_stable B hT T le_rfl

theorem iterateSucc_nodePositions_stable (B : InductiveBuilder.{u}) {n N : ℕ} (hnN : n ≤ N)
    (T : ResolutionProblem.{u}) (hT : T.dim ≤ n) :
    (B.iterateSucc N).nodePositions2 T = (B.iterateSucc n).nodePositions2 T :=
  (iterate_stable_of_dim_lt B n T hT (n + 1) (N + 1) (Nat.lt_succ_self n)
    (Nat.succ_le_succ hnN)).2.symm

theorem iterateSucc_nodePositions_eq_at_dim (B : InductiveBuilder.{u}) (T : ResolutionProblem.{u}) {N : ℕ}
    (hT : T.dim ≤ N) :
    (B.iterateSucc N).nodePositions2 T = (B.iterateSucc T.dim).nodePositions2 T :=
  iterateSucc_nodePositions_stable B hT T le_rfl

end InductiveBuilder

end SchemeGeometry
