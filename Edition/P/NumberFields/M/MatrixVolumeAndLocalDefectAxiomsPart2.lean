/- Reading edition
Defines matrix volume using degrees and a correction term, then specifies compatibility
laws and bounds for volumes, local lifts, and map defects.
-/

import P.NumberFields.M.MatrixAndSectionDegreeEstimatesPart2

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.Lengths.ClosureAxioms
open AuxiliaryTheory NumberField ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates

def mapDegreeDefect2 (A : LocalExpansionData) {ι κ : Type} [Fintype ι] [Fintype κ] (S : A.M.Sub ι) (t : Matrix κ ι ℤ) : ℝ :=
  A.dg.deg S - A.dg.deg (S ⊓ SubmoduleModel.Sub.comap2 (intMatrixCast A.F t) (⊥ : A.M.Sub κ)) - A.dg.deg (S.map (intMatrixCast A.F t)) +
    A.B.tau2 t S

def frobeniusLiftCompat : Prop :=
  ∀ (A : LocalExpansionData) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι),
    A.B.placeImage ℓ (⊤ : A.M.Sub ι) = (A.bracket2 ℓ).T.o.pow ι ∧ A.B.placeImage ℓ (⊥ : A.M.Sub ι) = ⊥ ∧
    A.B.placeImage ℓ (S ⊓ SubmoduleModel.Sub.comap2 (intMatrixCast A.F t) (⊥ : A.M.Sub κ)) = A.B.placeImage ℓ S ⊓ SubmoduleModel.Sub.comap2 t ⊥ ∧
    (A.B.placeImage ℓ S).map t ≤ A.B.placeImage ℓ (S.map (intMatrixCast A.F t))

def LocalDefectMul : Prop :=
  ∀ (A : LocalExpansionData) (ℓ : Nat.Primes) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (s : Matrix μ κ ℤ)
    (t : Matrix κ ι ℤ) (S : A.M.Sub ι),
    A.B.localMapDefect ℓ (s * t) S + A.B.localMapDefect ℓ t (S ⊓ SubmoduleModel.Sub.comap2 (intMatrixCast A.F (s * t)) (⊥ : A.M.Sub μ)) =
      A.B.localMapDefect ℓ s (S.map (intMatrixCast A.F t)) + A.B.localMapDefect ℓ t S

def LocalDefectSmul : Prop :=
  ∀ (A : LocalExpansionData) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (q : ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι),
    q ≠ 0 → A.B.localMapDefect ℓ (q • t) S =
      A.B.localMapDefect ℓ t S + ENNReal.ofReal (padicValInt ℓ q * FiniteRankModel.size2 (S.map (intMatrixCast A.F t)))

def LocalDefectSplit : Prop :=
  ∀ (A : LocalExpansionData) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] (t : Matrix κ ι ℤ)
    (s : Matrix ι κ ℤ) (S : A.M.Sub ι), s * t = 1 → A.B.localMapDefect ℓ t S = 0

def LocalDefectCongr : Prop :=
  ∀ (A : LocalExpansionData) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (t t' : Matrix κ ι ℤ) (S : A.M.Sub ι),
    S ≤ SubmoduleModel.Sub.comap2 (intMatrixCast A.F t - intMatrixCast A.F t') (⊥ : A.M.Sub κ) → A.B.localMapDefect ℓ t S = A.B.localMapDefect ℓ t' S

def DegBotTopZero : Prop :=
  ∀ (A : LocalExpansionData) {ι : Type} [Fintype ι], A.dg.deg (⊥ : A.M.Sub ι) = 0 ∧ A.dg.deg (⊤ : A.M.Sub ι) = 0

def VolumeMul : Prop :=
  ∀ (A : LocalExpansionData) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ)
    (S : A.M.Sub ι), A.B.toEquivariantModel.Generated S →
    mapDegreeDefect2 A S (s * t) + mapDegreeDefect2 A (S ⊓ SubmoduleModel.Sub.comap2 (intMatrixCast A.F (s * t)) (⊥ : A.M.Sub μ)) t =
      mapDegreeDefect2 A S t + mapDegreeDefect2 A (S.map (intMatrixCast A.F t)) s

def VolumeBoundOfLeftInv : Prop :=
  ∀ (A : LocalExpansionData) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] (g : Matrix κ ι ℤ) (s : Matrix ι κ ℤ) (c : ℤ)
    (q : ℕ) (S : A.M.Sub ι), A.B.toEquivariantModel.Generated S → c ≠ 0 → s * g = c • 1 → (∀ k i, (g k i).natAbs ≤ q) →
    mapDegreeDefect2 A S g ≤ FiniteRankModel.size2 S * Real.log q + logRowSupport g

def VolumeProjBound : Prop :=
  ∀ (A : LocalExpansionData) {ι κ : Type} [Fintype ι] [Fintype κ] (X : A.M.Sub (ι ⊕ κ)), A.B.toEquivariantModel.Generated X →
    mapDegreeDefect2 A X (projLeft ι κ) ≤ Fintype.card (ι ⊕ κ) * Real.log 2

def VolumeSmulIncl : Prop :=
  ∀ (A : LocalExpansionData) {ι κ : Type} [Fintype ι] [Fintype κ] (K : A.M.Sub ι) (q : ℤ), A.B.toEquivariantModel.Generated K → q ≠ 0 →
    mapDegreeDefect2 A K (q • inclRight κ ι) = FiniteRankModel.size2 K * Real.log |(q : ℝ)|

def VolumeCongr : Prop :=
  ∀ (A : LocalExpansionData) {ι κ : Type} [Fintype ι] [Fintype κ] (t t' : Matrix κ ι ℤ) (S : A.M.Sub ι),
    S ≤ SubmoduleModel.Sub.comap2 (intMatrixCast A.F t - intMatrixCast A.F t') (⊥ : A.M.Sub κ) → mapDegreeDefect2 A S t = mapDegreeDefect2 A S t'

end ArithmeticCore.NumberFields.BoxEstimates.Lengths.ClosureAxioms
