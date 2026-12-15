/- Reading edition
Defines polarization and period lattice bounds, extends level data from eight indices to
four copies, and converts a logarithmic estimate into an explicit integer bound.
-/

import P.ExplicitBounds.T.ThetaProductsAndLevelActionTransfer
import P.Periods.F.FourfoldBlockDiagonalMatrices
import P.Periods.L.LocalCoincidenceOfProjectiveImages

section

open ArithBounds.IsArithmeticSubgroup ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Matrix

variable {κ : Type} [Fintype κ] [DecidableEq κ] {j : Matrix κ κ ℝ} {E e : Matrix κ κ ℤ}
    {N t k g : ℕ}

def endomorphismRing (j : Matrix κ κ ℝ) : Subring (Matrix κ κ ℤ) :=
  (Subring.centralizer {j}).comap (Int.castRingHom ℝ).mapMatrix

structure IsPrincipalPolarization (j : Matrix κ κ ℝ) (E : Matrix κ κ ℤ) : Prop where
  square : j * j = -1
  alternating : Eᵀ = -E
  positive : (jᵀ * E.map ((↑) : ℤ → ℝ)).PosDef
  detIsUnit : IsUnit E.det

noncomputable def rosatiTrace (E T : Matrix κ κ ℤ) : ℤ := (T * (E⁻¹ * Tᵀ * E)).trace

def FinitelyManyPolarizations (j : Matrix κ κ ℝ) (N : ℕ) : Prop :=
  ∀ F : Fin (N + 1) → Matrix κ κ ℤ, (∀ i, IsPrincipalPolarization j (F i)) →
  ∃ a b, a ≠ b ∧ ∃ U ∈ endomorphismRing j, Uᵀ * F a * U = F b

def GeneratedBySmallTrace (j : Matrix κ κ ℝ) (E : Matrix κ κ ℤ) (t : ℕ) : Prop :=
  ∀ T ∈ endomorphismRing j, ∃ n : ℕ, n ≠ 0 ∧
  n • T ∈ AddSubgroup.closure {S | S ∈ endomorphismRing j ∧ rosatiTrace E S ≤ t}

def HasBoundedSplitting (j : Matrix κ κ ℝ) (e : Matrix κ κ ℤ) (k : ℕ) : Prop :=
  ∃ G : Matrix κ κ ℤ, Gᵀ = -G ∧ G * e = G ∧
  (jᵀ * G.map ((↑) : ℤ → ℝ)).PosSemidef ∧ ∀ (x : κ → ℝ) (y : κ → ℤ), G.map (↑) *ᵥ x = (↑) ∘ y →
    ∃ z : κ → ℤ, k • e.map (↑) *ᵥ x = (↑) ∘ z

def IdempotentSplittingBound : Prop :=
  ∃ H : ℕ → ℕ, Computable H ∧ ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (j : Matrix κ κ ℝ) E t,
  Fintype.card κ ≤ t → IsPrincipalPolarization j E → GeneratedBySmallTrace j E t → ∀ e ∈ endomorphismRing j, e * e = e →
    HasBoundedSplitting j e (H t).factorial

abbrev periodMatrix (Ω : Matrix (Fin g) (Fin g) ℂ) : Matrix (Fin g) (Fin g ⊕ Fin g) ℂ :=
  fromCols Ω 1

def IsComplexStructure (P : Matrix (Fin g) κ ℂ) (j : Matrix κ κ ℝ) : Prop :=
  P * j.map ((↑) : ℝ → ℂ) = Complex.I • P ∧ Function.Bijective fun x : κ → ℝ => P *ᵥ fun i =>
    (x i : ℂ)

def IsIsogenousToPeriodLattice (Λ : AddSubgroup (Fin g → ℂ)) (k : ℕ) : Prop :=
  ∃ Ω N : Matrix (Fin g) (Fin g) ℂ, IsPeriodMatrix Ω ∧
  N.det ≠ 0 ∧ (∀ z, N *ᵥ z ∈ Λ → z ∈ periodLattice3 Ω) ∧ ∀ z ∈ periodLattice3 Ω, k • N *ᵥ z ∈ Λ

def IsPeriodLatticeRetract2 {h : ℕ} (Λ : AddSubgroup (Fin g → ℂ)) (Ω : Matrix (Fin h) (Fin h) ℂ) : Prop :=
  IsPeriodMatrix Ω ∧
  ∃ (N : Matrix (Fin h) (Fin g) ℂ) (Q : Matrix (Fin g) (Fin h) ℂ), Q * N = 1 ∧
    (∀ z ∈ periodLattice3 Ω, Q *ᵥ z ∈ Λ) ∧ ∀ z, z ∈ Λ ↔ N *ᵥ z ∈ periodLattice3 Ω

end Reduction24

end

section

open ArithBounds ArithBounds.AbelianVariety2 ArithBounds.IsArithmeticSubgroup ArithBounds.Embedding6 ArithBounds.CoordinateBoundParameters ArithBounds.TorsionTower
namespace Reduction24

open Matrix Module NumberField

theorem exists_fourfold_level_extension {K M : AlgebraicIntermediateField} [NumberField K] [NumberField M] {A : AbelianVariety4 K}
    {e ε g l h}
    {X : AlgebraicThetaModel M e ε (Fin g)} {π : RationalCoordinatePair (Fin g) →+ AlgebraicPoints2 A}
      {W : Matrix (Fin h) (Fin h) ℂ} {φ : Fin 8 → _}
    (z : Abelian2.IsCompatiblePeriodFamily X π W φ l) :
      ∃ ψ : Fin 4 × Fin 8 → _, Abelian2.IsCompatiblePeriodFamily X π (fourfoldBlockDiagonal W) ψ l ∧ ∀ γ,
      Abelian2.HasLevelEightActionLift ε π φ γ → Abelian2.HasLevelEightActionLift ε π ψ γ := by
  let q := fourBlockIndexEquiv h
  have rr : ∀ a, reindexRatPair q.symm (reindexRatPair q a) = a := reindex_rat_pair_symm q.symm
  have l₁ : IsPeriodCompatible (fourfoldBlockDiagonal W) (blockDiagonal' fun _ : Fin 4 =>
    W) (reindexRatPair q.symm) := by
    simpa [fourfoldBlockDiagonal, q] using Abelian2.period_linear_reindex q.symm (fourfoldBlockDiagonal W)
  have mem : ∀ a ∈ integerLattice2 _, ∀ k,
    rationalBlockProjection k (reindexRatPair q.symm a) ∈ integerLattice2 _ :=
    fun a o => mem_lattice_iff_blocks.1 (reindex_rat_pair_mem_lattice q.symm o)
  refine ⟨fun x => φ x.2 ∘ₗ rationalBlockProjection x.1 ∘ₗ reindexRatPair q.symm,
    ⟨z.exists_model_with_given_periods, siegel_reindex2 q (siegel_block_diagonal fun _ => z.sg),
    ⟨fun x => period_compatible_comp2
    (period_compatible_comp2 l₁ (period_compatible_block_projection x.1)) (z.iso.lin x.2), fun a b => ?_,
      z.iso.3, fun x a o => z.iso.4 _ _ (mem a o _)⟩,
    fun x => ?_, fun a o => ?_, fun a o x => z.up _ (mem a o _) _⟩, fun γ ⟨f, c, c0, k⟩ =>
      ⟨f, c, c0, fun N U d u => ?_⟩⟩
  · rw [Fintype.sum_prod_type, ← symplectic_reindex_rat_pair q.symm a b,
      symplectic_eq_sum_blocks]
    exact Finset.sum_congr rfl fun k _ => z.iso.2 _ _
  · choose a ha using fun k => z.hSurj28 fun i => x (k, i)
    exact ⟨reindexRatPair q (assembleRationalBlocks a), fun y =>
      (congrArg (fun b => φ y.2 (rationalBlockProjection y.1 b)) (rr _)).trans (ha y.1 y.2)⟩
  · simpa only [reindex_rat_pair_symm] using reindex_rat_pair_mem_lattice q
      (mem_lattice_iff_blocks.2 fun k =>
      z.low (rationalBlockProjection k (reindexRatPair q.symm a)) fun i => o (k, i))
  obtain ⟨U', u₁, secondVolume⟩ := k N U d u
  refine ⟨reindexRatPair q ∘ₗ blockDiagonalMap (fun _ => U') ∘ₗ reindexRatPair q.symm, fun x a => ?_,
    fun a o => ?_⟩
  · simp only [LinearMap.comp_apply, rr, block_projection_diagonal_map, u₁]
  · have := reindex_rat_pair_mem_lattice q ((mem_lattice_iff_blocks (a := blockDiagonalMap (fun _ =>
      U') (reindexRatPair q.symm a) - reindexRatPair q.symm a)).2 fun k => by
      rw [map_sub, block_projection_diagonal_map]
      exact secondVolume _ (by simpa only [map_nsmul] using mem _ o k))
    rwa [map_sub, reindex_rat_pair_symm] at this

theorem natAbs_le_three_pow_of_log_bound {a b : ℤ} {d n τ : ℕ} {s : ℝ} (h : d ≤ n ∧
    a.natAbs ≤ n) (hs : s ≤ d * n.factorial)
    (k : Real.log |(b : ℝ)| ≤ τ * (s + Real.log |(a : ℝ)| + 1)) :
      b.natAbs ≤ 3 ^ (τ * (n * n.factorial + n + 1)) := by
  have d₁ : Real.log |(a : ℝ)| ≤ n := (Real.log_le_self (abs_nonneg _)).trans (by
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast h.2)
  have d₂ : (d : ℝ) ≤ n := Nat.cast_le.2 h.1
  have := Real.le_exp_of_log_le (k.trans (show _ ≤ ((τ * (n * n.factorial + n + 1) : ℕ) : ℝ) by
    push_cast
    gcongr
    exact hs.trans (by gcongr)))
  rw [← Real.exp_one_pow, ← Int.cast_abs, ← Nat.cast_natAbs] at this
  exact_mod_cast this.trans (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le _)

end Reduction24

end
