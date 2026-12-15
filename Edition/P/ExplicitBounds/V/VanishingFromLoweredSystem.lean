/- Reading edition
Proves monotonicity of the null ideal family, existence of congruence lifts modulo prime
powers, and deduces the original vanishing property from vanishing for the lowered system
at congruent integer points.
-/

import P.ExplicitBounds.L.LoweredParameterBounds
import P.ExplicitBounds.C.CoordinateHeightEstimates
import P.ExplicitBounds.L.LoweredSystemValidity
import P.ExplicitBounds.S.StageMembershipLifting
import P.ExplicitBounds.T.TorusRescalingEvaluation

open scoped NNReal BigOperators
noncomputable section
namespace ArithBounds.WeightedHomogenization
open AuxiliaryTheory ArithmeticCore ArithmeticCore.E AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

private theorem null_monotone {ι κ φ : Type} {n p : ℕ} [Fact p.Prime] {K : Type} [Field K] {k : ℕ}
    {r : CoordinateFamily p κ (CoordPolynomial K fun _ : ι => n)} {τ : ι → ℝ} {γ : ℕ → ℝ} {U : ℕ → φ → CoordPolynomial K fun _ : ι => n} :
    Monotone (null p K n k r τ γ U) :=
  monotone_nat_of_le_succ fun _ => le_sup_left

private theorem exists_congr_lift {α : Type} {q p n : ℕ} (hp : p.Prime) (hpq : ¬ (p : ℤ) ∣ q)
    (y : α → ℤ) (e : α → ℕ) : ∃ w : α → ℤ, scaledCongruence q ((p : ℤ) ^ n) y e w := by
  have hc : IsCoprime (q : ℤ) p := (Nat.isCoprime_iff_coprime.2
    ((Nat.Prime.coprime_iff_not_dvd hp).2 fun h => hpq (by exact_mod_cast h))).symm
  choose a b hab using fun l => (hc.pow : IsCoprime ((q : ℤ) ^ e l) ((p : ℤ) ^ n))
  refine ⟨fun l => a l * y l, fun l => Int.modEq_iff_dvd.2 ⟨y l * b l, ?_⟩⟩
  linear_combination (-(y l)) * hab l

variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

theorem vanishing_of_lowered (hι : Fintype.card ι ≤ k) (hκ : Fintype.card κ ≤ k)
    (hφ : Fintype.card φ ≤ k) (hn : 0 < n) (hnk : n ≤ k) (hs : s ≤ k) {degreeBound7 : ℕ} {J : ℝ}
    {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ} {u : ℕ → φ → MvPolynomial ι ℤ} {g : ℕ → φ → ℕ}
    {τ : ι → ℝ} {γ : ℕ → ℝ} {q : ℕ} (hIndexJ : 0 < J) (hC : ConstantTuple2.arithmeticHypotheses s k degreeBound7 J z ρ u g τ γ)
    (p : ℕ) [Fact p.Prime] (hpq : ¬ (p : ℤ) ∣ q)
    (hSolution2 : ∀ z', scaledCongruence q ((p : ℤ) ^ n) (numeratorValue n k q J z u)
        (exponentValue n k q J τ z u) z' →
      ConstantTuple2.wittVanishingCondition n s (sizeBound k) p z' (loweredSystem n k τ ρ u)
        (fun j f => X (factorVar s j f)) g (targetExponent n k τ u) (shiftedGamma k γ)) :
    ConstantTuple2.wittVanishingCondition n s k p z ρ u g τ γ := by
  obtain ⟨z', hz'⟩ := exists_congr_lift (n := n) Fact.out hpq (numeratorValue n k q J z u)
    (exponentValue n k q J τ z u)
  suffices ∀ j ≤ s, ∀ P ∈ null p (PrimeCoordinates.PrimeFieldClosure p) n k (relationFamily p n ρ) τ γ
      (liftPowers p n u g) j, ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι =>
          n) (integerWittPoint p (PrimeCoordinates.PrimeFieldClosure p) z) P = 0
    from this s le_rfl
  intro j
  induction j with
  | zero => rintro - P hP; rw [(Submodule.mem_bot _).1 hP, map_zero]
  | succ j ih =>
    intro hj P hP
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hP
    rw [map_add, ih (by omega) a ha, zero_add]
    obtain ⟨hle, hAuxBound⟩ := stage_member_lifts hn hι hκ hφ hnk hs hIndexJ hC p
      (by omega) hb
    exact lifted_vanishing_transfer k hn J z u τ hpq _ hle hz'
      (hSolution2 z' hz' _ (null_monotone (by omega : j + 1 ≤ s) hAuxBound))

end ArithBounds.WeightedHomogenization
