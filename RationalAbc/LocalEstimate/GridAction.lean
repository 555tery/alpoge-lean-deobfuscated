import RationalAbc.LocalEstimate.CoefficientPolynomial

/-!
# Shifts of the finite grid

Each coordinate operator consists of a unit step and terms moving to
higher levels in the same slot. These two kinds of shifts have the same
dual weight. The sum of the grid indices also increases by at least one.
-/

open MvPolynomial
open RationalAbcReading.Auxiliary RationalAbcReading.WeightedPoint
open RationalAbcReading.Certificates renaming PrimeFieldClosure → ResidueField
open RationalAbcReading.WeightedCount.Support
open scoped NNReal

noncomputable section

namespace RationalAbcReading.LocalEstimate

-- Project 11 · P.M32817 · lines 17–21 · adapted
-- Project 11 · P.M31216 · lines 67–78 · adapted
-- Record the laws on the operators themselves. The proof of the shift
-- and unit properties does not require the additional commutation law.
structure GridAction (p : ℕ) [Fact p.Prime] {ι : Type} [DecidableEq ι] (dep : ι → ℕ)
    {W : Type} [AddCommGroup W] [Module (ResidueField p) W]
    (A : Subalgebra (ResidueField p) (Module.End (ResidueField p) W))
    extends ProjectionData p dep A where
  idem : ∀ t, grid t * grid t = grid t
  orthogonal : ∀ t u, t ≠ u → grid t * grid u = 0
  total : grid.sum (fun _ f => f) = 1
  step : WittCoordIdx dep → A
  rest : WittCoordIdx dep → WittMultiIndex dep →₀ A
  generator : ∀ β, action (X β) = step β + (rest β).sum fun _ f => f
  shift : ∀ β t, step β * grid t = grid (t + Pi.single β 1) * step β
  remainder_shift : ∀ β s t, rest β s * grid t = grid (t + s) * rest β s
  higher_level : ∀ β, ∀ s ∈ (rest β).support,
    (∀ β' ∈ s.support, β'.1.1 = β.1.1 ∧ β.1.2 < β'.1.2) ∧
      dualWeight p 1 s = 1 / (p : ℝ) ^ β.1.2

section Weights
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

-- Project 11 · P.M59360 · lines 16–22
omit [Fact p.Prime] [DecidableEq ι] in
theorem real_weight_eq_sum (w : WittCoordIdx dep → ℝ) (s : WittMultiIndex dep) : Finsupp.weight w s = ∑ β, s β * w β := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem dualWeight_add (ω : ι → ℝ) (s s' : WittMultiIndex dep) : dualWeight p ω (s + s') = dualWeight p ω s + dualWeight p ω s' := map_add _ _ _

-- Project 11 · P.M59360 · lines 27–30
omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem dualWeight_single (ω : ι → ℝ) (β : WittCoordIdx dep) (e : ℕ) :
    dualWeight p ω (Finsupp.single β e) = e * (ω β.1.1 / (p : ℝ) ^ β.1.2) := by
  simp [dualWeight, Finsupp.weight_single]

end Weights

-- Project 11 · P.M76083 · lines 10–57
section Degrees
variable {p : ℕ} {ι : Type} [Fintype ι] {dep : ι → ℕ}

private theorem gridWeight_add (ω : ι → ℝ) (t s : WittCoordIdx dep → ℕ) :
    gridWeight p ω (t + s) = gridWeight p ω t + gridWeight p ω s := by
  simp only [gridWeight, gridCoordinateWeight, Pi.add_apply, Nat.cast_add, add_div, mul_add,
    Finset.sum_add_distrib]

private theorem gridWeight_finsupp (ω : ι → ℝ) (s : WittMultiIndex dep) :
    gridWeight p ω s = dualWeight p ω s := by
  rw [dualWeight, real_weight_eq_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [gridCoordinateWeight]
  ring

variable (p) in
def MonomialShift (a : WittMultiIndex dep) (t u : WittCoordIdx dep → ℕ) : Prop :=
  (∀ ω : ι → ℝ, gridWeight p ω u = gridWeight p ω t + dualWeight p ω a) ∧
    ∑ β, t β + ∑ β, a β ≤ ∑ β, u β

theorem monomialShift_add {a b : WittMultiIndex dep} {t e u : WittCoordIdx dep → ℕ} (hb : MonomialShift p b t e)
    (ha : MonomialShift p a e u) : MonomialShift p (a + b) t u := by
  refine ⟨fun ω => ?_, ?_⟩
  · rw [ha.1, hb.1, dualWeight_add]
    ring
  · have hsum : ∑ β, (a + b) β = ∑ β, a β + ∑ β, b β := by
      simp only [Finsupp.add_apply, Finset.sum_add_distrib]
    have := hb.2
    have := ha.2
    omega

theorem monomialShift_self (t : WittCoordIdx dep → ℕ) (s : WittMultiIndex dep) : MonomialShift p s t (t + s) := by
  refine ⟨fun ω => by rw [gridWeight_add, gridWeight_finsupp], ?_⟩
  simp only [Pi.add_apply, Finset.sum_add_distrib, le_refl]

end Degrees

theorem remainder_dualWeight {p : ℕ} {ι : Type} {dep : ι → ℕ} {β : WittCoordIdx dep} {s : WittMultiIndex dep}
    (hs : (∀ β' ∈ s.support, β'.1.1 = β.1.1 ∧ β.1.2 < β'.1.2) ∧ dualWeight p 1 s = 1 / (p : ℝ) ^ β.1.2)
    (ω : ι → ℝ) : dualWeight p ω s = dualWeight p ω (Finsupp.single β 1) := by
  have key : dualWeight p ω s = ω β.1.1 * dualWeight p 1 s := by
    rw [dualWeight, dualWeight, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun β' hβ' => ?_
    rw [(hs.1 β' hβ').1, Pi.one_apply, nsmul_eq_mul, nsmul_eq_mul]
    ring
  rw [key, hs.2, dualWeight_single]
  ring

end RationalAbcReading.LocalEstimate
