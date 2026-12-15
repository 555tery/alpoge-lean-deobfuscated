/- Reading edition
Combines power estimates for weighted submodules to control powers of successive null
spaces and describes how lattice operations act on satisfying polynomial submodules.
-/

import P.ExplicitBounds.S.StageScaleGrowthAndMarginBounds
import P.ExplicitBounds.S.SubmodulePowerMembership
import P.CoordinateModels.R.ReindexingAndWeightFiltrations

section

noncomputable section
namespace ArithBounds.PrimeDefectBounds
open scoped NNReal BigOperators
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial
open AuxiliaryTheory.CoordinateModels (LatticeExpression dimensionGain)

section Degree
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {L : Type} {dep : L → ℕ} {ω : L → ℝ} {x y : ℝ}
  {S S' S'' Z : Submodule K (CoordPolynomial K dep)}
theorem weightAtMost_mono3 (h : x ≤ y) : weightAtMost p dep K ω x ≤ weightAtMost p dep K ω y :=
  fun _ hQ => mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 hQ a ha).trans h

theorem mul_weightAtMost_le : weightAtMost p dep K ω x * weightAtMost p dep K ω y ≤ weightAtMost p dep K ω (x + y) :=
  Submodule.mul_le.2 fun _ h _ h' => mul_mem_weightAtMost h h'

theorem pow_le_weightAtMost (h : S ≤ weightAtMost p dep K ω x) (b : ℕ) : S ^ b ≤ weightAtMost p dep K ω (b * x) := by
  induction b with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    simpa using pow_mem_weight_le (Q := 0) (γ := x) (p := p) (ω := ω) (Submodule.zero_mem _) 0
  | succ b ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact (mul_le_mul' ih h).trans mul_weightAtMost_le

theorem pow_le_weightAtLeast (h : S ≤ weightAtLeast p dep K ω x) (b : ℕ) : S ^ b ≤ weightAtLeast p dep K ω (b * x) := by
  induction b with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    simpa using pow_mem_weight_ge (Q := 0) (γ := x) (p := p) (ω := ω) (Submodule.zero_mem _) 0
  | succ b ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact (mul_le_mul' ih h).trans (Submodule.mul_le.2 fun _ h _ h' => mul_mem_weight_ge h h')

theorem mul_weightAtMost_pow_mul_pow_le (e f : ℕ) : (S * weightAtMost p dep K ω x) ^ e * weightAtMost p dep K ω y ^ f ≤
    S ^ e * weightAtMost p dep K ω (e * x + f * y) := by
  rw [mul_pow, mul_assoc]
  exact mul_le_mul' le_rfl
    ((mul_le_mul' (pow_le_weightAtMost le_rfl e) (pow_le_weightAtMost le_rfl f)).trans mul_weightAtMost_le)

theorem sup_three_mul_pow_le {E b c : ℕ} (h : S ≤ weightAtMost p dep K ω y) (h' : S' ≤ weightAtMost p dep K ω y)
    (h'' : S'' ≤ weightAtMost p dep K ω y)
    (z₁ : S ^ E * weightAtMost p dep K ω (E * x + (b + c : ℕ) * (y + x)) ≤ Z)
    (z₂ : S' ^ b * weightAtMost p dep K ω (b * x + (E + c : ℕ) * (y + x)) ≤ Z)
    (z₃ : S'' ^ c * weightAtMost p dep K ω (c * x + (E + b : ℕ) * (y + x)) ≤ Z) :
    ((S ⊔ S' ⊔ S'') * weightAtMost p dep K ω x) ^ (E + b + c) ≤ Z := by
  have w : ∀ {T : Submodule K (CoordPolynomial K dep)}, T ≤ weightAtMost p dep K ω y →
      T * weightAtMost p dep K ω x ≤ weightAtMost p dep K ω (y + x) :=
    fun hT => (mul_le_mul' hT le_rfl).trans mul_weightAtMost_le
  rw [Submodule.sup_mul, Submodule.sup_mul]
  refine (sup_pow_add_le (sup_le (w h) (w h')) (w h'') _ _).trans
    (sup_le ?_ ((mul_weightAtMost_pow_mul_pow_le _ _).trans z₃))
  refine (mul_le_mul' (sup_pow_add_le (w h) (w h') _ _) le_rfl).trans ?_
  rw [Submodule.sup_mul, mul_assoc, mul_assoc, ← pow_add, ← pow_add]
  exact sup_le ((mul_weightAtMost_pow_mul_pow_le _ _).trans z₁) ((mul_weightAtMost_pow_mul_pow_le _ _).trans z₂)

end Degree
section InitialColumn2
variable {ι κ φ : Type} {p : ℕ} [Fact p.Prime] {n k : ℕ}
  {r : CoordinateFamily p κ (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : ι => n)} {τ : ι → ℝ} {γ : ℕ → ℝ}
  {U : ℕ → φ → CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : ι => n}
theorem null_succ_eq_sup_stage (j : ℕ) :
    ArithmeticCore.null p _ n k r τ γ U (j + 1) = ArithmeticCore.null p _ n k r τ γ U j ⊔
    nullStage p n k r τ γ U j :=
  rfl

theorem nullStage_le_weightAtMost (j : ℕ) : nullStage p n k r τ γ U j ≤ weightAtMost p _ _ 1 k :=
  inf_le_left.trans inf_le_left

theorem null_le_weightAtMost (j : ℕ) : ArithmeticCore.null p _ n k r τ γ U j ≤ weightAtMost p _ _ 1 k := by
  induction j with
  | zero => exact bot_le
  | succ j ih => exact (null_succ_eq_sup_stage j).le.trans (sup_le ih (nullStage_le_weightAtMost j))

theorem null_pow_mul_le_of_stage_bounds (m : ℕ → ℕ)
    {Z : Submodule (PrimeCoordinates.PrimeFieldClosure p) (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ :
        ι => n)} (i : ℕ) (y : ℝ)
    (h : ∀ j < i, nullStage p n k r τ γ U j ^ m j *
      weightAtMost p _ _ 1 ((1 + ∑ a ∈ Finset.range i, m a : ℕ) * (k : ℝ) + y) ≤ Z) :
    ArithmeticCore.null p _ n k r τ γ U i ^ (1 + ∑ a ∈ Finset.range i, m a) * weightAtMost p _ _ 1 y ≤ Z := by
  induction i generalizing y with
  | zero =>
    rw [Finset.sum_range_zero, add_zero, pow_one]
    exact (Submodule.bot_mul _).le.trans bot_le
  | succ i ih =>
    rw [Finset.sum_range_succ, ← add_assoc] at h ⊢
    rw [null_succ_eq_sup_stage]
    refine (mul_le_mul' (sup_pow_add_le (null_le_weightAtMost i) (nullStage_le_weightAtMost i) _ _) le_rfl).trans ?_
    rw [Submodule.sup_mul, mul_assoc, mul_assoc]
    have hk : ∀ (e : ℕ) (z : ℝ), weightAtMost p (fun _ : ι => n) (PrimeCoordinates.PrimeFieldClosure p) 1 k ^ e *
        weightAtMost p _ _ 1 z ≤ weightAtMost p _ _ 1 (e * k + z) :=
      fun e z => (mul_le_mul' (pow_le_weightAtMost le_rfl e) le_rfl).trans mul_weightAtMost_le
    refine sup_le ((mul_le_mul' le_rfl (hk _ _)).trans (ih _ fun j hj => ?_)) ?_
    · refine (mul_le_mul' le_rfl (weightAtMost_mono3 (le_of_eq ?_))).trans (h j (by omega))
      push_cast
      ring
    · refine (mul_le_mul' le_rfl ((hk _ _).trans (weightAtMost_mono3 ?_))).trans (h i (by omega))
      have : (0 : ℝ) ≤ m i * k := by positivity
      push_cast
      linarith

end InitialColumn2
section CMFieldProperties2
variable {L V : Type} [DecidableEq L] (p : ℕ) [Fact p.Prime] (dep : L → ℕ) (N : ℝ)
    (y : V → L → ℤ)
def satisfyingPolynomials (w : LatticeExpression (ArithmeticCore.Constraint L V)) :
    Submodule (PrimeCoordinates.PrimeFieldClosure p) (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) dep) :=
  (ArithmeticCore.ConstantTuple2.expressionSubmodule p dep N y w).map (truncatedSpace p dep
      (PrimeCoordinates.PrimeFieldClosure p) N).subtype

variable {p dep N y}
theorem mem_satisfyingPolynomials_iff {w : LatticeExpression (ArithmeticCore.Constraint L V)} {Q :
    CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) dep} : Q ∈
    satisfyingPolynomials p dep N y w ↔
    ∃ h : Q ∈ truncatedSpace p dep (PrimeCoordinates.PrimeFieldClosure p) N, (⟨Q, h⟩ : truncatedSpace p dep
        (PrimeCoordinates.PrimeFieldClosure p) N) ∈
        ArithmeticCore.ConstantTuple2.expressionSubmodule p dep N y w :=
  ⟨fun ⟨x, hx, e⟩ => e ▸ ⟨x.2, hx⟩, fun ⟨h, hx⟩ => ⟨⟨Q, h⟩, hx, rfl⟩⟩

theorem satisfyingPolynomials_inf (w w' : LatticeExpression (ArithmeticCore.Constraint L V)) : satisfyingPolynomials p dep N y (w ⊓ w') =
    satisfyingPolynomials p dep N y w ⊔ satisfyingPolynomials p dep N y w' :=
  Submodule.map_sup _ _ _

theorem mem_satisfyingPolynomials_join {w : LatticeExpression (ArithmeticCore.Constraint L V)} {l :
    List (LatticeExpression (ArithmeticCore.Constraint L V))}
    {Q : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) dep}
    (h : Q ∈ satisfyingPolynomials p dep N y w) (hl : ∀ x ∈ l, Q ∈ satisfyingPolynomials p dep N y x) : Q ∈
        satisfyingPolynomials p dep N y (.joinExpressions w l) := by
  induction l with
  | nil => exact h
  | cons x l ih =>
    obtain ⟨h₁, h₂⟩ := mem_satisfyingPolynomials_iff.1 (hl x List.mem_cons_self)
    obtain ⟨_, h₃⟩ := mem_satisfyingPolynomials_iff.1 (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))
    exact mem_satisfyingPolynomials_iff.2 ⟨h₁, h₂, h₃⟩

end CMFieldProperties2
end ArithBounds.PrimeDefectBounds
