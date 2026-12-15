/- Reading edition
Iterates a disjoint copy construction, tracks representation errors and weight growth by
induction, and bounds the centered norm at each permitted depth.
-/

import P.NumberFields.P.ProofStepStatementRegistry
import P.NumberFields.A.AdmissibleValueContextInequalities

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone NumberField HeightElimination
open ArithmeticCore.E (IntegerObservable JointLawApproximation)

namespace DisjointCopySystem

structure admissibleDefect (A : LocalExpansionData) (n : ℕ) where
  V : Type
  R : Type
  fintypeV : Fintype V
  decEqV : DecidableEq V
  fintypeR : Fintype R
  decEqR : DecidableEq R
  Z : V → IntegerObservable
  z : V → ℝ
  w : R → V → A.CoordPolynomial
  a : R × Fin n → ℝ≥0
  y : A.M.F
  e : ℝ
  c : ℕ

attribute [local instance] admissibleDefect.fintypeV admissibleDefect.decEqV admissibleDefect.fintypeR admissibleDefect.decEqR

variable {A : LocalExpansionData} {n : ℕ}

def IsDoublingWitness (K : ValueContext A n) (s : admissibleDefect A n) (p : finiteRenamingGroup × (s.V → IntegerObservable)) : Prop :=
  JointLawApproximation (Sum.elim s.Z p.2) (Sum.elim s.z s.z) 0 ∧
    K.WittRepresentable (Sum.elim s.Z p.2) (blockDiagWeights s.w s.w) (sumWeightVector s.a s.a) (s.y ⊞₂ p.1 • s.y)
      (2 * s.e + 1) 100 (2 * s.c + 1) ∧
    hRelation3 K.S (sumWeightVector s.a s.a) 0 = √2 * hRelation3 K.S s.a 0

open Classical in
def representativeOrZero (K : ValueContext A n) (s : admissibleDefect A n) : finiteRenamingGroup × (s.V → IntegerObservable) :=
  if h : ∃ p, IsDoublingWitness K s p then h.choose else (1, s.Z)

theorem chosen_doubling_witness_spec {K : ValueContext A n} {s : admissibleDefect A n} (h : ∃ p, IsDoublingWitness K s p) :
    IsDoublingWitness K s (representativeOrZero K s) := by
  unfold representativeOrZero
  split
  · next h' => exact h'.choose_spec
  · contradiction

def next (K : ValueContext A n) (s : admissibleDefect A n) : admissibleDefect A n where
  V := s.V ⊕ s.V
  R := s.R ⊕ s.R
  fintypeV := inferInstance
  decEqV := inferInstance
  fintypeR := inferInstance
  decEqR := inferInstance
  Z := Sum.elim s.Z (representativeOrZero K s).2
  z := Sum.elim s.z s.z
  w := blockDiagWeights s.w s.w
  a := sumWeightVector s.a s.a
  y := s.y ⊞₂ (representativeOrZero K s).1 • s.y
  e := 2 * s.e + 1
  c := 2 * s.c + 1

def scaledGermValuation (K : ValueContext A n) (s₀ : admissibleDefect A n) : ℕ → admissibleDefect A n
  | 0 => s₀
  | l + 1 => next K (scaledGermValuation K s₀ l)

structure DoublingInvariant (K : ValueContext A n) (N : ℕ) (g : ℝ) (l : ℕ) (s : admissibleDefect A n) : Prop where
  hCoordFamily : JointLawApproximation s.Z s.z 0
  size : ∀ α, K.hXAux ≤ s.z α
  card : Fintype.card s.V ≤ 2 ^ l * N
  rep : K.WittRepresentable s.Z s.w s.a s.y s.e 100 s.c
  err : s.e + 1 = 2 ^ l * (K.invLogPow 60 + 1)
  left_independent_input_proof : s.c + 1 = 2 ^ (l + 1)
  gram : hRelation3 K.S s.a 0 = √2 ^ l * g

theorem two_pow_succ_le_four_mul_pow {K : ValueContext A n} (hK : K.Admissible6) {l : ℕ} (hl : l ≤ K.j₀) :
    2 ^ (l + 1) ≤ 4 * K.Q ^ 42 := by
  have h₁ : 2 ^ l ≤ 2 ^ K.j₀ := Nat.pow_le_pow_right (by norm_num) hl
  rw [pow_succ]
  linarith [hK.depth.2.1]

theorem doubling_invariant_next {K : ValueContext A n} (hK : K.Admissible6) (hD : DisjointScaleTransfer) {N : ℕ} {g : ℝ} {l : ℕ}
    {s : admissibleDefect A n} (hl : l < K.j₀) (I : DoublingInvariant K N g l s) :
    DoublingInvariant K N g (l + 1) (next K s) := by
  have hc : 2 * s.c ≤ K.Q ^ 60 := by
    have h₁ : 2 ^ (l + 1 + 1) ≤ 4 * K.Q ^ 42 := two_pow_succ_le_four_mul_pow hK hl
    have h₂ := hK.hundred_mul_pow_le_pow_nat (i := 42) (j := 60) (by norm_num)
    have h₃ : 2 ^ (l + 1 + 1) = 2 * 2 ^ (l + 1) := by rw [pow_succ, mul_comm]
    linarith [I.left_independent_input_proof]
  obtain ⟨g', Z', hMemZ5, hrep, hZSpec⟩ := hD K hK s.Z s.z s.w s.a s.y s.e 100 s.c I.hCoordFamily I.rep hc
  obtain ⟨h₁, h₂, h₃⟩ := chosen_doubling_witness_spec ⟨(g', Z'), hMemZ5, hrep, hZSpec⟩
  refine ⟨h₁, ?_, ?_, h₂, ?_, ?_, ?_⟩
  · rintro (α | α) <;> exact I.size α
  · change Fintype.card (s.V ⊕ s.V) ≤ 2 ^ (l + 1) * N
    rw [Fintype.card_sum, pow_succ]
    linarith [I.card]
  · change 2 * s.e + 1 + 1 = 2 ^ (l + 1) * (K.invLogPow 60 + 1)
    rw [pow_succ]
    linear_combination 2 * I.err
  · change 2 * s.c + 1 + 1 = 2 ^ (l + 1 + 1)
    rw [pow_succ 2 (l + 1)]
    linarith [I.left_independent_input_proof]
  · change hRelation3 K.S (sumWeightVector s.a s.a) 0 = √2 ^ (l + 1) * g
    rw [h₃, I.gram, pow_succ]
    ring

theorem doubling_invariant_iterate {K : ValueContext A n} (hK : K.Admissible6) (hD : DisjointScaleTransfer) {N : ℕ} {g : ℝ} {s₀ : admissibleDefect A n}
    (h₀ : DoublingInvariant K N g 0 s₀) : ∀ l ≤ K.j₀, DoublingInvariant K N g l (scaledGermValuation K s₀ l)
  | 0, _ => h₀
  | l + 1, hl => doubling_invariant_next hK hD hl (doubling_invariant_iterate hK hD h₀ l (Nat.le_of_succ_le hl))

theorem scaled_bounds_and_centered_norm_le {K : ValueContext A n} (hK : K.Admissible6) (hM : UniversalFiltrationBounds) (hB : ProfileRenaming) (hR : representationMetricEstimates)
    {N : ℕ} (hN : N ≤ K.Q ^ 15 * 2 ^ K.r) {g : ℝ} {l : ℕ} {s : admissibleDefect A n} (hl : l ≤ K.j₀)
    (I : DoublingInvariant K N g l s) :
    K.HasScaledBounds (K.Q ^ 43) s.y ∧ norm2 s.y.center2 ≤ √2 ^ l * g + 2 ^ l * (2 * K.invLogPow 60) := by
  have h₄ := two_pow_succ_le_four_mul_pow hK hl
  have hMomentLow := hK.hundred_mul_pow_le_pow_nat (i := 42) (j := 43) (by norm_num)
  have hMomentMid := hK.hundred_mul_pow_le_pow_nat (i := 42) (j := 59) (by norm_num)
  have hMomentHigh := hK.hundred_mul_pow_le_pow_nat (i := 57) (j := 60) (by norm_num)
  have hIProp := I.left_independent_input_proof
  refine ⟨(hM K hK).mono s.c _ s.y I.rep.1 (by linarith), ?_⟩
  have hcard : Fintype.card s.V ≤ K.Q ^ 60 * 2 ^ K.r := by
    have h₁ : 2 ^ l ≤ 2 ^ K.j₀ := Nat.pow_le_pow_right (by norm_num) hl
    calc Fintype.card s.V ≤ 2 ^ l * N := I.card
      _ ≤ 2 ^ K.j₀ * (K.Q ^ 15 * 2 ^ K.r) := Nat.mul_le_mul h₁ hN
      _ ≤ 2 * K.Q ^ 42 * (K.Q ^ 15 * 2 ^ K.r) := Nat.mul_le_mul_right _ hK.depth.2.1
      _ = 2 * K.Q ^ 57 * 2 ^ K.r := by ring
      _ ≤ K.Q ^ 60 * 2 ^ K.r := Nat.mul_le_mul_right _ (by linarith [Nat.zero_le (K.Q ^ 57)])
  have hBCard := ((hB K hK).1 s.Z s.z 10 I.hCoordFamily I.size hcard (by norm_num)).1
  have hRSelf := (hR K hK s.Z s.w s.a s.a s.y s.y s.e s.e 100 100 s.c s.c hBCard I.rep I.rep
    (by norm_num) (by norm_num) (by linarith)).2.2.1
  have hKBound := hK.one_le_invLogPow (i := 60) le_rfl
  have h2 : (0 : ℝ) ≤ 2 ^ l := by positivity
  have hmul := mul_le_mul_of_nonneg_left hKBound h2
  have hErr := I.err
  rw [I.gram] at hRSelf
  linarith [(abs_sub_le_iff.1 hRSelf).1]

end DisjointCopySystem

open DisjointCopySystem in
theorem disjoint_copy_system_of_inputs : DisjointSupportSwaps := by
  intro hM _ hB hR hD A n K hK 𝒜 σ _ _ _ _ Z z w a y hMemZ5 hsize hcard hrep
  let s₀ : admissibleDefect A n := ⟨𝒜, σ, inferInstance, inferInstance, inferInstance, inferInstance,
    Z, z, w, a, y, K.invLogPow 60, 1⟩
  have h₀ : DoublingInvariant K (K.Q ^ 15 * 2 ^ K.r) (hRelation3 K.S a 0) 0 s₀ :=
    ⟨hMemZ5, hsize, by simpa using hcard, hrep, by simp [s₀], by simp [s₀], by simp [s₀]⟩
  refine ⟨fun l => (scaledGermValuation K s₀ l).y, fun l => (representativeOrZero K (scaledGermValuation K s₀ l)).1, rfl, fun _ => rfl, ?_⟩
  intro l hl
  exact scaled_bounds_and_centered_norm_le hK hM hB hR le_rfl hl (doubling_invariant_iterate hK hD h₀ l hl)

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
