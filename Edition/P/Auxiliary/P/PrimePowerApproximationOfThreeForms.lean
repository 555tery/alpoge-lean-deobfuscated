/- Reading edition
Transfers joint box laws and prime power approximations to two integer processes and their
sum, then controls the corresponding reduced filtration representatives.
-/

module

public import P.Auxiliary.G.GrowthBoundsForFiltrationReduction
public import P.Auxiliary.P.PrimePowerShiftGramInequality
public import P.Auxiliary.T.TaggedCombinationConstruction

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm
open MetricCone

theorem exists_odd_nat_near (x : ℝ) : ∃ q : ℕ, Odd q ∧ (0 < x → 3 ≤ q ∧ x ≤ q ∧ (q : ℝ) ≤ x + 3) := by
  refine ⟨2 * ⌈x / 2⌉₊ + 1, odd_two_mul_add_one _, fun hx => ?_⟩
  have h₀ : 1 ≤ ⌈x / 2⌉₊ := Nat.one_le_ceil_iff.2 (by linarith)
  have h₁ := Nat.le_ceil (x / 2)
  have h₂ := Nat.ceil_lt_add_one (by linarith : 0 ≤ x / 2)
  refine ⟨by omega, ?_, ?_⟩ <;> push_cast <;> linarith

theorem exists_injective_variable_code (q : ℕ) (I : Finset CoordSlot) : ∃ l₁ l₂, l₁ ≠ l₂ ∧
    Disjoint I (coordinatePairSupport q l₁ l₂) := by
  refine ⟨I.sup Prod.snd + 1, I.sup Prod.snd + 2, by omega, Finset.disjoint_left.2 fun m hm h => ?_⟩
  have le : m.2 ≤ I.sup Prod.snd := Finset.le_sup (f := Prod.snd) hm
  rcases Finset.mem_insert.1 h with e | e
  · have : m.2 = I.sup Prod.snd + 1 := congrArg Prod.snd e
    omega
  · have : m.2 = I.sup Prod.snd + 2 := congrArg Prod.snd (Finset.mem_singleton.1 e)
    omega

namespace GrowthScale
variable {R : GrowthScale}
theorem eventually_log_q_le_log_J_mul {q : ℕ → ℕ} (h : ∀ᶠ i in (R.U : Filter ℕ), (q i : ℝ) ≤ R.J i * (2 * R.P₀ i) ^ R.n + 3) :
    ∀ᶠ i in (R.U : Filter ℕ), Real.log (q i) ≤ (11 * R.n + 2) * Real.log (R.J i) := by
  filter_upwards [h, tendsto_scale_atTop.eventually_ge_atTop 4] with i h hMeetDist
  have hOneLeJ : 1 ≤ R.J i := by linarith
  have P : (2 * R.P₀ i : ℝ) ≤ R.J i ^ 11 := by
    have h₁ : (R.P₀ i : ℝ) < R.J i ^ 10 + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith [mul_pow_le_pow_of_lt hMeetDist hOneLeJ (by norm_num : 10 < 11), one_le_pow₀ (n := 10) hOneLeJ]
  have le : (q i : ℝ) ≤ R.J i ^ (11 * R.n + 2) := by
    have h₁ : R.J i * (2 * R.P₀ i) ^ R.n ≤ R.J i ^ (11 * R.n + 1) := by
      rw [pow_succ', pow_mul]; gcongr
    linarith [mul_pow_le_pow_of_lt hMeetDist hOneLeJ (by norm_num : 11 * R.n + 1 < 11 * R.n + 2), one_le_pow₀ (n := 11 * R.n + 1) hOneLeJ]
  rcases Nat.eq_zero_or_pos (q i) with e | pos
  · rw [e, Nat.cast_zero, Real.log_zero]
    exact mul_nonneg (by positivity) (Real.log_nonneg hOneLeJ)
  · simpa using Real.log_le_log (by exact_mod_cast pos) le

theorem PrimePowerApproximation.exists_injective_variable_code {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ →
    IntegerProcess} {E} (h : R.PrimePowerApproximation Z E) :
    ∃ I : ℕ → Finset CoordSlot, ∀ᶠ p in R.indexedPrimeFilter, DependsOn (fun ω α => E p α ω) (I p.1 : Set CoordSlot) := by
  obtain ⟨I, hI⟩ := (h.1.mono fun p hp => hp.1).choice
  refine ⟨fun i => ((R.joinShiftedUnit i).subtype Nat.Prime : Finset Nat.Primes).biUnion fun P => I (i, P), ?_⟩
  filter_upwards [hI, tendsto_comap.eventually R.eventually_mem_primeWindow] with p hp hw
  refine hp.mono fun m hm => ?_
  exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨p.2, Finset.mem_subtype.2 hw, hm⟩)

variable {Z : Fin 2 → IntegerProcess} {z : Fin 2 → ℕ → ℝ}
theorem JointBoxLaw.sum_law_of_log_width_gap (hDataZ : R.JointBoxLaw Z z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) : R.BoxLaw (Z 0 + Z 1) (z 0) := by
  have below : R.ImportedBelow (Z 1) fun i => 1 * Real.exp (z 0 i) / R.J i := by
    refine IsBigO.trans (IsBigO.of_bound 1 ?_) (hDataZ.coordinate2 1).le_ack_five_factorial_add
    filter_upwards [hz, tendsto_scale_atTop.eventually_ge_atTop 1] with i hz hOneLeJ
    have le : Real.exp (z 1 i) ≤ 1 * Real.exp (z 0 i) / R.J i := by
      rw [one_mul, ← Real.exp_log (by linarith : 0 < R.J i), ← Real.exp_sub]
      exact Real.exp_le_exp.2 (by linarith [Real.log_nonneg hOneLeJ])
    rw [Real.norm_of_nonneg measureReal_nonneg, Real.norm_of_nonneg measureReal_nonneg, one_mul (pairConsistencyIndicator.real _)]
    exact measureReal_mono (fun ω hω => le.trans_lt hω) (measure_ne_top pairConsistencyIndicator _)
  exact (box_update_add_small_shift hDataZ 0 (fun _ w => w 1) (fun _ _ _ h => h 1 (by simp)) ⟨1, below⟩).1.coordinate2 0

def forms2 (Z : Fin 2 → IntegerProcess) : Fin 3 → IntegerProcess := ![Z 0, Z 0 + Z 1, Z 1]
theorem JointBoxLaw.exists_boxLaw_forms (hDataZ : R.JointBoxLaw Z z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) (v : Fin 3) :
    ∃ y, R.BoxLaw (forms2 Z v) y := by
  fin_cases v
  exacts [⟨_, hDataZ.coordinate2 0⟩, ⟨_, hDataZ.sum_law_of_log_width_gap hz⟩, ⟨_, hDataZ.coordinate2 1⟩]
theorem PrimePowerApproximation.forms2 {E} (h : R.PrimePowerApproximation Z E) (v : Fin 3) :
    R.PrimePowerApproximation (fun _ : Unit => forms2 Z v) fun p _ => ![E p 0, E p 0 + E p 1, E p 1] v := by
  let e (α : Fin 2) : Unit ↪ Fin 2 := ⟨fun _ => α, fun _ _ _ => rfl⟩
  fin_cases v
  · exact h.comp (e 0)
  · have := (h.shearMatrix (α := 0) (γ := 1) (by decide) (β := fun _ => 1) (χ := fun _ => 1) (exponential_bound_const 1)
      (.of_forall fun _ => one_ne_zero)).comp (e 0)
    have he : ∀ u, e 0 u = 0 := fun _ => rfl
    convert this using 2 <;> ext <;> simp [he, GrowthScale.forms2]
  · exact h.comp (e 1)
end GrowthScale

namespace FinitePlace2
variable {R : GrowthScale} (S : FinitePlace2 R) {Z : Fin 2 → IntegerProcess} {z : Fin 2 → ℕ → ℝ}
def processSumTriple (Z : Fin 2 → IntegerProcess) (v : Fin 3) : S.X := S.K (fun _ : Unit => GrowthScale.forms2 Z v) fun p => top R.n 1 p.2
theorem controlledApprox_form_reduction (hDataZ : R.JointBoxLaw Z z) (hz : ∀ᶠ i in (R.U : Filter ℕ),
    z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) {E}
    (hE : R.PrimePowerApproximation Z E) (v : Fin 3) :
    S.ControlledApprox (fun p => S.A.restrictValue p.2 (S.rep (S.processSumTriple Z v) p.1)) fun p => zetaSumTriple (S.ζ p) (E p) v :=
  (reduction_rep_of_representative (S.rep_spec2 _)).controlled_approx_of_same_point (S.combination_integralChange
      (fun _ => hDataZ.exists_boxLaw_forms hz v) (hE.forms2 v) _)
end FinitePlace2

end AuxiliaryTheory.EffectiveMixedShimuraModelForm
