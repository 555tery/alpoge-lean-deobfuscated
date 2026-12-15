/- Reading edition
Constructs integer sequences on a growth scale, verifies depth and coprimality conditions,
and transfers valued lattice rule inequalities to approximations with explicit error
bounds.
-/

import P.Arithmetic.D.DimensionComparisonAndRuleTransfer
import P.Auxiliary.P.PrimeWindowFilterAndProductPacking
import P.Auxiliary.L.LocalLawsAndBoxCouplings

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.B
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm ArithmeticCore.G
open AuxiliaryTheory.CoordinateModels (LatticeExpression ExponentVector InfiniteDepthScaling)

theorem abs_sub_list_sum_le_length_mul {α : Type} (l : List α) (F G : α → ℝ) (e : ℝ) (h : ∀ x ∈ l, |F x - G x| ≤ e) :
    |(l.map F).sum - (l.map G).sum| ≤ l.length * e := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h1 := h a List.mem_cons_self
    have h2 := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    have e1 : (List.map F (a :: l)).sum - (List.map G (a :: l)).sum =
        (F a - G a) + ((l.map F).sum - (l.map G).sum) := by
      simp only [List.map_cons, List.sum_cons]; ring
    rw [e1, List.length_cons]
    push_cast
    calc _ ≤ |F a - G a| + |(l.map F).sum - (l.map G).sum| := abs_add_le _ _
      _ ≤ e + l.length * e := add_le_add h1 h2
      _ = (l.length + 1) * e := by ring

theorem abs_list_sum_le_length_mul {α : Type} (l : List α) (F : α → ℝ) (e : ℝ) (h : ∀ x ∈ l, |F x| ≤ e) :
    |(l.map F).sum| ≤ l.length * e := by
  have := abs_sub_list_sum_le_length_mul l F (fun _ => 0) e fun x hx => by rw [sub_zero]; exact h x hx
  have e0 : (l.map fun _ => (0 : ℝ)).sum = 0 := by simp
  rwa [e0, sub_zero] at this

theorem list_sum_map_div {α : Type} (l : List α) (F : α → ℝ) (c : ℝ) :
    (l.map fun f => F f / c).sum = (l.map F).sum / c := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, add_div]

theorem abs_mul_le_of_bounds {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) : |x * y| ≤ X * Y := by
  rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

theorem abs_mul_three_le_of_bounds {x y z X Y Z : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) (hz : |z| ≤ Z) : |x * y * z| ≤ X * Y * Z :=
  abs_mul_le_of_bounds (abs_mul_le_of_bounds hx hy) hz

theorem abs_sub_div_le_of_scaled_error {L D ℓ δ : ℝ} (hℓ : 0 < ℓ) (h : |L - ℓ * D| ≤ δ * ℓ) : |D - L / ℓ| ≤ δ := by
  have e : D - L / ℓ = (ℓ * D - L) / ℓ := by rw [sub_div, mul_div_cancel_left₀ _ hℓ.ne']
  rw [e, abs_div, abs_of_pos hℓ, div_le_iff₀ hℓ, abs_sub_comm]
  exact h

theorem div_weighted_sum_inequality {α : Type} (l : List α) (c productCompat LT : α → ℝ) (A Transfer4 ℓ : ℝ) (hℓ : 0 < ℓ)
    (h : A * Transfer4 ≤ (l.map fun f => c f * (productCompat f + LT f)).sum) :
    A * (Transfer4 / ℓ) ≤ (l.map fun f => c f * (productCompat f / ℓ + LT f / ℓ)).sum := by
  have e : (l.map fun f => c f * (productCompat f / ℓ + LT f / ℓ)) = l.map fun f => c f * (productCompat f + LT f) / ℓ :=
    List.map_congr_left fun f _ => by ring
  rw [e, list_sum_map_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right h hℓ.le

theorem nat_le_list_sum_of_mem {α : Type} (l : List α) (F : α → ℕ) (a : α) (h : a ∈ l) : F a ≤ (l.map F).sum := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih h; omega

theorem weighted_rule_perturbation_bound {α : Type} (l : List α) (a a' g primalApprox dualApprox truncatedPrimal TruncatedDual : α → ℝ) (γ kernelApprox2 kernelValue k ε η : ℝ)
    (hg : ∀ f ∈ l, 0 ≤ g f ∧ g f ≤ k) (ha : ∀ f ∈ l, 0 ≤ a f ∧ a f ≤ 2) (ha' : ∀ f ∈ l, |a' f - a f| ≤ ε)
    (hP : ∀ f ∈ l, |truncatedPrimal f - primalApprox f| ≤ η) (hT : ∀ f ∈ l, |TruncatedDual f - dualApprox f| ≤ η)
    (hP1 : ∀ f ∈ l, |truncatedPrimal f| ≤ 1) (hDualBound2 : ∀ f ∈ l, |TruncatedDual f| ≤ 1) (hK1 : |kernelValue| ≤ 1) (hK : |kernelValue - kernelApprox2| ≤ η)
    (hγ : 0 ≤ γ ∧ γ ≤ k) (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (h : ((l.map fun f => a f * g f).sum - γ) * kernelApprox2 ≤ (l.map fun f => a f * g f * (primalApprox f + dualApprox f)).sum) :
    ((l.map fun f => a' f * g f).sum - γ) * kernelValue ≤ (l.map fun f => a' f * g f * (truncatedPrimal f + TruncatedDual f)).sum +
      ((l.length : ℝ) * (ε * k) + ((l.length : ℝ) * (2 * k) + k) * η +
        (l.length : ℝ) * (ε * k * 2 + 2 * k * (η + η))) := by
  have hk : 0 ≤ k := hγ.1.trans hγ.2
  have e1 : |(l.map fun f => a' f * g f).sum - (l.map fun f => a f * g f).sum| ≤ l.length * (ε * k) :=
    abs_sub_list_sum_le_length_mul l _ _ _ fun f hf => by
      rw [← sub_mul, abs_mul, abs_of_nonneg (hg f hf).1]
      exact mul_le_mul (ha' f hf) (hg f hf).2 (hg f hf).1 hε
  have e2 : |(l.map fun f => a f * g f).sum| ≤ l.length * (2 * k) :=
    abs_list_sum_le_length_mul l _ _ fun f hf => by
      rw [abs_of_nonneg (mul_nonneg (ha f hf).1 (hg f hf).1)]
      exact mul_le_mul (ha f hf).2 (hg f hf).2 (hg f hf).1 (by norm_num)
  have hSumDiff := abs_sub_list_sum_le_length_mul l (fun f => a' f * g f * (truncatedPrimal f + TruncatedDual f)) (fun f => a f * g f * (primalApprox f + dualApprox f))
    (ε * k * 2 + 2 * k * (η + η)) fun f hf => by
      have hDiffEq : a' f * g f * (truncatedPrimal f + TruncatedDual f) - a f * g f * (primalApprox f + dualApprox f) =
          (a' f - a f) * g f * (truncatedPrimal f + TruncatedDual f) + a f * g f * ((truncatedPrimal f - primalApprox f) + (TruncatedDual f - dualApprox f)) := by ring
      have hg' : |g f| ≤ k := by rw [abs_of_nonneg (hg f hf).1]; exact (hg f hf).2
      have hAbsLeTwo : |a f| ≤ 2 := by rw [abs_of_nonneg (ha f hf).1]; exact (ha f hf).2
      have hs : |truncatedPrimal f + TruncatedDual f| ≤ 2 := (abs_add_le _ _).trans (by linarith [hP1 f hf, hDualBound2 f hf])
      have hd : |(truncatedPrimal f - primalApprox f) + (TruncatedDual f - dualApprox f)| ≤ η + η := (abs_add_le _ _).trans (add_le_add (hP f hf) (hT f hf))
      rw [hDiffEq]
      exact (abs_add_le _ _).trans (add_le_add (abs_mul_three_le_of_bounds (ha' f hf) hg' hs) (abs_mul_three_le_of_bounds hAbsLeTwo hg' hd))
  have embed_inl_inl : |((l.map fun f => a' f * g f).sum - (l.map fun f => a f * g f).sum) * kernelValue| ≤ l.length * (ε * k) * 1 :=
    abs_mul_le_of_bounds e1 hK1
  have hSumApprox : |(l.map fun f => a f * g f).sum - γ| ≤ l.length * (2 * k) + k := by
    rw [abs_le] at e2 ⊢; constructor <;> linarith [hγ.1, hγ.2]
  have embed_inl_inr := abs_mul_le_of_bounds hSumApprox hK
  have hDiffEq4 : ((l.map fun f => a' f * g f).sum - γ) * kernelValue - ((l.map fun f => a f * g f).sum - γ) * kernelApprox2 =
      ((l.map fun f => a' f * g f).sum - (l.map fun f => a f * g f).sum) * kernelValue +
        ((l.map fun f => a f * g f).sum - γ) * (kernelValue - kernelApprox2) := by ring
  rw [abs_le] at embed_inl_inl embed_inl_inr hSumDiff
  nlinarith [embed_inl_inl.1, embed_inl_inl.2, embed_inl_inr.1, embed_inl_inr.2, hSumDiff.1, hSumDiff.2]

def growthScaleOfTendsto (J : ℕ → ℝ) (hIndexJ : Tendsto J atTop atTop) (n : ℕ) : GrowthScale :=
  ⟨hyperfilter ℕ, by rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite, J, hIndexJ, n⟩

def coordinateSequences {V ι : Type} (y : ℕ → V → ι → ℤ) : V → ι → IntegerSequence := fun v l i => y i v l

theorem tendsto_budget_and_bounds {R : GrowthScale} {z : ℕ → ℝ} {b c : ℝ}
    (h : ∀ᶠ i in (R.U : Filter ℕ), b * R.J i ≤ z i ∧ z i ≤ c * R.J i) (hb : 0 ≤ b) :
    Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 (R.budget z)) ∧ b ≤ R.budget z ∧ R.budget z ≤ c := by
  have hb' : ∀ᶠ i in (R.U : Filter ℕ), b ≤ z i / R.J i ∧ z i / R.J i ≤ c := by
    filter_upwards [h, (GrowthScale.tendsto_scale_atTop (R := R)).eventually_gt_atTop 0] with i hi hIndexJ
    exact ⟨(le_div_iff₀ hIndexJ).2 hi.1, (div_le_iff₀ hIndexJ).2 hi.2⟩
  have ht : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 (R.budget z)) :=
    GrowthScale.tendsto_ultralimit_of_bounded (C := c) (hb'.mono fun i hi => (abs_of_nonneg (hb.trans hi.1)).trans_le hi.2)
  exact ⟨ht, ge_of_tendsto ht (hb'.mono fun _ hi => hi.1), le_of_tendsto ht (hb'.mono fun _ hi => hi.2)⟩

theorem budget_zero_of_index_mul_le {R : GrowthScale} {z : ℕ → ℝ} (h0 : ∀ i, 0 ≤ z i) (h : ∀ i : ℕ, (i : ℝ) * z i ≤ R.J i)
    (hIndexJ : ∀ i : ℕ, (i : ℝ) ≤ R.J i) : R.budget z = 0 := by
  unfold GrowthScale.budget
  refine GrowthScale.ultralimit_eq_of_tendsto ?_
  have hEventuallyOne : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ i := (eventually_ge_atTop 1).filter_mono R.hU
  refine squeeze_zero' ?_ ?_ (tendsto_one_div_atTop_nhds_zero_nat.mono_left R.hU)
  · filter_upwards [hEventuallyOne] with i hi
    exact div_nonneg (h0 i) ((Nat.cast_nonneg i).trans (hIndexJ i))
  · filter_upwards [hEventuallyOne] with i hi
    have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
    have hJ' : 0 < R.J i := lt_of_lt_of_le (by linarith) (hIndexJ i)
    rw [div_le_div_iff₀ hJ' (by linarith)]
    linarith [h i]

theorem abs_cast_le_exp_integer_log_height (x : ℤ) : |(x : ℝ)| ≤ Real.exp (integerLogHeight x) := by
  rw [integerLogHeight, Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]; exact le_max_right _ _

theorem growth_bound_of_log_height_le {R : GrowthScale} (u : IntegerSequence) (C : ℝ) (h : ∀ i, integerLogHeight (u i) ≤ C * R.J i) : R.ExpBounded u :=
  ⟨C, Eventually.of_forall fun i => by
    have := (abs_cast_le_exp_integer_log_height (u i)).trans (Real.exp_le_exp.2 (h i))
    simpa [Int.cast_abs] using this⟩

theorem log_to_nat_eq_log_height_of_pos {x : ℤ} (hx : 0 < x) : Real.log ((x.toNat : ℕ) : ℝ) = integerLogHeight x := by
  have h1 : ((x.toNat : ℕ) : ℝ) = (x : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hx.le
  have hDistConeLe : (1 : ℤ) ≤ x := by omega
  have h2 : (1 : ℝ) ≤ x := by exact_mod_cast hDistConeLe
  rw [h1, integerLogHeight, abs_of_pos (by linarith), max_eq_right h2]

theorem abs_relative_dimension_gain_le_one {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ)
    (y : V → ι → ℤ) (x x' : LatticeExpression (Constraint ι V)) : |relativeDimensionGain p dep N y x x'| ≤ 1 := by
  unfold relativeDimensionGain
  generalize x.eval (constraintSpace p dep N y) = A
  generalize x'.eval (constraintSpace p dep N y) = B
  have h1 : Module.finrank (PrimeCoordinates.PrimeFieldClosure p) B ≤ Module.finrank (PrimeCoordinates.PrimeFieldClosure p) ↥(A ⊔ B) :=
    Submodule.finrank_mono le_sup_right
  have h2 := Submodule.finrank_le (A ⊔ B)
  have hDistConeLe := (Nat.cast_le (α := ℝ)).2 h1
  have h2' := (Nat.cast_le (α := ℝ)).2 h2
  have h0 := Nat.cast_nonneg (α := ℝ) (Module.finrank (PrimeCoordinates.PrimeFieldClosure p) B)
  rw [abs_le, CoordinateModels.dimensionGain]
  constructor
  · exact le_trans (by norm_num) (div_nonneg (by linarith) (Nat.cast_nonneg _))
  · exact div_le_one_of_le₀ (by linarith) (Nat.cast_nonneg _)

theorem eventually_forall_mem_list {α β : Type} {F : Filter β} (l : List α) {P : α → β → Prop}
    (h : ∀ a ∈ l, ∀ᶠ x in F, P a x) : ∀ᶠ x in F, ∀ a ∈ l, P a x := by
  induction l with
  | nil => exact Eventually.of_forall fun _ a ha => by simp at ha
  | cons b l ih =>
    filter_upwards [h b List.mem_cons_self, ih fun a ha => h a (List.mem_cons_of_mem _ ha)] with x hb hl
    intro a ha
    rcases List.mem_cons.1 ha with rfl | ha
    exacts [hb, hl a ha]

theorem pairwise_forall_of_forall_pairwise {α β : Type} {l : List α} {P : β → α → α → Prop} (h : ∀ b, l.Pairwise (P b)) :
    l.Pairwise (fun x x' => ∀ b, P b x x') := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a l ih =>
    exact List.pairwise_cons.2 ⟨fun x hx b => (List.pairwise_cons.1 (h b)).1 x hx,
      ih fun b => (List.pairwise_cons.1 (h b)).2⟩

def input_bound_double_exp (T : RuleSystem) : List (LatticeExpression (Constraint T.ι T.V) × LatticeExpression (Constraint T.ι T.V)) :=
  T.rules.flatMap fun r => (r.S, r.K T.o) :: r.pl.flatMap fun f => [(r.S, f.P), (r.S, .atom (.t r.z {f.ϖ} r.θ))]

theorem rule_target_mem_pairs {T : RuleSystem} {r : Rule2 T.ι T.V} (hr : r ∈ T.rules) : (r.S, r.K T.o) ∈ input_bound_double_exp T :=
  List.mem_flatMap.2 ⟨r, hr, List.mem_cons_self⟩
theorem piece_expression_mem_pairs {T : RuleSystem} {r : Rule2 T.ι T.V} (hr : r ∈ T.rules) {f : RulePiece T.ι T.V} (hf : f ∈ r.pl) :
    (r.S, f.P) ∈ input_bound_double_exp T :=
  List.mem_flatMap.2 ⟨r, hr, List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨f, hf, List.mem_cons_self⟩)⟩
theorem piece_constraint_mem_pairs {T : RuleSystem} {r : Rule2 T.ι T.V} (hr : r ∈ T.rules) {f : RulePiece T.ι T.V} (hf : f ∈ r.pl) :
    (r.S, LatticeExpression.atom (Constraint.t r.z {f.ϖ} r.θ)) ∈ input_bound_double_exp T :=
  List.mem_flatMap.2 ⟨r, hr, List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨f, hf,
    List.mem_cons_of_mem _ (List.mem_singleton_self _)⟩)⟩

theorem rule_bounds_of_well_formed {T : RuleSystem} (hT : T.WellFormed) {r : Rule2 T.ι T.V} (hr : r ∈ T.rules) :
    (0 ≤ r.γ ∧ r.γ ≤ T.k) ∧ ∀ f ∈ r.pl, f.P.everyAtom (Constraint.withinBounds T.k) ∧ 0 ≤ f.g + r.θ ∧ f.g + r.θ ≤ T.k := by
  obtain ⟨-, hK, -⟩ := hT.rule r hr
  obtain ⟨h0, hl⟩ := (LatticeExpression.everyAtom_supList _ _ _).1 hK
  refine ⟨⟨h0.1.2.2.1, h0.1.2.2.2⟩, fun f hf => ?_⟩
  have h := hl _ (List.mem_map.2 ⟨f, hf, rfl⟩)
  exact ⟨h.1.mono fun a ha => ha.1, h.2.1.2.1, h.2.1.2.2⟩

theorem pair_atoms_within_bounds {T : RuleSystem} (hT : T.WellFormed) :
    ∀ q ∈ input_bound_double_exp T, q.1.everyAtom (Constraint.withinBounds T.k) ∧ q.2.everyAtom (Constraint.withinBounds T.k) := by
  intro q hq
  obtain ⟨r, hr, hq⟩ := List.mem_flatMap.1 hq
  obtain ⟨hS, hK, -⟩ := hT.rule r hr
  rcases List.mem_cons.1 hq with rfl | hq
  · exact ⟨hS, hK.mono fun a ha => ha.1⟩
  · obtain ⟨f, hf, hq⟩ := List.mem_flatMap.1 hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact ⟨hS, ((rule_bounds_of_well_formed hT hr).2 f hf).1⟩
    · rw [List.mem_singleton] at hq
      subst hq
      exact ⟨hS, ⟨Finset.singleton_nonempty _, hS.2⟩⟩

section AsymptoticGrowth
variable {T : RuleSystem} (hT : T.WellFormed) {J : ℕ → ℝ} (hIndexJ : Tendsto J atTop atTop) {y : ℕ → T.V → T.ι → ℤ}
  (hV : ∀ i : ℕ, (i : ℝ) ≤ J i ∧ T.Val i (J i) (y i))
include hT hV

theorem integer_log_height_y_le (i : ℕ) (v : T.V) (l : T.ι) : integerLogHeight (y i v l) ≤ 2 * J i := by
  have hkReal : (0 : ℝ) < T.k := by exact_mod_cast hT.card.2.2
  have hJNonneg : 0 ≤ J i := (Nat.cast_nonneg i).trans (hV i).1
  have ht := (hT.tau l).2
  have hOneLeK18 : (0 : ℝ) < 1 / T.k := one_div_pos.2 hkReal
  exact ((hV i).2.adm v l).trans (mul_le_mul_of_nonneg_right (by linarith) hJNonneg)

theorem coordinate_sequences_bounded (v : T.V) : Admissible3 (growthScaleOfTendsto J hIndexJ T.n) T.τ (coordinateSequences y v) := by
  intro l
  have hkReal : (0 : ℝ) < T.k := by exact_mod_cast hT.card.2.2
  have hOneLeK18 : (0 : ℝ) < 1 / T.k := one_div_pos.2 hkReal
  refine ⟨growth_bound_of_log_height_le _ 2 fun i => integer_log_height_y_le hT hV i v l, ?_⟩
  have := (tendsto_budget_and_bounds (R := growthScaleOfTendsto J hIndexJ T.n) (z := fun i => integerLogHeight (y i v l)) (b := 0) (c := T.τ l - 1 / T.k)
    (Eventually.of_forall fun i => ⟨by rw [zero_mul]; exact Real.log_nonneg (le_max_left _ _),
      (hV i).2.adm v l⟩) le_rfl).2.2
  exact lt_of_le_of_lt this (by linarith)

theorem coordinate_sequences_small (v : T.V) (hWitness : v ∈ T.small) : G.HasZeroLogGrowth (growthScaleOfTendsto J hIndexJ T.n) (coordinateSequences y v) := fun l =>
  ⟨growth_bound_of_log_height_le _ 2 fun i => integer_log_height_y_le hT hV i v l,
    budget_zero_of_index_mul_le (fun i => Real.log_nonneg (le_max_left _ _)) (fun i => (hV i).2.small v hWitness l) fun i => (hV i).1⟩

theorem coordinate_sequences_origin : coordinateSequences y T.o = 0 := by
  funext l i
  show y i T.o l = 0
  rw [(hV i).2.zero]
  rfl

theorem rule_weight_eq_or_coordinate_zero {r : Rule2 T.ι T.V} (hr : r ∈ T.rules) (l : T.ι) :
    r.ω l = T.τ l ∨ r.ω l = 0 ∧ coordinateSequences y r.z l = 0 := by
  by_cases h : r.ω l = T.τ l
  · exact Or.inl h
  · exact Or.inr ⟨(((hV 0).2.wt r hr l).resolve_left h).1,
      funext fun i => (((hV i).2.wt r hr l).resolve_left h).2⟩

theorem piece_coordinate_pos {r : Rule2 T.ι T.V} (hr : r ∈ T.rules) {f : RulePiece T.ι T.V} (hf : f ∈ r.pl) (i : ℕ) :
    0 < y i r.z f.ϖ :=
  (((hV i).2.sum_product_of_injective_placement r hr).1 f hf).1

theorem piece_depth_limit_and_bounds {r : Rule2 T.ι T.V} (hr : r ∈ T.rules) {f : RulePiece T.ι T.V} (hf : f ∈ r.pl) :
    Tendsto (fun i => integerLogHeight (y i r.z f.ϖ) / J i) ((growthScaleOfTendsto J hIndexJ T.n).U : Filter ℕ)
        (𝓝 ((Place2.fin (naturalCoordinateSequence (coordinateSequences y) r.z f.ϖ)).depth (growthScaleOfTendsto J hIndexJ T.n))) ∧
      1 / (T.k : ℝ) ≤ (Place2.fin (naturalCoordinateSequence (coordinateSequences y) r.z f.ϖ)).depth (growthScaleOfTendsto J hIndexJ T.n) ∧
      (Place2.fin (naturalCoordinateSequence (coordinateSequences y) r.z f.ϖ)).depth (growthScaleOfTendsto J hIndexJ T.n) ≤ (T.τ f.ϖ - 1 / T.k) / 2 := by
  have hkReal : (0 : ℝ) < T.k := by exact_mod_cast hT.card.2.2
  have e : (Place2.fin (naturalCoordinateSequence (coordinateSequences y) r.z f.ϖ)).depth (growthScaleOfTendsto J hIndexJ T.n) = (growthScaleOfTendsto J hIndexJ T.n).budget fun i => integerLogHeight (y i r.z f.ϖ) := by
    unfold Place2.depth
    congr 1
    funext i
    exact log_to_nat_eq_log_height_of_pos (piece_coordinate_pos hT hV hr hf i)
  have hb : ∀ i, 1 / (T.k : ℝ) * (growthScaleOfTendsto J hIndexJ T.n).J i ≤ integerLogHeight (y i r.z f.ϖ) ∧
      integerLogHeight (y i r.z f.ϖ) ≤ (T.τ f.ϖ - 1 / T.k) / 2 * (growthScaleOfTendsto J hIndexJ T.n).J i := by
    intro i
    obtain ⟨-, h1, h2⟩ := ((hV i).2.sum_product_of_injective_placement r hr).1 f hf
    show 1 / (T.k : ℝ) * J i ≤ _ ∧ _ ≤ (T.τ f.ϖ - 1 / T.k) / 2 * J i
    constructor
    · rw [one_div_mul_eq_div]; exact h1
    · linarith
  rw [e]
  exact tendsto_budget_and_bounds (Eventually.of_forall hb) (one_div_pos.2 hkReal).le

theorem piece_rank_distance_within_bounds {r : Rule2 T.ι T.V} (hr : r ∈ T.rules) {f : RulePiece T.ι T.V} (hf : f ∈ r.pl) :
    (Place2.fin (naturalCoordinateSequence (coordinateSequences y) r.z f.ϖ)).withinBounds (growthScaleOfTendsto J hIndexJ T.n) := by
  have hkReal : (0 : ℝ) < T.k := by exact_mod_cast hT.card.2.2
  refine ⟨?_, ?_, fun _ h => by cases h⟩
  · filter_upwards [(eventually_ge_atTop 1).filter_mono (growthScaleOfTendsto J hIndexJ T.n).hU] with i hi
    show 2 ≤ (y i r.z f.ϖ).toNat
    have hp := piece_coordinate_pos hT hV hr hf i
    obtain ⟨-, h1, -⟩ := ((hV i).2.sum_product_of_injective_placement r hr).1 f hf
    by_contra hlt
    have hDistConeLe : y i r.z f.ϖ = 1 := by omega
    rw [hDistConeLe] at h1
    have e1 : integerLogHeight 1 = 0 := by simp [integerLogHeight]
    rw [e1] at h1
    have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
    have : 0 < J i / T.k := div_pos (by linarith [(hV i).1]) hkReal
    linarith
  · refine growth_bound_of_log_height_le _ 2 fun i => ?_
    show integerLogHeight (((y i r.z f.ϖ).toNat : ℕ) : ℤ) ≤ 2 * J i
    rw [Int.toNat_of_nonneg (piece_coordinate_pos hT hV hr hf i).le]
    exact integer_log_height_y_le hT hV i _ _

theorem piece_rank_distances_pairwise_coprime {r : Rule2 T.ι T.V} (hr : r ∈ T.rules) :
    r.pl.Pairwise (fun f f' => (Place2.fin (naturalCoordinateSequence (coordinateSequences y) r.z f.ϖ)).IsCoprime2 (growthScaleOfTendsto J hIndexJ T.n) (.fin (naturalCoordinateSequence (coordinateSequences y) r.z f'.ϖ))) := by
  have hEventuallyRule := pairwise_forall_of_forall_pairwise (fun i => ((hV i).2.sum_product_of_injective_placement r hr).2)
  refine hEventuallyRule.imp_of_mem @fun f f' hf hf' h => ?_
  show ∀ᶠ i in ((growthScaleOfTendsto J hIndexJ T.n).U : Filter ℕ), Nat.Coprime (naturalCoordinateSequence (coordinateSequences y) r.z f.ϖ i) (naturalCoordinateSequence (coordinateSequences y) r.z f'.ϖ i)
  refine Eventually.of_forall fun i => ?_
  show Nat.Coprime (y i r.z f.ϖ).toNat (y i r.z f'.ϖ).toNat
  rw [← Nat.isCoprime_iff_coprime, Int.toNat_of_nonneg (piece_coordinate_pos hT hV hr hf i).le,
    Int.toNat_of_nonneg (piece_coordinate_pos hT hV hr hf' i).le]
  exact h i

end AsymptoticGrowth

theorem approximate_rule_with_error {T : RuleSystem} (hT : T.WellFormed) {r : Rule2 T.ι T.V} (hr : r ∈ T.rules) {𝔏 : Type} [CompleteValuedLattice 𝔏]
    (ev : LatticeExpression (Constraint T.ι T.V) → 𝔏) (D : LatticeExpression (Constraint T.ι T.V) → LatticeExpression (Constraint T.ι T.V) → ℝ)
    (hD : ∀ x x', |D x x'| ≤ 1) (a a' : RulePiece T.ι T.V → ℝ) {ℓ δ : ℝ} {m : ℕ} (hℓ : 0 < ℓ)
    (hp : ∀ q ∈ input_bound_double_exp T, |ValuedLattice.rel (ev q.1) (ev q.2) - ℓ * D q.1 q.2| ≤ δ * ℓ)
    (hRuleBound : ((r.pl.map fun f => a f * f.g).sum - r.γ) * ValuedLattice.rel (ev r.S) (ev (r.K T.o)) ≤
      (r.pl.map fun f => a f * f.g *
        (ValuedLattice.rel (ev r.S) (ev f.P) + ValuedLattice.rel (ev r.S) (ev (.atom (.t r.z {f.ϖ} r.θ))))).sum)
    (hd : ∀ f ∈ r.pl, |a' f - a f| ≤ δ)
    (ha : ∀ f ∈ r.pl, 1 / (T.k : ℝ) ≤ a f ∧ a f ≤ (T.τ f.ϖ - 1 / T.k) / 2)
    (hDeltaDef : δ = 1 / (10 * T.k * T.k * (m + 1))) (hm : m = (T.rules.map fun r => r.pl.length).sum) :
    ((r.pl.map fun f => a' f * f.g).sum - r.γ) * D r.S (r.K T.o) ≤
      (r.pl.map fun f => a' f * f.g * (D r.S f.P + D r.S (.atom (.t r.z {f.ϖ} r.θ)))).sum + 1 / T.k := by
  have hkReal : (0 : ℝ) < T.k := by exact_mod_cast hT.card.2.2
  have hOneLeK18 : (0 : ℝ) < 1 / T.k := one_div_pos.2 hkReal
  have hδ : 0 < δ := by rw [hDeltaDef]; positivity
  have hlen : (r.pl.length : ℝ) ≤ m := by rw [hm]; exact_mod_cast nat_le_list_sum_of_mem T.rules (fun r => r.pl.length) r hr
  have hRuleAux := rule_bounds_of_well_formed hT hr
  have hθ := (hT.rule r hr).1.2
  have ap : ∀ q ∈ input_bound_double_exp T, |D q.1 q.2 - ValuedLattice.rel (ev q.1) (ev q.2) / ℓ| ≤ δ := fun q hq => abs_sub_div_le_of_scaled_error hℓ (hp q hq)
  have hτ2 : ∀ l, (T.τ l : ℝ) < 2 := fun l => lt_of_le_of_lt (hT.tau l).2 (by linarith)
  have key := weighted_rule_perturbation_bound r.pl a a' (fun f => f.g) (fun f => ValuedLattice.rel (ev r.S) (ev f.P) / ℓ)
    (fun f => ValuedLattice.rel (ev r.S) (ev (.atom (.t r.z {f.ϖ} r.θ))) / ℓ)
    (fun f => D r.S f.P) (fun f => D r.S (.atom (.t r.z {f.ϖ} r.θ)))
    r.γ (ValuedLattice.rel (ev r.S) (ev (r.K T.o)) / ℓ) (D r.S (r.K T.o)) T.k δ δ
    (fun f hf => ⟨((hT.rule r hr).2.2 f hf).2, by linarith [((hRuleAux.2 f hf).2.2), hθ.1]⟩)
    (fun f hf => ⟨hOneLeK18.le.trans (ha f hf).1, by linarith [(ha f hf).2, hτ2 f.ϖ]⟩)
    hd (fun f hf => ap _ (piece_expression_mem_pairs hr hf)) (fun f hf => ap _ (piece_constraint_mem_pairs hr hf))
    (fun f hf => hD _ _) (fun f hf => hD _ _) (hD _ _)
    (ap _ (rule_target_mem_pairs hr)) hRuleAux.1 hδ.le hδ.le
    (div_weighted_sum_inequality r.pl (fun f => a f * f.g) _ _ _ _ ℓ hℓ hRuleBound)
  refine key.trans (add_le_add le_rfl ?_)
  have e1 : (r.pl.length : ℝ) * (δ * T.k) + ((r.pl.length : ℝ) * (2 * T.k) + T.k) * δ +
      (r.pl.length : ℝ) * (δ * T.k * 2 + 2 * T.k * (δ + δ)) = δ * (T.k * (9 * r.pl.length + 1)) := by ring
  have e2 : δ * (T.k * (10 * ((m : ℝ) + 1))) = 1 / T.k := by
    rw [hDeltaDef]; field_simp
  rw [e1, ← e2]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hkReal.le) hδ.le

theorem rule_system_approximation_transfer (X : ExponentVector) : RuleTransferOfLatticeEstimates X := by
  intro hL hA hR T hT J y M hV
  have hkReal : (0 : ℝ) < T.k := by exact_mod_cast hT.card.2.2
  have hOneLeK18 : (0 : ℝ) < 1 / T.k := one_div_pos.2 hkReal
  have hV' : ∀ i : ℕ, (i : ℝ) ≤ J i ∧ T.Val i (J i) (y i) := fun i => ⟨(hV i).1, (hV i).2.1⟩
  have hIndexJ : Tendsto J atTop atTop := tendsto_atTop_mono (fun i => (hV i).1) tendsto_natCast_atTop_atTop
  have hτ2 : ∀ l, (T.τ l : ℝ) < 2 := fun l => lt_of_le_of_lt (hT.tau l).2 (by linarith)
  have hτ' : ∀ l, 0 < T.τ l ∧ T.τ l < 2 := fun l =>
    ⟨by exact_mod_cast lt_of_lt_of_le (by positivity) (hT.tau l).1, by exact_mod_cast hτ2 l⟩
  obtain ⟨W⟩ := hL (growthScaleOfTendsto J hIndexJ T.n) T.dep T.τ hT.ne (fun l => hT.dep l) hτ'
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = (T.rules.map fun r => r.pl.length).sum := ⟨_, rfl⟩
  obtain ⟨δ, hDeltaDef⟩ : ∃ δ : ℝ, δ = 1 / (10 * T.k * T.k * (m + 1)) := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hDeltaDef]; positivity
  obtain ⟨s, hs⟩ := hA (growthScaleOfTendsto J hIndexJ T.n) T.dep T.τ W T.k (coordinateSequences y) (input_bound_double_exp T) δ hT.ne (fun l => hT.dep l)
    (fun l => (hτ' l).1) (coordinate_sequences_bounded hT hIndexJ hV') (pair_atoms_within_bounds hT) hδ
  have hRuleBound2 := fun r (hr : r ∈ T.rules) => hR (growthScaleOfTendsto J hIndexJ T.n) T.dep T.τ W s T.k (coordinateSequences y) T.o T.small r hT.ne
    (fun l => hT.dep l) hτ' (coordinate_sequences_bounded hT hIndexJ hV') (coordinate_sequences_origin hT hV') (coordinate_sequences_small hT hIndexJ hV') (hT.rule r hr).1
    (hT.rule r hr).2.1 (rule_weight_eq_or_coordinate_zero hT hV' hr)
    (fun f hf => ⟨((hT.rule r hr).2.2 f hf).1, ((hT.rule r hr).2.2 f hf).2, piece_coordinate_pos hT hV' hr hf,
      piece_rank_distance_within_bounds hT hIndexJ hV' hr hf, lt_of_lt_of_le hOneLeK18 (piece_depth_limit_and_bounds hT hIndexJ hV' hr hf).2.1,
      by linarith [(piece_depth_limit_and_bounds hT hIndexJ hV' hr hf).2.2]⟩) (piece_rank_distances_pairwise_coprime hT hIndexJ hV' hr)
  have hU : ∀ᶠ i in ((growthScaleOfTendsto J hIndexJ T.n).U : Filter ℕ), ∀ r ∈ T.rules, ∀ f ∈ r.pl,
      |integerLogHeight (y i r.z f.ϖ) / J i - (Place2.fin (naturalCoordinateSequence (coordinateSequences y) r.z f.ϖ)).depth (growthScaleOfTendsto J hIndexJ T.n)| ≤ δ := by
    refine eventually_forall_mem_list T.rules (P := fun r i => ∀ f ∈ r.pl,
      |integerLogHeight (y i r.z f.ϖ) / J i - (Place2.fin (naturalCoordinateSequence (coordinateSequences y) r.z f.ϖ)).depth (growthScaleOfTendsto J hIndexJ T.n)| ≤ δ) fun r hr => ?_
    refine eventually_forall_mem_list r.pl (P := fun f i =>
      |integerLogHeight (y i r.z f.ϖ) / J i - (Place2.fin (naturalCoordinateSequence (coordinateSequences y) r.z f.ϖ)).depth (growthScaleOfTendsto J hIndexJ T.n)| ≤ δ) fun f hf => ?_
    exact (Metric.tendsto_nhds.1 (piece_depth_limit_and_bounds hT hIndexJ hV' hr hf).1 δ hδ).mono fun i hi => by
      rw [Real.dist_eq] at hi; exact hi.le
  have hScaleEventually := (growthScaleOfTendsto J hIndexJ T.n).tendsto_fst_primesFilter.eventually hU
  have hnd := (growthScaleOfTendsto J hIndexJ T.n).eventually_primes_not_dvd M (growth_bound_of_log_height_le M T.k fun i => (hV i).2.2.2)
    (Eventually.of_forall fun i => (hV i).2.2.1)
  have hEventuallyGe := (W.hundred_le_lam.const_mul_atTop s.N_pos).eventually_ge_atTop ((T.k : ℝ) + 1)
  obtain ⟨p, ⟨ℓ, hℓ, hp⟩, hd, hNondeg, hSmall, hbg⟩ := (hs.and (hScaleEventually.and (hnd.and ((W.small s.N).and hEventuallyGe)))).exists
  have hN1 : (1 : ℝ) ≤ s.N * W.σ p := by linarith
  have hpk : (T.k : ℝ) + 1 ≤ ((p.2 : ℕ) : ℝ) := hbg.trans ((le_self_pow₀ hN1 three_ne_zero).trans hSmall)
  refine ⟨p.1, (p.2 : ℕ), ⟨p.2.2⟩, s.N * W.σ p, hNondeg, ?_, by linarith, hSmall, ?_⟩
  · have : (T.k : ℝ) < ((p.2 : ℕ) : ℝ) := by linarith
    exact_mod_cast this
  intro r hr
  exact approximate_rule_with_error hT hr (W.eval s (coordinateSequences y)) (relativeDimensionGain (p.2 : ℕ) T.dep (s.N * W.σ p) (y p.1)) (fun x x' => abs_relative_dimension_gain_le_one _ _ _ _ _ _)
    (fun f => (Place2.fin (naturalCoordinateSequence (coordinateSequences y) r.z f.ϖ)).depth (growthScaleOfTendsto J hIndexJ T.n)) (fun f => integerLogHeight (y p.1 r.z f.ϖ) / J p.1) hℓ hp
    (hRuleBound2 r hr) (fun f hf => hd r hr f hf) (fun f hf => (piece_depth_limit_and_bounds hT hIndexJ hV' hr hf).2) hDeltaDef hm

end ArithmeticCore.B
