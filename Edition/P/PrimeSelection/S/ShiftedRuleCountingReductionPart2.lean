/- Reading edition
Defines affine shifts of rules and rule systems, proves validity and admissibility are
preserved, and transfers rescaled rule inequalities to the original system.
-/

import P.PrimeSelection.U.UniformPrimeSelectionReductions

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.PrimeBounds
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm E
open AuxiliaryTheory.CoordinateModels (LatticeExpression InfiniteDepthScaling)
open AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate (atomCount atomCount_map)

section CMFieldProperties2
variable {ι V : Type} {e : ℝ}

def shiftRule (e : ℝ) (r : Rule2 ι V) : Rule2 ι V :=
  { r with
    θ := (1 - e) * r.θ - e
    γ := (1 - e) * r.γ + e
    pl := r.pl.map fun f => ⟨f.ϖ, (1 - e) * f.g, f.P.map (contractAtom e)⟩ }

theorem shift_rule_kernel_eq_map (o : V) (r : Rule2 ι V) : (shiftRule e r).K o = (r.K o).map (contractAtom e) := by
  unfold Rule2.K LatticeExpression.map
  rw [LatticeExpression.supList_compose, List.map_map]
  refine congrArg _ ((List.map_map ..).trans (List.map_congr_left fun f _ => ?_))
  show _ ⊓ LatticeExpression.atom (Constraint.t o {f.ϖ} ((1 - e) * f.g + ((1 - e) * r.θ - e))) =
    _ ⊓ LatticeExpression.atom (Constraint.t o {f.ϖ} ((1 - e) * (f.g + r.θ) - e))
  rw [mul_add, add_sub_assoc]
  rfl

theorem shifted_threshold_bounds {θ k : ℝ} (he : 0 ≤ e) (hOneLeE4 : e ≤ 1 / 4) (h : 2 * e ≤ θ) (h' : θ ≤ k) :
    0 ≤ (1 - e) * θ - e ∧ (1 - e) * θ - e ≤ k := ⟨by nlinarith, by nlinarith⟩

theorem shift_preserves_bounds_and_support {k : ℕ} {A : Set V} (he : 0 ≤ e) (hOneLeE4 : e ≤ 1 / 4) (hk :
    1 ≤ k) {x : LatticeExpression (Constraint ι V)}
    (h : x.everyAtom fun a => a.withinBounds k ∧ a.Support2 A) (h' : x.everyAtom (atomThresholdAtLeast (2 * e))) :
    (x.map (contractAtom e)).everyAtom fun a => a.withinBounds k ∧ a.Support2 A := by
  induction x with
  | atom a =>
    cases a with
    | t z T θ => exact ⟨⟨h.1.1, shifted_threshold_bounds he hOneLeE4 h' h.1.2.2⟩, h.2⟩
    | c ω γ =>
      have hKGeOne : (1 : ℝ) ≤ k := by exact_mod_cast hk
      obtain ⟨⟨h₁, h₂, h₃, h₄⟩, -⟩ := h
      exact ⟨⟨h₁, h₂, by nlinarith, by nlinarith⟩, trivial⟩
  | sup x y ih ih' => exact ⟨ih h.1 h'.1, ih' h.2 h'.2⟩
  | inf x y ih ih' => exact ⟨ih h.1 h'.1, ih' h.2 h'.2⟩
end CMFieldProperties2

@[reducible] def shiftRuleSystem (e : ℝ) (T : RuleSystem) : RuleSystem := { T with rules := T.rules.map (shiftRule e) }

variable {T : RuleSystem} {vertexWeight : T.V → ℝ} {e : ℝ}

theorem shift_rule_system_valid (wf : T.WellFormed) (he : 0 ≤ e) (hOneLeE4 : e ≤ 1 / 4) (sp :
    rulesWeightAdmissible T vertexWeight e) : (shiftRuleSystem e T).WellFormed := by
  refine ⟨wf.card, wf.ne, wf.dep, wf.tau, wf.zero, ?_, fun r' hr' => ?_⟩
  · refine le_trans (le_of_eq (congrArg List.sum ((List.map_map ..).trans (List.map_congr_left fun r _ => ?_)))) wf.size
    exact (congrArg atomCount (shift_rule_kernel_eq_map T.o r)).trans (atomCount_map _ _)
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hr'
    obtain ⟨h₁, h₂, h₃⟩ := wf.rule r hr
    obtain ⟨-, -, s₁, s₂⟩ := sp r hr
    refine ⟨⟨h₁.1, shifted_threshold_bounds he hOneLeE4 s₁ h₁.2.2⟩, ?_, fun f' hf' => ?_⟩
    · rw [shift_rule_kernel_eq_map]
      exact shift_preserves_bounds_and_support he hOneLeE4 wf.card.2.2 h₂ s₂
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hf'
      exact ⟨(h₃ f hf).1, mul_nonneg (by linarith) (h₃ f hf).2⟩

theorem admissible_data_shift {Q q : ℕ} {J : ℝ} {y : T.V → T.ι → ℤ} {a : T.V → T.ι → ℕ} (h : AdmissibleCoordinates T Q J q y a) :
    AdmissibleCoordinates (shiftRuleSystem e T) Q J q y a := by
  refine ⟨h.zero, h.adm, h.small, fun r' hr' => ?_, fun r' hr' => ?_⟩
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hr'
    exact h.wt r hr
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hr'
    refine ⟨fun f' hf' => ?_, List.pairwise_map.2 (h.sum_product_of_injective_placement r hr).2⟩
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hf'
    exact (h.sum_product_of_injective_placement r hr).1 f hf

theorem rule_inequality_of_shift {len : LatticeExpression (Constraint T.ι T.V) → LatticeExpression (Constraint T.ι T.V) →
    ℝ} {dp : T.V → T.ι → ℝ} {F η η' : ℝ}
    (he : 0 ≤ e) (hOneLeE4 : e ≤ 1 / 4) (hF : 0 ≤ F) (hη : F * η ≤ (1 - e) * η')
    (pos : ∀ x x', 0 ≤ F * len (LatticeExpression.map (contractAtom e) x) (LatticeExpression.map (contractAtom e) x'))
    (h : satisfiesRuleBounds (shiftRuleSystem e T) (fun v => (1 - e) * vertexWeight v - e) len dp 0 η) :
    satisfiesRuleBounds T vertexWeight (fun x x' => F * len (x.map (contractAtom e)) (x'.map (contractAtom e))) dp (2 * e) η' := by
  intro r hr
  have h₀ := h _ (List.mem_map.2 ⟨r, hr, rfl⟩)
  rw [shift_rule_kernel_eq_map] at h₀
  have h₁ : ((shiftRule e r).pl.map fun f => dp r.z f.ϖ * f.g).sum =
      (1 - e) * (r.pl.map fun f => dp r.z f.ϖ * f.g).sum := by
    rw [← List.sum_map_mul_left]
    exact congrArg List.sum ((List.map_map ..).trans (List.map_congr_left fun f _ => mul_left_comm _ _ _))
  have h₂ : F * ((shiftRule e r).pl.map fun f => dp r.z f.ϖ * f.g * (len ((ruleThresholdAtom vertexWeight r).map (contractAtom e)) f.P +
      len ((ruleThresholdAtom vertexWeight r).map (contractAtom e)) (.atom (.t r.z {f.ϖ} ((1 - e) * r.θ - e))))).sum =
      (1 - e) * (r.pl.map fun f => dp r.z f.ϖ * f.g * (F * len ((ruleThresholdAtom vertexWeight r).map (contractAtom e))
          (f.P.map (contractAtom e)) +
        F * len ((ruleThresholdAtom vertexWeight r).map (contractAtom e)) (.atom (.t r.z {f.ϖ} ((1 - e) * r.θ - e))))).sum := by
    rw [← List.sum_map_mul_left, ← List.sum_map_mul_left]
    refine congrArg List.sum ((List.map_map ..).trans (List.map_congr_left fun f _ => ?_))
    simp only [Function.comp]
    ring
  have h₃ := mul_le_mul_of_nonneg_left h₀ hF
  have h₄ := pos (ruleThresholdAtom vertexWeight r) (r.K T.o)
  change F * ((((shiftRule e r).pl.map fun f => dp r.z f.ϖ * f.g).sum - ((1 - e) * r.γ + e) - 0) *
    len ((ruleThresholdAtom vertexWeight r).map (contractAtom e)) ((r.K T.o).map (contractAtom e))) ≤ _ at h₃
  rw [mul_add, h₁, mul_left_comm] at h₃
  refine le_of_mul_le_mul_left (a := 1 - e) ?_ (by linarith)
  rw [mul_add]
  refine le_trans ?_ (h₃.trans (add_le_add h₂.le hη))
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith) h₄

theorem apply_rule_with_height : scaleToLengthReduction := by
  intro hD L hL T vertexWeight c E wf hτ hc hE sp J hBound M hM hMRange
  obtain ⟨s, hSSpec, hSupport, boxAverage, sF, hAddLaw⟩ := hD T.dep T.n c E wf.ne wf.dep hc hE
  have hFourLeAuxHeight : 4 ≤ auxiliaryHeight c T.n E := by
    have pos : 0 < auxiliaryHeight c T.n E := Nat.pos_of_ne_zero fun h => by
      rw [h, Nat.cast_zero, zero_mul] at sF
      exact absurd sF (by norm_num)
    exact Nat.le_of_dvd pos ((Dvd.intro _ rfl).mul_right _)
  unfold scaledGrowth at hBound ⊢
  generalize auxiliaryHeight c T.n E = F at *
  have hFourLeE : (4 : ℝ) ≤ E := by exact_mod_cast hE
  have he : (0 : ℝ) ≤ 1 / E := by positivity
  have hOneLeE4 : (1 : ℝ) / E ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hFourLeE
  generalize (1 : ℝ) / E = e at *
  have hCastKPos : (0 : ℝ) < T.k := Nat.cast_pos.2 wf.card.2.2
  have hFourLeF : (4 : ℝ) ≤ F := by exact_mod_cast hFourLeAuxHeight
  have hm : (((T.k + 1) * F ^ 2 : ℕ) : ℝ) = (T.k + 1) * F * F := by push_cast; ring
  have hFourMulSuccLe : 4 * ((T.k : ℝ) + 1) ≤ (T.k + 1) * F := by nlinarith
  have hFLeSuccMulSq : (F : ℝ) ≤ ((T.k + 1) * F ^ 2 : ℕ) := by rw [hm]; nlinarith
  have km : (T.k : ℝ) + 1 ≤ ((T.k + 1) * F ^ 2 : ℕ) := by rw [hm]; nlinarith
  have hJNonneg : 0 ≤ J := (Nat.cast_nonneg _).trans hBound
  obtain ⟨q, hq, hMBound, hQSpec, hy⟩ := hL (shiftRuleSystem e T) (fun v => (1 - e) * vertexWeight v - e) s ((T.k + 1) * F ^ 2) J
    ⟨shift_rule_system_valid wf he hOneLeE4 sp, hτ, Nat.cast_le.1 ((le_add_of_nonneg_right zero_le_one).trans km),
        hSSpec.trans hFLeSuccMulSq, hSupport, boxAverage,
      sF.trans (mul_le_mul_of_nonneg_right hFLeSuccMulSq s.N_pos.le)⟩
    (fun r' hr' => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hr'
      exact shifted_threshold_bounds he hOneLeE4 (sp r hr).1 (sp r hr).2.1)
    hBound M hM (hMRange.trans (mul_le_mul_of_nonneg_right (by linarith) hJNonneg))
  refine ⟨q, hq, hMBound, hQSpec, fun y a hV => ?_⟩
  obtain ⟨p, hp, hp0, W, ζ, σ, X, hNotDvdProduct, ex, un, hSigmaMem, hReduction, rules⟩ := hy y a (admissible_data_shift hV)
  have σ1 : 1 ≤ σ := by linarith
  have hNBound := s.N_pos
  have low : ((T.k : ℝ) + 1) * F ≤ s.N * σ :=
    calc ((T.k : ℝ) + 1) * F ≤ (T.k + 1) * F * (F * s.N) := le_mul_of_one_le_right (by positivity) sF
      _ = s.N * ((T.k + 1) * F * F) := by ring
      _ ≤ s.N * σ := mul_le_mul_of_nonneg_left (hm ▸ hSigmaMem) hNBound.le
  have high : s.N * σ ≤ σ := mul_le_of_le_one_left (by linarith) boxAverage
  refine ⟨p, hp, (1 - e) * (s.N * σ), hNotDvdProduct, ?_, by nlinarith, ?_, fun y' hy' => ?_⟩
  · exact_mod_cast (km.trans hSigmaMem).trans ((le_self_pow₀ σ1 (by norm_num)).trans hReduction)
  · exact (pow_le_pow_left₀ (mul_nonneg (by linarith) (by positivity)) (by nlinarith) 3).trans hReduction
  · have law := hAddLaw p W ζ σ X y' T.k wf.card.2.2 ex un hSigmaMem hReduction
    refine ⟨_, law, rule_inequality_of_shift he hOneLeE4 (by linarith) ?_ law.nonneg (rules y' hy')⟩
    rw [hm, mul_one_div, mul_one_div, div_le_div_iff₀ (by positivity) hCastKPos, ← mul_assoc, mul_comm (F : ℝ)]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)

end ArithmeticCore.PrimeBounds
