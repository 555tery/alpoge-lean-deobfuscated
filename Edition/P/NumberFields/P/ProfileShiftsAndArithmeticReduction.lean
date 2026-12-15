/- Reading edition
Combines coordinate shift estimates, total variation bounds for scaled sums of uniform
integers, and arithmetic reduction arguments for interval dimension models.
-/

import P.NumberFields.S.SlopeReductionAndMetricFoundations
import P.NumberFields.A.AdmissibleRescalingClass
import P.Arithmetic.W.WittCoordinateLawAssemblyPart2

section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm
open ArithmeticCore.E (IntegerObservable JointLawApproximation IsAdapted renameFamily2 ModApprox ControlData profileToUniformResidues modApproxExistence profileBoundedCoordinateShift commonProfileRenamingCoupling)
open ArithmeticCore.E.InfiniteDepthScaling (map_mem2)

namespace CoordinateShiftProfileEstimates

variable {𝒜 : Type}

def partialShift2 [DecidableEq 𝒜] (f : (𝒜 → ℤ) → 𝒜 → ℤ) (Z : 𝒜 → IntegerObservable) (t : Finset 𝒜) : 𝒜 → IntegerObservable :=
  fun α ω => Z α ω + if α ∈ t then f (fun β => Z β ω) α else 0

theorem partialShift_empty [DecidableEq 𝒜] (f : (𝒜 → ℤ) → 𝒜 → ℤ) (Z : 𝒜 → IntegerObservable) : partialShift2 f Z ∅ = Z := by
  funext α ω
  simp [partialShift2]

theorem partialShift_univ2 [Fintype 𝒜] [DecidableEq 𝒜] (f : (𝒜 → ℤ) → 𝒜 → ℤ) (Z : 𝒜 → IntegerObservable) :
    partialShift2 f Z Finset.univ = map_mem2 (fun v => v + f v) Z := by
  funext α ω
  simp [partialShift2, map_mem2]

theorem partialShift_eq_of_not_mem_support [DecidableEq 𝒜] {s : Set 𝒜} {f : (𝒜 → ℤ) → 𝒜 → ℤ}
    (hfNeZero2 : ∀ v, ∀ α ∉ s, f v α = 0)
    (Z : 𝒜 → IntegerObservable) (t : Finset 𝒜) (ω : SampleDomain) {β : 𝒜} (hβ : β ∉ s) : partialShift2 f Z t β ω = Z β ω := by
  simp [partialShift2, hfNeZero2 _ β hβ]

theorem partialShift_insert [DecidableEq 𝒜] {s : Set 𝒜} {f : (𝒜 → ℤ) → 𝒜 → ℤ}
    (hDepends10 : ∀ α, DependsOn (fun v => f v α) sᶜ) (hfNeZero2 : ∀ v, ∀ α ∉ s, f v α = 0)
    (Z : 𝒜 → IntegerObservable) {a : 𝒜} {t : Finset 𝒜} (ha : a ∉ t) :
    partialShift2 f Z (insert a t) = Function.update (partialShift2 f Z t) a
      (fun ω => partialShift2 f Z t a ω + f (fun β => partialShift2 f Z t β ω) a) := by
  funext α ω
  have key : f (fun β => partialShift2 f Z t β ω) a = f (fun β => Z β ω) a :=
    hDepends10 a fun β hβ => partialShift_eq_of_not_mem_support hfNeZero2 Z t ω hβ
  by_cases h : α = a
  · subst h
    simp only [Function.update_self]
    rw [key]
    simp [partialShift2, ha]
  · simp [partialShift2, h]

theorem dependsOn_compl_singleton {s : Set 𝒜} {f : (𝒜 → ℤ) → 𝒜 → ℤ}
    (hDepends10 : ∀ α, DependsOn (fun v => f v α) sᶜ) (hfNeZero2 : ∀ v, ∀ α ∉ s, f v α = 0) (a : 𝒜) :
    DependsOn (fun v => f v a) ({a}ᶜ : Set 𝒜) := by
  by_cases ha : a ∈ s
  · refine (hDepends10 a).mono fun β hβ => ?_
    rintro rfl
    exact hβ ha
  · intro v w _
    simp only [hfNeZero2 v a ha, hfNeZero2 w a ha]

theorem profile_partialShift [Fintype 𝒜] [DecidableEq 𝒜] (hAdd : profileBoundedCoordinateShift) {Z : 𝒜 → IntegerObservable} {z : 𝒜 → ℝ} {x : ℝ}
    (hDataZ : JointLawApproximation Z z 0)
    {s : Set 𝒜} {f : (𝒜 → ℤ) → 𝒜 → ℤ}
    (hDepends10 : ∀ α, DependsOn (fun v => f v α) sᶜ) (hfNeZero2 : ∀ v, ∀ α ∉ s, f v α = 0)
    (hMeasurable2 : ∀ v : 𝒜 → ℤ, (∀ β, |(v β : ℝ)| ≤ Real.exp (z β)) →
      ∀ α, |(f v α : ℝ)| ≤ Real.exp (z α - x))
    (t : Finset 𝒜) : JointLawApproximation (partialShift2 f Z t) z (t.card * (2 * Real.exp (-x))) := by
  induction t using Finset.induction_on with
  | empty => simpa [partialShift_empty] using hDataZ
  | insert a t ha ih =>
    have h := hAdd (partialShift2 f Z t) z _ ih a (fun v => f v a)
      (dependsOn_compl_singleton hDepends10 hfNeZero2 a) (Real.exp (z a - x)) fun v hWitness => hMeasurable2 v hWitness a
    rw [← partialShift_insert hDepends10 hfNeZero2 Z ha] at h
    have e : 2 * Real.exp (z a - x) / Real.exp (z a) = 2 * Real.exp (-x) := by
      rw [mul_div_assoc, ← Real.exp_sub]
      congr 2
      ring
    refine ⟨h.1, h.2.trans (le_of_eq ?_)⟩
    rw [e, Finset.card_insert_of_notMem ha]
    push_cast
    ring

theorem nat_pow_le_exp_of_log_le {p : ℕ} (hp : 0 < p) {logP2 : ℝ} (h : Real.log p ≤ logP2) (n : ℕ) :
    ((p ^ n : ℕ) : ℝ) ≤ Real.exp (n * logP2) := by
  have h1 : (p : ℝ) ≤ Real.exp logP2 := (Real.log_le_iff_le_exp (by exact_mod_cast hp)).1 h
  rw [Real.exp_nat_mul]
  push_cast
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) h1 n

theorem sum_scaled_exp_ratio_le [Fintype 𝒜] {z : 𝒜 → ℝ} {x L : ℝ} (hx : ∀ α, x ≤ z α) {q : ℕ}
    (hq : (q : ℝ) ≤ Real.exp L) :
    ∑ α : 𝒜, (if q = 1 then 0 else 2 * (q : ℝ) / Real.exp (z α)) ≤
      2 * Fintype.card 𝒜 * Real.exp (L - x) := by
  have term : ∀ α : 𝒜, (if q = 1 then 0 else 2 * (q : ℝ) / Real.exp (z α)) ≤
      2 * Real.exp (L - x) := by
    intro α
    split_ifs
    · positivity
    · calc 2 * (q : ℝ) / Real.exp (z α) ≤ 2 * (q : ℝ) / Real.exp x :=
            div_le_div_of_nonneg_left (by positivity) (Real.exp_pos x)
              (Real.exp_le_exp.2 (hx α))
        _ ≤ 2 * Real.exp L / Real.exp x := by gcongr
        _ = 2 * Real.exp (L - x) := by rw [Real.exp_sub]; ring
  calc ∑ α : 𝒜, (if q = 1 then 0 else 2 * (q : ℝ) / Real.exp (z α))
      ≤ ∑ _α : 𝒜, 2 * Real.exp (L - x) := Finset.sum_le_sum fun α _ => term α
    _ = 2 * Fintype.card 𝒜 * Real.exp (L - x) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

end CoordinateShiftProfileEstimates

open CoordinateShiftProfileEstimates in
theorem coordinate_shift_profile_estimates : CoordinateShiftProfileReduction := by
  obtain ⟨-, -, -, -, -, -, hAdd, -, -, -, -, -, -, -, hRule, hRuleNext, -, -, -, -, -, -, -, -, -, -, -,
    -, -, hExtend8⟩ := ArithmeticCore.E.witt_coordinate_laws
  intro 𝒜 _ _ Z z x hDataZ
  refine ⟨fun {A} {n} S hx => ?_, fun s f hDepends10 hfNeZero2 hMeasurable2 => ?_⟩
  · intro P hP
    have hp : 0 < (P.1 : ℕ) := P.1.2.pos
    have hR := hRule Z z 0 hDataZ (fun _ => (P.1 : ℕ) ^ n) fun _ => Nat.one_le_pow _ _ hp
    have hR' : ControlData Z (fun _ => (P.1 : ℕ) ^ n) (2 * Fintype.card 𝒜 * Real.exp (n * S.logP2 - x)) := by
      unfold ControlData at hR ⊢
      refine hR.trans ?_
      rw [zero_add]
      exact sum_scaled_exp_ratio_le hx (nat_pow_le_exp_of_log_le hp (S.hP P hP).2 n)
    exact hRuleNext _ Z _ hDataZ.1 hR'
  · obtain ⟨g, hg⟩ := hExtend8 Z _ z 0 _ hDataZ (profile_partialShift hAdd hDataZ hDepends10 hfNeZero2 hMeasurable2 Finset.univ)
    refine ⟨g, ?_⟩
    rw [partialShift_univ2] at hg
    unfold IsAdapted at hg ⊢
    refine hg.trans (le_of_eq ?_)
    rw [Finset.card_univ]
    ring

end ArithmeticCore.NumberFields.SlopeEstimates

end

end

section

open MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm
open ArithmeticCore.E (extendedGroupLaw)
open ArithmeticCore.E.InfiniteDepthScaling (map_mem2)

namespace ScaledSumProfileEstimates

private theorem exp_div_exp_le_exp_neg {a b x : ℝ} (h : a + x ≤ b) :
    Real.exp a / Real.exp b ≤ Real.exp (-x) := by
  rw [← Real.exp_sub]
  exact Real.exp_le_exp.2 (by linarith)

private theorem uniform_interval_tail_zero (z₁ : ℝ) :
    (box_estimate_of_components z₁).real {v : ℤ | Real.exp z₁ < |(v : ℝ)|} = 0 := by
  rw [box_estimate_of_components, uniformOn_real_eq_ncard_div (Set.finite_Icc _ _)]
  have e :
      Set.Icc (-⌊Real.exp z₁⌋) ⌊Real.exp z₁⌋ ∩ {v : ℤ | Real.exp z₁ < |(v : ℝ)|} = ∅ := by
    ext v
    simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
      iff_false, not_and, not_lt]
    rintro ⟨h1, h2⟩
    have h3 : |v| ≤ ⌊Real.exp z₁⌋ := abs_le.2 ⟨h1, h2⟩
    have h4 : ((|v| : ℤ) : ℝ) ≤ (⌊Real.exp z₁⌋ : ℝ) := by exact_mod_cast h3
    rw [Int.cast_abs] at h4
    exact h4.trans (Int.floor_le _)
  rw [e, Set.ncard_empty, Nat.cast_zero, zero_div]

private theorem mul_abs_int_div_le (v : ℤ) {u : ℕ} (hu : 0 < u) :
    (u : ℝ) * |((v / (u : ℤ) : ℤ) : ℝ)| ≤ |(v : ℝ)| + u := by
  have hu' : (0 : ℤ) < u := by exact_mod_cast hu
  have e := Int.mul_ediv_add_emod v u
  have hModNonneg := Int.emod_nonneg v hu'.ne'
  have r1 := Int.emod_lt_of_pos v hu'
  have e' : (u : ℝ) * ((v / (u : ℤ) : ℤ) : ℝ) = v - ((v % (u : ℤ) : ℤ) : ℝ) := by
    have : ((u : ℤ) * (v / (u : ℤ)) : ℤ) = v - v % (u : ℤ) := by omega
    exact_mod_cast this
  have hModCastNonneg : (0 : ℝ) ≤ ((v % (u : ℤ) : ℤ) : ℝ) := by exact_mod_cast hModNonneg
  have hModCastLtU : ((v % (u : ℤ) : ℤ) : ℝ) < u := by exact_mod_cast r1
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) u), ← abs_mul,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) u), e']
  calc |(v : ℝ) - ((v % (u : ℤ) : ℤ) : ℝ)| ≤ |(v : ℝ)| + |((v % (u : ℤ) : ℤ) : ℝ)| := abs_sub _ _
    _ ≤ |(v : ℝ)| + u := by rw [abs_of_nonneg hModCastNonneg]; linarith

theorem tv_scaled_sum_uniform_le (z z₁ x : ℝ) {u : ℕ} (hu : 0 < u) (hx : 0 ≤ x) (h₁ : Real.log u + x ≤ z₁)
    (h₂ : z₁ + x ≤ z) :
    totalVariationDistance (((box_estimate_of_components z₁).prod (box_estimate_of_components (z - Real.log u))).map fun c => c.1 + (u : ℤ) * c.2) (box_estimate_of_components z) ≤
      8 * Real.exp (-x) := by
  set p := box_estimate_of_components (z - Real.log u)
  set q := box_estimate_of_components z₁ with hq
  have hu1 : 1 ≤ u := hu
  have hUCastPos : (0 : ℝ) < u := by exact_mod_cast hu
  have hres := isProbabilityMeasure_uniformMod (u := u) (by exact_mod_cast hu1)
  set sh : ℤ × ℤ → ℤ × ℤ := fun c => (c.1 + c.2 / (u : ℤ), c.2) with hShiftLift2
  set reduceSecond : ℤ × ℤ → ℤ × ℤ := fun c => (c.1, c.2 % (u : ℤ)) with hrd
  set combineCoords : ℤ × ℤ → ℤ := fun c => (u : ℤ) * c.1 + c.2 with hcb
  have hcomp : ((fun c : ℤ × ℤ => c.1 + (u : ℤ) * c.2) ∘ Prod.swap) = combineCoords ∘ reduceSecond ∘ sh := by
    funext c
    simp only [Function.comp, Prod.fst_swap, Prod.snd_swap, hcb, hrd, hShiftLift2]
    have := Int.mul_ediv_add_emod c.2 u
    linear_combination (-1 : ℤ) * this
  have hswap :
      (q.prod p).map (fun c => c.1 + (u : ℤ) * c.2) = ((p.prod q).map (reduceSecond ∘ sh)).map combineCoords := by
    rw [← Measure.prod_swap, Measure.map_map Measurable.of_discrete measurable_swap, hcomp,
      Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  have hu_le : (u : ℝ) ≤ Real.exp z₁ := by
    rw [← Real.exp_log hUCastPos]
    exact Real.exp_le_exp.2 (by linarith)
  have hExpRatioLe : Real.exp z₁ / Real.exp z ≤ Real.exp (-x) := exp_div_exp_le_exp_neg h₂
  have hUDivExpFirstLe : (u : ℝ) / Real.exp z₁ ≤ Real.exp (-x) := by
    rw [← Real.exp_log hUCastPos]
    exact exp_div_exp_le_exp_neg h₁
  have hUDivExpLe : (u : ℝ) / Real.exp z ≤ Real.exp (-x) :=
    (div_le_div_of_nonneg_right hu_le (Real.exp_pos z).le).trans hExpRatioLe
  have hExp : Real.exp (z - Real.log u) = Real.exp z / u := by
    rw [Real.exp_sub, Real.exp_log hUCastPos]
  have hA : totalVariationDistance ((p.prod q).map sh) (p.prod q) ≤ 4 * Real.exp (-x) := by
    have h := tvDist_skew_prod_le p p q (fun v y => y + v / (u : ℤ)) {v : ℤ | Real.exp z₁ < |(v : ℝ)|}
      (ε := 4 * Real.exp (-x)) (by positivity) fun v hWitness => ?_
    · rw [hq, uniform_interval_tail_zero, add_zero] at h
      exact h
    · simp only [Set.mem_ofPred_eq, not_lt] at hWitness
      refine (tvDist_box_translate_le _ _).trans ?_
      rw [hExp, div_div_eq_mul_div, mul_assoc, mul_comm (|_|) (u : ℝ)]
      have hm := mul_abs_int_div_le v hu
      calc 2 * ((u : ℝ) * |((v / (u : ℤ) : ℤ) : ℝ)|) / Real.exp z ≤
            2 * (Real.exp z₁ + Real.exp z₁) / Real.exp z := by
            gcongr
            linarith
        _ = 4 * (Real.exp z₁ / Real.exp z) := by ring
        _ ≤ 4 * Real.exp (-x) := by gcongr
  have hMapProdMod : (p.prod q).map reduceSecond = p.prod (q.map fun y => y % (u : ℤ)) := by
    have e := Measure.map_prod_map p q measurable_id
      (Measurable.of_discrete (f := fun y : ℤ => y % (u : ℤ)))
    rw [Measure.map_id] at e
    rw [e]
    rfl
  have hB :
      totalVariationDistance ((p.prod q).map (reduceSecond ∘ sh)) (p.prod (q.map fun y => y % (u : ℤ))) ≤ 4 * Real.exp (-x) := by
    rw [← Measure.map_map Measurable.of_discrete Measurable.of_discrete, ← hMapProdMod]
    exact (total_variation_map_le _ _ reduceSecond).trans hA
  have := isProbabilityMeasure_quotRemModel z hu1
  have hC : totalVariationDistance (p.prod (q.map fun y => y % (u : ℤ))) (quotRemModel z u) ≤ 2 * Real.exp (-x) := by
    refine (total_variation_prod_le _ _ _ _).trans ?_
    rw [total_variation_self, zero_add]
    refine (tvDist_box_mod_le z₁ hu1).trans ?_
    rw [mul_div_assoc]
    gcongr
  have hD : totalVariationDistance ((quotRemModel z u).map combineCoords) (box_estimate_of_components z) ≤ 2 * Real.exp (-x) := by
    refine (tvDist_quotRemModel_reconstruct_le z hu1).trans ?_
    rw [mul_div_assoc]
    gcongr
  rw [hswap]
  have hBC := (total_variation_map_le _ _ combineCoords).trans ((total_variation_triangle _ _ _).trans (add_le_add hB hC))
  have := total_variation_triangle (((p.prod q).map (reduceSecond ∘ sh)).map combineCoords) ((quotRemModel z u).map combineCoords) (box_estimate_of_components z)
  linarith

theorem map_scaled_sum_pi_eq_pi_map {𝒜 : Type} [Fintype 𝒜] (z z₁ : 𝒜 → ℝ) (u : ℕ) :
    (Measure.pi fun i => box_estimate_of_components (Sum.elim z₁ (fun α => z α - Real.log u) i)).map
        (fun v α => v (.inl α) + (u : ℤ) * v (.inr α)) =
      Measure.pi fun α => ((box_estimate_of_components (z₁ α)).prod (box_estimate_of_components (z α - Real.log u))).map
        fun c => c.1 + (u : ℤ) * c.2 := by
  have e1 : (Measure.pi fun i => box_estimate_of_components (Sum.elim z₁ (fun α => z α - Real.log u) i)) =
      ((Measure.pi fun α => box_estimate_of_components (z₁ α)).prod
        (Measure.pi fun α => box_estimate_of_components (z α - Real.log u))).map fun c => Sum.elim c.1 c.2 := by
    rw [PiMeasureBox.map_sum_elim_pi]
    congr 1
    funext i
    cases i <;> rfl
  have e2 := (measurePreserving_arrowProdEquivProdArrow ℤ ℤ 𝒜 (fun α => box_estimate_of_components (z₁ α))
    (fun α => box_estimate_of_components (z α - Real.log u))).map_eq
  have hPiMap := Measure.pi_map_pi (μ := fun α => (box_estimate_of_components (z₁ α)).prod (box_estimate_of_components (z α - Real.log u)))
    (f := fun _ (c : ℤ × ℤ) => c.1 + (u : ℤ) * c.2) fun _ => Measurable.of_discrete.aemeasurable
  rw [e1, ← e2, Measure.map_map Measurable.of_discrete (MeasurableEquiv.measurable _),
    Measure.map_map Measurable.of_discrete
      (Measurable.of_discrete.comp (MeasurableEquiv.measurable _)), ← hPiMap]
  rfl

end ScaledSumProfileEstimates

open ScaledSumProfileEstimates in
theorem scaled_sum_profile_estimates : ScaledSumProfileReduction := by
  intro 𝒜 _ _ Z z z₁ u x hu hx hc hz
  have : IsProbabilityMeasure (extendedGroupLaw Z) := by
    unfold extendedGroupLaw
    infer_instance
  refine ⟨fun α => ((hc.1 (.inl α)).pair2 (hc.1 (.inr α))).comp fun c => c.1 + (u : ℤ) * c.2, ?_⟩
  have hCombinedMapEq : extendedGroupLaw (map_mem2 (fun v α => v (.inl α) + (u : ℤ) * v (.inr α)) Z) =
      (extendedGroupLaw Z).map fun v α => v (.inl α) + (u : ℤ) * v (.inr α) := by
    unfold extendedGroupLaw
    rw [Measure.map_map Measurable.of_discrete (measurable_local_family hc.1)]
    rfl
  have h0 := (total_variation_map_le _ _ fun (v : 𝒜 ⊕ 𝒜 → ℤ) α => v (.inl α) + (u : ℤ) * v (.inr α)).trans hc.2
  have h1 := (total_variation_pi_le_sum _ (fun α => box_estimate_of_components (z α))).trans
    (Finset.sum_le_sum fun α _ => tv_scaled_sum_uniform_le (z α) (z₁ α) x hu hx (hz α).1 (hz α).2)
  rw [← map_scaled_sum_pi_eq_pi_map] at h1
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
  rw [hCombinedMapEq]
  have h2 := total_variation_triangle ((extendedGroupLaw Z).map fun v α => v (.inl α) + (u : ℤ) * v (.inr α))
    ((Measure.pi fun i => box_estimate_of_components (Sum.elim z₁ (fun α => z α - Real.log u) i)).map
      fun v α => v (.inl α) + (u : ℤ) * v (.inr α)) (Measure.pi fun α => box_estimate_of_components (z α))
  have h3 : (0 : ℝ) ≤ Fintype.card 𝒜 * Real.exp (-x) := by positivity
  nlinarith

end ArithmeticCore.NumberFields.SlopeEstimates

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone NumberField HeightElimination
open ArithmeticCore.E (IntegerObservable ModApprox)

namespace RepresentationDistanceTransfer

variable {A : LocalExpansionData} {n : ℕ} (S : IntervalDimensionModel A n)

theorem sizeLogCost_nonneg : 0 ≤ S.sizeLogCost := by
  have := S.additionLawsExistIff.nonneg
  unfold IntervalDimensionModel.sizeLogCost
  positivity

theorem zero_representation_of_frame {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] {P : A.pairConsistencyIndicator}
    (hP : P ∈ S.W) (Z : 𝒜 → IntegerObservable) {w : σ → 𝒜 → A.CoordPolynomial} (hw : IsFrameAtPrime P w) (p : ℝ) :
    S.IsFrameApproximationAtPrime P Z w 0 0 0 p := by
  refine ⟨hw, fun E hE => ?_⟩
  have hEvalZero : S.point2 w 0 P E = 0 := by
    have h := (S.cont P hP).spanningFamily.smul E (Matrix.of fun α l => P.2 (w α l)) 0 0 hE.1 hw
    rw [zero_smul, zero_smul'] at h
    exact h
  have hDistLe17 : A.restrictValue P 0 = 0 := by
    have h := A.reduce_smul P 0 0
    rwa [zero_smul', zero_smul'] at h
  rw [hEvalZero, hDistLe17, dist_self]

end RepresentationDistanceTransfer

open RepresentationDistanceTransfer in
theorem representation_distance_transfer : RepresentationDistanceReduction := by
  intro hMain hTRpow _ hAux A n S 𝒜 σ _ _ _ _ ι _ Z w a y R D e p m hy hR hD hLast
  classical
  have hK := hMain S
  have hShiftNonneg : ∀ i, 0 ≤ D i + S.sizeLogCost := fun i =>
    add_nonneg ((A.D_nonneg (hy i).1).trans (hy i).2.2) (sizeLogCost_nonneg S)
  have hsub : ∀ s : Finset ι, ∑ i ∈ s, (D i + S.sizeLogCost) ≤ S.Db := fun s =>
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) fun i _ _ => hShiftNonneg i).trans hD
  have key : ∀ s : Finset ι, ∃ x, A.AdmissibleData (s.card * R) (∑ i ∈ s, (D i + S.sizeLogCost)) x ∧
      S.ForMostGoodPrimes (m + s.card * S.levelBounds3) fun P => (IsFrameAtPrime P w ∧ ∀ i, S.IsFrameApproximationAtPrime P Z w (a i) (y i) (e i) p) ∧
        S.IsFrameApproximationAtPrime P Z w (∑ i ∈ s, a i) x (∑ i ∈ s, (e i + S.translateWitt)) p := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨0, ⟨LocalExpansionData.isFiniteBasic.topPath, by simpa using LocalModels.IsIntegerStep.topPath, by simp [A.D_zero]⟩, ?_⟩
      refine hK.mono hLast (by simp) fun P hP hq => ⟨hq, ?_⟩
      simpa using zero_representation_of_frame S hP Z hq.1 p
    | @insert j s hj ih =>
      obtain ⟨x, ⟨fx, lx, hSub⟩, hx⟩ := ih
      have hcard : s.card * R ≤ S.depth5 :=
        (Nat.mul_le_mul_right R (Finset.card_le_univ s)).trans hR
      have hXGood : S.ActiveKeysBounded x := ⟨fx, lx.mono hcard, hSub.trans (hsub s)⟩
      have hRLe : R ≤ S.depth5 :=
        (Nat.le_mul_of_pos_left R (Fintype.card_pos_iff.2 ⟨j⟩)).trans hR
      have hYGood : S.ActiveKeysBounded (y j) := ⟨(hy j).1, (hy j).2.1.mono hRLe,
        (hy j).2.2.trans ((le_add_of_nonneg_right (sizeLogCost_nonneg S)).trans
          ((Finset.single_le_sum (fun i _ => hShiftNonneg i) (Finset.mem_univ j)).trans (hsub _)))⟩
      obtain ⟨hFst, -, hThird⟩ := hTRpow S x (y j) hXGood hYGood
      refine ⟨x ⊞₂ y j, ⟨fx.box (hy j).1, ?_, ?_⟩, ?_⟩
      · rw [Finset.card_insert_of_notMem hj, Nat.succ_mul]
        exact lx.box (hy j).2.1
      · rw [Finset.sum_insert hj]
        linarith [(hy j).2.2]
      · refine hK.mono (hK.and hx hThird) ?_ fun P hP hq => ⟨hq.1.1, ?_⟩
        · rw [Finset.card_insert_of_notMem hj]
          push_cast
          linarith
        have h := (hAux S P Z w _ x _ p hP hq.1.2).box (a j) (y j) (e j) S.translateWitt (hq.1.1.2 j) hq.2.2.1
        rw [Finset.sum_insert hj, Finset.sum_insert hj, add_comm (a j)]
        convert h using 1
        ring
  obtain ⟨x, hx, hrep⟩ := key Finset.univ
  rw [Finset.card_univ] at hx hrep
  exact ⟨x, hx, hK.mono hrep le_rfl fun _ _ hq => hq.2⟩

end ArithmeticCore.NumberFields.SlopeEstimates

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone NumberField HeightElimination

private theorem logHouse_sub_int_le (hF : LogNormAndHouseBounds) {F : Type} [Field F] [NumberField F]
    (s : 𝓞 F) {N : ℤ} {H : ℕ} (hN : |N| ≤ H) : logHouse (s - (N : 𝓞 F)) ≤ logHouse s + H + 1 := by
  obtain ⟨-, -, -, -, hneg, -, hint, -⟩ := hF (N : 𝓞 F) s
  obtain ⟨-, -, -, hNegProp, -⟩ := hF s (-(N : 𝓞 F))
  have hAbsNLeH : |(N : ℝ)| ≤ (H : ℝ) := by exact_mod_cast hN
  have hExp : (H : ℝ) ≤ Real.exp H := by linarith [Real.add_one_le_exp (H : ℝ)]
  have hN' := hint N H (Nat.cast_nonneg H) (hAbsNLeH.trans hExp)
  rw [sub_eq_add_neg]
  linarith

private theorem eq_of_zmod_eq_of_abs_le {p H : ℕ} {a b : ℤ} (hp : 2 * H < p) (ha : |a| ≤ H)
    (hb : |b| ≤ H) (e : (a : ZMod p) = (b : ZMod p)) : a = b := by
  have hd : (p : ℤ) ∣ b - a := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 e
  obtain ⟨a1, a2⟩ := abs_le.1 ha
  obtain ⟨hLower, hUpper⟩ := abs_le.1 hb
  have hlt : |b - a| < (p : ℤ) := abs_lt.2 ⟨by omega, by omega⟩
  exact (Int.eq_of_sub_eq_zero (Int.eq_zero_of_abs_lt_dvd hd hlt)).symm

theorem bounded_integer_reduction_estimate : BoundedIntegerReduction := by
  intro hM hF A n S k R H N z C s X T hs hH hX hT
  have L := hM S
  obtain ⟨f, g, hfg, hg, hDistLe17⟩ := S.additionLawsExistIff.saturated_of_lift_base.red C
  have hTwoKRNonneg : (0 : ℝ) ≤ 2 * (k * R) := by positivity
  have hg' : logWeightedSumBound g (2 * (k * R) * X) :=
    ⟨hg.1, fun t => (hg.2 t).trans (mul_le_mul_of_nonneg_left hX hTwoKRNonneg)⟩
  have m1 := L.bound_of_rel hfg hg' S.inv_sq_pos
  have hSizeLe : ∀ v, logNorm2 (s - (N v : A.CoordPolynomial)) ≤ T := fun v =>
    (hF (s - (N v : A.CoordPolynomial)) 0).2.1.trans ((logHouse_sub_int_le hF s (C.le v)).trans hT)
  have hAll := L.all Finset.univ (2 * T) (fun v P => IsUnit (P.2 (s - (N v : A.CoordPolynomial))))
    fun v _ => L.unit _ T (sub_ne_zero.2 (hs v)) (hSizeLe v)
  have hInjMod : S.ForMostGoodPrimes 0 fun P : A.pairConsistencyIndicator => Function.Injective fun v => (N v : ZMod P.1) :=
    L.of_forall fun P hP v w e =>
      C.inj (eq_of_zmod_eq_of_abs_le (hH.trans_le (S.hP P hP).1) (C.le v) (C.le w) e)
  refine L.mono (L.and (L.and hInjMod hAll) m1) ?_ ?_
  · simp only [Finset.card_univ, Fintype.card_fin]
    exact le_of_eq (by ring)
  · rintro P hP ⟨⟨hinj, hunit⟩, hfP⟩
    have hu : ∀ v, IsUnit (P.2 s - (N v : ResidueClosureWittVectors P.1)) := fun v => by
      simpa only [map_sub, map_intCast] using hunit v (Finset.mem_univ v)
    refine ⟨hinj, hu, Real.le_sqrt_of_sq_le ?_⟩
    calc _ ≤ 4 * (k * R) * f P := hDistLe17 P s (hH.trans_le (S.hP P hP).1) hu
      _ ≤ 4 * (k * R) * S.η := mul_le_mul_of_nonneg_left hfP (by positivity)

end ArithmeticCore.NumberFields.SlopeEstimates

end

end
