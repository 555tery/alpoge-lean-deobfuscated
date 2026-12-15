/- Reading edition
Derives lower bounds on the size function, threshold positivity, weight bounds,
index-weight compatibility with coordinate inclusion and products, and proves that
products of low-weight lifted polynomials have bounded stage weight.
-/

import P.Arithmetic.I.InertiaArgumentStepStatements
import P.CoordinateModels.W.WittWeightFiltrationsAndAnnihilators
import P.CoordinateModels.W.WeightSubmoduleMonotonicity

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.ConstantTuple2.CoordinateVanishing
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

variable [Size2]

section arith

theorem two_le_sz (k : ℕ) : 2 ≤ Size2.sz k := by have := Size2.hundred_le_lam k; omega

theorem thirty_six_mul_cube_le_sz (k : ℕ) : 36 * k ^ 3 ≤ Size2.sz k := by have := Size2.hundred_le_lam k; omega

private theorem sz_cast_pos (k : ℕ) : (0 : ℝ) < Size2.sz k := by
  have := two_le_sz k
  exact_mod_cast (show 0 < Size2.sz k by omega)

theorem three_mul_div_sz_le_inverse_twelve_square {k : ℕ} (hk : 0 < k) : (3 * k : ℝ) / Size2.sz k ≤ hEvalAux7 k := by
  have hR : (36 * (k : ℝ) ^ 3) ≤ Size2.sz k := by exact_mod_cast thirty_six_mul_cube_le_sz k
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hKPos := sz_cast_pos k
  have hTwelveKSqPos : (0 : ℝ) < 12 * (k : ℝ) ^ 2 := by positivity
  rw [hEvalAux7, div_le_div_iff₀ hKPos hTwelveKSqPos]
  nlinarith

theorem complex_equality_pos {k : ℕ} (s : ℕ) (hk : 0 < k) : 0 < errorThreshold2 k s := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hq : 0 < quadraticFactor k := by unfold quadraticFactor; positivity
  have he : 0 < hEvalAux7 k := by unfold hEvalAux7; positivity
  have hc : 0 < growthScale k s 1 := by
    unfold growthScale
    rw [if_neg one_ne_zero]
    positivity
  unfold errorThreshold2
  positivity

end arith

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} {p : ℕ} [Fact p.Prime]

theorem rounded_weight_le_one (x : RuleParameters ι φ s k) (l : ι) : (roundedWeight x l : ℝ) ≤ 1 := by
  have h2 := two_le_sz k
  have hx : (x.1 l : ℕ) < Size2.sz k := (x.1 l).isLt
  have hle : (max 2 (x.1 l : ℕ) : ℕ) ≤ Size2.sz k := max_le h2 hx.le
  simp only [roundedWeight, NNReal.coe_div, NNReal.coe_natCast]
  rw [div_le_one (sz_cast_pos k)]
  exact_mod_cast hle

private theorem base_weight_le_one4 (x : RuleParameters ι φ s k) (l : AuxiliaryBounds ι κ φ s) : (baseWeight3 x l : ℝ) ≤ 1 := by
  rcases l with l | c | pf | ⟨j, l⟩ | u
  · exact rounded_weight_le_one x l
  · simp [baseWeight3]
  · simp [baseWeight3]
  · exact rounded_weight_le_one x l
  · simp [baseWeight3]

theorem stage_weight_inl (x : RuleParameters ι φ s k) (i : Fin s) (l : ι) : (stageWeight3 κ x i (.inl l) : ℝ) = roundedWeight x l := by
  have hT : (Sum.inl l : AuxiliaryBounds ι κ φ s) ∈ stageSlots2 κ i := by simp [stageSlots2]
  simp only [stageWeight3, hT, ↓reduceIte]
  rfl

theorem stage_weight_le_indicator_weight3 (x : RuleParameters ι φ s k) (i : Fin s) (l : AuxiliaryBounds ι κ φ s) :
    (stageWeight3 κ x i l : ℝ) ≤ indicatorWeight2 (stageSlots2 κ i) l := by
  by_cases h : l ∈ stageSlots2 κ i
  · simp only [stageWeight3, indicatorWeight2, h, ↓reduceIte]
    exact base_weight_le_one4 x l
  · simp [stageWeight3, indicatorWeight2, h]

theorem index_weight_add_const {ι' : Type} {dep : ι' → ℕ} (τ : ι' → ℝ) (c : ℝ) (b : WittMultiIndex dep) :
    indexWeight p (fun l => τ l + c) b = indexWeight p τ b + c * indexWeight p 1 b := by
  induction b using Finsupp.induction_linear with
  | zero => simp [indexWeight]
  | add a b ha hb =>
    rw [multiIndexWeight_add, multiIndexWeight_add, multiIndexWeight_add, ha, hb]; ring
  | single v e =>
    simp only [indexWeight, Finsupp.weight_single, nsmul_eq_mul, Pi.one_apply]; ring

omit [Fact p.Prime] in
theorem include_witt_coord_injective3 : Function.Injective (includeWittCoord (ι := ι) (κ := κ) (φ := φ) (s := s) n) := by
  intro v w h
  have h' := congrArg (fun u : CoordIndex (coordinateDepth ι κ φ n s) => u.1) h
  simp only [includeWittCoord, Prod.mk.injEq, Sum.inl.injEq] at h'
  exact Subtype.ext (Prod.ext h'.1 h'.2)

theorem index_weight_map_domain_include_witt_coord3 (ω : AuxiliaryBounds ι κ φ s → ℝ) (b : WittMultiIndex (fun _ : ι => n)) :
    indexWeight p ω (Finsupp.mapDomain (includeWittCoord (κ := κ) (φ := φ) (s := s) n) b) = indexWeight p (fun l => ω (.inl l)) b := by
  induction b using Finsupp.induction_linear with
  | zero => simp [indexWeight]
  | add a b ha hb => rw [Finsupp.mapDomain_add, multiIndexWeight_add, multiIndexWeight_add, ha, hb]
  | single v e =>
    rw [Finsupp.mapDomain_single]
    simp only [indexWeight, Finsupp.weight_single]
    rfl

theorem copy_index_mem_weight_at_most3 {ω : AuxiliaryBounds ι κ φ s → ℝ} {γ : ℝ} {P : CoordPolynomial
    (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n)}
    (h : P ∈ weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) (fun l => ω (.inl l)) γ) :
    copyIndex (κ := κ) (φ := φ) (s := s) p n P ∈ weightAtMost p (coordinateDepth ι κ φ n s)
        (PrimeCoordinates.PrimeFieldClosure p) ω γ := by
  classical
  refine mem_weightAtMost_iff.2 fun a ha => ?_
  change a ∈ (rename (includeWittCoord (κ := κ) (φ := φ) (s := s) n) P).support at ha
  rw [support_rename_of_injective include_witt_coord_injective3] at ha
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
  rw [index_weight_map_domain_include_witt_coord3]
  exact mem_weightAtMost_iff.1 h b hb

theorem prod_mem_weight_at_most12 {K : Type} [CommRing K] {ι' : Type} {dep : ι' → ℕ} {ω : ι' → ℝ} {γ : ℝ} :
    ∀ (m : ℕ) (Q : Fin m → CoordPolynomial K dep), (∀ a, Q a ∈ weightAtMost p dep K ω γ) → ∏ a, Q a ∈ weightAtMost p dep K ω (m * γ)
  | 0, Q, _ => by
    rw [Fin.prod_univ_zero]
    simpa using pow_mem_weight_le (Submodule.zero_mem (weightAtMost p dep K ω γ)) 0
  | m + 1, Q, h => by
    rw [Fin.prod_univ_succ]
    have hh := mul_mem_weightAtMost (h 0) (prod_mem_weight_at_most12 m (fun a => Q a.succ) fun a => h a.succ)
    have e : ((m + 1 : ℕ) : ℝ) * γ = γ + m * γ := by push_cast; ring
    rw [e]
    exact hh

end

theorem weighted_rule_statement_holds : CopiedProductWeightBound := by
  intro ι κ φ _ _ _ n s k hι hκ hφ hn hnk hsk g τ γ x p _ N hMemAll hN i m P hm hP R hR
  have hk : 0 < k := lt_of_lt_of_le hn hnk
  have hKRealPos : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨-, hfτ, hTauSpec⟩ := hMemAll
  have hRoundedGammaNonneg : 0 ≤ roundedThreshold x i := by unfold roundedThreshold; positivity
  have hKBound := three_mul_div_sz_le_inverse_twelve_square hk
  have he : 0 ≤ hEvalAux7 k := by unfold hEvalAux7; positivity
  have hfac : ∀ a, copyIndex (κ := κ) (φ := φ) (s := s) p n (P a) ∈
      weightAtMost p (coordinateDepth ι κ φ n s) (PrimeCoordinates.PrimeFieldClosure p) (fun l =>
          (stageWeight3 κ x i l : ℝ)) (roundedThreshold x i) := by
    intro a
    apply copy_index_mem_weight_at_most3
    refine mem_weightAtMost_iff.2 fun b hb => ?_
    have h1 : indexWeight p 1 b ≤ k := mem_weightAtMost_iff.1 (hP a).1 b hb
    have h2 : indexWeight p τ b ≤ γ i := mem_weightAtMost_iff.1 (hP a).2 b hb
    have hc : 0 ≤ hEvalAux7 k / k + 3 / Size2.sz k := by unfold hEvalAux7; positivity
    have h3 : (hEvalAux7 k / k + 3 / Size2.sz k) * indexWeight p 1 b ≤ (hEvalAux7 k / k + 3 / Size2.sz k) * k :=
      mul_le_mul_of_nonneg_left h1 hc
    have hInvSquareDivMul : hEvalAux7 k / k * k = hEvalAux7 k := by field_simp
    have hDivSizeMulEq : 3 / (Size2.sz k : ℝ) * k = 3 * k / Size2.sz k := by ring
    have h4 : (hEvalAux7 k / k + 3 / Size2.sz k) * k = hEvalAux7 k + 3 * k / Size2.sz k := by rw [add_mul,
        hInvSquareDivMul, hDivSizeMulEq]
    have h5 := hTauSpec i
    have key : indexWeight p (fun l => τ l + (hEvalAux7 k / k + 3 / Size2.sz k)) b ≤ roundedThreshold x i := by
      rw [index_weight_add_const]
      linarith
    refine (indexWeight_mono (fun l => ?_) b).trans key
    show (stageWeight3 κ x i (.inl l) : ℝ) ≤ _
    rw [stage_weight_inl]
    linarith [(hfτ l).2]
  have hFactorSpec := prod_mem_weight_at_most12 m (fun a => copyIndex (κ := κ) (φ := φ) (s := s) p n (P a)) hfac
  have hR' := WeightBounds.relax_weight_bound (stage_weight_le_indicator_weight3 (κ := κ) x i) le_rfl hR
  have hmul := mul_mem_weightAtMost hFactorSpec hR'
  have hθ := complex_equality_pos s hk
  have hNPos : 0 < N := lt_of_lt_of_le (sz_cast_pos k) hN
  have hMulGammaLe := mul_le_mul_of_nonneg_right hm hRoundedGammaNonneg
  have hThetaMulNPos := mul_pos hθ hNPos
  refine mem_weight_lt_iff.2 fun a ha => ?_
  have hd := mem_weightAtMost_iff.1 hmul a ha
  unfold adjustedWeightThreshold
  nlinarith

end ArithmeticCore.ConstantTuple2.CoordinateVanishing
