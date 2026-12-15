/- Reading edition
Uses telescoping logarithmic derivatives and homogeneous scaling to bound a local height
ratio by a sum of logarithms and a derivative error term.
-/

module
public import P.Consequences.A.ArithmeticSmallnessClosure
public import P.Consequences.F.FiniteDerivativeWitnessBounds
public import P.Consequences.U.UniformPlaceBoundsForCoefficients
public import P.Vojta.S.SpecializationAndDeterminantBounds

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
namespace ValuationWitnessHeightReduction
open NumberField Height Module MvPolynomial ArithmeticCore.V

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : importedLogForms ρ}
  {K : Type} [Field K] [Algebra k K] {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}

def basicSubs (Φ : ω.GenericFrame o ξ) : List (Fin Φ.n) → K → List (Fin Φ.n × K)
  | [], _ => []
  | j :: w, g => (j, iteratedDeriv3 Φ w g) :: basicSubs Φ w g

theorem basic_subs_length (Φ : ω.GenericFrame o ξ) (w : List (Fin Φ.n)) (g : K) :
    (basicSubs Φ w g).length = w.length := by
  induction w with
  | nil => rfl
  | cons j w ih => simp [basicSubs, ih]

theorem mem_of_val_ne_zero2 {F : Type} [Field F] (z : RationalPoint2 K F) {y : K} (h : z.val y ≠ 0) : y ∈ z.A := by
  by_contra hy
  exact h (by simp [RationalPoint2.val, hy])

theorem telescope (Φ : ω.GenericFrame o ξ) {F : Type} [Field F] (z : RationalPoint2 K F) (v : AbsoluteValue F ℝ)
    (w : List (Fin Φ.n)) (g : K)
    (hA : ∀ p ∈ basicSubs Φ w g, p.2 ∈ z.A ∧ Φ.D p.1 p.2 / p.2 ∈ z.A ∧ Φ.D p.1 p.2 ∈ z.A)
    (h0 : z.val (iteratedDeriv3 Φ w g) ≠ 0) :
    (∀ p ∈ basicSubs Φ w g, Φ.D p.1 p.2 ≠ 0) ∧ z.val g ≠ 0 ∧
      -Real.log (v (z.val g)) = ((basicSubs Φ w g).map fun p => Real.log (v (z.val (Φ.D p.1 p.2 / p.2)))).sum -
        Real.log (v (z.val (iteratedDeriv3 Φ w g))) := by
  induction w with
  | nil => exact ⟨by simp [basicSubs], h0, by simp [basicSubs]⟩
  | cons j w ih =>
    have hu := hA (j, iteratedDeriv3 Φ w g) List.mem_cons_self
    have hEst : z.val (Φ.D j (iteratedDeriv3 Φ w g)) ≠ 0 := h0
    have hDenomNeZero7 : Φ.D j (iteratedDeriv3 Φ w g) ≠ 0 := fun h => hEst (by rw [h, z.val_zero2])
    have hu0 : iteratedDeriv3 Φ w g ≠ 0 := fun h => hDenomNeZero7 (by rw [h, map_zero])
    have hmul : z.val (Φ.D j (iteratedDeriv3 Φ w g) / iteratedDeriv3 Φ w g) * z.val (iteratedDeriv3 Φ w g) =
        z.val (Φ.D j (iteratedDeriv3 Φ w g)) := by
      rw [← z.mem_and_val_mul hu.2.1 hu.1, div_mul_cancel₀ _ hu0]
    have hzu : z.val (iteratedDeriv3 Φ w g) ≠ 0 := fun h => hEst (by rw [← hmul, h, mul_zero])
    have hq : z.val (Φ.D j (iteratedDeriv3 Φ w g) / iteratedDeriv3 Φ w g) ≠ 0 := fun h => hEst (by rw [← hmul, h, zero_mul])
    obtain ⟨ih1, ih2, ih3⟩ := ih (fun p hp => hA p (List.mem_cons_of_mem _ hp)) hzu
    refine ⟨fun p hp => ?_, ih2, ?_⟩
    · rcases List.mem_cons.1 hp with rfl | hp
      · exact hDenomNeZero7
      · exact ih1 p hp
    · rw [show basicSubs Φ (j :: w) g = (j, iteratedDeriv3 Φ w g) :: basicSubs Φ w g from rfl, List.map_cons, List.sum_cons, ih3,
        iterated_deriv_cons, ← hmul, map_mul, Real.log_mul (v.pos hq).ne' (v.pos hzu).ne']
      ring

theorem exists_subtype_list_of_forall_mem {α : Type} {p : α → Prop} (l : List α) (h : ∀ a ∈ l, p a) :
    ∃ L : List {a // p a}, L.map Subtype.val = l := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons a l ih =>
    obtain ⟨L, hL⟩ := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    exact ⟨⟨a, h a List.mem_cons_self⟩ :: L, by simp [hL]⟩

theorem sum_getD_eq_sum_map {α : Type} (L : List α) (f : α → ℝ) {N : ℕ} (hN : L.length ≤ N) :
    ∑ s ∈ Finset.range N, ((L[s]?).map f).getD 0 = (L.map f).sum := by
  induction L generalizing N with
  | nil => simp
  | cons a L ih =>
    obtain ⟨N, rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by simp at hN; omega⟩
    rw [Finset.sum_range_succ']
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.getD_some,
      List.map_cons, List.sum_cons]
    rw [ih (by simpa using hN)]
    ring

theorem aeval_mul_of_is_homogeneous3 {p : MvPolynomial (Fin (r + 1)) k} {e : ℕ} (hp : p.IsHomogeneous e) (c : K)
    (x : Fin (r + 1) → K) : aeval (fun l => c * x l) p = c ^ e * aeval x p := by
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hdeg := hp (mem_support_iff.mp hα)
  simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one, Finsupp.sum] at hdeg
  rw [aeval_monomial, aeval_monomial, Finsupp.prod, Finsupp.prod]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  ring

theorem aeval_eq_chart_eval_mul_pow {ι' : Type} (σ : ι' → MvPolynomial (Fin (r + 1)) k) {e : ℕ} {i : ι'}
    (hσ : (σ i).IsHomogeneous e) {b : Fin (r + 1)} (hb : ξ b ≠ 0) :
    aeval ξ (σ i) = chartEval3 ξ σ b i * ξ b ^ e := by
  have h : ξ = fun l => ξ b * (ξ l / ξ b) := funext fun l => by field_simp
  rw [chartEval3, mul_comm]
  conv_lhs => rw [h]
  exact aeval_mul_of_is_homogeneous3 hσ _ _

theorem log_ratio_le_sum_log_derivatives (Φ : ω.GenericFrame o ξ) {ι' : Type} [Finite ι'] (σ : ι' → MvPolynomial (Fin (r + 1)) k)
    {e : ℕ} (hσ : ∀ i, (σ i).IsHomogeneous e) {F : Type} [Field F] (z : RationalPoint2 K F) (v : AbsoluteValue F ℝ)
    (b : Fin (r + 1)) (hb : ∀ l, v (z.val (ξ l)) ≤ v (z.val (ξ b))) (hNonneg6 : z.val (ξ b) ≠ 0)
    (y : ι' × List (Fin Φ.n)) (hcf : chartEval3 ξ σ b y.1 ∈ z.A)
    (hA : ∀ p ∈ basicSubs Φ y.2 (chartEval3 ξ σ b y.1), p.2 ∈ z.A ∧ Φ.D p.1 p.2 / p.2 ∈ z.A ∧ Φ.D p.1 p.2 ∈ z.A)
    {κ : ℝ} (hy : 1 ≤ κ * v (z.val (iteratedDeriv3 Φ y.2 (chartEval3 ξ σ b y.1)))) :
    Real.log ((⨆ l, v (z.val (ξ l))) ^ e / ⨆ i, v (z.val (aeval ξ (σ i)))) ≤
      ((basicSubs Φ y.2 (chartEval3 ξ σ b y.1)).map fun p => Real.log (v (z.val (Φ.D p.1 p.2 / p.2)))).sum +
        Real.log κ := by
  have hScaleEq : ξ b ∈ z.A := mem_of_val_ne_zero2 z hNonneg6
  have hXiAux2 : ξ b ≠ 0 := fun h => hNonneg6 (by rw [h, z.val_zero2])
  have hw0 : z.val (iteratedDeriv3 Φ y.2 (chartEval3 ξ σ b y.1)) ≠ 0 := by
    intro h
    rw [h, map_zero, mul_zero] at hy
    linarith
  obtain ⟨-, hg0, hTelescoping2⟩ := telescope Φ z v y.2 _ hA hw0
  have hwPos := v.pos hw0
  have hκ : 0 < κ := by
    by_contra h
    push_neg at h
    nlinarith
  have hLogBound12 : -Real.log (v (z.val (iteratedDeriv3 Φ y.2 (chartEval3 ξ σ b y.1)))) ≤ Real.log κ := by
    have := Real.log_le_log (by norm_num) hy
    rw [Real.log_one, Real.log_mul hκ.ne' hwPos.ne'] at this
    linarith
  have hPos3 : 0 < v (z.val (ξ b)) := v.pos hNonneg6
  have hsup : (⨆ l, v (z.val (ξ l))) = v (z.val (ξ b)) :=
    le_antisymm (ciSup_le hb) (le_ciSup (f := fun l => v (z.val (ξ l))) (Set.finite_range _).bddAbove b)
  have hAux : z.val (aeval ξ (σ y.1)) = z.val (chartEval3 ξ σ b y.1) * z.val (ξ b) ^ e := by
    rw [aeval_eq_chart_eval_mul_pow σ (hσ y.1) hXiAux2, z.mem_and_val_mul hcf (pow_mem hScaleEq e), z.val_pow_of_mem4 hScaleEq]
  have hValPos7 : 0 < v (z.val (chartEval3 ξ σ b y.1)) := v.pos hg0
  have hProductNonneg4 : 0 < v (z.val (chartEval3 ξ σ b y.1)) * v (z.val (ξ b)) ^ e := mul_pos hValPos7 (pow_pos hPos3 e)
  have hle : v (z.val (chartEval3 ξ σ b y.1)) * v (z.val (ξ b)) ^ e ≤ ⨆ i, v (z.val (aeval ξ (σ i))) := by
    rw [← map_pow, ← map_mul, ← hAux]
    exact le_ciSup (f := fun i => v (z.val (aeval ξ (σ i)))) (Set.finite_range _).bddAbove y.1
  have hc0 := hValPos7.ne'
  have hXZero := (pow_pos hPos3 e).ne'
  rw [hsup]
  calc Real.log (v (z.val (ξ b)) ^ e / ⨆ i, v (z.val (aeval ξ (σ i))))
      ≤ Real.log (v (z.val (ξ b)) ^ e / (v (z.val (chartEval3 ξ σ b y.1)) * v (z.val (ξ b)) ^ e)) :=
        Real.log_le_log (div_pos (pow_pos hPos3 e) (lt_of_lt_of_le hProductNonneg4 hle))
          (div_le_div_of_nonneg_left (pow_pos hPos3 e).le hProductNonneg4 hle)
    _ = -Real.log (v (z.val (chartEval3 ξ σ b y.1))) := by
        rw [show v (z.val (ξ b)) ^ e / (v (z.val (chartEval3 ξ σ b y.1)) * v (z.val (ξ b)) ^ e) =
          (v (z.val (chartEval3 ξ σ b y.1)))⁻¹ by field_simp, Real.log_inv]
    _ ≤ _ := by rw [hTelescoping2]; linarith

end ValuationWitnessHeightReduction

open NumberField Module MvPolynomial ArithmeticCore.V

theorem derive_height_bound_of_local_estimate : ValuationWitnessHeightReduction := by
  intro hLocalAux2 k _ _ r ι ρ hρ ω K _ _ o ξ Φ ι' _ σ e hσ hNO
  classical
  haveI : Fintype ι' := Fintype.ofFinite ι'
  have hrel := fun b (hb : ξ b ≠ 0) => ValuationWitnessHeightReduction.exists_finite_derivative_lower_bound Φ σ hNO b hb
  choose Y 𝒢 cs M hY using hrel
  let yCell : Fin (r + 1) → Finset (ι' × List (Fin Φ.n)) := fun b => if hb : ξ b ≠ 0 then Y b hb else ∅
  let generatorsByIndex : Fin (r + 1) → Finset K := fun b => if hb : ξ b ≠ 0 then 𝒢 b hb else ∅
  let constantsByIndex : Fin (r + 1) → Finset k := fun b => if hb : ξ b ≠ 0 then cs b hb else ∅
  let choices : Fin (r + 1) → ℕ := fun b => if hb : ξ b ≠ 0 then M b hb else 0
  let indexedWords : Finset (Fin (r + 1) × (ι' × List (Fin Φ.n))) :=
    Finset.univ.biUnion fun b => (yCell b).image fun y => (b, y)
  let N : ℕ := ∑ p ∈ indexedWords, p.2.2.length
  let derivPairs : Finset (Fin Φ.n × K) :=
    indexedWords.biUnion fun p => (ValuationWitnessHeightReduction.basicSubs Φ p.2.2 (ValuationWitnessHeightReduction.chartEval3 ξ σ p.1 p.2.1)).toFinset
  let S' : Finset (Fin Φ.n × K) := derivPairs.filter fun p => Φ.D p.1 p.2 ≠ 0
  let constants4 : Finset k := insert 1 (Finset.univ.biUnion constantsByIndex)
  obtain ⟨R, scaleFactor15, hR, hConstants5, hcons⟩ := ValuationWitnessHeightReduction.exists_uniform_place_bounds constants4
  let degreeCap : ℕ := 1 + ∑ b, choices b
  let pts : Finset K := Finset.univ.biUnion generatorsByIndex ∪ Finset.univ.image ξ ∪
    Finset.univ.biUnion (fun b => Finset.univ.image fun l => ξ l / ξ b) ∪
    Finset.univ.biUnion (fun b => Finset.univ.image fun i => ValuationWitnessHeightReduction.chartEval3 ξ σ b i) ∪
    derivPairs.biUnion fun p => {p.2, Φ.D p.1 p.2 / p.2, Φ.D p.1 p.2}
  have hUpper := hLocalAux2 k r ι ρ hρ ω K o ξ Φ {p // p ∈ S'} (fun β => β.1.2) (fun β => β.1.1)
    fun β => (Finset.mem_filter.1 β.2).2
  have hsum := importedLogForms.Small2.sum2 (P := fun _ => _) (Finset.range N) fun _ _ => hUpper
  refine ⟨N, hsum.mono pts 0 fun d => ⟨d * (Real.log (degreeCap * scaleFactor15) + Real.log R), ?_⟩⟩
  intro F _ _ hd z hz hk t ⟨T, ht⟩
  have hGeneratorsMem2 : ∀ b (hb : ξ b ≠ 0), ∀ g ∈ 𝒢 b hb, g ∈ z.A := fun b hb g hg =>
    hz g (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_biUnion.2 ⟨b, Finset.mem_univ _, by rw [show generatorsByIndex b = 𝒢 b hb from dif_pos hb]; exact hg⟩)))))
  have hRatiosMem : ∀ b l, ξ l / ξ b ∈ z.A := fun b l =>
    hz _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨b, Finset.mem_univ _, Finset.mem_image_of_mem (fun l => ξ l / ξ b) (Finset.mem_univ l)⟩))))
  have hCoordsMem4 : ∀ b i, ValuationWitnessHeightReduction.chartEval3 ξ σ b i ∈ z.A := fun b i =>
    hz _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨b, Finset.mem_univ _,
      Finset.mem_image_of_mem (fun i => ValuationWitnessHeightReduction.chartEval3 ξ σ b i) (Finset.mem_univ i)⟩)))
  have hDerivPairsMem : ∀ p ∈ derivPairs, p.2 ∈ z.A ∧ Φ.D p.1 p.2 / p.2 ∈ z.A ∧ Φ.D p.1 p.2 ∈ z.A := fun p hp =>
    ⟨hz _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨p, hp, by simp⟩)),
      hz _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨p, hp, by simp⟩)),
      hz _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨p, hp, by simp⟩))⟩
  have hIndexedWordsMem : ∀ b (hb : ξ b ≠ 0), ∀ y ∈ Y b hb, (b, y) ∈ indexedWords := fun b hb y hy =>
    Finset.mem_biUnion.2 ⟨b, Finset.mem_univ _, by
      rw [show yCell b = Y b hb from dif_pos hb]; exact Finset.mem_image_of_mem _ hy⟩
  have hBasicSubs : ∀ q ∈ indexedWords, ∀ p ∈ ValuationWitnessHeightReduction.basicSubs Φ q.2.2 (ValuationWitnessHeightReduction.chartEval3 ξ σ q.1 q.2.1),
      p ∈ derivPairs := fun q hq p hp => Finset.mem_biUnion.2 ⟨q, hq, List.mem_toFinset.2 hp⟩
  let φ : k →+* F :=
    { toFun := fun c => z.val (algebraMap k K c)
      map_one' := by rw [map_one, z.val_one2]
      map_mul' := fun a b => by rw [map_mul, z.mem_and_val_mul (hk a) (hk b)]
      map_zero' := by rw [map_zero, z.val_zero2]
      map_add' := fun a b => by rw [map_add, z.mem_and_val_add (hk a) (hk b)] }
  have key : ∀ (f : F → ℝ) (v : AbsoluteValue F ℝ), (∀ x, f x = v x) → ∀ μ : ℝ, 1 ≤ μ →
      (∀ c ∈ constants4, f (z.val (algebraMap k K c)) ≤ μ) →
      ∃ L : List {p // p ∈ S'}, L.length ≤ N ∧
        Real.log ((⨆ l, f (z.val (ξ l))) ^ e / ⨆ i, f (z.val (aeval ξ (σ i)))) ≤
          (L.map fun β => Real.log (f (z.val (Φ.D β.1.1 β.1.2 / β.1.2)))).sum + Real.log (degreeCap * μ) ∧
        (IsNonarchimedean v → Real.log ((⨆ l, f (z.val (ξ l))) ^ e / ⨆ i, f (z.val (aeval ξ (σ i)))) ≤
          (L.map fun β => Real.log (f (z.val (Φ.D β.1.1 β.1.2 / β.1.2)))).sum + Real.log μ) := by
    intro f v hf μ hμ hc
    obtain rfl : f = ⇑v := funext hf
    obtain ⟨b, -, hbmax⟩ := Finset.exists_max_image Finset.univ (fun l => v (z.val (ξ l))) Finset.univ_nonempty
    have hBase4 : v (z.val (ξ o)) = 1 := by rw [Φ.inChart.2.1, z.val_one2, map_one]
    have hNonneg6 : z.val (ξ b) ≠ 0 := fun h => by
      have := hbmax o (Finset.mem_univ _)
      rw [hBase4, h, map_zero] at this
      linarith
    have hScaleEq := ValuationWitnessHeightReduction.mem_of_val_ne_zero2 z hNonneg6
    have hXiAux2 : ξ b ≠ 0 := fun h => hNonneg6 (by rw [h, z.val_zero2])
    have hX := v.pos hNonneg6
    have hDivBound : ∀ l, v (z.val (ξ l / ξ b)) ≤ 1 := fun l => by
      have h := z.mem_and_val_mul (hRatiosMem b l) hScaleEq
      rw [div_mul_cancel₀ _ hXiAux2] at h
      have := hbmax l (Finset.mem_univ _)
      rw [h, map_mul] at this
      nlinarith
    have hcs : ∀ c ∈ cs b hXiAux2, v (z.val (algebraMap k K c)) ≤ μ := fun c hc' =>
      hc c (Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨b, Finset.mem_univ _, by
        rw [show constantsByIndex b = cs b hXiAux2 from dif_pos hXiAux2]; exact hc'⟩))
    obtain ⟨y, hMemFilter, hy1, hy2⟩ := hY b hXiAux2 F z (hGeneratorsMem2 b hXiAux2) hk v μ hμ hcs hDivBound
    have hq := hIndexedWordsMem b hXiAux2 y hMemFilter
    have hySpec2 := fun p hp => hDerivPairsMem p (hBasicSubs (b, y) hq p hp)
    have hValPermZero : z.val (ValuationWitnessHeightReduction.iteratedDeriv3 Φ y.2 (ValuationWitnessHeightReduction.chartEval3 ξ σ b y.1)) ≠ 0 := fun h => by
      rw [h, map_zero, mul_zero] at hy1
      linarith
    obtain ⟨hD, -, -⟩ := ValuationWitnessHeightReduction.telescope Φ z v y.2 _ hySpec2 hValPermZero
    have hMemS : ∀ p ∈ ValuationWitnessHeightReduction.basicSubs Φ y.2 (ValuationWitnessHeightReduction.chartEval3 ξ σ b y.1), p ∈ S' := fun p hp =>
      Finset.mem_filter.2 ⟨hBasicSubs (b, y) hq p hp, hD p hp⟩
    obtain ⟨L, hL⟩ := ValuationWitnessHeightReduction.exists_subtype_list_of_forall_mem _ hMemS
    have hListSum : (L.map fun β => Real.log (v (z.val (Φ.D β.1.1 β.1.2 / β.1.2)))).sum =
        ((ValuationWitnessHeightReduction.basicSubs Φ y.2 (ValuationWitnessHeightReduction.chartEval3 ξ σ b y.1)).map
          fun p => Real.log (v (z.val (Φ.D p.1 p.2 / p.2)))).sum := by
      rw [← hL, List.map_map]
      rfl
    refine ⟨L, ?_, ?_, ?_⟩
    · rw [← List.length_map (f := Subtype.val), hL, ValuationWitnessHeightReduction.basic_subs_length]
      exact Finset.single_le_sum (f := fun p : Fin (r + 1) × (ι' × List (Fin Φ.n)) => p.2.2.length)
        (fun _ _ => Nat.zero_le _) hq
    · rw [hListSum]
      have hSizeBound : (M b hXiAux2 : ℝ) ≤ degreeCap := by
        have h1 := Finset.single_le_sum (f := choices) (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
        rw [show choices b = M b hXiAux2 from dif_pos hXiAux2] at h1
        have : M b hXiAux2 ≤ degreeCap := by show M b hXiAux2 ≤ 1 + ∑ b, choices b; omega
        exact_mod_cast this
      have hpos : 0 < (M b hXiAux2 : ℝ) * μ := by
        by_contra h
        push_neg at h
        nlinarith [v.pos hValPermZero]
      have := ValuationWitnessHeightReduction.log_ratio_le_sum_log_derivatives Φ σ hσ z v b (fun l => hbmax l (Finset.mem_univ l)) hNonneg6 y (hCoordsMem4 b y.1)
        hySpec2 hy1
      have hlog : Real.log ((M b hXiAux2 : ℝ) * μ) ≤ Real.log ((degreeCap : ℝ) * μ) :=
        Real.log_le_log hpos (mul_le_mul_of_nonneg_right hSizeBound (by linarith))
      linarith
    · intro hnon
      rw [hListSum]
      exact ValuationWitnessHeightReduction.log_ratio_le_sum_log_derivatives Φ σ hσ z v b (fun l => hbmax l (Finset.mem_univ l)) hNonneg6 y (hCoordsMem4 b y.1)
        hySpec2 (hy2 hnon)
  have hinf : ∀ v : InfinitePlace F, ∃ L : List {p // p ∈ S'}, L.length ≤ N ∧
      Real.log ((⨆ l, v (z.val (ξ l))) ^ e / ⨆ i, v (z.val (aeval ξ (σ i)))) ≤
        (L.map fun β => Real.log (v (z.val (Φ.D β.1.1 β.1.2 / β.1.2)))).sum + Real.log (degreeCap * scaleFactor15) := fun v =>
    let ⟨L, hL, h1, _⟩ := key v v.1 (fun _ => rfl) scaleFactor15 hConstants5 fun c hc => (hcons F φ).2 v c hc
    ⟨L, hL, h1⟩
  have hfin : ∀ w : FinitePlace F, ∃ L : List {p // p ∈ S'}, L.length ≤ N ∧
      Real.log ((⨆ l, w (z.val (ξ l))) ^ e / ⨆ i, w (z.val (aeval ξ (σ i)))) ≤
        (L.map fun β => Real.log (w (z.val (Φ.D β.1.1 β.1.2 / β.1.2)))).sum - Real.log (w (R : F)) := by
    intro w
    have hPos2 : 0 < w (R : F) := FinitePlace.pos_iff.2 (Nat.cast_ne_zero.2 hR.ne')
    have hR1 : w (R : F) ≤ 1 := by
      have := (hcons F φ).1 w 1 (Finset.mem_insert_self _ _)
      rwa [map_one, map_one, one_mul] at this
    obtain ⟨L, hL, -, h2⟩ := key w w.1 (fun _ => rfl) (1 / w (R : F)) (by rw [le_div_iff₀ hPos2]; linarith)
      (fun c hc => by rw [le_div_iff₀ hPos2]; exact (hcons F φ).1 w c hc)
    refine ⟨L, hL, ?_⟩
    have := h2 fun x y => w.add_le x y
    rwa [one_div, Real.log_inv, ← sub_eq_add_neg] at this
  choose intLattice haAux2 using hinf
  choose ExtendedLabel hLUpper using hfin
  let rankIndex : Option {p // p ∈ S'} → F := fun β => β.elim 1 fun β => z.val (Φ.D β.1.1 β.1.2 / β.1.2)
  let upperUnit : Option {p // p ∈ S'} → Unit → F := fun β _ => β.elim 1 fun β => z.val β.1.2
  let a : ℕ → InfinitePlace F → Option {p // p ∈ S'} := fun s v => (intLattice v)[s]?
  let scaleK : ℕ → FinitePlace F → Option {p // p ∈ S'} := fun s w => if w ∈ T then (ExtendedLabel w)[s]? else none
  let fs : ℕ → ℝ := fun s => ArithmeticCore.V.placeLogSum rankIndex upperUnit (a s) (scaleK s)
  refine ⟨∑ s ∈ Finset.range N, fs s, ⟨fs, fun s _ => ⟨a s, scaleK s, rfl⟩, le_rfl⟩, ?_⟩
  have hs : ∀ s, ∑ v : InfinitePlace F, (v.mult : ℝ) *
        (((intLattice v)[s]?).map fun β => Real.log (v (z.val (Φ.D β.1.1 β.1.2 / β.1.2)))).getD 0 +
      ∑ w ∈ T, ((((ExtendedLabel w)[s]?).map fun β => Real.log (w (z.val (Φ.D β.1.1 β.1.2 / β.1.2)))).getD 0 -
        (((ExtendedLabel w)[s]?).map fun _ => Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)).getD 0) ≤ fs s := by
    intro s
    simp only [fs, ArithmeticCore.V.placeLogSum]
    refine add_le_add (le_of_eq (Finset.sum_congr rfl fun v _ => ?_)) ?_
    · congr 1
      cases h : (intLattice v)[s]? <;> simp [a, rankIndex, h]
    · rw [finsum_eq_sum_of_support_subset _ (s := T) ?_]
      · refine Finset.sum_le_sum fun w hw => ?_
        have hLogNonneg9 := Real.log_natCast_nonneg (Ideal.absNorm w.maximalIdeal.asIdeal)
        cases h : (ExtendedLabel w)[s]? with
        | none => simp [scaleK, hw, h, rankIndex, upperUnit]
        | some β =>
          simp only [scaleK, if_pos hw, h, rankIndex, upperUnit, Option.map_some, Option.getD_some, Option.elim_some]
          split_ifs <;> linarith
      · refine Function.support_subset_iff'.2 fun w hT => ?_
        simp only [scaleK, if_neg (show w ∉ T from hT)]
        simp only [rankIndex, upperUnit, Option.elim_none, map_one, Real.log_one, ne_eq, not_true_eq_false, exists_const,
          if_false, sub_zero]
  have e1 : ∑ s ∈ Finset.range N, ∑ v : InfinitePlace F, (v.mult : ℝ) *
        (((intLattice v)[s]?).map fun β => Real.log (v (z.val (Φ.D β.1.1 β.1.2 / β.1.2)))).getD 0 =
      ∑ v : InfinitePlace F, (v.mult : ℝ) *
        ((intLattice v).map fun β => Real.log (v (z.val (Φ.D β.1.1 β.1.2 / β.1.2)))).sum := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ => by rw [← Finset.mul_sum, ValuationWitnessHeightReduction.sum_getD_eq_sum_map _ _ (haAux2 v).1]
  have e2 : ∑ s ∈ Finset.range N, ∑ w ∈ T,
        ((((ExtendedLabel w)[s]?).map fun β => Real.log (w (z.val (Φ.D β.1.1 β.1.2 / β.1.2)))).getD 0 -
          (((ExtendedLabel w)[s]?).map fun _ => Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)).getD 0) =
      ∑ w ∈ T, (((ExtendedLabel w).map fun β => Real.log (w (z.val (Φ.D β.1.1 β.1.2 / β.1.2)))).sum -
        (ExtendedLabel w).length * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_sub_distrib, ValuationWitnessHeightReduction.sum_getD_eq_sum_map _ _ (hLUpper w).1,
      ValuationWitnessHeightReduction.sum_getD_eq_sum_map _ _ (hLUpper w).1]
    simp
  have hPlaceSum2 : ∑ v : InfinitePlace F, (v.mult : ℝ) *
        ((intLattice v).map fun β => Real.log (v (z.val (Φ.D β.1.1 β.1.2 / β.1.2)))).sum +
      ∑ w ∈ T, (((ExtendedLabel w).map fun β => Real.log (w (z.val (Φ.D β.1.1 β.1.2 / β.1.2)))).sum -
        (ExtendedLabel w).length * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) ≤ ∑ s ∈ Finset.range N, fs s := by
    rw [← e1, ← e2, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun s _ => hs s
  have hMult : ∑ v : InfinitePlace F, (v.mult : ℝ) = d := by
    rw [← hd]
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hI : ∑ v : InfinitePlace F, (v.mult : ℝ) *
        Real.log ((⨆ l, v (z.val (ξ l))) ^ e / ⨆ i, v (z.val (aeval ξ (σ i)))) ≤
      ∑ v : InfinitePlace F, (v.mult : ℝ) *
        ((intLattice v).map fun β => Real.log (v (z.val (Φ.D β.1.1 β.1.2 / β.1.2)))).sum + d * Real.log (degreeCap * scaleFactor15) := by
    rw [← hMult, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun v _ => by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (haAux2 v).2 (Nat.cast_nonneg _)
  have hF : ∑ w ∈ T, (Real.log ((⨆ l, w (z.val (ξ l))) ^ e / ⨆ i, w (z.val (aeval ξ (σ i)))) -
        N * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) ≤
      ∑ w ∈ T, (((ExtendedLabel w).map fun β => Real.log (w (z.val (Φ.D β.1.1 β.1.2 / β.1.2)))).sum -
        (ExtendedLabel w).length * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) +
      ∑ w ∈ T, -Real.log (w (R : F)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun w _ => ?_
    have h1 := (hLUpper w).2
    have h2 : ((ExtendedLabel w).length : ℝ) * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤
        N * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (hLUpper w).1) (Real.log_natCast_nonneg _)
    linarith
  have hCoeffSumBound := ValuationWitnessHeightReduction.sum_neg_log_finite_place_nat_cast_le hR T
  rw [hd] at hCoeffSumBound
  have hc0 : 0 ≤ Real.log (degreeCap * scaleFactor15) + Real.log R := by
    have h1 : (1 : ℝ) ≤ degreeCap := by exact_mod_cast (show 1 ≤ degreeCap by omega)
    have := Real.log_nonneg (one_le_mul_of_one_le_of_one_le h1 hConstants5)
    linarith [Real.log_natCast_nonneg R]
  have hLBound2 := importedLogForms.one_le_one_add_log_abs_discr2 F
  have hlast : (d : ℝ) * (Real.log (degreeCap * scaleFactor15) + Real.log R) ≤
      d * (Real.log (degreeCap * scaleFactor15) + Real.log R) * (1 + Real.log |(discr F : ℝ)|) :=
    le_mul_of_one_le_right (mul_nonneg (Nat.cast_nonneg d) hc0) hLBound2
  rw [ht]
  nlinarith [hI, hF, hPlaceSum2, hCoeffSumBound, hlast]

end ArithmeticResults.LogCotangent2
