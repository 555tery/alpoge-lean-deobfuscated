/- Reading edition
Gathers factorial growth bounds, monotonicity of regularity and height conductor
predicates, nonnegative heights and finite support sums over places, then assembles a
global height bound.
-/

import P.GeometricBounds.C.ConeHeightDescentRequirements
import P.GeometricBounds.S.SpecializedFrameHeightsAndDiscriminants
import P.Vojta.B.BoundedIntegerPolynomialClosure

noncomputable section

namespace ArithmeticCore.MilnorWood2.Cone
open MvPolynomial NumberField Height Module Real ArithmeticCore.V.Vojta CombinedExplicitBoundsForm ArithmeticModel

private theorem double_add_two_and_sq_le_growth {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : b + b + 2 ≤ G b ∧ b * b ≤ G b := by
  have h1 : (b + 2) ^ 2 ≤ G b := (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)
  constructor <;> nlinarith

private theorem factorial_le_growth3 {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : b.factorial ≤ G b :=
  (Nat.factorial_le_pow b).trans ((Nat.pow_le_pow_left (by omega) b).trans
    ((Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)))

private theorem iterate_le_lift_of_le_ninety_nine6 {G G' : ℕ → ℕ} (hL : Lift G G') {k : ℕ} (hk : k ≤ 99) (s : ℕ) : G^[k] s ≤ G' s :=
  (hL.1.1.monotone_iterate_of_le_map (by have := double_add_two_and_sq_le_growth hL.1 s; omega) hk).trans (hL.2 s)

private theorem algOfSize_mono55 {g g' : ℕ} {ι K : Type} [CommRing K] {y : ι → K} {x : K} (h : g ≤ g')
    (hx : AlgOfSize2 g y x) : AlgOfSize2 g' y x := by
  obtain ⟨H, hH, ⟨hd, hc⟩, hz⟩ := hx
  exact ⟨H, hH, ⟨hd.trans h, hc.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hz⟩

private theorem forGenericSequence_antitone2 {n : ℕ} {X : DifferentialField n} {E : Type} [Field E] {z :
    ScaledPoint X.K E} {e e' : ℕ} (h : e ≤ e')
    (hz : X.ContainsElementsOfSize z e') : X.ContainsElementsOfSize z e :=
  fun f hf => hz f (algOfSize_mono55 h hf)

private theorem graded_family_mono10 {n r : ℕ} {X : DifferentialField n} {s s' : ℕ} {e : Fin r →
    X.K} (h : s ≤ s') (he : X.StructuralData s e) :
    X.StructuralData s' e :=
  ⟨he.1.trans h, fun i => algOfSize_mono55 h (he.2 i)⟩

private theorem over_mono {n : ℕ} {X : DifferentialField n} {F E : Type} [Field F] [Field E] [Algebra F E] {z : ScaledPoint X.K E}
    {s s' : ℕ} (h : s ≤ s') (hz : X.Over z F s) : X.Over z F s' := by
  obtain ⟨hn, hτ, r, w, hw, hgen, hadj⟩ := hz
  exact ⟨hn.trans h, hτ, r, w, graded_family_mono10 h hw, hgen, hadj⟩

private theorem point_expansion_of_over {n : ℕ} {X : DifferentialField n} {F E : Type} [Field F] [Field E]
    [Algebra F E] {z : ScaledPoint X.K E}
    {s s' : ℕ} (h : s ≤ s') (hz : X.Over z F s) : HasBoundedFieldGenerators s' X.τ := by
  obtain ⟨hn, -, r, w, ⟨hr, hw⟩, hgen, -⟩ := hz
  exact ⟨X.basis.1, hn.trans h, r, hr.trans h, w, fun l => algOfSize_mono55 h (hw l), hgen⟩

private theorem bounded_local_witness_mono {n : ℕ} {X : DifferentialField n} {E : Type} [Field E] [NumberField E]
    {P : ∀ {r : ℕ}, (Fin r → X.K) → ℕ → X.K → Prop} {val : X.K → E} {w : IndexSet E} {s s' m : ℕ} {b : X.K}
    (h : s ≤ s') (hb : X.HasBoundedLocalWitness P val w s m b) : X.HasBoundedLocalWitness P val w s' m b := by
  obtain ⟨hNonneg6, hbs, r, t, ht, hSlotAdd, hP⟩ := hb
  exact ⟨hNonneg6, algOfSize_mono55 h hbs, r, t, graded_family_mono10 h ht, hSlotAdd, hP⟩

private theorem regular_at_mono {n : ℕ} {X : DifferentialField n} {F E : Type} [Field F] [Field E] [NumberField E] [Algebra F E]
    {z : ScaledPoint X.K E} {v : FinitePlace E} {s s' m : ℕ} {b : X.K} (h : s ≤ s') (hb : X.HasFinitePlaceModel z F v s m b) :
    X.HasFinitePlaceModel z F v s' m b := by
  obtain ⟨Y, ι, r, w, b', hι, hw, hgen, hAgreement, hb', hat⟩ := hb
  exact ⟨Y, ι, r, w, b', hι, graded_family_mono10 h hw, hgen, hAgreement, hb', bounded_local_witness_mono h hat⟩

private theorem alg_of_size_of_regular_at (hM : CoordinateFieldEmbeddingFacts) {n : ℕ} {X : DifferentialField n}
    {F E : Type} [Field F] [Field E]
    [NumberField E] [Algebra F E] {z : ScaledPoint X.K E} {v : FinitePlace E} {s m : ℕ} {b : X.K}
    (hb : X.HasFinitePlaceModel z F v s m b) : AlgOfSize2 s X.τ b := by
  obtain ⟨Y, ι, -, -, b', hι, -, -, -, rfl, hat⟩ := hb
  exact (((hM n X).1 Y ι hι).2.2.1 s b').2 hat.2.1

private theorem alg_of_size_two_param {n : ℕ} (X : DifferentialField n) (l : Fin n) : AlgOfSize2 2 X.τ (X.τ l) := by
  have hX : ∀ i, Bounded2 1 (MvPolynomial.X i : MvPolynomial (Option (Fin n)) ℤ) :=
    (polynomial_bound_properties2 (Option (Fin n)) (Option (Fin n)) 1 1 0 0).2.2.1
  have hneg := (polynomial_bound_properties2 (Option (Fin n)) (Option (Fin n)) 1 1 (MvPolynomial.X (some l)) 0).2.2.2.2.1 (hX _)
  have hsum := (polynomial_bound_properties2 (Option (Fin n)) (Option (Fin n)) 1 1 (MvPolynomial.X none)
    (-MvPolynomial.X (some l))).2.2.2.2.2.1 (hX none) hneg
  refine ⟨MvPolynomial.X none - MvPolynomial.X (some l), ?_, by rw [sub_eq_add_neg]; exact hsum, by simp⟩
  exact sub_ne_zero.mpr ((MvPolynomial.X_injective (R := ℤ)).ne (by simp))

private theorem place_norm_one3 {E : Type} [Field E] [NumberField E] (w : IndexSet E) : w.norm 1 = 1 := by
  cases w <;> simp [IndexSet.norm]

private theorem parameter_log_height_nonneg (hP : ProductFormulaProperties) {n : ℕ} {X : DifferentialField n}
    {E : Type} [Field E] [NumberField E]
    (z : ScaledPoint X.K E) : 0 ≤ X.parameterLogHeight z := by
  have hx1 : (Fin.cons 1 (z.val ∘ X.τ) : Fin (n + 1) → E) ≠ 0 := fun h => by
    have := congrFun h 0
    simp at this
  unfold DifferentialField.parameterLogHeight
  rw [(hP E).2.2.2.2 (Fin (n + 1)) _ hx1]
  refine finsum_nonneg fun w => Real.log_nonneg ?_
  have h0 : w.norm ((Fin.cons 1 (z.val ∘ X.τ) : Fin (n + 1) → E) 0) = 1 := by simp [place_norm_one3]
  exact h0 ▸ le_ciSup (f := fun i => w.norm ((Fin.cons 1 (z.val ∘ X.τ) : Fin (n + 1) → E) i))
    (Set.finite_range _).bddAbove 0

private theorem unit_edge_nonneg_and_le {n : ℕ} {X : DifferentialField n} {E : Type} [Field E] [NumberField E]
    {z : ScaledPoint X.K E} {w : IndexSet E}
    {m : ℕ} {b : X.K} {c : ℝ} (hc0 : 0 ≤ c) (hb : log (w.norm (z.val b)) ≤ c)
    (hτ : ∀ l, log (w.norm (z.val (X.τ l))) ≤ c) : 0 ≤ X.unitEdge z w m b ∧ X.unitEdge z w m b ≤ (1 + 2 * m * n) * c := by
  have hpos : ∀ x : ℝ, log x ≤ c → log⁺ x ≤ c := fun x hx => by
    rw [Real.posLog_def]
    exact max_le hc0 hx
  have h2 : ∑ l, log⁺ (w.norm (z.val (X.τ l))) ≤ n * c := by
    calc _ ≤ ∑ _l : Fin n, c := Finset.sum_le_sum fun l _ => hpos _ (hτ l)
      _ = n * c := by simp
  have h3 : 0 ≤ ∑ l, log⁺ (w.norm (z.val (X.τ l))) := Finset.sum_nonneg fun _ _ => Real.posLog_nonneg
  have h1 := hpos _ hb
  have hm : (0 : ℝ) ≤ 2 * m := by positivity
  unfold DifferentialField.unitEdge
  constructor
  · have := mul_nonneg hm h3
    linarith [Real.posLog_nonneg (x := w.norm (z.val b))]
  · have := mul_le_mul_of_nonneg_left h2 hm
    linarith

private theorem support_const_mul_finite {α : Type} {f : α → ℝ} (r : ℝ) (h : f.support.Finite) :
    (fun a => r * f a).support.Finite :=
  h.subset fun a ha h0 => ha (by simp only [h0, mul_zero])

private theorem finsum_sum_elim_zero_left {α β : Type} {c : β → ℝ} (hc : c.support.Finite) :
    ∑ᶠ w : α ⊕ β, Sum.elim (fun _ => (0 : ℝ)) c w = ∑ᶠ v, c v := by
  rw [finsum_eq_sum c hc, finsum_eq_sum_of_support_subset _ (s := hc.toFinset.map Function.Embedding.inr) ?_]
  · rw [Finset.sum_map]
    rfl
  · rintro (a | v) h
    · simp at h
    · simpa using h

theorem height_bound_assembly3 : GlobalSumFromLocalFrameBounds := by
  intro hP hM hB G G' hL hBControl hNormLe7 hG3 hSBasic s
  have hG := hL.1
  set s₁ := s + 2 with hs₁
  set s₂ := 2 * (1 + 2 * (s * s)) * G s₁ with hs₂
  set s₃ := G s₂ with hs₃
  have hb := double_add_two_and_sq_le_growth hG
  set a₁ := G s with ha₁
  set a₂ := G a₁ with ha₂
  set a₃ := G a₂ with ha₃
  set a₄ := G a₃ with haFour
  set a₅ := G a₄ with hColBound
  set a₆ := G a₅ with haSix
  set a₇ := G a₆ with hRowBound2
  set a₈ := G a₇ with hEntryBound9
  have h₀ := hb s
  have h₁ := hb a₁
  have h₂ := hb a₂
  have h₃ := hb a₃
  have h₆ := hb a₆
  have h₇ := hb a₇
  have h₈ := hb a₈
  have hA : s₁ + 2 ≤ G s₁ := by have := hb s₁; omega
  have e2 : G s₁ ≤ a₂ := hG.1 (by omega)
  have hk : 2 * (1 + 2 * (s * s)) ≤ a₃ := by omega
  have routing_cost_le_q_mul_overflow : s₂ ≤ a₄ := (Nat.mul_le_mul hk (e2.trans (by omega))).trans h₃.2
  have overflow_le_bucket_capacity : s₃ ≤ a₅ := hG.1 routing_cost_le_q_mul_overflow
  have H_succ_le_two_pow_b : G s₃ ≤ a₆ := hG.1 overflow_le_bucket_capacity
  have hFactorialLe4 : (G s₂).factorial ≤ a₆ := (factorial_le_growth3 hG s₃).trans H_succ_le_two_pow_b
  have hBC : s₂ + 2 ≤ s₃ := by have := hb s₂; omega
  have hAB : G s₁ ≤ s₂ := Nat.le_mul_of_pos_left _ (by positivity)
  have hsa : s ≤ a₆ := by
    have := hb a₄; have := hb a₅; omega
  have b_le_T : s * G s₃ ≤ G a₆ := (Nat.mul_le_mul hsa H_succ_le_two_pow_b).trans h₆.2
  have hSqLeG : s * s ≤ G a₆ := (Nat.mul_le_mul hsa hsa).trans h₆.2
  have hEight4 : s * s * ((G s₂).factorial + s) ≤ G a₇ := (Nat.mul_le_mul hSqLeG (by omega)).trans h₇.2
  have hStep2 : s * G s₃ + s * s * ((G s₂).factorial + s) + s ≤ G a₈ := by omega
  have hC : s * G s₃ + s * s * ((G s₂).factorial + s) + s ≤ G' s := hStep2.trans (iterate_le_lift_of_le_ninety_nine6 hL (k :=
      9) (by norm_num) s)
  have hGsOneLe : G s₁ ≤ G' s := e2.trans (iterate_le_lift_of_le_ninety_nine6 hL (k := 2) (by norm_num) s)
  have hGsTwo : G s₂ ≤ G' s := overflow_le_bucket_capacity.trans (iterate_le_lift_of_le_ninety_nine6 hL (k := 5) (by norm_num) s)
  have hGsThreeLe : G s₃ ≤ G' s := H_succ_le_two_pow_b.trans (iterate_le_lift_of_le_ninety_nine6 hL (k := 6) (by norm_num) s)
  refine ⟨(G s₂).factorial, Nat.factorial_dvd_factorial (by omega), ?_⟩
  intro n m X F E _ _ _ _ _ _ z S b hO hm0 hms hd hz hFinite5 hbFinite hinf hfin
  set N := (G s₂).factorial with hN
  have hn : n ≤ s := hO.1
  have hz₁ : X.ContainsElementsOfSize z (G s₁) := forGenericSequence_antitone2 hGsOneLe hz
  have hz₂ : X.ContainsElementsOfSize z (G s₂) := forGenericSequence_antitone2 hGsTwo hz
  have hThirdBound4 : X.ContainsElementsOfSize z (G s₃) := forGenericSequence_antitone2 hGsThreeLe hz
  have hExpansion24 : HasBoundedFieldGenerators s₂ X.τ := point_expansion_of_over (by omega) hO
  have hExpansionThree : HasBoundedFieldGenerators s₃ X.τ := point_expansion_of_over (by omega) hO
  obtain ⟨c, hSupport24, hc, hSumNonneg24⟩ := hB F E S N hFinite5 (Nat.factorial_pos _)
  obtain ⟨cP2, hcPMem, hcPBound, hGenCond⟩ := hBControl s₁ n X E z (by omega) hz₁
  have hbs : ∀ w, AlgOfSize2 s X.τ (b w) := by
    rintro (v | v)
    · exact (hinf v).2.1
    · by_cases h : v ∈ four_point_height_bound E S ∨ v (N : E) ≠ 1
      · exact ((hfin v).1 h).2.1
      · push Not at h
        exact alg_of_size_of_regular_at hM ((hfin v).2 h.1 h.2)
  let P : IndexSet E → ℝ := fun w => X.unitEdge z w m (b w)
  let cc : IndexSet E → ℝ := Sum.elim (fun _ => 0) c
  let ℓ : IndexSet E → ℝ := fun w => (log (w.norm (z.val (b w))) - P w / (s₂ + 1)) / m - cc w
  have hGeneratedAux : ∀ w, 0 ≤ P w ∧ P w ≤ (1 + 2 * m * n) * cP2 w := fun w =>
    unit_edge_nonneg_and_le (hGenCond w).1 ((hGenCond w).2 _ (algOfSize_mono55 (by omega) (hbs w)))
      (fun l => (hGenCond w).2 _ (algOfSize_mono55 (by omega) (alg_of_size_two_param X l)))
  have hmPos : (0 : ℝ) < m := by exact_mod_cast hm0
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm0
  have hlog : ∀ w, X.HasBoundedLocalWitness X.HasDivisorialBound z.val w s m (b w) → cc w = w.logNorm2 →
      ∃ u, X.IsFrame2 s₃ u ∧ ℓ w ≤ X.localFrameContribution z w u + log (w.bound (factorialPNat s₃)) := by
    intro w hw hWeightLeFour
    obtain ⟨u, hu, hle⟩ := (hNormLe7 s₂ n m X (b w) E z w hExpansion24 (by omega) hz₂).1 (bounded_local_witness_mono (by omega) hw)
    refine ⟨u, hu, ?_⟩
    have hNonneg6 : 0 ≤ log (w.bound (factorialPNat s₃)) := Real.log_nonneg ((hP E).2.1 w _ 1).1
    have hmb : log (w.bound (factorialPNat s₃)) ≤ m * log (w.bound (factorialPNat s₃)) := le_mul_of_one_le_left hNonneg6 hm1
    have hP0 : 0 ≤ P w / (s₂ + 1) := div_nonneg (hGeneratedAux w).1 (by positivity)
    show (log (w.norm (z.val (b w))) - P w / (s₂ + 1)) / m - cc w ≤ _
    rw [hWeightLeFour, sub_le_iff_le_add, div_le_iff₀ hmPos]
    linarith
  have hfr : ∀ w, ∃ u, X.IsFrame2 s₃ u ∧ ℓ w ≤ X.localFrameContribution z w u + log (w.bound (factorialPNat s₃)) := by
    rintro (v | v)
    · exact hlog _ (hinf v) rfl
    · by_cases h : v ∈ four_point_height_bound E S ∨ v (N : E) ≠ 1
      · exact hlog _ ((hfin v).1 h) ((hc v).1 h)
      · push Not at h
        obtain ⟨u, c', hu, hc', hle⟩ := hG3 s₂ n m X (b (.inr v)) F E z v (over_mono (by omega) hO) (by omega) hz₂
          h.2 (regular_at_mono (by omega) ((hfin v).2 h.1 h.2))
        refine ⟨u, hu, ?_⟩
        have hcc : c' ≤ c v := by
          rcases hc' with ⟨rfl, hSqrtPos⟩ | hLogTwo2
          · exact (hc v).2.1 hSqrtPos
          · exact (hc v).2.2 c' hLogTwo2
        have hNonneg6 : 0 ≤ log (IndexSet.bound (.inr v : IndexSet E) (factorialPNat s₃)) := Real.log_nonneg ((hP E).2.1 _ _ 1).1
        have aut_preserves_and_inverse := mul_le_mul_of_nonneg_left hcc hmPos.le
        show (log (v (z.val (b (.inr v)))) - X.unitEdge z (.inr v) m (b (.inr v)) / (s₂ + 1)) / m - c v ≤ _
        rw [sub_le_iff_le_add, div_le_iff₀ hmPos]
        have := mul_nonneg hmPos.le hNonneg6
        linarith
  have hSupportCc : cc.support.Finite := (hSupport24.image Sum.inr).subset (by
    rintro (a | v) h
    · simp [cc] at h
    · exact ⟨v, h, rfl⟩)
  have hFiniteSupport3 : P.support.Finite := hcPMem.subset fun w hw h0 =>
    hw (le_antisymm (by simpa [h0] using (hGeneratedAux w).2) (hGeneratedAux w).1)
  have hSupportLogNorm : (fun w : IndexSet E => log (w.norm (z.val (b w)))).support.Finite :=
    hbFinite.subset fun w hw h1 => hw (by simp only [h1, Real.log_one])
  have hSupportFinite4 : ℓ.support.Finite := by
    refine ((hSupportLogNorm.union hFiniteSupport3).union hSupportCc).subset fun w hw => ?_
    by_contra hw'
    simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hw'
    obtain ⟨⟨h1, h2⟩, h3⟩ := hw'
    exact hw (by simp [ℓ, h1, h2, h3])
  have hMainBound := hSBasic s₃ n X E z hExpansionThree (by omega) hThirdBound4 ℓ hSupportFinite4 hfr
  have hDecomp : (fun w : IndexSet E => log (w.norm (z.val (b w)))) =
      fun w => (m : ℝ) * ℓ w + ((m : ℝ) * cc w + ((s₂ : ℝ) + 1)⁻¹ * P w) := by
    funext w
    simp only [ℓ]
    field_simp
    ring
  have hcc : ∑ᶠ w, cc w = ∑ᶠ v, c v := finsum_sum_elim_zero_left hSupport24
  have hsum : ∑ᶠ w : IndexSet E, log (w.norm (z.val (b w))) =
      m * ∑ᶠ w, ℓ w + (m * ∑ᶠ v, c v + ((s₂ : ℝ) + 1)⁻¹ * ∑ᶠ w, P w) := by
    rw [hDecomp, finsum_add_distrib (support_const_mul_finite _ hSupportFinite4)
        (((support_const_mul_finite _ hSupportCc).union (support_const_mul_finite _ hFiniteSupport3)).subset
          (Function.support_add _ _)),
      finsum_add_distrib (support_const_mul_finite _ hSupportCc) (support_const_mul_finite _ hFiniteSupport3),
      ← mul_finsum, ← mul_finsum, ← mul_finsum, hcc]
  have hh := parameter_log_height_nonneg hP z
  have hProdEq : ∑ᶠ w, P w ≤ (1 + 2 * m * n) * (G s₁ * (finrank ℚ E + X.parameterLogHeight z)) :=
    calc ∑ᶠ w, P w ≤ ∑ᶠ w, (1 + 2 * m * n : ℝ) * cP2 w :=
          finsum_le_finsum hFiniteSupport3 (support_const_mul_finite _ hcPMem) fun w => (hGeneratedAux w).2
      _ = (1 + 2 * m * n) * ∑ᶠ w, cP2 w := (mul_finsum _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hcPBound (by positivity)
  have hdr : (finrank ℚ E : ℝ) ≤ s := by exact_mod_cast hd
  have hOneLe3 : (m : ℝ) ≤ s := by exact_mod_cast hms
  have hEF : (finrank F E : ℝ) ≤ finrank ℚ E := by
    have : finrank F E ≤ finrank ℚ E := by
      rw [← Module.finrank_mul_finrank ℚ F E]
      exact Nat.le_mul_of_pos_left _ Module.finrank_pos
    exact_mod_cast this
  have f1 : (m : ℝ) * (X.parameterLogHeight z / (s₃ + 1)) ≤ X.parameterLogHeight z / 2 := by
    have h2 : 2 * G s₁ ≤ s₂ := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right 2 (by positivity))
    have h3 : (2 * s + 2 : ℝ) ≤ s₃ := by exact_mod_cast (by omega : 2 * s + 2 ≤ s₃)
    have h4 : (m : ℝ) / (s₃ + 1) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    calc (m : ℝ) * (X.parameterLogHeight z / (s₃ + 1)) = X.parameterLogHeight z * (m / (s₃ + 1)) := by ring
      _ ≤ X.parameterLogHeight z * (1 / 2) := mul_le_mul_of_nonneg_left h4 hh
      _ = X.parameterLogHeight z / 2 := by ring
  have f2 : ((s₂ : ℝ) + 1)⁻¹ * ((1 + 2 * m * n) * (G s₁ * (finrank ℚ E + X.parameterLogHeight z))) ≤
      (finrank ℚ E + X.parameterLogHeight z) / 2 := by
    have hk : (1 + 2 * m * n) * G s₁ * 2 ≤ s₂ := by
      have : m * n ≤ s * s := Nat.mul_le_mul hms hn
      calc (1 + 2 * m * n) * G s₁ * 2 = 2 * (1 + 2 * (m * n)) * G s₁ := by ring
        _ ≤ 2 * (1 + 2 * (s * s)) * G s₁ := Nat.mul_le_mul_right _ (by omega)
    have hk' : ((1 + 2 * m * n : ℝ)) * G s₁ * 2 ≤ s₂ + 1 := by
      have : (((1 + 2 * m * n) * G s₁ * 2 : ℕ) : ℝ) ≤ s₂ := by exact_mod_cast hk
      push_cast at this
      linarith
    have hDerivAux : (0 : ℝ) ≤ finrank ℚ E + X.parameterLogHeight z := by positivity
    rw [inv_mul_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right hk' hDerivAux
    linarith
  have hCombined3 : (m : ℝ) * G s₃ ≤ s * G s₃ := mul_le_mul_of_nonneg_right hOneLe3 (Nat.cast_nonneg _)
  have hConstraint : (m : ℝ) * (finrank ℚ E * (log N + log (finrank F E))) ≤ s * s * (N + s) := by
    have hLevelParam : log (N : ℝ) ≤ N := Real.log_le_self (Nat.cast_nonneg _)
    have hLogFinrankLe : log (finrank F E : ℝ) ≤ finrank F E := Real.log_le_self (Nat.cast_nonneg _)
    have hY : log (N : ℝ) + log (finrank F E) ≤ N + s := by linarith
    have hMulLe : (m : ℝ) * finrank ℚ E ≤ s * s := mul_le_mul hOneLe3 hdr (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    calc (m : ℝ) * (finrank ℚ E * (log N + log (finrank F E))) = (m * finrank ℚ E) * (log N + log (finrank F E)) := by
          ring
      _ ≤ (m * finrank ℚ E) * (N + s) := mul_le_mul_of_nonneg_left hY (by positivity)
      _ ≤ (s * s) * (N + s) := mul_le_mul_of_nonneg_right hMulLe (by positivity)
  have hCAux2 : (s : ℝ) * G s₃ + s * s * (N + s) + s ≤ G' s := by exact_mod_cast hC
  have g1 := mul_le_mul_of_nonneg_left hMainBound hmPos.le
  have g2 : (m : ℝ) * ∑ᶠ v, c v ≤ m * (finrank F E * (primeSum2 S + log |(discr F : ℝ)|) +
      finrank ℚ E * (log N + log (finrank F E)) - log |(discr E : ℝ)|) :=
    mul_le_mul_of_nonneg_left (by linarith) hmPos.le
  have hComp10 := mul_le_mul_of_nonneg_left hProdEq (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ s₂ + 1))
  rw [hsum]
  linarith

end ArithmeticCore.MilnorWood2.Cone
