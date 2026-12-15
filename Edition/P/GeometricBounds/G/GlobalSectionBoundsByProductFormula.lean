/- Reading edition
Combines specialization and global logarithmic estimates with the product formula to
cancel a common nonzero factor and bound a weighted sum over places.
-/

import P.GeometricBounds.C.ConeHeightDescentRequirements
import P.GeometricBounds.S.SpecializedFrameHeightsAndDiscriminants

noncomputable section

namespace ArithmeticCore.MilnorWood2.Cone
open MvPolynomial NumberField Height Module Real ArithmeticCore.V.Vojta CombinedExplicitBoundsForm ArithmeticModel

private lemma bounded_mono208 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded2 g P) :
    Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private lemma algOfSize_mono50 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize2 g y x) : AlgOfSize2 g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, bounded_mono208 h hb, he⟩

private lemma gradedFamily_mono5 {n r : ℕ} {X : DifferentialField n} {e : Fin r → X.K} {s s' : ℕ} (h : s ≤ s')
    (he : X.StructuralData s e) :
    X.StructuralData s' e :=
  ⟨he.1.trans h, fun i => algOfSize_mono50 h (he.2 i)⟩

private lemma hasPointExpansion_mono {K : Type} [Field K] [CharZero K] {n : ℕ} {z : Fin n → K} {g g' : ℕ} (h : g ≤ g')
    (hz : HasBoundedFieldGenerators g z) : HasBoundedFieldGenerators g' z := by
  obtain ⟨hi, hn, k, hk, w, hw, hg⟩ := hz
  exact ⟨hi, hn.trans h, k, hk.trans h, w, fun l => algOfSize_mono50 h (hw l), hg⟩

private lemma size_mono31 {Q : System} {s s' : ℕ} (h : s ≤ s') (hQ : Q.Size2 s) : Q.Size2 s' :=
  ⟨hQ.1.trans h, fun i => ⟨bounded_mono208 h (hQ.2 i).1,
    fun S => ⟨bounded_mono208 h ((hQ.2 i).2 S).1, bounded_mono208 h ((hQ.2 i).2 S).2⟩⟩⟩

private lemma locallyRealizable_mono8 {Q : System} {n : ℕ} {X : DifferentialField n} {x : Fin Q.N → X.K} {s s' : ℕ} (h : s ≤ s')
    (hx : Q.HasBoundedFrameAndFormRoots X s x) : Q.HasBoundedFrameAndFormRoots X s' x := by
  obtain ⟨hQ, homogeneous_eq_span_variable_pow, ⟨h1, h2, h3, h4, h5⟩, hz⟩ := hx
  refine ⟨size_mono31 h hQ, hasPointExpansion_mono h homogeneous_eq_span_variable_pow, ⟨h1, h2,
      h3.trans (by exact_mod_cast h), h4, h5⟩, fun w hw => ?_⟩
  obtain ⟨hf, hd⟩ := hz w hw
  exact ⟨gradedFamily_mono5 h hf, fun p hp => (hd p hp).imp fun a ha => ⟨algOfSize_mono50 h ha.1, ha.2⟩⟩

private lemma is_section_antitone_size {Q : System} {n : ℕ} {X : DifferentialField n} {x : Fin Q.N → X.K} {s s' m j L : ℕ} {f : X.K}
    (h : s' ≤ s) (hf : Q.HasScaledLocalRepresentations X x s m j L f) : Q.HasScaledLocalRepresentations X x s' m j L f := by
  intro p a ha hp has_transfer
  obtain ⟨h1, h2⟩ := hf p a ha hp (algOfSize_mono50 h has_transfer)
  exact ⟨fun r t ht hb => h1 r t (gradedFamily_mono5 h ht) hb, h2⟩

private lemma generic_sequence_antitone2 {n : ℕ} {X : DifferentialField n} {E : Type} [Field E] {z :
    ScaledPoint X.K E} {e e' : ℕ} (h : e' ≤ e)
    (hz : X.ContainsElementsOfSize z e) : X.ContainsElementsOfSize z e' :=
  fun f hf => hz f (algOfSize_mono50 h hf)

private lemma over_mono {n : ℕ} {X : DifferentialField n} {F E : Type} [Field F] [Field E] [Algebra F E] {z : ScaledPoint X.K E}
    {s s' : ℕ} (h : s ≤ s') (hz : X.Over z F s) : X.Over z F s' := by
  obtain ⟨hn, hWitness, r, w, hw, hg, ha⟩ := hz
  exact ⟨hn.trans h, hWitness, r, w, gradedFamily_mono5 h hw, hg, ha⟩

private lemma three_mul_add_one_le_growth4 {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : 3 * b + 1 ≤ G b := by
  have h1 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have := hG.2 b
  nlinarith

private lemma lift_iterate_bounds {G G' : ℕ → ℕ} (hG : Lift G G') {s s₁ k : ℕ} (hs₁ : s₁ ≤ G s) (hk : k ≤ G (s₁ + 1)) :
    G (s₁ + k + G (s₁ + 1)) ≤ G (G (s₁ + k + G (s₁ + 1))) ∧ G (G (s₁ + k + G (s₁ + 1))) ≤ G' s := by
  have hmono := hG.1.1
  have hle := three_mul_add_one_le_growth4 hG.1
  refine ⟨by have := hle (G (s₁ + k + G (s₁ + 1))); omega, ?_⟩
  have h1 : s₁ + 1 ≤ G (G s) := by have := hle (G s); omega
  have h2 : G (s₁ + 1) ≤ G (G (G s)) := hmono h1
  have h3 : G s ≤ G (G (G s)) := by have := hle (G s); have := hle (G (G s)); omega
  have h4 : s₁ + k + G (s₁ + 1) ≤ G (G (G (G s))) := by have := hle (G (G (G s))); omega
  have h5 : G (G (s₁ + k + G (s₁ + 1))) ≤ G (G (G (G (G (G s))))) := hmono (hmono h4)
  have h6 : G^[6] s ≤ G^[99] s := by
    have auxiliaryBlockCompatibility : id ≤ G := fun b => by have := hle b; simp only [id]; omega
    have := Function.id_le_iterate_of_id_le auxiliaryBlockCompatibility 93 (G^[6] s)
    rw [id, ← Function.iterate_add_apply] at this
    exact this
  exact h5.trans (h6.trans (hG.2 s))


private lemma ScaledPoint.val_of_mem14 {K F : Type} [Field K] [Field F] {z : ScaledPoint K F} {y : K} (h : y ∈ z.A) :
    z.val y = z.φ ⟨y, h⟩ := by
  simp [ScaledPoint.val, h]

private lemma ScaledPoint.val_mul37 {K F : Type} [Field K] [Field F] {z : ScaledPoint K F} {y y' : K} (h : y ∈ z.A)
    (h' : y' ∈ z.A) : z.val (y * y') = z.val y * z.val y' := by
  rw [ScaledPoint.val_of_mem14 (z.A.mul_mem h h'), ScaledPoint.val_of_mem14 h, ScaledPoint.val_of_mem14 h', ← map_mul]
  rfl

private lemma ScaledPoint.val_pow2 {K F : Type} [Field K] [Field F] {z : ScaledPoint K F} {y : K} (h : y ∈ z.A) (k : ℕ) :
    z.val (y ^ k) = z.val y ^ k := by
  rw [ScaledPoint.val_of_mem14 (z.A.pow_mem h k), ScaledPoint.val_of_mem14 h, ← map_pow]
  rfl

private lemma ScaledPoint.val_one2 {K F : Type} [Field K] [Field F] (z : ScaledPoint K F) : z.val 1 = 1 := by
  rw [ScaledPoint.val_of_mem14 z.A.one_mem, ← map_one z.φ]
  rfl

private lemma ScaledPoint.val_zero2 {K F : Type} [Field K] [Field F] (z : ScaledPoint K F) : z.val 0 = 0 := by
  rw [ScaledPoint.val_of_mem14 z.A.zero_mem, ← map_zero z.φ]
  rfl

private lemma System.pow_mem4 {Q : System} {K F : Type} [Field K] [Field F] {z : ScaledPoint K F} {x : Fin Q.N → K}
    {p : Fin Q.N} (h : x p ∈ z.A) : Q.pow x p ∈ z.A := by
  unfold System.pow
  split_ifs
  · exact z.A.pow_mem h _
  · exact z.A.zero_mem

private lemma System.val_pow2 {Q : System} {K F : Type} [Field K] [Field F] {z : ScaledPoint K F} {x : Fin Q.N → K}
    {p : Fin Q.N} (h : x p ∈ z.A) : z.val (Q.pow x p) = Q.pow (z.val ∘ x) p := by
  unfold System.pow
  split_ifs
  · exact ScaledPoint.val_pow2 h _
  · exact ScaledPoint.val_zero2 z

private lemma IndexSet.norm_pow7 (hPL : ProductFormulaProperties) {E : Type} [Field E] [NumberField E] (w : IndexSet E) (y : E) (k : ℕ) :
    w.norm (y ^ k) = w.norm y ^ k := by
  induction k with
  | zero =>
    have h₁ : w.norm 1 = w.norm 1 * w.norm 1 := by simpa using ((hPL E).1 w 1 1).1
    have h₂ : w.norm 1 ≠ 0 := fun h => one_ne_zero ((((hPL E).1 w 1 1).2.2.2.1).1 h)
    rw [pow_zero, pow_zero]
    exact mul_left_cancel₀ h₂ (by rw [mul_one, ← h₁])
  | succ k ih => rw [pow_succ, ((hPL E).1 w _ _).1, ih, pow_succ]

private lemma place_eq_one_of_dvd (hPL : ProductFormulaProperties) {E : Type} [Field E] [NumberField E] (v : FinitePlace E)
    {W N : ℕ} (hW : 0 < W) (hWBound2 : W ∣ N) (hN : v (N : E) = 1) : v (W : E) = 1 := by
  obtain ⟨c, rfl⟩ := hWBound2
  have hZeroTerm : ∀ y : E, v y = 0 ↔ y = 0 := fun y => ((hPL E).1 (Sum.inr v) y 0).2.2.2.1
  have hc : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h | h
    · subst h
      rw [mul_zero, Nat.cast_zero, (hZeroTerm 0).2 rfl] at hN
      exact absurd hN zero_ne_one
    · exact h
  have hGrowthAux3 := (hPL E).2.1 (Sum.inr v) ⟨W, hW⟩ ⟨c, hc⟩
  have hc1 := ((hPL E).2.1 (Sum.inr v) ⟨c, hc⟩ ⟨c, hc⟩).1
  have hb : IndexSet.bound (Sum.inr v : IndexSet E) (⟨W, hW⟩ * ⟨c, hc⟩) = 1 := by
    have he : (((⟨W, hW⟩ * ⟨c, hc⟩ : ℕ+) : ℕ) : E) = ((W * c : ℕ) : E) := rfl
    simp only [IndexSet.bound, IndexSet.norm]
    rw [he, hN, inv_one, max_self]
  rw [hGrowthAux3.2.1] at hb
  have hAux6 : IndexSet.bound (Sum.inr v : IndexSet E) ⟨W, hW⟩ = 1 := by nlinarith [hGrowthAux3.1]
  simp only [IndexSet.bound, IndexSet.norm, PNat.mk_coe] at hAux6
  have hpos : 0 < v (W : E) := lt_of_le_of_ne (((hPL E).1 (Sum.inr v) (W : E) 0).2.2.1)
    (fun h => (Nat.cast_ne_zero.2 hW.ne') ((hZeroTerm _).1 h.symm))
  have h₁ : v (W : E) ≤ 1 := (le_max_left _ _).trans hAux6.le
  have h₂ : (v (W : E))⁻¹ ≤ 1 := (le_max_right _ _).trans hAux6.le
  exact le_antisymm h₁ ((inv_le_one₀ hpos).1 h₂)

private lemma sum_log_places_le_of_height (hPL : ProductFormulaProperties) {E : Type} [Field E] [NumberField E]
    {k : ℕ} (P A : IndexSet E → E) (φ : E)
    (h : Fin (k + 1) → E) (T : Set (IndexSet E)) (L j : ℕ) (c : ℝ) (hT : T.Finite) (hP : ∀ w, P w ≠ 0)
    (hA : ∀ w, A w ≠ 0) (hφ : φ ≠ 0) (hh : h 0 = 1) (hle : ∀ (w : IndexSet E) i, w.norm (h i) ≤ w.norm (P w))
    (hout : ∀ w ∉ T, w.norm (P w) = 1 ∧ w.norm (A w) = 1) (hL : 1 ≤ L)
    (hV : ∑ᶠ w : IndexSet E, log (w.norm (P w ^ L * A w ^ j * φ)) ≤ c + logHeight h) :
    j * (∑ v : InfinitePlace E, v.mult * log (v (A (.inl v))) + ∑ᶠ v : FinitePlace E, log (v (A (.inr v)))) ≤ c := by
  have hPlaceLaws := hPL E
  have hmul : ∀ (w : IndexSet E) (x y : E), w.norm (x * y) = w.norm x * w.norm y := fun w x y => (hPlaceLaws.1 w x y).1
  have hpos : ∀ (w : IndexSet E) (x : E), x ≠ 0 → 0 < w.norm x := fun w x hx =>
    lt_of_le_of_ne (hPlaceLaws.1 w x x).2.2.1 (fun h' => hx ((hPlaceLaws.1 w x x).2.2.2.1.1 h'.symm))
  have hBase4 : ∀ w : IndexSet E, w.norm 1 = 1 := by
    intro w
    have h₁ := (hPlaceLaws.1 w 1 1).1
    rw [one_mul] at h₁
    exact (mul_left_cancel₀ (hpos w 1 one_ne_zero).ne' (by rw [mul_one]; exact h₁)).symm
  have hsplit : ∀ w : IndexSet E, log (w.norm (P w ^ L * A w ^ j * φ)) =
      L * log (w.norm (P w)) + j * log (w.norm (A w)) + log (w.norm φ) := by
    intro w
    have h₁ := hpos w _ (hP w)
    have h₂ := hpos w _ (hA w)
    have h₃ := hpos w _ hφ
    rw [hmul, hmul, IndexSet.norm_pow7 hPL, IndexSet.norm_pow7 hPL, Real.log_mul (by positivity) h₃.ne',
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  have hWeightAux : (Function.support fun w : IndexSet E => log (w.norm (P w))) ⊆ T := by
    intro w hw
    by_contra hTEstimate
    exact hw (by simp [(hout w hTEstimate).1])
  have haSpec : (Function.support fun w : IndexSet E => log (w.norm (A w))) ⊆ T := by
    intro w hw
    by_contra hTEstimate
    exact hw (by simp [(hout w hTEstimate).2])
  have he : (Function.support fun w : IndexSet E => log (w.norm φ)).Finite := by
    refine ((hPlaceLaws.2.2.1 φ hφ).1).subset fun w hw => ?_
    intro h₁
    exact hw (by simp [h₁])
  have hg : (Function.support fun w : IndexSet E => log (w.norm (P w))).Finite := hT.subset hWeightAux
  have ha : (Function.support fun w : IndexSet E => log (w.norm (A w))).Finite := hT.subset haSpec
  have h0 : h ≠ 0 := fun h₀ => by
    have := congrFun h₀ 0
    rw [hh] at this
    exact one_ne_zero this
  have hH : logHeight h = ∑ᶠ w : IndexSet E, log (⨆ i, w.norm (h i)) := hPlaceLaws.2.2.2.2 (Fin (k + 1)) h h0
  have hbdd : ∀ w : IndexSet E, BddAbove (Set.range fun i => w.norm (h i)) := fun w => (Set.finite_range _).bddAbove
  have hFinSupp4 : ∀ w : IndexSet E, 1 ≤ ⨆ i, w.norm (h i) := fun w => by
    have := le_ciSup (hbdd w) 0
    rwa [hh, hBase4] at this
  have hEvalBound7 : ∀ w : IndexSet E, log (⨆ i, w.norm (h i)) ≤ log (w.norm (P w)) := fun w =>
    Real.log_le_log (by linarith [hFinSupp4 w]) (ciSup_le fun i => hle w i)
  have hHNonneg : ∀ w : IndexSet E, 0 ≤ log (⨆ i, w.norm (h i)) := fun w => Real.log_nonneg (hFinSupp4 w)
  have hg0 : ∀ w : IndexSet E, 0 ≤ log (w.norm (P w)) := fun w => (hHNonneg w).trans (hEvalBound7 w)
  have hHs : (Function.support fun w : IndexSet E => log (⨆ i, w.norm (h i))).Finite := by
    refine hg.subset fun w hw => ?_
    intro h₁
    exact hw (le_antisymm ((hEvalBound7 w).trans_eq h₁) (hHNonneg w))
  have hSum16 : ∑ᶠ w : IndexSet E, log (⨆ i, w.norm (h i)) ≤ ∑ᶠ w : IndexSet E, log (w.norm (P w)) :=
    finsum_le_finsum hHs hg hEvalBound7
  have hLogSum : 0 ≤ ∑ᶠ w : IndexSet E, log (w.norm (P w)) := finsum_nonneg hg0
  have he0 : ∑ᶠ w : IndexSet E, log (w.norm φ) = 0 := (hPlaceLaws.2.2.1 φ hφ).2
  have hOff2 : ∀ (r : ℝ) (u : IndexSet E → ℝ), u.support.Finite → (Function.support fun w => r * u w).Finite :=
    fun r u hu => hu.subset (Function.support_mul_subset_right (fun _ => r) u)
  simp_rw [hsplit] at hV
  rw [finsum_add_distrib (((hOff2 _ _ hg).union (hOff2 _ _ ha)).subset (Function.support_add _ _)) he,
    finsum_add_distrib (hOff2 _ _ hg) (hOff2 _ _ ha),
    ← mul_finsum, ← mul_finsum, he0, hH] at hV
  have hLocalBound : ∑ᶠ w : IndexSet E, log (w.norm (P w)) ≤ L * ∑ᶠ w : IndexSet E, log (w.norm (P w)) := by
    have : (1 : ℝ) ≤ L := by exact_mod_cast hL
    nlinarith
  have hsum : ∑ᶠ w : IndexSet E, log (w.norm (A w)) =
      ∑ v : InfinitePlace E, v.mult * log (v (A (.inl v))) + ∑ᶠ v : FinitePlace E, log (v (A (.inr v))) := by
    rw [← finsum_mem_univ, ← Set.range_inl_union_range_inr,
      finsum_mem_union' Set.isCompl_range_inl_range_inr.disjoint (ha.subset Set.inter_subset_right)
        (ha.subset Set.inter_subset_right), finsum_mem_range Sum.inl_injective, finsum_mem_range Sum.inr_injective,
      finsum_eq_sum_of_fintype]
    congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    show log (v (A (.inl v)) ^ v.mult) = _
    rw [Real.log_pow]
  rw [← hsum]
  linarith

private lemma weighted_sum_bound_of_ratio {s t m j : ℕ} {d K C C' σ : ℝ} (htSpec : s + 1 ≤ t) (hMJ : t * m ≤ (t + 1) * j) (hj : 0 < j)
    (hd : 1 ≤ d) (hK : 0 ≤ K) (hC : C ≤ C') (hC' : 0 ≤ C') (h : j * σ ≤ m * (d * K) + C) :
    σ ≤ d * ((1 + 1 / (s + 1)) * K + C') := by
  have hEstimate20 : (s + 1) * m ≤ (s + 2) * j := by
    by_contra hc
    push Not at hc
    have h1 : (s + 1) * (t * m) ≤ (s + 1) * ((t + 1) * j) := Nat.mul_le_mul_left _ hMJ
    nlinarith
  have hs : (0 : ℝ) < s + 1 := by positivity
  have hjBound3 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hm : (m : ℝ) ≤ j * (1 + 1 / (s + 1)) := by
    have : ((s : ℝ) + 1) * m ≤ (s + 2) * j := by exact_mod_cast hEstimate20
    have e : (j : ℝ) * (1 + 1 / (s + 1)) = j * (s + 2) / (s + 1) := by field_simp; ring
    rw [e, le_div_iff₀ hs]
    linarith
  have hdAux2 : 0 ≤ d * K := mul_nonneg (by linarith) hK
  have h2 : (j : ℝ) * σ ≤ j * ((1 + 1 / (s + 1)) * (d * K) + C') := by
    have := mul_le_mul_of_nonneg_right hm hdAux2
    nlinarith
  have h3 : σ ≤ (1 + 1 / (s + 1)) * (d * K) + C' := le_of_mul_le_mul_left h2 (by linarith)
  nlinarith

theorem section_sum_bound_of_global_log_bound : ModelHeightFromLocalSectionBounds := by
  classical
  intro hPL hPIn G G' hLift2 hLiftAux15 finite_of_bound hVLoc hSections hLoc hSAux3 s n Q X F E _ _ _ _ _ _ z x S hQ hQF hR hOver5 hdeg
    hRepr2 hS hForms hGood
  have hR₀ := hR
  obtain ⟨hQs, homogeneous_eq_span_variable_pow, ⟨hPoint4, -, -, ⟨p₀, hpZeroSpec, hPointNeZero⟩, hτ⟩, hfm⟩ := hR
  obtain ⟨s₁, hss₁, hLiftBound4, hL4⟩ := hLoc s
  obtain ⟨m, j, L, f, hm, hj, hL, hfAux5, hProjSmooth, hfNeZero2, hFSize2, hSection⟩ :=
    hSections (s₁ + 1) n Q X x hQ hQF (locallyRealizable_mono8 (by omega) hR₀)
  have hSectionAtS : Q.HasScaledLocalRepresentations X x s₁ m j L f := is_section_antitone_size (by omega) hSection
  obtain ⟨s₂, hs₂⟩ : ∃ s₂, s₂ = s₁ + (j + L) + G (s₁ + 1) := ⟨_, rfl⟩
  obtain ⟨hHeightLe2, hHeightStep2⟩ := lift_iterate_bounds hLift2 hLiftBound4 (k := j + L) (by omega)
  rw [← hs₂] at hHeightLe2 hHeightStep2
  have hGsTwo : s₂ ≤ G s₂ := by have := three_mul_add_one_le_growth4 hLift2.1 s₂; omega
  have hGenericG : X.ContainsElementsOfSize z (G s₂) := generic_sequence_antitone2 (hHeightLe2.trans hHeightStep2) hRepr2
  have hGenericGG : X.ContainsElementsOfSize z (G (G s₂)) := generic_sequence_antitone2 hHeightStep2 hRepr2
  have hsLeS2 : s ≤ s₂ := by omega
  have hn : n ≤ s := homogeneous_eq_span_variable_pow.2.1
  have hW : Q.W ≤ s := by have := hQs.1; omega
  have hWNeZero : 0 < Q.W := hQ.weights.1
  have hbase : (Q.base, x) ∈ Q.forms2 x := (hQ.point X.K x hPoint4).1
  have hxs : ∀ p, AlgOfSize2 s X.τ (x p) := fun p => (hfm _ hbase).1.2 p
  have hfs₂ : AlgOfSize2 s₂ X.τ f := algOfSize_mono50 (by omega) hFSize2
  have hMemAlgebra : ∀ y, AlgOfSize2 s₂ X.τ y → y ∈ z.A := fun y hy => hGenericG y (algOfSize_mono50 hGsTwo hy)
  have hxA : ∀ p, x p ∈ z.A := fun p => hMemAlgebra _ (algOfSize_mono50 hsLeS2 (hxs p))
  have hValZero : ∀ y, y ≠ 0 → AlgOfSize2 s₂ X.τ y → z.val y ≠ 0 :=
    fun y hy hBoundE2 => ((hVLoc s₂ n X E z (by omega) hGenericG).2.1 y hy hBoundE2).1
  have hOneLePow5 : Q.pow x p₀ = 1 := by simp [System.pow, hpZeroSpec, hPointNeZero]
  have hValPowNeZero2 : ∀ p, Q.pow x p ≠ 0 → z.val (Q.pow x p) ≠ 0 := by
    intro p hp
    rw [System.val_pow2 (hxA p)]
    unfold System.pow at hp ⊢
    split_ifs at hp ⊢
    · rcases eq_or_ne (x p) 0 with h0 | h0
      · rw [h0] at hp
        rw [Function.comp_apply, h0, ScaledPoint.val_zero2]
        have hk : Q.W / (Q.wt p).toNat = 0 := by
          by_contra hk
          exact hp (zero_pow hk)
        rw [hk, pow_zero]
        exact one_ne_zero
      · exact pow_ne_zero _ (hValZero _ h0 (algOfSize_mono50 hsLeS2 (hxs p)))
    · exact absurd rfl hp
  have hNormZero2 : ∀ w : IndexSet E, w.norm 0 = 0 := fun w => ((hPL E).1 w 0 0).2.2.2.1.2 rfl
  have hPick : ∀ w : IndexSet E, ∃ p, Q.pow x p ≠ 0 ∧
      ∀ p', w.norm (z.val (Q.pow x p')) ≤ w.norm (z.val (Q.pow x p)) := by
    intro w
    obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun p => Q.pow x p ≠ 0)
      (fun p => w.norm (z.val (Q.pow x p))) ⟨p₀, by simp [hOneLePow5]⟩
    refine ⟨p, (Finset.mem_filter.1 hp).2, fun p' => ?_⟩
    by_cases hp' : Q.pow x p' = 0
    · rw [hp', ScaledPoint.val_zero2, hNormZero2]
      exact ((hPL E).1 w _ 0).2.2.1
    · exact hmax p' (by simp [hp'])
  choose p hp0 hp4 using hPick
  obtain ⟨N, hDivisibility3, hNProperty⟩ := hSAux3 (G s₂)
  have hWBound2 : Q.W ∣ N := (Nat.dvd_factorial hWNeZero (hW.trans (hsLeS2.trans hGsTwo))).trans hDivisibility3
  have hLocalEstimate6 := fun q (hq : Q.pow x q ≠ 0) => hL4 s₂ n m j L Q X F E z x f q hQ hR₀ hSectionAtS (by omega) hfNeZero2 hfs₂
    hGenericG hForms hq
  have hinf : ∀ v : InfinitePlace E, ∃ a, AlgOfSize2 s X.τ a ∧ Q.RationalPairAbove (z.val ∘ x) v.1 (z.val a) ∧
      X.HasBoundedLocalWitness X.HasDivisorialBound z.val (.inl v) (G s₂) m (Q.pow x (p (.inl v)) ^ L * a ^ j * f) :=
    fun v => (hLocalEstimate6 (p (.inl v)) (hp0 _)).1 v
  have hfin : ∀ v : FinitePlace E, ∃ a, AlgOfSize2 s X.τ a ∧ Q.RationalPairAbove (z.val ∘ x) v.1 (z.val a) ∧
      ((v ∈ four_point_height_bound E S ∨ v (N : E) ≠ 1) →
        X.HasBoundedLocalWitness X.HasDivisorialBound z.val (.inr v) (G s₂) m (Q.pow x (p (.inr v)) ^ L * a ^ j * f)) ∧
      (v ∉ four_point_height_bound E S → v (N : E) = 1 → X.HasFinitePlaceModel z F v (G s₂) m (Q.pow x (p
          (.inr v)) ^ L * a ^ j * f)) := by
    intro v
    obtain ⟨hlog, hreg⟩ := (hLocalEstimate6 (p (.inr v)) (hp0 _)).2 v
    by_cases hWitness : v ∉ four_point_height_bound E S ∧ v (N : E) = 1
    · obtain ⟨a, ha, hab, har⟩ := hreg (hGood v hWitness.1 (place_eq_one_of_dvd hPL v hWNeZero hWBound2 hWitness.2))
      exact ⟨a, ha, hab, fun h => h.elim (fun h' => absurd h' hWitness.1) (fun h' => absurd hWitness.2 h'),
        fun _ _ => har⟩
    · obtain ⟨a, ha, hab, haLe4⟩ := hlog
      exact ⟨a, ha, hab, fun _ => haLe4, fun h₁ h₂ => absurd ⟨h₁, h₂⟩ hWitness⟩
  choose hActive hSizeLeft3 hFirstVal hPlaceCond using hinf
  choose extendProfiles hSizeRight3 hSecondVal hValLeft hValRight using hfin
  let a : IndexSet E → X.K := Sum.elim hActive extendProfiles
  have haS : ∀ w, AlgOfSize2 s X.τ (a w) := fun w => by cases w <;> simp [a, hSizeLeft3, hSizeRight3]
  have ha0 : ∀ w, z.val (a w) ≠ 0 := fun w => by
    cases w with
    | inl v => exact (hFirstVal v).1
    | inr v => exact (hSecondVal v).1
  have hAbsLe : ∀ w, a w ∈ z.A := fun w => hMemAlgebra _ (algOfSize_mono50 hsLeS2 (haS w))
  let C : Set X.K := {y | y ≠ 0 ∧ AlgOfSize2 s₂ X.τ y}
  let B : IndependentParameterField := { K := X.K, τ := Fin n, y := X.τ, indep := X.basis.1 }
  have hC : C.Finite := ((finite_of_bound B s₂ (by simp [B]; omega)).1).subset fun y hy => hy.2
  let T : Set (IndexSet E) := ⋃ y ∈ C, {w : IndexSet E | w.norm (z.val y) ≠ 1}
  have hT : T.Finite := hC.biUnion fun y hy => ((hPL E).2.2.1 (z.val y) (hValZero y hy.1 hy.2)).1
  have hunit : ∀ w ∉ T, ∀ y, y ≠ 0 → AlgOfSize2 s₂ X.τ y → w.norm (z.val y) = 1 := by
    intro w hw y hy hBoundE2
    by_contra h
    exact hw (Set.mem_biUnion (x := y) ⟨hy, hBoundE2⟩ h)
  have hout : ∀ w ∉ T, w.norm (z.val (Q.pow x (p w))) = 1 ∧ w.norm (z.val (a w)) = 1 := by
    intro w hw
    refine ⟨?_, hunit w hw _ (fun h => ha0 w (by rw [h, ScaledPoint.val_zero2])) (algOfSize_mono50 hsLeS2 (haS w))⟩
    have hq := hp0 w
    rw [System.val_pow2 (hxA _)]
    unfold System.pow at hq ⊢
    split_ifs at hq ⊢
    · rw [IndexSet.norm_pow7 hPL]
      rcases eq_or_ne (x (p w)) 0 with h0 | h0
      · rw [h0] at hq
        rw [Function.comp_apply, h0, ScaledPoint.val_zero2]
        have hk : Q.W / (Q.wt (p w)).toNat = 0 := by
          by_contra hk
          exact hq (zero_pow hk)
        rw [hk, pow_zero]
      · rw [Function.comp_apply, hunit w hw _ h0 (algOfSize_mono50 hsLeS2 (hxs _)), one_pow]
    · exact absurd rfl hq
  have hfA : f ∈ z.A := hMemAlgebra f hfs₂
  let b : IndexSet E → X.K := fun w => Q.pow x (p w) ^ L * a w ^ j * f
  have hb : ∀ w, z.val (b w) = z.val (Q.pow x (p w)) ^ L * z.val (a w) ^ j * z.val f := by
    intro w
    have h₁ := z.A.pow_mem (System.pow_mem4 (hxA (p w))) L
    have h₂ := z.A.pow_mem (hAbsLe w) j
    rw [ScaledPoint.val_mul37 (z.A.mul_mem h₁ h₂) hfA, ScaledPoint.val_mul37 h₁ h₂, ScaledPoint.val_pow2 (System.pow_mem4 (hxA (p w))),
      ScaledPoint.val_pow2 (hAbsLe w)]
  have hbFinite : {w : IndexSet E | w.norm (z.val (b w)) ≠ 1}.Finite := by
    refine hT.subset fun w hw => ?_
    by_contra hTEstimate
    apply hw
    rw [hb w, ((hPL E).1 w _ _).1, ((hPL E).1 w _ _).1, IndexSet.norm_pow7 hPL, IndexSet.norm_pow7 hPL,
      (hout w hTEstimate).1, (hout w hTEstimate).2, hunit w hTEstimate f hfNeZero2 hfs₂]
    simp
  have hV := hNProperty n m X F E z S b (over_mono (by omega) hOver5) hm (by omega) (by omega) hGenericGG hS hbFinite
    (fun v => hPlaceCond v) (fun v => ⟨hValLeft v, hValRight v⟩)
  simp_rw [hb] at hV
  unfold DifferentialField.parameterLogHeight at hV
  have hKey5 := sum_log_places_le_of_height hPL (fun w => z.val (Q.pow x (p w))) (fun w => z.val (a w)) (z.val f)
    (Fin.cons 1 (z.val ∘ X.τ)) T L j
    (m * (finrank F E * (primeSum2 S + log |(discr F : ℝ)|)) + G (G s₂)) hT (fun w => hValPowNeZero2 _ (hp0 w)) ha0
    (hValZero f hfNeZero2 hfs₂) rfl (fun w i => by
      refine Fin.cases ?_ (fun l => ?_) i
      · rw [Fin.cons_zero, ← ScaledPoint.val_one2 z, ← hOneLePow5]
        exact hp4 w p₀
      · obtain ⟨q, hq⟩ := hτ l
        rw [Fin.cons_succ, Function.comp_apply, ← hq]
        exact hp4 w q) hout hL (by linarith)
  refine ⟨fun v => z.val (hActive v), fun v => z.val (extendProfiles v), hFirstVal, hSecondVal, ?_, ?_⟩
  · refine (hT.preimage Sum.inr_injective.injOn).subset fun v hWitness => ?_
    by_contra h
    exact hWitness (hout (.inr v) h).2
  · have hd : (1 : ℝ) ≤ finrank F E := by exact_mod_cast Module.finrank_pos
    have hK : 0 ≤ primeSum2 S + log |(discr  F : ℝ)| := by
      refine add_nonneg (hPIn.1 F S S).1 (Real.log_nonneg ?_)
      exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F)
    exact weighted_sum_bound_of_ratio (t := s₁ + 1) (by omega) hProjSmooth hj hd hK (by exact_mod_cast hHeightStep2)
        (Nat.cast_nonneg _) hKey5

end ArithmeticCore.MilnorWood2.Cone
