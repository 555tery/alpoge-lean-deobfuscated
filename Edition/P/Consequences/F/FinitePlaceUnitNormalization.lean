/- Reading edition
Constructs elements with unit value at a finite place by inversion and translation, and
proves that translation preserves their derivatives.
-/

module
public import P.Consequences.F.FinitePlaceReductionGrowthBounds
public import P.Consequences.B.BoundedAlgebraicElementsCount
public import P.Consequences.S.SpecialisationPlaceBounds
public import P.Consequences.C.ChartRatioAlgebraicSizeBounds

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
namespace FinitePlaceUnitReduction
open NumberField Height Module MvPolynomial ArithmeticCore.V.Vojta

section Evaluation6
variable {τ R : Type} [CommRing R] {y : τ → R}

theorem alg_of_size_mono {x : R} {a b : ℕ} (h : a ≤ b) (hx : AlgOfSize2 a y x) : AlgOfSize2 b y x := by
  obtain ⟨H, h0, ⟨hd, hs⟩, he⟩ := hx
  exact ⟨H, h0, ⟨hd.trans h, hs.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, he⟩

theorem alg_of_size_zero {s : ℕ} (hs : 1 ≤ s) : AlgOfSize2 s y 0 := by
  refine ⟨X none, X_ne_zero _, ⟨?_, ?_⟩, by simp⟩
  · rw [totalDegree_X]; exact hs
  · rw [support_X]; simpa using Nat.one_le_two_pow

end Evaluation6

section Values
variable {K F : Type} [Field K] [Field F] (z : ArithmeticCore.V.RationalPoint2 K F)

theorem val_eq_of_mem2 {a : K} (h : a ∈ z.A) : z.val a = z.φ ⟨a, h⟩ := dif_pos h

theorem val_zero2 : z.val 0 = 0 := by rw [val_eq_of_mem2 z (zero_mem _)]; exact map_zero z.φ

theorem val_one2 : z.val 1 = 1 := by rw [val_eq_of_mem2 z (one_mem _)]; exact map_one z.φ

theorem mem_and_val_add {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a + b) = z.val a + z.val b := by
  rw [val_eq_of_mem2 z ha, val_eq_of_mem2 z hb, val_eq_of_mem2 z (add_mem ha hb), ← map_add]; rfl

theorem mem_and_val_mul {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a * b) = z.val a * z.val b := by
  rw [val_eq_of_mem2 z ha, val_eq_of_mem2 z hb, val_eq_of_mem2 z (mul_mem ha hb), ← map_mul]; rfl

theorem val_inv_of_mem {a : K} (ha : a ∈ z.A) (ha' : a⁻¹ ∈ z.A) : z.val a⁻¹ = (z.val a)⁻¹ := by
  rcases eq_or_ne a 0 with rfl | h0
  · rw [inv_zero, val_zero2, inv_zero]
  · have h : z.val a * z.val a⁻¹ = 1 := by rw [← mem_and_val_mul z ha ha', mul_inv_cancel₀ h0, val_one2]
    exact (inv_eq_of_mul_eq_one_right h).symm

end Values

theorem finitePlace_one_add_eq_one {F : Type} [Field F] [NumberField F] (w : FinitePlace F) {x : F} (hx : w x < 1) :
    w (1 + x) = 1 := by
  apply le_antisymm
  · exact (w.add_le 1 x).trans (by rw [map_one]; exact max_le le_rfl hx.le)
  · by_contra h
    push_neg at h
    have h' := w.add_le (1 + x) (-x)
    rw [add_neg_cancel_right, map_one, map_neg_eq_map] at h'
    exact absurd h' (not_le.2 (max_lt h hx))

section BasicProperties
variable {K F : Type} [Field K] [Field F] [NumberField F] (z : ArithmeticCore.V.RationalPoint2 K F) (w : FinitePlace F)

open Classical in
def invertIfLarge (u : K) : K := if w (z.val u) ≤ 1 then u else u⁻¹

open Classical in
def translateToUnit (v : K) : K := if w (z.val v) = 1 then v else 1 + v

theorem invert_if_large_cases (u : K) : invertIfLarge z w u = u ∨ invertIfLarge z w u = u⁻¹ := by
  unfold invertIfLarge; split_ifs <;> simp

theorem translate_to_unit_cases (v : K) : translateToUnit z w v = v ∨ translateToUnit z w v = 1 + v := by
  unfold translateToUnit; split_ifs <;> simp

theorem invert_if_large_val_le_one {u : K} (hu : u ∈ z.A) (hu' : u⁻¹ ∈ z.A) : w (z.val (invertIfLarge z w u)) ≤ 1 := by
  unfold invertIfLarge
  split_ifs with h
  · exact h
  · rw [val_inv_of_mem z hu hu', map_inv₀]
    exact inv_le_one_of_one_le₀ (not_le.1 h).le

theorem translate_to_unit_val_eq_one {v : K} (hWitness : v ∈ z.A) (h : w (z.val v) ≤ 1) : w (z.val (translateToUnit z w v)) = 1 := by
  unfold translateToUnit
  split_ifs with h1
  · exact h1
  · rw [mem_and_val_add z (one_mem _) hWitness, val_one2]; exact finitePlace_one_add_eq_one w (lt_of_le_of_ne h h1)

theorem derivation_translate_to_unit {k : Type} [Field k] [Algebra k K] (D : Derivation k K K) (v : K) :
    D (translateToUnit z w v) = D v := by
  unfold translateToUnit; split_ifs <;> simp

end BasicProperties

section Data
variable {g : ℕ} {γ k : Type} [Fintype γ] [Field k] [CharZero k] {c : γ → k} {r : ℕ} {ι : Type}
  {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : importedLogForms ρ} {K : Type} [Field K] [CharZero K] [Algebra k K]
  {o : Fin (r + 1)} {ξ : Fin (r + 1) → K} {Φ : ω.GenericFrame o ξ} {U : Finset γ} {T : Finset (Fin (r + 1))}

theorem grid_of_size_mono (hΦ : Φ.DataAndLawsOfSize g c U T) {g' : ℕ} (h : g ≤ g') : Φ.DataAndLawsOfSize g' c U T := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hΦ
  refine ⟨h1, h2.trans h, fun a b l => ?_, h4, h5, fun j => alg_of_size_mono h (h6 j),
    fun l => ⟨alg_of_size_mono h (h7 l).1, fun i => alg_of_size_mono h ((h7 l).2 i)⟩⟩
  obtain ⟨q, hq, hq'⟩ := h3 a b l
  exact ⟨q, ⟨hq.1.trans h, hq.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hq'⟩

theorem n_le_dimension_of_data_and_laws_of_size (hΦ : Φ.DataAndLawsOfSize g c U T) : Φ.n ≤ ω.g := by
  obtain ⟨a, ha⟩ := hΦ.2.2.2.1
  have hinj : Function.Injective a := fun i j hij => by
    by_contra hNonzero
    have h1 := ha i i
    have h2 := ha i j
    rw [← hij, if_neg hNonzero] at h2
    rw [h2, if_pos rfl] at h1
    exact zero_ne_one h1
  simpa using Fintype.card_le_of_injective a hinj

theorem card_sum_le_of_data_and_laws_of_size2 (hΦ : Φ.DataAndLawsOfSize g c U T) : Fintype.card (U ⊕ T) ≤ g := by
  have h := hΦ.2.1
  have hU := U.card_le_univ
  have hT := T.card_le_univ
  simp only [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin] at *
  omega

theorem algebraMap_mem_gen_of_gen_eq_top (hc : gen c = ⊤) (a : k) :
    algebraMap k K a ∈ gen (fun j => algebraMap k K (c j)) := by
  have h : algebraMap k K a ∈ (gen c).map (algebraMap k K).toRatAlgHom :=
    (IntermediateField.mem_map _).2 ⟨a, by rw [hc]; trivial, rfl⟩
  rw [gen, IntermediateField.adjoin_map, ← Set.range_comp] at h
  exact h

end Data

end FinitePlaceUnitReduction

open NumberField Height Module MvPolynomial ArithmeticCore.V.Vojta

open FinitePlaceUnitReduction in
theorem finite_place_unit_reduction : FinitePlaceUnitReduction := by
  intro G G' hIndexJ hT hP hLocalAux2 hUPlace g γ k _ _ _ c r ι ρ hρ ω K _ _ _ o ξ Φ U T hΦ b hΛ hb ι' _ τ hcard hTauLe5 hcodim
    F _ _ z hz V hV
  classical
  have hG : Good G := hIndexJ.1
  let E : IndependentParameterField := orthogonalCore.combinedParameterField hΦ
  have hMAux8 : Size2.ArithmeticSizeBounds G := hT.1.1
  have hResult2 : Size2.QuotientClosure G := hT.1.2.1
  have hDerivationAux : Size2.DerivationSizeBound G := hT.1.2.2.2.2.2.2.2.1
  have hGrowth6 : QuotientHeightBound G := hT.2.2.2.2.2.1
  have hTauAux := card_sum_le_of_data_and_laws_of_size2 hΦ
  have hg1 : 1 ≤ g := by have := hΦ.2.1; omega
  have hγ : Fintype.card γ ≤ g := by have := hΦ.2.1; omega
  have hn : Φ.n ≤ g := by have := hΦ.2.1; have := n_le_dimension_of_data_and_laws_of_size hΦ; omega
  have hr : r + 1 ≤ g := by have := hΦ.2.1; omega
  have it : ∀ i, G (G^[i] g) = G^[i + 1] g := fun i => (Function.iterate_succ_apply' G i g).symm
  have hIteratesLe : ∀ {i}, i ≤ 12 → G^[i] g ≤ G' g := fun hi => iterate_le_lift_of_le_ninety_nine3 hIndexJ (by omega) g
  have gen_le_gen_of_forall_exists : ∀ i, g ≤ G^[i] g := fun i => (add_le_iterate hG g i).trans' (by omega)
  have mono : ∀ {i j}, i ≤ j → G^[i] g ≤ G^[j] g := fun h => growth_iterate_mono_count3 hG g h
  have hinv : ∀ {s : ℕ} {a : K}, AlgOfSize2 s (combinedParameters c U ξ T) a → AlgOfSize2 (G s) (combinedParameters c U ξ T) a⁻¹ :=
    fun ha => (hMAux8 E _ _ _ ha ha).2.2.2.1
  have hmul : ∀ {s : ℕ} {a a' : K}, AlgOfSize2 s (combinedParameters c U ξ T) a → AlgOfSize2 s (combinedParameters c U ξ T) a' →
      AlgOfSize2 (G s) (combinedParameters c U ξ T) (a * a') := fun ha ha' => (hMAux8 E _ _ _ ha ha').2.1
  have hAdd2 : ∀ {s : ℕ} {a a' : K}, AlgOfSize2 s (combinedParameters c U ξ T) a → AlgOfSize2 s (combinedParameters c U ξ T) a' →
      AlgOfSize2 (G s) (combinedParameters c U ξ T) (a + a') := fun ha ha' => (hMAux8 E _ _ _ ha ha').1
  have hBase4 : ∀ {s : ℕ}, 1 ≤ s → AlgOfSize2 (G s) (combinedParameters c U ξ T) 1 := fun hs => by
    have := (hMAux8 E _ _ _ (alg_of_size_zero hs) (alg_of_size_zero hs)).2.2.2.2.2 1 (by simpa using Nat.one_le_two_pow)
    rw [Int.cast_one] at this
    exact this
  have hderiv : ∀ {s : ℕ}, g ≤ s → ∀ (i : Fin Φ.n) {v : K}, AlgOfSize2 s (combinedParameters c U ξ T) v →
      AlgOfSize2 (G s) (combinedParameters c U ξ T) (Φ.D i v) := by
    intro s hs i v hWitness
    refine hDerivationAux E s ((Φ.D i).restrictScalars ℚ) v ⟨hTauAux.trans hs, hTauAux.trans hs, ?_⟩ hWitness
    rintro (⟨j, hj⟩ | ⟨l, hl⟩)
    · show AlgOfSize2 s (combinedParameters c U ξ T) (Φ.D i (algebraMap k K (c j)))
      rw [Derivation.map_algebraMap]; exact alg_of_size_zero (hg1.trans hs)
    · show AlgOfSize2 s (combinedParameters c U ξ T) (Φ.D i (ξ l))
      exact alg_of_size_mono hs ((hΦ.2.2.2.2.2.2 l).2 i)
  have hmem : ∀ {i : ℕ} {a : K}, i ≤ 12 → AlgOfSize2 (G^[i] g) (combinedParameters c U ξ T) a → a ∈ z.A :=
    fun hi ha => (hz _ (alg_of_size_mono (hIteratesLe hi) ha)).1
  let t : ι' → K := fun i => aeval (fun l => ξ l / ξ b) (τ i)
  have hxs : ∀ l, AlgOfSize2 (G^[2] g) (combinedParameters c U ξ T) (ξ l / ξ b) := by
    intro l
    rw [div_eq_mul_inv, ← it 1]
    exact hmul (alg_of_size_mono (gen_le_gen_of_forall_exists 1) (hΦ.2.2.2.2.2.2 l).1) (hinv (hΦ.2.2.2.2.2.2 b).1)
  have htSpec : ∀ i, AlgOfSize2 g (combinedParameters c U ξ T) (t i) := hTauLe5
  have hInvTAlg : ∀ i, AlgOfSize2 (G g) (combinedParameters c U ξ T) (t i)⁻¹ := fun i => hinv (htSpec i)
  have hqs : ∀ i i0, AlgOfSize2 (G^[2] g) (combinedParameters c U ξ T) (t i / t i0) := fun i i0 => by
    rw [div_eq_mul_inv]; exact hmul (alg_of_size_mono (gen_le_gen_of_forall_exists 1) (htSpec i)) (hInvTAlg i0)
  have ht : ∀ i, t i ∈ z.A := fun i => hmem (i := 0) (by omega) (htSpec i)
  have hti : ∀ i, (t i)⁻¹ ∈ z.A := fun i => hmem (i := 1) (by omega) (hInvTAlg i)
  obtain ⟨S0, hSZeroCard, hS0⟩ := BoundedAlgebraicCount.finite_algOfSize_card_le hG (combinedParameters c U ξ T) hΦ.2.2.2.2.1 (G g)
    (hTauAux.trans (lt_growth_apply2 hG g).le)
  let S' := S0.filter fun u => AlgOfSize2 (G g) (combinedParameters c U ξ T) u
  have hFilterCard : S'.card ≤ G^[4] g := (Finset.card_filter_le _ _).trans hSZeroCard
  have hus : ∀ p : S', AlgOfSize2 (G g) (combinedParameters c U ξ T) p.1 := fun p => (Finset.mem_filter.1 p.2).2
  have hps : ∀ w (p : S'), AlgOfSize2 (G^[2] g) (combinedParameters c U ξ T) (invertIfLarge z w p.1) := fun w p => by
    rcases invert_if_large_cases z w p.1 with h | h <;> rw [h]
    · exact alg_of_size_mono (mono (by omega : 1 ≤ 2)) (hus p)
    · exact hinv (hus p)
  have hss : ∀ w (p : S'), AlgOfSize2 (G^[4] g) (combinedParameters c U ξ T) (translateToUnit z w (invertIfLarge z w p.1)) :=
    fun w p => by
    rcases translate_to_unit_cases z w (invertIfLarge z w p.1) with h | h <;> rw [h]
    · exact alg_of_size_mono (mono (by omega : 2 ≤ 4)) (hps w p)
    · rw [← it 3]
      refine hAdd2 ?_ (alg_of_size_mono (mono (by omega : 2 ≤ 3)) (hps w p))
      rw [← it 2]; exact hBase4 (le_trans hg1 (gen_le_gen_of_forall_exists 2))
  have hds : ∀ w (p : S') (i : Fin Φ.n), AlgOfSize2 (G^[3] g) (combinedParameters c U ξ T) (Φ.D i (invertIfLarge z w p.1)) :=
    fun w p i => by rw [← it 2]; exact hderiv (gen_le_gen_of_forall_exists 2) i (hps w p)
  have hpPow : ∀ p : S', p.1 ∈ z.A ∧ p.1⁻¹ ∈ z.A := fun p =>
    ⟨hmem (i := 1) (by omega) (hus p), hmem (i := 2) (by omega) (by rw [← it 1]; exact hinv (hus p))⟩
  have hvm : ∀ w (p : S'), invertIfLarge z w p.1 ∈ z.A := fun w p => hmem (i := 2) (by omega) (hps w p)
  have hOff2 : ∀ w (p : S'), translateToUnit z w (invertIfLarge z w p.1) ∈ z.A ∧
      (translateToUnit z w (invertIfLarge z w p.1))⁻¹ ∈ z.A := fun w p =>
    ⟨hmem (i := 4) (by omega) (hss w p), hmem (i := 5) (by omega) (by rw [← it 4]; exact hinv (hss w p))⟩
  have hdm : ∀ w (p : S') (i : Fin Φ.n), Φ.D i (invertIfLarge z w p.1) ∈ z.A :=
    fun w p i => hmem (i := 3) (by omega) (hds w p i)
  obtain ⟨g2, hg2⟩ : ∃ g2, g2 = (g + 1) * G (G^[6] g) := ⟨_, rfl⟩
  have hGTwoLe : g2 ≤ G^[8] g := by
    rw [hg2]; exact (add_and_mul_le_growth_iterate_succ hG ((add_le_iterate hG g 7).trans' (by omega) : g + 1 ≤ G^[7] g) (it 6).le).2
  have hLeGTwo : G^[4] g ≤ g2 := by
    rw [hg2, it 6]
    exact (mono (by omega : 4 ≤ 7)).trans (Nat.le_mul_of_pos_left _ (by omega))
  let idx5 : Option {β : K × Fin Φ.n // AlgOfSize2 g2 (combinedParameters c U ξ T) β.1 ∧ Φ.D β.2 β.1 ≠ 0} → F :=
    fun β => β.elim 1 fun β => z.val (Φ.D β.1.2 β.1.1 / β.1.1)
  let isUniformizer_of : Option {β : K × Fin Φ.n // AlgOfSize2 g2 (combinedParameters c U ξ T) β.1 ∧ Φ.D β.2 β.1 ≠ 0} → Unit → F :=
    fun β _ => β.elim 1 fun β => z.val β.1.1
  let cand : FinitePlace F → S' × Fin Φ.n →
      Option {β : K × Fin Φ.n // AlgOfSize2 g2 (combinedParameters c U ξ T) β.1 ∧ Φ.D β.2 β.1 ≠ 0} := fun w p =>
    if h : AlgOfSize2 g2 (combinedParameters c U ξ T) (translateToUnit z w (invertIfLarge z w p.1.1)) ∧
        Φ.D p.2 (translateToUnit z w (invertIfLarge z w p.1.1)) ≠ 0 then
      some ⟨(translateToUnit z w (invertIfLarge z w p.1.1), p.2), h⟩ else none
  let candidates2 : FinitePlace F → Finset _ := fun w => insert none (Finset.univ.image (cand w))
  have hCandidates : ∀ w, ∃ β ∈ candidates2 w, ∀ β' ∈ candidates2 w, w (idx5 β') ≤ w (idx5 β) := fun w =>
    Finset.exists_max_image (candidates2 w) (fun β => w (idx5 β)) ⟨none, Finset.mem_insert_self _ _⟩
  choose maxIndex3 hChoice5 hbmax using hCandidates
  let μ : FinitePlace F → ℝ := fun w => w (idx5 (maxIndex3 w))
  have hμ1 : ∀ w, 1 ≤ μ w := fun w => by
    have := hbmax w none (Finset.mem_insert_self _ _)
    simpa [idx5] using this
  have hMuBound7 : ∀ w (p : S' × Fin Φ.n), w (z.val (Φ.D p.2 (invertIfLarge z w p.1.1))) ≤ μ w := by
    intro w p
    by_cases hD0 : Φ.D p.2 (invertIfLarge z w p.1.1) = 0
    · rw [hD0, val_zero2, map_zero]; exact zero_le_one.trans (hμ1 w)
    have hDSpec : Φ.D p.2 (translateToUnit z w (invertIfLarge z w p.1.1)) ≠ 0 := by rw [derivation_translate_to_unit]; exact hD0
    have hAtomCount2 : AlgOfSize2 g2 (combinedParameters c U ξ T) (translateToUnit z w (invertIfLarge z w p.1.1)) :=
      alg_of_size_mono hLeGTwo (hss w p.1)
    have hc : cand w p = some ⟨(translateToUnit z w (invertIfLarge z w p.1.1), p.2), hAtomCount2, hDSpec⟩ := dif_pos ⟨hAtomCount2, hDSpec⟩
    have hm : cand w p ∈ candidates2 w := Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ p))
    have h := hbmax w _ hm
    rw [hc] at h
    refine le_trans (le_of_eq ?_) h
    show w (z.val (Φ.D p.2 (invertIfLarge z w p.1.1))) =
      w (z.val (Φ.D p.2 (translateToUnit z w (invertIfLarge z w p.1.1)) / translateToUnit z w (invertIfLarge z w p.1.1)))
    rw [derivation_translate_to_unit, div_eq_mul_inv, mem_and_val_mul z (hdm w p.1 p.2) (hOff2 w p.1).2, val_inv_of_mem z (hOff2 w p.1).1 (hOff2 w p.1).2,
      map_mul, map_inv₀, translate_to_unit_val_eq_one z w (hvm w p.1)
        (invert_if_large_val_le_one z w (hpPow p.1).1 (hpPow p.1).2), inv_one, mul_one]
  have hunit : ∀ w, ∀ β ∈ candidates2 w, ∀ i, w (isUniformizer_of β i) = 1 := by
    intro w β hβ i
    rcases Finset.mem_insert.1 hβ with rfl | hβ
    · simp [isUniformizer_of]
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hβ
    simp only [cand]
    split_ifs
    · exact translate_to_unit_val_eq_one z w (hvm w p.1) (invert_if_large_val_le_one z w (hpPow p.1).1 (hpPow p.1).2)
    · simp [isUniformizer_of]
  let logChordalDist : FinitePlace F → Option {β : K × Fin Φ.n // AlgOfSize2 g2 (combinedParameters c U ξ T) β.1 ∧ Φ.D β.2 β.1 ≠ 0} :=
    fun w => if w ∈ V then maxIndex3 w else none
  have hframe : ArithmeticCore.V.placeLogSum idx5 isUniformizer_of (fun _ => none) logChordalDist = ∑ w ∈ V, Real.log (μ w) := by
    unfold ArithmeticCore.V.placeLogSum
    have h0 : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (idx5 none)) = 0 := by simp [idx5]
    rw [h0, zero_add, finsum_eq_sum_of_support_subset _ (s := V) ?_]
    · refine Finset.sum_congr rfl fun w hw => ?_
      simp only [logChordalDist, if_pos hw]
      rw [if_neg, sub_zero]
      push_neg
      exact hunit w (maxIndex3 w) (hChoice5 w)
    · intro w hw
      by_contra hwV
      have hV' : w ∉ V := fun h => hwV (Finset.mem_coe.2 h)
      apply hw
      simp [logChordalDist, hV', idx5, isUniformizer_of]
  have hModelCombined : HasFiniteFieldModel (G g2) (combinedParameters c U ξ T) z := fun a ha =>
    hz a (alg_of_size_mono ((hG.1 hGTwoLe).trans ((it 8).le.trans (hIteratesLe (by omega)))) ha)
  have hMuAux8 : ∑ w ∈ V, Real.log (μ w) ≤
      ω.localHeightAllowance G g2 (fun j => z.val (algebraMap k K (c j))) fun l => z.val (ξ l) := by
    rw [← hframe]
    exact hLocalAux2 g2 γ k c r ι ρ hρ ω K o ξ Φ U T (grid_of_size_mono hΦ (le_trans (gen_le_gen_of_forall_exists 4) hLeGTwo)) F z hModelCombined
      (fun _ => none) logChordalDist
  let c' : γ → K := fun j => algebraMap k K (c j)
  have hcs : ∀ j, AlgOfSize2 g (combinedParameters c U ξ T) (c' j) := fun j => orthogonalCore.alg_of_size_algebra_map_parameter hΦ j
  have hden : ∀ q : MvPolynomial γ ℤ, Bounded2 (G (G^[6] g)) q → aeval c' q ≠ 0 → z.val (aeval c' q) ≠ 0 := by
    intro q hq hqPos2
    have hQ : QuotOfSize2 (G (G^[6] g)) c' (aeval c' q) :=
      ⟨q, 1, hq, ⟨by simp, by simp [Nat.one_le_two_pow]⟩, by simp, by simp⟩
    have hqs : AlgOfSize2 (G (G (G^[6] g))) (combinedParameters c U ξ T) (aeval c' q) :=
      (hResult2 E _ γ).1 c' (aeval c' q) (fun j => alg_of_size_mono ((gen_le_gen_of_forall_exists 7).trans (it 6).ge) (hcs j)) hQ
    rw [it 6, it 7] at hqs
    exact (hz _ (alg_of_size_mono (hIteratesLe (by omega)) hqs)).2 hqPos2
  obtain ⟨ν, hLower3, hNuMulLe, hNuSpec3⟩ := ValuationHeightBound.exists_place_bounds_for_specialisation hG hGrowth6 (G (G^[6] g)) c' z
    (fun j => hmem (i := 0) (by omega) (hcs j)) hden
  have hKey2 : ∀ w ∈ V, -Real.log (⨆ i, w (z.val (t i))) ≤
      Real.log (ν w.1) + (G (G^[6] g) : ℝ) * Real.log (μ w) := by
    intro w hw
    have hR : 0 ≤ Real.log (ν w.1) + (G (G^[6] g) : ℝ) * Real.log (μ w) :=
      add_nonneg (Real.log_nonneg (hLower3 _)) (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (hμ1 w)))
    rcases isEmpty_or_nonempty ι' with hι | hι
    · rw [Real.iSup_of_isEmpty, Real.log_zero, neg_zero]; exact hR
    obtain ⟨i0, hiBound3⟩ := Finite.exists_max fun i => w (z.val (t i))
    have hsup : (⨆ i, w (z.val (t i))) = w (z.val (t i0)) :=
      le_antisymm (ciSup_le hiBound3) (le_ciSup (f := fun i => w (z.val (t i))) (Finite.bddAbove_range _) i0)
    rw [hsup]
    by_cases h0 : z.val (t i0) = 0
    · rw [h0, map_zero, Real.log_zero, neg_zero]; exact hR
    let hy3 : Fin (r + 1) ⊕ (ι' ⊕ (S' × Fin Φ.n)) → K :=
      Sum.elim (fun l => ξ l / ξ b) (Sum.elim (fun i => t i / t i0) fun p => Φ.D p.2 (invertIfLarge z w p.1.1))
    have hIndexCard4 : Fintype.card (Fin (r + 1) ⊕ (ι' ⊕ (S' × Fin Φ.n))) ≤ G^[6] g := by
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
      have hFifthIterate : G^[4] g + G^[4] g ≤ G^[5] g := (add_and_mul_le_growth_iterate_succ hG le_rfl le_rfl).1
      have hMulBound13 : G^[4] g * G^[4] g ≤ G^[5] g := (add_and_mul_le_growth_iterate_succ hG le_rfl le_rfl).2
      have h6 : G^[4] g + G^[4] g + G^[4] g * G^[4] g ≤ G^[6] g := (add_and_mul_le_growth_iterate_succ hG hFifthIterate hMulBound13).1
      have hp : S'.card * Φ.n ≤ G^[4] g * G^[4] g := Nat.mul_le_mul hFilterCard (hn.trans (gen_le_gen_of_forall_exists 4))
      have := gen_le_gen_of_forall_exists 4
      generalize S'.card * Φ.n = P at *
      generalize G^[4] g * G^[4] g = Q at *
      omega
    have hGradedFamily3 : E.StructuralData (G^[6] g) hy3 := by
      refine ⟨hTauAux.trans (gen_le_gen_of_forall_exists 6), hIndexCard4, ?_⟩
      rintro (l | i | p)
      · exact alg_of_size_mono (mono (by omega)) (hxs l)
      · exact alg_of_size_mono (mono (by omega)) (hqs i i0)
      · exact alg_of_size_mono (mono (by omega)) (hds w p.1 p.2)
    have hGraded8 : E.StructuralData (G^[6] g) c' :=
      ⟨hTauAux.trans (gen_le_gen_of_forall_exists 6), hγ.trans (gen_le_gen_of_forall_exists 6), fun j => alg_of_size_mono (gen_le_gen_of_forall_exists 6) (hcs j)⟩
    have hMulEq : ∀ O : ValuationSubring K, (∀ a ∈ gen c', a ∈ O) → (∀ i, hy3 i ∈ O) → (t i0)⁻¹ ∈ O := by
      intro O hCAux8 hY5
      by_contra hf
      have hk : ∀ a : k, algebraMap k K a ∈ O := fun a => hCAux8 _ (algebraMap_mem_gen_of_gen_eq_top hΦ.1 a)
      have hx : ∀ l, ξ l / ξ b ∈ O := fun l => hY5 (Sum.inl l)
      have hPos12 : t i0 ≠ 0 := by
        rintro h; apply hf; rw [h, inv_zero]; exact O.zero_mem
      have hNz2 : O.valuation (t i0) < 1 := by
        have h1 : 1 < O.valuation (t i0)⁻¹ := by
          rw [← not_le, ValuationSubring.valuation_le_one_iff]; exact hf
        rwa [Valuation.one_lt_val_iff _ (inv_ne_zero hPos12), inv_inv] at h1
      have hMemO13 : ∀ i, O.valuation (aeval (fun l => ξ l / ξ b) (τ i)) < 1 := by
        intro i
        have hq : O.valuation (t i / t i0) ≤ 1 := (O.valuation_le_one_iff _).2 (hY5 (Sum.inr (Sum.inl i)))
        have he : t i = t i / t i0 * t i0 := by field_simp
        show O.valuation (t i) < 1
        rw [he, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' hq) hNz2
      obtain ⟨u, i, hu, huMem2, huPrimeMem3, hD⟩ :=
        hUPlace g γ k c r ι ρ hρ ω K o ξ Φ U T hΦ b hΛ hb ι' τ hcard hTauLe5 hcodim O hk hx hMemO13
      have hScaleBound7 : u ∈ S' := Finset.mem_filter.2 ⟨hS0 u hu, hu⟩
      have hDivisor : Φ.D i (invertIfLarge z w u) ∈ O := hY5 (Sum.inr (Sum.inr (⟨u, hScaleBound7⟩, i)))
      apply hD
      rcases invert_if_large_cases z w u with h | h <;> rw [h] at hDivisor
      · exact hDivisor
      · have hu0 : u ≠ 0 := by rintro rfl; exact hD (by simp)
        have h2 : u ^ 2 * u⁻¹ ^ 2 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hu0, one_pow]
        have he : Φ.D i u = -(u ^ 2) * Φ.D i u⁻¹ := by
          rw [Derivation.leibniz_inv, smul_eq_mul]
          linear_combination (-(Φ.D i u)) * h2
        rw [he]
        exact O.mul_mem _ _ (O.neg_mem _ (O.pow_mem huMem2 2)) hDivisor
    have hyMu : ∀ j, w (z.val (hy3 j)) ≤ μ w := by
      rintro (l | i | p)
      · exact (hV w hw l).trans (hμ1 w)
      · show w (z.val (t i / t i0)) ≤ μ w
        refine le_trans ?_ (hμ1 w)
        rw [div_eq_mul_inv, mem_and_val_mul z (ht i) (hti i0), val_inv_of_mem z (ht i0) (hti i0), map_mul, map_inv₀]
        exact mul_inv_le_one_of_le₀ (hiBound3 i) (apply_nonneg w _)
      · exact hMuBound7 w p
    have hModelY : HasFiniteFieldModel (G (G^[6] g)) E.y z := fun a ha =>
      hz a (alg_of_size_mono ((it 6).le.trans (hIteratesLe (by omega))) ha)
    have hfin := (hP E (G^[6] g) γ _ c' hy3 (t i0)⁻¹ hGraded8 hGradedFamily3
      (alg_of_size_mono (mono (by omega : 1 ≤ 6)) (hInvTAlg i0)) hMulEq F z hModelY w.1 (μ w) (ν w.1)
      (hμ1 w) (hLower3 _) hyMu (fun a ha hA => hNuMulLe w.1 a ha hA)).2 (fun x y => w.add_le x y)
    have hFinite : w (z.val (t i0))⁻¹ ≤ ν w.1 * μ w ^ G (G^[6] g) := by
      rw [← val_inv_of_mem z (ht i0) (hti i0)]; exact hfin
    have hpos : 0 < w (z.val (t i0)) := w.pos_iff.2 h0
    rw [← Real.log_inv, ← map_inv₀]
    calc Real.log (w (z.val (t i0))⁻¹) ≤ Real.log (ν w.1 * μ w ^ G (G^[6] g)) :=
          Real.log_le_log (by rw [map_inv₀]; positivity) hFinite
      _ = _ := by
          rw [Real.log_mul (by linarith [hLower3 w.1]) (by have := hμ1 w; positivity), Real.log_pow]
  have hsum : ∑ w ∈ V, -Real.log (⨆ i, w (z.val (t i))) ≤
      ∑ w ∈ V, Real.log (ν w.1) + (G (G^[6] g) : ℝ) * ∑ w ∈ V, Real.log (μ w) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_le_sum hKey2
  have hLogSumBound7 : ∑ w ∈ V, Real.log (ν w.1) ≤ (G^[3] (G (G^[6] g) + Fintype.card γ) : ℝ) *
      (finrank ℚ F + ∑ j, logHeight₁ (z.val (c' j))) := by
    have h := hNuSpec3 V
    have : 0 ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (ν v.1) :=
      Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (hLower3 _))
    linarith
  have hPowAux : G (G^[6] g) = G^[7] g := it 6
  have hC : G^[3] (G (G^[6] g) + Fintype.card γ) ≤ G^[11] g := by
    have h : G (G^[6] g) + Fintype.card γ ≤ G^[8] g :=
      (add_and_mul_le_growth_iterate_succ hG hPowAux.le (hγ.trans (gen_le_gen_of_forall_exists 7))).1
    exact (growth_iterate_mono_arg hG 3 h).trans_eq (Function.iterate_add_apply G 3 8 g).symm
  have hTotalBound7 : G (G^[6] g) * G g2 + G^[3] (G (G^[6] g) + Fintype.card γ) ≤ G' g := by
    have hGrowthLe6 : G g2 ≤ G^[9] g := (hG.1 hGTwoLe).trans (it 8).le
    have hNinthBound : G (G^[6] g) ≤ G^[9] g := hPowAux.le.trans (mono (by omega))
    have hProdBound := (add_and_mul_le_growth_iterate_succ hG hNinthBound hGrowthLe6).2
    exact (add_and_mul_le_growth_iterate_succ hG (hProdBound.trans (mono (by omega))) hC).1.trans (hIteratesLe (by omega))
  have hTotalBound9 : G^[3] (G (G^[6] g) + Fintype.card γ) * finrank ℚ F + G (G^[6] g) * G (g2 + finrank ℚ F) ≤
      G' (g + finrank ℚ F) := by
    have hEq3 : g ≤ g + finrank ℚ F := by omega
    have hDLeMul : ∀ i, finrank ℚ F ≤ G^[i] (g + finrank ℚ F) := fun i =>
      (add_le_iterate hG (g + finrank ℚ F) i).trans' (by omega)
    have hCProp := (add_and_mul_le_growth_iterate_succ hG (hC.trans (growth_iterate_mono_arg hG 11 hEq3)) (hDLeMul 11)).2
    have hs := (add_and_mul_le_growth_iterate_succ hG (hGTwoLe.trans (growth_iterate_mono_arg hG 8 hEq3)) (hDLeMul 8)).1
    have hGProperty : G (g2 + finrank ℚ F) ≤ G^[10] (g + finrank ℚ F) :=
      (hG.1 hs).trans (Function.iterate_succ_apply' G 9 _).ge
    have hNLe10 : G (G^[6] g) ≤ G^[10] (g + finrank ℚ F) :=
      hPowAux.le.trans (growth_iterate_mono4 hG (by omega) hEq3)
    have hNAux := (add_and_mul_le_growth_iterate_succ hG hNLe10 hGProperty).2
    exact (add_and_mul_le_growth_iterate_succ hG hCProp (hNAux.trans (growth_iterate_mono_count3 hG _ (by omega)))).1.trans
      (iterate_le_lift_of_le_ninety_nine3 hIndexJ (by omega) _)
  have hdisc : 1 ≤ 1 + Real.log |(discr F : ℝ)| := by
    have : (1 : ℝ) ≤ |(discr F : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    linarith [Real.log_nonneg this]
  unfold importedLogForms.localHeightAllowance at hMuAux8 ⊢
  have hmid := add_le_add hLogSumBound7 (mul_le_mul_of_nonneg_left hMuAux8 (Nat.cast_nonneg (α := ℝ) (G (G^[6] g))))
  refine le_trans hsum (le_trans hmid (height_bound_of_coefficient_bounds ?_ ?_ ?_ ?_ ?_ ?_ ?_ hdisc ?_ ?_ ?_ ?_ ?_ ?_))
  · positivity
  · positivity
  · positivity
  · positivity
  · exact logHeight_nonneg _
  · unfold importedLogForms.boundaryCount2
    exact finsum_nonneg fun v => finsum_nonneg fun _ => Real.log_natCast_nonneg _
  · exact Finset.sum_nonneg fun j _ => zero_le_logHeight₁ _
  · positivity
  · positivity
  · positivity
  · rw [hg2]; push_cast; nlinarith
  · exact_mod_cast hTotalBound7
  · exact_mod_cast hTotalBound9

end ArithmeticResults.LogCotangent2
