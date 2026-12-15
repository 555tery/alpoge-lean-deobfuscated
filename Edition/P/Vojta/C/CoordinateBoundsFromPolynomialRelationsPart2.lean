/- Reading edition
Constructs bounded polynomial relations for coordinates over algebraically independent
elements and combines specialization identities with point and root height estimates.
-/

module
public import P.Vojta.G.GrowthFunctionStatements
public import P.Vojta.K.KaehlerTranscendenceDegree
public import P.Vojta.L.LogHeightSubadditivity
public import P.Vojta.P.PolynomialNormAndCoefficientBounds
public import P.Vojta.G.GrowthIterationAndJumpClosure

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Bounded2.ExplicitInequalities2

open StatementData NumberField Height MvPolynomial Module ArithmeticCore.V.Vojta
open scoped IntermediateField.algebraAdjoinAdjoin

namespace CoordinateHeightReduction2

theorem exceptional_mono {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : e ≤ e') (he : Exceptional2 e t) :
    Exceptional2 e' t :=
  let ⟨H, hH, hb, hz⟩ := he
  ⟨H, hH, PolynomialBoundProperties.polynomial_bound_mono h hb, hz⟩

theorem val_eq_hom_of_mem8 {K F : Type} [Field K] [Field F] (z : ArithmeticCore.V.RationalPoint2 K F) {u : K} (hu : u ∈ z.A) :
    z.val u = z.φ ⟨u, hu⟩ := by
  simp [ArithmeticCore.V.RationalPoint2.val, hu]

theorem aeval_mem_and_val_aeval11 {K F ι : Type} [Field K] [Field F] (z : ArithmeticCore.V.RationalPoint2 K F) {u : ι → K} (hu : ∀ i, u i ∈ z.A)
    (c : MvPolynomial ι ℤ) : aeval u c ∈ z.A ∧ z.val (aeval u c) = aeval (fun i => z.val (u i)) c := by
  let u' : ι → z.A := fun i => ⟨u i, hu i⟩
  have h1 : aeval u c = ((aeval u' c : z.A) : K) := (comp_aeval_apply (f := u') z.A.subtype.toIntAlgHom c).symm
  have hm : aeval u c ∈ z.A := h1 ▸ (aeval u' c).2
  refine ⟨hm, ?_⟩
  rw [val_eq_hom_of_mem8 z hm]
  have h2 : (⟨aeval u c, hm⟩ : z.A) = aeval u' c := Subtype.ext h1
  have h3 : z.φ (aeval u' c) = aeval (fun i => z.φ.toIntAlgHom (u' i)) c := comp_aeval_apply (f := u') z.φ.toIntAlgHom c
  rw [h2, h3]
  exact congrArg (fun v => aeval v c) (funext fun i => (val_eq_hom_of_mem8 z (hu i)).symm)

theorem mem_and_val_mul {K F : Type} [Field K] [Field F] (z : ArithmeticCore.V.RationalPoint2 K F) {u v : K} (hu : u ∈ z.A) (hWitness : v ∈ z.A) :
    z.val (u * v) = z.val u * z.val v := by
  rw [val_eq_hom_of_mem8 z (z.A.mul_mem hu hWitness), val_eq_hom_of_mem8 z hu, val_eq_hom_of_mem8 z hWitness, ← map_mul]
  rfl

theorem val_ne_zero_of_inv_mem {K F : Type} [Field K] [Field F] (z : ArithmeticCore.V.RationalPoint2 K F) {u : K} (hu : u ∈ z.A)
    (hi : u⁻¹ ∈ z.A) (h0 : u ≠ 0) : z.val u ≠ 0 := by
  intro h
  have h1 := mem_and_val_mul z hu hi
  rw [mul_inv_cancel₀ h0, val_eq_hom_of_mem8 z z.A.one_mem, h, zero_mul] at h1
  exact one_ne_zero ((map_one z.φ).symm.trans h1)

theorem val_zero2 {K F : Type} [Field K] [Field F] (z : ArithmeticCore.V.RationalPoint2 K F) : z.val 0 = 0 := by
  rw [val_eq_hom_of_mem8 z z.A.zero_mem]
  exact map_zero z.φ

theorem eval_option_equiv_left_eq_aeval5 {σ K : Type} [CommRing K] (y : σ → K) (x : K) (H : MvPolynomial (Option σ) ℤ) :
    (optionEquivLeft ℤ σ H).eval₂ (aeval y).toRingHom x = aeval (fun o : Option σ => o.elim x y) H := by
  have h : (Polynomial.eval₂RingHom (aeval y).toRingHom x).comp (optionEquivLeft ℤ σ).toRingEquiv.toRingHom =
      (aeval (fun o : Option σ => o.elim x y)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp
    · intro o
      cases o <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]
  exact DFunLike.congr_fun h H

theorem aeval_int_ne_zero_of_alg_independent {σ K : Type} [Field K] [CharZero K] {y : σ → K} (hy : AlgebraicIndependent ℚ y)
    {p : MvPolynomial σ ℤ} (hp : p ≠ 0) : aeval y p ≠ 0 := by
  intro h
  apply hp
  have h' : aeval y (map (algebraMap ℤ ℚ) p) = aeval y (0 : MvPolynomial σ ℚ) := by
    rw [aeval_map_algebraMap, h, map_zero]
  have h'' : map (algebraMap ℤ ℚ) p = map (algebraMap ℤ ℚ) (0 : MvPolynomial σ ℤ) := by
    rw [hy h', map_zero]
  exact map_injective _ (RingHom.injective_int (algebraMap ℤ ℚ)) h''

theorem exists_bounded_coordinate_relation2 {G : ℕ → ℕ} (additionLawsExistIff : Size2.BoxEstimates G) {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}
    (hP : PairBounded2 g P T) (hn : P.n + 1 ≤ G g) (hg : g ≤ G g) {r : Fin P.n → P.K}
    (hr : AlgebraicIndependent ℚ r) (hrs : ∀ i, AlgOfSize2 (G g) (P.x ∘ T) (r i)) (b : Fin (P.M + 1)) :
    ∃ H : MvPolynomial (Option (Fin P.n)) ℤ, H ≠ 0 ∧ Bounded2 (G (G g)) H ∧
      aeval (fun o : Option (Fin P.n) => o.elim (P.x b) r) H = 0 := by
  let E : IndependentParameterField := ⟨P.K, Fin P.n, P.x ∘ T, hP.2.1⟩
  have hFrameCond : E.StructuralData (G g) (fun o : Option (Fin P.n) => o.elim (P.x b) r) := by
    refine ⟨?_, ?_, ?_⟩
    · change Fintype.card (Fin P.n) ≤ G g
      simp only [Fintype.card_fin]
      omega
    · simp only [Fintype.card_option, Fintype.card_fin]
      exact hn
    · rintro (_ | i)
      · exact exceptional_mono hg (hP.2.2.1 b)
      · exact hrs i
  have hOneLe : ¬ AlgebraicIndependent ℚ (fun o : Option (Fin P.n) => o.elim (P.x b) r) := by
    intro h
    have ht := (hr.option_iff_transcendental (P.x b)).1 h
    rw [← IntermediateField.transcendental_adjoin_iff] at ht
    exact ht ((isAlgebraic_over_algebraicIndependent P r hr).isAlgebraic (P.x b))
  exact additionLawsExistIff.2.2.1 E (G g) _ _ hFrameCond hOneLe

end CoordinateHeightReduction2

open CoordinateHeightReduction2 in
theorem coordinate_bound_of_relation_polys : CoordinateHeightReduction2 := by
  classical
  intro G G' hL additionLawsExistIff point root g P T f hP hind hq
  have hG : Good G := hL.1
  have hInd2 : ∀ {i j : ℕ}, i ≤ j → G^[i] g ≤ G^[j] g := fun h => hG.iterate_growth_le_tower h le_rfl
  have hr1 : 0 < P.r := by
    obtain ⟨j, _⟩ := P.proper
    exact j.pos
  have hMBound7 : P.n ≤ P.M + 1 := by
    simpa using Fintype.card_le_of_injective T hP.2.1.injective.of_comp
  have hgLe : g < G^[1] g := hG.lowerTail g
  have hn1 : P.n + 1 ≤ G^[1] g := by have := hP.1; omega
  have hM1 : P.M + 1 ≤ G^[1] g := by have := hP.1; omega
  have hg2 : g + P.n * g ≤ G^[2] g := by
    have := hG.val_prod_le_add (i := 1) hn1 hgLe.le
    calc g + P.n * g = (P.n + 1) * g := by ring
      _ ≤ _ := this
  choose a b ha hb hNonneg6 hab using hq
  obtain ⟨p, hp⟩ : ∃ p : Fin (P.n + 1) → MvPolynomial (Fin (P.M + 1)) ℤ,
      ∀ i, p i = a i * ∏ j ∈ Finset.univ.erase i, b j := ⟨_, fun _ => rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : P.K, q = (∏ j, aeval P.x (b j)) / f 0 := ⟨_, rfl⟩
  have hSection : ∀ i, q * f i = aeval P.x (p i) := by
    intro i
    rw [hp, hq, map_mul, map_prod, ← hab i,
      ← Finset.mul_prod_erase Finset.univ (fun j => aeval P.x (b j)) (Finset.mem_univ i)]
    ring
  have hpb : ∀ i, Bounded2 (G^[2] g) (p i) := by
    intro i
    rw [hp]
    have h1 := PolynomialBoundProperties.bounded_mul44 (ha i) (PolynomialBoundProperties.bounded_prod17 (Finset.univ.erase i) b fun j _ => hb j)
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel] at h1
    exact PolynomialBoundProperties.polynomial_bound_mono hg2 h1
  refine ⟨p, q, fun i => ⟨PolynomialBoundProperties.polynomial_bound_mono (hL.le (i := 2) le_rfl (by norm_num)) (hpb i), hSection i⟩, ?_⟩
  set r : Fin P.n → P.K := fun i => f i.succ / f 0 with hr
  let E : IndependentParameterField := ⟨P.K, Fin P.n, P.x ∘ T, hP.2.1⟩
  have hx : ∀ l, AlgOfSize2 g (P.x ∘ T) (P.x l) := hP.2.2.1
  have hxm : ∀ {e}, g ≤ e → ∀ l, AlgOfSize2 e (P.x ∘ T) (P.x l) := fun he l => exceptional_mono he (hx l)
  have hrs : ∀ i, AlgOfSize2 (G g) (P.x ∘ T) (r i) := fun i =>
    (additionLawsExistIff.2.1 E g (Fin (P.M + 1))).1 P.x (r i) hx ⟨a i.succ, b i.succ, ha _, hb _, hNonneg6 _, hab _⟩
  choose H hHNonneg hErrorBound hEstimate11 using fun l => exists_bounded_coordinate_relation2 additionLawsExistIff hP hn1 hgLe.le hind hrs l
  obtain ⟨R, hR⟩ : ∃ R : Fin (P.M + 1) → Polynomial (MvPolynomial (Fin P.n) ℤ),
      ∀ l, R l = optionEquivLeft ℤ (Fin P.n) (H l) := ⟨_, fun _ => rfl⟩
  have hRBound : ∀ l, R l ≠ 0 := fun l => by
    rw [hR]
    exact (map_ne_zero_iff _ (optionEquivLeft ℤ (Fin P.n)).injective).2 (hHNonneg l)
  have hRb : ∀ l, UnivariateCoefficientBound (G^[2] g) (R l) := fun l => by
    rw [hR]
    exact PolynomialBoundProperties.univariate_bound_option_equiv_left (hErrorBound l)
  have hUpper2 : ∀ l, aeval r (R l).leadingCoeff ≠ 0 := fun l =>
    aeval_int_ne_zero_of_alg_independent hind (Polynomial.leadingCoeff_ne_zero.2 (hRBound l))
  have hwAux7 : ∀ {ι : Type} (w : ι → P.K) (v : P.K), (∀ l, AlgOfSize2 (G^[2] g) (P.x ∘ T) (w l)) →
      QuotOfSize2 (G^[2] g) w v → AlgOfSize2 (G^[3] g) (P.x ∘ T) v := fun w v hw hWitness =>
    (additionLawsExistIff.2.1 E (G^[2] g) _).1 w v hw hWitness
  have hinv : ∀ {ι : Type} (w : ι → P.K) (c : MvPolynomial ι ℤ), Bounded2 (G^[2] g) c →
      (∀ l, AlgOfSize2 (G^[2] g) (P.x ∘ T) (w l)) → AlgOfSize2 (G^[3] g) (P.x ∘ T) (aeval w c)⁻¹ := by
    intro ι w c hc hw
    have h1 : Bounded2 (G^[2] g) (C 1 : MvPolynomial ι ℤ) := PolynomialBoundProperties.bounded_c_of_nat_abs_le (by simpa using Nat.one_le_two_pow)
    by_cases h0 : aeval w c = 0
    · rw [h0, inv_zero]
      exact hwAux7 w 0 hw ⟨0, C 1, PolynomialBoundProperties.bounded_zero _, h1, by simp, by simp⟩
    · exact hwAux7 w _ hw ⟨C 1, c, h1, hc, h0, by simp [h0]⟩
  let 𝒢 : Finset P.K := Finset.univ.image r ∪
    insert (aeval P.x (p 0))⁻¹ (Finset.univ.image fun l => (aeval r (R l).leadingCoeff)⁻¹)
  have hFew : Field.IsAdmissible8 (G^[3] g) E.y 𝒢 := by
    refine ⟨?_, ?_⟩
    · have c1 : (Finset.univ.image r).card ≤ P.n := Finset.card_image_le.trans (by simp)
      have c2 : (Finset.univ.image fun l => (aeval r (R l).leadingCoeff)⁻¹).card ≤ P.M + 1 :=
        Finset.card_image_le.trans (by simp)
      have finiteness_branch_of_auxiliary_results := Finset.card_union_le (Finset.univ.image r)
        (insert (aeval P.x (p 0))⁻¹ (Finset.univ.image fun l => (aeval r (R l).leadingCoeff)⁻¹))
      have slotLabels := Finset.card_insert_le (aeval P.x (p 0))⁻¹
        (Finset.univ.image fun l => (aeval r (R l).leadingCoeff)⁻¹)
      have h1 : P.n + 1 + (P.M + 1) ≤ G^[2] g := hG.val_add_le (i := 1) hn1 hM1
      have h2 := hInd2 (show 2 ≤ 3 by norm_num)
      change (Finset.univ.image r ∪ insert (aeval P.x (p 0))⁻¹
        (Finset.univ.image fun l => (aeval r (R l).leadingCoeff)⁻¹)).card ≤ G^[3] g
      omega
    · intro v hWitness
      simp only [𝒢, Finset.mem_union, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hWitness
      rcases hWitness with ⟨i, rfl⟩ | rfl | ⟨l, rfl⟩
      · exact exceptional_mono (hInd2 (by norm_num : 1 ≤ 3)) (hrs i)
      · exact hinv P.x (p 0) (hpb 0) (hxm (hInd2 (by norm_num : 0 ≤ 2)))
      · exact hinv r _ ((hRb l).2 _) fun i => exceptional_mono (hInd2 (by norm_num : 1 ≤ 2)) (hrs i)
  have hFrameCond : E.StructuralData (G^[3] g) P.x := by
    refine ⟨?_, ?_, hxm (hInd2 (by norm_num : 0 ≤ 3))⟩
    · change Fintype.card (Fin P.n) ≤ _
      have := hInd2 (show 1 ≤ 3 by norm_num)
      rw [Fintype.card_fin]
      omega
    · have := hInd2 (show 1 ≤ 3 by norm_num)
      rw [Fintype.card_fin]
      omega
  obtain ⟨h, hBoundAux5, hhNonneg2, hPoint4⟩ := point E (G^[3] g) (Fin (P.M + 1)) P.x 𝒢 hFrameCond P.auxProof hFew
  obtain ⟨N, hNBound, hNAux, hNz⟩ := additionLawsExistIff.2.2.2.2.2.2.2.2.1 E (G (G^[3] g)) (Fin (P.M + 1)) P.x T h rfl
    (hxm (hInd2 (by norm_num : 0 ≤ 4))) hBoundAux5 hhNonneg2
  intro F _ _ y hy
  by_cases hyh : aeval y h = 0
  · left
    exact ⟨N, hNBound, PolynomialBoundProperties.polynomial_bound_mono (hL.le (i := 5) le_rfl (by norm_num)) hNAux, hNz F y hy hyh⟩
  right
  obtain ⟨z, hGeneratorsMem2, hzx⟩ := hPoint4 F y hy hyh
  have hxA : ∀ l, P.x l ∈ z.A := fun l => (hzx l).1
  have hrAux3 : ∀ i, r i ∈ z.A := fun i =>
    hGeneratorsMem2 _ (Finset.mem_union_left _ (Finset.mem_image_of_mem r (Finset.mem_univ i)))
  have hpAux2 : ∀ j, aeval P.x (p j) ∈ z.A ∧ z.val (aeval P.x (p j)) = aeval y (p j) := by
    intro j
    obtain ⟨h1, h2⟩ := aeval_mem_and_val_aeval11 z hxA (p j)
    exact ⟨h1, h2.trans (congrArg (fun v => aeval v (p j)) (funext fun l => (hzx l).2))⟩
  obtain ⟨w, hw⟩ : ∃ w : Fin P.n → F, w = fun i => z.val (r i) := ⟨_, rfl⟩
  have hwq : ∀ i, w i = aeval y (p i.succ) / aeval y (p 0) := by
    intro i
    have hfNeZero2 : f 0 ≠ 0 := fun h0 => hind.ne_zero i (by simp [hr, h0])
    have hp0 : aeval P.x (p 0) ≠ 0 := by
      rw [← hSection, hq, div_mul_cancel₀ _ hfNeZero2]
      exact Finset.prod_ne_zero_iff.2 fun j _ => hNonneg6 j
    have hInvMemA2 : (aeval P.x (p 0))⁻¹ ∈ z.A :=
      hGeneratorsMem2 _ (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
    have hy0 : aeval y (p 0) ≠ 0 := by
      rw [← (hpAux2 0).2]
      exact val_ne_zero_of_inv_mem z (hpAux2 0).1 hInvMemA2 hp0
    have hrel : r i * aeval P.x (p 0) = aeval P.x (p i.succ) := by
      rw [← hSection, ← hSection, hr]
      field_simp
    have h1 := mem_and_val_mul z (hrAux3 i) (hpAux2 0).1
    rw [hrel, (hpAux2 0).2, (hpAux2 i.succ).2] at h1
    rw [hw]
    exact eq_div_of_mul_eq hy0 h1.symm
  set L := logHeight fun j => aeval y (p j) with hLDef
  have hHtBound : ∀ i, ht (w i) ≤ L / finrank ℚ F := by
    intro i
    rw [ht, hwq i, logHeight₁_div_eq_logHeight]
    gcongr
    have h1 : (![aeval y (p i.succ), aeval y (p 0)] : Fin 2 → F) = (fun j => aeval y (p j)) ∘ ![i.succ, 0] := by
      funext k
      fin_cases k <;> rfl
    rw [h1]
    exact logHeight_comp_le _ _
  have hRoot5 : ∀ l, ht (y l) ≤ G (G^[2] g) * (1 + ∑ i, ht (w i)) := by
    intro l
    have hMemA := aeval_mem_and_val_aeval11 z hrAux3 (R l).leadingCoeff
    have hci : (aeval r (R l).leadingCoeff)⁻¹ ∈ z.A :=
      hGeneratorsMem2 _ (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ l))))
    have hWeightLeFour : aeval w ((R l).coeff (R l).natDegree) ≠ 0 := by
      rw [hw, ← Polynomial.leadingCoeff, ← hMemA.2]
      exact val_ne_zero_of_inv_mem z hMemA.1 hci (hUpper2 l)
    have hu : ∀ o : Option (Fin P.n), o.elim (P.x l) r ∈ z.A := by
      rintro (_ | i)
      · exact hxA l
      · exact hrAux3 i
    have h0 : z.val (aeval (fun o : Option (Fin P.n) => o.elim (P.x l) r) (H l)) =
        aeval (fun o : Option (Fin P.n) => z.val (o.elim (P.x l) r)) (H l) := (aeval_mem_and_val_aeval11 z hu (H l)).2
    rw [hEstimate11 l, val_zero2] at h0
    have hFun : (fun o : Option (Fin P.n) => o.elim (y l) w) = fun o => z.val (o.elim (P.x l) r) := by
      funext o
      cases o <;> simp [(hzx l).2, hw]
    have heval : (R l).eval₂ (aeval w).toRingHom (y l) = 0 := by
      rw [hR, eval_option_equiv_left_eq_aeval5, hFun, ← h0]
    exact root (G^[2] g) F (Fin P.n) w (y l) (R l) (hRb l) ⟨_, hWeightLeFour⟩ heval
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 finrank_pos
  have hLBound : 0 ≤ L := logHeight_nonneg _
  have hCoord : ∀ l, logHeight₁ (y l) ≤ (((P.n + 1) * G (G^[2] g) : ℕ) : ℝ) * (finrank ℚ F + L) := by
    intro l
    have h1 : ∑ i, ht (w i) ≤ P.n * (L / finrank ℚ F) := by
      calc ∑ i, ht (w i) ≤ ∑ _i : Fin P.n, L / finrank ℚ F := Finset.sum_le_sum fun i _ => hHtBound i
        _ = P.n * (L / finrank ℚ F) := by simp
    have h2 : ht (y l) ≤ G (G^[2] g) * (1 + P.n * (L / finrank ℚ F)) := (hRoot5 l).trans (by gcongr)
    have general_type_specialization_of_inputs : logHeight₁ (y l) = finrank ℚ F * ht (y l) := by
      rw [ht]
      field_simp
    have hCNonneg : (0 : ℝ) ≤ G (G^[2] g) := Nat.cast_nonneg _
    have hnNonneg : (0 : ℝ) ≤ P.n := Nat.cast_nonneg _
    rw [general_type_specialization_of_inputs]
    calc (finrank ℚ F : ℝ) * ht (y l) ≤ finrank ℚ F * (G (G^[2] g) * (1 + P.n * (L / finrank ℚ F))) := by
          gcongr
      _ = G (G^[2] g) * (finrank ℚ F + P.n * L) := by
          field_simp
      _ ≤ _ := by
          push_cast
          nlinarith [mul_nonneg (mul_nonneg hCNonneg hnNonneg) hd.le, mul_nonneg hCNonneg hLBound]
  have hPowLe : (P.M + 1) * ((P.n + 1) * G (G^[2] g)) ≤ G' g := by
    have e1 : (P.n + 1) * G (G^[2] g) ≤ G^[4] g := hG.val_prod_le_add (i := 3) (hn1.trans (hInd2 (by norm_num))) le_rfl
    exact hL.le (hG.val_prod_le_add (i := 4) (hM1.trans (hInd2 (by norm_num))) e1) (by norm_num)
  calc logHeight y ≤ ∑ l, logHeight₁ (y l) := log_height_le_sum_log_height_single y
    _ ≤ ∑ _l : Fin (P.M + 1), (((P.n + 1) * G (G^[2] g) : ℕ) : ℝ) * (finrank ℚ F + L) :=
        Finset.sum_le_sum fun l _ => hCoord l
    _ = (((P.M + 1) * ((P.n + 1) * G (G^[2] g)) : ℕ) : ℝ) * (finrank ℚ F + L) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ G' g * (finrank ℚ F + L) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hPowLe) (by positivity)

end ArithmeticCore.V.Bounded2.ExplicitInequalities2
