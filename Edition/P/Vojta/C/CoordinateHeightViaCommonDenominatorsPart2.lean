/- Reading edition
Combines polynomial size and specialization estimates with a common denominator identity
to reduce coordinate height bounds to bounds for polynomial relations.
-/

module

public import P.Vojta.E.EffectiveSpecializationHeightReductions
public import P.Vojta.G.GrowthIterationAndJumpClosure
public import P.AdditionalResults.P.PublicModuleForwarder
public import P.Vojta.D.DerivationDimensionBoundsIndependence
public import P.Vojta.L.LocalToGlobalPolynomialHeightBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Vojta.Lang2
open StatementData NumberField Height MvPolynomial Module

private theorem bounded_mono121 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P)
    (hg : g ≤ g') : Bounded2 g' P :=
  ⟨hP.1.trans hg, hP.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

private theorem bounded_one {σ : Type} (g : ℕ) : Bounded2 g (1 : MvPolynomial σ ℤ) := by
  simp [Bounded2, Nat.one_le_two_pow]

private theorem alg_of_size_mono2 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : AlgOfSize2 g y x) (hg : g ≤ g') : AlgOfSize2 g' y x := by
  obtain ⟨H, hH, hb, hx⟩ := h
  exact ⟨H, hH, bounded_mono121 hb hg, hx⟩

private theorem bounded_mul32 {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded2 g P)
    (hQ : Bounded2 g' Q) : Bounded2 (g + g') (P * Q) := by
  obtain ⟨-, -, -, -, -, -, h, -⟩ := polynomial_bound_properties2 σ σ g g' P Q
  exact h hP hQ

private theorem bounded_prod18 {σ τ : Type} {g : ℕ} (s : Finset τ) (f : τ → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, Bounded2 g (f i)) : Bounded2 (s.card * g) (∏ i ∈ s, f i) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := polynomial_bound_properties2 σ τ g g 0 0
  exact (h s f hf).2

private theorem univariate_coefficient_bound_of_bounded2 {σ : Type} {g : ℕ} {R : MvPolynomial (Option σ) ℤ}
    (hR : Bounded2 g R) : UnivariateCoefficientBound g (optionEquivLeft ℤ σ R) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := polynomial_bound_properties2 σ σ g g 0 0
  exact h R hR

private theorem aeval_option_eq_eval_two2 {σ A : Type} [CommRing A] (a : A) (v : σ → A)
    (P : MvPolynomial (Option σ) ℤ) :
    aeval (fun o : Option σ => o.elim a v) P =
      (optionEquivLeft ℤ σ P).eval₂ (aeval v).toRingHom a := by
  induction P using MvPolynomial.induction_on with
  | C r => rw [optionEquivLeft_C, Polynomial.eval₂_C]; simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp => cases o <;> simp [hp, optionEquivLeft_X_none, optionEquivLeft_X_some]

private theorem aeval_ne_zero_of_algebraic_independent2 {τ K : Type} [Field K] [CharZero K] {y : τ → K}
    (hy : AlgebraicIndependent ℚ y) {c : MvPolynomial τ ℤ} (hc : c ≠ 0) : aeval y c ≠ 0 := by
  intro h
  rw [← MvPolynomial.aeval_map_algebraMap ℚ] at h
  refine hc (map_injective _ (algebraMap ℤ ℚ).injective_int ?_)
  rw [algebraicIndependent_iff.1 hy _ h, map_zero]

private theorem mem_and_val_aeval_int3 {ι K F : Type} [Field K] [Field F] (z : RationalPoint2 K F) (w : ι → K)
    (hw : ∀ l, w l ∈ z.A) (Q : MvPolynomial ι ℤ) :
    aeval w Q ∈ z.A ∧ z.val (aeval w Q) = aeval (z.val ∘ w) Q := by
  classical
  set ψ : MvPolynomial ι ℤ →+* z.A := eval₂Hom (Int.castRingHom z.A) fun l => ⟨w l, hw l⟩
  have h1 : z.A.subtype.comp ψ = (aeval w).toRingHom :=
    ringHom_ext (fun r => by simp [ψ]) fun l => by simp [ψ]
  have h2 : z.φ.comp ψ = (aeval (z.val ∘ w)).toRingHom :=
    ringHom_ext (fun r => by simp [ψ]) fun l => by simp [ψ, RationalPoint2.val, hw l]
  have e : aeval w Q = ψ Q := (congrArg (· Q) h1).symm
  have hmem : aeval w Q ∈ z.A := e ▸ (ψ Q).2
  refine ⟨hmem, ?_⟩
  rw [RationalPoint2.val, dite_eq_left hmem, show (⟨aeval w Q, hmem⟩ : z.A) = ψ Q from Subtype.ext e]
  exact congrArg (· Q) h2

private theorem val_zero2 {K F : Type} [Field K] [Field F] (z : RationalPoint2 K F) : z.val 0 = 0 := by
  rw [RationalPoint2.val, dite_eq_left z.A.zero_mem]
  exact map_zero z.φ

private theorem val_mul29 {K F : Type} [Field K] [Field F] (z : RationalPoint2 K F) {a b : K}
    (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a * b) = z.val a * z.val b := by
  rw [RationalPoint2.val, dite_eq_left (z.A.mul_mem ha hb), RationalPoint2.val, dite_eq_left ha, RationalPoint2.val,
    dite_eq_left hb, ← map_mul]
  rfl

private theorem val_ne_zero_of_inv_mem {K F : Type} [Field K] [Field F] (z : RationalPoint2 K F) {a : K} (ha : a ≠ 0)
    (h : a ∈ z.A) (h' : a⁻¹ ∈ z.A) : z.val a ≠ 0 := by
  have e := congrArg z.φ (show (⟨a, h⟩ : z.A) * ⟨a⁻¹, h'⟩ = 1 from Subtype.ext (mul_inv_cancel₀ ha))
  rw [map_mul, map_one] at e
  rw [RationalPoint2.val, dite_eq_left h]
  exact left_ne_zero_of_mul_eq_one e

private theorem log_height_div_le_log_height2 {F : Type} [Field F] [AdmissibleAbsValues F] {N : ℕ}
    (v : Fin N → F) (i j : Fin N) : logHeight₁ (v i / v j) ≤ logHeight v := by
  rw [logHeight₁_div_eq_logHeight,
    show (![v i, v j] : Fin 2 → F) = v ∘ ![i, j] by ext k; fin_cases k <;> rfl]
  exact logHeight_comp_le _ _

private theorem clear_coordinate_ratio_denominators {σ K : Type} [Field K] {N : ℕ} (x : σ → K) (f : Fin (N + 1) → K)
    (a b : Fin (N + 1) → MvPolynomial σ ℤ)
    (hab : ∀ i, aeval x (b i) * (f i / f 0) = aeval x (a i)) (i : Fin (N + 1)) :
    (∏ j, aeval x (b j)) / f 0 * f i = aeval x (a i * ∏ j ∈ Finset.univ.erase i, b j) := by
  rw [map_mul, map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← hab i]
  ring

theorem coordinate_height_reduction : CoordinateHeightReduction2 := by
  intro G G' hG hL hPAux hR g P T f hBControl hind hq
  classical
  have hgGrowth := hG.1
  obtain ⟨hMAux8, hResult2, hSize5, -, -, -, -, -, hGSize, -⟩ := hL
  let E : IndependentParameterField := { K := P.K, τ := Fin P.n, y := P.x ∘ T, indep := hBControl.2.1 }
  set ρ : Fin P.n → P.K := fun i => f i.succ / f 0 with hρ
  have hxs : ∀ l, AlgOfSize2 g E.y (P.x l) := hBControl.2.2.1
  have hRhoAux5 : ∀ i, AlgOfSize2 (G^[1] g) E.y (ρ i) := fun i =>
    (hResult2 E g (Fin (P.M + 1))).1 P.x (ρ i) hxs (hq i.succ)
  choose a b ha hb hNonneg6 hab using hq
  set p : Fin (P.n + 1) → MvPolynomial (Fin (P.M + 1)) ℤ :=
    fun i => a i * ∏ j ∈ Finset.univ.erase i, b j with hp
  set q : P.K := (∏ j, aeval P.x (b j)) / f 0 with hqDef
  have hqf : ∀ i, q * f i = aeval P.x (p i) := clear_coordinate_ratio_denominators P.x f a b hab
  have hn : P.n ≤ P.M + 1 := by
    simpa using Fintype.card_le_of_injective T hBControl.2.1.injective.of_comp
  have hg1 : g ≤ G^[1] g := hgGrowth.le_growth_iterate 1 g
  have hn1 : P.n + 1 ≤ G^[1] g := by have := hgGrowth.add_two_le_growth g; have := hBControl.1; simp; omega
  have hM1 : P.M + 1 ≤ G^[1] g := by have := hgGrowth.add_two_le_growth g; have := hBControl.1; simp; omega
  have hnNonneg : P.n ≤ G^[1] g := (Nat.le_succ _).trans hn1
  have hSumLeG3 : P.n + (P.M + 1) + 1 ≤ G^[3] g :=
    hgGrowth.val_add_le (hgGrowth.val_add_le hnNonneg hM1) ((by omega : 1 ≤ P.M + 1).trans (hgGrowth.up hM1 (by norm_num)))
  have hpb : ∀ i, Bounded2 (G^[3] g) (p i) := fun i => by
    refine bounded_mono121 (bounded_mul32 (ha i) (bounded_prod18 _ _ fun j _ => hb j)) ?_
    have hc : (Finset.univ.erase i).card ≤ G^[1] g := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
        Nat.add_sub_cancel]
      exact hnNonneg
    exact hgGrowth.val_add_le (hgGrowth.up hg1 (by norm_num)) (hgGrowth.val_prod_le_add hc hg1)
  have hOneLe : ∀ l, ∃ R : MvPolynomial (Option (Fin P.n)) ℤ, R ≠ 0 ∧ Bounded2 (G^[2] g) R ∧
      aeval (fun o : Option (Fin P.n) => o.elim (P.x l) ρ) R = 0 := fun l => by
    refine hSize5 E (G^[1] g) (Option (Fin P.n)) _ ⟨?_, ?_, ?_⟩ ?_
    · exact (Fintype.card_fin _).trans_le hnNonneg
    · simpa using hn1
    · rintro (_ | i)
      exacts [alg_of_size_mono2 (hxs l) hg1, hRhoAux5 i]
    · intro hi
      refine ArithmeticCore.V.Northcott3.not_alg_indep_of_derivation_basis P.shiftDerivation (Fin.cons (P.x l) ρ) ?_
      have e : (Fin.cons (P.x l) ρ : Fin (P.n + 1) → P.K) =
          (fun o : Option (Fin P.n) => o.elim (P.x l) ρ) ∘ finSuccEquiv P.n := by
        ext k
        refine Fin.cases ?_ (fun i => ?_) k <;> simp
      rw [e]
      exact hi.comp _ (finSuccEquiv P.n).injective
  choose R hSizePos2 hRb hRescale using hOneLe
  set c : Fin (P.M + 1) → MvPolynomial (Fin P.n) ℤ :=
    fun l => (optionEquivLeft ℤ (Fin P.n) (R l)).leadingCoeff with hc
  have hc0 : ∀ l, c l ≠ 0 := fun l =>
    Polynomial.leadingCoeff_ne_zero.2 (by simpa using hSizePos2 l)
  have hcs : ∀ l, AlgOfSize2 (G^[4] g) E.y (aeval ρ (c l))⁻¹ := fun l => by
    have h1 : AlgOfSize2 (G^[3] g) E.y (aeval ρ (c l)) :=
      (hResult2 E (G^[2] g) (Fin P.n)).1 ρ _
        (fun i => alg_of_size_mono2 (hRhoAux5 i) (hgGrowth.iterate_growth_le_tower (by norm_num) le_rfl))
        ⟨c l, 1, (univariate_coefficient_bound_of_bounded2 (hRb l)).2 _, bounded_one _, by simp, by simp⟩
    exact (hMAux8 E _ _ _ h1 h1).2.2.2.1
  have hInvAlgOfSize : AlgOfSize2 (G^[5] g) E.y (aeval P.x (p 0))⁻¹ := by
    have h1 : AlgOfSize2 (G^[4] g) E.y (aeval P.x (p 0)) :=
      (hResult2 E (G^[3] g) (Fin (P.M + 1))).1 P.x _
        (fun l => alg_of_size_mono2 (hxs l) (hgGrowth.le_growth_iterate 3 g))
        ⟨p 0, 1, hpb 0, bounded_one _, by simp, by simp⟩
    exact (hMAux8 E _ _ _ h1 h1).2.2.2.1
  set 𝒢 : Finset P.K := insert (aeval P.x (p 0))⁻¹
    (Finset.univ.image ρ ∪ Finset.univ.image fun l => (aeval ρ (c l))⁻¹) with h𝒢
  have hFewOpt : Field.IsAdmissible8 (G^[5] g) E.y 𝒢 := by
    refine ⟨?_, ?_⟩
    · have hcard : 𝒢.card ≤ P.n + (P.M + 1) + 1 :=
        (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ((Finset.card_union_le _ _).trans
          (Nat.add_le_add (Finset.card_image_le.trans (by simp))
            (Finset.card_image_le.trans (by simp)))) 1)
      exact hcard.trans (hgGrowth.up hSumLeG3 (by norm_num))
    · intro w hw
      rw [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hw
      rcases hw with rfl | ⟨i, -, rfl⟩ | ⟨l, -, rfl⟩
      · exact hInvAlgOfSize
      · exact alg_of_size_mono2 (hRhoAux5 i) (hgGrowth.iterate_growth_le_tower (by norm_num) le_rfl)
      · exact alg_of_size_mono2 (hcs l) (hgGrowth.iterate_growth_le_tower (by norm_num) le_rfl)
  obtain ⟨h, hBoundAux5, hhx, hPoint4⟩ := hPAux E (G^[5] g) (Fin (P.M + 1)) P.x 𝒢
    ⟨(Fintype.card_fin _).trans_le (hgGrowth.up hnNonneg (by norm_num)),
      (Fintype.card_fin _).trans_le (hgGrowth.up hM1 (by norm_num)),
      fun l => alg_of_size_mono2 (hxs l) (hgGrowth.le_growth_iterate 5 g)⟩ P.auxProof hFewOpt
  obtain ⟨H, hHNonneg, hErrorBound, hEstimate11⟩ := hGSize E (G^[6] g) (Fin (P.M + 1)) P.x T h rfl
    (fun l => alg_of_size_mono2 (hxs l) (hgGrowth.le_growth_iterate 6 g)) hBoundAux5 hhx
  refine ⟨p, q, fun i => ⟨bounded_mono121 (hpb i) (hG.le le_rfl (by norm_num)), hqf i⟩, ?_⟩
  intro F _ _ y hy
  by_cases hhy : aeval y h = 0
  · exact Or.inl ⟨H, hHNonneg, bounded_mono121 hErrorBound (hG.le (i := 7) le_rfl (by norm_num)), hEstimate11 F y hy hhy⟩
  right
  obtain ⟨z, hGeneratorsMem2, hzx⟩ := hPoint4 F y hy hhy
  have hxA : ∀ l, P.x l ∈ z.A := fun l => (hzx l).1
  have hVal2 : ∀ Q, z.val (aeval P.x Q) = aeval y Q := fun Q => by
    rw [(mem_and_val_aeval_int3 z P.x hxA Q).2]
    exact congrArg (aeval · Q) (funext fun l => (hzx l).2)
  have hLiftMap2 : ∀ i, ρ i ∈ z.A := fun i =>
    hGeneratorsMem2 _ (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _
      (Finset.mem_univ i))))
  have hMemA : ∀ l, (aeval ρ (c l))⁻¹ ∈ z.A := fun l =>
    hGeneratorsMem2 _ (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _
      (Finset.mem_univ l))))
  set projectiveDenominator : Fin (P.n + 1) → F := fun i => aeval y (p i) with hpy
  have hValInv : ∀ i, logHeight₁ (z.val (ρ i)) ≤ logHeight projectiveDenominator := fun i => by
    have hfNeZero2 : f 0 ≠ 0 := fun h0 => by
      have h := hind.transcendental i
      rw [show ρ i = 0 by simp [hρ, h0]] at h
      exact h isAlgebraic_zero
    have hp0 : aeval P.x (p 0) ≠ 0 := by
      rw [← hqf 0]
      exact mul_ne_zero (div_ne_zero (Finset.prod_ne_zero_iff.2 fun j _ => hNonneg6 j) hfNeZero2) hfNeZero2
    have hrel : aeval P.x (p 0) * ρ i = aeval P.x (p i.succ) := by
      rw [← hqf 0, ← hqf i.succ, hρ]
      field_simp
    have hEvalAux18 := (mem_and_val_aeval_int3 z P.x hxA (p 0)).1
    have hu0 : projectiveDenominator 0 ≠ 0 := by
      rw [show projectiveDenominator 0 = aeval y (p 0) from rfl, ← hVal2]
      exact val_ne_zero_of_inv_mem z hp0 hEvalAux18 (hGeneratorsMem2 _ (Finset.mem_insert_self _ _))
    have e : z.val (ρ i) = projectiveDenominator i.succ / projectiveDenominator 0 := by
      rw [eq_div_iff hu0, show projectiveDenominator i.succ = aeval y (p i.succ) from rfl,
        show projectiveDenominator 0 = aeval y (p 0) from rfl, ← hVal2, ← hVal2, ← hrel, val_mul29 z hEvalAux18 (hLiftMap2 i),
        mul_comm]
    rw [e]
    exact log_height_div_le_log_height2 projectiveDenominator i.succ 0
  have hRoot5 : ∀ l, ht (y l) ≤ G (G^[2] g) * (1 + ∑ i, ht (z.val (ρ i))) := fun l => by
    have hAnalyticAux : ∀ o : Option (Fin P.n), o.elim (P.x l) ρ ∈ z.A := by
      rintro (_ | i)
      exacts [hxA l, hLiftMap2 i]
    have hRootEq := (mem_and_val_aeval_int3 z _ hAnalyticAux (R l)).2
    rw [hRescale l, val_zero2] at hRootEq
    have e : z.val ∘ (fun o : Option (Fin P.n) => o.elim (P.x l) ρ) =
        fun o => o.elim (y l) (z.val ∘ ρ) := by
      funext o
      cases o <;> simp [(hzx l).2]
    rw [e, aeval_option_eq_eval_two2] at hRootEq
    refine hR (G^[2] g) F (Fin P.n) (z.val ∘ ρ) (y l) _ (univariate_coefficient_bound_of_bounded2 (hRb l))
      ⟨(optionEquivLeft ℤ (Fin P.n) (R l)).natDegree, ?_⟩ hRootEq.symm
    have hWitness := mem_and_val_aeval_int3 z ρ hLiftMap2 (c l)
    change aeval (z.val ∘ ρ) (c l) ≠ 0
    rw [← hWitness.2]
    exact val_ne_zero_of_inv_mem z (aeval_ne_zero_of_algebraic_independent2 hind (hc0 l)) hWitness.1 (hMemA l)
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hLBound : 0 ≤ logHeight projectiveDenominator := logHeight_nonneg _
  set FieldEmbeddingTransfer : ℝ := (G (G^[2] g) : ℝ) with hCLe
  have hCLe : 0 ≤ FieldEmbeddingTransfer := Nat.cast_nonneg _
  have hCoord : ∀ l, logHeight₁ (y l) ≤ FieldEmbeddingTransfer * (finrank ℚ F + P.n * logHeight projectiveDenominator) := fun l => by
    have h2 : ∑ i, ht (z.val (ρ i)) ≤ P.n * (logHeight projectiveDenominator / finrank ℚ F) :=
      (Finset.sum_le_sum fun i _ => div_le_div_of_nonneg_right (hValInv i) hd.le).trans
        (by simp)
    have h3 : logHeight₁ (y l) = finrank ℚ F * ht (y l) := by
      rw [ht]; field_simp
    rw [h3]
    calc (finrank ℚ F : ℝ) * ht (y l)
        ≤ finrank ℚ F * (FieldEmbeddingTransfer * (1 + P.n * (logHeight projectiveDenominator / finrank ℚ F))) :=
          mul_le_mul_of_nonneg_left ((hRoot5 l).trans
            (mul_le_mul_of_nonneg_left (by linarith) hCLe)) hd.le
      _ = FieldEmbeddingTransfer * (finrank ℚ F + P.n * logHeight projectiveDenominator) := by field_simp
  have hconst : (P.M + 1) * (P.n + 1) * G (G^[2] g) ≤ G' g := by
    have h4 : (P.M + 1) * (P.n + 1) ≤ G^[4] g :=
      hgGrowth.val_prod_le_add (hgGrowth.up hM1 (by norm_num : 1 ≤ 3)) (hgGrowth.up hn1 (by norm_num : 1 ≤ 3))
    have h3 : G (G^[2] g) ≤ G^[4] g :=
      hgGrowth.up (Function.iterate_succ_apply' G 2 g).ge (by norm_num : 3 ≤ 4)
    exact hG.le (hgGrowth.val_prod_le_add h4 h3) (by norm_num : 5 ≤ 99)
  calc logHeight y ≤ ∑ l, logHeight₁ (y l) := ArithmeticCore.V.Northcott3.log_height_le_sum_log_height_one3 y
    _ ≤ ∑ _l : Fin (P.M + 1), FieldEmbeddingTransfer * (finrank ℚ F + P.n * logHeight projectiveDenominator) :=
      Finset.sum_le_sum fun l _ => hCoord l
    _ = (P.M + 1) * FieldEmbeddingTransfer * (finrank ℚ F + P.n * logHeight projectiveDenominator) := by simp; ring
    _ ≤ (P.M + 1) * FieldEmbeddingTransfer * ((P.n + 1) * (finrank ℚ F + logHeight projectiveDenominator)) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    _ = ((P.M + 1) * (P.n + 1) * G (G^[2] g) : ℕ) * (finrank ℚ F + logHeight projectiveDenominator) := by
      push_cast; ring
    _ ≤ G' g * (finrank ℚ F + logHeight projectiveDenominator) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hconst) (by positivity)

end ArithmeticCore.V.Vojta.Lang2
