/- Reading edition
Selects independent parameters witnessing dependence and repeatedly differentiates a
specialized relation while controlling its degree and coefficient sum until a partial
derivative evaluates nontrivially.
-/

module

public import P.Vojta.A.AlgebraicSizeEstimateAssembly

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Vojta.Size2
open MvPolynomial

private def coeffL1Norm6 {σ : Type} (P : MvPolynomial σ ℤ) : ℕ :=
  ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem coeff_pderiv2 {σ R : Type} [CommRing R] (i : σ) (P : MvPolynomial σ R)
    (t : σ →₀ ℕ) :
    (pderiv i P).coeff t = P.coeff (t + Finsupp.single i 1) * ((t i : R) + 1) := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial u a =>
    rw [pderiv_monomial, coeff_monomial, coeff_monomial]
    by_cases h1 : u = t + Finsupp.single i 1
    · subst h1
      simp [Finsupp.add_apply]
    · simp only [h1, ↓reduceIte, zero_mul]
      split_ifs with h2
      · have hu : u i = 0 := by
          by_contra hu
          apply h1
          rw [← h2]
          exact (tsub_add_cancel_of_le
            (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hu))).symm
        rw [hu, Nat.cast_zero, mul_zero]
      · rfl
  | add p q hp hq =>
    simp [hp, hq, add_mul]

private theorem sum_exponents_add_single_one3 {σ : Type} (t : σ →₀ ℕ) (i : σ) :
    ((t + Finsupp.single i 1).sum fun _ e => e) = (t.sum fun _ e => e) + 1 := by
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]

private theorem degree_succ_le_of_mem_pderiv_support {σ R : Type} [CommRing R] {i : σ}
    {P : MvPolynomial σ R} {t : σ →₀ ℕ} (ht : t ∈ (pderiv i P).support) :
    (t.sum fun _ e => e) + 1 ≤ P.totalDegree := by
  rw [mem_support_iff, coeff_pderiv2] at ht
  have h := le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul ht))
  rwa [sum_exponents_add_single_one3] at h

private theorem total_degree_pderiv_lt_of_ne_zero2 {σ R : Type} [CommRing R] {i : σ} {P : MvPolynomial σ R}
    (h : pderiv i P ≠ 0) : (pderiv i P).totalDegree < P.totalDegree := by
  obtain ⟨t, ht⟩ := Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp h)
  have h0 := degree_succ_le_of_mem_pderiv_support ht
  have hle : (pderiv i P).totalDegree ≤ P.totalDegree - 1 :=
    Finset.sup_le fun s hs => by have := degree_succ_le_of_mem_pderiv_support hs; omega
  omega

private theorem coeff_l1_norm_pderiv_le2 {σ : Type} (i : σ) (P : MvPolynomial σ ℤ) :
    coeffL1Norm6 (pderiv i P) ≤ P.totalDegree * coeffL1Norm6 P := by
  classical
  unfold coeffL1Norm6
  calc ∑ t ∈ (pderiv i P).support, ((pderiv i P).coeff t).natAbs
      ≤ ∑ t ∈ (pderiv i P).support, P.totalDegree * (P.coeff (t + Finsupp.single i 1)).natAbs := by
        refine Finset.sum_le_sum fun t ht => ?_
        have hm : t + Finsupp.single i 1 ∈ P.support := by
          rw [mem_support_iff, coeff_pderiv2] at ht
          exact mem_support_iff.mpr (left_ne_zero_of_mul ht)
        have hle : t i + 1 ≤ P.totalDegree := by
          have := (monomial_le_degreeOf i hm).trans (degreeOf_le_totalDegree P i)
          simpa using this
        rw [coeff_pderiv2, Int.natAbs_mul, mul_comm,
          show ((t i : ℤ) + 1) = ((t i + 1 : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]
        exact Nat.mul_le_mul_right _ hle
    _ = P.totalDegree *
        ∑ a ∈ (pderiv i P).support.image (· + Finsupp.single i 1), (P.coeff a).natAbs := by
        rw [Finset.mul_sum, Finset.sum_image fun _ _ _ _ h => add_right_cancel h]
    _ ≤ P.totalDegree * ∑ a ∈ P.support, (P.coeff a).natAbs := by
        refine Nat.mul_le_mul_left _ (Finset.sum_le_sum_of_subset fun a ha => ?_)
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp ha
        rw [mem_support_iff, coeff_pderiv2] at ht
        exact mem_support_iff.mpr (left_ne_zero_of_mul ht)

private theorem coeff_l1_norm_rename_of_injective2 {σ τ : Type} {f : σ → τ} (hf : Function.Injective f)
    (P : MvPolynomial σ ℤ) : coeffL1Norm6 (rename f P) = coeffL1Norm6 P := by
  classical
  unfold coeffL1Norm6
  rw [support_rename_of_injective hf,
    Finset.sum_image fun _ _ _ _ h => Finsupp.mapDomain_injective hf h]
  simp_rw [coeff_rename_mapDomain f hf]

private def specializeLeft {γ ι K : Type} [Field K] (c : γ → K) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    MvPolynomial ι K :=
  aeval (Sum.elim (fun j => C (c j)) X) P

private theorem aeval_specialize_left {γ ι K : Type} [Field K] (c : γ → K) (z : ι → K)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : aeval z (specializeLeft c P) = aeval (Sum.elim c z) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [specializeLeft]
  | add p q hp hq => simp only [specializeLeft, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p n hp =>
    simp only [specializeLeft, map_mul] at hp ⊢
    rw [hp]
    rcases n with j | l <;> simp

private theorem specialize_left_pderiv {γ ι K : Type} [Field K] (c : γ → K) (i : ι)
    (P : MvPolynomial (γ ⊕ ι) ℤ) :
    specializeLeft c (pderiv (.inr i) P) = pderiv i (specializeLeft c P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp [specializeLeft]
  | add p q hp hq => simp only [specializeLeft, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p n hp =>
    simp only [specializeLeft, map_mul, pderiv_mul, map_add] at hp ⊢
    rw [hp]
    rcases n with j | l
    · simp [pderiv_X_of_ne (Sum.inl_ne_inr (a := j) (b := i))]
    · by_cases h : l = i
      · subst h
        simp
      · simp [pderiv_X_of_ne h, pderiv_X_of_ne (Sum.inr_injective.ne h)]

private theorem exists_pderiv_ne_zero_of_aeval_eq_zero {ι K : Type} [Field K] [CharZero K] {Q : MvPolynomial ι K}
    (z : ι → K) (hQ : Q ≠ 0) (hz : aeval z Q = 0) : ∃ i, pderiv i Q ≠ 0 := by
  classical
  obtain ⟨s, hs, i, hi⟩ : ∃ s ∈ Q.support, ∃ i, s i ≠ 0 := by
    by_contra h
    push Not at h
    have hC : Q = C (Q.coeff 0) := by
      ext m
      rw [coeff_C]
      by_cases hm : (0 : ι →₀ ℕ) = m
      · subst hm
        simp
      · simp only [hm, ↓reduceIte]
        by_contra hNonzero
        exact hm (Finsupp.ext fun j => by rw [Finsupp.zero_apply, h m (mem_support_iff.mpr hNonzero) j])
    rw [hC, aeval_C] at hz
    exact hQ (by rw [hC, show Q.coeff 0 = 0 from hz, map_zero])
  refine ⟨i, fun h0 => ?_⟩
  have hs' : s - Finsupp.single i 1 + Finsupp.single i 1 = s :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi))
  have : (pderiv i Q).coeff (s - Finsupp.single i 1) = 0 := by simp [h0]
  rw [coeff_pderiv2, hs'] at this
  exact mul_ne_zero (mem_support_iff.mp hs) (Nat.cast_add_one_ne_zero _) this

private theorem bounded_relation_by_pderiv_descent {γ ι K : Type} [Field K] [CharZero K] (c : γ → K)
    (z : ι → K) (D m : ℕ) : ∀ (k : ℕ) (P : MvPolynomial (γ ⊕ ι) ℤ), P.totalDegree ≤ m → m + k ≤ D →
      coeffL1Norm6 P ≤ D ^ k * 2 ^ D → specializeLeft c P ≠ 0 → aeval (Sum.elim c z) P = 0 →
      ∃ Q : MvPolynomial (γ ⊕ ι) ℤ, Q.totalDegree ≤ D ∧ coeffL1Norm6 Q ≤ D ^ D * 2 ^ D ∧
        aeval (Sum.elim c z) Q = 0 ∧ ∃ i, aeval (Sum.elim c z) (pderiv (.inr i) Q) ≠ 0 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro k P hPDeg hPAux hnorm hP0 hPz
  obtain ⟨i, hi⟩ := exists_pderiv_ne_zero_of_aeval_eq_zero z hP0 (by rwa [aeval_specialize_left])
  rw [← specialize_left_pderiv] at hi
  by_cases hPi : aeval (Sum.elim c z) (pderiv (.inr i) P) = 0
  · have hlt := total_degree_pderiv_lt_of_ne_zero2 fun h => hi (by rw [h, specializeLeft, map_zero])
    refine ih _ (hlt.trans_le hPDeg) (k + 1) _ le_rfl (by omega) ?_ hi hPi
    calc coeffL1Norm6 (pderiv (.inr i) P) ≤ P.totalDegree * coeffL1Norm6 P := coeff_l1_norm_pderiv_le2 _ _
      _ ≤ D * (D ^ k * 2 ^ D) := Nat.mul_le_mul (by omega) hnorm
      _ = D ^ (k + 1) * 2 ^ D := by ring
  · have hk : D ^ k ≤ D ^ D := by
      rcases Nat.eq_zero_or_pos D with hD | hD
      · obtain rfl : k = 0 := by omega
        simp [hD]
      · exact Nat.pow_le_pow_right hD (by omega)
    exact ⟨P, by omega, hnorm.trans (Nat.mul_le_mul_right _ hk), hPz, i, hPi⟩

private theorem exists_independent_dependence_witness {γ ι K : Type} [Finite γ] [Field K] [CharZero K]
    (c : γ → K) (z : ι → K) (hz : ¬ AlgebraicIndependent (gen c) z) : ∃ s : Finset γ,
      AlgebraicIndependent ℚ (fun j : s => c j) ∧
        ¬ AlgebraicIndependent ℚ (Sum.elim (fun j : s => c j) z) := by
  classical
  have := Fintype.ofFinite γ
  obtain ⟨s, hs, hmax⟩ :=
    (Finset.univ.filter fun s : Finset γ => AlgebraicIndepOn ℚ c ↑s).exists_max_image Finset.card
      ⟨∅, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.coe_empty]
        exact algebraicIndependent_empty_type⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs hmax
  refine ⟨s, hs, fun hind => hz ?_⟩
  set F := IntermediateField.adjoin ℚ (c '' s)
  have halg : ∀ j, IsAlgebraic F (c j) := by
    intro j
    by_cases hj : j ∈ s
    · exact isAlgebraic_algebraMap (⟨c j, IntermediateField.subset_adjoin _ _ ⟨j, hj, rfl⟩⟩ : F)
    · rw [IntermediateField.isAlgebraic_adjoin_iff]
      by_contra hNotAlg3
      have hIndepInsert := (AlgebraicIndepOn.insert_iff (by simpa using hj)).mpr ⟨hs, hNotAlg3⟩
      have := hmax (insert j s) (by simpa using hIndepInsert)
      rw [Finset.card_insert_of_notMem hj] at this
      omega
  have hF : AlgebraicIndependent F z := by
    have h := (AlgebraicIndependent.sumElim_iff.mp
      (by simpa using hind.comp Sum.swap Sum.swap_leftInverse.injective)).2
    rw [IntermediateField.algebraicIndependent_adjoin_iff, Set.image_eq_range]
    exact h
  have hle : F ≤ gen c := IntermediateField.adjoin.mono _ _ _ (Set.image_subset_range _ _)
  let _ : Algebra F (gen c) := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower F (gen c) K := .of_algebraMap_eq fun _ => rfl
  have hgen : gen c ≤ (IntermediateField.adjoin F (Set.range c)).restrictScalars ℚ :=
    IntermediateField.adjoin_le_iff.mpr fun _ h => IntermediateField.subset_adjoin F _ h
  have : Algebra.IsAlgebraic F (IntermediateField.adjoin F (Set.range c)) :=
    IntermediateField.isAlgebraic_adjoin fun _ ⟨j, hj⟩ => hj ▸ (halg j).isIntegral
  have : Algebra.IsAlgebraic F (gen c) := ⟨fun x => by
    rw [← isAlgebraic_algHom_iff (IsScalarTower.toAlgHom F (gen c) K) Subtype.val_injective]
    exact (Algebra.IsAlgebraic.isAlgebraic
      (⟨x, hgen x.2⟩ : IntermediateField.adjoin F (Set.range c))).algHom
        (IntermediateField.adjoin F (Set.range c)).val⟩
  exact hF.extendScalars (gen c)

private theorem alg_of_size_mono2 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize2 g y x) : AlgOfSize2 g' y x := by
  obtain ⟨H, hH, ⟨hd, hn⟩, hHProp⟩ := hx
  exact ⟨H, hH, ⟨hd.trans h, hn.trans (Nat.pow_le_pow_right two_pos h)⟩, hHProp⟩

private theorem growth_double_sq_add_growth_double_le_lift {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) :
    G (g + g) * G (g + g) + G (g + g) ≤ G' g := by
  obtain ⟨⟨hmono, hGBase⟩, hGRest⟩ := hG
  have hsq : ∀ b, b * b + b ≤ G b := fun b => le_trans (by
    nlinarith [Nat.pow_le_pow_right (show 0 < b + 2 by omega) (show 2 ≤ b + 2 by omega)]) (hGBase b)
  have hIdLe : id ≤ G := fun b => (Nat.le_add_left b (b * b)).trans (hsq b)
  have h1 : g + g ≤ G g := le_trans (by nlinarith) (hsq g)
  calc G (g + g) * G (g + g) + G (g + g) ≤ G (G (g + g)) := hsq _
    _ ≤ G^[3] g := hmono (hmono h1)
    _ ≤ G^[99] g := Function.monotone_iterate_of_id_le hIdLe (by norm_num) g
    _ ≤ G' g := hGRest g

theorem relative_dependence_bound_of_lift : RelativeRelationOfDependence := by
  intro G G' hG hLemma E g γ ι _ _ c z hc hz hind
  classical
  obtain ⟨s, hs, hSBasis⟩ := exists_independent_dependence_witness c z hind
  have hFrameCond : E.StructuralData (g + g) (Sum.elim (fun j : s => c j) z) := by
    refine ⟨by have := hc.1; omega, ?_, ?_⟩
    · rw [Fintype.card_sum, Fintype.card_coe]
      have := s.card_le_univ
      have := hc.2.1
      have := hz.2.1
      omega
    · rintro (j | l)
      · exact alg_of_size_mono2 (by omega) (hc.2.2 j)
      · exact alg_of_size_mono2 (by omega) (hz.2.2 l)
  obtain ⟨H, hHNonneg, ⟨hHDegree, hNormLe⟩, hEigen⟩ := hLemma E (g + g) (s ⊕ ι) _ hFrameCond hSBasis
  have hinj : Function.Injective (Sum.map (Subtype.val : s → γ) (id : ι → ι)) :=
    Sum.map_injective.mpr ⟨Subtype.val_injective, Function.injective_id⟩
  have hIndep33 :
      AlgebraicIndependent ℤ (Sum.elim (fun j : s => (C (c j) : MvPolynomial ι E.K)) X) := by
    have h := (AlgebraicIndependent.sumElim_comp (hs.restrictScalars (algebraMap ℤ ℚ).injective_int)
      (MvPolynomial.algebraicIndependent_X ι E.K)).comp Sum.swap Sum.swap_leftInverse.injective
    convert h using 1
    ext (j | l) <;> simp [MvPolynomial.algebraMap_eq]
  have hsub : specializeLeft c (rename (Sum.map Subtype.val id) H) ≠ 0 := by
    rw [specializeLeft, aeval_rename, Sum.elim_comp_map]
    exact fun h0 => hHNonneg (algebraicIndependent_iff.mp hIndep33 H h0)
  obtain ⟨Q, hQNonzero, hQDegLe, hQ, i, hi⟩ := bounded_relation_by_pderiv_descent c z (G (g + g)) (G (g + g)) 0
    (rename (Sum.map Subtype.val id) H) ((totalDegree_rename_le _ _).trans hHDegree)
    (Nat.add_zero _).le
    (by rw [coeff_l1_norm_rename_of_injective2 hinj, pow_zero, one_mul]; exact hNormLe) hsub
    (by rw [aeval_rename, Sum.elim_comp_map]; exact hEigen)
  have hb := growth_double_sq_add_growth_double_le_lift hG g
  refine ⟨Q, ⟨by omega, hQDegLe.trans ?_⟩, hQ, i, hi⟩
  calc G (g + g) ^ G (g + g) * 2 ^ G (g + g) ≤ (2 ^ G (g + g)) ^ G (g + g) * 2 ^ G (g + g) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _)
    _ = 2 ^ (G (g + g) * G (g + g) + G (g + g)) := by rw [← pow_mul, ← pow_add]
    _ ≤ 2 ^ G' g := Nat.pow_le_pow_right two_pos hb

end ArithmeticCore.V.Vojta.Size2
