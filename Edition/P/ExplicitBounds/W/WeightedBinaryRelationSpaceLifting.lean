/- Reading edition
Lifts weighted ideal elements to polynomials with controlled weights and combines monomial
estimates to establish membership in a product involving the graph relation space.
-/

import P.ExplicitBounds.W.WittWeightSubstitutionAndDifferences

section

noncomputable section
namespace ArithBounds.RothTheorem2
open ArithmeticCore
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

section lift
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {F : MvPolynomial (Fin 2) ℤ}

theorem exists_weight_lower_bound_preimage (hW : wittEvaluationExactWeight) {A : CoordPolynomial
    (PrimeCoordinates.PrimeFieldClosure p) (constDepth n)} {t : ℝ}
    (hA : A ∈ approximationIdeal p (PrimeCoordinates.PrimeFieldClosure p) (constDepth n) n (wittEvalForm p n F) t) :
    ∃ E₀ ∈ weightAtLeast p (extendedDepth n) (PrimeCoordinates.PrimeFieldClosure p) (extendWeights (ternaryWeights 0 1) 1) t,
        extendedSubstitution p n F E₀ = embedTwoIntoThree p n A := by
  have hCompEq : (extendedSubstitution p n F).comp (ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Unit =>
      n) fun _ => extendedWittDifference p n) =
      (embedTwoIntoThree p n).comp
          (ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Unit => n) fun _ => wittEvalForm p n F) := by
    refine MvPolynomial.algHom_ext fun u => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, ev, ev, aeval_X, aeval_X]
    exact (extended_substitution_difference_coeff p n F u.2).trans (WittVector.map_coeff _ _ _)
  have hφ : ∀ u : CoordIndex fun _ : Unit => n, (extendedWittDifference p n).coeff u.1.2 ∈
      exactWeight p (extendedDepth n) (PrimeCoordinates.PrimeFieldClosure p) (extendWeights (ternaryWeights 0 1) 1)
              ((1 : Unit → ℝ) u.1.1 * coordWeight p u) := by
    intro u
    have h := extended_difference_coeff_exact_weight (p := p) (n := n) hW 1 (w := extendWeights (ternaryWeights 0 1) 1)
        (by simp [extendWeights, ternaryWeights])
      (by simp [extendWeights]) u.2
    rw [Nat.cast_one, one_mul] at h
    show _ ∈ exactWeight _ _ _ _ (1 * ((p : ℝ) ^ (u.1.2 + 1) / (p : ℝ) ^ n))
    rw [one_mul]
    exact h
  have hA' : A ∈ Submodule.span (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (constDepth n))
      ((weightAtLeast p (fun _ : Unit => n) (PrimeCoordinates.PrimeFieldClosure p) 1 t).map
        (ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Unit => n) fun _ => wittEvalForm p n F).toLinearMap : Set _) := hA
  clear hA
  induction hA' using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨q, hq, rfl⟩ := Submodule.mem_map.1 (SetLike.mem_coe.1 hx)
    exact ⟨ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Unit => n) (fun _ => extendedWittDifference p n) q,
      aeval_mem_weight_at_least (fun u => (extendedWittDifference p n).coeff u.1.2) 1 hφ hq, AlgHom.congr_fun hCompEq q⟩
  | zero => exact ⟨0, zero_mem _, by rw [map_zero, map_zero]⟩
  | add x y _ _ hx hy =>
    obtain ⟨E₁, h₁, e₁⟩ := hx
    obtain ⟨E₂, h₂, e₂⟩ := hy
    exact ⟨E₁ + E₂, add_mem h₁ h₂, by rw [map_add, map_add, e₁, e₂]⟩
  | smul a x _ hx =>
    obtain ⟨E₁, h₁, e₁⟩ := hx
    have h₀ : embedBinaryInExtended p n a ∈ weightAtLeast p (extendedDepth n) (PrimeCoordinates.PrimeFieldClosure p) (extendWeights
        (ternaryWeights 0 1) 1) 0 :=
      mem_weightedDegGeOne.2 fun b _ => indexWeight_nonneg (extend_weights_nonneg (ternary_weights_nonneg le_rfl zero_le_one)
          zero_le_one) b
    have h₂ := mul_mem_weight_ge h₀ h₁
    rw [zero_add] at h₂
    exact ⟨embedBinaryInExtended p n a * E₁, h₂, by rw [map_mul, e₁, extended_substitution_embed_binary,
        smul_eq_mul, map_mul]⟩

theorem exists_exact_weight_preimage (hW : wittEvaluationExactWeight) {d : ℕ} (hF : F.IsHomogeneous d)
    {A : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (constDepth n)} {E t : ℝ} (hAMem7 :
        A ∈ exactWeight p (constDepth n) (PrimeCoordinates.PrimeFieldClosure p) 1 E)
    (hA : A ∈ approximationIdeal p (PrimeCoordinates.PrimeFieldClosure p) (constDepth n) n (wittEvalForm p n F) t) :
    ∃ E₁, E₁ ∈ exactWeight p (extendedDepth n) (PrimeCoordinates.PrimeFieldClosure p) (extendWeights (ternaryWeights 1 d) d) E ∧
      E₁ ∈ weightAtLeast p (extendedDepth n) (PrimeCoordinates.PrimeFieldClosure p) (extendWeights (ternaryWeights 0 1) 1) t ∧
          extendedSubstitution p n F E₁ = embedTwoIntoThree p n A := by
  classical
  obtain ⟨E₀, hE0Spec, hψ⟩ := exists_weight_lower_bound_preimage hW hA
  have hExactWeight : ∀ v, extendedSubstitutionCoord p n F v ∈ exactWeight p (fun _ : Fin 3 =>
      n) (PrimeCoordinates.PrimeFieldClosure p) (ternaryWeights
      1 d)
      (extendWeights (ternaryWeights 1 d) d v.1.1 * coordWeight p v) := by
    rintro ⟨⟨_ | l, j⟩, hj⟩
    · rw [extended_substitution_coord_none]
      have h := witt_relation_coeff_exact_weight (p := p) hW hF hj
      rw [mul_div_assoc] at h
      exact h
    · rw [extended_substitution_coord_some]
      have h := SevenSlotEmbedding.X_pow_mem_weightedHomog (p := p) (K := PrimeCoordinates.PrimeFieldClosure p) (ω := ternaryWeights 1 d)
        (dep := fun _ : Fin 3 => n) ⟨(l, j), hj⟩ 1
      rw [pow_one, Nat.cast_one, one_mul] at h
      exact h
  have hMonomialMem : ∀ (a : WittMultiIndex (extendedDepth n)) (x : PrimeCoordinates.PrimeFieldClosure p),
      extendedSubstitution p n F (monomial a x) ∈
      exactWeight p (fun _ : Fin 3 => n) (PrimeCoordinates.PrimeFieldClosure p) (ternaryWeights 1 d)
              (indexWeight p (extendWeights (ternaryWeights 1 d) d) a) :=
    fun a x => aeval_monomial_mem_exact_weight _ _ hExactWeight a x
  obtain ⟨S₁, hS₁⟩ : ∃ S₁, S₁ = ∑ a ∈ E₀.support.filter
      (fun a => indexWeight p (extendWeights (ternaryWeights 1 d) d) a = E),
      monomial a (E₀.coeff a) := ⟨_, rfl⟩
  obtain ⟨S₂, hS₂⟩ : ∃ S₂, S₂ = ∑ a ∈ E₀.support.filter
      (fun a => ¬ indexWeight p (extendWeights (ternaryWeights 1 d) d) a = E),
      monomial a (E₀.coeff a) := ⟨_, rfl⟩
  have hsum : extendedSubstitution p n F S₁ + extendedSubstitution p n F S₂ = embedTwoIntoThree p n A := by
    rw [← map_add, hS₁, hS₂, Finset.sum_filter_add_sum_filter_not, ← E₀.as_sum, hψ]
  have h1 : extendedSubstitution p n F S₁ ∈ exactWeight p (fun _ : Fin 3 => n) (PrimeCoordinates.PrimeFieldClosure p)
      (ternaryWeights 1 d) E := by
    rw [hS₁, map_sum]
    refine Submodule.sum_mem _ fun a ha => ?_
    have hd : indexWeight p (extendWeights (ternaryWeights 1 d) d) a = E := (Finset.mem_filter.1 ha).2
    rw [← hd]
    exact hMonomialMem a _
  have h2 : ∀ b ∈ (extendedSubstitution p n F S₂).support, indexWeight p (ternaryWeights 1 d) b ≠ E := by
    have hmem : extendedSubstitution p n F S₂ ∈ restrictSupport
        (PrimeCoordinates.PrimeFieldClosure p) {b | indexWeight p (ternaryWeights 1 d) b ≠ E} := by
      rw [hS₂, map_sum]
      refine Submodule.sum_mem _ fun a ha => ?_
      have hd : ¬ indexWeight p (extendWeights (ternaryWeights 1 d) d) a = E := (Finset.mem_filter.1 ha).2
      refine (mem_restrictSupport_iff _).2 fun b hb => ?_
      show indexWeight p (ternaryWeights 1 d) b ≠ E
      rw [mem_exactWeight_iff.1 (hMonomialMem a _) b hb]
      exact hd
    exact fun b hb => (mem_restrictSupport_iff _).1 hmem (Finset.mem_coe.2 hb)
  have hAMem : embedTwoIntoThree p n A ∈ exactWeight p (fun _ : Fin 3 => n) (PrimeCoordinates.PrimeFieldClosure p)
      (ternaryWeights 1 d) E :=
    rename_mem_exact_weight (p := p) (K := PrimeCoordinates.PrimeFieldClosure p) (dep := fun _ : Fin 3 => n) (deg2 := constDepth n)
      (φ := Fin.castSucc) (ω := ternaryWeights 1 d) (c := 1) (fun _ => rfl)
      (fun k => by fin_cases k <;> simp [ternaryWeights, Fin.ext_iff]) hAMem7
  have h3 : extendedSubstitution p n F S₂ = embedTwoIntoThree p n A - extendedSubstitution p n F S₁ := by
    rw [← hsum, add_sub_cancel_left]
  have h4 : extendedSubstitution p n F S₂ = 0 :=
    eq_zero_of_exact_weight_absent (h3 ▸ Submodule.sub_mem _ hAMem h1) h2
  refine ⟨S₁, ?_, ?_, ?_⟩
  · rw [hS₁]
    refine Submodule.sum_mem _ fun a ha => ?_
    have hd : indexWeight p (extendWeights (ternaryWeights 1 d) d) a = E := (Finset.mem_filter.1 ha).2
    rw [← hd]
    exact monomial_mem_exactWeight _ a _
  · rw [hS₁]
    exact Submodule.sum_mem _ fun a ha =>
      weight_at_least_of_exact_weight (monomial_mem_exactWeight _ a _) (mem_weightedDegGeOne.1 hE0Spec a (Finset.mem_filter.1 ha).1)
  · rw [← hsum, h4, add_zero]

theorem monomial_image_mem_relation_product {k : ℕ} {E : ℝ} (a : WittMultiIndex (extendedDepth n)) (x :
    PrimeCoordinates.PrimeFieldClosure p)
    (h1 : 1 ≤ indexWeight p (extendWeights 0 1) a) (hk : indexWeight p (extendWeights 0 1) a ≤ k) (hE : indexWeight p
        (extendWeights 1 0) a ≤ E) :
    extendedSubstitution p n F (monomial a x) ∈
      relationSpace p (PrimeCoordinates.PrimeFieldClosure p) n k (graphWittFamily p n F) * weightAtMost p (fun _ : Fin 3 => n)
          (PrimeCoordinates.PrimeFieldClosure p) 1 E := by
  have hrel : extendedSubstitutionCoord p n F =
      fun v => ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Unit => n) (graphWittFamily p n F) (extraFactorCoord p n v)
          * specializeNoneToOne p n v := rfl
  rw [extendedSubstitution, hrel, aeval_mul_monomial_factor]
  refine Submodule.mul_mem_mul ?_ ?_
  · have hg : aeval
      (fun v => ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Unit => n) (graphWittFamily p n F) (extraFactorCoord p n v))
        (monomial a (1 : PrimeCoordinates.PrimeFieldClosure p)) =
          ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Unit => n) (graphWittFamily p n F)
              (aeval (extraFactorCoord p n) (monomial a (1 : PrimeCoordinates.PrimeFieldClosure p))) :=
      by simp only [aeval_monomial, Finsupp.prod, map_one, one_mul, map_prod, map_pow]
    have hφ : ∀ v, extraFactorCoord p n v ∈ exactWeight p (fun _ : Unit => n) (PrimeCoordinates.PrimeFieldClosure p) 1
        (extendWeights 0 1 v.1.1 * coordWeight p v) := by
      rintro ⟨⟨_ | l, j⟩, hj⟩
      · have h := SevenSlotEmbedding.X_pow_mem_weightedHomog (p := p) (K := PrimeCoordinates.PrimeFieldClosure p) (dep :=
          fun _ : Unit => n)
          (ω := (1 : Unit → ℝ))
          ⟨((), j), hj⟩ 1
        rw [pow_one, Nat.cast_one, one_mul] at h
        exact h
      · show (1 : CoordPolynomial _ _) ∈ exactWeight _ _ _ _ (0 * coordWeight p _)
        rw [zero_mul, ← C_1]
        exact const_mem_exact_weight_zero _ 1
    have hq := aeval_monomial_mem_exact_weight (extraFactorCoord p n) (extendWeights 0 1) hφ a (1 : PrimeCoordinates.PrimeFieldClosure p)
    have hmem : ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Unit => n) (graphWittFamily p n F)
        (aeval (extraFactorCoord p n) (monomial a (1 : PrimeCoordinates.PrimeFieldClosure p))) ∈
        relationSpace p (PrimeCoordinates.PrimeFieldClosure p) n k (graphWittFamily p n F) :=
      Submodule.mem_map_of_mem
          (f := (ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Unit => n) (graphWittFamily p n F)).toLinearMap)
        (Submodule.mem_inf.2 ⟨weight_at_least_of_exact_weight hq h1, mem_weight_at_most_of_exact_weight_of_le hq hk⟩)
    convert hmem using 1
  · have hx : ∀ v, specializeNoneToOne p n v ∈ exactWeight p (fun _ : Fin 3 => n) (PrimeCoordinates.PrimeFieldClosure p) 1
      (extendWeights 1 0 v.1.1 * coordWeight p v) := by
      rintro ⟨⟨_ | l, j⟩, hj⟩
      · show (1 : CoordPolynomial _ _) ∈ exactWeight _ _ _ _ (0 * coordWeight p _)
        rw [zero_mul, ← C_1]
        exact const_mem_exact_weight_zero _ 1
      · have h := SevenSlotEmbedding.X_pow_mem_weightedHomog (p := p) (K := PrimeCoordinates.PrimeFieldClosure p) (dep :=
          fun _ : Fin 3 => n)
          (ω := (1 : Fin 3 → ℝ))
          ⟨(l, j), hj⟩ 1
        rw [pow_one, Nat.cast_one, one_mul] at h
        exact h
    exact mem_weight_at_most_of_exact_weight_of_le (aeval_monomial_mem_exact_weight _ _ hx a x) hE

end lift

theorem relation_product_of_witt_homogeneity (hW : wittEvaluationExactWeight) : graphReductionStatement := by
  intro p _ n d k t F A E κ lam s τ hn hF hA hExpPow hApprox hκ hLamBound hs h0 hAtZero h1 hFirst h2 h2'
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hKappaMulNonneg : κ * lam = 0 := by
      have h := h2.trans h2'
      push_cast at h
      nlinarith [mul_nonneg hκ hLamBound]
    refine ⟨embedTwoIntoThree p n A, Submodule.mem_inf.2 ⟨?_, ?_⟩, by rw [sub_self]; exact zero_mem _⟩
    · exact mem_weight_at_most_of_exact_weight_of_le
        (rename_mem_exact_weight (p := p) (K := PrimeCoordinates.PrimeFieldClosure p) (dep := fun _ : Fin 3 => n)
        (deg2 := constDepth n) (φ := Fin.castSucc) (ω := 1) (c := 1) (fun _ => rfl) (fun _ => rfl) hA) hExpPow
    · have hTauLe : ∀ l : Fin 2, τ (Fin.castSucc l) ≤ (1 + s) * lam * (1 : Fin 2 → ℝ) l := by
        intro l
        fin_cases l
        · simpa using hAtZero
        · simpa using hFirst
      have hτ : A ∈ weightAtMost p (constDepth n) (PrimeCoordinates.PrimeFieldClosure p) (fun l => τ (Fin.castSucc l))
          ((1 + s) * lam * E) :=
        mem_weightAtMost_iff.2 fun b hb => (indexWeight_mono hTauLe b).trans_eq
            (by rw [index_weight_scale, mem_exactWeight_iff.1 hA b hb])
      have hr := SevenSlotEmbedding.rename_mem_weightedSubmodule (p := p) (K := PrimeCoordinates.PrimeFieldClosure p)
          (dep := fun _ : Fin 3 => n)
        (depPrime := constDepth n) (φ := Fin.castSucc) (fun _ => rfl) hτ
      refine mem_weight_at_most_of_le5 hr (le_of_eq ?_)
      have e : lam * ((1 + s) * E - κ * ((t : ℝ) - 1)) = (1 + s) * lam * E - κ * lam *
          ((t : ℝ) - 1) := by ring
      rw [e, hKappaMulNonneg]
      ring
  · have hOneLeD : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hKappaMulNonneg : 0 ≤ κ * lam := mul_nonneg hκ hLamBound
    obtain ⟨E₁, hE1Spec, hE1, hψ⟩ := exists_exact_weight_preimage hW hF hA hApprox
    obtain ⟨L, hL⟩ : ∃ L, L = ∑ a ∈ E₁.support.filter (fun a => indexWeight p (extendWeights 0 1) a < 1),
        monomial a (E₁.coeff a) := ⟨_, rfl⟩
    obtain ⟨H, hH⟩ : ∃ H, H = ∑ a ∈ E₁.support.filter (fun a => ¬ indexWeight p (extendWeights 0 1) a < 1),
        monomial a (E₁.coeff a) := ⟨_, rfl⟩
    have hsplit : E₁ = L + H := by
      rw [hL, hH, Finset.sum_filter_add_sum_filter_not]
      exact E₁.as_sum
    have hT : ∀ a ∈ E₁.support, normalizedSlotDegree p n a (some 0) + normalizedSlotDegree p n a (some
        1) + d * normalizedSlotDegree p n a (some 2) +
        d * normalizedSlotDegree p n a none = E ∧ (t : ℝ) ≤ normalizedSlotDegree p n a (some 2) + normalizedSlotDegree p n a none := by
      intro a ha
      have e1 := index_weight_extended_eq_sum (p := p) (n := n) (ternaryWeights 1 d) d a
      have e2 := index_weight_extended_eq_sum (p := p) (n := n) (ternaryWeights 0 1) 1 a
      rw [ternary_weights_zero, ternary_weights_one, ternary_weights_two, mem_exactWeight_iff.1 hE1Spec a ha] at e1
      rw [ternary_weights_zero, ternary_weights_one, ternary_weights_two] at e2
      have ht := mem_weightedDegGeOne.1 hE1 a ha
      rw [e2] at ht
      constructor <;> linarith
    have hg : ∀ a, indexWeight p (extendWeights 0
        1) a = normalizedSlotDegree p n a none := fun a => by rw [index_weight_extended_eq_sum]; simp
    have hxyz : ∀ a, indexWeight p (extendWeights 1 0) a = normalizedSlotDegree p n a (some 0) + normalizedSlotDegree p n a (some
        1) + normalizedSlotDegree p n a
        (some 2) :=
      fun a => by rw [index_weight_extended_eq_sum]; simp
    have hWeightEq : ∀ a, indexWeight p (extendWeights 1 d) a =
        normalizedSlotDegree p n a (some 0) + normalizedSlotDegree p n a (some 1) + normalizedSlotDegree p n a (some
            2) + d * normalizedSlotDegree p n a none :=
      fun a => by rw [index_weight_extended_eq_sum]; simp
    have hFMem : ∀ v, extendedSubstitutionCoord p n F v ∈ weightAtMost p (fun _ : Fin 3 => n) (PrimeCoordinates.PrimeFieldClosure p) 1
        (extendWeights 1 d v.1.1 * coordWeight p v) := by
      rintro ⟨⟨_ | l, j⟩, hj⟩
      · rw [extended_substitution_coord_none]
        have h := witt_relation_coeff_exact_weight (p := p) hW hF hj
        rw [mul_div_assoc] at h
        refine weight_at_most_of_weights_le (fun l => ?_) (mem_weight_at_most_of_exact_weight_of_le h le_rfl)
        unfold ternaryWeights
        split_ifs
        · simpa using hOneLeD
        · simp
      · rw [extended_substitution_coord_some]
        have h := SevenSlotEmbedding.X_pow_mem_weightedHomog (p := p) (K := PrimeCoordinates.PrimeFieldClosure p) (ω := (1 : Fin 3 → ℝ))
          (dep := fun _ : Fin 3 => n) ⟨(l, j), hj⟩ 1
        rw [pow_one, Nat.cast_one, one_mul] at h
        exact mem_weight_at_most_of_exact_weight_of_le h le_rfl
    have hAllWeightAtMost : ∀ v, extendedSubstitutionCoord p n F v ∈ weightAtMost p (fun _ : Fin 3 =>
        n) (PrimeCoordinates.PrimeFieldClosure p) τ
        (extendWeights τ (d * (1 + s) * lam) v.1.1 * coordWeight p v) := by
      rintro ⟨⟨_ | l, j⟩, hj⟩
      · rw [extended_substitution_coord_none]
        have h := witt_relation_coeff_exact_weight (p := p) hW hF hj
        have hs' : (graphWittFamily p n F ()).coeff j ∈ weightAtMost p (fun _ : Fin 3 => n) (PrimeCoordinates.PrimeFieldClosure p)
            (fun l => (1 + s) * lam * ternaryWeights 1 d l)
                ((1 + s) * lam * ((d : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) :=
          mem_weightAtMost_iff.2 fun b hb => by rw [index_weight_scale, mem_exactWeight_iff.1 h b hb]
        have hTauBound : ∀ l, τ l ≤ (1 + s) * lam * ternaryWeights 1 d l := by
          intro l
          unfold ternaryWeights
          split_ifs with hl
          · subst hl
            nlinarith
          · fin_cases l
            · simpa using hAtZero
            · simpa using hFirst
            · exact absurd rfl hl
        refine mem_weight_at_most_of_le5 (weight_at_most_of_weights_le hTauBound hs') (le_of_eq ?_)
        show _ = d * (1 + s) * lam * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)
        ring
      · rw [extended_substitution_coord_some]
        have h := SevenSlotEmbedding.X_pow_mem_weightedHomog (p := p) (K := PrimeCoordinates.PrimeFieldClosure p) (ω := τ)
          (dep := fun _ : Fin 3 => n) ⟨(l, j), hj⟩ 1
        rw [pow_one, Nat.cast_one, one_mul] at h
        exact mem_weight_at_most_of_exact_weight_of_le h le_rfl
    refine ⟨extendedSubstitution p n F L, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
    · rw [hL, map_sum]
      refine Submodule.sum_mem _ fun a ha => ?_
      have hRenamed := (hT a (Finset.mem_filter.1 ha).1).1
      refine mem_weight_at_most_of_le5 (aeval_monomial_mem_weight_at_most _ _ hFMem a _) ?_
      rw [hWeightEq]
      nlinarith [p_weighted_sum_nonneg p n a (some 0), p_weighted_sum_nonneg p n a (some 1), p_weighted_sum_nonneg p
          n a (some 2),
        p_weighted_sum_nonneg p n a none, mul_nonneg (sub_nonneg.2 hOneLeD) (p_weighted_sum_nonneg p n a (some 2))]
    · rw [hL, map_sum]
      refine Submodule.sum_mem _ fun a ha => ?_
      obtain ⟨haMem10, hFilter5⟩ := Finset.mem_filter.1 ha
      obtain ⟨hRenamed, ht'⟩ := hT a haMem10
      have hNoneLt : normalizedSlotDegree p n a none < 1 := by rw [← hg]; exact hFilter5
      have hSizeNonneg2 := p_weighted_sum_nonneg p n a (some 0)
      have hSomeOne := p_weighted_sum_nonneg p n a (some 1)
      have hSomeTwo := p_weighted_sum_nonneg p n a (some 2)
      have hSome := p_weighted_sum_nonneg p n a none
      refine mem_weight_at_most_of_le5 (aeval_monomial_mem_weight_at_most _ _ hAllWeightAtMost a _) ?_
      rw [index_weight_extended_eq_sum, ← hRenamed]
      nlinarith [mul_le_mul_of_nonneg_right hAtZero hSizeNonneg2, mul_le_mul_of_nonneg_right hFirst hSomeOne,
        mul_le_mul_of_nonneg_right h2' hSomeTwo,
        mul_le_mul_of_nonneg_left (show (t : ℝ) - 1 ≤ normalizedSlotDegree p n a (some 2) by linarith) hKappaMulNonneg]
    · have e : embedTwoIntoThree p n A - extendedSubstitution p n F L = extendedSubstitution p n F H := by
        rw [← hψ, hsplit, map_add, add_sub_cancel_left]
      rw [e, hH, map_sum]
      refine Submodule.sum_mem _ fun a ha => ?_
      obtain ⟨haMem10, hFilter5⟩ := Finset.mem_filter.1 ha
      obtain ⟨hRenamed, _⟩ := hT a haMem10
      have hNoneLt : 1 ≤ normalizedSlotDegree p n a none := by rw [← hg]; exact not_lt.1 hFilter5
      have hSizeNonneg2 := p_weighted_sum_nonneg p n a (some 0)
      have hSomeOne := p_weighted_sum_nonneg p n a (some 1)
      have hSomeTwo := p_weighted_sum_nonneg p n a (some 2)
      have hDMulSomeTwoNonneg : 0 ≤ (d : ℝ) * normalizedSlotDegree p n a (some 2) := mul_nonneg (by positivity) hSomeTwo
      have hNoneLeDMul : normalizedSlotDegree p n a none ≤ d * normalizedSlotDegree p n a none := le_mul_of_one_le_left (by
          linarith) hOneLeD
      have hSomeTwoLeDMul : normalizedSlotDegree p n a (some 2) ≤ d * normalizedSlotDegree p n a (some
          2) := le_mul_of_one_le_left hSomeTwo hOneLeD
      exact monomial_image_mem_relation_product a _ (by rw [hg]; exact hNoneLt) (by rw [hg]; linarith)
        (by rw [hxyz]; linarith)


end ArithBounds.RothTheorem2
