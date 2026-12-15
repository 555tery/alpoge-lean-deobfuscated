/- Reading edition
Combines bounds for quotients of exceptional values with homogenization to represent
normalized polynomial maps by forms of common degree with a bounded exceptional
coefficient set.
-/

module
public import P.Consequences.B.BoundedSpecializationAndFrameMonotonicity
public import P.Consequences.E.EmbeddedGeneratorIndependence
public import P.Vojta.S.SplitVariablePolynomialSizeBounds
public import P.Vojta.G.GrowthIterationAndJumpClosure

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.PolynomialQuotientMapStatement
open MvPolynomial ArithmeticCore.V.Vojta

private theorem growth_lower_bounds {G : ℕ → ℕ} (hG : Good G) (M : ℕ) :
    M ≤ G M ∧ 2 * M + 1 ≤ G M ∧ (M + 1) ^ (M + 1) ≤ G M := by
  have h2 : (M + 2) ^ 2 ≤ (M + 2) ^ (M + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : (M + 1) ^ (M + 1) ≤ (M + 2) ^ (M + 2) :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hGSq := hG.2 M
  refine ⟨?_, ?_, h3.trans hGSq⟩ <;> nlinarith

private theorem alg_of_size_empty_of_exceptional2 {E : Type} [CommRing E] {M : ℕ} {w : E}
    (h : Exceptional2 M fun _ : Unit => w) : AlgOfSize2 M (fun i : Empty => i.elim) w := by
  obtain ⟨H, hH, hb, hz⟩ := h
  have hinj : Function.Injective (fun _ : Unit => (none : Option Empty)) := fun _ _ _ => rfl
  refine ⟨rename (fun _ => none) H, fun h0 => hH (rename_injective _ hinj (by rw [h0, map_zero])),
    hb.rename _, ?_⟩
  rw [aeval_rename]
  exact hz

theorem exceptional_quotient_of_bounded_eval {G : ℕ → ℕ} (hG : Good G) (hT : QuantitativeInputs G) {E : Type} [Field E] [CharZero E]
    {P : Type} (W : P → E) {M : ℕ} (hW : ∀ i, Exceptional2 M fun _ : Unit => W i)
    {A B : MvPolynomial P ℤ}
    (hA : Bounded2 M A) (hB : Bounded2 M B) (hB0 : aeval W B ≠ 0) :
    Exceptional2 (G^[2] M) fun _ : Unit => aeval W A / aeval W B := by
  let B₀ : IndependentParameterField := @IndependentParameterField.mk E _ _ Empty _ (fun i => i.elim) algebraicIndependent_empty_type
  have hx : AlgOfSize2 (G M) B₀.y (aeval W A / aeval W B) :=
    (hT.1.2.1 B₀ M P).1 W _ (fun i => alg_of_size_empty_of_exceptional2 (hW i))
      ⟨A, B, hA, hB, hB0, by field_simp⟩
  exact (BoundedTranslatesFromSpecialisation.exceptional_of_algOfSize_empty hx).mono
    ((growth_closure_properties_hold G hG).2.2.2.1 1 2 M M (by norm_num) le_rfl)

private def homogenizeAt3 {A : Type} [CommRing A] {r : ℕ} (o : Fin (r + 1)) (N : ℕ)
    (q : MvPolynomial (Fin (r + 1)) A) : MvPolynomial (Fin (r + 1)) A :=
  ∑ j ∈ Finset.range (q.totalDegree + 1), X o ^ (N - j) * homogeneousComponent j q

private theorem isHomogeneous_homogenizeAt {A : Type} [CommRing A] {r : ℕ} (o : Fin (r + 1))
    {N : ℕ} {q : MvPolynomial (Fin (r + 1)) A} (hN : q.totalDegree ≤ N) :
    (homogenizeAt3 o N q).IsHomogeneous N := by
  apply IsHomogeneous.sum
  intro j hj
  have hJMem : j ≤ N := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hN
  have := ((isHomogeneous_X A o).pow (N - j)).mul (homogeneousComponent_isHomogeneous j q)
  rwa [one_mul, Nat.sub_add_cancel hJMem] at this

private theorem aeval_map_homogenize_of_coord_one {A E R : Type} [CommRing A] [CommRing E] [CommRing R]
    [Algebra E R] {r : ℕ} (φ : A →+* E) (o : Fin (r + 1)) (N : ℕ) (q : MvPolynomial (Fin (r + 1)) A)
    (x : Fin (r + 1) → R) (hx : x o = 1) :
    aeval x (map φ (homogenizeAt3 o N q)) = aeval x (map φ q) := by
  conv_rhs => rw [← sum_homogeneousComponent q]
  simp [homogenizeAt3, map_sum, hx]

private theorem coeff_homogenized_term_zero_or_coeff {A : Type} [CommRing A] {r : ℕ} (o : Fin (r + 1)) (N : ℕ)
    (q : MvPolynomial (Fin (r + 1)) A) (α : Fin (r + 1) →₀ ℕ) (j : ℕ) :
    (X o ^ (N - j) * homogeneousComponent j q).coeff α = 0 ∨
      ∃ β, (X o ^ (N - j) * homogeneousComponent j q).coeff α = q.coeff β := by
  classical
  rw [X_pow_eq_monomial, coeff_monomial_mul', coeff_homogeneousComponent]
  split_ifs
  · exact Or.inr ⟨_, one_mul _⟩
  · exact Or.inl (mul_zero _)
  · exact Or.inl rfl

private theorem bounded_coeff_homogenize {P : Type} {r : ℕ} (o : Fin (r + 1)) (N : ℕ) {M : ℕ}
    {q : MvPolynomial (Fin (r + 1)) (MvPolynomial P ℤ)} (hq : ∀ β, Bounded2 M (q.coeff β))
    (α : Fin (r + 1) →₀ ℕ) :
    Bounded2 (M + (q.totalDegree + 1)) ((homogenizeAt3 o N q).coeff α) := by
  rw [homogenizeAt3, coeff_sum]
  have h := Bounded2.sum2 (g := M) (Finset.range (q.totalDegree + 1))
    (fun j => (X o ^ (N - j) * homogeneousComponent j q).coeff α) fun j _ => by
      rcases coeff_homogenized_term_zero_or_coeff o N q α j with h | ⟨β, h⟩
      · rw [h]; exact bounded_zero M
      · rw [h]; exact hq β
  rwa [Finset.card_range] at h

private theorem totalDegree_sumAlgEquiv_le {σ τ : Type} {g : ℕ} {R : MvPolynomial (σ ⊕ τ) ℤ}
    (hR : Bounded2 g R) :
    (sumAlgEquiv ℤ σ τ R).totalDegree ≤ g := by
  refine Finset.sup_le fun m hm => ?_
  obtain ⟨n, hn⟩ := MvPolynomial.ne_zero_iff.mp (mem_support_iff.mp hm)
  rw [Size2.SpanBounds.coeff_coeff_sum_alg_equiv6] at hn
  refine le_trans ?_ ((le_totalDegree (mem_support_iff.mpr hn)).trans hR.1)
  rw [Size2.SpanBounds.sum_exponents_sum_elim]
  exact Nat.le_add_right _ _

private theorem card_support_le_of_isHomogeneous {E : Type} [CommRing E] {r N : ℕ} {f : MvPolynomial (Fin (r + 1)) E}
    (hf : f.IsHomogeneous N) : f.support.card ≤ (N + 1) ^ (r + 1) := by
  classical
  have hsub : f.support ⊆ (Finset.univ : Finset (Fin (r + 1) → Fin (N + 1))).image
      fun v => Finsupp.equivFunOnFinite.symm fun i => (v i : ℕ) := by
    intro α hα
    refine Finset.mem_image.mpr ⟨fun i => ⟨α i, Nat.lt_succ_of_le ?_⟩, Finset.mem_univ _, ?_⟩
    · exact (monomial_le_degreeOf i hα).trans
        ((degreeOf_le_totalDegree f i).trans hf.totalDegree_le)
    · ext i; simp
  calc f.support.card ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_image_le
    _ = (N + 1) ^ (r + 1) := by simp

theorem exists_homogeneous_exceptional_forms {G : ℕ → ℕ} (hG : Good G) (hT : QuantitativeInputs G) {E : Type} [Field E]
    [CharZero E] {r : ℕ} {P : Type} (W : P → E) {M : ℕ}
    (hW : ∀ i, Exceptional2 M fun _ : Unit => W i)
    (U : Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ P) ℤ) (hU : ∀ l, Bounded2 M (U l))
    (hr : r + 1 ≤ M)
    {denomPoly4 : MvPolynomial P ℤ} (hDenom13 : Bounded2 M denomPoly4) (hμ : aeval W denomPoly4 ≠ 0) (o : Fin (r + 1)) :
    ∃ (N : ℕ) (f : Fin (r + 1) → MvPolynomial (Fin (r + 1)) E) (V : Finset E),
      BoundedExceptionalSet (G^[3] M) V ∧
      (∀ l α, (f l).coeff α ∈ V) ∧ (∀ l, (f l).IsHomogeneous N) ∧
      ∀ (R : Type) [CommRing R] [Algebra E R] (x : Fin (r + 1) → R), x o = 1 → ∀ l,
        aeval x (f l) = algebraMap E R (aeval W denomPoly4)⁻¹ *
          aeval (Sum.elim x fun i => algebraMap E R (W i)) (U l) := by
  classical
  obtain ⟨hMLe7, hMOrder, hExpBound20⟩ := growth_lower_bounds hG M
  have hGThirteenBound : G M ≤ G^[3] M := (growth_closure_properties_hold G hG).2.2.2.1 1 3 M M (by norm_num) le_rfl
  have hDegBound2 : ∀ l, (sumAlgEquiv ℤ (Fin (r + 1)) P (U l)).totalDegree ≤ M := fun l =>
    totalDegree_sumAlgEquiv_le (hU l)
  obtain ⟨f, hfd⟩ : ∃ f : Fin (r + 1) → MvPolynomial (Fin (r + 1)) E, ∀ l, f l = C (aeval W denomPoly4)⁻¹ *
      map (aeval (R := ℤ) W : MvPolynomial P ℤ →+* E)
        (homogenizeAt3 o M (sumAlgEquiv ℤ (Fin (r + 1)) P (U l))) :=
    ⟨_, fun _ => rfl⟩
  have hf : ∀ l, (f l).IsHomogeneous M := fun l => by
    rw [hfd]; exact ((isHomogeneous_homogenizeAt o (hDegBound2 l)).map _).C_mul _
  have hcoeff : ∀ l α, Exceptional2 (G^[3] M) fun _ : Unit => (f l).coeff α := by
    intro l α
    have hb : Bounded2 (G M) ((homogenizeAt3 o M (sumAlgEquiv ℤ (Fin (r + 1)) P (U l))).coeff α) :=
      (bounded_coeff_homogenize o M
        (fun β => Size2.SpanBounds.bounded_coeff_sum_alg_equiv6 (hU l) β) α).mono
        (by have := hDegBound2 l; omega)
    have hWitness : (f l).coeff α =
        aeval W ((homogenizeAt3 o M (sumAlgEquiv ℤ (Fin (r + 1)) P (U l))).coeff α) /
          aeval W denomPoly4 := by
      rw [hfd, coeff_C_mul, coeff_map, inv_mul_eq_div]
      rfl
    rw [hWitness]
    exact exceptional_quotient_of_bounded_eval hG hT W (fun i => (hW i).mono hMLe7) hb (hDenom13.mono hMLe7) hμ
  refine ⟨M, f, insert 0 (Finset.univ.biUnion fun l => (f l).support.image fun α => (f l).coeff α),
    ⟨?_, ?_⟩, ?_, hf, ?_⟩
  · have hPowBound8 : (r + 1) * (M + 1) ^ (r + 1) + 1 ≤ (M + 1) ^ (M + 1) := by
      have h1 : 1 ≤ (M + 1) ^ M := Nat.one_le_pow _ _ (Nat.succ_pos M)
      have h2 : (M + 1) ^ (r + 1) ≤ (M + 1) ^ M := Nat.pow_le_pow_right (Nat.succ_pos M) hr
      calc (r + 1) * (M + 1) ^ (r + 1) + 1 ≤ M * (M + 1) ^ M + (M + 1) ^ M :=
            Nat.add_le_add (Nat.mul_le_mul hr h2) h1
        _ = (M + 1) ^ (M + 1) := by ring
    calc _ ≤ (Finset.univ.biUnion fun l => (f l).support.image fun α => (f l).coeff α).card + 1 :=
          Finset.card_insert_le _ _
      _ ≤ (∑ l : Fin (r + 1), ((f l).support.image fun α => (f l).coeff α).card) + 1 := by
          gcongr; exact Finset.card_biUnion_le
      _ ≤ (∑ _l : Fin (r + 1), (M + 1) ^ (r + 1)) + 1 := by
          gcongr with l; exact Finset.card_image_le.trans (card_support_le_of_isHomogeneous (hf l))
      _ = (r + 1) * (M + 1) ^ (r + 1) + 1 := by simp
      _ ≤ G^[3] M := hPowBound8.trans (hExpBound20.trans hGThirteenBound)
  · intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · have h1 : 1 ≤ G^[3] M :=
        (Nat.lt_of_le_of_lt (Nat.zero_le M) ((growth_closure_properties_hold G hG).1 M)).trans_le hGThirteenBound
      exact ⟨X (), X_ne_zero (), (bounded_X ()).mono h1, by simp⟩
    · obtain ⟨l, -, hl⟩ := Finset.mem_biUnion.mp ht
      obtain ⟨α, -, rfl⟩ := Finset.mem_image.mp hl
      exact hcoeff l α
  · intro l α
    by_cases hα : α ∈ (f l).support
    · exact Finset.mem_insert_of_mem
        (Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ _, Finset.mem_image_of_mem _ hα⟩)
    · rw [notMem_support_iff.mp hα]
      exact Finset.mem_insert_self _ _
  · intro R _ _ x hx l
    rw [hfd, map_mul, aeval_C, aeval_map_homogenize_of_coord_one _ o M _ x hx,
      Size2.SpanBounds.aeval_sumAlgEquiv_map]
    rfl

end ArithmeticResults.LogCotangent2.PolynomialQuotientMapStatement
