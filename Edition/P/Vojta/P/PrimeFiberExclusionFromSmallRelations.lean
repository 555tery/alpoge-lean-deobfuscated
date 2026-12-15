/- Reading edition
Encodes a nontrivial polynomial relation using additional coefficient variables and
transfers algebraic dependence to reduce the fiber dimension bound in the prime ideal
case.
-/

module
public import P.Vojta.P.PolynomialRelationsAndTowerHeights

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.SmallHeight
open NumberField Height Module StatementData MvPolynomial

private theorem is_algebraic_of_injective_base_map {A B L : Type} [CommRing A] [CommRing B] [CommRing L] [Algebra A L]
    [Algebra B L] (f : A →+* B) (hf : Function.Injective f) (hc : ∀ a, algebraMap B L (f a) = algebraMap A L a)
    {x : L} (hx : IsAlgebraic A x) : IsAlgebraic B x := by
  obtain ⟨p, hp, hpx⟩ := hx
  refine ⟨p.map f, (Polynomial.map_ne_zero_iff hf).mpr hp, ?_⟩
  have hcomp : (algebraMap B L).comp f = algebraMap A L := RingHom.ext hc
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp, ← Polynomial.aeval_def, hpx]

private theorem isAlgebraic_of_subset {L κ : Type} [Field L] [CharZero L] [Field κ] [Algebra κ L] {E₁ : IntermediateField ℚ L}
    {E₂ : IntermediateField κ L} (h : ∀ x ∈ E₁, x ∈ E₂) {y : L} (hy : IsAlgebraic E₁ y) : IsAlgebraic E₂ y :=
  is_algebraic_of_injective_base_map
    { toFun := fun a => ⟨a, h a a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
    (fun _ _ hab => Subtype.ext (by have := congrArg Subtype.val hab; exact this)) (fun _ => rfl) hy

private theorem is_algebraic_of_subalgebra_le_field {L κ : Type} [Field L] [CharZero L] [Field κ] [Algebra κ L] {S : Subalgebra κ L}
    {E : IntermediateField ℚ L} (h : ∀ x ∈ S, x ∈ E) {y : L} (hy : IsAlgebraic S y) : IsAlgebraic E y :=
  is_algebraic_of_injective_base_map
    { toFun := fun a => ⟨a, h a a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
    (fun _ _ hab => Subtype.ext (by have := congrArg Subtype.val hab; exact this)) (fun _ => rfl) hy

private theorem is_algebraic_adjoin_of_range_or_mem {L κ : Type} [Field L] [CharZero L] [Field κ] [Algebra κ L] {S U : Set L}
    (hS : ∀ x ∈ S, x ∈ Set.range (algebraMap κ L) ∨ x ∈ U) {y : L}
    (hy : IsAlgebraic (IntermediateField.adjoin ℚ S) y) : IsAlgebraic (IntermediateField.adjoin κ U) y := by
  have hsub : ∀ x ∈ IntermediateField.adjoin ℚ S, x ∈ IntermediateField.adjoin κ U := by
    intro x hx
    have hx' : x ∈ (IntermediateField.adjoin ℚ S).toSubfield := hx
    rw [IntermediateField.adjoin_toSubfield] at hx'
    refine (Subfield.closure_le (t := (IntermediateField.adjoin κ U).toSubfield)).mpr ?_ hx'
    rintro _ (⟨q, rfl⟩ | hxS)
    · show algebraMap ℚ L q ∈ IntermediateField.adjoin κ U
      rw [eq_ratCast]
      exact SubfieldClass.ratCast_mem _ q
    · rcases hS _ hxS with ⟨a, rfl⟩ | hU
      · exact IntermediateField.algebraMap_mem _ a
      · exact IntermediateField.subset_adjoin _ _ hU
  exact isAlgebraic_of_subset hsub hy

private theorem adjoin_frame_generators_eq_top {P : Pair} (𝒰 : Frames2 P) : IntermediateField.adjoin ℚ (Set.range 𝒰.gen) = ⊤ := by
  refine top_le_iff.mp ?_
  rw [← P.auxProof, IntermediateField.adjoin_le_iff]
  rintro _ ⟨i, rfl⟩
  exact IntermediateField.subset_adjoin _ _ ⟨Sum.inl i, rfl⟩

private theorem one_add_log_discr_pos (F : Type) [Field F] [NumberField F] : 0 < 1 + Real.log |(discr F : ℝ)| := by
  have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    have : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
    exact_mod_cast this
  have := Real.log_nonneg h1
  linarith

private theorem scale_pos_of_exceptional_point {P : Pair} {𝒰 : Frames2 P} {ε ρ : ℝ} (hρ : 0 < ρ) {F : Type} [Field F]
    [NumberField F] {z : RationalPoint2 P.K F} (hWitness : 𝒰.IsExceptionalPoint ε ρ z) : 0 < scale_transfer_props P z :=
  pos_of_mul_pos_right ((one_add_log_discr_pos F).trans_le hWitness.1) hρ.le

private theorem approx_mono2 {P : Pair} {𝒰 : Frames2 P} {ε ρ ρ' : ℝ} (hρ : 0 < ρ) (hle : ρ ≤ ρ') {F : Type}
    [Field F] [NumberField F] {z : RationalPoint2 P.K F} (hWitness : 𝒰.IsExceptionalPoint ε ρ z) : 𝒰.IsExceptionalPoint ε ρ' z :=
  ⟨hWitness.1.trans (mul_le_mul_of_nonneg_right hle (scale_pos_of_exceptional_point hρ hWitness).le), hWitness.2⟩

private def toFinsupp4 {r e : ℕ} (α : Fin r → Fin (e + 1)) : Fin r →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j => (α j : ℕ)

@[simp] private theorem toFinsupp_apply3 {r e : ℕ} (α : Fin r → Fin (e + 1)) (j : Fin r) : toFinsupp4 α j = α j := rfl

private theorem toFinsupp_injective2 {r e : ℕ} : Function.Injective (toFinsupp4 : (Fin r → Fin (e + 1)) → Fin r →₀ ℕ) := by
  intro α β h
  funext j
  exact Fin.ext (by simpa using DFunLike.congr_fun h j)

private def genericPolynomial3 {γ σ : Type} {r : ℕ} (e : ℕ) (T : Fin r → σ) :
    MvPolynomial ((γ ⊕ (Fin r → Fin (e + 1))) ⊕ σ) ℤ :=
  ∑ α : Fin r → Fin (e + 1), X (Sum.inl (Sum.inr α)) * ∏ j, X (Sum.inr (T j)) ^ (α j : ℕ)

private theorem aeval_genericPolynomial {γ σ L : Type} [CommRing L] {r : ℕ} (e : ℕ) (T : Fin r → σ)
    (c : γ ⊕ (Fin r → Fin (e + 1)) → L) (v : σ → L) :
    aeval (Sum.elim c v) (genericPolynomial3 (γ := γ) e T) = ∑ α : Fin r → Fin (e + 1), c (Sum.inr α) * ∏ j, v (T j) ^ (α j : ℕ) := by
  simp [genericPolynomial3, map_sum, map_mul, map_prod, map_pow, aeval_X]

private theorem sum_elim_comp_inl_id {γ γ' σ L : Type} (c : γ ⊕ γ' → L) (w : σ → L) :
    Sum.elim c w ∘ Sum.map Sum.inl id = Sum.elim (c ∘ Sum.inl) w := by
  funext x
  rcases x with j | i <;> rfl

private def extendByZero5 {L : Type} [Zero L] {r s : ℕ} (u : Fin r → L) : Fin s → L :=
  fun i => if hi : (i : ℕ) < r then u ⟨i, hi⟩ else 0

private theorem zero_pad_comp_cast_le {L : Type} [Zero L] {r s : ℕ} (hrs : r ≤ s) (u : Fin r → L) :
    extendByZero5 u ∘ Fin.castLE hrs = u := by
  funext j
  simp [extendByZero5, Fin.castLE]

private theorem not_independent_zero_pad_of_relation {κ L : Type} [Field κ] [Field L] [Algebra κ L] {r s e : ℕ}
    (hrs : r ≤ s) (u : Fin r → L) (a : (Fin r → Fin (e + 1)) → κ) (α₀ : Fin r → Fin (e + 1)) (hα : a α₀ ≠ 0)
    (hrel : ∑ α : Fin r → Fin (e + 1), algebraMap κ L (a α) * ∏ j, u j ^ (α j : ℕ) = 0) :
    ¬ AlgebraicIndependent κ (extendByZero5 (s := s) u) := by
  intro hind
  have hQ : rename (Fin.castLE hrs) (∑ α, monomial (toFinsupp4 α) (a α)) = 0 := by
    apply hind.eq_zero_of_aeval_eq_zero
    rw [aeval_rename, zero_pad_comp_cast_le]
    simpa [map_sum, aeval_monomial, Finsupp.prod_fintype] using hrel
  have hQNonneg := rename_injective _ (Fin.castLE_injective hrs) (hQ.trans (map_zero _).symm)
  have hcoeff := congrArg (fun p : MvPolynomial (Fin r) κ => p.coeff (toFinsupp4 α₀)) hQNonneg
  simp [MvPolynomial.coeff_monomial, toFinsupp_injective2.eq_iff] at hcoeff
  exact hα hcoeff

private theorem fiber_degree_lt_of_added_relation (exchange : AlgebraicDependenceTransfer) {γ σ : Type} {I : Ideal (MvPolynomial (γ ⊕ σ) ℤ)}
    {h₂ : MvPolynomial (γ ⊕ σ) ℤ} {r s e : ℕ} (hrs : r ≤ s) (T : Fin r → σ)
    (halg : ∀ (L : Type) [Field L] [CharZero L] (v' : γ ⊕ σ → L), (∀ f ∈ I, aeval v' f = 0) → aeval v' h₂ ≠ 0 →
      ∀ i, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range (v' ∘ Sum.map id T))) (v' i))
    (α₀ : Fin r → Fin (e + 1)) :
    FiberTranscendenceDegreeLt (I.map (rename (Sum.map Sum.inl id)) ⊔ Ideal.span {genericPolynomial3 (γ := γ) e T})
      (rename (Sum.map Sum.inl id) h₂ * X (Sum.inl (Sum.inr α₀))) s := by
  intro L _ _ c w hon T'
  obtain ⟨hI', hNonzero⟩ := hon
  have hsub : ∀ f ∈ I, aeval (Sum.elim (c ∘ Sum.inl) w) f = 0 := by
    intro f hf
    have := hI' _ (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hf))
    rwa [aeval_rename, sum_elim_comp_inl_id] at this
  rw [map_mul, aeval_rename, sum_elim_comp_inl_id, aeval_X] at hNonzero
  have hLeftNeZero := left_ne_zero_of_mul hNonzero
  have hα : c (Sum.inr α₀) ≠ 0 := right_ne_zero_of_mul hNonzero
  have hrel := hI' _ (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton _)))
  rw [aeval_genericPolynomial] at hrel
  have hAlg3 := halg L (Sum.elim (c ∘ Sum.inl) w) hsub hLeftNeZero
  have ht : ¬ AlgebraicIndependent (IntermediateField.adjoin ℚ (Set.range c)) (extendByZero5 (s := s) (w ∘ T)) :=
    not_independent_zero_pad_of_relation hrs (w ∘ T)
      (fun α => ⟨c (Sum.inr α), IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩⟩) α₀
      (fun h0 => hα (by have := congrArg Subtype.val h0; exact this)) hrel
  refine exchange (IntermediateField.adjoin ℚ (Set.range c)) L s (extendByZero5 (w ∘ T)) (w ∘ T') ht fun i => ?_
  have hy : IsAlgebraic (IntermediateField.adjoin ℚ (Set.range (Sum.elim (c ∘ Sum.inl) w ∘ Sum.map id T)))
      (w (T' i)) := hAlg3 (Sum.inr (T' i))
  refine is_algebraic_adjoin_of_range_or_mem ?_ hy
  rintro _ ⟨j | j, rfl⟩
  · exact Or.inl ⟨⟨c (Sum.inl j), IntermediateField.subset_adjoin _ _ ⟨Sum.inl j, rfl⟩⟩, rfl⟩
  · exact Or.inr ⟨Fin.castLE hrs j, congrFun (zero_pad_comp_cast_le hrs (w ∘ T)) j⟩

theorem prime_exclusion_of_small_relation : PrimeExclusionFromSmallRelation := by
  intro point hAlgebraic2 exchange generic2 𝒟 relation P 𝒰 ε hε s below γ _ I h hprime hdom hh hFiberSum
  classical
  obtain ⟨Φ, c, ι, T, hκ, hT, htop, hI⟩ := generic2 P.K γ 𝒰.Index2 𝒰.gen (adjoin_frame_generators_eq_top 𝒰) I hprime hdom
  have hs : Φ.s ≤ s := by
    by_contra hlt
    have hle : s + 1 ≤ Φ.s := by omega
    have hon : IsOpenLocusPoint I h c (ι ∘ 𝒰.gen) := ⟨fun f hf => (hI f).mpr hf, fun h0 => hh ((hI h).mp h0)⟩
    have hb := Φ.basis.1.comp (Fin.castLE hle) (Fin.castLE_injective hle)
    rw [hκ, hT] at hb
    exact hFiberSum Φ.K c (ι ∘ 𝒰.gen) hon (T ∘ Fin.castLE hle) hb
  obtain ⟨G₀, G, e, hrel⟩ := relation P 𝒰 ε hε γ Φ c ι (𝒰.gen ∘ T) hκ hT htop
  obtain ⟨h₁, hh₁, hspec⟩ := point Φ.K (γ ⊕ 𝒰.Index2) (Sum.elim c (ι ∘ 𝒰.gen)) htop G
  have halg : ∀ i, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range (Sum.elim c (ι ∘ 𝒰.gen) ∘ Sum.map id T)))
      (Sum.elim c (ι ∘ 𝒰.gen) i) := by
    intro i
    have hcBound : IntermediateField.adjoin ℚ (Set.range c) ≤
        IntermediateField.adjoin ℚ (Set.range (Sum.elim c (ι ∘ 𝒰.gen) ∘ Sum.map id T)) := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨j, rfl⟩
      exact IntermediateField.subset_adjoin _ _ ⟨Sum.inl j, rfl⟩
    have hle : (Algebra.adjoin Φ.κ (Set.range Φ.T)).toSubring ≤
        (IntermediateField.adjoin ℚ (Set.range (Sum.elim c (ι ∘ 𝒰.gen) ∘ Sum.map id T))).toSubalgebra.toSubring := by
      rw [Algebra.adjoin_eq_ring_closure, Subring.closure_le]
      rintro _ (⟨a, rfl⟩ | ⟨j, rfl⟩)
      · have ha : (a : Φ.K) ∈ IntermediateField.adjoin ℚ (Set.range c) := by
          rw [← hκ]
          exact a.2
        exact hcBound ha
      · rw [hT]
        exact IntermediateField.subset_adjoin _ _ ⟨Sum.inr j, rfl⟩
    exact is_algebraic_of_subalgebra_le_field (fun x hx => hle hx) (Φ.basis.isAlgebraic.isAlgebraic _)
  obtain ⟨h₂, hh₂, hTail7⟩ :=
    hAlgebraic2 Φ.K (γ ⊕ 𝒰.Index2) (γ ⊕ Fin Φ.s) (Sum.elim c (ι ∘ 𝒰.gen)) (Sum.map id T) halg
  have hFrameCond : ∀ α₀ : Fin Φ.s → Fin (e + 1), 𝒰.ExcludesExceptionalPoints 𝒟 ε
      (I.map (rename (Sum.map Sum.inl id)) ⊔ Ideal.span {genericPolynomial3 (γ := γ) e T})
      (rename (Sum.map Sum.inl id) h₂ * X (Sum.inl (Sum.inr α₀))) := fun α₀ =>
    below (γ ⊕ (Fin Φ.s → Fin (e + 1))) _ _ (fiber_degree_lt_of_added_relation exchange hs T
      (fun L _ _ v' hI' hNonzero => hTail7 L v' (fun f hf => hI' f ((hI f).mp hf)) hNonzero) α₀)
  choose auxSets hExistsRadius2 using hFrameCond
  refine ⟨h₁ * h₂, fun hmem => ?_, ?_⟩
  · have := (hI _).mpr hmem
    rw [map_mul] at this
    exact mul_ne_zero hh₁ hh₂ this
  refine ⟨G₀ ∪ Finset.univ.biUnion auxSets, fun d hd => ?_⟩
  choose radius5 hRadiusPos3 hG2 using fun α₀ => hExistsRadius2 α₀ d hd
  have hNonzero : (Finset.univ : Finset (Fin Φ.s → Fin (e + 1))).Nonempty := Finset.univ_nonempty
  have hη : 0 < Finset.univ.inf' hNonzero radius5 := (Finset.lt_inf'_iff hNonzero).mpr fun α₀ _ => hRadiusPos3 α₀
  obtain ⟨ρ₁, hRho6, hSumZero3⟩ := hrel d hd _ hη
  have hρ : 0 < min ρ₁ (Finset.univ.inf' hNonzero radius5) := lt_min hRho6 hη
  refine ⟨_, hρ, fun F _ _ hF z₀ c' hG hc hon hNoPair => ?_⟩
  have hScale9 := scale_pos_of_exceptional_point hρ hNoPair
  obtain ⟨hOnLeft, hOnRight⟩ := hon
  rw [map_mul] at hOnRight
  have hFirstNonzero := left_ne_zero_of_mul hOnRight
  have hNe12 := right_ne_zero_of_mul hOnRight
  obtain ⟨z, hContainsBounded2, hz⟩ :=
    hspec F (Sum.elim c' fun i => z₀.val (𝒰.gen i)) (fun f hf => hOnLeft f ((hI f).mp hf)) hFirstNonzero
  have hInput5 : ∀ j, ht (z.val (c j)) ≤ ρ₁ * scale_transfer_props P z₀ := by
    intro j
    have hMapZ : z.val (c j) = c' j := hz (Sum.inl j)
    rw [hMapZ]
    exact (hc j).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hScale9.le)
  obtain ⟨H, hH, hdeg, hcoeff, hEstimate11⟩ := hSumZero3 F hF z₀ z (fun g hg => hG g (Finset.mem_union_left _ hg)) hContainsBounded2
    (fun i => hz (Sum.inr i)) hInput5 (approx_mono2 hρ (min_le_left _ _) hNoPair)
  have hbound : ∀ m ∈ H.support, ∀ j, m j < e + 1 := fun m hm j =>
    Nat.lt_succ_of_le ((monomial_le_degreeOf j hm).trans ((degreeOf_le_totalDegree H j).trans hdeg))
  obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp hH
  let α₀ : Fin Φ.s → Fin (e + 1) := fun j => ⟨m j, hbound m (mem_support_iff.mpr hm) j⟩
  have hα₀ : toFinsupp4 α₀ = m := by
    ext j
    simp [α₀]
  have hEta4 : Finset.univ.inf' hNonzero radius5 ≤ radius5 α₀ := Finset.inf'_le _ (Finset.mem_univ α₀)
  let c'' : γ ⊕ (Fin Φ.s → Fin (e + 1)) → F := Sum.elim c' fun α => H.coeff (toFinsupp4 α)
  refine hG2 α₀ F hF z₀ c''
    (fun g hg => hG g (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨α₀, Finset.mem_univ _, hg⟩))) ?_ ⟨?_, ?_⟩
    (approx_mono2 hρ ((min_le_right _ _).trans hEta4) hNoPair)
  · rintro (j | α)
    · exact (hc j).trans (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans hEta4) hScale9.le)
    · exact (hcoeff _).trans (mul_le_mul_of_nonneg_right hEta4 hScale9.le)
  ·
    have hzBound3 : (fun i => z.val (Φ.T i)) = fun j => z₀.val (𝒰.gen (T j)) := by
      funext j
      rw [hT]
      exact hz (Sum.inr (T j))
    rw [hzBound3, eval_eq'] at hEstimate11
    have hsupp : H.support ⊆ Finset.univ.image (toFinsupp4 : (Fin Φ.s → Fin (e + 1)) → Fin Φ.s →₀ ℕ) := by
      intro m hm
      refine Finset.mem_image.mpr ⟨fun j => ⟨m j, hbound m hm j⟩, Finset.mem_univ _, ?_⟩
      ext j
      simp
    rw [Finset.sum_subset hsupp (fun m _ hm => by rw [notMem_support_iff.mp hm, zero_mul]),
      Finset.sum_image (fun a _ b _ hab => toFinsupp_injective2 hab)] at hEstimate11
    have hKer : I.map (rename (Sum.map Sum.inl id)) ⊔ Ideal.span {genericPolynomial3 (γ := γ) e T} ≤
        RingHom.ker (aeval (Sum.elim c'' fun i => z₀.val (𝒰.gen i))) := by
      refine sup_le (Ideal.map_le_iff_le_comap.mpr fun f hf => ?_) (Ideal.span_le.mpr ?_)
      · rw [Ideal.mem_comap, RingHom.mem_ker, aeval_rename, sum_elim_comp_inl_id]
        exact hOnLeft f hf
      · rintro _ rfl
        rw [SetLike.mem_coe, RingHom.mem_ker, aeval_genericPolynomial]
        simpa [c''] using hEstimate11
    exact fun f hf => hKer hf
  · rw [map_mul, aeval_rename, sum_elim_comp_inl_id, aeval_X]
    refine mul_ne_zero hNe12 ?_
    show H.coeff (toFinsupp4 α₀) ≠ 0
    rw [hα₀]
    exact hm

end ArithmeticCore.V.SmallHeight
