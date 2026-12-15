/- Reading edition
Expresses vertical derivations in the span of the dual basis derivations and combines
derivative size estimates with label height bounds for contraction.
-/

module
public import P.Vojta.E.EffectiveFieldReductionStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Vojta.Field
open StatementData NumberField Height MvPolynomial Module ArithmeticCore.V.Derivations2

private theorem sq_add_two_le_apply2 {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : (b + 2) ^ 2 ≤ G b :=
  (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)

private theorem add_two_le_apply5 {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : b + 2 ≤ G b := by
  have := sq_add_two_le_apply2 hG b; nlinarith

private theorem iterate_mono_in_count2 {G : ℕ → ℕ} (hG : Good G) (b : ℕ) {i j : ℕ} (hij : i ≤ j) :
    G^[i] b ≤ G^[j] b := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans ((Nat.le_add_right _ 2).trans (add_two_le_apply5 hG _))

private theorem algOfSize_mono28 {g g' : ℕ} (hg : g ≤ g') {τ K : Type} [CommRing K] {y : τ → K} {x : K}
    (h : AlgOfSize2 g y x) : AlgOfSize2 g' y x := by
  obtain ⟨H, hH, ⟨hd, hc⟩, he⟩ := h
  exact ⟨H, hH, ⟨hd.trans hg, hc.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩, he⟩

private theorem algOfSize_zero11 {τ K : Type} [CommRing K] (y : τ → K) : AlgOfSize2 1 y 0 := by
  refine ⟨X none, X_ne_zero _, ⟨by simp [totalDegree_X], ?_⟩, by simp⟩
  simp [support_X]

private theorem algOfSize_one4 {τ K : Type} [CommRing K] (y : τ → K) : AlgOfSize2 1 y 1 := by
  refine ⟨X none - C 1, fun h => ?_, ⟨(totalDegree_sub _ _).trans (by simp [totalDegree_X]), ?_⟩, by simp⟩
  · have := congrArg (MvPolynomial.eval fun _ => (0 : ℤ)) h
    simp at this
  · classical
    have hsub : (X none - C 1 : MvPolynomial (Option τ) ℤ).support ⊆
        {(Finsupp.single (none : Option τ) 1 : Option τ →₀ ℕ), 0} := by
      refine (MvPolynomial.support_sub (Option τ) _ _).trans ?_
      intro a ha
      rcases Finset.mem_union.mp ha with h | h
      · simp_all [support_X]
      · have h' := mem_support_iff.mp h
        rw [coeff_C] at h'
        split_ifs at h' with h''
        · simp [← h'']
        · exact absurd rfl h'
    refine (Finset.sum_le_sum_of_subset hsub).trans ?_
    rw [Finset.sum_pair (Finsupp.single_ne_zero.mpr one_ne_zero), coeff_sub, coeff_sub, coeff_C, coeff_C,
      coeff_X, coeff_X]
    simp [eq_comm (a := (0 : Option τ →₀ ℕ))]

private theorem boundedFieldSetup_mono4 {g g' : ℕ} (hg : g ≤ g') {X : DerivationFrame} {τ γ ι : Type} [Fintype τ] [Fintype γ]
    [Fintype ι] {y : τ → X.K} {c : γ → X.K} {w : ι → X.K} (hS : Sized2 g X y c w) : Sized2 g' X y c w :=
  ⟨hS.indep, hS.base, hS.top, hS.card_le.trans hg, fun j => algOfSize_mono28 hg (hS.size.1 j),
    fun l => algOfSize_mono28 hg (hS.size.2.1 l), fun i => algOfSize_mono28 hg (hS.size.2.2 i)⟩

private theorem val_of_mem12 {K F : Type} [Field K] [Field F] (z : RationalPoint2 K F) {x : K} (hx : x ∈ z.A) :
    z.val x = z.φ ⟨x, hx⟩ := by simp [RationalPoint2.val, hx]

private theorem val_mul28 {K F : Type} [Field K] [Field F] (z : RationalPoint2 K F) {x x' : K} (hx : x ∈ z.A)
    (hx' : x' ∈ z.A) : z.val (x * x') = z.val x * z.val x' := by
  rw [val_of_mem12 z hx, val_of_mem12 z hx', val_of_mem12 z (z.A.mul_mem hx hx'), ← map_mul]; rfl

private theorem val_one2 {K F : Type} [Field K] [Field F] (z : RationalPoint2 K F) : z.val 1 = 1 := by
  rw [val_of_mem12 z z.A.one_mem]; exact map_one z.φ

private theorem val_zero2 {K F : Type} [Field K] [Field F] (z : RationalPoint2 K F) : z.val 0 = 0 := by
  rw [val_of_mem12 z z.A.zero_mem]; exact map_zero z.φ

private theorem val_ne_zero5 {K F : Type} [Field K] [Field F] (z : RationalPoint2 K F) {x : K} (hx : x ∈ z.A)
    (hx' : x⁻¹ ∈ z.A) (h0 : x ≠ 0) : z.val x ≠ 0 := by
  intro h
  have := val_mul28 z hx hx'
  rw [mul_inv_cancel₀ h0, val_one2, h, zero_mul] at this
  exact one_ne_zero this

private theorem logJacobianDet_eq_logJacobian {K ι : Type} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]
    (d : ι → Derivation ℚ K K) (u : ι → K) : logJacobianDet d u = LogJacobianBounds.logJacobian2 d u := by
  unfold logJacobianDet LogJacobianBounds.logJacobian2
  rw [← Matrix.det_transpose]; rfl


private theorem isTranscendenceBasis_gen_of_sumElim {K : Type} [Field K] [CharZero K] {m s : ℕ} (a : Fin m → K) (T : Fin s → K)
    (h : IsTranscendenceBasis ℚ (Sum.elim a T)) : IsTranscendenceBasis (gen a) T := by
  rw [IntermediateField.isTranscendenceBasis_adjoin_iff]
  have hi : AlgebraicIndependent ℚ (Sum.elim T a) := by
    have := h.1.comp (Equiv.sumComm _ _) (Equiv.injective _)
    convert this using 1
    funext x; cases x <;> rfl
  have hind := (AlgebraicIndependent.sumElim_iff.mp hi).2
  rw [hind.isTranscendenceBasis_iff_isAlgebraic]
  have halg := h.isAlgebraic
  rw [Set.Sum.elim_range, Algebra.adjoin_union_eq_adjoin_adjoin] at halg
  exact halg

private theorem fg_top_of_gen_eq_top2 {K : Type} [Field K] [CharZero K] (κ : IntermediateField ℚ K) {ι : Type} [Fintype ι]
    (v : ι → K) (hWitness : gen v = ⊤) : (⊤ : IntermediateField κ K).FG := by
  classical
  refine ⟨Finset.univ.image v, eq_top_iff.mpr fun x _ => ?_⟩
  have hle : gen v ≤ (IntermediateField.adjoin κ (↑(Finset.univ.image v) : Set K)).restrictScalars ℚ := by
    refine IntermediateField.adjoin_le_iff.mpr ?_
    rintro _ ⟨l, rfl⟩
    exact IntermediateField.subset_adjoin κ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem v (Finset.mem_univ l)))
  have hx : x ∈ gen v := hWitness ▸ IntermediateField.mem_top
  exact (IntermediateField.mem_restrictScalars _).mp (hle hx)

private theorem vertical_derivation_mem_span (ext : LogJacobianBounds.DerivationBasisExtensionality) (X : DerivationFrame) (E : Derivation ℚ X.K X.K)
    (hE : LogJacobianBounds.VanishesOnBaseField X.κ E) : E ∈ Submodule.span X.K (Set.range X.D) := by
  have hsum : E = ∑ i, E (X.T i) • X.D i := by
    refine sub_eq_zero.mp (ext X.K X.κ X.K (Fin X.s) X.T X.basis _ ?_ ?_)
    · intro x hx
      simp [hE x hx, fun i => X.vertical i x hx]
    · intro i
      simp [X.dual]
  rw [hsum]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

private theorem alg_of_size_deriv_of_basis_bounds {G : ℕ → ℕ} (hD : parameterComplexityStatement G) {g h : ℕ} {X : DerivationFrame} {τ γ ι : Type} [Fintype τ]
    [Fintype γ] [Fintype ι] {y : τ → X.K} {c : γ → X.K} {w : ι → X.K} (hS : Sized2 g X y c w) (hgh : 2 * g ≤ h)
    {m : ℕ} (j : Fin m → γ) (hj : IsTranscendenceBasis ℚ (Sum.elim (c ∘ j) X.T)) (d : Derivation ℚ X.K X.K)
    (hdc : ∀ b, AlgOfSize2 h y (d (c (j b)))) (hCardLe : ∀ i, AlgOfSize2 h y (d (X.T i))) (x : X.K)
    (hx : AlgOfSize2 h y x) : AlgOfSize2 (G h) y (d x) := by
  classical
  have hm : m ≤ Fintype.card γ := by
    have hinj : Function.Injective (c ∘ j) := hj.1.injective.comp Sum.inl_injective
    simpa using Fintype.card_le_of_injective j (Function.Injective.of_comp hinj)
  have hle : gen (c ∘ j) ≤ X.κ := by
    rw [hS.base]; exact IntermediateField.adjoin.mono _ _ _ (Set.range_comp_subset_range _ _)
  let X' : DerivationFrame :=
    { K := X.K, κ := gen (c ∘ j),
      finiteSet := ⟨Finset.univ.image (c ∘ j), by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]⟩,
      fg := fg_top_of_gen_eq_top2 _ _ hS.top, s := X.s, T := X.T, basis := isTranscendenceBasis_gen_of_sumElim _ _ hj, D := X.D,
      vertical := fun i x hx => X.vertical i x (hle hx), dual := X.dual }
  have hS' : Sized2 h X' y (c ∘ j) (Sum.elim c w) :=
    { indep := hS.indep
      base := rfl
      top := by
        refine eq_top_iff.mpr ?_
        show ⊤ ≤ gen (Sum.elim (c ∘ j) (Sum.elim c w))
        rw [← hS.top]
        exact IntermediateField.adjoin.mono _ _ _ (by rintro _ ⟨l, rfl⟩; exact ⟨.inr l, rfl⟩)
      card_le := by
        have := hS.card_le
        show Fintype.card τ + Fintype.card (Fin m) + Fintype.card (γ ⊕ ι) + X.s ≤ h
        simp only [Fintype.card_fin, Fintype.card_sum]
        omega
      size := ⟨fun b => algOfSize_mono28 (by omega) (hS.size.1 _),
        fun l => by
          rcases l with l | l
          exacts [algOfSize_mono28 (by omega) (hS.size.1 l), algOfSize_mono28 (by omega) (hS.size.2.1 l)],
        fun i => algOfSize_mono28 (by omega) (hS.size.2.2 i)⟩ }
  exact hD h X' τ (Fin m) (γ ⊕ ι) y (c ∘ j) (Sum.elim c w) d hS' hdc hCardLe x hx

set_option maxHeartbeats 1000000 in
theorem contraction_of_deriv_and_label_height : JacobianComparisonOfIntegralBound := by
  intro choice hIntersection minor ext G G' hL additionLawsExistIff hD hR g X τ γ μ _ _ _ y c w hS K₀ _ _ hK₀ ι n shiftDerivation T₀ hT B _ u hnB hu hlj
  classical
  have hG := hL.1
  have hGLe : ∀ b, b ≤ G b := fun b => (Nat.le_add_right _ 2).trans (add_two_le_apply5 hG b)
  have hfin : ∀ i ≤ 98, G^[i] (g + 2) ≤ G' g := fun i hi =>
    (hG.1.iterate i (add_two_le_apply5 hG g)).trans <| by
      rw [← Function.iterate_succ_apply]
      exact (iterate_mono_in_count2 hG g (by omega : i + 1 ≤ 99)).trans (hL.2 g)
  have hs := hS.card_le
  rcases isEmpty_or_nonempty B with hB | ⟨⟨a₀⟩⟩
  · have h1 : 1 ≤ G' g := le_trans (by rw [Function.iterate_zero_apply]; omega) (hfin 0 (by omega))
    refine ⟨1, ∅, {1}, ⟨?_, ?_⟩, by simp, by simp,
      fun F _ z _ => ⟨by rw [val_one2]; exact one_ne_zero, fun _ _ _ _ a => isEmptyElim a⟩⟩
    · rw [Finset.card_singleton]; exact h1
    · intro x hx
      rw [Finset.mem_singleton.mp hx]
      exact algOfSize_mono28 h1 (algOfSize_one4 y)
  obtain ⟨k, m, e, δ, ψ, j, hψ, hbasis, hδ, hcon⟩ := choice X γ c hS.base K₀ hK₀ ι n shiftDerivation T₀ hT
  obtain ⟨hMAux8, hResult2, -⟩ := additionLawsExistIff
  let E : IndependentParameterField := ⟨X.K, τ, y, hS.indep⟩
  have hmul : ∀ {h : ℕ} {a b : X.K}, AlgOfSize2 h y a → AlgOfSize2 h y b → AlgOfSize2 (G h) y (a * b) :=
    fun ha hb => (hMAux8 E _ _ _ ha hb).2.1
  have hinv : ∀ {h : ℕ} {a : X.K}, AlgOfSize2 h y a → AlgOfSize2 (G h) y a⁻¹ :=
    fun ha => (hMAux8 E _ _ _ ha ha).2.2.2.1
  have hDetAux4 : ∀ {h : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] (M : Matrix κ κ X.K), Fintype.card κ ≤ h →
      (∀ a b, AlgOfSize2 h y (M a b)) → AlgOfSize2 (G h) y M.det :=
    fun M hc hM => (hResult2 E _ _).2 M hc hM
  have hInd2 : ∀ {h h' : ℕ} {a : X.K}, h ≤ h' → AlgOfSize2 h y a → AlgOfSize2 h' y a :=
    fun hh ha => algOfSize_mono28 hh ha
  have h0 : ∀ {h : ℕ}, 1 ≤ h → AlgOfSize2 h y (0 : X.K) := fun hh => algOfSize_mono28 hh (algOfSize_zero11 y)
  have h1 : ∀ {h : ℕ}, 1 ≤ h → AlgOfSize2 h y (1 : X.K) := fun hh => algOfSize_mono28 hh (algOfSize_one4 y)
  have c1 := hGLe (g + 2)
  have c2 := hGLe (G (g + 2))
  have finiteness_branch_of_auxiliary_results := hGLe (G (G (g + 2)))
  have slotLabels := hGLe (G (G (G (g + 2))))
  have widthFactor := hGLe (G (G (G (G (g + 2)))))
  have hPowerLower2 := hGLe (G (G (G (G (G (g + 2))))))
  have hLowerBound6 := hGLe (G (G (G (G (G (G (g + 2)))))))
  have hC8Le := hGLe (G (G (G (G (G (G (G (g + 2))))))))
  have hS₁ : Sized2 (g + 2) X y c w := boundedFieldSetup_mono4 (by omega) hS
  have hCoeff2 : ∀ i x, AlgOfSize2 (g + 2) y x → AlgOfSize2 (G (g + 2)) y (X.D i x) := by
    intro i x hx
    refine hD (g + 2) X τ γ μ y c w (X.D i) hS₁ (fun j' => ?_) (fun i' => ?_) x hx
    · rw [X.vertical i _ (by rw [hS.base]; exact IntermediateField.subset_adjoin _ _ ⟨j', rfl⟩)]
      exact h0 (by omega)
    · rw [X.dual]; split_ifs
      exacts [h1 (by omega), h0 (by omega)]
  have h2g : 2 * (g + 2) ≤ G (g + 2) := by have := sq_add_two_le_apply2 hG (g + 2); nlinarith
  have hDeltaLe : ∀ a x, AlgOfSize2 (G (g + 2)) y x → AlgOfSize2 (G (G (g + 2))) y (δ a x) := by
    intro a x hx
    refine alg_of_size_deriv_of_basis_bounds hD hS₁ h2g j hbasis (δ a) (fun b => ?_) (fun i => ?_) x hx
    · rcases (hδ a).2.2 b with h | h <;> rw [h]
      exacts [h0 (by omega), h1 (by omega)]
    · rw [(hδ a).2.1 i]; exact h0 (by omega)
  have hDerivative : ∀ (q : Fin k ⊕ Fin X.s) x, AlgOfSize2 (g + 2) y x →
      AlgOfSize2 (G (G (g + 2))) y (Sum.elim δ X.D q x) := by
    rintro (q | q) x hx
    · exact hDeltaLe q x (hInd2 (by omega) hx)
    · exact hInd2 (by omega) (hCoeff2 q x hx)
  have hWitness : ∀ a i, AlgOfSize2 (g + 2) y (ι (u a i)) := fun a i => hInd2 (by omega) (hu a i)
  have hEntryBound : ∀ q a i, AlgOfSize2 (G (G (G (G (g + 2))))) y (Sum.elim δ X.D q (ι (u a i)) / ι (u a i)) := by
    intro q a i
    rw [div_eq_mul_inv]
    exact hmul (hInd2 (by omega) (hDerivative q _ (hWitness a i))) (hinv (hInd2 (by omega) (hWitness a i)))
  have hn : k + X.s = n := by simpa using Fintype.card_congr e
  have hDet3 : ∀ a (B' : Fin X.s → Fin k ⊕ Fin X.s),
      AlgOfSize2 (G (G (G (G (G (g + 2)))))) y (LogJacobianBounds.logJacobian2 X.D (ι ∘ u a ∘ e ∘ B')) :=
    fun a B' => hDetAux4 _ (by simp; omega) fun i i' => hEntryBound (.inr i') a (e (B' i))
  have hDistBound : ∀ a, AlgOfSize2 (G (G (G (G (G (g + 2)))))) y (LogJacobianBounds.logJacobian2 (Sum.elim δ X.D) (ι ∘ u a ∘ e)) :=
    fun a => hDetAux4 _ (by simp; omega) fun i i' => hEntryBound i' a (e i)
  have hCompatibility : ∀ a, LogJacobianBounds.logJacobian2 (Sum.elim δ X.D) (ι ∘ u a ∘ e) = ψ * ι (logJacobianDet shiftDerivation (u a)) :=
    fun a => by rw [logJacobianDet_eq_logJacobian]; exact hcon (u a)
  have hDivBound : ∀ a B' B₀, AlgOfSize2 (G (G (G (G (G (G (G (g + 2)))))))) y
      (LogJacobianBounds.logJacobian2 X.D (ι ∘ u a ∘ e ∘ B') / LogJacobianBounds.logJacobian2 X.D (ι ∘ u a ∘ e ∘ B₀)) := by
    intro a B' B₀
    rw [div_eq_mul_inv]; exact hmul (hInd2 (by omega) (hDet3 a B')) (hinv (hDet3 a B₀))
  have hρ : ∀ a B₀, AlgOfSize2 (G (G (G (G (G (G (G (g + 2)))))))) y
      (LogJacobianBounds.logJacobian2 (Sum.elim δ X.D) (ι ∘ u a ∘ e) / LogJacobianBounds.logJacobian2 X.D (ι ∘ u a ∘ e ∘ B₀)) := by
    intro a B₀
    rw [div_eq_mul_inv]; exact hmul (hInd2 (by omega) (hDistBound a)) (hinv (hDet3 a B₀))
  have hψs : AlgOfSize2 (G (G (G (G (G (G (G (g + 2)))))))) y ψ := by
    have hPsiEq9 : ψ = LogJacobianBounds.logJacobian2 (Sum.elim δ X.D) (ι ∘ u a₀ ∘ e) * (ι (logJacobianDet shiftDerivation (u a₀)))⁻¹ := by
      rw [hCompatibility, mul_assoc, mul_inv_cancel₀ ((map_ne_zero ι).mpr (hlj a₀).1), mul_one]
    rw [hPsiEq9]; exact hmul (hInd2 (by omega) (hDistBound a₀)) (hinv (hInd2 (by omega) (hlj a₀).2))
  have hPowBound8 : n ^ X.s ≤ G (g + 2) :=
    (Nat.pow_le_pow_left (show n ≤ g + 2 by omega) _).trans
      (((Nat.pow_le_pow_right (by omega) (show X.s ≤ g + 2 by omega)).trans (hG.2 g)).trans
        (hG.1 (show g ≤ g + 2 by omega)))
  have hRRestrict : ∀ p : B × (Fin X.s → Fin k ⊕ Fin X.s), ∃ S : Finset X.K, IsAdmissible8 (G (G (G (G (G (G (G (G (g + 2))))))))) y S ∧ (∀ x ∈ S, x ∈ X.κ) ∧
      (LogJacobianBounds.logJacobian2 X.D (ι ∘ u p.1 ∘ e ∘ p.2) ≠ 0 → ∀ (F : Type) [Field F] (z : RationalPoint2 X.K F),
        (∀ x ∈ S, x ∈ z.A) →
        (∀ B', LogJacobianBounds.logJacobian2 X.D (ι ∘ u p.1 ∘ e ∘ B') / LogJacobianBounds.logJacobian2 X.D (ι ∘ u p.1 ∘ e ∘ p.2) ∈ z.A) →
        LogJacobianBounds.logJacobian2 (Sum.elim δ X.D) (ι ∘ u p.1 ∘ e) / LogJacobianBounds.logJacobian2 X.D (ι ∘ u p.1 ∘ e ∘ p.2) ∈ z.A →
        ∀ (v : AbsoluteValue F ℝ) (r : ℝ), 1 ≤ r → (∀ x ∈ S, v (z.val x) ≤ r) →
        (∀ B', v (z.val (LogJacobianBounds.logJacobian2 X.D (ι ∘ u p.1 ∘ e ∘ B') /
          LogJacobianBounds.logJacobian2 X.D (ι ∘ u p.1 ∘ e ∘ p.2))) ≤ 1) →
        v (z.val (LogJacobianBounds.logJacobian2 (Sum.elim δ X.D) (ι ∘ u p.1 ∘ e) /
          LogJacobianBounds.logJacobian2 X.D (ι ∘ u p.1 ∘ e ∘ p.2))) ≤ (G (G (G (G (G (G (G (G (g + 2))))))))) * r ∧
        (IsNonarchimedean v → v (z.val (LogJacobianBounds.logJacobian2 (Sum.elim δ X.D) (ι ∘ u p.1 ∘ e) /
          LogJacobianBounds.logJacobian2 X.D (ι ∘ u p.1 ∘ e ∘ p.2))) ≤ r)) := by
    rintro ⟨a, B₀⟩
    by_cases h0 : LogJacobianBounds.logJacobian2 X.D (ι ∘ u a ∘ e ∘ B₀) = 0
    · exact ⟨∅, ⟨by simp, by simp⟩, by simp, fun h => absurd h0 h⟩
    have hint := hIntersection X.K X.κ X.fg k X.s δ X.D (fun q => (hδ q).1) (fun E' hEPrime => vertical_derivation_mem_span ext X E' hEPrime)
      (ι ∘ u a ∘ e) B₀ h0
    rw [hS.base] at hint
    have hcf : Fintype.card (Fin X.s → Fin k ⊕ Fin X.s) ≤ G (G (G (G (G (G (G (g + 2))))))) := by
      simp only [Fintype.card_fun, Fintype.card_sum, Fintype.card_fin, hn]; omega
    obtain ⟨S, hFinite5, hSSub2, hSAux2⟩ := hR E (G (G (G (G (G (G (G (g + 2)))))))) γ (Fin X.s → Fin k ⊕ Fin X.s) c
      (fun B' => LogJacobianBounds.logJacobian2 X.D (ι ∘ u a ∘ e ∘ B') / LogJacobianBounds.logJacobian2 X.D (ι ∘ u a ∘ e ∘ B₀))
      (LogJacobianBounds.logJacobian2 (Sum.elim δ X.D) (ι ∘ u a ∘ e) / LogJacobianBounds.logJacobian2 X.D (ι ∘ u a ∘ e ∘ B₀))
      ⟨show Fintype.card τ ≤ _ by omega, by omega, fun l => hInd2 (by omega) (hS.size.1 l)⟩
      ⟨show Fintype.card τ ≤ _ by omega, hcf, fun B' => hDivBound a B' B₀⟩ (hρ a B₀) hint
    refine ⟨S, hFinite5, fun x hx => hS.base ▸ hSSub2 x hx, ?_⟩
    intro _ F _ z hSA hyA hLiftMap2 v r hr hSApply hyv
    exact hSAux2 F z hSA hyA hLiftMap2 v r hr hSApply hyv
  choose Sf hFinite5 hSSub2 hSAux2 using hRRestrict
  have hP : Fintype.card (B × (Fin X.s → Fin k ⊕ Fin X.s)) ≤ G (G (g + 2)) := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_sum, Fintype.card_fin, hn]
    have hsq := sq_add_two_le_apply2 hG (G (g + 2))
    have : Fintype.card B * n ^ X.s ≤ G (g + 2) * G (g + 2) := Nat.mul_le_mul (by omega) hPowBound8
    nlinarith
  let S := Finset.univ.biUnion Sf
  let I₀ : Finset X.K := {ψ, ψ⁻¹} ∪ Finset.univ.image fun a => ι (logJacobianDet shiftDerivation (u a))
  let I₁ := Finset.univ.image fun p : B × (Fin X.s → Fin k ⊕ Fin X.s) =>
    LogJacobianBounds.logJacobian2 X.D (ι ∘ u p.1 ∘ e ∘ p.2)
  let I₂ := Finset.univ.image fun p : B × (Fin X.s → Fin k ⊕ Fin X.s) =>
    (LogJacobianBounds.logJacobian2 X.D (ι ∘ u p.1 ∘ e ∘ p.2))⁻¹
  have hCardS : S.card ≤ Fintype.card (B × (Fin X.s → Fin k ⊕ Fin X.s)) * (G (G (G (G (G (G (G (G (g + 2))))))))) :=
    Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul _ _ _ fun p _ => (hFinite5 p).1).trans (by simp))
  have hI₀ : I₀.card ≤ 2 + Fintype.card B :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_insert_le _ _).trans (by simp))
      (Finset.card_image_le.trans (by simp)))
  have hI₁ : I₁.card ≤ Fintype.card (B × (Fin X.s → Fin k ⊕ Fin X.s)) := Finset.card_image_le.trans (by simp)
  have hI₂ : I₂.card ≤ Fintype.card (B × (Fin X.s → Fin k ⊕ Fin X.s)) := Finset.card_image_le.trans (by simp)
  have hcard : (S ∪ I₀ ∪ I₁ ∪ I₂).card ≤ G (G (G (G (G (G (G (G (G (g + 2))))))))) := by
    have e1 := Finset.card_union_le (S ∪ I₀ ∪ I₁) I₂
    have e2 := Finset.card_union_le (S ∪ I₀) I₁
    have e3 := Finset.card_union_le S I₀
    have hsq := sq_add_two_le_apply2 hG (G (G (G (G (G (G (G (G (g + 2)))))))))
    have hTwoPLe : Fintype.card (B × (Fin X.s → Fin k ⊕ Fin X.s)) ≤ G (G (G (G (G (G (G (G (g + 2)))))))) := by omega
    have hCardLeM : Fintype.card B ≤ G (G (G (G (G (G (G (G (g + 2)))))))) := by omega
    have := Nat.mul_le_mul_right (G (G (G (G (G (G (G (G (g + 2))))))))) hTwoPLe
    nlinarith
  have inertia_of_inputs := hGLe (G (G (G (G (G (G (G (G (g + 2)))))))))
  have hsize : ∀ x ∈ S ∪ I₀ ∪ I₁ ∪ I₂, AlgOfSize2 (G (G (G (G (G (G (G (G (G (g + 2)))))))))) y x := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · rcases Finset.mem_union.mp hx with hx | hx
      · rcases Finset.mem_union.mp hx with hx | hx
        · obtain ⟨p, -, hp⟩ := Finset.mem_biUnion.mp hx
          exact hInd2 (by omega) ((hFinite5 p).2 x hp)
        · rcases Finset.mem_union.mp hx with hx | hx
          · rcases Finset.mem_insert.mp hx with rfl | hx
            · exact hInd2 (by omega) hψs
            · rw [Finset.mem_singleton.mp hx]; exact hInd2 (by omega) (hinv hψs)
          · obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hx
            exact hInd2 (by omega) (hlj a).2
      · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hx
        exact hInd2 (by omega) (hDet3 p.1 p.2)
    · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hx
      exact hInd2 (by omega) (hinv (hDet3 p.1 p.2))
  have hGN : G (G (G (G (G (G (G (G (G (g + 2))))))))) ≤ G' g := hfin 9 (by norm_num)
  have hMN : (G (G (G (G (G (G (G (G (g + 2)))))))) : ℕ) ≤ G' g := hfin 8 (by norm_num)
  refine ⟨ψ, S, S ∪ I₀ ∪ I₁ ∪ I₂, ⟨hcard.trans hGN, fun x hx => hInd2 hGN (hsize x hx)⟩, fun x hx => ?_,
    fun x hx => Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hx)), fun F _ z h𝒢 => ?_⟩
  · obtain ⟨p, -, hp⟩ := Finset.mem_biUnion.mp hx
    exact hSSub2 p x hp
  have hPsi9 : ψ ∈ z.A := h𝒢 _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_union_left _ (Finset.mem_insert_self _ _)))))
  have hPsiInvMem2 : ψ⁻¹ ∈ z.A := h𝒢 _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))))
  have hDerivMem9 : ∀ a, ι (logJacobianDet shiftDerivation (u a)) ∈ z.A := fun a => h𝒢 _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))))))
  have hMassAux : ∀ a B', LogJacobianBounds.logJacobian2 X.D (ι ∘ u a ∘ e ∘ B') ∈ z.A := fun a B' => h𝒢 _
    (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (a, B')))))
  have hLogJacInvMem : ∀ a B', (LogJacobianBounds.logJacobian2 X.D (ι ∘ u a ∘ e ∘ B'))⁻¹ ∈ z.A := fun a B' => h𝒢 _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (a, B'))))
  refine ⟨val_ne_zero5 z hPsi9 hPsiInvMem2 hψ, fun v r hr hSApply a => ?_⟩
  have hfne : LogJacobianBounds.logJacobian2 (Sum.elim δ X.D) (ι ∘ u a ∘ e) ≠ 0 := by
    rw [hCompatibility]; exact mul_ne_zero hψ ((map_ne_zero ι).mpr (hlj a).1)
  obtain ⟨B₁, hB₁⟩ := minor X.K k X.s δ X.D (ι ∘ u a ∘ e) hfne
  obtain ⟨B₀, hB₀, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun B' => LogJacobianBounds.logJacobian2 X.D (ι ∘ u a ∘ e ∘ B') ≠ 0)
    (fun B' => v (z.val (LogJacobianBounds.logJacobian2 X.D (ι ∘ u a ∘ e ∘ B')))) ⟨B₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB₁⟩⟩
  replace hB₀ := (Finset.mem_filter.mp hB₀).2
  have hZero : z.val (LogJacobianBounds.logJacobian2 X.D (ι ∘ u a ∘ e ∘ B₀)) ≠ 0 := val_ne_zero5 z (hMassAux a B₀) (hLogJacInvMem a B₀) hB₀
  have hpos : 0 < v (z.val (LogJacobianBounds.logJacobian2 X.D (ι ∘ u a ∘ e ∘ B₀))) := v.pos hZero
  have hrAux3 : ∀ B', LogJacobianBounds.logJacobian2 X.D (ι ∘ u a ∘ e ∘ B') / LogJacobianBounds.logJacobian2 X.D (ι ∘ u a ∘ e ∘ B₀) ∈ z.A :=
    fun B' => by rw [div_eq_mul_inv]; exact z.A.mul_mem (hMassAux a B') (hLogJacInvMem a B₀)
  have hfA : LogJacobianBounds.logJacobian2 (Sum.elim δ X.D) (ι ∘ u a ∘ e) ∈ z.A := by
    rw [hCompatibility]; exact z.A.mul_mem hPsi9 (hDerivMem9 a)
  have hLiftMap2 : LogJacobianBounds.logJacobian2 (Sum.elim δ X.D) (ι ∘ u a ∘ e) / LogJacobianBounds.logJacobian2 X.D (ι ∘ u a ∘ e ∘ B₀) ∈ z.A := by
    rw [div_eq_mul_inv]; exact z.A.mul_mem hfA (hLogJacInvMem a B₀)
  have hrv : ∀ B', v (z.val (LogJacobianBounds.logJacobian2 X.D (ι ∘ u a ∘ e ∘ B') /
      LogJacobianBounds.logJacobian2 X.D (ι ∘ u a ∘ e ∘ B₀))) ≤ 1 := by
    intro B'
    by_cases hB' : LogJacobianBounds.logJacobian2 X.D (ι ∘ u a ∘ e ∘ B') = 0
    · rw [hB', zero_div, val_zero2, map_zero]; exact zero_le_one
    · have hmul' : LogJacobianBounds.logJacobian2 X.D (ι ∘ u a ∘ e ∘ B') / LogJacobianBounds.logJacobian2 X.D (ι ∘ u a ∘ e ∘ B₀) *
          LogJacobianBounds.logJacobian2 X.D (ι ∘ u a ∘ e ∘ B₀) = LogJacobianBounds.logJacobian2 X.D (ι ∘ u a ∘ e ∘ B') :=
        div_mul_cancel₀ _ hB₀
      have h1 : v (z.val (LogJacobianBounds.logJacobian2 X.D (ι ∘ u a ∘ e ∘ B'))) ≤
          v (z.val (LogJacobianBounds.logJacobian2 X.D (ι ∘ u a ∘ e ∘ B₀))) :=
        hmax B' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB'⟩)
      rw [← hmul', val_mul28 z (hrAux3 B') (hMassAux a B₀), map_mul] at h1
      exact (mul_le_iff_le_one_left hpos).mp h1
  obtain ⟨hb, hb'⟩ := hSAux2 (a, B₀) hB₀ F z
    (fun x hx => h𝒢 x (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨(a, B₀), Finset.mem_univ _, hx⟩))))) hrAux3 hLiftMap2 v r hr
    (fun x hx => hSApply x (Finset.mem_biUnion.mpr ⟨(a, B₀), Finset.mem_univ _, hx⟩)) hrv
  have hAux : z.val ψ * z.val (ι (logJacobianDet shiftDerivation (u a))) =
      z.val (LogJacobianBounds.logJacobian2 (Sum.elim δ X.D) (ι ∘ u a ∘ e) / LogJacobianBounds.logJacobian2 X.D (ι ∘ u a ∘ e ∘ B₀)) *
        z.val (LogJacobianBounds.logJacobian2 X.D (ι ∘ u a ∘ e ∘ B₀)) := by
    rw [← val_mul28 z hPsi9 (hDerivMem9 a), ← val_mul28 z hLiftMap2 (hMassAux a B₀), div_mul_cancel₀ _ hB₀, hCompatibility]
  have hcast : ((G (G (G (G (G (G (G (G (g + 2)))))))) : ℕ) : ℝ) ≤ (G' g : ℝ) := by exact_mod_cast hMN
  refine ⟨e ∘ B₀, ?_, ?_, ?_⟩
  · rw [logJacobianDet_eq_logJacobian]; exact hZero
  · rw [hAux, map_mul, logJacobianDet_eq_logJacobian]
    exact mul_le_mul_of_nonneg_right (hb.trans (mul_le_mul_of_nonneg_right hcast (by linarith))) (v.nonneg _)
  · intro hna
    rw [hAux, map_mul, logJacobianDet_eq_logJacobian]
    exact mul_le_mul_of_nonneg_right (hb' hna) (v.nonneg _)

end ArithmeticCore.V.Vojta.Field
