/- Reading edition
Combines bounds for logarithmic derivatives and specialized integral elements with
normalization by a maximal absolute value to establish a conditional contraction result.
-/

module
public import P.Vojta.E.EffectiveFieldReductionStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Vojta.Field
open MvPolynomial Module
open Fintype (card)

private lemma bounded_mono64 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded2 g P) : Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private lemma algOfSize_mono21 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : g ≤ g') (hx : AlgOfSize2 g y x) : AlgOfSize2 g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, bounded_mono64 h hb, hz⟩

private lemma self_le_apply3 {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : b ≤ G b :=
  ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) _)).trans (hG.2 b)

private lemma iterate_le_iterate_of_le14 {G : ℕ → ℕ} (hG : Good G) {i j b b' : ℕ} (hij : i ≤ j)
    (hb : b ≤ b') : G^[i] b ≤ G^[j] b' :=
  (Function.monotone_iterate_of_id_le (self_le_apply3 hG) hij b).trans (hG.1.iterate j hb)

private lemma succ_mul_add_two_le_apply {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : (b + 1) * (b + 2) ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  calc (b + 1) * (b + 2) ≤ (b + 2) ^ 2 := by nlinarith
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private lemma sum_with_product_le_growth {G : ℕ → ℕ} (hG : Good G) {a b d M : ℕ} (ha : a ≤ b * M) (hb : b ≤ M)
    (hd : d ≤ M) : a + b + b + d + 2 ≤ G M := by
  have := succ_mul_add_two_le_apply hG M
  have : b * M ≤ M * M := Nat.mul_le_mul_right _ hb
  nlinarith

private lemma det_eq_log_jacobian {K ι : Type} [Field K] [CharZero K] [Fintype ι]
    [DecidableEq ι] (d : ι → Derivation ℚ K K) (u : ι → K) :
    logJacobianDet d u = LogJacobianBounds.logJacobian2 d u :=
  (Matrix.det_transpose _).symm

private lemma transcendence_basis_over_gen_left {K ι ι' : Type} [Field K] [CharZero K] {x : ι → K}
    {t : ι' → K} (h : IsTranscendenceBasis ℚ (Sum.elim x t)) : IsTranscendenceBasis (gen x) t := by
  rw [IntermediateField.isTranscendenceBasis_adjoin_iff]
  have hswap : Sum.elim x t ∘ Sum.swap = Sum.elim t x := by ext (_ | _) <;> rfl
  have hind : AlgebraicIndependent ℚ (Sum.elim t x) :=
    hswap ▸ h.1.comp _ Sum.swap_leftInverse.injective
  refine (AlgebraicIndependent.sumElim_iff.mp hind).2.isTranscendenceBasis_iff_isAlgebraic.mpr ?_
  have := h.isAlgebraic
  rw [show Algebra.adjoin ℚ (Set.range (Sum.elim x t)) =
    (Algebra.adjoin (Algebra.adjoin ℚ (Set.range x)) (Set.range t)).restrictScalars ℚ by
      rw [Set.Sum.elim_range, Algebra.adjoin_union_eq_adjoin_adjoin]] at this
  exact this

private lemma fg_top_of_gen_eq_top {K ι : Type} [Field K] [CharZero K] [Finite ι]
    (L : IntermediateField ℚ K) (v : ι → K) (hWitness : gen v = ⊤) :
    (⊤ : IntermediateField L K).FG := by
  classical
  have := Fintype.ofFinite ι
  refine ⟨Finset.univ.image v, eq_top_iff.mpr fun x _ => ?_⟩
  have hx : x ∈ gen v := hWitness ▸ IntermediateField.mem_top
  have hle : gen v ≤
      (IntermediateField.adjoin L (↑(Finset.univ.image v) : Set K)).restrictScalars ℚ :=
    IntermediateField.adjoin_le_iff.mpr fun _ ⟨i, hi⟩ =>
      IntermediateField.subset_adjoin L _ (by simp [← hi])
  exact hle hx

private lemma vertical_derivation_mem_span2 (ext : LogJacobianBounds.DerivationBasisExtensionality) (X : DerivationFrame)
    (E : Derivation ℚ X.K X.K) (hE : LogJacobianBounds.VanishesOnBaseField X.κ E) :
    E ∈ Submodule.span X.K (Set.range X.D) := by
  have hsum : E = ∑ i, E (X.T i) • X.D i := by
    refine sub_eq_zero.mp (ext X.K X.κ X.K (Fin X.s) X.T X.basis _ ?_ ?_)
    · intro x hx
      simp [hE x hx, fun i => X.vertical i x hx]
    · intro i
      simp [X.dual]
  rw [hsum]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

section Point
variable {K F : Type} [Field K] [Field F] (z : RationalPoint2 K F)

private lemma val_of_mem10 {x : K} (hx : x ∈ z.A) : z.val x = z.φ ⟨x, hx⟩ :=
  dite_eq_left hx

private lemma val_mul26 {x x' : K} (hx : x ∈ z.A) (hx' : x' ∈ z.A) :
    z.val (x * x') = z.val x * z.val x' := by
  rw [val_of_mem10 z hx, val_of_mem10 z hx', val_of_mem10 z (z.A.mul_mem hx hx'), ← map_mul]
  rfl

private lemma val_one2 : z.val 1 = 1 := by
  rw [val_of_mem10 z z.A.one_mem]
  exact map_one z.φ

private lemma val_zero2 : z.val 0 = 0 := by
  rw [val_of_mem10 z z.A.zero_mem]
  exact map_zero z.φ

private lemma val_inv_mul_val {x : K} (hx : x ∈ z.A) (hx' : x⁻¹ ∈ z.A) (h0 : x ≠ 0) :
    z.val x⁻¹ * z.val x = 1 := by
  rw [← val_mul26 z hx' hx, inv_mul_cancel₀ h0, val_one2]

private lemma exists_normalizing_denominator {β : Type} [Finite β] (v : AbsoluteValue F ℝ) (M : β → K)
    (hM : ∀ b, M b ∈ z.A ∧ (M b)⁻¹ ∈ z.A) {b₁ : β} (h₁ : M b₁ ≠ 0) :
    ∃ b₀, M b₀ ≠ 0 ∧ z.val (M b₀) ≠ 0 ∧ ∀ b, v (z.val (M b / M b₀)) ≤ 1 := by
  classical
  have := Fintype.ofFinite β
  obtain ⟨b₀, hb₀, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun b => M b ≠ 0)
    (fun b => v (z.val (M b))) ⟨b₁, by simpa using h₁⟩
  have h₀ : M b₀ ≠ 0 := (Finset.mem_filter.mp hb₀).2
  have hinv := val_inv_mul_val z (hM b₀).1 (hM b₀).2 h₀
  have hWitness : z.val (M b₀) ≠ 0 := right_ne_zero_of_mul_eq_one hinv
  refine ⟨b₀, h₀, hWitness, fun b => ?_⟩
  by_cases hb : M b = 0
  · simp [hb, val_zero2]
  rw [div_eq_mul_inv, val_mul26 z (hM b).1 (hM b₀).2, map_mul]
  have hle : v (z.val (M b)) ≤ v (z.val (M b₀)) := hmax b (by simpa using hb)
  have hBase4 : v (z.val (M b₀)⁻¹) * v (z.val (M b₀)) = 1 := by rw [← map_mul, hinv, map_one]
  nlinarith [v.nonneg (z.val (M b₀)⁻¹)]

end Point

private lemma label_height_of_conditional_integral {G : ℕ → ℕ} (hR : LabelHeightStatement G) (E : IndependentParameterField) (g : ℕ)
    {γ ι : Type} [Fintype γ] [Fintype ι] (c : γ → E.K) (y : ι → E.K) (ρ : E.K) (P : Prop)
    (hc : E.StructuralData g c) (hy : E.StructuralData g y) (hρ : AlgOfSize2 g E.y ρ)
    (h : P → IsIntegral (Algebra.adjoin (gen c) (Set.range y)) ρ) :
    ∃ S : Finset E.K, IsAdmissible8 (G g) E.y S ∧ (∀ a ∈ S, a ∈ gen c) ∧ ∀ (F : Type) [Field F]
      (z : RationalPoint2 E.K F), (∀ a ∈ S, a ∈ z.A) → (∀ i, y i ∈ z.A) → ρ ∈ z.A →
      ∀ (w : AbsoluteValue F ℝ) (μ : ℝ), 1 ≤ μ → (∀ a ∈ S, w (z.val a) ≤ μ) →
      (∀ i, w (z.val (y i)) ≤ 1) → P →
        w (z.val ρ) ≤ G g * μ ∧ (IsNonarchimedean w → w (z.val ρ) ≤ μ) := by
  by_cases hP : P
  · obtain ⟨S, hS, hSc, hb⟩ := hR E g γ ι c y ρ hc hy hρ (h hP)
    exact ⟨S, hS, hSc, fun F _ z hS hy hρ w μ hμ hw hy' _ => hb F z hS hy hρ w μ hμ hw hy'⟩
  · exact ⟨∅, ⟨by simp, by simp⟩, by simp, fun _ _ _ _ _ _ _ _ _ _ _ hp => absurd hp hP⟩

private lemma exists_pivot_val_bound {K F β : Type} [Field K] [Field F] [Finite β] (z : RationalPoint2 K F)
    (v : AbsoluteValue F ℝ) (N r : ℝ) (f : K) (M : β → K) (hM : ∀ b, M b ∈ z.A ∧ (M b)⁻¹ ∈ z.A)
    (hf : f ∈ z.A) {b₁ : β} (h₁ : M b₁ ≠ 0)
    (hRoot5 : ∀ b₀, M b₀ ≠ 0 → (∀ b, v (z.val (M b / M b₀)) ≤ 1) →
      v (z.val (f / M b₀)) ≤ N * r ∧ (IsNonarchimedean v → v (z.val (f / M b₀)) ≤ r)) :
    ∃ b₀, z.val (M b₀) ≠ 0 ∧ v (z.val f) ≤ N * r * v (z.val (M b₀)) ∧
      (IsNonarchimedean v → v (z.val f) ≤ r * v (z.val (M b₀))) := by
  obtain ⟨b₀, h0, hNz2, hle⟩ := exists_normalizing_denominator z v M hM h₁
  obtain ⟨hb, hb'⟩ := hRoot5 b₀ h0 hle
  have hq : f / M b₀ ∈ z.A := by rw [div_eq_mul_inv]; exact z.A.mul_mem hf (hM b₀).2
  have hValEq14 : v (z.val f) = v (z.val (f / M b₀)) * v (z.val (M b₀)) := by
    rw [← map_mul, ← val_mul26 z hq (hM b₀).1, div_mul_cancel₀ _ h0]
  refine ⟨b₀, hNz2, ?_, fun hna => ?_⟩
  · rw [hValEq14]; exact mul_le_mul_of_nonneg_right hb (v.nonneg _)
  · rw [hValEq14]; exact mul_le_mul_of_nonneg_right (hb' hna) (v.nonneg _)

private lemma alg_of_size_log_derivative {G : ℕ → ℕ} (hG : Good G) (hS : Size2.BoxEstimates G) (hDerivationAux : parameterComplexityStatement G)
    {g : ℕ} {X : DerivationFrame} {τ γ μ : Type} [Fintype τ] [Fintype γ] [Fintype μ] {y : τ → X.K}
    {c : γ → X.K} {w : μ → X.K} (hX : Sized2 g X y c w) {m : ℕ} (j : Fin m → γ)
    (hbasis : IsTranscendenceBasis ℚ (Sum.elim (c ∘ j) X.T)) {x₀ : X.K} (hx₀ : AlgOfSize2 g y x₀)
    (d : Derivation ℚ X.K X.K) (hc : ∀ b, d (c (j b)) = 0 ∨ d (c (j b)) = 1)
    (hStepAux3 : ∀ i, d (X.T i) = 0 ∨ d (X.T i) = 1) {x : X.K} (hx : AlgOfSize2 g y x) :
    AlgOfSize2 (G^[4] (2 * g)) y (d x / x) := by
  classical
  let E : IndependentParameterField := { K := X.K, τ := τ, y := y, indep := hX.indep }
  have hg : ∀ i, g ≤ G^[i] (2 * g) := fun i =>
    (by omega : g ≤ 2 * g).trans (iterate_le_iterate_of_le14 hG (Nat.zero_le i) le_rfl)
  have hPair2 : ∀ v : X.K, v = 0 ∨ v = 1 → AlgOfSize2 (G (2 * g)) y v := by
    have h₀ : AlgOfSize2 (2 * g) y x₀ := algOfSize_mono21 (hg 0) hx₀
    have hq := (hS.1 E (2 * g) _ _ h₀ h₀).2.2.2.2.2
    rintro v (rfl | rfl)
    · simpa using hq 0 (by simp)
    · simpa using hq 1 (by simpa using Nat.one_le_two_pow)
  have hjInjective : Function.Injective j := fun a b h =>
    Sum.inl_injective (hbasis.1.injective (by simp [h]))
  have hm : m ≤ card γ := by simpa using Fintype.card_le_of_injective j hjInjective
  have hsub : gen (c ∘ j) ≤ X.κ := hX.base ▸
    IntermediateField.adjoin.mono ℚ _ _ (Set.range_comp_subset_range j c)
  let X' : DerivationFrame :=
    { K := X.K, κ := gen (c ∘ j), finiteSet := ⟨Finset.univ.image (c ∘ j), by
        rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]⟩,
      fg := fg_top_of_gen_eq_top _ _ hX.top, s := X.s, T := X.T,
      basis := transcendence_basis_over_gen_left hbasis, D := X.D,
      vertical := fun i x hx => X.vertical i x (hsub hx), dual := X.dual }
  have hCardLe40 := hX.card_le
  have hInd2 : ∀ {x : X.K}, AlgOfSize2 g y x → AlgOfSize2 (G (2 * g)) y x := fun h =>
    algOfSize_mono21 (hg 1) h
  have hX' : Sized2 (G (2 * g)) X' y (c ∘ j) (Sum.elim c w) :=
    { indep := hX.indep, base := rfl
      top := by
        rw [eq_top_iff, ← hX.top]
        exact IntermediateField.adjoin.mono ℚ _ _ (by rintro _ ⟨l, rfl⟩; exact ⟨.inr l, rfl⟩)
      card_le := by
        have : 2 * g ≤ G^[1] (2 * g) := self_le_apply3 hG _
        simp only [Fintype.card_sum, Fintype.card_fin]
        change card τ + m + (card γ + card μ) + X.s ≤ G^[1] (2 * g)
        omega
      size := ⟨fun b => hInd2 (hX.size.1 (j b)), fun l => by
        cases l with
        | inl b => exact hInd2 (hX.size.1 b)
        | inr b => exact hInd2 (hX.size.2.1 b), fun i => hInd2 (hX.size.2.2 i)⟩ }
  have hd : AlgOfSize2 (G^[2] (2 * g)) y (d x) :=
    hDerivationAux (G (2 * g)) X' τ (Fin m) (γ ⊕ μ) y (c ∘ j) (Sum.elim c w) d hX'
      (fun b => hPair2 _ (hc b)) (fun i => hPair2 _ (hStepAux3 i)) x (hInd2 hx)
  have hi : AlgOfSize2 (G^[3] (2 * g)) y x⁻¹ :=
    (hS.1 E (G^[2] (2 * g)) x x (algOfSize_mono21 (hg 2) hx) (algOfSize_mono21 (hg 2) hx)).2.2.2.1
  rw [div_eq_mul_inv]
  exact (hS.1 E (G^[3] (2 * g)) _ _ (algOfSize_mono21 (iterate_le_iterate_of_le14 hG (by norm_num) le_rfl)
    hd) hi).2.1

theorem contraction_of_deriv_and_label_height : JacobianComparisonOfIntegralBound := by
  classical
  intro hTransfer36 hBaseChange8 hLocalCriterion2 hFiber G G' hL hS hDerivationAux hR g X τ γ μ _ _ _ y c w hX K₀ _ _ hFG3 ι n shiftDerivation
    T₀ hT B _ u hcard hu hIndexJ
  rcases isEmpty_or_nonempty B with hB | ⟨⟨a₀⟩⟩
  · exact ⟨1, ∅, ∅, ⟨by simp, by simp⟩, by simp, subset_rfl, fun F _ z _ =>
      ⟨by rw [val_one2]; exact one_ne_zero, fun _ _ _ _ a => isEmptyElim a⟩⟩
  obtain ⟨k, m, e, δ, ψ, j, hψ, hbasis, hδ, hcon⟩ := hTransfer36 X γ c hX.base K₀ hFG3 ι n shiftDerivation T₀ hT
  have hG := hL.1
  set level2 : ℕ → ℕ := fun i => G^[i] (2 * g)
  have tail_sum_eq_add_succ : ∀ i, G (level2 i) = level2 (i + 1) := fun i =>
    (Function.iterate_succ_apply' G i _).symm
  have supported_lowerSet_mono : ∀ {i i'}, i ≤ i' → level2 i ≤ level2 i' := fun h => iterate_le_iterate_of_le14 hG h le_rfl
  have two_le : 2 * g ≤ G g := by
    refine le_trans ?_ (hG.2 g)
    calc 2 * g ≤ (g + 2) ^ 2 := by nlinarith
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have filtration_zero : level2 0 = 2 * g := rfl
  have pow_le : (g + 2) ^ (g + 2) ≤ level2 1 :=
    (hG.2 g).trans ((hG.1 (by omega : g ≤ 2 * g)).trans_eq (Function.iterate_one G ▸ rfl))
  have roundedWeight_le_scaled : ∀ i ≤ 98, level2 i ≤ G' g := fun i hi =>
    calc level2 i = G^[i] (2 * g) := rfl
      _ ≤ G^[i] (G g) := hG.1.iterate i two_le
      _ = G^[i + 1] g := (Function.iterate_succ_apply G i g).symm
      _ ≤ G^[99] g := iterate_le_iterate_of_le14 hG (by omega) le_rfl
      _ ≤ G' g := hL.2 g
  have hCardLe40 := hX.card_le
  have hs : X.s ≤ g := by omega
  have hng : n ≤ g := by omega
  have hgl : ∀ i, g ≤ level2 i := fun i => (show g ≤ level2 0 by omega).trans (supported_lowerSet_mono (Nat.zero_le i))
  let E : IndependentParameterField := { K := X.K, τ := τ, y := y, indep := hX.indep }
  have hInd2 : ∀ {i i' : ℕ} {x : X.K}, i ≤ i' → AlgOfSize2 (level2 i) y x → AlgOfSize2 (level2 i') y x :=
    fun h => algOfSize_mono21 (supported_lowerSet_mono h)
  have hg : ∀ i {x : X.K}, AlgOfSize2 g y x → AlgOfSize2 (level2 i) y x := fun i =>
    algOfSize_mono21 (hgl i)
  have hmul : ∀ i {x x' : X.K}, AlgOfSize2 (level2 i) y x → AlgOfSize2 (level2 i) y x' →
      AlgOfSize2 (level2 (i + 1)) y (x * x') := fun i {x x'} hx hx' => by
    rw [← tail_sum_eq_add_succ]; exact (hS.1 E (level2 i) x x' hx hx').2.1
  have hinv : ∀ i {x : X.K}, AlgOfSize2 (level2 i) y x → AlgOfSize2 (level2 (i + 1)) y x⁻¹ :=
    fun i {x} hx => by rw [← tail_sum_eq_add_succ]; exact (hS.1 E (level2 i) x x hx hx).2.2.2.1
  have hDetAux4 : ∀ i {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι X.K), card ι ≤ level2 i →
      (∀ a b, AlgOfSize2 (level2 i) y (M a b)) → AlgOfSize2 (level2 (i + 1)) y M.det :=
    fun i ι _ _ M hc hM => by rw [← tail_sum_eq_add_succ]; exact (hS.2.1 E (level2 i) ι).2 M hc hM
  have hdx : ∀ d : Derivation ℚ X.K X.K, (∀ b, d (c (j b)) = 0 ∨ d (c (j b)) = 1) →
      (∀ i, d (X.T i) = 0 ∨ d (X.T i) = 1) → ∀ x, AlgOfSize2 g y x →
        AlgOfSize2 (level2 4) y (d x / x) := fun d hc hStepAux3 x hx =>
    alg_of_size_log_derivative hG hS hDerivationAux hX j hbasis (hIndexJ a₀).2 d hc hStepAux3 hx
  have imported_bound_spec : ∀ l : Fin k ⊕ Fin X.s,
      (∀ b, Sum.elim δ X.D l (c (j b)) = 0 ∨ Sum.elim δ X.D l (c (j b)) = 1) ∧
      ∀ i, Sum.elim δ X.D l (X.T i) = 0 ∨ Sum.elim δ X.D l (X.T i) = 1 := by
    rintro (a | i)
    · exact ⟨(hδ a).2.2, fun i => .inl ((hδ a).2.1 i)⟩
    · refine ⟨fun b => .inl (X.vertical i _ ?_), fun i' => ?_⟩
      · exact hX.base ▸ IntermediateField.subset_adjoin ℚ _ ⟨j b, rfl⟩
      · simp only [Sum.elim_inr, X.dual]
        split_ifs <;> simp
  let ξ : B → Fin k ⊕ Fin X.s → X.K := fun a => ι ∘ u a ∘ e
  let full : B → X.K := fun a => LogJacobianBounds.logJacobian2 (Sum.elim δ X.D) (ξ a)
  let β := Fin X.s → Fin k ⊕ Fin X.s
  let minorDet2 : B → β → X.K := fun a b => LogJacobianBounds.logJacobian2 X.D (ξ a ∘ b)
  have hUpper13 : card (Fin k ⊕ Fin X.s) = n := by simpa using Fintype.card_congr e
  have hDistBound : ∀ a, AlgOfSize2 (level2 5) y (full a) := fun a =>
    hDetAux4 4 _ (by rw [hUpper13]; exact hng.trans (hgl 4))
      fun i l => hdx _ (imported_bound_spec l).1 (imported_bound_spec l).2 _ (hu a (e i))
  have hPairAlg : ∀ a b, AlgOfSize2 (level2 5) y (minorDet2 a b) := fun a b =>
    hDetAux4 4 _ (by simpa using hs.trans (hgl 4))
      fun i l => hdx _ (imported_bound_spec (.inr l)).1 (imported_bound_spec (.inr l)).2 _ (hu a (e (b i)))
  have hNonvanishing5 : ∀ a, ι (logJacobianDet shiftDerivation (u a)) ≠ 0 := fun a => (map_ne_zero ι).mpr (hIndexJ a).1
  have hFullEq : ∀ a, full a = ψ * ι (logJacobianDet shiftDerivation (u a)) := fun a => by
    rw [det_eq_log_jacobian]; exact hcon (u a)
  have hψs : AlgOfSize2 (level2 6) y ψ := by
    have : ψ = full a₀ * (ι (logJacobianDet shiftDerivation (u a₀)))⁻¹ := by
      rw [hFullEq, mul_inv_cancel_right₀ (hNonvanishing5 a₀)]
    rw [this]
    exact hmul 5 (hDistBound a₀) (hinv 4 (hg 4 (hIndexJ a₀).2))
  have hPsiInv : AlgOfSize2 (level2 7) y ψ⁻¹ := hinv 6 hψs
  have hquot : ∀ {x x' : X.K}, AlgOfSize2 (level2 5) y x → AlgOfSize2 (level2 5) y x' →
      AlgOfSize2 (level2 7) y (x / x') := fun hx hx' => by
    rw [div_eq_mul_inv]; exact hmul 6 (hInd2 (by norm_num) hx) (hinv 5 hx')
  have hβ : card β = n ^ X.s := by simp only [β, Fintype.card_fun, hUpper13, Fintype.card_fin]
  have hP : card (B × β) ≤ (g + 2) ^ (g + 2) := by
    rw [Fintype.card_prod, hβ]
    calc card B * n ^ X.s ≤ (g + 2) * (g + 2) ^ X.s :=
          Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)
      _ = (g + 2) ^ (X.s + 1) := by ring
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hPrimeGe : card (B × β) ≤ level2 7 := hP.trans (pow_le.trans (supported_lowerSet_mono (by norm_num)))
  have hCardBeta : card β ≤ level2 7 := (Fintype.card_le_of_surjective Prod.snd
    fun b => ⟨(a₀, b), rfl⟩).trans hPrimeGe
  have hcF : E.StructuralData (level2 7) c := ⟨(by omega : card τ ≤ g).trans (hgl 7),
    (by omega : card γ ≤ g).trans (hgl 7), fun l => hg 7 (hX.size.1 l)⟩
  choose Sf hFinite5 hSSub2 hSAux2 using fun p : B × β =>
    label_height_of_conditional_integral hR E (level2 7) c (fun b => minorDet2 p.1 b / minorDet2 p.1 p.2) (full p.1 / minorDet2 p.1 p.2)
      (minorDet2 p.1 p.2 ≠ 0) hcF ⟨(by omega : card τ ≤ g).trans (hgl 7), hCardBeta,
        fun b => hquot (hPairAlg p.1 b) (hPairAlg p.1 p.2)⟩ (hquot (hDistBound p.1) (hPairAlg p.1 p.2))
      fun h => hX.base ▸ hBaseChange8 X.K X.κ X.fg k X.s δ X.D (fun a => (hδ a).1)
        (vertical_derivation_mem_span2 hFiber X) (ξ p.1) p.2 h
  let supportUnion : Finset X.K := Finset.univ.biUnion Sf
  let i₁ : Finset X.K := Finset.univ.image fun p : B × β => minorDet2 p.1 p.2
  let i₂ : Finset X.K := Finset.univ.image fun p : B × β => (minorDet2 p.1 p.2)⁻¹
  let i₃ : Finset X.K := Finset.univ.image fun a => ι (logJacobianDet shiftDerivation (u a))
  let 𝒢 : Finset X.K := supportUnion ∪ i₁ ∪ i₂ ∪ i₃ ∪ {ψ, ψ⁻¹}
  have hGeneratorsMem : ∀ x, x ∈ supportUnion ∨ x ∈ i₁ ∨ x ∈ i₂ ∨ x ∈ i₃ ∨ x = ψ ∨ x = ψ⁻¹ → x ∈ 𝒢 := by
    intro x hx
    simp only [𝒢, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  refine ⟨ψ, supportUnion, 𝒢, ⟨?_, ?_⟩, ?_, fun x hx => hGeneratorsMem x (.inl hx), ?_⟩
  · have hSetBound3 : supportUnion.card ≤ card (B × β) * level2 8 := by
      refine Finset.card_biUnion_le.trans ?_
      calc ∑ p, (Sf p).card ≤ ∑ _p : B × β, level2 8 :=
            Finset.sum_le_sum fun p _ => (tail_sum_eq_add_succ 7) ▸ (hFinite5 p).1
        _ = card (B × β) * level2 8 := by simp
    have e₁ : 𝒢.card ≤ (supportUnion ∪ i₁ ∪ i₂ ∪ i₃).card + ({ψ, ψ⁻¹} : Finset X.K).card :=
      Finset.card_union_le _ _
    have e₂ := Finset.card_union_le (supportUnion ∪ i₁ ∪ i₂) i₃
    have e₃ := Finset.card_union_le (supportUnion ∪ i₁) i₂
    have e₄ := Finset.card_union_le supportUnion i₁
    have f₁ : i₁.card ≤ card (B × β) := Finset.card_image_le.trans (by simp)
    have f₂ : i₂.card ≤ card (B × β) := Finset.card_image_le.trans (by simp)
    have f₃ : i₃.card ≤ card B := Finset.card_image_le.trans (by simp)
    have f₄ : ({ψ, ψ⁻¹} : Finset X.K).card ≤ 2 := Finset.card_le_two
    have := sum_with_product_le_growth hG hSetBound3 (hPrimeGe.trans (supported_lowerSet_mono (by norm_num)))
      ((by omega : card B ≤ g).trans (hgl 8))
    rw [tail_sum_eq_add_succ] at this
    exact (by omega : 𝒢.card ≤ level2 (8 + 1)).trans (roundedWeight_le_scaled 9 (by norm_num))
  · intro x hx
    have hAuxBound : ∀ {x : X.K}, AlgOfSize2 (level2 8) y x → AlgOfSize2 (G' g) y x :=
      algOfSize_mono21 (roundedWeight_le_scaled 8 (by norm_num))
    rcases Finset.mem_union.mp hx with hx | hx
    rotate_left
    · rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hAuxBound (hInd2 (by norm_num) hψs)
      · rw [Finset.mem_singleton.mp hx]; exact hAuxBound (hInd2 (by norm_num) hPsiInv)
    rcases Finset.mem_union.mp hx with hx | hx
    rotate_left
    · obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hx
      exact hAuxBound (hg 8 (hIndexJ a).2)
    rcases Finset.mem_union.mp hx with hx | hx
    rotate_left
    · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hx
      exact hAuxBound (hInd2 (by norm_num) (hinv 5 (hPairAlg p.1 p.2)))
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨p, -, hp⟩ := Finset.mem_biUnion.mp hx
      exact hAuxBound (by rw [← tail_sum_eq_add_succ]; exact (hFinite5 p).2 x hp)
    · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hx
      exact hAuxBound (hInd2 (by norm_num) (hPairAlg p.1 p.2))
  · intro x hx
    obtain ⟨p, -, hp⟩ := Finset.mem_biUnion.mp hx
    exact hX.base ▸ hSSub2 p x hp
  intro F _ z h𝒢
  have hA : ∀ {x}, x ∈ supportUnion ∨ x ∈ i₁ ∨ x ∈ i₂ ∨ x ∈ i₃ ∨ x = ψ ∨ x = ψ⁻¹ → x ∈ z.A :=
    fun h => h𝒢 _ (hGeneratorsMem _ h)
  have hPsi9 : ψ ∈ z.A := hA (.inr (.inr (.inr (.inr (.inl rfl)))))
  have hPsiInvMem2 : ψ⁻¹ ∈ z.A := hA (.inr (.inr (.inr (.inr (.inr rfl)))))
  have hMassAux : ∀ a b, minorDet2 a b ∈ z.A ∧ (minorDet2 a b)⁻¹ ∈ z.A := fun a b =>
    ⟨hA (.inr (.inl (Finset.mem_image_of_mem _ (Finset.mem_univ (a, b))))),
      hA (.inr (.inr (.inl (Finset.mem_image_of_mem _ (Finset.mem_univ (a, b))))))⟩
  have hAAux6 : ∀ a, ι (logJacobianDet shiftDerivation (u a)) ∈ z.A := fun a =>
    hA (.inr (.inr (.inr (.inl (Finset.mem_image_of_mem _ (Finset.mem_univ a))))))
  refine ⟨right_ne_zero_of_mul_eq_one (val_inv_mul_val z hPsi9 hPsiInvMem2 hψ), fun v r hr hSAux4 a => ?_⟩
  have hNonzero : full a ≠ 0 := by rw [hFullEq]; exact mul_ne_zero hψ (hNonvanishing5 a)
  obtain ⟨b₁, hb₁⟩ := hLocalCriterion2 X.K k X.s δ X.D (ξ a) hNonzero
  have hfA : full a ∈ z.A := by rw [hFullEq]; exact z.A.mul_mem hPsi9 (hAAux6 a)
  obtain ⟨b₀, hNz2, hb, hb'⟩ := exists_pivot_val_bound z v (G (level2 7)) r (full a) (minorDet2 a) (hMassAux a) hfA hb₁
    fun b₀ h0 hle => hSAux2 (a, b₀) F z
      (fun x hx => hA (.inl (Finset.mem_biUnion.mpr ⟨(a, b₀), Finset.mem_univ _, hx⟩)))
      (fun b => by rw [div_eq_mul_inv]; exact z.A.mul_mem (hMassAux a b).1 (hMassAux a b₀).2)
      (by rw [div_eq_mul_inv]; exact z.A.mul_mem hfA (hMassAux a b₀).2) v r hr
      (fun x hx => hSAux4 x (Finset.mem_biUnion.mpr ⟨(a, b₀), Finset.mem_univ _, hx⟩)) hle h0
  have hValEq14 : z.val ψ * z.val (ι (logJacobianDet shiftDerivation (u a))) = z.val (full a) := by
    rw [← val_mul26 z hPsi9 (hAAux6 a), hFullEq]
  have hlj : logJacobianDet X.D (ι ∘ u a ∘ (e ∘ b₀)) = minorDet2 a b₀ := det_eq_log_jacobian _ _
  have hGEight : (G (level2 7) : ℝ) ≤ G' g := by
    exact_mod_cast (tail_sum_eq_add_succ 7).trans_le (roundedWeight_le_scaled 8 (by norm_num))
  refine ⟨e ∘ b₀, by rw [hlj]; exact hNz2, ?_, fun hna => ?_⟩
  · rw [hlj, hValEq14]
    exact hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hGEight (by linarith))
      (v.nonneg _))
  · rw [hlj, hValEq14]
    exact hb' hna

end ArithmeticCore.V.Vojta.Field
