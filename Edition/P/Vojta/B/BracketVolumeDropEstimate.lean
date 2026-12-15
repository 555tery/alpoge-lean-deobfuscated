/- Reading edition
Combines size bounds for sums, products and pairings of derivation values with local
volume formulas to prove a volume drop estimate for bracket-structured derivation
families.
-/

module
public import P.Vojta.E.ExplicitIntermediateStatements
import P.Vojta.L.LogDerivativeBracketVolumeBounds
import P.Vojta.G.GrowthIterationAndJumpClosure
import P.Arithmetic.L.LocalPointEvaluationArithmetic

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Main7.stages2
open StatementData Module ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.Field ArithmeticCore.V.AbcCriteria ArithmeticCore.V.AbcCriteria.Assumptions2
open ArithmeticCore.V.AbcCriteria.stages2 (stageFactor ProductFormulaProperties)
open ArithmeticCore.V.AbcCriteria.stages2.ComputableBound (scaled_single_column_volume_bound scaled_alternating_det_volume_bound log_deriv_pairing_eq_on_span
  log_deriv_pairing_lie_bracket logDerivCoefficient logDerivArgument deriv_eq_coeff_mul_log_deriv log_deriv_choice_cases
  abs_one_add_eq_one_of_lt_one2 log_deriv_pairing_neg)
open ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.HeightBoundAssembly (val_zero2 val_one2 mem_and_val_add mem_and_val_mul val_sub14 val_sum7 div_mem_and_val_div5
  val_det8)

section SelectionBounds

private theorem algOfSize_mono6 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize2 g y x) : AlgOfSize2 g' y x := by
  obtain ⟨H, hH, ⟨hd, hc⟩, hz⟩ := hx
  exact ⟨H, hH, ⟨hd.trans h, hc.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hz⟩

private theorem algOfSize_zero2 {τ K : Type} [CommRing K] [Nontrivial K] (y : τ → K) {g : ℕ}
    (hg : 1 ≤ g) : AlgOfSize2 g y 0 := by
  classical
  refine ⟨MvPolynomial.X none, MvPolynomial.X_ne_zero _, ⟨?_, ?_⟩, by simp⟩
  · rw [MvPolynomial.totalDegree_X]; exact hg
  · rw [MvPolynomial.support_X, Finset.sum_singleton, MvPolynomial.coeff_X]
    simpa using Nat.one_le_two_pow

variable {G : ℕ → ℕ}

private theorem alg_of_size_iterate_ops (arithmetic : Size2.ArithmeticSizeBounds G) (E : IndependentParameterField) {i h : ℕ} {a b : E.K}
    (ha : AlgOfSize2 (G^[i] h) E.y a) (hb : AlgOfSize2 (G^[i] h) E.y b) :
    AlgOfSize2 (G^[i + 1] h) E.y (a + b) ∧ AlgOfSize2 (G^[i + 1] h) E.y (a * b) ∧
      AlgOfSize2 (G^[i + 1] h) E.y (-a) ∧ AlgOfSize2 (G^[i + 1] h) E.y a⁻¹ := by
  rw [Function.iterate_succ_apply']
  obtain ⟨h1, h2, h3, h4, -⟩ := arithmetic E _ a b ha hb
  exact ⟨h1, h2, h3, h4⟩

private theorem algOfSize_iterate_mono (hG : Good G) {τ K : Type} [CommRing K] {y : τ → K} {x : K} {i j h : ℕ}
    (hij : i ≤ j) (hx : AlgOfSize2 (G^[i] h) y x) : AlgOfSize2 (G^[j] h) y x :=
  algOfSize_mono6 (hG.iterate_growth_le_tower hij le_rfl) hx

private theorem alg_of_size_small_int (hG : Good G) (arithmetic : Size2.ArithmeticSizeBounds G) (E : IndependentParameterField) (h : ℕ) (m : ℤ)
    (hm : m.natAbs ≤ 1) : AlgOfSize2 (G^[2] h) E.y (m : E.K) := by
  have h0 : AlgOfSize2 (G^[1] h) E.y (0 : E.K) :=
    algOfSize_zero2 E.y ((Nat.le_add_left 1 h).trans (hG.add_le_iterate 1 h))
  have := (arithmetic E (G^[1] h) 0 0 h0 h0).2.2.2.2.2 m (hm.trans Nat.one_le_two_pow)
  rwa [← Function.iterate_succ_apply' G 1 h] at this

private theorem algOfSize_finset_sum (hG : Good G) (additionLawsExistIff : Size2.BoxEstimates G) (E : IndependentParameterField) {n h : ℕ} (hn : n ≤ h)
    (a : Fin n → E.K) (ha : ∀ i, AlgOfSize2 h E.y (a i)) : AlgOfSize2 (G^[5] h) E.y (∑ i, a i) := by
  classical
  have ha' : ∀ i, AlgOfSize2 (G^[2] h) E.y (a i) := fun i =>
    algOfSize_mono6 (hG.le_growth_iterate 2 h) (ha i)
  have h1 : AlgOfSize2 (G^[2] h) E.y (1 : E.K) := by
    simpa using alg_of_size_small_int hG additionLawsExistIff.1 E h 1 (by norm_num)
  have hm1 : AlgOfSize2 (G^[2] h) E.y (-1 : E.K) := by
    simpa using alg_of_size_small_int hG additionLawsExistIff.1 E h (-1) (by norm_num)
  set M : Matrix (Fin n) (Fin n) E.K :=
    1 + Matrix.replicateCol Unit (fun _ => (1 : E.K)) * Matrix.replicateRow Unit a with hMDef
  have hM : ∀ i j, AlgOfSize2 (G^[3] h) E.y (M i j) := by
    intro i j
    have e : M i j = (if i = j then 1 else 0) + a j := by
      simp [hMDef, Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply, Matrix.replicateCol,
        Matrix.replicateRow]
    rw [e]
    split_ifs
    · exact (alg_of_size_iterate_ops additionLawsExistIff.1 E h1 (ha' j)).1
    · rw [zero_add]; exact algOfSize_iterate_mono hG (by norm_num) (ha' j)
  have hDetAux4 : AlgOfSize2 (G^[4] h) E.y M.det := by
    have := (additionLawsExistIff.2.1 E (G^[3] h) (Fin n)).2 M (by simpa using hn.trans (hG.le_growth_iterate 3 h)) hM
    rwa [← Function.iterate_succ_apply' G 3 h] at this
  have hVal2 : M.det = 1 + ∑ i, a i := by
    rw [hMDef, Matrix.det_one_add_replicateCol_mul_replicateRow]
    simp [dotProduct]
  have hs : ∑ i, a i = M.det + -1 := by rw [hVal2]; ring
  rw [hs]
  exact (alg_of_size_iterate_ops additionLawsExistIff.1 E hDetAux4 (algOfSize_iterate_mono hG (by norm_num) hm1)).1

end SelectionBounds

section importedCharts
variable {G : ℕ → ℕ}

private abbrev independentFieldOfSize (X : GaussianRayAgreement) {g : ℕ} (hX : X.Size2 g) : IndependentParameterField where
  K := X.K
  τ := Fin X.m ⊕ Fin X.s
  y := X.y
  indep := hX.indep

private theorem ht_nonneg (x : ℚ) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem size_mono14 (X : GaussianRayAgreement) {g g' : ℕ} (h : g ≤ g') (hX : X.Size2 g) : X.Size2 g' :=
  ⟨hX.indep, hX.base, hX.top, hX.card_le.trans h, fun j => algOfSize_mono6 h (hX.size.1 j),
    fun l => algOfSize_mono6 h (hX.size.2.1 l), fun i => algOfSize_mono6 h (hX.size.2.2 i)⟩

private theorem locallyRealizable_mono7 (X : GaussianRayAgreement) {g g' e e' : ℕ} {J : ℝ} (hg : g ≤ g') (he : e' ≤ e)
    (hX : X.Admissible4 g e J) : X.Admissible4 g' e' J := by
  obtain ⟨hs, ⟨hw, hT⟩, ⟨hIndexJ, hc⟩, hgen⟩ := hX
  have hJNonneg : 0 ≤ J := (Nat.cast_nonneg _).trans hIndexJ
  have hgg : (g : ℝ) * J ≤ g' * J := mul_le_mul_of_nonneg_right (by exact_mod_cast hg) hJNonneg
  have hee : (e' : ℝ) ≤ e := by exact_mod_cast he
  exact ⟨size_mono14 X hg hs, ⟨fun l => (hw l).trans hgg, fun i => (hT i).trans hgg⟩,
    ⟨hee.trans hIndexJ, fun k => (mul_le_mul_of_nonneg_right hee (ht_nonneg _)).trans (hc k)⟩,
    fun f hf => hgen f (algOfSize_mono6 he hf)⟩

private theorem bounded_derivations_comp_injective (X : GaussianRayAgreement) {g : ℕ} {κ κ' : Type} {v : κ → Derivation ℚ X.K X.K}
    (hWitness : X.IndependentVerticalDerivations g v) {e : κ' → κ} (he : Function.Injective e) : X.IndependentVerticalDerivations g (fun x => v (e x)) :=
  ⟨fun a => hWitness.1 (e a), hWitness.2.1.comp e he, fun a i => hWitness.2.2 (e a) i⟩

private theorem alg_of_size_pairing (hG : Good G) (additionLawsExistIff : Size2.BoxEstimates G) (X : GaussianRayAgreement) {g n : ℕ}
    (hX : X.Size2 g) (hn : n ≤ g) (D : Derivation ℚ X.K X.K) (f γ : Fin n → X.K)
    (hf : ∀ i, AlgOfSize2 g X.y (f i))
    (hγ : ∀ i, AlgOfSize2 g X.y (γ i)) (hD : ∀ i, AlgOfSize2 (G g) X.y (D (f i))) :
    AlgOfSize2 (G^[8] g) X.y (logDerivPairing f γ D) := by
  have hValLe7 : ∀ i, AlgOfSize2 (G^[3] g) X.y (γ i * (D (f i) / f i)) := by
    intro i
    have hinv := (alg_of_size_iterate_ops (i := 0) additionLawsExistIff.1 (independentFieldOfSize X hX) (hf i) (hf i)).2.2.2
    have hq := (alg_of_size_iterate_ops (i := 1) additionLawsExistIff.1 (independentFieldOfSize X hX) (hD i) hinv).2.1
    rw [div_eq_mul_inv]
    exact (alg_of_size_iterate_ops (i := 2) additionLawsExistIff.1 (independentFieldOfSize X hX) (algOfSize_iterate_mono hG (i := 0) (by norm_num) (hγ i)) hq).2.1
  have := algOfSize_finset_sum hG additionLawsExistIff (independentFieldOfSize X hX) (hn.trans (hG.le_growth_iterate 3 g)) _ hValLe7
  rwa [← Function.iterate_add_apply] at this

private theorem alg_of_size_bracket_pairing (hG : Good G) (additionLawsExistIff : Size2.BoxEstimates G) (X : GaussianRayAgreement) {g n : ℕ}
    (hX : X.Size2 g) (hn : n ≤ g) (x y : Derivation ℚ X.K X.K) (f γ : Fin n → X.K)
    (hf : ∀ i, AlgOfSize2 g X.y (f i))
    (hx : ∀ i, AlgOfSize2 (G g) X.y (x (f i)) ∧ AlgOfSize2 (G g) X.y (x (γ i)))
    (hy : ∀ i, AlgOfSize2 (G g) X.y (y (f i)) ∧ AlgOfSize2 (G g) X.y (y (γ i))) :
    AlgOfSize2 (G^[10] g) X.y (logDifferentialPairing f γ x y) := by
  have hValLe7 : ∀ i,
      AlgOfSize2 (G^[5] g) X.y (y (γ i) * (x (f i) / f i) - x (γ i) * (y (f i) / f i)) := by
    intro i
    have hinv := (alg_of_size_iterate_ops (i := 0) additionLawsExistIff.1 (independentFieldOfSize X hX) (hf i) (hf i)).2.2.2
    have hEvalQ2 := (alg_of_size_iterate_ops (i := 1) additionLawsExistIff.1 (independentFieldOfSize X hX) (hx i).1 hinv).2.1
    have hEvalY := (alg_of_size_iterate_ops (i := 1) additionLawsExistIff.1 (independentFieldOfSize X hX) (hy i).1 hinv).2.1
    have hp := (alg_of_size_iterate_ops (i := 2) additionLawsExistIff.1 (independentFieldOfSize X hX)
      (algOfSize_iterate_mono hG (i := 1) (by norm_num) (hy i).2) hEvalQ2).2.1
    have hp' := (alg_of_size_iterate_ops (i := 2) additionLawsExistIff.1 (independentFieldOfSize X hX)
      (algOfSize_iterate_mono hG (i := 1) (by norm_num) (hx i).2) hEvalY).2.1
    have hn' := (alg_of_size_iterate_ops (i := 3) additionLawsExistIff.1 (independentFieldOfSize X hX) hp' hp').2.2.1
    rw [div_eq_mul_inv, div_eq_mul_inv, sub_eq_add_neg]
    exact (alg_of_size_iterate_ops (i := 4) additionLawsExistIff.1 (independentFieldOfSize X hX) (algOfSize_iterate_mono hG (by norm_num) hp) hn').1
  have := algOfSize_finset_sum hG additionLawsExistIff (independentFieldOfSize X hX) (hn.trans (hG.le_growth_iterate 5 g)) _ hValLe7
  rwa [← Function.iterate_add_apply] at this

open Classical in
private def admissibleRow (X : GaussianRayAgreement) (E : Finset Nat.Primes) (Φ : Finset X.K) {κ : Type}
    (v : κ → Derivation ℚ X.K X.K) (w : Option Nat.Primes) : Φ → κ → ℚ :=
  fun f => if X.admissibleTermAssignment E w f then X.row v f else 0

private theorem admissibleRow_apply (X : GaussianRayAgreement) {E : Finset Nat.Primes} {Φ : Finset X.K}
    {κ : Type} {v : κ → Derivation ℚ X.K X.K} {w : Option Nat.Primes} {f : X.K} (hf : f ∈ Φ)
    (h : X.admissibleTermAssignment E w f) (a : κ) : admissibleRow X E Φ v w ⟨f, hf⟩ a = X.z.val (v a f / f) := by
  simp [admissibleRow, h, GaussianRayAgreement.row]

private theorem localVolume_comp_eq_volume (X : GaussianRayAgreement) (E : Finset Nat.Primes) (Φ : Finset X.K) {κ κ' : Type}
    [Fintype κ'] [DecidableEq κ'] (v : κ → Derivation ℚ X.K X.K) (e : κ' → κ)
    (w : Option Nat.Primes) :
    X.localVolume E Φ (fun x => v (e x)) w =
      determinantValue (stageFactor w) (fun f => admissibleRow X E Φ v w f ∘ e) := by
  unfold GaussianRayAgreement.localVolume
  congr 1
  funext f
  unfold admissibleRow
  split_ifs <;> rfl

private theorem val_sum_mul_sub {K : Type} [Field K] (z : RationalPoint2 K ℚ) {n : ℕ}
    (a p q p' q' : Fin n → K) (ha : ∀ k, a k ∈ z.A) (hp : ∀ k, p k ∈ z.A) (hq : ∀ k, q k ∈ z.A)
    (hp' : ∀ k, p' k ∈ z.A)
    (hq' : ∀ k, q' k ∈ z.A) :
    z.val (∑ k, a k * (p k * q k - p' k * q' k)) =
      ∑ k, z.val (a k) * (z.val (p k) * z.val (q k) - z.val (p' k) * z.val (q' k)) := by
  have hm : ∀ k, p k * q k ∈ z.A := fun k => z.A.mul_mem (hp k) (hq k)
  have hm' : ∀ k, p' k * q' k ∈ z.A := fun k => z.A.mul_mem (hp' k) (hq' k)
  rw [val_sum7 z _ _ fun k _ => z.A.mul_mem (ha k) (z.A.sub_mem (hm k) (hm' k))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mem_and_val_mul z (ha k) (z.A.sub_mem (hm k) (hm' k)), val_sub14 z (hm k) (hm' k),
    mem_and_val_mul z (hp k) (hq k), mem_and_val_mul z (hp' k) (hq' k)]

end importedCharts

theorem bracket_volume_drop_holds : ContactApproximationReduction := by
  intro slot_optional_label_card_le productFormula bracket G G' hGG' additionLawsExistIff values iterDerivsUpTo limitData forms2 exists_stage_bound X E Φ g n r c
    f₀ γ₀ b t Λ J hStageBound hΦ hb hn hsize hScalarCondition hinv hKernelEq hlast hMemRadical hDetAux4 hloc
  classical
  have hG : Good G := hGG'.1
  obtain ⟨hLabelBound, hnon, -⟩ := slot_optional_label_card_le
  have hAtomCount2 : X.Size2 g := hStageBound.1
  have grading_rep : ∀ k, k ≤ 98 → G (G^[k] g) ≤ G' g := fun k hk =>
    hGG'.le (i := k + 1) (by rw [Function.iterate_succ_apply']) (by omega)
  have mem : ∀ k, k ≤ 98 → ∀ x, AlgOfSize2 (G^[k] g) X.y x → x ∈ X.z.A := fun k hk x hx =>
    hStageBound.2.2.2 x (algOfSize_mono6 ((hG.lowerTail _).le.trans (grading_rep k hk)) hx)
  have nz : ∀ k, k ≤ 98 → ∀ x, AlgOfSize2 (G^[k] g) X.y x → x ≠ 0 → X.z.val x ≠ 0 :=
    fun k hk x hx hx0 =>
      ((values X (G^[k] g) J).2 (locallyRealizable_mono7 X (hG.le_growth_iterate k g) (grading_rep k hk) hStageBound) x hx).1 hx0
  have hR : X.Admissible4 g (G g) J := locallyRealizable_mono7 X le_rfl (grading_rep 0 (by norm_num)) hStageBound
  have hD := iterDerivsUpTo X g _ b hAtomCount2 hb
  have hcard : r + c + 1 ≤ g := by
    have h1 := hD.1
    have h2 := hAtomCount2.card_le
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit] at h1
    omega
  have hAlgSize5 : ∀ z x, AlgOfSize2 g X.y x → AlgOfSize2 (G g) X.y (b z x) := hD.2.1
  have hPhiSize2 : ∀ f ∈ Φ, AlgOfSize2 g X.y f := hΦ.1.2
  have hq : ∀ z f, f ∈ Φ → b z f / f ∈ X.z.A := fun z f hf =>
    (div_mem_and_val_div5 X.z X.isLocal (mem 1 (by norm_num) _ (hAlgSize5 z f (hPhiSize2 f hf)))
      (mem 0 (by norm_num) _ (hPhiSize2 f hf)) (nz 0 (by norm_num) _ (hPhiSize2 f hf) (hΦ.2.1 f hf))).1
  have hb₁ : X.IndependentVerticalDerivations g fun x : Fin r ⊕ Fin c => b (.inl x) := bounded_derivations_comp_injective X hb Sum.inl_injective
  have hu : X.IndependentVerticalDerivations g fun a : Fin r => b (.inl (.inl a)) :=
    bounded_derivations_comp_injective X hb (Sum.inl_injective.comp Sum.inl_injective)
  have transformedGrowthSum := limitData X E Φ g _ b J hR hΦ hb
  have V₁ := limitData X E Φ g _ (fun x : Fin r ⊕ Fin c => b (.inl x)) J hR hΦ hb₁
  have V₀ := limitData X E Φ g _ (fun a : Fin r => b (.inl (.inl a))) J hR hΦ hu
  set N₁ : ℝ := ((G (Fintype.card Φ + Fintype.card (Fin r ⊕ Fin c) + Fintype.card Unit +
    Fintype.card (Fin n)) : ℕ) : ℝ) with hN₁
  set N₂ : ℝ := ((G (Fintype.card Φ + Fintype.card (Fin r) + Fintype.card (Fin c) +
    Fintype.card (Fin n ⊕ Fin n)) : ℕ) : ℝ) with hN₂
  have hy₁ : t * X.z.val (logDerivPairing f₀ γ₀ (b (.inr ()))) ≠ 0 :=
    mul_ne_zero hScalarCondition (nz 8 (by norm_num) _ (alg_of_size_pairing hG additionLawsExistIff X hAtomCount2 hn _ f₀ γ₀
      (fun i => (hsize i).1) (fun i => (hsize i).2) fun i => hAlgSize5 _ _ (hsize i).1) hlast)
  set M : Matrix (Fin c) (Fin c) X.K :=
    Matrix.of fun a a' => logDerivPairing f₀ γ₀ ⁅b (.inl (.inr a)), b (.inl (.inr a'))⁆ with hMDef
  have hMSize : ∀ a a', AlgOfSize2 (G^[10] g) X.y (M a a') := by
    intro a a'
    rw [hMDef, Matrix.of_apply, bracket _ _ f₀ γ₀ _ _ (hKernelEq (.inr a)) (hKernelEq (.inr a'))]
    exact alg_of_size_bracket_pairing hG additionLawsExistIff X hAtomCount2 hn _ _ f₀ γ₀ (fun i => (hsize i).1)
      (fun i => ⟨hAlgSize5 _ _ (hsize i).1, hAlgSize5 _ _ (hsize i).2⟩)
      (fun i => ⟨hAlgSize5 _ _ (hsize i).1, hAlgSize5 _ _ (hsize i).2⟩)
  have hMdet : AlgOfSize2 (G^[11] g) X.y M.det := by
    have := (additionLawsExistIff.2.1 (independentFieldOfSize X hAtomCount2) (G^[10] g) (Fin c)).2 M
      (by simpa using (show c ≤ g by omega).trans (hG.le_growth_iterate 10 g)) hMSize
    rwa [← Function.iterate_succ_apply' G 10 g] at this
  have hDetMap : X.z.val M.det = (M.map X.z.val).det :=
    val_det8 X.z M fun a a' => mem 10 (by norm_num) _ (hMSize a a')
  have hy₂ : t ^ c * (M.map X.z.val).det ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hScalarCondition) (hDetMap ▸ nz 11 (by norm_num) _ hMdet hDetAux4)
  have LocalLogApproximationAndSeparation : ∀ w, ∃ f γ : Fin n → X.K, (∀ x, logDerivPairing f γ (b x) = logDerivPairing f₀ γ₀ (b x)) ∧
      (∀ k l, (γ k / γ l = 0 ∨ γ k / γ l ∈ Φ) ∧ (1 + γ k / γ l = 0 ∨ 1 + γ k / γ l ∈ Φ)) ∧
      (∀ k, f k ∈ Φ ∧ X.admissibleTermAssignment E w (f k) ∧ γ k ∈ X.z.A) ∧ ∃ l, γ l ≠ 0 ∧ X.z.val (γ l) ≠ 0 ∧
        t * X.z.val (γ l) ≠ 0 ∧ stageFactor w (t * X.z.val (γ l)) ≤ bound (-Λ) w ∧
        ∀ k, stageFactor w (t * X.z.val (γ k)) ≤ stageFactor w (t * X.z.val (γ l)) := by
    intro w
    obtain ⟨f, γ, haAux, hwAux7, hAux3⟩ := hloc w
    obtain ⟨k₀, hk₀⟩ : ∃ k, γ k ≠ 0 := by
      by_contra hcon
      push Not at hcon
      apply hlast
      rw [← haAux]
      simp [logDerivPairing, hcon]
    obtain ⟨l, -, hl⟩ := Finset.exists_max_image Finset.univ (fun k => stageFactor w (t * X.z.val (γ k)))
      ⟨k₀, Finset.mem_univ _⟩
    have hle : ∀ k, stageFactor w (t * X.z.val (γ k)) ≤ stageFactor w (t * X.z.val (γ l)) := fun k =>
      hl k (Finset.mem_univ _)
    have hρ : t * X.z.val (γ l) ≠ 0 := by
      intro h0
      have h := hle k₀
      rw [h0, map_zero] at h
      exact mul_ne_zero hScalarCondition (nz 0 (by norm_num) _ (hAux3 k₀).2.2.1 hk₀)
        ((stageFactor w).eq_zero.1 (le_antisymm h ((stageFactor w).nonneg _)))
    have hCoordNe4 : γ l ≠ 0 := fun h0 => hρ (by rw [h0, val_zero2, mul_zero])
    exact ⟨f, γ, haAux, hwAux7, fun k => ⟨(hAux3 k).1, (hAux3 k).2.1, mem 0 (by norm_num) _ (hAux3 k).2.2.1⟩,
      l, hCoordNe4, nz 0 (by norm_num) _ (hAux3 l).2.2.1 hCoordNe4, hρ, by rw [hLabelBound]; exact (hAux3 l).2.2.2, hle⟩
  have GaloisAnnihilatorHeightBound : ∀ w, placeNorm w (t * X.z.val (logDerivPairing f₀ γ₀ (b (.inr ())))) *
      X.localVolume E Φ (fun x : Fin r ⊕ Fin c => b (.inl x)) w ≤
        archimedeanFactor2 (stageFactor w) N₁ * bound (-Λ) w ^ 1 * X.localVolume E Φ b w := by
    intro w
    obtain ⟨f, γ, haAux, -, hAux3, l, -, -, hρ, hRhoAux8, hle⟩ := LocalLogApproximationAndSeparation w
    have hsum : ∀ z, ∑ k, t * X.z.val (γ k) * admissibleRow X E Φ b w ⟨f k, (hAux3 k).1⟩ z =
        t * X.z.val (logDerivPairing f₀ γ₀ (b z)) := by
      intro z
      rw [← haAux z, logDerivPairing, val_sum7 X.z _ _ fun k _ => X.z.A.mul_mem (hAux3 k).2.2 (hq z _ (hAux3 k).1),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [admissibleRow_apply X (hAux3 k).1 (hAux3 k).2.1,
        mem_and_val_mul X.z (hAux3 k).2.2 (hq z _ (hAux3 k).1)]
      ring
    have h := scaled_single_column_volume_bound (stageFactor w) N₁
      (fun A c' l' => forms2 Φ (Fin r ⊕ Fin c) Unit (Fin n) ℚ (stageFactor w) A c' l')
      (admissibleRow X E Φ b w) (fun k => t * X.z.val (γ k)) (fun k => ⟨f k, (hAux3 k).1⟩) _ _
      (transformedGrowthSum.1 w).1 hρ hle hRhoAux8 (fun a => (hsum (.inl a)).trans (by rw [hKernelEq a, val_zero2, mul_zero]))
    rw [hsum (.inr ())] at h
    have e₁ : X.localVolume E Φ (fun x : Fin r ⊕ Fin c => b (.inl x)) w =
        determinantValue (stageFactor w) (fun α => admissibleRow X E Φ b w α ∘ Sum.inl) :=
      localVolume_comp_eq_volume X E Φ b Sum.inl w
    rw [pow_one, ← hLabelBound, e₁]
    exact h
  have hValuationDet : ∀ w, placeNorm w (t ^ c * (M.map X.z.val).det) *
      X.localVolume E Φ (fun a : Fin r => b (.inl (.inl a))) w ^ 2 ≤
        archimedeanFactor2 (stageFactor w) N₂ * bound (-Λ) w ^ c *
          X.localVolume E Φ (fun x : Fin r ⊕ Fin c => b (.inl x)) w ^ 2 := by
    intro w
    obtain ⟨f, γ, haAux, hwAux7, hAux3, l, hCoordNe4, hEvalEq, hρ, hRhoAux8, hle⟩ := LocalLogApproximationAndSeparation w
    have hRhoPos2 : 0 < stageFactor w (t * X.z.val (γ l)) := (stageFactor w).pos hρ
    set R := admissibleRow X E Φ (fun x : Fin r ⊕ Fin c => b (.inl x)) w with hRDef
    have hRatioMem2 : ∀ k, γ k / γ l ∈ X.z.A ∧ X.z.val (γ k / γ l) = X.z.val (γ k) / X.z.val (γ l) :=
      fun k => div_mem_and_val_div5 X.z X.isLocal (hAux3 k).2.2 (hAux3 l).2.2 hEvalEq
    have hOnePlusRatio : ∀ k, 1 + γ k / γ l ∈ X.z.A ∧ X.z.val (1 + γ k / γ l) = 1 + X.z.val (γ k / γ l) :=
      fun k => ⟨X.z.A.add_mem X.z.A.one_mem (hRatioMem2 k).1,
        by rw [mem_and_val_add X.z X.z.A.one_mem (hRatioMem2 k).1, val_one2]⟩
    have hcBound3 : ∀ k, ¬ X.admissibleTermAssignment E w (γ k / γ l) → (∃ q, w = some q) ∧ 1 + γ k / γ l ∈ Φ ∧
        X.admissibleTermAssignment E w (1 + γ k / γ l) ∧ 1 + γ k / γ l ≠ 0 := by
      intro k hna
      simp only [GaussianRayAgreement.admissibleTermAssignment, not_forall] at hna
      obtain ⟨q, hwq, -, hne1⟩ := hna
      subst hwq
      have e : t * X.z.val (γ k) = t * X.z.val (γ l) * X.z.val (γ k / γ l) := by
        rw [(hRatioMem2 k).2]; field_simp
      have hg1 : stageFactor (some q) (X.z.val (γ k / γ l)) ≤ 1 := by
        have h := hle k
        rw [e, map_mul] at h
        exact (mul_le_iff_le_one_right hRhoPos2).1 h
      have hlt : stageFactor (some q) (X.z.val (γ k / γ l)) < 1 :=
        lt_of_le_of_ne hg1 (by rw [hLabelBound]; exact hne1)
      have h1 : stageFactor (some q) (X.z.val (1 + γ k / γ l)) = 1 := by
        rw [(hOnePlusRatio k).2]; exact abs_one_add_eq_one_of_lt_one2 (hnon q) hlt
      have hNeZero : 1 + γ k / γ l ≠ 0 := by
        intro h0; rw [h0, val_zero2, map_zero] at h1; exact zero_ne_one h1
      refine ⟨⟨q, rfl⟩, ((hwAux7 k l).2.resolve_left hNeZero), ?_, hNeZero⟩
      intro q' hq' _
      cases hq'
      rw [← hLabelBound]; exact h1
    obtain ⟨χ, hχ⟩ : ∃ χ : Fin n → Fin 3, χ = fun k =>
        if γ k / γ l = 0 then 0 else if X.admissibleTermAssignment E w (γ k / γ l) then 1 else 2 := ⟨_, rfl⟩
    have hCases : ∀ k, (χ k = 0 ∧ γ k / γ l = 0) ∨
        (χ k = 1 ∧ γ k / γ l ≠ 0 ∧ X.admissibleTermAssignment E w (γ k / γ l)) ∨
        (χ k = 2 ∧ γ k / γ l ≠ 0 ∧ ¬ X.admissibleTermAssignment E w (γ k / γ l)) := by
      intro k; subst hχ
      by_cases h0 : γ k / γ l = 0
      · exact Or.inl ⟨by simp [h0], h0⟩
      · by_cases h1 : X.admissibleTermAssignment E w (γ k / γ l)
        · exact Or.inr (Or.inl ⟨by simp [h0, h1], h0, h1⟩)
        · exact Or.inr (Or.inr ⟨by simp [h0, h1], h0, h1⟩)
    have ex := fun k => log_deriv_choice_cases f (fun k => γ k / γ l) χ k
    set e := logDerivCoefficient (fun k => γ k / γ l) χ with heDef
    set φ := logDerivArgument f (fun k => γ k / γ l) χ with hPhiEq4
    have h0 : ∀ k, χ k = 0 → γ k / γ l = 0 := fun k h => by
      rcases hCases k with ⟨_, hg⟩ | ⟨h', -⟩ | ⟨h', -⟩
      · exact hg
      · exact absurd (h.symm.trans h') (by decide)
      · exact absurd (h.symm.trans h') (by decide)
    have h1 : ∀ k, χ k = 1 → γ k / γ l ≠ 0 := fun k h => by
      rcases hCases k with ⟨h', -⟩ | ⟨_, hg, -⟩ | ⟨h', -⟩
      · exact absurd (h.symm.trans h') (by decide)
      · exact hg
      · exact absurd (h.symm.trans h') (by decide)
    have h2 : ∀ k, χ k ≠ 0 → χ k ≠ 1 → 1 + γ k / γ l ≠ 0 := fun k c0 c1 => by
      rcases hCases k with ⟨h', -⟩ | ⟨h', -⟩ | ⟨_, -, hna⟩
      · exact absurd h' c0
      · exact absurd h' c1
      · exact (hcBound3 k hna).2.2.2
    have hφ' : ∀ k, φ k ∈ Φ ∧ X.admissibleTermAssignment E w (φ k) := by
      intro k
      rcases hCases k with ⟨h, -⟩ | ⟨h, hg, ha⟩ | ⟨h, -, hna⟩
      · rw [((ex k).1 h).2]; exact ⟨(hAux3 k).1, (hAux3 k).2.1⟩
      · rw [((ex k).2.1 h).2]; exact ⟨(hwAux7 k l).1.resolve_left hg, ha⟩
      · rw [((ex k).2.2 h).2]; exact ⟨(hcBound3 k hna).2.1, (hcBound3 k hna).2.2.1⟩
    have heAux3 : ∀ k, e k ∈ X.z.A := by
      intro k
      rcases hCases k with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · rw [((ex k).1 h).1]; exact X.z.A.zero_mem
      · rw [((ex k).2.1 h).1]; exact (hRatioMem2 k).1
      · rw [((ex k).2.2 h).1]; exact (hOnePlusRatio k).1
    have hAbsLe : ∀ k, γ l * e k ∈ X.z.A := fun k => X.z.A.mul_mem (hAux3 l).2.2 (heAux3 k)
    have hUpperBound3 : ∀ k, stageFactor w (t * X.z.val (γ l * e k)) ≤ stageFactor w (t * X.z.val (γ l)) := by
      intro k
      rcases hCases k with ⟨h, -⟩ | ⟨h, -, -⟩ | ⟨h, -, hna⟩
      · rw [((ex k).1 h).1, mul_zero, val_zero2, mul_zero, map_zero]; exact hRhoPos2.le
      · rw [((ex k).2.1 h).1, mul_div_cancel₀ _ hCoordNe4]; exact hle k
      · obtain ⟨⟨q, hq'⟩, -⟩ := hcBound3 k hna
        rw [((ex k).2.2 h).1, mul_add, mul_one, mul_div_cancel₀ _ hCoordNe4,
          mem_and_val_add X.z (hAux3 l).2.2 (hAux3 k).2.2, mul_add]
        subst hq'
        exact ((hnon q) _ _).trans (max_le le_rfl (hle k))
    have he : ∀ k (D : Derivation ℚ X.K X.K), D (γ k / γ l) = e k * (D (φ k) / φ k) := fun k D =>
      deriv_eq_coeff_mul_log_deriv f (fun k => γ k / γ l) χ k (h0 k) (h1 k) (h2 k) D
    have hmem : ∀ x y : Fin r ⊕ Fin c,
        ⁅b (.inl x), b (.inl y)⁆ ∈ Submodule.span X.K (Set.range b) := fun x y =>
      hinv _ (Submodule.subset_span ⟨_, rfl⟩) _ (Submodule.subset_span ⟨_, rfl⟩)
    have hVanishLeft : ∀ x, logDerivPairing f γ (b (.inl x)) = 0 := fun x => (haAux _).trans (hKernelEq x)
    have hTenBound : ∀ k x, R ⟨f k, (hAux3 k).1⟩ x = X.z.val (b (.inl x) (f k) / f k) := fun k x =>
      admissibleRow_apply X (hAux3 k).1 (hAux3 k).2.1 x
    have hEval14 : ∀ k x, R ⟨φ k, (hφ' k).1⟩ x = X.z.val (b (.inl x) (φ k) / φ k) := fun k x =>
      admissibleRow_apply X (hφ' k).1 (hφ' k).2 x
    have hB : ∀ x y : Fin r ⊕ Fin c,
        ∑ k, (t * X.z.val (γ l * e k) * R ⟨f k, (hAux3 k).1⟩ x * R ⟨φ k, (hφ' k).1⟩ y -
          t * X.z.val (γ l * e k) * R ⟨φ k, (hφ' k).1⟩ x * R ⟨f k, (hAux3 k).1⟩ y) =
        t * X.z.val (logDerivPairing f₀ γ₀ ⁅b (.inl x), b (.inl y)⁆) := by
      intro x y
      rw [← log_deriv_pairing_eq_on_span haAux (hmem x y),
        log_deriv_pairing_lie_bracket bracket f γ e φ hCoordNe4 he _ _ (hVanishLeft x) (hVanishLeft y),
        val_sum_mul_sub X.z _ _ _ _ _ hAbsLe (fun k => hq _ _ (hAux3 k).1) (fun k => hq _ _ (hφ' k).1)
          (fun k => hq _ _ (hφ' k).1) (fun k => hq _ _ (hAux3 k).1), Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hTenBound, hTenBound, hEval14, hEval14]
      ring
    have h := scaled_alternating_det_volume_bound (stageFactor w) N₂
      (fun A c' l' r' => exists_stage_bound Φ (Fin r) (Fin c) (Fin n ⊕ Fin n) ℚ (stageFactor w) A c' l' r')
      R (fun k => t * X.z.val (γ l * e k)) (fun k => ⟨f k, (hAux3 k).1⟩) (fun k => ⟨φ k, (hφ' k).1⟩)
      _ _ (V₁.1 w).1 hρ hUpperBound3 hRhoAux8
      (fun a x => ⟨(hB (.inl a) x).trans (by rw [hMemRadical a x, val_zero2, mul_zero]),
        (hB x (.inl a)).trans
          (by rw [← lie_skew, log_deriv_pairing_neg, hMemRadical a x, neg_zero, val_zero2, mul_zero])⟩)
    have hMapEq2 : (Matrix.of fun a a' : Fin c =>
        ∑ k, (t * X.z.val (γ l * e k) * R ⟨f k, (hAux3 k).1⟩ (.inr a) * R ⟨φ k, (hφ' k).1⟩ (.inr a') -
          t * X.z.val (γ l * e k) * R ⟨φ k, (hφ' k).1⟩ (.inr a) * R ⟨f k, (hAux3 k).1⟩ (.inr a'))) =
        t • M.map X.z.val := by
      ext a a'
      rw [Matrix.of_apply, hB (.inr a) (.inr a')]
      rfl
    rw [hMapEq2, Matrix.det_smul, Fintype.card_fin] at h
    have e₀ : X.localVolume E Φ (fun a : Fin r => b (.inl (.inl a))) w =
        determinantValue (stageFactor w) (fun α => R α ∘ Sum.inl) :=
      localVolume_comp_eq_volume X E Φ (fun x => b (.inl x)) Sum.inl w
    rw [← hLabelBound, e₀]
    exact h
  have lin := productFormula (fun w => X.localVolume E Φ (fun x : Fin r ⊕ Fin c => b (.inl x)) w)
    (fun w => X.localVolume E Φ b w) (-Λ) N₁ 1 _ hy₁ V₁.2.1 transformedGrowthSum.2.1
    fun w => ⟨(V₁.1 w).1, (transformedGrowthSum.1 w).1, GaloisAnnihilatorHeightBound w⟩
  have exists_biadditive_polarization := productFormula (fun w => X.localVolume E Φ (fun a : Fin r => b (.inl (.inl a))) w ^ 2)
    (fun w => X.localVolume E Φ (fun x : Fin r ⊕ Fin c => b (.inl x)) w ^ 2) (-Λ) N₂ c _ hy₂
    (V₀.2.1.subset fun w hw =>
      right_ne_zero_of_mul (by rwa [Function.mem_support, Real.log_pow] at hw))
    (V₁.2.1.subset fun w hw =>
      right_ne_zero_of_mul (by rwa [Function.mem_support, Real.log_pow] at hw))
    fun w => ⟨pow_pos (V₀.1 w).1 2, pow_pos (V₁.1 w).1 2, hValuationDet w⟩
  simp only [Real.log_pow] at exists_biadditive_polarization
  rw [← mul_finsum, ← mul_finsum] at exists_biadditive_polarization
  have h4 : 4 * g ≤ G^[2] g := by
    have h1 : g + g ≤ G^[1] g := hG.val_add_le (i := 0) le_rfl le_rfl
    have h2 : g + g + (g + g) ≤ G^[2] g := hG.val_add_le (i := 1) h1 h1
    omega
  have hPhiCont : Fintype.card Φ ≤ g := by rw [Fintype.card_coe]; exact hΦ.1.1
  have hN : 2 * N₁ + N₂ ≤ G' g := by
    have a₁ : G (Fintype.card Φ + Fintype.card (Fin r ⊕ Fin c) + Fintype.card Unit +
        Fintype.card (Fin n)) ≤ G^[3] g := hG.growth_le_step (i := 2)
      (by simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]; omega)
    have a₂ : G (Fintype.card Φ + Fintype.card (Fin r) + Fintype.card (Fin c) +
        Fintype.card (Fin n ⊕ Fin n)) ≤ G^[3] g := hG.growth_le_step (i := 2)
      (by simp only [Fintype.card_sum, Fintype.card_fin]; omega)
    have s₁ := hG.val_add_le a₁ a₁
    have s₂ := hG.val_add_le (i := 4) s₁ (hG.up a₂ (by norm_num))
    have := hGG'.le s₂ (by norm_num)
    rw [hN₁, hN₂]
    exact_mod_cast (show 2 * _ + _ ≤ G' g by omega)
  unfold GaussianRayAgreement.volume3
  push_cast at lin exists_biadditive_polarization
  linarith

end ArithmeticCore.V.Main7.stages2
