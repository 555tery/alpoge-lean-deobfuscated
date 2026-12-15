/- Reading edition
Controls iterated dual derivations using logarithmic Jacobians and derives a local
derivative inequality from estimates for selected field elements.
-/

module
public import P.Vojta.P.PreliminaryHeightHypothesisStatements
public import P.Vojta.L.LocalBoundsForLogDualDerivatives
public import P.Vojta.G.GrowthIterationAndJumpClosure
public import P.Arithmetic.L.LocalPointEvaluationArithmetic

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Main7.Main9
open StatementData Module ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.Field ArithmeticCore.V.AbcCriteria ArithmeticCore.V.Main7 ArithmeticCore.V.Main7.stages2
open ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm
open ArithmeticCore.V.AbcCriteria.stages2 (stageFactor ProductFormulaProperties)
open ArithmeticCore.V.AbcCriteria.Main9 (generated_app)
open ArithmeticCore.V.AbcCriteria.Main9.parametrizationPoles (logJacobianMatrix2 dualValuation dual_apply_pair log_dual_apply_mul_det iterated_derivative_quadratic_bound abs_one_add_eq_one_of_lt_one)

variable {G : ℕ → ℕ}

private theorem alg_of_size_mono2 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {a b : ℕ} (hab : a ≤ b)
    (h : AlgOfSize2 a y x) : AlgOfSize2 b y x := by
  obtain ⟨H, hH, ⟨h1, h2⟩, h3⟩ := h
  exact ⟨H, hH, ⟨h1.trans hab, h2.trans (Nat.pow_le_pow_right (by norm_num) hab)⟩, h3⟩

private theorem ht_rat_nonneg2 (x : ℚ) : 0 ≤ ht x := by
  unfold ht; positivity

private theorem size_mono18 {X : GaussianRayAgreement} {g n : ℕ} (hgn : g ≤ n) (hX : X.Size2 g) : X.Size2 n :=
  ⟨hX.indep, hX.base, hX.top, hX.card_le.trans hgn,
    ⟨fun j => alg_of_size_mono2 hgn (hX.size.1 j), fun l => alg_of_size_mono2 hgn (hX.size.2.1 l),
      fun i => alg_of_size_mono2 hgn (hX.size.2.2 i)⟩⟩

private theorem bounded_independent_derivations_mono {X : GaussianRayAgreement} {g n r : ℕ} {v : Fin r → Derivation ℚ X.K X.K} (hgn : g ≤ n)
    (hWitness : X.IndependentVerticalDerivations g v) : X.IndependentVerticalDerivations n v :=
  ⟨hWitness.1, hWitness.2.1, fun a i => alg_of_size_mono2 hgn (hWitness.2.2 a i)⟩

private theorem admissible_mono3 {X : GaussianRayAgreement} {g n e e' : ℕ} {J : ℝ} (hgn : g ≤ n) (he : e' ≤ e)
    (hX : X.Admissible4 g e J) : X.Admissible4 n e' J := by
  obtain ⟨hS, hT, hSl, hRepr2⟩ := hX
  have hIndexJ : 0 ≤ J := le_trans (Nat.cast_nonneg _) hSl.1
  have hGLeN : (g : ℝ) ≤ n := Nat.cast_le.2 hgn
  have heBound2 : (e' : ℝ) ≤ e := Nat.cast_le.2 he
  refine ⟨size_mono18 hgn hS, ⟨fun l => (hT.1 l).trans (mul_le_mul_of_nonneg_right hGLeN hIndexJ),
    fun i => (hT.2 i).trans (mul_le_mul_of_nonneg_right hGLeN hIndexJ)⟩,
    ⟨heBound2.trans hSl.1, fun k => le_trans (mul_le_mul_of_nonneg_right heBound2 (ht_rat_nonneg2 _)) (hSl.2 k)⟩,
    fun f hf => hRepr2 f (alg_of_size_mono2 he hf)⟩

private def independentParameterFieldOfSize2 (X : GaussianRayAgreement) {g : ℕ} (hX : X.Size2 g) : IndependentParameterField :=
  { K := X.K, τ := Fin X.m ⊕ Fin X.s, y := X.y, indep := hX.indep }

private theorem alg_of_size_log_derivative3 (hS : Size2.BoxEstimates G) (hD : BoundedDerivationFacts G) {X : GaussianRayAgreement} {g n r : ℕ}
    {v : Fin r → Derivation ℚ X.K X.K} (hX : X.Size2 g) (hWitness : X.IndependentVerticalDerivations g v) (hgn : g ≤ n) {h : X.K}
    (hh : AlgOfSize2 n X.y h) (a : Fin r) : AlgOfSize2 (G^[2] n) X.y (v a h / h) := by
  have hSizeMono4 := size_mono18 hgn hX
  have h1 : AlgOfSize2 (G n) X.y (v a h) := (hD X n (Fin r) v hSizeMono4 (bounded_independent_derivations_mono hgn hWitness)).2.1 a h hh
  have h2 : AlgOfSize2 (G n) X.y h⁻¹ := (hS.1 (independentParameterFieldOfSize2 X hSizeMono4) n h h hh hh).2.2.2.1
  rw [div_eq_mul_inv]
  exact (hS.1 (independentParameterFieldOfSize2 X hSizeMono4) (G n) _ _ h1 h2).2.1

private theorem alg_of_size_log_jacobian_det (hG : Good G) (hS : Size2.BoxEstimates G) (hD : BoundedDerivationFacts G) {X : GaussianRayAgreement} {g n r : ℕ}
    {v : Fin r → Derivation ℚ X.K X.K} (hX : X.Size2 g) (hWitness : X.IndependentVerticalDerivations g v) (hgn : g ≤ n) {f : Fin r → X.K}
    (hf : ∀ k, AlgOfSize2 n X.y (f k)) : AlgOfSize2 (G^[3] n) X.y (logJacobianDet v f) := by
  have hSizeMono4 := size_mono18 hgn hX
  have hr : r ≤ X.s := by simpa using (hD X g (Fin r) v hX hWitness).1
  have hs : X.s ≤ g := by have := hX.card_le; omega
  have hR5 : Fintype.card (Fin r) ≤ G^[2] n := by
    rw [Fintype.card_fin]; exact (hr.trans hs).trans (hgn.trans (hG.le_growth_iterate 2 n))
  exact (hS.2.1 (independentParameterFieldOfSize2 X hSizeMono4) (G^[2] n) (Fin r)).2 _ hR5 fun a k => alg_of_size_log_derivative3 hS hD hX hWitness hgn (hf k) a

private theorem dual_derivation_vanishes_on_base {X : GaussianRayAgreement} {r : ℕ} {v : Fin r → Derivation ℚ X.K X.K}
    (hWitness : ∀ a, ∀ x ∈ X.κ, v a x = 0) (f : Fin r → X.K) (b : Fin r) : ∀ x ∈ X.κ, dualValuation v f b x = 0 := by
  intro x hx
  rw [dual_apply_pair]
  simp [hWitness _ x hx]

private theorem alg_of_size_dual_derivation_apply (hG : Good G) (hS : Size2.BoxEstimates G) (hD : BoundedDerivationFacts G) {X : GaussianRayAgreement} {g n r : ℕ}
    {v : Fin r → Derivation ℚ X.K X.K} (hX : X.Size2 g) (hWitness : X.IndependentVerticalDerivations g v) (hgn : g ≤ n) {f : Fin r → X.K}
    (hf : ∀ k, AlgOfSize2 n X.y (f k)) (hDetNeZero23 : logJacobianDet v f ≠ 0) (b : Fin r) {h : X.K} (hhNeZero4 : h ≠ 0)
    (hh : AlgOfSize2 n X.y h) : AlgOfSize2 (G^[5] n) X.y (dualValuation v f b h) := by
  have hSizeMono4 := size_mono18 hgn hX
  have hDetUpdate2 : dualValuation v f b h * logJacobianDet v f = h * logJacobianDet v (Function.update f b h) := log_dual_apply_mul_det v f hDetNeZero23 b hhNeZero4
  have heq : dualValuation v f b h = h * logJacobianDet v (Function.update f b h) * (logJacobianDet v f)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ hDetNeZero23]; exact hDetUpdate2
  have h1 := alg_of_size_log_jacobian_det hG hS hD hX hWitness hgn (f := Function.update f b h) (fun k => by
    by_cases hk : k = b
    · subst hk; simpa using hh
    · simpa [Function.update_apply, hk] using hf k)
  have h2 := alg_of_size_log_jacobian_det hG hS hD hX hWitness hgn hf
  have h3 : AlgOfSize2 (G^[3] n) X.y h := alg_of_size_mono2 (hG.le_growth_iterate 3 n) hh
  have h4 : AlgOfSize2 (G^[4] n) X.y (h * logJacobianDet v (Function.update f b h)) :=
    (hS.1 (independentParameterFieldOfSize2 X hSizeMono4) _ _ _ h3 h1).2.1
  have h5 : AlgOfSize2 (G^[4] n) X.y (logJacobianDet v f)⁻¹ := (hS.1 (independentParameterFieldOfSize2 X hSizeMono4) _ _ _ h2 h2).2.2.2.1
  rw [heq]
  exact (hS.1 (independentParameterFieldOfSize2 X hSizeMono4) _ _ _ h4 h5).2.1

private theorem alg_of_size_iterated_dual_derivation (hG : Good G) (hS : Size2.BoxEstimates G) (hD : BoundedDerivationFacts G) (hW : IteratedDerivationSizeBound G)
    {X : GaussianRayAgreement} {g r : ℕ} {v : Fin r → Derivation ℚ X.K X.K} (hX : X.Size2 g) (hWitness : X.IndependentVerticalDerivations g v)
    (hT : ∀ i, X.T i ≠ 0) {f : Fin r → X.K} (hf : ∀ k, AlgOfSize2 g X.y (f k)) (hDetNeZero23 : logJacobianDet v f ≠ 0) {j : ℕ}
    (hj : j ≤ g) (a : Fin j → Fin r) {x : X.K} (hx : AlgOfSize2 g X.y x) :
    AlgOfSize2 (G^[6] g) X.y (generated_app (dualValuation v f ∘ a) x) := by
  have h5 : g ≤ G^[5] g := hG.le_growth_iterate 5 g
  exact hW X (G^[5] g) j (dualValuation v f ∘ a) x (size_mono18 h5 hX) (hj.trans h5)
    (fun l => ⟨dual_derivation_vanishes_on_base hWitness.1 f (a l),
      fun i => alg_of_size_dual_derivation_apply hG hS hD hX hWitness le_rfl hf hDetNeZero23 (a l) (hT i) (hX.size.2.2 i)⟩)
    (alg_of_size_mono2 h5 hx)

private theorem place_norm_mul6 (slot_optional_label_card_le : ProductFormulaProperties) (w : Option Nat.Primes) (x y : ℚ) :
    placeNorm w (x * y) = placeNorm w x * placeNorm w y := by
  rw [← slot_optional_label_card_le.1, map_mul, slot_optional_label_card_le.1, slot_optional_label_card_le.1]

private theorem place_norm_nonneg (slot_optional_label_card_le : ProductFormulaProperties) (w : Option Nat.Primes) (x : ℚ) : 0 ≤ placeNorm w x := by
  rw [← slot_optional_label_card_le.1]; exact (stageFactor w).nonneg x

private theorem place_derivative_le_max_sq (X : GaussianRayAgreement) (slot_optional_label_card_le : ProductFormulaProperties) (E : Finset Nat.Primes) (w : Option Nat.Primes)
    (Φ' : Finset X.K) (D : Derivation ℚ X.K X.K) (V V' : ℝ) (hV' : 0 ≤ V')
    (hAssignLe : ∀ h ∈ Φ', X.admissibleTermAssignment E w h → placeNorm w (X.z.val (D h)) * V ≤ placeNorm w (X.z.val h) * V')
    (y : X.K) (hmem : y ≠ 0 → y ∈ Φ' ∧ (1 + y ≠ 0 → 1 + y ∈ Φ') ∧ (1 + y⁻¹ ≠ 0 → 1 + y⁻¹ ∈ Φ'))
    (hyA : y ∈ X.z.A) (hDA : y ≠ 0 → D (1 + y⁻¹) ∈ X.z.A) :
    placeNorm w (X.z.val (D y)) * V ≤ max 1 (placeNorm w (X.z.val y)) ^ 2 * V' := by
  have hab : ∀ x, placeNorm w x = stageFactor w x := fun x => (slot_optional_label_card_le.1 w x).symm
  simp only [hab] at hAssignLe ⊢
  obtain ⟨t, htv⟩ : ∃ t, X.z.val y = t := ⟨_, rfl⟩
  rw [htv]
  have hM : 1 ≤ max 1 (stageFactor w t) := le_max_left _ _
  have htBound : stageFactor w t ≤ max 1 (stageFactor w t) := le_max_right _ _
  have hM2 : max 1 (stageFactor w t) ≤ max 1 (stageFactor w t) ^ 2 := by nlinarith
  by_cases hy : y = 0
  · rw [hy, map_zero, HeightBoundAssembly.val_zero2, map_zero, zero_mul]
    exact mul_nonneg (by positivity) hV'
  obtain ⟨hyΦ, hOneAddMem, h2Φ⟩ := hmem hy
  have hValOne3 : X.z.val (1 + y) = 1 + t := by
    rw [HeightBoundAssembly.mem_and_val_add X.z X.z.A.one_mem hyA, HeightBoundAssembly.val_one2, htv]
  have hNegOne3 : y = -1 → t = -1 := fun h => by
    rw [← htv, h, HeightBoundAssembly.val_neg2 X.z X.z.A.one_mem, HeightBoundAssembly.val_one2]
  by_cases hw : ∃ q, w = some q ∧ q ∉ E
  · obtain ⟨q, rfl, hq⟩ := hw
    have hna := slot_optional_label_card_le.2.1 q
    have hAdmissibleOfOne : ∀ h, stageFactor (some q) (X.z.val h) = 1 → X.admissibleTermAssignment E (some q) h := by
      intro h h1 q' hq' _
      cases hq'
      rw [← slot_optional_label_card_le.1]; exact h1
    rcases lt_trichotomy (stageFactor (some q) t) 1 with hlt | heq | hgt
    · have hne1 : 1 + y ≠ 0 := by
        intro h
        have h' := hNegOne3 (by linear_combination h)
        rw [h', AbsoluteValue.map_neg, map_one] at hlt
        exact lt_irrefl _ hlt
      have hg : stageFactor (some q) (X.z.val (1 + y)) = 1 := by
        rw [hValOne3]; exact abs_one_add_eq_one_of_lt_one hna hlt
      have hk := hAssignLe (1 + y) (hOneAddMem hne1) (hAdmissibleOfOne _ hg)
      have hD : D (1 + y) = D y := by rw [map_add, Derivation.map_one_eq_zero, zero_add]
      rw [hD, hg, one_mul] at hk
      calc _ ≤ V' := hk
        _ ≤ _ := le_mul_of_one_le_left hV' (one_le_pow₀ hM)
    · have hk := hAssignLe y hyΦ (hAdmissibleOfOne _ (by rw [htv]; exact heq))
      rw [htv, heq, one_mul] at hk
      calc _ ≤ V' := hk
        _ ≤ _ := le_mul_of_one_le_left hV' (one_le_pow₀ hM)
    · have hPos12 : X.z.val y ≠ 0 := by
        intro h; rw [htv] at h; rw [h, map_zero] at hgt; linarith
      obtain ⟨hiAux, hiv⟩ := HeightBoundAssembly.val_inv_properties X.z X.isLocal hyA hPos12
      have hne1 : 1 + y⁻¹ ≠ 0 := by
        intro h
        have hy' : y = -1 := by
          have : y⁻¹ = -1 := by linear_combination h
          rw [← inv_inv y, this, inv_neg, inv_one]
        rw [hNegOne3 hy', AbsoluteValue.map_neg, map_one] at hgt
        exact lt_irrefl _ hgt
      have hinv : stageFactor (some q) t⁻¹ < 1 := by
        rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hgt
      have hVal6 : X.z.val (1 + y⁻¹) = 1 + t⁻¹ := by
        rw [HeightBoundAssembly.mem_and_val_add X.z X.z.A.one_mem hiAux, HeightBoundAssembly.val_one2, hiv, htv]
      have hg : stageFactor (some q) (X.z.val (1 + y⁻¹)) = 1 := by
        rw [hVal6]; exact abs_one_add_eq_one_of_lt_one hna hinv
      have hk := hAssignLe (1 + y⁻¹) (h2Φ hne1) (hAdmissibleOfOne _ hg)
      rw [hg, one_mul] at hk
      have hK : D y = -y ^ 2 * D (1 + y⁻¹) := by
        rw [map_add, Derivation.map_one_eq_zero, zero_add, Derivation.leibniz_inv, smul_eq_mul]
        field_simp
      have hy2 : y ^ 2 ∈ X.z.A := X.z.A.pow_mem hyA 2
      have hVControl : X.z.val (D y) = -t ^ 2 * X.z.val (D (1 + y⁻¹)) := by
        rw [hK, HeightBoundAssembly.mem_and_val_mul X.z (X.z.A.neg_mem hy2) (hDA hy), HeightBoundAssembly.val_neg2 X.z hy2,
          HeightBoundAssembly.val_pow2 X.z hyA, htv]
      rw [hVControl, map_mul, AbsoluteValue.map_neg, map_pow, max_eq_right hgt.le, mul_assoc]
      exact mul_le_mul_of_nonneg_left hk (by positivity)
  · have hk := hAssignLe y hyΦ (fun q hq hqAux6 => absurd ⟨q, hq, hqAux6⟩ hw)
    rw [htv] at hk
    calc _ ≤ stageFactor w t * V' := hk
      _ ≤ _ := mul_le_mul_of_nonneg_right (htBound.trans hM2) hV'

theorem local_estimates_of_dual_derivations : LocalDerivativeVolumeStep := by
  intro slot_optional_label_card_le _ G G' hL hS _ hD hEnergyAux hW X E Φ S r m g v J hR hΦ hWitness hFinite5 hm
  classical
  have hG := hL.1
  have hX := hR.1
  have hT0 : ∀ i, X.T i ≠ 0 := fun i => hΦ.2.1 _ (hΦ.2.2 i).1
  have hΦs : ∀ h ∈ Φ, AlgOfSize2 g X.y h := hΦ.1.2
  have CanMatch : ∀ i j, G^[i] (G^[j] g) = G^[i + j] g := fun i j => (Function.iterate_add_apply G i j g).symm
  have hAn : ∀ (k : ℕ) (x : X.K), AlgOfSize2 (G^[k] g) X.y x → k ≤ 99 → x ∈ X.z.A :=
    fun k x hx hk => hR.2.2.2 x (alg_of_size_mono2 (hL.le le_rfl hk) hx)
  have hr : r ≤ g := by
    have h1 : r ≤ X.s := by simpa using (hD X g (Fin r) v hX hWitness).1
    have := hX.card_le; omega
  let P : Finset (Fin r → X.K) := (Fintype.piFinset fun _ => Φ).filter fun f => logJacobianDet v f ≠ 0
  let Y : Finset X.K := P.biUnion fun f => (Finset.range m).biUnion fun j =>
    (Finset.univ : Finset (Fin j → Fin r)).biUnion fun a => S.image fun x => generated_app (dualValuation v f ∘ a) x
  let Φ' : Finset X.K := Φ ∪ (Y.biUnion fun y => {y, 1 + y, y⁻¹, 1 + y⁻¹}).filter (· ≠ 0)
  have hsub : Φ ⊆ Φ' := Finset.subset_union_left
  have hP : ∀ f ∈ P, (∀ k, f k ∈ Φ) ∧ logJacobianDet v f ≠ 0 := fun f hf => by
    rw [Finset.mem_filter, Fintype.mem_piFinset] at hf; exact hf
  have hNeZero24 : ∀ h ∈ Φ', h ≠ 0 := by
    intro h hh
    rcases Finset.mem_union.1 hh with h1 | h1
    · exact hΦ.2.1 h h1
    · exact (Finset.mem_filter.1 h1).2
  have hUnitMem2 : ∀ y ∈ Y, y ≠ 0 → y ∈ Φ' ∧ (1 + y ≠ 0 → 1 + y ∈ Φ') ∧ (1 + y⁻¹ ≠ 0 → 1 + y⁻¹ ∈ Φ') := by
    intro y hy hy0
    refine ⟨?_, fun h => ?_, fun h => ?_⟩ <;>
      exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨y, hy, by simp⟩, by assumption⟩)
  have hDerivMem3 : ∀ f ∈ P, ∀ j < m, ∀ (a : Fin j → Fin r), ∀ x ∈ S, generated_app (dualValuation v f ∘ a) x ∈ Y :=
    fun f hf j hj a x hx => Finset.mem_biUnion.2 ⟨f, hf, Finset.mem_biUnion.2 ⟨j, Finset.mem_range.2 hj,
      Finset.mem_biUnion.2 ⟨a, Finset.mem_univ _, Finset.mem_image.2 ⟨x, hx, rfl⟩⟩⟩⟩
  have hAlgOfSizePull : ∀ y ∈ Y, AlgOfSize2 (G^[6] g) X.y y := by
    intro y hy
    simp only [Y, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range, Finset.mem_univ, true_and] at hy
    obtain ⟨f, hf, j, hj, a, x, hx, rfl⟩ := hy
    exact alg_of_size_iterated_dual_derivation hG hS hD hW hX hWitness hT0 (fun k => hΦs _ ((hP f hf).1 k)) (hP f hf).2 (by omega) a
      (hFinite5.2 x hx)
  have hHouseAll : ∀ h ∈ Φ', AlgOfSize2 (G^[8] g) X.y h := by
    intro h hh
    rcases Finset.mem_union.1 hh with h1 | h1
    · exact alg_of_size_mono2 (hG.le_growth_iterate 8 g) (hΦs h h1)
    · obtain ⟨h2, -⟩ := Finset.mem_filter.1 h1
      obtain ⟨y, hy, h3⟩ := Finset.mem_biUnion.1 h2
      have hFrame8 := hAlgOfSizePull y hy
      have StabilizerFiniteness := hS.1 (independentParameterFieldOfSize2 X hX) (G^[6] g) y y hFrame8 hFrame8
      have s1 : AlgOfSize2 (G^[7] g) X.y 1 := by
        have h1 : ((1 : ℤ) : X.K) = 1 := Int.cast_one
        rw [← h1]
        exact StabilizerFiniteness.2.2.2.2.2 1 (by simpa using Nat.one_le_two_pow)
      have hHouseInv : AlgOfSize2 (G^[7] g) X.y y⁻¹ := StabilizerFiniteness.2.2.2.1
      have inv_seven_mem_valuation_subring : AlgOfSize2 (G^[7] g) X.y y := alg_of_size_mono2 (hG.iterate_growth_le_tower (by norm_num) le_rfl) hFrame8
      simp only [Finset.mem_insert, Finset.mem_singleton] at h3
      rcases h3 with rfl | rfl | rfl | rfl
      · exact alg_of_size_mono2 (hG.iterate_growth_le_tower (by norm_num) le_rfl) hFrame8
      · exact (hS.1 (independentParameterFieldOfSize2 X hX) _ _ _ s1 inv_seven_mem_valuation_subring).1
      · exact alg_of_size_mono2 (hG.iterate_growth_le_tower (by norm_num) le_rfl) hHouseInv
      · exact (hS.1 (independentParameterFieldOfSize2 X hX) _ _ _ s1 hHouseInv).1
  have hinner : ∀ f : Fin r → X.K, ((Finset.range m).biUnion fun j =>
      (Finset.univ : Finset (Fin j → Fin r)).biUnion fun a => S.image fun x => generated_app (dualValuation v f ∘ a) x).card ≤
      m * ((r + 1) ^ m * S.card) := by
    intro f
    refine Finset.card_biUnion_le.trans ?_
    calc _ ≤ ∑ j ∈ Finset.range m, (r + 1) ^ m * S.card := Finset.sum_le_sum fun j hj => by
          refine Finset.card_biUnion_le.trans ?_
          calc _ ≤ ∑ a : Fin j → Fin r, S.card := Finset.sum_le_sum fun a _ => Finset.card_image_le
            _ = r ^ j * S.card := by simp
            _ ≤ (r + 1) ^ m * S.card := Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left (Nat.le_succ r) j).trans
                (Nat.pow_le_pow_right (Nat.succ_pos r) (Finset.mem_range.1 hj).le))
      _ = m * ((r + 1) ^ m * S.card) := by simp
  have hPCard : P.card ≤ Φ.card ^ r := (Finset.card_filter_le _ _).trans (by simp [Fintype.card_piFinset])
  have hYCard : Y.card ≤ Φ.card ^ r * (m * ((r + 1) ^ m * S.card)) := by
    refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun f _ => hinner f).trans ?_)
    rw [Finset.sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ hPCard
  have hcard : Φ'.card ≤ G^[8] g := by
    have h1 : Φ'.card ≤ Φ.card + 4 * Y.card := by
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
      refine (Finset.card_filter_le _ _).trans (Finset.card_biUnion_le.trans ?_)
      calc _ ≤ ∑ y ∈ Y, 4 := Finset.sum_le_sum fun y _ => Finset.card_le_four
        _ = 4 * Y.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hN : (g + 2) ^ (g + 2) ≤ G^[1] g := hG.2 g
    have hPhiCont : Φ.card ≤ g := hΦ.1.1
    have hSc : S.card ≤ g := hFinite5.1
    have a1 : Φ.card ^ r ≤ G^[1] g := le_trans (le_trans (Nat.pow_le_pow_left (by omega) r)
      (Nat.pow_le_pow_right (by omega) (by omega))) hN
    have a2 : (r + 1) ^ m ≤ G^[1] g := le_trans (le_trans (Nat.pow_le_pow_left (by omega) m)
      (Nat.pow_le_pow_right (by omega) (by omega))) hN
    have a3 : S.card ≤ G^[1] g := hSc.trans (hG.le_growth_iterate 1 g)
    have hMulLeftLe : (r + 1) ^ m * S.card ≤ G^[2] g := hG.val_prod_le_add a2 a3
    have hMulRightLe : m * ((r + 1) ^ m * S.card) ≤ G^[3] g := hG.val_prod_le_add (hm.trans (hG.le_growth_iterate 2 g)) hMulLeftLe
    have hGrowth10 : Φ.card ^ r * (m * ((r + 1) ^ m * S.card)) ≤ G^[4] g := hG.val_prod_le_add (hG.up a1 (by norm_num)) hMulRightLe
    have a7 : 4 * Y.card ≤ G^[5] g :=
      hG.val_prod_le_add ((Nat.le_add_left 4 g).trans (hG.add_le_iterate 4 g)) (hYCard.trans hGrowth10)
    have hNext2 : Φ.card + 4 * Y.card ≤ G^[6] g := hG.val_add_le (hPhiCont.trans (hG.le_growth_iterate 5 g)) a7
    exact h1.trans (hG.up hNext2 (by norm_num))
  have hComp2 : ∀ n, G^[8] g ≤ n → X.RepresentsWithOpposite n Φ' := fun n hn =>
    ⟨⟨hcard.trans hn, fun h hh => alg_of_size_mono2 hn (hHouseAll h hh)⟩, hNeZero24,
      fun i => ⟨hsub (hΦ.2.2 i).1, hsub (hΦ.2.2 i).2.1, hsub (hΦ.2.2 i).2.2⟩⟩
  have hAct : X.Admissible4 g (G g) J := admissible_mono3 le_rfl (hL.le (i := 1) le_rfl (by norm_num)) hR
  have hGoodScale : X.Admissible4 (G^[8] g) (G (G^[8] g)) J := by
    refine admissible_mono3 (hG.le_growth_iterate 8 g) ?_ hR
    have : G (G^[8] g) = G^[9] g := by rw [← Function.iterate_succ_apply' G 8 g]
    rw [this]; exact hL.le le_rfl (by norm_num)
  have volumeEqualsFieldDegree_of := (hEnergyAux X E Φ g (Fin r) v J hAct hΦ hWitness).1
  have hScaleSpec13 := (hEnergyAux X E Φ' (G^[8] g) (Fin r) v J hGoodScale (hComp2 _ le_rfl) (bounded_independent_derivations_mono (hG.le_growth_iterate 8 g) hWitness)).1
  refine ⟨Φ', hComp2 _ (hL.le le_rfl (by norm_num)), hsub, ?_⟩
  intro w
  obtain ⟨hVPos, ⟨hAtZero3, hDetNeZero23, hDetAux, hV0⟩, -⟩ := volumeEqualsFieldDegree_of w
  obtain ⟨-, -, hle'⟩ := hScaleSpec13 w
  have hMemP4 : hAtZero3 ∈ P := Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun k => (hDetNeZero23 k).1, hDetAux⟩
  have hHouseBasis : ∀ k, AlgOfSize2 (G^[8] g) X.y (hAtZero3 k) :=
    fun k => alg_of_size_mono2 (hG.le_growth_iterate 8 g) (hΦs _ (hDetNeZero23 k).1)
  have hDetNeZero4 : (logJacobianMatrix2 v hAtZero3).det ≠ 0 := hDetAux
  refine ⟨hAtZero3, (logJacobianMatrix2 v hAtZero3)⁻¹, hDetNeZero23, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hDetNeZero4), ?_⟩
  intro x hx hx1 a
  change placeNorm w (X.z.val (generated_app (dualValuation v hAtZero3 ∘ a) x)) * X.localVolume E Φ v w ^ 2 ^ m ≤
    X.localVolume E Φ' v w ^ 2 ^ m
  obtain ⟨V, hAuxEq6⟩ : ∃ V, X.localVolume E Φ v w = V := ⟨_, rfl⟩
  obtain ⟨V', hVolEq⟩ : ∃ V', X.localVolume E Φ' v w = V' := ⟨_, rfl⟩
  rw [hAuxEq6] at hVPos hV0
  rw [hAuxEq6, hVolEq]
  simp only [hVolEq] at hle'
  have hVAux5 : V ≤ V' := by
    rw [hV0]; exact hle' hAtZero3 fun k => ⟨hsub (hDetNeZero23 k).1, (hDetNeZero23 k).2⟩
  have hMemAux : ∀ b, ∀ h ∈ Φ', dualValuation v hAtZero3 b h ∈ X.z.A := by
    intro b h hh
    have hs := alg_of_size_dual_derivation_apply hG hS hD hX hWitness (hG.le_growth_iterate 8 g) hHouseBasis hDetAux b (hNeZero24 h hh) (hHouseAll h hh)
    rw [CanMatch] at hs
    exact hAn (5 + 8) _ hs (by norm_num)
  have hAssignLe : ∀ b : Fin r, ∀ h ∈ Φ', X.admissibleTermAssignment E w h →
      placeNorm w (X.z.val (dualValuation v hAtZero3 b h)) * V ≤ placeNorm w (X.z.val h) * V' := by
    intro b h hh hUpperBound10
    have hhNeZero4 := hNeZero24 h hh
    have hUpdate : ∀ k, AlgOfSize2 (G^[8] g) X.y (Function.update hAtZero3 b h k) := fun k => by
      by_cases hk : k = b
      · subst hk; simpa using hHouseAll h hh
      · simpa [Function.update_apply, hk] using hHouseBasis k
    have rho_inv_mul_rho : logJacobianDet v hAtZero3 ∈ X.z.A :=
      hAn 3 _ (alg_of_size_log_jacobian_det hG hS hD hX hWitness le_rfl fun k => hΦs _ (hDetNeZero23 k).1) (by norm_num)
    have hBound2_2 : h ∈ X.z.A := hAn 8 _ (hHouseAll h hh) (by norm_num)
    have hMul2 : logJacobianDet v (Function.update hAtZero3 b h) ∈ X.z.A := by
      have hs := alg_of_size_log_jacobian_det hG hS hD hX hWitness (hG.le_growth_iterate 8 g) hUpdate
      rw [CanMatch] at hs
      exact hAn (3 + 8) _ hs (by norm_num)
    have hDetUpdate2 : dualValuation v hAtZero3 b h * logJacobianDet v hAtZero3 = h * logJacobianDet v (Function.update hAtZero3 b h) :=
      log_dual_apply_mul_det v hAtZero3 hDetAux b hhNeZero4
    have hv' := congrArg (fun z => placeNorm w (X.z.val z)) hDetUpdate2
    simp only [HeightBoundAssembly.mem_and_val_mul X.z (hMemAux b h hh) rho_inv_mul_rho, HeightBoundAssembly.mem_and_val_mul X.z hBound2_2 hMul2, place_norm_mul6 slot_optional_label_card_le] at hv'
    have hInd2 : placeNorm w (X.z.val (logJacobianDet v (Function.update hAtZero3 b h))) ≤ V' := by
      refine hle' _ fun k => ?_
      by_cases hk : k = b
      · subst hk; simpa using ⟨hh, hUpperBound10⟩
      · simpa [Function.update_apply, hk] using (⟨hsub (hDetNeZero23 k).1, (hDetNeZero23 k).2⟩ : hAtZero3 k ∈ Φ' ∧ X.admissibleTermAssignment E w (hAtZero3 k))
    rw [hV0, hv']
    exact mul_le_mul_of_nonneg_left hInd2 (place_norm_nonneg slot_optional_label_card_le _ _)
  have hStep17 : ∀ j < m, ∀ (a : Fin j → Fin r) (b : Fin r),
      placeNorm w (X.z.val (dualValuation v hAtZero3 b (generated_app (dualValuation v hAtZero3 ∘ a) x))) ≤
        V' / V * max 1 (placeNorm w (X.z.val (generated_app (dualValuation v hAtZero3 ∘ a) x))) ^ 2 := by
    intro j hj a b
    have hMemFilter := hDerivMem3 hAtZero3 hMemP4 j hj a x hx
    have hyA : generated_app (dualValuation v hAtZero3 ∘ a) x ∈ X.z.A := hAn 6 _ (hAlgOfSizePull _ hMemFilter) (by norm_num)
    have hDA : generated_app (dualValuation v hAtZero3 ∘ a) x ≠ 0 → dualValuation v hAtZero3 b (1 + (generated_app (dualValuation v hAtZero3 ∘ a) x)⁻¹) ∈ X.z.A := by
      intro hy0
      by_cases h1 : 1 + (generated_app (dualValuation v hAtZero3 ∘ a) x)⁻¹ = 0
      · rw [h1, map_zero]; exact X.z.A.zero_mem
      · exact hMemAux b _ ((hUnitMem2 _ hMemFilter hy0).2.2 h1)
    have h := place_derivative_le_max_sq X slot_optional_label_card_le E w Φ' (dualValuation v hAtZero3 b) V V' (hVPos.le.trans hVAux5) (hAssignLe b) _ (hUnitMem2 _ hMemFilter) hyA hDA
    rw [div_mul_eq_mul_div, le_div_iff₀ hVPos]
    linarith
  have he : 1 ≤ V' / V := by rw [le_div_iff₀ hVPos, one_mul]; exact hVAux5
  have hch := iterated_derivative_quadratic_bound (dualValuation v hAtZero3) (fun z => placeNorm w (X.z.val z)) (fun z => place_norm_nonneg slot_optional_label_card_le _ _) he
    hx1 hStep17 m le_rfl a
  have hNonneg := place_norm_nonneg slot_optional_label_card_le w (X.z.val (generated_app (dualValuation v hAtZero3 ∘ a) x))
  have h1 : placeNorm w (X.z.val (generated_app (dualValuation v hAtZero3 ∘ a) x)) ≤ (V' / V) ^ 2 ^ m :=
    le_trans (le_mul_of_one_le_right hNonneg he) hch
  calc placeNorm w (X.z.val (generated_app (dualValuation v hAtZero3 ∘ a) x)) * V ^ 2 ^ m
      ≤ (V' / V) ^ 2 ^ m * V ^ 2 ^ m := mul_le_mul_of_nonneg_right h1 (pow_pos hVPos _).le
    _ = V' ^ 2 ^ m := by rw [div_pow, div_mul_cancel₀ _ (pow_pos hVPos _).ne']

end ArithmeticCore.V.Main7.Main9
