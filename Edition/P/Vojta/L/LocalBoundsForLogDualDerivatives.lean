/- Reading edition
Uses a determinant identity for logarithmically dual derivations and iterated quadratic
estimates to control local derivative sizes by powers of local volume ratios.
-/

module
public import P.Vojta.F.FirstIntegralsFromBoundedRowsAssembly

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AbcCriteria.Main9.parametrizationPoles
open Module StatementData Filter Matrix ArithmeticCore.V.AbcCriteria.Assumptions2 ArithmeticCore.V.AbcCriteria.stages2

section Algebra
variable {K : Type} [Field K] [CharZero K] {r : ℕ}

def logJacobianMatrix2 (v : Fin r → Derivation ℚ K K) (f : Fin r → K) : Matrix (Fin r) (Fin r) K :=
  Matrix.of fun a k => v a (f k) / f k

def dualValuation (v : Fin r → Derivation ℚ K K) (f : Fin r → K) (a : Fin r) : Derivation ℚ K K :=
  ∑ b, (logJacobianMatrix2 v f)⁻¹ a b • v b

theorem log_deriv_matrix_update (v : Fin r → Derivation ℚ K K) (f : Fin r → K) (a : Fin r) (g : K) :
    logJacobianMatrix2 v (Function.update f a g) = (logJacobianMatrix2 v f).updateCol a fun b => v b g / g := by
  ext b k
  by_cases h : k = a
  · subst h; simp [logJacobianMatrix2, Matrix.updateCol_apply]
  · simp [logJacobianMatrix2, Matrix.updateCol_apply, Function.update_apply, h]

theorem dual_apply_pair (v : Fin r → Derivation ℚ K K) (f : Fin r → K) (a : Fin r) (g : K) :
    dualValuation v f a g = ∑ b, (logJacobianMatrix2 v f)⁻¹ a b * v b g := by
  have h := congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := ℚ) (A := K) (M := K))
    (fun b => (logJacobianMatrix2 v f)⁻¹ a b • v b) Finset.univ) g
  simpa [dualValuation, Derivation.coeFnAddMonoidHom_apply, Finset.sum_apply, Derivation.smul_apply] using h

theorem log_dual_apply_mul_det (v : Fin r → Derivation ℚ K K) (f : Fin r → K) (hf : (logJacobianMatrix2 v f).det ≠ 0) (a : Fin r)
    {g : K} (hg : g ≠ 0) :
    dualValuation v f a g * (logJacobianMatrix2 v f).det = g * (logJacobianMatrix2 v (Function.update f a g)).det := by
  have hc : ((logJacobianMatrix2 v f)⁻¹ *ᵥ fun b => v b g / g) a =
      ((logJacobianMatrix2 v f).det)⁻¹ * (logJacobianMatrix2 v (Function.update f a g)).det := by
    rw [Matrix.inv_def, Matrix.smul_mulVec, ← Matrix.cramer_eq_adjugate_mulVec, log_deriv_matrix_update]
    simp [Matrix.cramer_apply, Ring.inverse_eq_inv']
  have hs : ∑ b, (logJacobianMatrix2 v f)⁻¹ a b * v b g = g * ((logJacobianMatrix2 v f)⁻¹ *ᵥ fun b => v b g / g) a := by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    field_simp
  rw [dual_apply_pair, hs, hc]
  field_simp


theorem generated_app_succ_apply2 (D : Fin r → Derivation ℚ K K) {m : ℕ} (a : Fin (m + 1) → Fin r) (y : K) :
    generated_app (D ∘ a) y = D (a 0) (generated_app (D ∘ Fin.tail a) y) := by
  simp [generated_app, List.ofFn_succ, Function.comp_def, Fin.tail]

theorem generated_app_empty_apply (D : Fin r → Derivation ℚ K K) (a : Fin 0 → Fin r) (y : K) : generated_app (D ∘ a) y = y := by
  simp [generated_app]

theorem iterated_derivative_quadratic_bound (D : Fin r → Derivation ℚ K K) (φ : K → ℝ) (hφ : ∀ z, 0 ≤ φ z) {e : ℝ} (he : 1 ≤ e)
    {x : K} (hx : φ x ≤ 1) {m : ℕ}
    (hStepDistLe : ∀ j < m, ∀ (a : Fin j → Fin r) (b : Fin r),
      φ (D b (generated_app (D ∘ a) x)) ≤ e * max 1 (φ (generated_app (D ∘ a) x)) ^ 2) :
    ∀ j ≤ m, ∀ a : Fin j → Fin r, φ (generated_app (D ∘ a) x) * e ≤ e ^ 2 ^ j := by
  intro j
  induction j with
  | zero =>
    intro _ a
    rw [generated_app_empty_apply, pow_zero, pow_one]
    exact mul_le_of_le_one_left (by linarith) hx
  | succ j ih =>
    intro hj a
    rw [generated_app_succ_apply2]
    have h1 := hStepDistLe j (by omega) (Fin.tail a) (a 0)
    have h2 := ih (by omega) (Fin.tail a)
    have ht := hφ (generated_app (D ∘ Fin.tail a) x)
    have h3 : e * max 1 (φ (generated_app (D ∘ Fin.tail a) x)) ≤ e ^ 2 ^ j := by
      rw [mul_max_of_nonneg _ _ (by linarith), mul_one]
      exact max_le (le_self_pow₀ he (by positivity)) (by linarith [mul_comm (φ (generated_app (D ∘ Fin.tail a) x)) e])
    calc φ (D (a 0) (generated_app (D ∘ Fin.tail a) x)) * e
        ≤ e * max 1 (φ (generated_app (D ∘ Fin.tail a) x)) ^ 2 * e := mul_le_mul_of_nonneg_right h1 (by linarith)
      _ = (e * max 1 (φ (generated_app (D ∘ Fin.tail a) x))) ^ 2 := by ring
      _ ≤ (e ^ 2 ^ j) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg (by linarith) (le_max_of_le_left zero_le_one)) h3 2
      _ = e ^ 2 ^ (j + 1) := by rw [← pow_mul, pow_succ]

end Algebra

theorem abs_one_add_eq_one_of_lt_one {q : Nat.Primes} (hna : IsNonarchimedean (stageFactor (some q))) {s : ℚ}
    (hs : stageFactor (some q) s < 1) : stageFactor (some q) (1 + s) = 1 := by
  have h := IsNonarchimedean.add_eq_max_of_ne (f := stageFactor (some q)) (hna := hna)
    (f_neg := fun z => AbsoluteValue.map_neg _ z) (a := 1) (b := s) (by rw [map_one]; exact hs.ne')
  rw [h, map_one]
  exact max_eq_left hs.le

theorem derivation_place_bound_of_inverse_transform {𝒮 : ProductCompatibility} (X : ScaledEmbedding 𝒮) (slot_optional_label_card_le : ProductFormulaProperties) (i : ℕ) (w : Option Nat.Primes)
    (Φ' : Finset X.K) (D : Derivation ℚ X.K X.K) (V V' : ℝ) (hV' : 0 ≤ V')
    (hAssignLe : ∀ g ∈ Φ', X.admissibleTermAssignment i w g →
      stageFactor w (𝒮.𝔸.val i (X.ι (D g))) * V ≤ stageFactor w (𝒮.𝔸.val i (X.ι g)) * V')
    (y : X.K) (hmem : y ≠ 0 → y ∈ Φ' ∧ (1 + y ≠ 0 → 1 + y ∈ Φ') ∧ (1 + y⁻¹ ≠ 0 → 1 + y⁻¹ ∈ Φ'))
    (h0 : 𝒮.𝔸.val i 0 = 0) (hm1 : 𝒮.𝔸.val i (-1) = -1)
    (hy1 : 𝒮.𝔸.val i (X.ι (1 + y)) = 1 + 𝒮.𝔸.val i (X.ι y))
    (hy2 : 𝒮.𝔸.val i (X.ι (1 + y⁻¹)) = 1 + (𝒮.𝔸.val i (X.ι y))⁻¹)
    (hCubeBound3 : y ≠ 0 → 𝒮.𝔸.val i (X.ι (D y)) = -(𝒮.𝔸.val i (X.ι y)) ^ 2 * 𝒮.𝔸.val i (X.ι (D (1 + y⁻¹)))) :
    stageFactor w (𝒮.𝔸.val i (X.ι (D y))) * V ≤ max 1 (stageFactor w (𝒮.𝔸.val i (X.ι y))) ^ 2 * V' := by
  obtain ⟨t, ht⟩ : ∃ t, 𝒮.𝔸.val i (X.ι y) = t := ⟨_, rfl⟩
  rw [ht] at hy1 hy2 hCubeBound3 ⊢
  have hM : 1 ≤ max 1 (stageFactor w t) := le_max_left _ _
  have htBound : stageFactor w t ≤ max 1 (stageFactor w t) := le_max_right _ _
  have hM2 : max 1 (stageFactor w t) ≤ max 1 (stageFactor w t) ^ 2 := by nlinarith
  by_cases hy : y = 0
  · have hD : D y = 0 := by rw [hy, map_zero]
    rw [hD, map_zero, h0, map_zero, zero_mul]
    exact mul_nonneg (by positivity) hV'
  obtain ⟨hyΦ, hOneAddMem, h2Φ⟩ := hmem hy
  have hNegOne3 : y = -1 → t = -1 := fun h => by rw [← ht, h, map_neg, map_one, hm1]
  by_cases hw : ∃ q, w = some q ∧ q ∉ 𝒮.E i
  · obtain ⟨q, rfl, hq⟩ := hw
    have hna := slot_optional_label_card_le.2.1 q
    have hAdmissibleOfOne : ∀ g, stageFactor (some q) (𝒮.𝔸.val i (X.ι g)) = 1 → X.admissibleTermAssignment i (some q) g := by
      intro g h q' hq' _
      cases hq'
      rw [← slot_optional_label_card_le.1]
      exact h
    rcases lt_trichotomy (stageFactor (some q) t) 1 with hlt | heq | hgt
    · have hne1 : 1 + y ≠ 0 := by
        intro h
        have h' := hNegOne3 (by linear_combination h)
        rw [h', AbsoluteValue.map_neg, map_one] at hlt
        exact lt_irrefl _ hlt
      have hg : stageFactor (some q) (𝒮.𝔸.val i (X.ι (1 + y))) = 1 := by
        rw [hy1]; exact abs_one_add_eq_one_of_lt_one hna hlt
      have hk := hAssignLe (1 + y) (hOneAddMem hne1) (hAdmissibleOfOne _ hg)
      have hD : D (1 + y) = D y := by rw [map_add, Derivation.map_one_eq_zero, zero_add]
      rw [hD, hg, one_mul] at hk
      calc _ ≤ V' := hk
        _ ≤ _ := le_mul_of_one_le_left hV' (one_le_pow₀ hM)
    · have hk := hAssignLe y hyΦ (hAdmissibleOfOne _ (by rw [ht]; exact heq))
      rw [ht, heq, one_mul] at hk
      calc _ ≤ V' := hk
        _ ≤ _ := le_mul_of_one_le_left hV' (one_le_pow₀ hM)
    · have hPos12 : t ≠ 0 := by
        intro h; rw [h, map_zero] at hgt; linarith
      have hne1 : 1 + y⁻¹ ≠ 0 := by
        intro h
        have hy' : y = -1 := by
          have : y⁻¹ = -1 := by linear_combination h
          rw [← inv_inv y, this, inv_neg, inv_one]
        rw [hNegOne3 hy', AbsoluteValue.map_neg, map_one] at hgt
        exact lt_irrefl _ hgt
      have hinv : stageFactor (some q) t⁻¹ < 1 := by
        rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hgt
      have hg : stageFactor (some q) (𝒮.𝔸.val i (X.ι (1 + y⁻¹))) = 1 := by
        rw [hy2]; exact abs_one_add_eq_one_of_lt_one hna hinv
      have hk := hAssignLe (1 + y⁻¹) (h2Φ hne1) (hAdmissibleOfOne _ hg)
      rw [hg, one_mul] at hk
      rw [hCubeBound3 hy, map_mul, AbsoluteValue.map_neg, map_pow, max_eq_right hgt.le, mul_assoc]
      exact mul_le_mul_of_nonneg_left hk (by positivity)
  · have hk := hAssignLe y hyΦ (fun q hq hqAux6 => absurd ⟨q, hq, hqAux6⟩ hw)
    rw [ht] at hk
    calc _ ≤ stageFactor w t * V' := hk
      _ ≤ _ := mul_le_mul_of_nonneg_right (htBound.trans hM2) hV'


theorem _root_.ArithmeticCore.V.AbcCriteria.Main9.place_bound_of_volume_limit : LocalDerivativeVolumeStep := by
  intro values slot_optional_label_card_le limitData 𝒮 X Φ S r m v hΦ hWitness
  classical
  obtain ⟨hq, hneg, hinv, -, -, -, -, hDetAux4⟩ := values 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸
  let P : Finset (Fin r → X.K) := Fintype.piFinset fun _ => Φ
  let Y : Finset X.K := P.biUnion fun f => (Finset.range m).biUnion fun j =>
    (Finset.univ : Finset (Fin j → Fin r)).biUnion fun a => S.image fun x => generated_app (dualValuation v f ∘ a) x
  let Φ' : Finset X.K := Φ ∪ (Y.biUnion fun y => {y, 1 + y, y⁻¹, 1 + y⁻¹}).filter (· ≠ 0)
  let P' : Finset (Fin r → X.K) := Fintype.piFinset fun _ => Φ'
  have hsub : Φ ⊆ Φ' := Finset.subset_union_left
  have hNeZero24 : ∀ g ∈ Φ', g ≠ 0 := by
    intro g hg
    rcases Finset.mem_union.1 hg with h | h
    · exact hΦ.1 g h
    · exact (Finset.mem_filter.1 h).2
  have hUnitMem2 : ∀ y ∈ Y, y ≠ 0 → y ∈ Φ' ∧ (1 + y ≠ 0 → 1 + y ∈ Φ') ∧ (1 + y⁻¹ ≠ 0 → 1 + y⁻¹ ∈ Φ') := by
    intro y hy hy0
    refine ⟨?_, fun h => ?_, fun h => ?_⟩ <;>
      exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨y, hy, by simp⟩, by assumption⟩)
  have hDerivMem3 : ∀ f ∈ P, ∀ j < m, ∀ (a : Fin j → Fin r), ∀ x ∈ S, generated_app (dualValuation v f ∘ a) x ∈ Y :=
    fun f hf j hj a x hx => Finset.mem_biUnion.2 ⟨f, hf, Finset.mem_biUnion.2 ⟨j, Finset.mem_range.2 hj,
      Finset.mem_biUnion.2 ⟨a, Finset.mem_univ _, Finset.mem_image.2 ⟨x, hx, rfl⟩⟩⟩⟩
  refine ⟨Φ', fun f => (logJacobianMatrix2 v f)⁻¹,
    ⟨hNeZero24, fun k => ⟨hsub (hΦ.2 k).1, hsub (hΦ.2 k).2.1, hsub (hΦ.2 k).2.2⟩⟩, hsub, ?_⟩
  have hvol := (limitData 𝒮 X Φ (Fin r) v r v hΦ hWitness hWitness rfl).1
  have e0 : ∀ᶠ i in 𝒮.U, 𝒮.𝔸.val i 0 = 0 := by
    filter_upwards [hq 0] with i h
    simpa using h
  have hNegOne4 : ∀ᶠ i in 𝒮.U, 𝒮.𝔸.val i (-1) = -1 := by
    filter_upwards [hq (-1)] with i h
    simpa using h
  have hDetEventually2 : ∀ᶠ i in 𝒮.U, ∀ f ∈ P', 𝒮.𝔸.val i (X.ι (logJacobianMatrix2 v f).det) =
      ((Matrix.of fun b a => X.ι (v a (f b) / f b)).map (𝒮.𝔸.val i)).det := by
    rw [Filter.eventually_all_finset]
    intro f _
    have hι : X.ι (logJacobianMatrix2 v f).det = (Matrix.of fun b a => X.ι (v a (f b) / f b)).det := by
      rw [RingHom.map_det, ← Matrix.det_transpose]
      congr 1
    rw [hι]
    exact hDetAux4 (Fin r) _
  have hEventually18 : ∀ᶠ i in 𝒮.U, ∀ f ∈ P, ∀ a : Fin r, ∀ g ∈ Φ',
      𝒮.𝔸.val i (X.ι (dualValuation v f a g) * X.ι (logJacobianMatrix2 v f).det) =
        𝒮.𝔸.val i (X.ι (dualValuation v f a g)) * 𝒮.𝔸.val i (X.ι (logJacobianMatrix2 v f).det) ∧
      𝒮.𝔸.val i (X.ι g * X.ι (logJacobianMatrix2 v (Function.update f a g)).det) =
        𝒮.𝔸.val i (X.ι g) * 𝒮.𝔸.val i (X.ι (logJacobianMatrix2 v (Function.update f a g)).det) := by
    rw [Filter.eventually_all_finset]
    intro f _
    rw [Filter.eventually_all]
    intro a
    rw [Filter.eventually_all_finset]
    intro g _
    exact (𝒮.𝔸.val_mul _ _).and (𝒮.𝔸.val_mul _ _)
  have hScale8 : ∀ᶠ i in 𝒮.U, ∀ y ∈ Y, 𝒮.𝔸.val i (X.ι (1 + y)) = 1 + 𝒮.𝔸.val i (X.ι y) ∧
      𝒮.𝔸.val i (X.ι (1 + y⁻¹)) = 1 + (𝒮.𝔸.val i (X.ι y))⁻¹ := by
    rw [Filter.eventually_all_finset]
    intro y _
    filter_upwards [𝒮.𝔸.val_add 1 (X.ι y), 𝒮.𝔸.val_add 1 (X.ι y)⁻¹, hinv (X.ι y), 𝒮.𝔸.val_one]
      with i h1 h2 h3 h4
    simp only [map_add, map_one, map_inv₀]
    exact ⟨by rw [h1, h4], by rw [h2, h3, h4]⟩
  have hDEq2 : ∀ᶠ i in 𝒮.U, ∀ f ∈ P, ∀ a : Fin r, ∀ y ∈ Y,
      𝒮.𝔸.val i (-(X.ι y) ^ 2 * X.ι (dualValuation v f a (1 + y⁻¹))) =
        -(𝒮.𝔸.val i (X.ι y)) ^ 2 * 𝒮.𝔸.val i (X.ι (dualValuation v f a (1 + y⁻¹))) := by
    rw [Filter.eventually_all_finset]
    intro f _
    rw [Filter.eventually_all]
    intro a
    rw [Filter.eventually_all_finset]
    intro y _
    filter_upwards [𝒮.𝔸.val_mul (-(X.ι y) ^ 2) (X.ι (dualValuation v f a (1 + y⁻¹))), hneg ((X.ι y) ^ 2),
      𝒮.𝔸.val_mul (X.ι y) (X.ι y)] with i h1 h2 h3
    rw [h1, h2, sq (X.ι y), h3]
    ring
  filter_upwards [hvol, e0, hNegOne4, hDetEventually2, hEventually18, hScale8, hDEq2] with i hvol e0 hNegOne4 hDetEventually2 hEventually18 hScale8 hDEq2
  intro w
  obtain ⟨V, hAuxEq6⟩ : ∃ V, determinantValue (stageFactor w) (importedIteratedJumpAckermannBound X Φ (logDerivFamily X v) i w) = V := ⟨_, rfl⟩
  obtain ⟨V', hVolEq⟩ : ∃ V', determinantValue (stageFactor w) (importedIteratedJumpAckermannBound X Φ' (logDerivFamily X v) i w) = V' := ⟨_, rfl⟩
  have hV : 0 < V := hAuxEq6 ▸ hvol.1 w
  have hAction4 : ∀ (Ψ : Finset X.K) (f : Fin r → Ψ), (∀ k, X.admissibleTermAssignment i w (f k)) →
      (Matrix.of fun b a => importedIteratedJumpAckermannBound X Ψ (logDerivFamily X v) i w (f b) a) =
        (Matrix.of fun b a => X.ι (v a (f b) / f b)).map (𝒮.𝔸.val i) := by
    intro Ψ f hf
    ext b a
    simp [importedIteratedJumpAckermannBound, hf b, logDerivFamily]
  have hNonzero : Nonempty (Fin r → Φ) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h0 : determinantValue (stageFactor w) (importedIteratedJumpAckermannBound X Φ (logDerivFamily X v) i w) = 0 := Real.iSup_of_isEmpty _
    rw [hAuxEq6] at h0
    linarith
  obtain ⟨hAtZero3, hfNeZero2⟩ := exists_eq_ciSup_of_finite
    (f := fun f : Fin r → Φ => stageFactor w (Matrix.of fun b a => importedIteratedJumpAckermannBound X Φ (logDerivFamily X v) i w (f b) a).det)
  have hDet11 : stageFactor w (Matrix.of fun b a => importedIteratedJumpAckermannBound X Φ (logDerivFamily X v) i w (hAtZero3 b) a).det = V := by
    rw [← hAuxEq6]; exact hfNeZero2
  have hAdmissible27 : ∀ k, X.admissibleTermAssignment i w (hAtZero3 k) := by
    intro k
    by_contra hk
    have h0 : (Matrix.of fun b a => importedIteratedJumpAckermannBound X Φ (logDerivFamily X v) i w (hAtZero3 b) a).det = 0 :=
      Matrix.det_eq_zero_of_row_eq_zero k fun a => by simp [importedIteratedJumpAckermannBound, hk]
    rw [h0, map_zero] at hDet11
    linarith
  let hFirstFamily : Fin r → X.K := fun k => hAtZero3 k
  have hMemP4 : hFirstFamily ∈ P := Fintype.mem_piFinset.2 fun k => (hAtZero3 k).2
  have hMemPPrime : hFirstFamily ∈ P' := Fintype.mem_piFinset.2 fun k => hsub (hAtZero3 k).2
  have hDetAux : stageFactor w (𝒮.𝔸.val i (X.ι (logJacobianMatrix2 v hFirstFamily).det)) = V := by
    rw [hDetEventually2 hFirstFamily hMemPPrime, ← hDet11, hAction4 Φ hAtZero3 hAdmissible27]
  have hDetNe16 : (logJacobianMatrix2 v hFirstFamily).det ≠ 0 := by
    intro h
    rw [h, map_zero, e0, map_zero] at hDetAux
    linarith
  have hle : ∀ f ∈ P', (∀ k, X.admissibleTermAssignment i w (f k)) → stageFactor w (𝒮.𝔸.val i (X.ι (logJacobianMatrix2 v f).det)) ≤ V' := by
    intro f hf hfa2
    have hfNeZero : ∀ k, f k ∈ Φ' := Fintype.mem_piFinset.1 hf
    let f' : Fin r → Φ' := fun k => ⟨f k, hfNeZero k⟩
    rw [hDetEventually2 f hf, ← hAction4 Φ' f' hfa2, ← hVolEq]
    exact le_ciSup (f := fun f : Fin r → Φ' => stageFactor w (Matrix.of fun b a => importedIteratedJumpAckermannBound X Φ' (logDerivFamily X v) i w (f b) a).det)
      (Set.finite_range _).bddAbove f'
  have hVAux5 : V ≤ V' := by
    rw [← hDetAux]; exact hle hFirstFamily hMemPPrime hAdmissible27
  refine ⟨hFirstFamily, fun k => ⟨(hAtZero3 k).2, hAdmissible27 k⟩, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hDetNe16), ?_⟩
  intro x hx hx1 a
  have hAssignLe : ∀ b : Fin r, ∀ g ∈ Φ', X.admissibleTermAssignment i w g →
      stageFactor w (𝒮.𝔸.val i (X.ι (dualValuation v hFirstFamily b g))) * V ≤ stageFactor w (𝒮.𝔸.val i (X.ι g)) * V' := by
    intro b g hg hga
    have auxiliaryBlockCompatibility := congrArg (fun z => stageFactor w (𝒮.𝔸.val i (X.ι z))) (log_dual_apply_mul_det v hFirstFamily hDetNe16 b (hNeZero24 g hg))
    simp only [map_mul] at auxiliaryBlockCompatibility
    rw [(hEventually18 hFirstFamily hMemP4 b g hg).1, (hEventually18 hFirstFamily hMemP4 b g hg).2, map_mul, map_mul, hDetAux] at auxiliaryBlockCompatibility
    have hInd2 : Function.update hFirstFamily b g ∈ P' := Fintype.mem_piFinset.2 fun k => by
      by_cases hk : k = b
      · subst hk; simpa using hg
      · simpa [Function.update_apply, hk] using hsub (hAtZero3 k).2
    have hUpdate7 : ∀ k, X.admissibleTermAssignment i w (Function.update hFirstFamily b g k) := by
      intro k
      by_cases hk : k = b
      · subst hk; simpa using hga
      · simpa [Function.update_apply, hk] using hAdmissible27 k
    rw [auxiliaryBlockCompatibility]
    exact mul_le_mul_of_nonneg_left (hle _ hInd2 hUpdate7) ((stageFactor w).nonneg _)
  have hStepDistLe : ∀ j < m, ∀ (a : Fin j → Fin r) (b : Fin r),
      stageFactor w (𝒮.𝔸.val i (X.ι (dualValuation v hFirstFamily b (generated_app (dualValuation v hFirstFamily ∘ a) x)))) ≤
        V' / V * max 1 (stageFactor w (𝒮.𝔸.val i (X.ι (generated_app (dualValuation v hFirstFamily ∘ a) x)))) ^ 2 := by
    intro j hj a b
    have hMemFilter := hDerivMem3 hFirstFamily hMemP4 j hj a x hx
    have hCubeBound3 : generated_app (dualValuation v hFirstFamily ∘ a) x ≠ 0 → 𝒮.𝔸.val i (X.ι (dualValuation v hFirstFamily b (generated_app (dualValuation v hFirstFamily ∘ a) x))) =
        -(𝒮.𝔸.val i (X.ι (generated_app (dualValuation v hFirstFamily ∘ a) x))) ^ 2 *
          𝒮.𝔸.val i (X.ι (dualValuation v hFirstFamily b (1 + (generated_app (dualValuation v hFirstFamily ∘ a) x)⁻¹))) := by
      intro hy0
      have hK : dualValuation v hFirstFamily b (generated_app (dualValuation v hFirstFamily ∘ a) x) = -(generated_app (dualValuation v hFirstFamily ∘ a) x) ^ 2 *
          dualValuation v hFirstFamily b (1 + (generated_app (dualValuation v hFirstFamily ∘ a) x)⁻¹) := by
        rw [map_add, Derivation.map_one_eq_zero, zero_add, Derivation.leibniz_inv, smul_eq_mul]
        field_simp
      rw [hK, map_mul, map_neg, map_pow, hDEq2 hFirstFamily hMemP4 b _ hMemFilter]
    have h := derivation_place_bound_of_inverse_transform X slot_optional_label_card_le i w Φ' (dualValuation v hFirstFamily b) V V' (hV.le.trans hVAux5) (hAssignLe b) _ (hUnitMem2 _ hMemFilter) e0 hNegOne4
      (hScale8 _ hMemFilter).1 (hScale8 _ hMemFilter).2 hCubeBound3
    rw [div_mul_eq_mul_div, le_div_iff₀ hV]
    linarith
  have he : 1 ≤ V' / V := by rw [le_div_iff₀ hV, one_mul]; exact hVAux5
  have hxLower : stageFactor w (𝒮.𝔸.val i (X.ι x)) ≤ 1 := by rw [slot_optional_label_card_le.1]; exact hx1
  have hch := iterated_derivative_quadratic_bound (dualValuation v hFirstFamily) (fun z => stageFactor w (𝒮.𝔸.val i (X.ι z))) (fun z => (stageFactor w).nonneg _) he
    hxLower hStepDistLe m le_rfl a
  rw [hAuxEq6, hVolEq, ← slot_optional_label_card_le.1]
  change stageFactor w (𝒮.𝔸.val i (X.ι (generated_app (dualValuation v hFirstFamily ∘ a) x))) * V ^ 2 ^ m ≤ V' ^ 2 ^ m
  have hA := (stageFactor w).nonneg (𝒮.𝔸.val i (X.ι (generated_app (dualValuation v hFirstFamily ∘ a) x)))
  have h1 : stageFactor w (𝒮.𝔸.val i (X.ι (generated_app (dualValuation v hFirstFamily ∘ a) x))) ≤ (V' / V) ^ 2 ^ m :=
    le_trans (le_mul_of_one_le_right hA he) hch
  calc stageFactor w (𝒮.𝔸.val i (X.ι (generated_app (dualValuation v hFirstFamily ∘ a) x))) * V ^ 2 ^ m
      ≤ (V' / V) ^ 2 ^ m * V ^ 2 ^ m := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = V' ^ 2 ^ m := by rw [div_pow, div_mul_cancel₀ _ (by positivity)]

end ArithmeticCore.V.AbcCriteria.Main9.parametrizationPoles
