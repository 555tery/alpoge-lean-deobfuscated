/- Reading edition
Combines unit ideal, product and Jacobian minor estimates to establish smallness of
finite-place chart sums under a transcendence degree bound on common zeros.
-/

module
public import P.Consequences.A.ArithmeticSmallnessClosure
public import P.Consequences.N.NonvanishingDirectionalJacobianMinor
public import P.Consequences.S.SpecialisedPolynomialIdealEvaluation
public import P.Consequences.U.UniformDenominatorsAtFinitePlaces

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
namespace LocalCodimensionTwoReduction
open NumberField Module MvPolynomial ArithmeticCore.V GenericFrameRigidity

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : importedLogForms ρ}
  {K : Type} [Field K] [Algebra k K]

def chartLogSum (ξ : Fin (r + 1) → K) (b : Fin (r + 1)) {ι' : Type} (τ : ι' → MvPolynomial (Fin (r + 1)) k) :
    ∀ (F : Type) [Field F] [NumberField F], RationalPoint2 K F → ℝ → Prop :=
  fun F _ _ z t => ∃ T : Finset (FinitePlace F), (∀ w ∈ T, ∀ l, w (z.val (ξ l / ξ b)) ≤ 1) ∧
    t = ∑ w ∈ T, -Real.log (⨆ i, w (z.val (aeval (fun l => ξ l / ξ b) (τ i))))

private theorem neg_log_add_log_nonneg {x c : ℝ} (hx : 0 ≤ x) (hxc : x ≤ c) (hc : 1 ≤ c) :
    0 ≤ -Real.log x + Real.log c := by
  rcases hx.eq_or_lt with h | h
  · rw [← h, Real.log_zero]
    linarith [Real.log_nonneg hc]
  · linarith [Real.log_le_log h hxc]

private theorem neg_log_le_of_le_mul {ν ν' c : ℝ} (hν : 0 ≤ ν) (hνν' : ν ≤ ν') (h : ν' ≤ c * ν) (hc : 1 ≤ c) :
    -Real.log ν ≤ -Real.log ν' + Real.log c := by
  rcases hν.eq_or_lt with h0 | hpos
  · rw [← h0] at h hνν' ⊢
    have : ν' = 0 := le_antisymm (by simpa using h) hνν'
    rw [this, Real.log_zero]
    linarith [Real.log_nonneg hc]
  · have hNuPrimePos : 0 < ν' := hpos.trans_le hνν'
    have := Real.log_le_log hNuPrimePos h
    rw [Real.log_mul (by linarith) hpos.ne'] at this
    linarith

private theorem neg_log_le_sum_of_mul_le {ν fZero gZero c : ℝ} (hν : 0 ≤ ν) (hf : ν ≤ fZero) (hg : ν ≤ gZero)
    (hfg : fZero * gZero ≤ c * ν) (hfc : fZero ≤ c) (hSign5 : gZero ≤ c) (hc : 1 ≤ c) :
    -Real.log ν ≤ -Real.log fZero + -Real.log gZero + Real.log c := by
  rcases hν.eq_or_lt with h0 | hpos
  · rw [← h0] at hf hg hfg ⊢
    have hAtZero : fZero * gZero = 0 := le_antisymm (by simpa using hfg) (mul_nonneg hf hg)
    rw [Real.log_zero]
    rcases mul_eq_zero.1 hAtZero with h | h
    · rw [h, Real.log_zero]
      linarith [neg_log_add_log_nonneg hg hSign5 hc]
    · rw [h, Real.log_zero]
      linarith [neg_log_add_log_nonneg hf hfc hc]
  · have h1 := Real.log_le_log (mul_pos (hpos.trans_le hf) (hpos.trans_le hg)) hfg
    rw [Real.log_mul (hpos.trans_le hf).ne' (hpos.trans_le hg).ne', Real.log_mul (by linarith) hpos.ne'] at h1
    linarith

private theorem iSup_option_eq_max {ι' : Type} [Finite ι'] (h : Option ι' → ℝ) (h0 : ∀ o, 0 ≤ h o) :
    ⨆ o, h o = max (h none) (⨆ i, h (some i)) := by
  apply le_antisymm
  · refine ciSup_le fun o => ?_
    cases o with
    | none => exact le_max_left _ _
    | some i => exact (le_ciSup (f := fun i => h (some i)) (Set.finite_range _).bddAbove i).trans (le_max_right _ _)
  · exact max_le (le_ciSup (Set.finite_range h).bddAbove none)
      (Real.iSup_le (fun i => le_ciSup (Set.finite_range h).bddAbove (some i)) (Real.iSup_nonneg fun o => h0 o))

theorem exists_common_coeff_denominator [NumberField k] (S : Finset (MvPolynomial (Fin (r + 1)) k)) :
    ∃ R : ℕ, 0 < R ∧ ∀ (F : Type) [Field F] [NumberField F] (χ : k →+* F) (w : FinitePlace F),
      ∀ p ∈ S, ∀ m, w ((R : F) * χ (p.coeff m)) ≤ 1 := by
  classical
  obtain ⟨R, hR, h⟩ := exists_uniform_common_denominator (S.biUnion fun p => p.support.image p.coeff)
  refine ⟨R, hR, fun F _ _ χ w p hp m => ?_⟩
  by_cases hm : m ∈ p.support
  · exact h F χ w _ (Finset.mem_biUnion.2 ⟨p, hp, Finset.mem_image.2 ⟨m, hm, rfl⟩⟩)
  · rw [MvPolynomial.notMem_support_iff.1 hm, map_zero, mul_zero, map_zero]
    exact zero_le_one

private theorem scaled_sum_aeval_le_iSup {F : Type} [Field F] [NumberField F] {z : RationalPoint2 K F}
    (hk : ∀ c : k, algebraMap k K c ∈ z.A) {y : Fin (r + 1) → K} (hy : ∀ l, y l ∈ z.A) (w : FinitePlace F)
    (R : ℕ) {ι' : Type} [Fintype ι'] (a τ : ι' → MvPolynomial (Fin (r + 1)) k)
    (ha : ∀ i m, w ((R : F) * baseFieldHom2 z hk ((a i).coeff m)) ≤ 1) (hw : ∀ l, w (z.val (y l)) ≤ 1) :
    w (R : F) * w (∑ i, z.val (aeval y (a i)) * z.val (aeval y (τ i))) ≤ ⨆ i, w (z.val (aeval y (τ i))) := by
  rw [← map_mul, Finset.mul_sum]
  refine SimultaneousNonintegrality.finite_place_sum_le w _ _ (Real.iSup_nonneg fun i => apply_nonneg w _) fun i _ => ?_
  rw [← mul_assoc, map_mul, map_mul]
  have h1 := finite_place_scaled_val_aeval_le_one hk hy w R (a i) (ha i) hw
  have h2 : w (z.val (aeval y (τ i))) ≤ ⨆ i, w (z.val (aeval y (τ i))) :=
    le_ciSup (f := fun i => w (z.val (aeval y (τ i)))) (Set.finite_range _).bddAbove i
  calc w (R : F) * w (z.val (aeval y (a i))) * w (z.val (aeval y (τ i)))
      ≤ 1 * w (z.val (aeval y (τ i))) := mul_le_mul_of_nonneg_right h1 (apply_nonneg w _)
    _ ≤ _ := by rw [one_mul]; exact h2

private theorem iSup_option_aeval_eq_max {F : Type} [Field F] [NumberField F] (z : RationalPoint2 K F) (y : Fin (r + 1) → K)
    (w : FinitePlace F) {ι' : Type} [Finite ι'] (f : MvPolynomial (Fin (r + 1)) k)
    (τ : ι' → MvPolynomial (Fin (r + 1)) k) :
    ⨆ q : Option ι', w (z.val (aeval y (q.elim f τ))) =
      max (w (z.val (aeval y f))) (⨆ i, w (z.val (aeval y (τ i)))) :=
  iSup_option_eq_max (fun q => w (z.val (aeval y (q.elim f τ)))) fun _ => apply_nonneg w _

private theorem max_mul_max_le_mul {A B n c : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hn : 0 ≤ n) (hCeilBound3 : A ≤ c)
    (hBc : B ≤ c) (hnc : n ≤ c) (hAB : A * B ≤ c * n) : max A n * max B n ≤ c * n := by
  rcases le_total A n with h | h <;> rcases le_total B n with h' | h'
  · rw [max_eq_right h, max_eq_right h']
    nlinarith
  · rw [max_eq_right h, max_eq_left h']
    nlinarith
  · rw [max_eq_left h, max_eq_right h']
    nlinarith
  · rw [max_eq_left h, max_eq_left h']
    exact hAB

private theorem derivation_det_div (D₁ D₂ : Derivation k K K) {A B : K} (hB : B ≠ 0) :
    D₁ A * D₂ B - D₂ A * D₁ B = B * (D₁ (A / B) * D₂ B - D₂ (A / B) * D₁ B) := by
  rw [Derivation.leibniz_div, Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp
  ring

private theorem finite_place_sub_le_max2 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (x y : F) :
    w (x - y) ≤ max (w x) (w y) := by
  rw [sub_eq_add_neg]
  exact (FinitePlace.add_le w x (-y)).trans (by rw [map_neg_eq_map])

private theorem finite_place_one_add_eq_one_of_lt_one {F : Type} [Field F] [NumberField F] (w : FinitePlace F) {U : F} (hU : w U < 1) :
    w (1 + U) = 1 := by
  apply le_antisymm
  · exact (FinitePlace.add_le w 1 U).trans (by rw [map_one]; exact max_le le_rfl hU.le)
  · have h := FinitePlace.add_le w (1 + U) (-U)
    rw [add_neg_cancel_right, map_one, map_neg_eq_map] at h
    rcases le_max_iff.1 h with h' | h'
    · exact h'
    · exact absurd h' (not_le.2 hU)

private theorem neg_log_le_max_with_error {ν m a G c : ℝ} (hν : 0 ≤ ν) (ha0 : 0 ≤ a) (hG : 0 ≤ G)
    (ha : a ≤ c * ν) (hm : m ≤ a * (G * c)) (hc : 1 ≤ c) :
    -Real.log ν ≤ -Real.log (max m ν) + Real.log (max 1 G) + 2 * Real.log c := by
  have hc0 : 0 ≤ c := by linarith
  have hC : 1 ≤ c ^ 2 * max 1 G := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hc) (le_max_left _ _)
  have h := neg_log_le_of_le_mul hν (le_max_right m ν) (c := c ^ 2 * max 1 G) ?_ hC
  · rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at h
    push_cast at h
    linarith
  · refine max_le ?_ (by nlinarith)
    calc m ≤ a * (G * c) := hm
      _ ≤ (c * ν) * (max 1 G * c) :=
        mul_le_mul ha (mul_le_mul_of_nonneg_right (le_max_right 1 G) hc0) (by positivity) (by positivity)
      _ = c ^ 2 * max 1 G * ν := by ring

private theorem place_log_jacobian_sum_eq_finset_sum2 {F B : Type} [Field F] [NumberField F] (j : Option B → F)
    (u : Option B → Unit → F) (hj : j none = 1) (hu : ∀ i, u none i = 1) (T : Finset (FinitePlace F))
    (selectionMatrix : FinitePlace F → Option B) (hRep : ∀ w ∉ T, selectionMatrix w = none) (hLogNonneg9 : ∀ w ∈ T,
        ∀ i, w (u (selectionMatrix w) i) = 1) :
    placeLogSum j u (fun _ => none) selectionMatrix = ∑ w ∈ T, Real.log (w (j (selectionMatrix w))) := by
  classical
  unfold placeLogSum
  have h1 : ∑ v : InfinitePlace F, v.mult * Real.log (v (j none)) = 0 := by simp [hj]
  rw [h1, zero_add, finsum_eq_sum_of_support_subset (s := T)]
  · refine Finset.sum_congr rfl fun w hw => ?_
    have : ¬ ∃ i, w (u (selectionMatrix w) i) ≠ 1 := by
      push_neg
      exact hLogNonneg9 w hw
    rw [if_neg this, sub_zero]
  · intro w hw
    by_contra hTEstimate
    apply hw
    simp [hRep w hTEstimate, hj, hu]

theorem small_of_chart_ideal_top [NumberField k] (ξ : Fin (r + 1) → K) (b : Fin (r + 1)) {ι' : Type} [Finite ι']
    (τ : ι' → MvPolynomial (Fin (r + 1)) k) (hτ : Ideal.span (Set.range τ) ⊔ RingHom.ker (aeval (fun l =>
        ξ l / ξ b) : MvPolynomial (Fin (r + 1)) k →ₐ[k] K) = ⊤) :
    ω.Small2 ξ (chartLogSum ξ b τ) := by
  classical
  have := Fintype.ofFinite ι'
  obtain ⟨a, ha⟩ := exists_aeval_sum_mul_of_mem_sup_ker τ
    (show (1 : MvPolynomial (Fin (r + 1)) k) ∈ Ideal.span (Set.range τ) ⊔ RingHom.ker (aeval (fun l =>
        ξ l / ξ b) : MvPolynomial (Fin (r + 1)) k →ₐ[k] K) from hτ ▸ Submodule.mem_top)
  obtain ⟨R, hR, hWeighted2⟩ := exists_common_coeff_denominator (r := r) (Finset.univ.image a)
  refine importedLogForms.Small2.of_le2 0 (Finset.univ.image fun l => ξ l / ξ b) fun d =>
    ⟨d * Real.log R, fun F _ _ hd z hz hk t ⟨T, hT, ht⟩ => ?_⟩
  have hy : ∀ l, ξ l / ξ b ∈ z.A := fun l => hz _ (Finset.mem_image_of_mem _ (Finset.mem_univ l))
  have hKey2 : ∀ w ∈ T, -Real.log (⨆ i, w (z.val (aeval (fun l => ξ l / ξ b) (τ i)))) ≤
      -Real.log (w (R : F)) := by
    intro w hw
    have hSizePos2 : 0 < w (R : F) := FinitePlace.pos_iff.2 (by exact_mod_cast hR.ne')
    have h1 := scaled_sum_aeval_le_iSup hk hy w R a τ
      (fun i m => hWeighted2 F (baseFieldHom2 z hk) w (a i) (Finset.mem_image_of_mem _ (Finset.mem_univ i)) m) (hT w hw)
    rw [← val_aeval_sum_mul hk hy, ← ha, map_one, val_one2, map_one, mul_one] at h1
    linarith [Real.log_le_log hSizePos2 h1]
  have hsum := sum_neg_log_finite_place_nat_cast_le2 R hR T
  have hL := importedLogForms.one_le_one_add_log_abs_discr2 F
  have hLogBound3 : 0 ≤ Real.log R := Real.log_nonneg (by exact_mod_cast hR)
  rw [ht]
  calc ∑ w ∈ T, -Real.log (⨆ i, w (z.val (aeval (fun l => ξ l / ξ b) (τ i))))
      ≤ ∑ w ∈ T, -Real.log (w (R : F)) := Finset.sum_le_sum hKey2
    _ ≤ finrank ℚ F * Real.log R := hsum
    _ ≤ 0 * ω.boundaryCount2 (fun l => z.val (ξ l)) + d * Real.log R * (1 + Real.log |(discr F : ℝ)|) := by
      rw [hd, zero_mul, zero_add]
      nlinarith [mul_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) hLogBound3]

theorem small_of_product_mem [NumberField k] (ξ : Fin (r + 1) → K) (b : Fin (r + 1)) {ι' : Type} [Finite ι']
    (τ : ι' → MvPolynomial (Fin (r + 1)) k) (f g : MvPolynomial (Fin (r + 1)) k)
    (hfg : f * g ∈ Ideal.span (Set.range τ) ⊔ RingHom.ker (aeval (fun l => ξ l / ξ b) : MvPolynomial (Fin (r + 1)) k →ₐ[k] K))
    (hf : ω.Small2 ξ (chartLogSum ξ b fun q : Option ι' => q.elim f τ))
    (hg : ω.Small2 ξ (chartLogSum ξ b fun q : Option ι' => q.elim g τ)) :
    ω.Small2 ξ (chartLogSum ξ b τ) := by
  classical
  have := Fintype.ofFinite ι'
  obtain ⟨a, ha⟩ := exists_aeval_sum_mul_of_mem_sup_ker τ hfg
  obtain ⟨R, hR, hWeighted2⟩ := exists_common_coeff_denominator (r := r) (Finset.univ.image a ∪ Finset.univ.image τ ∪ {f, g})
  refine (hf.add hg).mono (Finset.univ.image fun l => ξ l / ξ b) 0 fun d =>
    ⟨d * Real.log R, fun F _ _ hd z hz hk t ⟨T, hT, ht⟩ => ?_⟩
  have hy : ∀ l, ξ l / ξ b ∈ z.A := fun l => hz _ (Finset.mem_image_of_mem _ (Finset.mem_univ l))
  refine ⟨(∑ w ∈ T, -Real.log (⨆ q : Option ι', w (z.val (aeval (fun l => ξ l / ξ b) (q.elim f τ))))) +
      ∑ w ∈ T, -Real.log (⨆ q : Option ι', w (z.val (aeval (fun l => ξ l / ξ b) (q.elim g τ)))),
    ⟨_, _, ⟨T, hT, rfl⟩, ⟨T, hT, rfl⟩, le_rfl⟩, ?_⟩
  have hKey2 : ∀ w ∈ T, -Real.log (⨆ i, w (z.val (aeval (fun l => ξ l / ξ b) (τ i)))) ≤
      -Real.log (⨆ q : Option ι', w (z.val (aeval (fun l => ξ l / ξ b) (q.elim f τ)))) +
      -Real.log (⨆ q : Option ι', w (z.val (aeval (fun l => ξ l / ξ b) (q.elim g τ)))) +
      -Real.log (w (R : F)) := by
    intro w hw
    have hSizePos2 : 0 < w (R : F) := FinitePlace.pos_iff.2 (by exact_mod_cast hR.ne')
    have hc : 1 ≤ (w (R : F))⁻¹ := (one_le_inv₀ hSizePos2).2 (finite_place_nat_cast_le_one6 w R)
    have hle : ∀ p ∈ Finset.univ.image a ∪ Finset.univ.image τ ∪ {f, g},
        w (z.val (aeval (fun l => ξ l / ξ b) p)) ≤ (w (R : F))⁻¹ := fun p hp => by
      rw [← one_div, le_div_iff₀' hSizePos2]
      exact finite_place_scaled_val_aeval_le_one hk hy w R p (hWeighted2 F (baseFieldHom2 z hk) w p hp) (hT w hw)
    have hSignBound : 0 ≤ ⨆ i, w (z.val (aeval (fun l => ξ l / ξ b) (τ i))) :=
      Real.iSup_nonneg fun i => apply_nonneg w _
    have hEvalAux20 : ⨆ i, w (z.val (aeval (fun l => ξ l / ξ b) (τ i))) ≤ (w (R : F))⁻¹ :=
      Real.iSup_le (fun i => hle _ (by simp)) (inv_nonneg.2 hSizePos2.le)
    have hfg' : w (z.val (aeval (fun l => ξ l / ξ b) f)) * w (z.val (aeval (fun l => ξ l / ξ b) g)) ≤
        (w (R : F))⁻¹ * ⨆ i, w (z.val (aeval (fun l => ξ l / ξ b) (τ i))) := by
      have h1 := scaled_sum_aeval_le_iSup hk hy w R a τ
        (fun i m => hWeighted2 F (baseFieldHom2 z hk) w (a i) (by simp) m) (hT w hw)
      rw [← val_aeval_sum_mul hk hy, ← ha, map_mul, mem_and_val_mul z (aeval_mem hk hy f) (aeval_mem hk hy g), map_mul] at h1
      rw [inv_mul_eq_div, le_div_iff₀' hSizePos2]
      exact h1
    rw [iSup_option_aeval_eq_max z _ w f τ, iSup_option_aeval_eq_max z _ w g τ]
    have := neg_log_le_sum_of_mul_le hSignBound (le_max_right _ _) (le_max_right _ _)
      (max_mul_max_le_mul (apply_nonneg w _) (apply_nonneg w _) hSignBound (hle f (by simp)) (hle g (by simp)) hEvalAux20 hfg')
      (max_le (hle f (by simp)) hEvalAux20) (max_le (hle g (by simp)) hEvalAux20) hc
    rwa [Real.log_inv] at this
  have hsum := sum_neg_log_finite_place_nat_cast_le2 R hR T
  have hL := importedLogForms.one_le_one_add_log_abs_discr2 F
  have hLogBound3 : 0 ≤ Real.log R := Real.log_nonneg (by exact_mod_cast hR)
  have h2 := Finset.sum_le_sum hKey2
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h2
  rw [ht, hd] at *
  nlinarith [mul_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) hLogBound3]

theorem small_of_adjoin_jacobian_minor [NumberField k] (hρ : Homogeneous2 ρ) {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}
    (Φ : ω.GenericFrame o ξ) {b : Fin (r + 1)} (hb : ω.Λ b = ∅) (hXiAux2 : ξ b ≠ 0)
    {d : Fin Φ.n → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k}
    (hd : ∀ i l, Φ.D i (ξ l / ξ b) = aeval (fun j => ξ j / ξ b) (d i l)) (hLocalAux2 : LocalLogJacobianSumRepresentation) {ι' : Type}
    [Finite ι'] (τ : ι' → MvPolynomial (Fin (r + 1)) k) {s₁ s₂ : MvPolynomial (Fin (r + 1)) k}
    (h₁ : s₁ ∈ Ideal.span (Set.range τ) ⊔ RingHom.ker (aeval (fun l => ξ l / ξ b) : MvPolynomial (Fin (r +
        1)) k →ₐ[k] K)) (h₂ : s₂ ∈ Ideal.span (Set.range τ) ⊔ RingHom.ker (aeval (fun l =>
        ξ l / ξ b) : MvPolynomial (Fin (r + 1)) k →ₐ[k] K)) (i j : Fin Φ.n)
    (hM : (∑ l, d i l * pderiv l s₁) * (∑ l, d j l * pderiv l s₂) - (∑ l, d j l * pderiv l s₁) * (∑ l,
        d i l * pderiv l s₂) ∉ Ideal.span (Set.range τ) ⊔ RingHom.ker (aeval (fun l =>
        ξ l / ξ b) : MvPolynomial (Fin (r + 1)) k →ₐ[k] K))
    (hs : ω.Small2 ξ (chartLogSum ξ b fun q : Option ι' => q.elim ((∑ l, d i l * pderiv l s₁) * (∑ l,
        d j l * pderiv l s₂) - (∑ l, d j l * pderiv l s₁) * (∑ l, d i l * pderiv l s₂)) τ)) :
    ω.Small2 ξ (chartLogSum ξ b τ) := by
  classical
  have := Fintype.ofFinite ι'
  have hchain : ∀ (c : Fin Φ.n) (s : MvPolynomial (Fin (r + 1)) k),
      aeval (fun l => ξ l / ξ b) (∑ l, d c l * pderiv l s) = Φ.D c (aeval (fun l => ξ l / ξ b) s) := by
    intro c s
    rw [FieldDerivations.map_aeval_of_intertwining (Φ.D c) (fun l => ξ l / ξ b) s, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    show _ = _ • Φ.D c (ξ l / ξ b)
    rw [hd c l, map_mul, smul_eq_mul, mul_comm]
  have hKernelEq : RingHom.ker (aeval (fun l => ξ l / ξ b) : MvPolynomial (Fin (r + 1)) k →ₐ[k] K) ≤
      Ideal.span (Set.range τ) ⊔ RingHom.ker (aeval (fun l => ξ l / ξ b) : MvPolynomial (Fin (r +
      1)) k →ₐ[k] K) := le_sup_right
  have hMulVecY : aeval (fun l => ξ l / ξ b) ((∑ l, d i l * pderiv l s₁) * (∑ l, d j l * pderiv l s₂) - (∑ l,
      d j l * pderiv l s₁) * (∑ l, d i l * pderiv l s₂)) = Φ.D i (aeval (fun l => ξ l / ξ b) s₁) * Φ.D j (aeval (fun l =>
      ξ l / ξ b) s₂) -
      Φ.D j (aeval (fun l => ξ l / ξ b) s₁) * Φ.D i (aeval (fun l => ξ l / ξ b) s₂) := by
    simp only [map_sub, map_mul, hchain]
  have hFirstNonzero : aeval (fun l => ξ l / ξ b) s₁ ≠ 0 := fun h0 => hM (hKernelEq (by rw [RingHom.mem_ker, hMulVecY, h0]; simp))
  have hNe12 : aeval (fun l => ξ l / ξ b) s₂ ≠ 0 := fun h0 => hM (hKernelEq (by rw [RingHom.mem_ker, hMulVecY, h0]; simp))
  obtain ⟨fn, hermitian_pairing_neg_left⟩ : ∃ fn : Fin 2 × Fin 2 × Fin 2 → K, ∀ e p c, fn (e, p, c) = (if p = 0 then 0 else 1) +
      (if e = 0 then aeval (fun l => ξ l / ξ b) s₁ / aeval (fun l => ξ l / ξ b) s₂ else aeval (fun l =>
          ξ l / ξ b) s₂ / aeval (fun l => ξ l / ξ b) s₁) :=
    ⟨fun β => (if β.2.1 = 0 then 0 else 1) +
      (if β.1 = 0 then aeval (fun l => ξ l / ξ b) s₁ / aeval (fun l => ξ l / ξ b) s₂ else aeval (fun l =>
          ξ l / ξ b) s₂ / aeval (fun l => ξ l / ξ b) s₁), fun _ _ _ => rfl⟩
  obtain ⟨idx, hidx⟩ : ∃ idx : Fin 2 × Fin 2 × Fin 2 → Fin Φ.n, ∀ e p c, idx (e, p, c) = if c = 0 then i else j :=
    ⟨fun β => if β.2.2 = 0 then i else j, fun _ _ _ => rfl⟩
  have hLocalDeriv := hLocalAux2 k r ι ρ hρ ω K o ξ Φ {β : Fin 2 × Fin 2 × Fin 2 // Φ.D (idx β) (fn β) ≠ 0} (fun β =>
      fn β.1) (fun β => idx β.1) (fun β => β.2)
  obtain ⟨a₁, ha₁⟩ := exists_aeval_sum_mul_of_mem_sup_ker τ h₁
  obtain ⟨a₂, ha₂⟩ := exists_aeval_sum_mul_of_mem_sup_ker τ h₂
  obtain ⟨R, hR, hWeighted2⟩ := exists_common_coeff_denominator (r := r) (Finset.univ.image a₁ ∪ Finset.univ.image a₂ ∪
    Finset.univ.image τ ∪ {∑ l, d i l * pderiv l s₁, ∑ l, d j l * pderiv l s₁, ∑ l, d i l * pderiv l s₂,
      ∑ l, d j l * pderiv l s₂})
  refine (hs.add hLocalDeriv).mono (Finset.univ.image (fun l => ξ l / ξ b) ∪ (Finset.univ.image fn ∪
    (Finset.univ.image (fun β => Φ.D (idx β) (fn β)) ∪ Finset.univ.image (fun β => Φ.D (idx β) (fn β) / fn β)))) 0
    fun hInvol => ⟨2 * hInvol * Real.log R, fun F _ _ hDegreeLe z hz hk t ⟨T, hT, ht⟩ => ?_⟩
  have hy : ∀ l, ξ l / ξ b ∈ z.A := fun l => hz _ (by simp)
  have hFnMemA : ∀ β, fn β ∈ z.A := fun β => hz _ (by simp)
  have hDA : ∀ β, Φ.D (idx β) (fn β) ∈ z.A := fun β => hz _ (by simp)
  have hLogDerivMemA : ∀ β, Φ.D (idx β) (fn β) / fn β ∈ z.A := fun β => hz _ (by simp)
  obtain ⟨rankIndex, hJ3⟩ : ∃ rankIndex : Option {β : Fin 2 × Fin 2 × Fin 2 // Φ.D (idx β) (fn β) ≠ 0} → F,
      rankIndex = fun β => β.elim 1 fun β => z.val (Φ.D (idx β.1) (fn β.1) / fn β.1) := ⟨_, rfl⟩
  obtain ⟨upperUnit, huu2⟩ : ∃ upperUnit : Option {β : Fin 2 × Fin 2 × Fin 2 // Φ.D (idx β) (fn β) ≠ 0} → Unit → F,
      upperUnit = fun β _ => β.elim 1 fun β => z.val (fn β.1) := ⟨_, rfl⟩
  have hKey2 : ∀ w ∈ T, ∃ β : Option {β : Fin 2 × Fin 2 × Fin 2 // Φ.D (idx β) (fn β) ≠ 0}, (∀ i', w (upperUnit β i') = 1) ∧
      -Real.log (⨆ q, w (z.val (aeval (fun l => ξ l / ξ b) (τ q)))) ≤
        -Real.log (⨆ q : Option ι', w (z.val (aeval (fun l => ξ l / ξ b) (q.elim ((∑ l, d i l * pderiv l s₁) * (∑ l,
            d j l * pderiv l s₂) - (∑ l, d j l * pderiv l s₁) * (∑ l, d i l * pderiv l s₂)) τ)))) + Real.log
            (w (rankIndex β)) +
          2 * -Real.log (w (R : F)) := by
    intro w hw
    have hSizePos2 : 0 < w (R : F) := FinitePlace.pos_iff.2 (by exact_mod_cast hR.ne')
    have hc : 1 ≤ (w (R : F))⁻¹ := (one_le_inv₀ hSizePos2).2 (finite_place_nat_cast_le_one6 w R)
    have hLogBound3 : 0 ≤ -Real.log (w (R : F)) := by
      linarith [Real.log_nonpos hSizePos2.le (finite_place_nat_cast_le_one6 w R)]
    have hle : ∀ p ∈ Finset.univ.image a₁ ∪ Finset.univ.image a₂ ∪ Finset.univ.image τ ∪
        {∑ l, d i l * pderiv l s₁, ∑ l, d j l * pderiv l s₁, ∑ l, d i l * pderiv l s₂, ∑ l, d j l * pderiv l s₂},
        w (z.val (aeval (fun l => ξ l / ξ b) p)) ≤ (w (R : F))⁻¹ := fun p hp => by
      rw [← one_div, le_div_iff₀' hSizePos2]
      exact finite_place_scaled_val_aeval_le_one hk hy w R p (hWeighted2 F (baseFieldHom2 z hk) w p hp) (hT w hw)
    have hSignBound : 0 ≤ ⨆ q, w (z.val (aeval (fun l => ξ l / ξ b) (τ q))) := Real.iSup_nonneg fun q => apply_nonneg w _
    have hsNeNu : ∀ (s : MvPolynomial (Fin (r + 1)) k) (a : ι' → MvPolynomial (Fin (r + 1)) k),
        aeval (fun l => ξ l / ξ b) s = aeval (fun l => ξ l / ξ b) (∑ q, a q * τ q) →
        (∀ q m, w ((R : F) * baseFieldHom2 z hk ((a q).coeff m)) ≤ 1) →
        w (z.val (aeval (fun l => ξ l / ξ b) s)) ≤ (w (R : F))⁻¹ * ⨆ q, w (z.val (aeval (fun l => ξ l / ξ b) (τ q))) := by
      intro s a has_transfer ham
      have h1 := scaled_sum_aeval_le_iSup hk hy w R a τ ham (hT w hw)
      rw [← val_aeval_sum_mul hk hy, ← has_transfer] at h1
      rw [inv_mul_eq_div, le_div_iff₀' hSizePos2]
      exact h1
    have hs₁ := hsNeNu s₁ a₁ ha₁ fun q m => hWeighted2 F (baseFieldHom2 z hk) w (a₁ q) (by simp) m
    have hs₂ := hsNeNu s₂ a₂ ha₂ fun q m => hWeighted2 F (baseFieldHom2 z hk) w (a₂ q) (by simp) m
    rw [iSup_option_aeval_eq_max z _ w _ τ]
    generalize (⨆ q, w (z.val (aeval (fun l => ξ l / ξ b) (τ q)))) = ν at hSignBound hs₁ hs₂ ⊢
    have hDerivSpec5 : ∀ (e : Fin 2) (boxAverage hDBound7 : MvPolynomial (Fin (r + 1)) k) (c₁ c₂ : Fin Φ.n),
        (if e = 0 then aeval (fun l => ξ l / ξ b) s₁ / aeval (fun l => ξ l / ξ b) s₂ else aeval (fun l =>
            ξ l / ξ b) s₂ / aeval (fun l => ξ l / ξ b) s₁) =
          aeval (fun l => ξ l / ξ b) boxAverage / aeval (fun l => ξ l / ξ b) hDBound7 →
        aeval (fun l => ξ l / ξ b) hDBound7 ≠ 0 → (c₁ = i ∧ c₂ = j ∨ c₁ = j ∧ c₂ = i) →
        aeval (fun l => ξ l / ξ b) ((∑ l, d i l * pderiv l s₁) * (∑ l, d j l * pderiv l s₂) - (∑ l,
            d j l * pderiv l s₁) * (∑ l, d i l * pderiv l s₂)) = aeval (fun l => ξ l / ξ b) hDBound7 *
            (Φ.D c₁ (aeval (fun l => ξ l / ξ b) boxAverage / aeval (fun l => ξ l / ξ b) hDBound7) *
            Φ.D c₂ (aeval (fun l => ξ l / ξ b) hDBound7) -
          Φ.D c₂ (aeval (fun l => ξ l / ξ b) boxAverage / aeval (fun l => ξ l / ξ b) hDBound7) * Φ.D c₁ (aeval (fun l =>
              ξ l / ξ b) hDBound7)) →
        w (z.val (aeval (fun l => ξ l / ξ b) boxAverage)) ≤ w (z.val (aeval (fun l => ξ l / ξ b) hDBound7)) →
        w (z.val (aeval (fun l => ξ l / ξ b) hDBound7)) ≤ (w (R : F))⁻¹ * ν →
        w (z.val (aeval (fun l => ξ l / ξ b) (∑ l, d c₁ l * pderiv l hDBound7))) ≤ (w (R : F))⁻¹ →
        w (z.val (aeval (fun l => ξ l / ξ b) (∑ l, d c₂ l * pderiv l hDBound7))) ≤ (w (R : F))⁻¹ →
        ∃ β : Option {β : Fin 2 × Fin 2 × Fin 2 // Φ.D (idx β) (fn β) ≠ 0}, (∀ i', w (upperUnit β i') = 1) ∧
          -Real.log ν ≤ -Real.log (max (w (z.val (aeval (fun l => ξ l / ξ b) ((∑ l, d i l * pderiv l s₁) * (∑ l,
              d j l * pderiv l s₂) - (∑ l, d j l * pderiv l s₁) * (∑ l, d i l * pderiv l s₂))))) ν) +
              Real.log (w (rankIndex β)) +
            2 * -Real.log (w (R : F)) := by
      intro e boxAverage hDBound7 c₁ c₂ hbase hD hcPair hMid hOrderCond hWeightBound20 he₁ he₂
      have hValueMemA : aeval (fun l => ξ l / ξ b) boxAverage / aeval (fun l => ξ l / ξ b) hDBound7 ∈ z.A := by
        have := hFnMemA (e, 0, 0)
        rwa [hermitian_pairing_neg_left, if_pos rfl, zero_add, hbase] at this
      have hDerivChoiceMemA : ∀ c : Fin 2, Φ.D (if c = 0 then i else j) (aeval (fun l =>
          ξ l / ξ b) boxAverage / aeval (fun l => ξ l / ξ b) hDBound7) ∈ z.A := fun c => by
        have := hDA (e, 0, c)
        rwa [hermitian_pairing_neg_left, hidx, if_pos rfl, zero_add, hbase] at this
      have hDerivMemA : ∀ c, (c = i ∨ c = j) → Φ.D c (aeval (fun l => ξ l / ξ b) boxAverage / aeval (fun l =>
          ξ l / ξ b) hDBound7) ∈ z.A := by
        rintro c (rfl | rfl)
        · simpa using hDerivChoiceMemA 0
        · simpa using hDerivChoiceMemA 1
      have hc₁ : c₁ = i ∨ c₁ = j := by rcases hcPair with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
      have hc₂ : c₂ = i ∨ c₂ = j := by rcases hcPair with ⟨-, h⟩ | ⟨-, h⟩ <;> simp [h]
      have hzM : z.val (aeval (fun l => ξ l / ξ b) ((∑ l, d i l * pderiv l s₁) * (∑ l, d j l * pderiv l s₂) - (∑ l,
          d j l * pderiv l s₁) * (∑ l, d i l * pderiv l s₂))) = z.val (aeval (fun l => ξ l / ξ b) hDBound7) *
          (z.val (Φ.D c₁ (aeval (fun l => ξ l / ξ b) boxAverage / aeval (fun l => ξ l / ξ b) hDBound7)) *
              z.val (aeval (fun l => ξ l / ξ b) (∑ l, d c₂ l * pderiv l hDBound7)) -
            z.val (Φ.D c₂ (aeval (fun l => ξ l / ξ b) boxAverage / aeval (fun l => ξ l / ξ b) hDBound7)) *
                z.val (aeval (fun l => ξ l / ξ b) (∑ l, d c₁ l * pderiv l hDBound7))) := by
        rw [hMid, ← hchain c₂ hDBound7, ← hchain c₁ hDBound7,
          mem_and_val_mul z (aeval_mem hk hy _) (z.A.sub_mem (z.A.mul_mem (hDerivMemA c₁ hc₁) (aeval_mem hk hy _))
            (z.A.mul_mem (hDerivMemA c₂ hc₂) (aeval_mem hk hy _))),
          val_sub4 z (z.A.mul_mem (hDerivMemA c₁ hc₁) (aeval_mem hk hy _)) (z.A.mul_mem (hDerivMemA c₂ hc₂) (aeval_mem hk hy _)),
          mem_and_val_mul z (hDerivMemA c₁ hc₁) (aeval_mem hk hy _), mem_and_val_mul z (hDerivMemA c₂ hc₂) (aeval_mem hk hy _)]
      have hGNonneg : 0 ≤ max (w (z.val (Φ.D i (aeval (fun l => ξ l / ξ b) boxAverage / aeval (fun l => ξ l / ξ b) hDBound7))))
          (w (z.val (Φ.D j (aeval (fun l => ξ l / ξ b) boxAverage / aeval (fun l => ξ l / ξ b) hDBound7)))) :=
              le_max_of_le_left (apply_nonneg w _)
      have hMaxBound2 : w (z.val (aeval (fun l => ξ l / ξ b) ((∑ l, d i l * pderiv l s₁) * (∑ l,
          d j l * pderiv l s₂) - (∑ l, d j l * pderiv l s₁) * (∑ l, d i l * pderiv l s₂)))) ≤ w (z.val (aeval (fun l =>
          ξ l / ξ b) hDBound7)) *
          (max (w (z.val (Φ.D i (aeval (fun l => ξ l / ξ b) boxAverage / aeval (fun l => ξ l / ξ b) hDBound7))))
            (w (z.val (Φ.D j (aeval (fun l => ξ l / ξ b) boxAverage / aeval (fun l => ξ l / ξ b) hDBound7)))) * (w (R : F))⁻¹) := by
        have key : w (z.val (aeval (fun l => ξ l / ξ b) ((∑ l, d i l * pderiv l s₁) * (∑ l, d j l * pderiv l s₂) - (∑ l,
            d j l * pderiv l s₁) * (∑ l, d i l * pderiv l s₂)))) ≤ w (z.val (aeval (fun l => ξ l / ξ b) hDBound7)) *
            (max (w (z.val (Φ.D c₁ (aeval (fun l => ξ l / ξ b) boxAverage / aeval (fun l => ξ l / ξ b) hDBound7))))
              (w (z.val (Φ.D c₂ (aeval (fun l => ξ l / ξ b) boxAverage / aeval (fun l => ξ l / ξ b) hDBound7)))) * (w (R : F))⁻¹) := by
          rw [hzM, map_mul]
          refine mul_le_mul_of_nonneg_left ((finite_place_sub_le_max2 w _ _).trans (max_le ?_ ?_)) (apply_nonneg w _)
          · rw [map_mul]
            exact mul_le_mul (le_max_left _ _) he₂ (apply_nonneg w _) (le_max_of_le_left (apply_nonneg w _))
          · rw [map_mul]
            exact mul_le_mul (le_max_right _ _) he₁ (apply_nonneg w _) (le_max_of_le_left (apply_nonneg w _))
        rcases hcPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact key
        · rwa [max_comm] at key
      by_cases hD0 : w (z.val (aeval (fun l => ξ l / ξ b) hDBound7)) = 0
      · refine ⟨none, fun _ => by simp [huu2], ?_⟩
        have hm0 : w (z.val (aeval (fun l => ξ l / ξ b) ((∑ l, d i l * pderiv l s₁) * (∑ l, d j l * pderiv l s₂) - (∑ l,
            d j l * pderiv l s₁) * (∑ l, d i l * pderiv l s₂)))) = 0 :=
          le_antisymm (by simpa [hD0] using hMaxBound2) (apply_nonneg w _)
        rw [hm0, max_eq_right hSignBound, hJ3]
        simp only [Option.elim_none, map_one, Real.log_one]
        linarith
      have hDPos : 0 < w (z.val (aeval (fun l => ξ l / ξ b) hDBound7)) := lt_of_le_of_ne (apply_nonneg w _) (Ne.symm hD0)
      have hUle : w (z.val (aeval (fun l => ξ l / ξ b) boxAverage / aeval (fun l => ξ l / ξ b) hDBound7)) ≤ 1 := by
        have hmul : z.val (aeval (fun l => ξ l / ξ b) boxAverage / aeval (fun l => ξ l / ξ b) hDBound7) *
            z.val (aeval (fun l => ξ l / ξ b) hDBound7) = z.val (aeval (fun l => ξ l / ξ b) boxAverage) := by
          rw [← mem_and_val_mul z hValueMemA (aeval_mem hk hy _), div_mul_cancel₀ _ hD]
        have h2 := congrArg w hmul
        rw [map_mul] at h2
        nlinarith
      obtain ⟨β, hLogNonneg9, hlog⟩ : ∃ β : Option {β : Fin 2 × Fin 2 × Fin 2 // Φ.D (idx β) (fn β) ≠ 0}, (∀ i', w (upperUnit β i') = 1) ∧
          Real.log (w (rankIndex β)) = Real.log (max 1 (max (w (z.val (Φ.D i (aeval (fun l =>
              ξ l / ξ b) boxAverage / aeval (fun l => ξ l / ξ b) hDBound7))))
            (w (z.val (Φ.D j (aeval (fun l => ξ l / ξ b) boxAverage / aeval (fun l => ξ l / ξ b) hDBound7)))))) := by
        by_cases hG : max (w (z.val (Φ.D i (aeval (fun l => ξ l / ξ b) boxAverage / aeval (fun l => ξ l / ξ b) hDBound7))))
            (w (z.val (Φ.D j (aeval (fun l => ξ l / ξ b) boxAverage / aeval (fun l => ξ l / ξ b) hDBound7)))) ≤ 1
        · refine ⟨none, fun _ => by simp [huu2], ?_⟩
          rw [hJ3, max_eq_left hG]
          simp
        push_neg at hG
        obtain ⟨cs, hcs⟩ : ∃ cs : Fin 2, w (z.val (Φ.D (if cs = 0 then i else j) (aeval (fun l =>
            ξ l / ξ b) boxAverage / aeval (fun l => ξ l / ξ b) hDBound7))) =
            max (w (z.val (Φ.D i (aeval (fun l => ξ l / ξ b) boxAverage / aeval (fun l =>
                ξ l / ξ b) hDBound7)))) (w (z.val (Φ.D j (aeval (fun l => ξ l / ξ b) boxAverage / aeval (fun l =>
                ξ l / ξ b) hDBound7)))) := by
          rcases le_total (w (z.val (Φ.D i (aeval (fun l => ξ l / ξ b) boxAverage / aeval (fun l => ξ l / ξ b) hDBound7))))
            (w (z.val (Φ.D j (aeval (fun l => ξ l / ξ b) boxAverage / aeval (fun l => ξ l / ξ b) hDBound7)))) with h | h
          · exact ⟨1, by simp [max_eq_right h]⟩
          · exact ⟨0, by simp [max_eq_left h]⟩
        obtain ⟨hOrderAux, hps⟩ : ∃ hOrderAux : Fin 2, hOrderAux = if w (z.val (aeval (fun l =>
            ξ l / ξ b) boxAverage / aeval (fun l => ξ l / ξ b) hDBound7)) = 1 then 0 else 1 :=
          ⟨_, rfl⟩
        have hFnEq : fn (e, hOrderAux, cs) = (if hOrderAux = 0 then 0 else 1) + aeval (fun l =>
            ξ l / ξ b) boxAverage / aeval (fun l => ξ l / ξ b) hDBound7 := by
          rw [hermitian_pairing_neg_left, hbase]
        have hDerivFnEq : Φ.D (idx (e, hOrderAux, cs)) (fn (e, hOrderAux, cs)) =
            Φ.D (if cs = 0 then i else j) (aeval (fun l => ξ l / ξ b) boxAverage / aeval (fun l => ξ l / ξ b) hDBound7) := by
          rw [hFnEq, hidx, map_add]
          split_ifs <;> simp
        have hDNe2 : Φ.D (idx (e, hOrderAux, cs)) (fn (e, hOrderAux, cs)) ≠ 0 := by
          intro h0
          rw [hDerivFnEq] at h0
          rw [h0, val_zero2, map_zero] at hcs
          linarith
        have hw1 : w (z.val (fn (e, hOrderAux, cs))) = 1 := by
          rw [hFnEq]
          by_cases hStepLe2 : w (z.val (aeval (fun l => ξ l / ξ b) boxAverage / aeval (fun l => ξ l / ξ b) hDBound7)) = 1
          · rw [hps, if_pos hStepLe2, if_pos rfl, zero_add]
            exact hStepLe2
          · rw [hps, if_neg hStepLe2, if_neg (by decide), mem_and_val_add z z.A.one_mem hValueMemA, val_one2]
            exact finite_place_one_add_eq_one_of_lt_one w (lt_of_le_of_ne hUle hStepLe2)
        refine ⟨some ⟨(e, hOrderAux, cs), hDNe2⟩, fun _ => by simpa [huu2] using hw1, ?_⟩
        have hFnNe : fn (e, hOrderAux, cs) ≠ 0 := fun h => hDNe2 (by rw [h, map_zero])
        have hValMul4 : z.val (Φ.D (idx (e, hOrderAux, cs)) (fn (e, hOrderAux, cs)) / fn (e, hOrderAux,
            cs)) * z.val (fn (e, hOrderAux, cs)) =
            z.val (Φ.D (idx (e, hOrderAux, cs)) (fn (e, hOrderAux, cs))) := by
          rw [← mem_and_val_mul z (hLogDerivMemA _) (hFnMemA _), div_mul_cancel₀ _ hFnNe]
        have h2 := congrArg w hValMul4
        rw [map_mul, hw1, mul_one] at h2
        rw [hJ3, max_eq_right hG.le]
        simp only [Option.elim_some]
        rw [h2, hDerivFnEq, hcs]
      have h := neg_log_le_max_with_error hSignBound (apply_nonneg w _) hGNonneg hWeightBound20 hMaxBound2 hc
      rw [Real.log_inv, ← hlog] at h
      exact ⟨β, hLogNonneg9, h⟩
    rcases le_total (w (z.val (aeval (fun l => ξ l / ξ b) s₁))) (w (z.val (aeval (fun l => ξ l / ξ b) s₂))) with hOrderCond | hOrderCond
    · exact hDerivSpec5 0 s₁ s₂ i j (by simp) hNe12 (Or.inl ⟨rfl, rfl⟩)
        (hMulVecY.trans (derivation_det_div (Φ.D i) (Φ.D j) hNe12)) hOrderCond hs₂ (hle _ (by simp)) (hle _ (by simp))
    · refine hDerivSpec5 1 s₂ s₁ j i (by simp) hFirstNonzero (Or.inr ⟨rfl, rfl⟩) ?_ hOrderCond hs₁ (hle _ (by simp)) (hle _ (by simp))
      rw [hMulVecY, ← derivation_det_div (Φ.D j) (Φ.D i) hFirstNonzero]
      ring
  choose selectionMatrix hRep using hKey2
  obtain ⟨selection, hSelection3⟩ : ∃ selection : FinitePlace F → Option {β : Fin 2 × Fin 2 × Fin 2 // Φ.D (idx β)
      (fn β) ≠ 0}, selection = fun w => if h : w ∈ T then selectionMatrix w h else none :=
    ⟨_, rfl⟩
  have hsum := place_log_jacobian_sum_eq_finset_sum2 rankIndex upperUnit (by rw [hJ3]; rfl) (fun _ => by rw [huu2]; rfl) T selection
    (fun w hw => by simp only [hSelection3, dif_neg hw]) (fun w hw i' => by simp only [hSelection3, dif_pos hw]; exact (hRep w hw).1 i')
  refine ⟨(∑ w ∈ T, -Real.log (⨆ q : Option ι', w (z.val (aeval (fun l => ξ l / ξ b) (q.elim ((∑ l,
      d i l * pderiv l s₁) * (∑ l, d j l * pderiv l s₂) - (∑ l, d j l * pderiv l s₁) * (∑ l,
      d i l * pderiv l s₂)) τ))))) +
      placeLogSum rankIndex upperUnit (fun _ => none) selection,
    ⟨_, _, ⟨T, hT, rfl⟩, ⟨fun _ => none, selection, by rw [hJ3, huu2]⟩, le_rfl⟩, ?_⟩
  have hR' := sum_neg_log_finite_place_nat_cast_le2 R hR T
  have hL := importedLogForms.one_le_one_add_log_abs_discr2 F
  have hLogBound3 : 0 ≤ Real.log R := Real.log_nonneg (by exact_mod_cast hR)
  have h2 : t ≤ (∑ w ∈ T, -Real.log (⨆ q : Option ι', w (z.val (aeval (fun l => ξ l / ξ b) (q.elim ((∑ l,
      d i l * pderiv l s₁) * (∑ l, d j l * pderiv l s₂) - (∑ l, d j l * pderiv l s₁) * (∑ l,
      d i l * pderiv l s₂)) τ))))) +
      (∑ w ∈ T, Real.log (w (rankIndex (selection w)))) + 2 * ∑ w ∈ T, -Real.log (w (R : F)) := by
    rw [ht]
    calc ∑ w ∈ T, -Real.log (⨆ q, w (z.val (aeval (fun l => ξ l / ξ b) (τ q))))
        ≤ ∑ w ∈ T, (-Real.log (⨆ q : Option ι', w (z.val (aeval (fun l => ξ l / ξ b) (q.elim ((∑ l,
            d i l * pderiv l s₁) * (∑ l, d j l * pderiv l s₂) - (∑ l, d j l * pderiv l s₁) * (∑ l,
            d i l * pderiv l s₂)) τ)))) +
            Real.log (w (rankIndex (selection w))) + 2 * -Real.log (w (R : F))) := by
          refine Finset.sum_le_sum fun w hw => ?_
          have := (hRep w hw).2
          simp only [hSelection3, dif_pos hw]
          exact this
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsum]
  rw [hDegreeLe] at hR'
  nlinarith [mul_nonneg (Nat.cast_nonneg hInvol : (0 : ℝ) ≤ hInvol) hLogBound3]

theorem small_of_trdeg_add_two_le [NumberField k] (hρ : Homogeneous2 ρ) {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}
    (Φ : ω.GenericFrame o ξ) {b : Fin (r + 1)} (hb : ω.Λ b = ∅) (hXiAux2 : ξ b ≠ 0)
    {d : Fin Φ.n → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k}
    (hd : ∀ i l, Φ.D i (ξ l / ξ b) = aeval (fun j => ξ j / ξ b) (d i l)) (hLocalAux2 : LocalLogJacobianSumRepresentation)
    (J : Ideal (MvPolynomial (Fin (r + 1)) k)) :
    ∀ (ι' : Type) [Finite ι'] (τ : ι' → MvPolynomial (Fin (r + 1)) k),
      Ideal.span (Set.range τ) ⊔ RingHom.ker (aeval (fun l => ξ l / ξ b) : MvPolynomial (Fin (r + 1)) k →ₐ[k] K) = J →
      (∀ (L : Type) [Field L] [Algebra k L] (x : Fin (r + 1) → L), SpecializesPolynomialRelations k (fun l => ξ l / ξ b) x →
        (∀ i, aeval x (τ i) = 0) → Algebra.trdeg k (IntermediateField.adjoin k (Set.range x)) + 2 ≤ Φ.n) →
      ω.Small2 ξ (chartLogSum ξ b τ) := by
  induction J using WellFoundedGT.induction with
  | _ J ih =>
  intro ι' _ τ hIndexJ hH
  have hLimit4 : ∀ f : MvPolynomial (Fin (r + 1)) k,
      Ideal.span (Set.range fun q : Option ι' => q.elim f τ) ⊔ RingHom.ker (aeval (fun l =>
          ξ l / ξ b) : MvPolynomial (Fin (r + 1)) k →ₐ[k] K) = J ⊔ Ideal.span {f} := fun f => by
    have hr : Set.range (fun q : Option ι' => q.elim f τ) = insert f (Set.range τ) := by
      ext p
      constructor
      · rintro ⟨q, rfl⟩
        cases q with
        | none => exact Set.mem_insert _ _
        | some i => exact Set.mem_insert_of_mem _ ⟨i, rfl⟩
      · rintro (rfl | ⟨i, rfl⟩)
        exacts [⟨none, rfl⟩, ⟨some i, rfl⟩]
    rw [hr, Ideal.span_insert, ← hIndexJ, sup_assoc]
    exact sup_comm _ _
  have hHReal : ∀ f : MvPolynomial (Fin (r + 1)) k, ∀ (L : Type) [Field L] [Algebra k L] (x : Fin (r + 1) → L),
      SpecializesPolynomialRelations k (fun l => ξ l / ξ b) x → (∀ q : Option ι', aeval x (q.elim f τ) = 0) →
      Algebra.trdeg k (IntermediateField.adjoin k (Set.range x)) + 2 ≤ Φ.n :=
    fun f L _ _ x hx h0 => hH L x hx fun i => h0 (some i)
  have hlt : ∀ f, f ∉ J → J < J ⊔ Ideal.span {f} := fun f hf =>
    lt_of_le_of_ne le_sup_left fun h => hf (h ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self f))
  by_cases htop : J = ⊤
  · exact small_of_chart_ideal_top ξ b τ (hIndexJ.trans htop)
  by_cases hprime : J.IsPrime
  · have hKernelEq : RingHom.ker (aeval (fun l => ξ l / ξ b) : MvPolynomial (Fin (r + 1)) k →ₐ[k] K) ≤ J := hIndexJ ▸ le_sup_right
    have hStepError := hH (CoordinateFractionField J) (genericCoords J)
      (fun q hq => (aeval_generic_point_zero_iff_mem J q).2 (hKernelEq (RingHom.mem_ker.2 hq)))
      fun i => (aeval_generic_point_zero_iff_mem J _).2 (hIndexJ ▸ Ideal.mem_sup_left (Ideal.subset_span ⟨i, rfl⟩))
    obtain ⟨s₁, h₁, s₂, h₂, i, j, hM⟩ := exists_minor_of_trdeg_gap hρ Φ hb hXiAux2 hd J hKernelEq hStepError
    exact small_of_adjoin_jacobian_minor hρ Φ hb hXiAux2 hd hLocalAux2 τ (hIndexJ ▸ h₁) (hIndexJ ▸ h₂) i j (hIndexJ ▸ hM)
      (ih _ (hlt _ hM) (Option ι') _ (hLimit4 _) (hHReal _))
  · obtain ⟨f, g, hfg, hf, hg⟩ : ∃ f g, f * g ∈ J ∧ f ∉ J ∧ g ∉ J := by
      by_contra hcon
      push_neg at hcon
      exact hprime ⟨htop, fun {f g} h => or_iff_not_imp_left.2 (hcon f g h)⟩
    exact small_of_product_mem ξ b τ f g (hIndexJ ▸ hfg) (ih _ (hlt f hf) (Option ι') _ (hLimit4 f) (hHReal f))
      (ih _ (hlt g hg) (Option ι') _ (hLimit4 g) (hHReal g))

end LocalCodimensionTwoReduction

theorem derive_codimension_two_smallness : LocalCodimensionTwoReduction := by
  intro hLocalAux2 k _ _ r ι ρ hρ ω K _ _ o ξ Φ _ b hb hXiAux2 ι' _ τ hτ
  obtain ⟨d, hd⟩ := GenericFrameRigidity.exists_polynomial_derivations_of_empty_chart Φ hb
  exact LocalCodimensionTwoReduction.small_of_trdeg_add_two_le hρ Φ hb hXiAux2 hd hLocalAux2 _ ι' τ rfl fun L _ _ x hx h0 => hτ L x hx h0

end ArithmeticResults.LogCotangent2
