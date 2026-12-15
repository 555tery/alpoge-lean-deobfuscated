/- Reading edition
Develops multiplication rules for weighted Witt polynomial spaces and derives bounded
membership after adjoining a generator congruent to one plus a product.
-/

import P.Arithmetic.P.PolynomialBoundsAndJacobianModels

section

noncomputable section
namespace ArithmeticCore.UniformSelection.HeightDescent
open ArithmeticCore ArithmeticCore.UniformSelection.Core MvPolynomial NumberField IsDedekindDomain

namespace HeightBoundAssembly2

theorem eq_inv_or_neg_inv_of_mul_sq_eq_one {L : Type} [Field L] {a b : L} (h : (a * b) ^ 2 = 1) : a = b⁻¹ ∨ a = -b⁻¹ := by
  rcases mul_self_eq_one_iff.1 ((sq (a * b)).symm.trans h) with h | h
  · exact .inl (eq_inv_of_mul_eq_one_left h)
  · exact .inr (neg_eq_iff_eq_neg.1 (eq_inv_of_mul_eq_one_left (by rw [neg_mul, h, neg_neg])))

theorem normalized_valuation_neg_of_mul_sq_eq_one {L : Type} [Field L] [NumberField L] (w : pairConsistencyIndicator L) (q : ℕ) {a b : L}
    (h : (a * b) ^ 2 = 1) :
    normalizedValue2 w q a = -normalizedValue2 w q b := by
  have : w.valuation L a = (w.valuation L b)⁻¹ := by
    rcases eq_inv_or_neg_inv_of_mul_sq_eq_one h with rfl | rfl <;> simp
  rw [normalizedValue2, normalizedValue2, ord2, this, WithZero.log_inv, ← neg_div, ord2, ord2]
  push_cast
  rfl

theorem log_norm_eq_neg_of_mul_sq_eq_one {L : Type} [Field L] (τ : L →+* ℂ) {a b : L} (h : (a * b) ^ 2 = 1) :
    Real.log ‖τ a‖ = -Real.log ‖τ b‖ := by
  rcases eq_inv_or_neg_inv_of_mul_sq_eq_one h with rfl | rfl <;> simp

theorem valuation_pow_eq_one_iff {L : Type} [Field L] [NumberField L] (w : pairConsistencyIndicator L) (y : L) {N : ℕ}
    (hN : N ≠ 0) :
    w.valuation L (y ^ N) = 1 ↔ w.valuation L y = 1 := by
  rw [map_pow]
  exact ⟨fun h => le_antisymm ((pow_le_one_iff hN).1 h.le) ((one_le_pow_iff hN).1 h.ge),
      fun h => by rw [h, one_pow]⟩

theorem exponent_le_vanishing_bound {s b n c : ℕ} {J Y : ℝ} (hs : 0 < s) (hsb : s ≤ b) (hc : c ≤ b)
    (hn : 2 * (n + 2) ≤ b)
    (hY : J / (n + 2) ≤ Y) (hIndexJ : 100 * ((b : ℝ) + 1) ^ 5 ≤ J) : J / b ≤
        s * Y - 4 * (s + 1) * (c + 1) ^ 2 := by
  have hBPos : (0 : ℝ) < b := Nat.cast_pos.2 (by omega)
  have hJNonneg : 0 ≤ J := le_trans (by positivity) hIndexJ
  have h1 : 2 * (J / b) ≤ J / (n + 2) := by
    rw [← mul_div_assoc, div_le_div_iff₀ hBPos (by positivity)]
    have : (2 * (n + 2) : ℝ) ≤ b := by exact_mod_cast hn
    nlinarith
  have approxPoint : 0 ≤ Y := le_trans (by positivity) hY
  have h2 : Y ≤ s * Y := le_mul_of_one_le_left approxPoint (Nat.one_le_cast.2 hs)
  have h3 : 4 * ((s : ℝ) + 1) * (c + 1) ^ 2 ≤ 4 * (b + 1) * (b + 1) ^ 2 := by gcongr
  have h4 : 4 * ((b : ℝ) + 1) * (b + 1) ^ 2 ≤ J / b := by
    rw [le_div_iff₀ hBPos]
    refine le_trans ?_ hIndexJ
    have : (0 : ℝ) ≤ (b + 1) ^ 3 := by positivity
    nlinarith [mul_nonneg this (sq_nonneg (b : ℝ)), mul_nonneg this hBPos.le]
  linarith

variable {d : ℕ} {G : ℕ → ℕ} {dyadicThreshold : ℕ → ℕ → ℕ} {F : Type} [Field F] [NumberField F] {x₀ : F}

theorem small_aux_polynomial_or_height_bound (hH : RestrictedCoordinateHeightBound G) (hS : SmallRelationOrModel G) (hW : TranslationBoundOfModelEstimates d G dyadicThreshold) (hP : GlobalOrbitDeterminantBound)
    (hF : OrbitValueInvariance)
    (hd : Module.finrank ℚ F = d) (h0 : x₀ ≠ 0) (h1 : x₀ ≠ 1) {X b s r m n : ℕ}
    (S₀ : SumProductState X b s r (lmulCharpolyCoeffs d x₀))
    (hsr : s + r = d) (hs : 0 < s) (hX : 2 ≤ X) (hb : d ≤ b) (hG : b ≤ G b) (hn : 2 * (n + 2) ≤ b)
    (hY : StatementData.ht x₀ / (n + 2) ≤ StatementData.ht x₀ - StatementData.logarithmicRadical2 x₀ - Real.log |(discr F : ℝ)| / d)
    (hIndexJ : 100 * ((G b : ℝ) + 1) ^ 5 ≤ StatementData.ht x₀) (hLogLe20 : Real.log X ≤ StatementData.ht x₀)
    (ht : dyadicThreshold (G b) m * Real.log X ≤ StatementData.ht x₀) :
    HasBoundedRelation X (G b) S₀.leftCoordinates2 ∨ IsTranslationBound (G (G b)) m (StatementData.ht x₀) S₀.leftCoordinates2 := by
  refine (hS X b s r d F x₀ S₀ hd hsr h0 h1 hX hb hs).imp_right ?_
  rintro ⟨L, _, _, _, σ, ζ, ϑ, g, A, S, 𝓜, hModel, hat, hgen, hAux, hfr⟩
  obtain ⟨w, H, τ, hwSpec, hq, hi, -, hsum⟩ := hP L F σ x₀ ζ g A hd hgen hAux
  choose β π hβ hph using fun q => hfr (H q) (hq q).2.1
  obtain ⟨βi, -, -, hBetaSpec⟩ := hfr hwSpec hi
  refine hW s S 𝓜 X (G b) m _ _ L ϑ w β τ βi hs (by omega) (hb.trans hG) hX hModel ht hat
    (hH X b s r d F x₀ S₀ hd hX hb hLogLe20) (fun q => ⟨(hq q).1, fun hlt i h hh => ?_⟩) ?_
  · obtain ⟨γ, ρ, hγ, hact, hRhoSpec⟩ := (hq q).2.2.2.2 (hat.card.trans_lt hlt)
    rw [hβ]
    have fix : γ ∈ MulAction.stabilizer (L ≃ₐ[ℚ] L) ((H q (π q i)).val ζ fun i => σ i x₀) :=
      hF L ζ _ γ _ hgen.prim ((hq q).2.2.1 _) (by rwa [hRhoSpec])
    exact (Subgroup.zpowers_le.2 fix (hγ.2 h hh) :)
  · have eps : ∀ q, 𝓜.firstErrorBound Empty.elim S₀.leftCoordinates2 ϑ (w q) (β q) =
        nonunitBaseIndicator ζ (fun i => σ i x₀) (w q) (H q) := fun q => by
      rw [ImportedModel.firstErrorBound, nonunitBaseIndicator]
      refine if_congr ?_ rfl rfl
      simp only [hβ, OrbitIndex.val, valuation_pow_eq_one_iff _ _ d.factorial_ne_zero]
      exact (π q).forall_congr_right (q :=
          fun a => (w q).valuation L ((H q a).base_proof ζ fun i => σ i x₀) = 1)
    simp only [fun q => normalized_valuation_neg_of_mul_sq_eq_one (w q) (q : Nat.Primes) (hph q), eps, log_norm_eq_neg_of_mul_sq_eq_one τ hBetaSpec,
        sub_neg_eq_add]
    exact (exponent_le_vanishing_bound hs (by omega) hat.card (hn.trans hG) hY hIndexJ).trans hsum

end HeightBoundAssembly2
open HeightBoundAssembly2

end ArithmeticCore.UniformSelection.HeightDescent

end

end

section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.UniformSelection.IntegralCoefficientBound
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem weight_at_most_mono9 {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') : weightAtMost p dep K ω γ ≤ weightAtMost p dep K ω γ' :=
  fun _ hQ => mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 hQ a ha).trans h

theorem one_mem_weightAtMost6 {ω : ι → ℝ} {γ : ℝ} (h : 0 ≤ γ) : (1 : CoordPolynomial K dep) ∈ weightAtMost p dep K ω γ := by
  have h0 : (1 : CoordPolynomial K dep) ∈ weightAtMost p dep K ω 0 := by
    simpa using pow_mem_weight_le (p := p) (ω := ω) (γ := 0) (Q := (0 : CoordPolynomial K dep)) (zero_mem _) 0
  exact weight_at_most_mono9 h h0

theorem mem_mul_of_le {M M' N N' : Submodule K (CoordPolynomial K dep)} (hM : M ≤ M') (hN : N ≤ N') {x : CoordPolynomial K dep}
    (hx : x ∈ M * N) : x ∈ M' * N' :=
  (mul_le_mul' hM hN : M * N ≤ M' * N') hx

theorem weightAtMost_mul_le {ω : ι → ℝ} (γ γ' : ℝ) :
    weightAtMost p dep K ω γ * weightAtMost p dep K ω γ' ≤ weightAtMost p dep K ω (γ + γ') :=
  Submodule.mul_le.2 fun _ hQ _ hR => mul_mem_weightAtMost hQ hR

theorem mul_mem_submodule_mul_weight_at_most6 {ω : ι → ℝ} {M : Submodule K (CoordPolynomial K dep)} {s t : ℝ} {x y : CoordPolynomial K dep}
    (hx : x ∈ M * weightAtMost p dep K ω s) (hy : y ∈ weightAtMost p dep K ω t) :
        x * y ∈ M * weightAtMost p dep K ω (s + t) := by
  have := Submodule.mul_mem_mul hx hy
  rw [mul_assoc M] at this
  exact mem_mul_of_le le_rfl (weightAtMost_mul_le s t) this

theorem mem_mul_weightAtMost_mono {ω : ι → ℝ} {M M' : Submodule K (CoordPolynomial K dep)} {s s' : ℝ} {x : CoordPolynomial K dep}
    (hM : M ≤ M') (hs : s ≤ s') (hx : x ∈ M * weightAtMost p dep K ω s) : x ∈ M' * weightAtMost p dep K ω s' :=
  mem_mul_of_le hM (weight_at_most_mono9 hs) hx

theorem mem_mul_weightAtMost_of_mem3 {ω : ι → ℝ} {M : Submodule K (CoordPolynomial K dep)} {s : ℝ} (hs : 0 ≤ s)
    {x : CoordPolynomial K dep}
    (hx : x ∈ M) : x ∈ M * weightAtMost p dep K ω s := by
  have h := Submodule.mul_mem_mul hx (one_mem_weightAtMost6 (p := p) (dep := dep) (K := K) (ω := ω) hs)
  rwa [mul_one] at h

theorem mem_span_sup_mul_of_product_bound {N M : Submodule K (CoordPolynomial K dep)} (hNM : N ≤ M) {v a g Y : CoordPolynomial K dep}
    {k q s b : ℝ} (hWitness : v - (1 + a * g) ∈ N * weightAtMost p dep K 1 k) (ha : a ∈ weightAtMost p dep K 1 1)
    (hY : Y ∈ weightAtMost p dep K 1 q) (hYBound4 : g * Y ∈ M * weightAtMost p dep K 1 s) (hq : q ≤ b) (hs : s + 1 ≤ b)
    (hKQLe : k + q ≤ b) : Y ∈ (Submodule.span K {v} ⊔ M) * weightAtMost p dep K 1 b := by
  have e : Y = v * Y - (g * Y) * a - (v - (1 + a * g)) * Y := by ring
  rw [e]
  refine sub_mem (sub_mem ?_ ?_) ?_
  · exact mem_mul_of_le le_sup_left (weight_at_most_mono9 hq)
      (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self v) hY)
  · exact mem_mul_weightAtMost_mono le_sup_right hs (mul_mem_submodule_mul_weight_at_most6 hYBound4 ha)
  · exact mem_mul_weightAtMost_mono (hNM.trans le_sup_right) hKQLe (mul_mem_submodule_mul_weight_at_most6 hWitness hY)
end

section slot_optional_label_card_le
variable {φ R : Type} [One R] (v : R) (u : φ → R) (f : φ)
end slot_optional_label_card_le

theorem mem_null_succ5 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ φ : Type} {n k : ℕ}
    {r : CoordinateFamily p κ (CoordPolynomial K fun _ : ι => n)} {τ : ι → ℝ} {γ : ℕ → ℝ}
    {U : ℕ → φ → CoordPolynomial K fun _ : ι => n} {j : ℕ}
    {x : CoordPolynomial K fun _ : ι => n} (h1 : x ∈ weightAtMost p _ K 1 k) (h2 : x ∈ weightAtMost p _ K τ (γ j))
    (h3 : ∀ f, x ∈ (Submodule.span K {U j f} ⊔ relationSpace p K n k r ⊔ null p K n k r τ γ U j) * weightAtMost p _
        K 1 k) :
    x ∈ null p K n k r τ γ U (j + 1) := by
  rw [null]
  exact Submodule.mem_sup_right (Submodule.mem_inf.2
      ⟨Submodule.mem_inf.2 ⟨h1, h2⟩, (Submodule.mem_iInf _).2 h3⟩)

theorem relationSpace_mono9 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ : Type} {n k k' : ℕ}
    (hk : k ≤ k')
    (r : CoordinateFamily p κ (CoordPolynomial K fun _ : ι => n)) : relationSpace p K n k r ≤ relationSpace p K n k' r :=
  Submodule.map_mono (inf_le_inf_left _ (weight_at_most_mono9 (Nat.cast_le.2 hk)))

end ArithmeticCore.UniformSelection.IntegralCoefficientBound

end

end
