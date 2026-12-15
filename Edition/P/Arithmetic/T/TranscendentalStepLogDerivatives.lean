/- Reading edition
Develops monotonicity of size bounds and logarithmic derivative identities for products,
quotients and shifted ratios, then assembles them to prove the transcendental step
extension statement.
-/

module
public import P.Arithmetic.S.ShiftChainIterationAndJacobianBounds
public import P.Vojta.B.BoundedIntegerPolynomialClosure
public import P.Arithmetic.D.DifferentialIntegralityUnderAdjunction

@[expose] public section

noncomputable section
namespace ArithmeticCore.EffectiveTranscendence
open MvPolynomial ArithmeticCore.V.Vojta ArithmeticCore.EffectiveDerivationBounds

private theorem alg_of_size_mono3 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize2 g y x) : AlgOfSize2 g' y x := by
  obtain ⟨H, hH, ⟨hd, hc⟩, hx⟩ := hx
  exact ⟨H, hH, ⟨hd.trans h, hc.trans (Nat.pow_le_pow_right two_pos h)⟩, hx⟩

private theorem is_integral_of_mem_subalgebra10 {K : Type} [Field K] [CharZero K] {R : Subalgebra ℚ K} {x : K} (hx : x ∈ R) :
    IsIntegral R x :=
  isIntegral_algebraMap (x := (⟨x, hx⟩ : R))

section Bounded
variable {σ τ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}

private theorem bounded_mono2 (h : g ≤ g') (hP : Bounded2 g P) : Bounded2 g' P := (polynomial_bound_properties2 σ σ g g' P 0).1 h hP

private theorem bounded_X (i : σ) : Bounded2 1 (X i : MvPolynomial σ ℤ) := (polynomial_bound_properties2 σ σ 0 0 0 0).2.2.1 i

private theorem bounded_neg2 (hP : Bounded2 g P) : Bounded2 g (-P) := (polynomial_bound_properties2 σ σ g g P 0).2.2.2.2.1 hP

private theorem bounded_add2 (hP : Bounded2 g P) (hQ : Bounded2 g Q) : Bounded2 (g + 1) (P + Q) :=
  (polynomial_bound_properties2 σ σ g g P Q).2.2.2.2.2.1 hP hQ

private theorem bounded_mul63 (hP : Bounded2 g P) (hQ : Bounded2 g' Q) : Bounded2 (g + g') (P * Q) :=
  (polynomial_bound_properties2 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem bounded_rename56 (f : σ → τ) (hP : Bounded2 g P) : Bounded2 g (rename f P) :=
  (polynomial_bound_properties2 σ τ g g P 0).2.2.2.2.2.2.2.2.2.1 hP f

private theorem univariate_coefficient_bound_option_equiv {R : MvPolynomial (Option σ) ℤ} (hR : Bounded2 g R) :
    UnivariateCoefficientBound g (optionEquivLeft ℤ σ R) :=
  (polynomial_bound_properties2 σ σ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 R hR

end Bounded

section Size
variable {σ K : Type} [Field K]

private theorem alg_of_size_aeval_of_bounded6 (y : σ → K) {g : ℕ} {p : MvPolynomial σ ℤ} (hp : Bounded2 g p) :
    AlgOfSize2 (g + 2) y (aeval y p) := by
  refine ⟨X none - rename some p, fun h0 => ?_, ?_, ?_⟩
  · have e := congrArg (aeval fun o : Option σ => o.elim (aeval y p + 1) y) h0
    rw [map_sub, aeval_X, aeval_rename, map_zero] at e
    change aeval y p + 1 - aeval y p = 0 at e
    rw [add_sub_cancel_left] at e
    exact one_ne_zero e
  · rw [sub_eq_add_neg]
    exact bounded_add2 (bounded_mono2 (by omega) (bounded_X none))
      (bounded_neg2 (bounded_mono2 (by omega) (bounded_rename56 some hp)))
  · rw [map_sub, aeval_X, aeval_rename]
    change aeval y p - aeval y p = 0
    exact sub_self _

private theorem alg_of_size_of_quot_of_size2 {w : σ → K} {g : ℕ} {x : K} (hx : QuotOfSize2 g w x) :
    AlgOfSize2 (g + 2) w x := by
  obtain ⟨a, b, ha, hb, hNonneg6, hab⟩ := hx
  refine ⟨X none * rename some b - rename some a, fun h0 => hNonneg6 ?_, ?_, ?_⟩
  · have e := congrArg (aeval fun o : Option σ => o.elim (x + 1) w) h0
    rw [map_sub, map_mul, aeval_X, aeval_rename, aeval_rename, map_zero] at e
    change (x + 1) * aeval w b - aeval w a = 0 at e
    linear_combination e - hab
  · rw [sub_eq_add_neg]
    exact bounded_mono2 (by omega) (bounded_add2 (bounded_mul63 (bounded_X none) (bounded_rename56 some hb))
      (bounded_neg2 (bounded_mono2 (by omega) (bounded_rename56 some ha))))
  · rw [map_sub, map_mul, aeval_X, aeval_rename, aeval_rename]
    change x * aeval w b - aeval w a = 0
    rw [← hab]
    ring

private theorem aeval_eq_eval_option_equiv_left2 {γ : Type} (w : Option γ → K) (p : MvPolynomial (Option γ) ℤ) :
    aeval w p = ((optionEquivLeft ℤ γ p).map (aeval (w ∘ some)).toRingHom).eval (w none) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [optionEquivLeft_C]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => cases i <;> simp [hp, optionEquivLeft_X_none, optionEquivLeft_X_some]

private theorem aeval_ne_zero_of_algebraic_independent4 [CharZero K] {w : σ → K} (hw : AlgebraicIndependent ℚ w) {p : MvPolynomial σ ℤ}
    (hp : p ≠ 0) : aeval w p ≠ 0 := by
  intro h
  have h' : aeval w (map (algebraMap ℤ ℚ) p) = 0 := by rw [aeval_map_algebraMap]; exact h
  have h0 := (injective_iff_map_eq_zero (aeval w : MvPolynomial σ ℚ →ₐ[ℚ] K)).1 hw _ h'
  exact hp (map_injective (algebraMap ℤ ℚ) (algebraMap ℤ ℚ).injective_int (by rw [h0, map_zero]))

end Size

section Deriv
variable {K : Type} [Field K] [CharZero K] (D : Derivation ℚ K K)

private theorem log_deriv_mul {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    D (x * y) / (x * y) = D x / x + D y / y := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

private theorem deriv_div_eq_mul_log_deriv_sub {x y : K} (hy : y ≠ 0) : D (x / y) = x / y * (D x / x - D y / y) := by
  by_cases hx : x = 0
  · simp [hx]
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

private theorem log_deriv_div {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    D (x / y) / (x / y) = D x / x - D y / y := by
  rw [deriv_div_eq_mul_log_deriv_sub D hy, mul_div_cancel_left₀ _ (div_ne_zero hx hy)]

private theorem log_deriv_multiset_prod2 (s : Multiset K) (hs : ∀ x ∈ s, x ≠ 0) :
    s.prod ≠ 0 ∧ D s.prod / s.prod = (s.map fun x => D x / x).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    have hx := hs x (Multiset.mem_cons_self x s)
    obtain ⟨h0, h⟩ := ih fun z hz => hs z (Multiset.mem_cons_of_mem hz)
    refine ⟨by rw [Multiset.prod_cons]; exact mul_ne_zero hx h0, ?_⟩
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons, log_deriv_mul D hx h0, h]

private theorem log_deriv_shifted_ratio {t a b : K} {q : ℚ} (hD : D (t - a) = q • (t - a)) (hb : t - b ≠ 0) :
    D (t - b) / (t - b) = q * ((t - a) / (t - b)) + D (a - b) / (a - b) * (1 - (t - a) / (t - b)) := by
  have hsum : D (t - b) = q * (t - a) + D (a - b) := by
    rw [← Rat.smul_def, ← hD, ← map_add]
    congr 1
    ring
  by_cases hab : a - b = 0
  · have e : a = b := sub_eq_zero.mp hab
    subst e
    rw [hsum, sub_self, map_zero, add_zero, zero_div, zero_mul, add_zero]
    field_simp
  · rw [hsum]
    field_simp
    ring

end Deriv

theorem transcendental_step_extension2 : EffectiveTranscendence.TranscendentalStepExtension := by
  classical
  intro alg_of_size_finite_card_le2 a G G' hStep17 M γ ι _ _ _ _ O g c ξ R hc hR
  obtain ⟨hT, hG⟩ := hStep17
  have hIntegrable : ∀ i ≤ 99, G^[i] g ≤ G' g := fun i hi => (hT.iterate_mono_in_count hi le_rfl).trans (hG g)
  have hg1 : g + 1 ≤ G' g := (hT.add_le_iterate 1 g).trans (hIntegrable 1 (by omega))
  have hg2 : g + 2 ≤ G' g := (hT.add_le_iterate 2 g).trans (hIntegrable 2 (by omega))
  have hg3 : G (G (g + 1)) ≤ G' g :=
    (hT.growth_le_step (hT.growth_le_step (hT.add_le_iterate 1 g))).trans (hIntegrable 3 (by omega))
  set τ := c none
  set y : γ → M := c ∘ some
  have hy : AlgebraicIndependent ℚ y := hc.comp some (Option.some_injective γ)
  have hNonzero : ∀ {k : ℕ} {b : M}, AlgOfSize2 k y b → τ - b ≠ 0 := by
    intro k b hb h
    obtain ⟨H, hHNonneg, -, hErrorBound⟩ := hb
    have e : (fun o : Option γ => o.elim b y) = c := by
      funext o
      cases o with
      | none => exact (sub_eq_zero.mp h).symm
      | some j => rfl
    rw [e] at hErrorBound
    exact aeval_ne_zero_of_algebraic_independent4 hc hHNonneg hErrorBound
  set B : Set M := {b | AlgOfSize2 (g + 1) y b}
  have hFinite6 : B.Finite := (alg_of_size_finite_card_le2 M γ (g + 1) y hy).1
  have hZeroCase4 : (0 : M) ∈ B :=
    ⟨X none, X_ne_zero _, bounded_mono2 (by omega) (bounded_X none), by simp⟩
  obtain ⟨α, hAlphaAux4, hAlphaMin⟩ := Set.exists_min_image B (fun b => O.valuation (τ - b)) hFinite6 ⟨0, hZeroCase4⟩
  have hα0 : τ - α ≠ 0 := hNonzero hAlphaAux4
  have huMem2 : ∀ b ∈ B, (τ - α) / (τ - b) ∈ O := fun b hb => by
    rw [← O.valuation_le_one_iff, map_div₀]
    exact div_le_one_of_le₀ (hAlphaMin b hb) zero_le'
  have hsub : ∀ b ∈ B, AlgOfSize2 (G' g) y (α - b) := by
    intro b hb
    have am := hT.independence3 ⟨M, γ, y, hy⟩
    have hα' : AlgOfSize2 (G (g + 1)) y α := alg_of_size_mono3 (by have := hT.val_add_le (g + 1); omega) hAlphaAux4
    have hnb : AlgOfSize2 (G (g + 1)) y (-b) := (am (g + 1) b b hb hb).2.2.1
    rw [sub_eq_add_neg]
    exact alg_of_size_mono3 hg3 (am (G (g + 1)) α (-b) hα' hnb).1
  set Q : Set M := {s | QuotOfSize2 g c s ∧ s ∈ O}
  have hZeroFinite : Q.Finite :=
    (alg_of_size_finite_card_le2 M (Option γ) (g + 2) c hc).1.subset fun s hs => alg_of_size_of_quot_of_size2 hs.1
  set T : Set M := (fun b => (τ - α) / (τ - b)) '' B ∪ Q
  have hTfin : T.Finite := (hFinite6.image _).union hZeroFinite
  have hTMem9 : ∀ s ∈ T, s ∈ O := by
    rintro s (⟨b, hb, rfl⟩ | hs)
    · exact huMem2 b hb
    · exact hs.2
  obtain ⟨hRData, hIndepAux, -, hConstBound3⟩ := hR
  set R' : Subalgebra ℚ M := R ⊔ Algebra.adjoin ℚ T
  have hle : R ≤ R' := le_sup_left
  have hTR : ∀ s ∈ T, s ∈ R' := fun s hs => (le_sup_right : Algebra.adjoin ℚ T ≤ R') (Algebra.subset_adjoin hs)
  refine ⟨α, R', alg_of_size_mono3 hg1 hAlphaAux4, hRData.sup (by simpa using Subalgebra.fg_adjoin_finset (R := ℚ) hTfin.toFinset),
    ?_, fun s hs hsMem => hTR s (Or.inr ⟨hs, hsMem⟩), fun D hD => ?_⟩
  · let A : Subalgebra ℚ M := { O.toSubring with algebraMap_mem' := fun q => hIndepAux _ (R.algebraMap_mem q) }
    have hRA : R' ≤ A := sup_le (fun r hr => hIndepAux r hr) (Algebra.adjoin_le hTMem9)
    exact fun r hr => hRA hr
  obtain ⟨q, hq⟩ := hD none
  simp only [Option.elim] at hq
  obtain ⟨hIntegralR, hRLogDivVarpiBound⟩ := hConstBound3 D fun j => hD (some j)
  have hIntegral8 : ∀ r : ℚ, IsIntegral R' (r : M) := fun r =>
    is_integral_of_mem_subalgebra10 (R := R') (x := (r : M)) (by rw [← eq_ratCast (algebraMap ℚ M) r]; exact R'.algebraMap_mem r)
  have hlog : ∀ b ∈ B, IsIntegral R' (D (τ - b) / (τ - b)) := by
    intro b hb
    rw [log_deriv_shifted_ratio D hq (hNonzero hb)]
    have hu := is_integral_of_mem_subalgebra10 (hTR _ (Or.inl ⟨b, hb, rfl⟩))
    exact ((hIntegral8 q).mul hu).add
      ((is_integral_of_subalgebra_le hle (hRLogDivVarpiBound _ (hsub b hb))).mul (isIntegral_one.sub hu))
  have hEst : ∀ b ∈ B, IsIntegral R' (D ((τ - α) / (τ - b))) := by
    intro b hb
    rw [deriv_div_eq_mul_log_deriv_sub D (hNonzero hb), hq, Rat.smul_def, mul_div_cancel_right₀ _ hα0]
    exact (is_integral_of_mem_subalgebra10 (hTR _ (Or.inl ⟨b, hb, rfl⟩))).mul ((hIntegral8 q).sub (hlog b hb))
  have hPolyBound4 : ∀ p : MvPolynomial (Option γ) ℤ, Bounded2 g p → aeval c p ≠ 0 →
      IsIntegral R' (D (aeval c p) / aeval c p) := by
    intro p hp hp0
    set P : Polynomial M := (optionEquivLeft ℤ γ p).map (aeval y).toRingHom with hP
    have hRealization : aeval c p = P.eval τ := aeval_eq_eval_option_equiv_left2 c p
    have hP0 : P ≠ 0 := fun h => hp0 (by rw [hRealization, h, Polynomial.eval_zero])
    have hRoot5 : ∀ β ∈ P.roots, β ∈ B := fun β hβ =>
      alg_of_size_mono3 (Nat.le_succ g) ⟨p, fun h => hp0 (by rw [h, map_zero]), hp, by
        rw [aeval_eq_eval_option_equiv_left2]; exact (Polynomial.mem_roots hP0).1 hβ⟩
    have hfac : aeval c p = P.leadingCoeff * (P.roots.map fun β => τ - β).prod := by
      rw [hRealization]
      conv_lhs => rw [← Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
        (IsAlgClosed.card_roots_eq_natDegree (p := P))]
      simp [Polynomial.eval_multiset_prod, Multiset.map_map, Function.comp_def]
    have hCoeffNeZero : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
    have hlead : AlgOfSize2 (G' g) y P.leadingCoeff := by
      have e : P.leadingCoeff = aeval y ((optionEquivLeft ℤ γ p).coeff P.natDegree) := by
        rw [Polynomial.leadingCoeff, hP, Polynomial.coeff_map]
        rfl
      rw [e]
      exact alg_of_size_mono3 hg2 (alg_of_size_aeval_of_bounded6 y ((univariate_coefficient_bound_option_equiv hp).2 _))
    obtain ⟨hProd3, hProdBound⟩ := log_deriv_multiset_prod2 D (P.roots.map fun β => τ - β) (by
      intro x hx
      obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.1 hx
      exact hNonzero (hRoot5 β hβ))
    rw [hfac, log_deriv_mul D hCoeffNeZero hProd3, hProdBound, Multiset.map_map]
    refine (is_integral_of_subalgebra_le hle (hRLogDivVarpiBound _ hlead)).add
      (Multiset.sum_induction _ _ (fun _ _ => IsIntegral.add) isIntegral_zero ?_)
    intro x hx
    obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.1 hx
    exact hlog β (hRoot5 β hβ)
  have hquot : ∀ s, QuotOfSize2 g c s → IsIntegral R' (D s / s) := by
    rintro s ⟨p, p', hp, hp', hpPrimeNeZero, hs⟩
    by_cases hs0 : s = 0
    · rw [hs0, div_zero]
      exact isIntegral_zero
    have hp0 : aeval c p ≠ 0 := by rw [← hs]; exact mul_ne_zero hpPrimeNeZero hs0
    have e : s = aeval c p / aeval c p' := by rw [← hs]; field_simp
    rw [e, log_deriv_div D hp0 hpPrimeNeZero]
    exact (hPolyBound4 p hp hp0).sub (hPolyBound4 p' hp' hpPrimeNeZero)
  refine ⟨fun r hr => ?_, fun s hs => hquot s hs⟩
  have hr' : r ∈ Algebra.adjoin ℚ ((R : Set M) ∪ T) := by
    rwa [Algebra.adjoin_union, Algebra.adjoin_eq]
  refine (integral_and_deriv_of_mem_adjoin R' D _ ?_ r hr').2
  rintro s (hs | hs)
  · exact ⟨is_integral_of_mem_subalgebra10 (hle hs), is_integral_of_subalgebra_le hle (hIntegralR s hs)⟩
  refine ⟨is_integral_of_mem_subalgebra10 (hTR s hs), ?_⟩
  rcases hs with ⟨b, hb, rfl⟩ | ⟨hsq, hsMem⟩
  · exact hEst b hb
  · by_cases hs0 : s = 0
    · rw [hs0, map_zero]
      exact isIntegral_zero
    have e : D s = s * (D s / s) := by field_simp
    rw [e]
    exact (is_integral_of_mem_subalgebra10 (hTR s (Or.inr ⟨hsq, hsMem⟩))).mul (hquot s hsq)

end ArithmeticCore.EffectiveTranscendence
