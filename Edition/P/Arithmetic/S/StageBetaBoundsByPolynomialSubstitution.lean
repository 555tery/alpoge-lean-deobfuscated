/- Reading edition
Combines elimination and auxiliary estimates with bounds for polynomial substitution,
differentiation and removal of trailing powers to control stage beta coefficients.
-/

module
public import P.Arithmetic.E.EffectiveEliminationStatements
public import P.Vojta.B.BoundedIntegerPolynomialClosure
public import P.Vojta.G.GrowthIterationAndJumpClosure

@[expose] public section

noncomputable section

namespace ArithmeticCore.FrobeniusProjectiveFiltration.Vojta
open MvPolynomial ArithmeticCore.V.Vojta
open Fintype (card)

section Laws
variable {σ τ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}

private theorem bounded_mono170 (h : g ≤ g') (hP : Bounded2 g P) : Bounded2 g' P :=
  (polynomial_bound_properties2 σ σ g g' P P).1 h hP

private theorem bounded_zero : Bounded2 g (0 : MvPolynomial σ ℤ) :=
  (polynomial_bound_properties2 σ σ g g 0 0).2.1

private theorem bounded_one : Bounded2 g (1 : MvPolynomial σ ℤ) := by
  simpa using (polynomial_bound_properties2 σ σ g g 0 0).2.2.2.1 1 Nat.one_le_two_pow

private theorem bounded_X (hg : 1 ≤ g) (i : σ) : Bounded2 g (X i : MvPolynomial σ ℤ) :=
  bounded_mono170 hg ((polynomial_bound_properties2 σ σ g g 0 0).2.2.1 i)

private theorem bounded_neg2 (hP : Bounded2 g P) : Bounded2 g (-P) :=
  (polynomial_bound_properties2 σ σ g g P P).2.2.2.2.1 hP

private theorem bounded_mul43 (hP : Bounded2 g P) (hQ : Bounded2 g' Q) : Bounded2 (g + g') (P * Q) :=
  (polynomial_bound_properties2 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem bounded_pow (hP : Bounded2 g P) (k : ℕ) : Bounded2 (k * g) (P ^ k) :=
  (polynomial_bound_properties2 σ σ g g P P).2.2.2.2.2.2.2.1 hP k

private theorem bounded_rename39 (f : σ → τ) (hP : Bounded2 g P) : Bounded2 g (rename f P) :=
  (polynomial_bound_properties2 σ τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f

private theorem bounded_aeval (hP : Bounded2 g P) (f : σ → MvPolynomial τ ℤ)
    (hf : ∀ i, Bounded2 g' (f i)) : Bounded2 (g + g * g') (aeval f P) :=
  (polynomial_bound_properties2 σ τ g g' P P).2.2.2.2.2.2.2.2.2.2.2.1 hP f hf

private theorem bounded_sum18 (s : Finset τ) (f : τ → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, Bounded2 g (f i)) : Bounded2 (g + s.card) (∑ i ∈ s, f i) :=
  ((polynomial_bound_properties2 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f hf).1

private theorem bounded_prod19 (s : Finset τ) (f : τ → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, Bounded2 g (f i)) : Bounded2 (s.card * g) (∏ i ∈ s, f i) :=
  ((polynomial_bound_properties2 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f hf).2

end Laws

section RationalFunctions2
variable {σ τ : Type}

private theorem univariate_coefficient_bound_derivative6 {b : ℕ} {ν : Polynomial (MvPolynomial σ ℤ)}
    (h : UnivariateCoefficientBound b ν) : UnivariateCoefficientBound (2 * b) (Polynomial.derivative ν) := by
  refine ⟨(Polynomial.natDegree_derivative_le ν).trans (by have := h.1; omega), fun k => ?_⟩
  rw [Polynomial.coeff_derivative]
  by_cases hk : k + 1 ≤ ν.natDegree
  · have hC : Bounded2 b (C ((k + 1 : ℕ) : ℤ) : MvPolynomial σ ℤ) :=
      (polynomial_bound_properties2 σ σ b b 0 0).2.2.2.1 _ (by
        rw [Int.natAbs_natCast]; exact (hk.trans h.1).trans Nat.lt_two_pow_self.le)
    simpa [two_mul] using bounded_mul43 (h.2 (k + 1)) hC
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
    exact bounded_zero

private theorem univariate_bound_X_sub_C {b : ℕ} {r : MvPolynomial σ ℤ} (hb : 1 ≤ b) (hr : Bounded2 b r) :
    UnivariateCoefficientBound b (Polynomial.X - Polynomial.C r) := by
  refine ⟨(Polynomial.natDegree_X_sub_C_le r).trans hb, fun k => ?_⟩
  rcases k with _ | _ | k
  · simpa using bounded_neg2 hr
  · simpa using (bounded_one : Bounded2 b (1 : MvPolynomial σ ℤ))
  · simpa [Polynomial.coeff_X, Polynomial.coeff_C] using
      (bounded_zero : Bounded2 b (0 : MvPolynomial σ ℤ))

private theorem bounded_specialized_eval {ι : Type} {b : ℕ} {ν : Polynomial (MvPolynomial τ ℤ)}
    (hν : UnivariateCoefficientBound b ν) {a : τ → MvPolynomial ι ℤ} (ha : ∀ i, Bounded2 b (a i))
    {y : MvPolynomial ι ℤ} (hy : Bounded2 b y) : Bounded2 ((b + 2) ^ 3) (evalNested a y ν) := by
  unfold evalNested
  rw [Polynomial.eval₂_eq_sum_range]
  refine bounded_mono170 ?_ (bounded_sum18 _ _ fun k hk =>
    bounded_mono170 (g' := b + b * b + b * b) ?_ (bounded_mul43 (bounded_aeval (hν.2 k) a ha)
      (bounded_pow hy k)))
  · have := hν.1
    simp only [Finset.card_range]
    nlinarith
  · have := (Finset.mem_range.1 hk).trans_le (Nat.succ_le_succ hν.1)
    have : k * b ≤ b * b := Nat.mul_le_mul_right b (by omega)
    omega

private theorem aeval_specialized_eval {ι R : Type} [CommRing R] (x : ι → R) (a : τ → MvPolynomial ι ℤ)
    (y : MvPolynomial ι ℤ) (ν : Polynomial (MvPolynomial τ ℤ)) :
    aeval x (evalNested a y ν) = evalNested (fun i => aeval x (a i)) (aeval x y) ν := by
  unfold evalNested
  rw [← AlgHom.coe_toRingHom, Polynomial.hom_eval₂]
  congr 1
  ext <;> simp

private theorem specialized_eval_X_pow_mul {R : Type} [CommRing R] (w : τ → R) (z : R) (r : ℕ)
    (χ : Polynomial (MvPolynomial τ ℤ)) :
    evalNested w z (Polynomial.X ^ r * χ) = z ^ r * evalNested w z χ := by
  simp [evalNested]

private theorem factor_out_trailing_power {R : Type} [CommRing R] [IsDomain R] (p : Polynomial R)
    (hp : p ≠ 0) :
    ∃ p' : Polynomial R, p = Polynomial.X ^ p.natTrailingDegree * p' ∧ p'.coeff 0 ≠ 0 ∧
      p'.natDegree ≤ p.natDegree ∧ ∀ k, p'.coeff k = p.coeff (k + p.natTrailingDegree) := by
  set r := p.natTrailingDegree
  obtain ⟨p', hp'⟩ := Polynomial.X_pow_dvd_iff.2 fun d hd =>
    Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (p := p) hd
  have hc : ∀ k, p'.coeff k = p.coeff (k + r) := fun k => by
    rw [hp', Polynomial.coeff_X_pow_mul]
  have h0 : p' ≠ 0 := by rintro rfl; exact hp (by simpa using hp')
  refine ⟨p', hp', ?_, ?_, hc⟩
  · rw [hc, zero_add]
    exact Polynomial.trailingCoeff_nonzero_iff_nonzero.2 hp
  · conv_rhs => rw [hp']
    rw [Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) h0]
    omega

end RationalFunctions2

theorem stage_beta_coefficient_bound_reduction : PresentationDichotomyOfElimination := by
  intro G G' hG hDet hGSize hFewOpt ι F _ _ _ _ g S D t T hι hS hD hSt hDNe hRoot
  classical
  set w : T → F := fun i => t i
  choose ν hDegLe71 hMonic68 hNuLogBound hNuVal hEvalX2 using fun l : {l // l ∉ T} => hGSize T F g w (t l) (hRoot l.1 l.2)
  have hlc : ∀ l, (ν l).leadingCoeff ≠ 0 := fun l h => hNuLogBound l (by rw [h, map_zero])
  obtain ⟨s, hs, hsS⟩ := hFewOpt ι g hι
  set Q := s.filter (· ∈ S)
  have hSubQ : ∀ q, q ∈ S → q ∈ Q := fun q h => Finset.mem_filter.2 ⟨hsS q (hS q h), h⟩
  let split : ι → {l // l ∉ T} ⊕ T := fun l => if h : l ∈ T then .inr ⟨l, h⟩ else .inl ⟨l, h⟩
  have hsplit : ∀ {R : Type} (x : ι → R),
      Sum.elim (fun l : {l // l ∉ T} => x l) (fun i : T => x i) ∘ split = x := by
    intro R x; funext l; simp only [Function.comp, split]; split_ifs <;> rfl
  have hgLeG : g ≤ G g := (hG.1.lowerTail g).le
  have hβ : card {l // l ∉ T} ≤ g := (Fintype.card_subtype_le _).trans hι
  choose χ e hEvaluation hLeadCoeff6 hRoot30 using fun q : Q => hDet T {l // l ∉ T} (G g) ν
    (Polynomial.X - Polynomial.C (rename split q.1)) (hβ.trans hgLeG) (fun l => ⟨hDegLe71 l, hMonic68 l⟩)
    (univariate_bound_X_sub_C (by have := hG.1.lowerTail g; omega)
      (bounded_mono170 hgLeG (bounded_rename39 split (hS q.1 (Finset.mem_filter.1 q.2).2))))
    (Polynomial.monic_X_sub_C _)
  have hChiNe : ∀ q, χ q ≠ 0 := fun q h => by
    have := hLeadCoeff6 q
    rw [h, Polynomial.leadingCoeff_zero] at this
    exact pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun l _ => hlc l) this.symm
  choose χ' hExpansion12 hDerivNonneg hStepLe8 hCoeffEq18 using fun q => factor_out_trailing_power (χ q) (hChiNe q)
  by_cases hex : ∃ q, aeval w ((χ' q).coeff 0) = 0
  · obtain ⟨q, hq⟩ := hex
    refine .inr ⟨_, hDerivNonneg q, bounded_mono170 (hG.le (i := 2) le_rfl (by norm_num)) ?_, hq⟩
    rw [hCoeffEq18]
    exact (hEvaluation q).2 _
  simp only [not_exists] at hex
  have hrel : ∀ {R : Type} [CommRing R] (x : ι → R) (l : {l // l ∉ T}),
      aeval x (evalNested (fun i : T => X i.1) (X l.1) (ν l)) =
        evalNested (fun i : T => x i) (x l) (ν l) :=
    fun x l => by rw [aeval_specialized_eval]; simp only [aeval_X]
  let f : Q → MvPolynomial ι ℤ := fun q => evalNested (fun i : T => X i.1) q.1 (χ' q)
  let baseData : AlgebraicPresentation ι := ⟨T, ν, 0⟩
  refine .inl ⟨⟨T, ν, D * baseData.lead * baseData.derivativeProduct * ∏ q, f q⟩, ?_, ?_⟩
  · have hGLeGBig : G g ≤ G' g := hG.le (i := 1) le_rfl (by norm_num)
    refine ⟨hG.le (i := 0) hι (by norm_num), fun l => ⟨(hDegLe71 l).1.trans hGLeGBig,
      fun k => bounded_mono170 hGLeGBig ((hDegLe71 l).2 k)⟩, hMonic68, ?_, (dvd_mul_left _ _).mul_right _,
      ((dvd_mul_left _ _).mul_right _).mul_right _⟩
    have h1 : 1 ≤ 2 * G g := by have := hG.1.lowerTail g; omega
    have h2 : g ≤ G (G g) := hgLeG.trans (hG.1.lowerTail _).le
    have hlead : Bounded2 (card {l // l ∉ T} * G g) baseData.lead := by
      have := bounded_prod19 Finset.univ _ fun l _ =>
        bounded_rename39 Subtype.val ((hDegLe71 l).2 (ν l).natDegree)
      rwa [Finset.card_univ] at this
    have hLeadBound : Bounded2 (card {l // l ∉ T} * (2 * G g + 2) ^ 3) baseData.derivativeProduct := by
      have := bounded_prod19 Finset.univ _ fun l _ =>
        bounded_specialized_eval (univariate_coefficient_bound_derivative6 (hDegLe71 l)) (fun i => bounded_X (σ := ι) h1 i.1)
          (bounded_X h1 l.1)
      rwa [Finset.card_univ] at this
    have hProdBound : Bounded2 (Q.card * (G (G g) + 2) ^ 3) (∏ q, f q) := by
      have := bounded_prod19 Finset.univ f fun q _ => bounded_specialized_eval
        ⟨(hStepLe8 q).trans (hEvaluation q).1, fun k => by rw [hCoeffEq18]; exact (hEvaluation q).2 _⟩
        (fun i => bounded_X (σ := ι) (by have := hG.1.lowerTail (G g); omega) i.1)
        (bounded_mono170 h2 (hS q.1 (Finset.mem_filter.1 q.2).2))
      rwa [Finset.card_univ, Fintype.card_coe] at this
    refine bounded_mono170 (hG.le (i := 5) ?_ (by norm_num))
      (bounded_mul43 (bounded_mul43 (bounded_mul43 hD hlead) hLeadBound) hProdBound)
    set K := G^[3] g
    have hGBound := hG.1.thousand_le_iterate g
    have hA : (2 * G g + 2) ^ 3 ≤ K := hG.1.mul_le_next_iterate2 (i := 2)
      (by have : G g + G g ≤ G^[2] g := hG.1.val_add_le (i := 1) le_rfl le_rfl; omega)
      (by omega)
    have hB : (G (G g) + 2) ^ 3 ≤ K := hG.1.mul_le_next_iterate2 (i := 2) le_rfl (by omega)
    have hgLeK : g ≤ K := hG.1.le_growth_iterate 3 g
    have hGK : G g ≤ K := hG.1.iterate_growth_le_tower (i := 1) (by norm_num) le_rfl
    have hQCardLe : Q.card ≤ K := (Finset.card_filter_le _ _).trans (hs.trans hGK)
    have hFourKSq : 4 * (K * K) ≤ G^[5] g :=
      hG.1.val_prod_le_add (hG.1.up (le_trans (by norm_num) hGBound) (by norm_num)) (hG.1.val_prod_le_add le_rfl le_rfl)
    have := Nat.le_mul_self K
    have := Nat.mul_le_mul (hβ.trans hgLeK) hGK
    have := Nat.mul_le_mul (hβ.trans hgLeK) hA
    have := Nat.mul_le_mul hQCardLe hB
    omega
  · refine ⟨?_, ?_, ((dvd_mul_right D _).mul_right _).mul_right _, ?_⟩
    · rintro _ ⟨l, rfl⟩
      exact (hrel t l).trans (hNuVal l)
    · simp only [map_mul]
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero hDNe ?_) ?_) ?_
      · change aeval t (∏ l, rename Subtype.val (ν l).leadingCoeff) ≠ 0
        rw [map_prod]
        exact Finset.prod_ne_zero_iff.2 fun l _ => by rw [aeval_rename]; exact hNuLogBound l
      · change aeval t (∏ l, evalNested (fun i : T => X i.1) (X l.1)
          (Polynomial.derivative (ν l))) ≠ 0
        rw [map_prod]
        exact Finset.prod_ne_zero_iff.2 fun l _ => by
          rw [aeval_specialized_eval]; simpa only [aeval_X] using hEvalX2 l
      · rw [map_prod]
        refine Finset.prod_ne_zero_iff.2 fun q _ => ?_
        change aeval t (evalNested _ q.1 (χ' q)) ≠ 0
        rw [aeval_specialized_eval, hSt q.1 (Finset.mem_filter.1 q.2).2]
        simp only [aeval_X]
        rw [evalNested, Polynomial.eval₂_at_zero]
        exact hex q
    · intro R _ _ x hx hE q hq
      let q' : Q := ⟨q, hSubQ q hq⟩
      rw [map_mul, map_prod] at hE
      have hf := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hE) q' (Finset.mem_univ _)
      have hz := hRoot30 q' R (fun i : T => x i) (fun l => x l) (aeval x q)
        (fun l => (hrel x l).symm.trans (hx _ ⟨l, rfl⟩)) (by
          simp only [evalNested, AlgHom.toRingHom_eq_coe, Polynomial.eval₂_sub, Polynomial.eval₂_X,
            Polynomial.eval₂_C, RingHom.coe_coe, aeval_rename, hsplit]
          exact sub_self _)
      rw [hExpansion12 q', specialized_eval_X_pow_mul] at hz
      rw [aeval_specialized_eval] at hf
      simp only [aeval_X] at hf
      exact eq_zero_of_pow_eq_zero ((mul_eq_zero.1 hz).resolve_right hf)

end ArithmeticCore.FrobeniusProjectiveFiltration.Vojta
