/- Reading edition
Uses localization and polynomial degree estimates to construct bounded inverse identities
for a distinguished coordinate and a polynomial evaluated at normalized coordinates.
-/

import P.Arithmetic.W.WittStageChainsAndArithmeticReductions
import P.Arithmetic.P.PolynomialDivisibilityExponentBound

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial ArithmeticCore.V
open ArithmeticCore.V.Vojta (Bounded2)

private theorem totalDegree_prod_pow_le {σ τ F : Type} [Field F]
    (ψ : σ → MvPolynomial τ F) {k : ℕ}
    (hψ : ∀ i, (ψ i).totalDegree ≤ k) (s : σ →₀ ℕ) :
    (∏ i ∈ s.support, ψ i ^ s i).totalDegree ≤ (s.sum fun _ e => e) * k := by
  refine (totalDegree_finsetProd _ _).trans ?_
  rw [Finsupp.sum, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ =>
    (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hψ i))

private theorem dvd_pow_of_isUnit_in_localization_away {A : Type} [CommRing A] [IsDomain A]
    {d a : A} (hd : d ≠ 0) (h : IsUnit (algebraMap A (Localization.Away d) a)) :
    ∃ n : ℕ, a ∣ d ^ n := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨⟨r, s⟩, hrs⟩ :=
    IsLocalization.surj (Submonoid.powers d) (↑u⁻¹ : Localization.Away d)
  obtain ⟨n, hn⟩ := (Submonoid.mem_powers_iff _ _).mp s.2
  refine ⟨n, r, IsLocalization.injective (Localization.Away d)
    (powers_le_nonZeroDivisors_of_noZeroDivisors hd) ?_⟩
  simp only at hrs
  rw [hn, map_mul, ← hrs, ← hu, ← mul_assoc, Units.mul_inv, one_mul]

private theorem ringHom_eval2_eq_evalParamsVars {α β τ F T : Type} [Field F] [CommRing T]
    (p : MvPolynomial (α ⊕ β) ℤ) (ψ : α ⊕ β → MvPolynomial τ F) (k : MvPolynomial τ F →+* T) :
    k (eval₂ ((C : F →+* MvPolynomial τ F).comp (Int.castRingHom F)) ψ p) =
      evaluationHom2 (fun a => k (ψ (.inl a))) (fun b => k (ψ (.inr b))) p := by
  rw [eval₂_comp_left, evaluationHom2, coe_eval₂Hom]
  congr 1
  · exact RingHom.ext_int _ _
  · funext i
    cases i <;> rfl

theorem bounded_inverse_unit_identities {γ ι ω : Type} [Fintype ι] [Fintype ω] {g : ℕ}
    (den : MvPolynomial (Option γ ⊕ (Option ι ⊕ ω)) ℤ) (P : MvPolynomial (γ ⊕ ι) ℤ) (hden : Bounded2 g den)
    (hP : Bounded2 g P)
    (hx₀ : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : Option ι ⊕ ω → R),
      IsUnit (evaluationHom2 c' x den) → IsUnit (x (.inl none)))
    (hunit : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (c : γ → R) (x : Option ι ⊕ ω → R) (t : ι → R),
      (∀ a, c' (some a) = c' none * c a) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
      IsUnit (evaluationHom2 c' x den) → IsUnit (evaluationHom2 c t P))
    {F : Type} [Field F] (c' : Option γ → F) (c : γ → F) (hc : ∀ a, c' (some a) = c' none * c a) :
    ∃ (v w : MvPolynomial (Option ι ⊕ ω) F) (m : ℕ), v.totalDegree ≤ g ∧ w.totalDegree ≤ (g + 2) ^ 3 ∧
      m ≤ (g + 2) ^ 3 ∧ ∀ (S : Type) [Field S] [Algebra F S] (x : Option ι ⊕ ω → S) (e : S),
        evaluationHom2 (fun o => algebraMap F S (c' o)) x den * e = 1 →
        x (.inl none) * (aeval x v * e) = 1 ∧
        evaluationHom2 (fun a => algebraMap F S (c a)) (fun l => x (.inl (some l)) * (aeval x v * e)) P *
          (aeval x w * e ^ m) = 1 := by
  classical
  set substVars : Option γ ⊕ (Option ι ⊕ ω) → MvPolynomial (Option ι ⊕ ω) F :=
    Sum.elim (fun o => C (c' o)) X with hPsiSmooth4
  set d : MvPolynomial (Option ι ⊕ ω) F :=
    eval₂ ((C : F →+* MvPolynomial (Option ι ⊕ ω) F).comp (Int.castRingHom F)) substVars den with hdDef
  have hValFormula : ∀ (T : Type) [CommRing T] (k : MvPolynomial (Option ι ⊕ ω) F →+* T),
      k d = evaluationHom2 (fun o => k (C (c' o))) (fun i => k (X i)) den := fun T _ k =>
    ringHom_eval2_eq_evalParamsVars den substVars k
  have hDLe4 : ∀ (S : Type) [Field S] [Algebra F S] (x : Option ι ⊕ ω → S),
      aeval x d = evaluationHom2 (fun o => algebraMap F S (c' o)) x den := by
    intro S _ _ x
    rw [show aeval x d = (aeval x).toRingHom d from rfl, hValFormula]
    congr 1
    simp
  by_cases hPowDvdPow : d = 0
  · refine ⟨0, 0, 0, by simp, by simp, Nat.zero_le _, ?_⟩
    intro S _ _ x e h
    rw [← hDLe4, hPowDvdPow, map_zero, zero_mul] at h
    exact absurd h zero_ne_one
  have hDegree10 : d.totalDegree ≤ g := by
    rw [hdDef, eval₂_eq]
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [RingHom.comp_apply, totalDegree_C, zero_add]
    refine (totalDegree_prod_pow_le substVars (k := 1) ?_ s).trans ?_
    · rintro (o | i) <;> simp [substVars, totalDegree_C, totalDegree_X]
    · rw [mul_one]
      exact (le_totalDegree hs).trans hden.1
  set R := Localization.Away d
  set k : MvPolynomial (Option ι ⊕ ω) F →+* R := algebraMap _ R with hk
  have projHeight_factorial : IsUnit (k d) := IsLocalization.Away.algebraMap_isUnit d
  obtain ⟨ε, hε⟩ : ∃ ε, k d * ε = 1 := projHeight_factorial.exists_right_inv
  have hxUnit : IsUnit (k (X (.inl none))) :=
    hx₀ R (fun o => k (C (c' o))) (fun i => k (X i)) (by rw [← hValFormula]; exact projHeight_factorial)
  obtain ⟨n0, hnNonneg⟩ := dvd_pow_of_isUnit_in_localization_away hPowDvdPow hxUnit
  have h1 := dvd_pow_totalDegree_of_dvd_pow hPowDvdPow hnNonneg
  rw [totalDegree_X, pow_one] at h1
  obtain ⟨v, hWitness⟩ := h1
  have hvTotalDegree : v.totalDegree ≤ g :=
    (totalDegree_le_of_dvd_of_isDomain (Dvd.intro_left _ hWitness.symm) hPowDvdPow).trans hDegree10
  set liftMap2 : γ ⊕ ι → MvPolynomial (Option ι ⊕ ω) F :=
    Sum.elim (fun a => C (c a) * d) (fun l => X (.inl (some l)) * v) with hSizeBound31
  set b : MvPolynomial (Option ι ⊕ ω) F := ∑ s ∈ P.support,
      C ((P.coeff s : ℤ) : F) * (∏ i ∈ s.support, liftMap2 i ^ s i) *
        d ^ (P.totalDegree - s.sum fun _ e => e)
    with hbDef2
  have hMapIdentity2 : ∀ (T : Type) [CommRing T] (k : MvPolynomial (Option ι ⊕ ω) F →+* T) (ε : T),
      k d * ε = 1 →
      k b = k d ^ P.totalDegree *
        evaluationHom2 (fun a => k (C (c a))) (fun l => k (X (.inl (some l)) * v) * ε) P := by
    intro T _ k ε hε
    have hψ : ∀ i, Sum.elim (fun a => k (C (c a))) (fun l => k (X (.inl (some l)) * v) * ε) i =
        k (liftMap2 i) * ε := by
      rintro (a | l)
      · simp only [hSizeBound31, Sum.elim_inl, map_mul]
        rw [mul_assoc, hε, mul_one]
      · rfl
    rw [evaluationHom2, coe_eval₂Hom, eval₂_eq, Finset.mul_sum, hbDef2, map_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hDegLe68 : (s.sum fun _ e => e) ≤ P.totalDegree := le_totalDegree hs
    have key : k d ^ P.totalDegree * ε ^ (s.sum fun _ e => e) =
        k d ^ (P.totalDegree - s.sum fun _ e => e) := by
      conv_lhs => rw [← Nat.sub_add_cancel hDegLe68, pow_add, mul_assoc, ← mul_pow, hε, one_pow, mul_one]
    have hProdBound : ∏ i ∈ s.support,
        Sum.elim (fun a => k (C (c a))) (fun l => k (X (.inl (some l)) * v) * ε) i ^ s i =
        (∏ i ∈ s.support, k (liftMap2 i) ^ s i) * ε ^ (s.sum fun _ e => e) := by
      simp only [hψ, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      rfl
    rw [hProdBound]
    simp only [map_mul, map_prod, map_pow, eq_intCast, map_intCast]
    rw [← key]
    simp only [Finsupp.sum]
    ring
  have hLiftDegree : ∀ i, (liftMap2 i).totalDegree ≤ g + 1 := by
    rintro (a | l)
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C]
      omega
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_X]
      omega
  have hbTotalDegree : b.totalDegree ≤ g * (g + 1) := by
    rw [hbDef2]
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_)
    have hDegLe68 : (s.sum fun _ e => e) ≤ P.totalDegree := le_totalDegree hs
    have hdP : P.totalDegree ≤ g := hP.1
    refine (totalDegree_mul _ _).trans ?_
    refine (add_le_add ((totalDegree_mul _ _).trans (add_le_add (totalDegree_C _).le
      (totalDegree_prod_pow_le liftMap2 hLiftDegree s))) ((totalDegree_pow _ _).trans
        (Nat.mul_le_mul_left _ hDegree10))).trans ?_
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hDegLe68
    rw [hr, Nat.add_sub_cancel_left]
    nlinarith
  have hPEq2 : IsUnit (evaluationHom2 (fun a => k (C (c a))) (fun l => k (X (.inl (some l)) * v) * ε) P) := by
    refine hunit R (fun o => k (C (c' o))) (fun a => k (C (c a))) (fun i => k (X i)) _ ?_ ?_ ?_
    · intro a
      rw [hc, map_mul, map_mul]
    · intro l
      have hDistLe5 : k d = k (X (.inl none)) * k v := by
        rw [← map_mul, ← hWitness]
      have : k (X (.inl none)) * (k (X (.inl (some l)) * v) * ε) =
          k (X (.inl (some l))) * (k d * ε) := by
        rw [hDistLe5, map_mul]
        ring
      rw [this, hε, mul_one]
    · rw [← hValFormula]
      exact projHeight_factorial
  have hbu : IsUnit (k b) := by
    rw [hMapIdentity2 R k ε hε]
    exact (projHeight_factorial.pow _).mul hPEq2
  obtain ⟨N, hN⟩ := dvd_pow_of_isUnit_in_localization_away hPowDvdPow hbu
  obtain ⟨w₀, hw₀⟩ := dvd_pow_totalDegree_of_dvd_pow hPowDvdPow hN
  have hwTotalDegree : w₀.totalDegree ≤ b.totalDegree * g :=
    (totalDegree_le_of_dvd_of_isDomain (Dvd.intro_left _ hw₀.symm) (pow_ne_zero _ hPowDvdPow)).trans
      ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hDegree10))
  have hdP : P.totalDegree ≤ g := hP.1
  refine ⟨v, w₀ * d ^ P.totalDegree, b.totalDegree, hvTotalDegree, ?_, ?_, ?_⟩
  · refine (totalDegree_mul _ _).trans ((add_le_add hwTotalDegree ((totalDegree_pow _ _).trans
      (Nat.mul_le_mul_left _ hDegree10))).trans ?_)
    have h1 := Nat.mul_le_mul_right g hbTotalDegree
    have h2 := Nat.mul_le_mul_right g hdP
    nlinarith
  · nlinarith
  · intro S _ _ x e hde
    have hd' : aeval x d * e = 1 := by
      rw [hDLe4]
      exact hde
    have hxEval : x (.inl none) * aeval x v = aeval x d := by
      rw [hWitness, map_mul, aeval_X]
    refine ⟨by rw [← mul_assoc, hxEval, hd'], ?_⟩
    have hb' := hMapIdentity2 S (aeval x).toRingHom e hd'
    have hw : aeval x d ^ b.totalDegree = aeval x b * aeval x w₀ := by
      rw [← map_pow, hw₀, map_mul]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C, map_mul, aeval_X] at hb'
    rw [map_mul, map_pow]
    calc _ = aeval x b * aeval x w₀ * e ^ b.totalDegree := by
            rw [hb']
            simp only [mul_assoc]
            ring
      _ = 1 := by rw [← hw, ← mul_pow, hd', one_pow]

end ArithmeticCore.FixedDegree2
