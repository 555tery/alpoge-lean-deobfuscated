/- Reading edition
Uses weighted Euler identities, squarefreeness and degree bounds to find two lower-weight
directional derivatives relatively prime to each other and to the reduced form.
-/

module
public import P.Roth.B.BoundedAnnihilatorProofSpecifications

@[expose] public section

namespace ArithmeticCore.Roth2.MonicPolynomialData
open MvPolynomial

section
variable {p : ℕ} [Fact p.Prime]

private theorem weight_fin_two (a b : ℕ) (m : Fin 2 →₀ ℕ) :
    Finsupp.weight (ArithmeticCore.Roth2.wt a b) m = m 0 * a + m 1 * b := by
  simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two, ArithmeticCore.Roth2.wt]

private theorem reduce_weighted_homogeneous {w : Fin 2 → ℕ} {d : ℕ} {Ψ : MvPolynomial (Fin 2) ℤ}
    (hΨ : IsWeightedHomogeneous w Ψ d) : (reducePolynomial p Ψ).IsWeightedHomogeneous w d := by
  intro m hm
  rw [reducePolynomial, coeff_map] at hm
  exact hΨ fun h0 => hm (by rw [h0, map_zero])

private theorem is_weighted_homogeneous_pderiv {w : Fin 2 → ℕ} {φ : BivariatePolynomial p} {n : ℕ}
    (h : φ.IsWeightedHomogeneous w n) (i : Fin 2) : (pderiv i φ).IsWeightedHomogeneous w (n - w i) := by
  intro d hd
  rw [coeff_pderiv] at hd
  have h2 := h (left_ne_zero_of_mul hd)
  rw [map_add, Finsupp.weight_single, one_smul] at h2
  omega

private theorem weighted_homogeneous_C_mul2 {w : Fin 2 → ℕ} {φ : BivariatePolynomial p} {n : ℕ} (c : ResidueFieldClosure p)
    (h : φ.IsWeightedHomogeneous w n) : (C c * φ).IsWeightedHomogeneous w n := by
  intro d hd
  rw [coeff_C_mul] at hd
  exact h (right_ne_zero_of_mul hd)

private theorem natDegree_coeff_le {a b δ : ℕ} {f : BivariatePolynomial p} (hf : f.IsWeightedHomogeneous (ArithmeticCore.Roth2.wt a b) δ) :
    C (a : ResidueFieldClosure p) * (X 0 * pderiv 0 f) + C (b : ResidueFieldClosure p) * (X 1 * pderiv 1 f) = C (δ : ResidueFieldClosure p) * f := by
  have h := hf.sum_weight_X_mul_pderiv
  simp only [Fin.sum_univ_two, ArithmeticCore.Roth2.wt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    nsmul_eq_mul] at h
  simp only [map_natCast]
  linear_combination h

private theorem nat_cast_ne_zero_of_pos_of_lt_prime {n : ℕ} (h0 : 0 < n) (h : n < p) : (n : ResidueFieldClosure p) ≠ 0 := by
  rw [Ne, CharP.cast_eq_zero_iff (ResidueFieldClosure p) p]
  intro hd
  have := Nat.le_of_dvd h0 hd
  omega

private theorem dvd_of_dvd_nonzero_C_mul {c : ResidueFieldClosure p} (hc : c ≠ 0) {π f : BivariatePolynomial p} (h : π ∣ C c * f) : π ∣ f := by
  have e : f = C c⁻¹ * (C c * f) := by rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hc, C_1, one_mul]
  rw [e]
  exact dvd_mul_of_dvd_right h _

private theorem prime_X_zero : Prime (X 0 : BivariatePolynomial p) := by
  have h := Polynomial.prime_X (R := MvPolynomial (Fin 1) (ResidueFieldClosure p))
  rw [← finSuccEquiv_X_zero (R := ResidueFieldClosure p) (n := 1)] at h
  exact (MulEquiv.prime_iff (finSuccEquiv (ResidueFieldClosure p) 1).toMulEquiv).mp h

private theorem isRelPrime_of_no_common_prime {x y : BivariatePolynomial p}
    (h : ∀ π : BivariatePolynomial p, Prime π → π ∣ x → π ∣ y → False) : IsRelPrime x y := by
  intro d hdx hdy
  by_contra hd
  by_cases hdNonneg : d = 0
  · subst hdNonneg
    exact h _ prime_X_zero (by rw [zero_dvd_iff.1 hdx]; exact dvd_zero _)
      (by rw [zero_dvd_iff.1 hdy]; exact dvd_zero _)
  · obtain ⟨π, hπ, hPiD⟩ := WfDvdMonoid.exists_irreducible_factor hd hdNonneg
    exact h π (UniqueFactorizationMonoid.irreducible_iff_prime.1 hπ) (hPiD.trans hdx) (hPiD.trans hdy)

private theorem pderiv_eq_zero_of_self_dvd {q : BivariatePolynomial p} (i : Fin 2) (h : q ∣ pderiv i q) : pderiv i q = 0 := by
  by_contra hdNonneg
  have hQNeZero : q ≠ 0 := by
    rintro rfl
    exact hdNonneg (by simp)
  obtain ⟨r, hr⟩ := h
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hr
    exact hdNonneg hr
  obtain ⟨m, hm⟩ := ne_zero_iff.1 hdNonneg
  have hm1 : m i + 1 ≤ degreeOf i q := by
    rw [coeff_pderiv] at hm
    have h3 := monomial_le_degreeOf i (mem_support_iff.mpr (left_ne_zero_of_mul hm))
    rw [Finsupp.add_apply, Finsupp.single_eq_same] at h3
    exact h3
  have hi : 0 < degreeOf i q := by omega
  have hlt : degreeOf i (pderiv i q) < degreeOf i q := by
    rw [degreeOf_lt_iff hi]
    intro m' hmMem
    have h1 : (pderiv i q).coeff m' ≠ 0 := mem_support_iff.mp hmMem
    rw [coeff_pderiv] at h1
    have h3 := monomial_le_degreeOf i (mem_support_iff.mpr (left_ne_zero_of_mul h1))
    rw [Finsupp.add_apply, Finsupp.single_eq_same] at h3
    omega
  have h1 := degreeOf_mul_eq (n := i) hQNeZero hr0
  rw [← hr] at h1
  omega

private theorem no_common_prime_of_squarefree_partials {f π : BivariatePolynomial p} (hf : Squarefree f) (hlt : ∀ m ∈ f.support, ∀ i, m i < p)
    (hπ : Prime π) (h : π ∣ f) (imported_bound_spec : ∀ i, π ∣ pderiv i f) : False := by
  obtain ⟨g, rfl⟩ := h
  have hg : ¬ π ∣ g := fun hg => hπ.not_unit (hf π (mul_dvd_mul_left π hg))
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact hf.ne_zero (mul_zero π)
  have hPiNeZero := hπ.ne_zero
  have hd : ∀ i, pderiv i π = 0 := by
    intro i
    apply pderiv_eq_zero_of_self_dvd i
    have hi := imported_bound_spec i
    simp only [Derivation.leibniz, smul_eq_mul] at hi
    have : π ∣ g * pderiv i π := (dvd_add_right (dvd_mul_right π _)).1 hi
    exact (hπ.dvd_or_dvd this).resolve_left hg
  have hExp : ∀ n ∈ π.support, ∀ i, n i = 0 := by
    intro n hn i
    by_contra hni
    have hle : n i ≤ degreeOf i π := monomial_le_degreeOf i hn
    have hIndexWeightEq : degreeOf i (π * g) = degreeOf i π + degreeOf i g := degreeOf_mul_eq hPiNeZero hg0
    have hDegOfLt : degreeOf i (π * g) < p :=
      (degreeOf_lt_iff (Fact.out : p.Prime).pos).2 fun m hm => hlt m hm i
    have hc : (pderiv i π).coeff (n - Finsupp.single i 1) = 0 := by rw [hd i]; simp
    have hn' : n - Finsupp.single i 1 + Finsupp.single i 1 = n := by
      ext j
      simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      split_ifs with h
      · subst h; omega
      · omega
    rw [coeff_pderiv, hn'] at hc
    rcases mul_eq_zero.1 hc with h2 | h2
    · exact mem_support_iff.1 hn h2
    · have e : (n - Finsupp.single i 1 : Fin 2 →₀ ℕ) i + 1 = n i := by
        rw [Finsupp.tsub_apply, Finsupp.single_eq_same]
        omega
      have h3 : ((n i : ℕ) : ResidueFieldClosure p) = 0 := by
        rw [← e]
        push_cast
        exact h2
      rw [CharP.cast_eq_zero_iff (ResidueFieldClosure p) p] at h3
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero hni) h3
      omega
  have hc : π = C (π.coeff 0) := by
    ext m
    rw [coeff_C]
    split_ifs with hm
    · subst hm; rfl
    · by_contra hc
      apply hm
      ext j
      show (0 : ℕ) = m j
      exact (hExp m (mem_support_iff.2 hc) j).symm
  have h0 : π.coeff 0 ≠ 0 := fun h0 => hPiNeZero (by rw [hc, h0, map_zero])
  apply hπ.not_unit
  rw [hc]
  exact (Ne.isUnit h0).map C

private theorem linear_dvd_of_common_prime {ℓ f π : BivariatePolynomial p} (hℓ : ℓ ≠ 0)
    (hIndexWeightEq : ℓ.totalDegree ≤ 1) (hπ : Prime π) (hPiDvd : π ∣ ℓ) (hQuotientAux : π ∣ f) : ℓ ∣ f := by
  obtain ⟨u, hu⟩ := hPiDvd
  obtain ⟨g, hg⟩ := hQuotientAux
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hu
    exact hℓ hu
  have hDegBound := totalDegree_mul_of_isDomain hπ.ne_zero hu0
  rw [← hu] at hDegBound
  have hPiD : π.totalDegree ≠ 0 := by
    intro h0
    have hc := totalDegree_eq_zero_iff_eq_C.1 h0
    have hc0 : π.coeff 0 ≠ 0 := fun h => hπ.ne_zero (by rw [hc, h, map_zero])
    apply hπ.not_unit
    rw [hc]
    exact (Ne.isUnit hc0).map C
  have hc := totalDegree_eq_zero_iff_eq_C.1 (show u.totalDegree = 0 by omega)
  have hc0 : u.coeff 0 ≠ 0 := fun h => hu0 (by rw [hc, h, map_zero])
  obtain ⟨c, hc', hcu⟩ : ∃ c, c ≠ 0 ∧ u = C c := ⟨_, hc0, hc⟩
  subst hcu
  refine ⟨C c⁻¹ * g, ?_⟩
  rw [hg, hu, mul_assoc, ← mul_assoc (C c), ← C_mul, mul_inv_cancel₀ hc', C_1, one_mul]

private theorem exists_nonzero_dehomogenization {f : BivariatePolynomial p} {δ : ℕ} (hf : f.IsWeightedHomogeneous (ArithmeticCore.Roth2.wt 1 1) δ)
    (hfNeZero2 : f ≠ 0) : ∃ g : Polynomial (ResidueFieldClosure p), g ≠ 0 ∧ g.natDegree ≤ δ ∧ ∀ s, g.eval s = eval ![1, s] f := by
  refine ⟨∑ m ∈ f.support, Polynomial.C (f.coeff m) * Polynomial.X ^ (m 1), ?_, ?_, ?_⟩
  · obtain ⟨m₀, hm₀⟩ := ne_zero_iff.1 hfNeZero2
    intro hg
    have h := congrArg (fun g => Polynomial.coeff g (m₀ 1)) hg
    simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_zero] at h
    rw [Finset.sum_eq_single m₀] at h
    · simp at h
      exact hm₀ h
    · intro m hm hNonzero
      rw [if_neg, mul_zero]
      intro h1
      apply hNonzero
      have e1 := hf (mem_support_iff.1 hm)
      have e2 := hf hm₀
      rw [weight_fin_two] at e1 e2
      exact Finsupp.ext (Fin.forall_fin_two.2 ⟨by omega, by omega⟩)
    · intro h
      exact absurd (mem_support_iff.2 hm₀) h
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm =>
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
    have e := hf (mem_support_iff.1 hm)
    rw [weight_fin_two] at e
    omega
  · intro s
    rw [eval_eq', Polynomial.eval_finset_sum]
    exact Finset.sum_congr rfl fun m _ => by simp [Fin.prod_univ_two]

end

theorem exists_coprime_directional_pair (hHypothesis : WeightProductDividesDegree) : CoprimeDirectionalPairExistence := by
  intro p _ a b δ Φ hD hG hp
  have ha : 0 < a := hD.pos
  have hb : 0 < b := lt_of_lt_of_le hD.pos hD.le
  have hPowLe := hD.hundred_le_lam
  have hiso : (reducePolynomial p Φ).IsWeightedHomogeneous (ArithmeticCore.Roth2.wt a b) δ := reduce_weighted_homogeneous hD.iso
  have hsq : Squarefree (reducePolynomial p Φ) := hG.1
  have hF0 : reducePolynomial p Φ ≠ 0 := hsq.ne_zero
  have hlt : ∀ m ∈ (reducePolynomial p Φ).support, ∀ i, m i < p := by
    intro m hm
    have h := hiso (mem_support_iff.1 hm)
    rw [weight_fin_two] at h
    have h0 : m 0 ≤ m 0 * a := le_mul_of_one_le_right (Nat.zero_le _) ha
    have h1 : m 1 ≤ m 1 * b := le_mul_of_one_le_right (Nat.zero_le _) hb
    exact Fin.forall_fin_two.2 ⟨by omega, by omega⟩
  have hδ : (δ : ResidueFieldClosure p) ≠ 0 := nat_cast_ne_zero_of_pos_of_lt_prime (by omega) (by omega)
  have hE := natDegree_coeff_le (p := p) hiso
  have hM : ∀ π : BivariatePolynomial p, Prime π → π ∣ pderiv 0 (reducePolynomial p Φ) → π ∣ pderiv 1 (reducePolynomial p Φ) → False := by
    intro π hπ h0 h1
    have hF : π ∣ reducePolynomial p Φ := dvd_of_dvd_nonzero_C_mul hδ (by
      rw [← hE]
      exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h0 _) _)
        (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h1 _) _))
    exact no_common_prime_of_squarefree_partials hsq hlt hπ hF (Fin.forall_fin_two.2 ⟨h0, h1⟩)
  by_cases hab : a = b
  ·
    have hA7 : a = 1 := by
      have h := hD.wittAdditionPullback
      rw [← hab, Nat.coprime_self] at h
      exact h
    subst hA7
    subst hab
    have hEBound := hE
    simp only [Nat.cast_one, map_one, one_mul] at hEBound
    have hw : ∀ l m : ZMod p, (reducedDirectionalDerivative p l m Φ).IsWeightedHomogeneous (ArithmeticCore.Roth2.wt 1 1) (δ - 1) := by
      intro l m
      have h0 : (pderiv 0 (reducePolynomial p Φ)).IsWeightedHomogeneous (ArithmeticCore.Roth2.wt 1 1) (δ - 1) :=
        is_weighted_homogeneous_pderiv hiso 0
      have h1 : (pderiv 1 (reducePolynomial p Φ)).IsWeightedHomogeneous (ArithmeticCore.Roth2.wt 1 1) (δ - 1) :=
        is_weighted_homogeneous_pderiv hiso 1
      unfold reducedDirectionalDerivative
      exact (weighted_homogeneous_C_mul2 _ h0).add (weighted_homogeneous_C_mul2 _ h1)
    have hGood : ∀ t : ZMod p, eval ![1, algebraMap (ZMod p) (ResidueFieldClosure p) t] (reducePolynomial p Φ) ≠ 0 →
        ∀ π : BivariatePolynomial p, Prime π → π ∣ reducedDirectionalDerivative p 1 t Φ → π ∣ reducePolynomial p Φ → False := by
      intro t hRealization π hπ hg hF
      obtain ⟨s, hs⟩ : ∃ s, algebraMap (ZMod p) (ResidueFieldClosure p) t = s := ⟨_, rfl⟩
      rw [hs] at hRealization
      have hg' : reducedDirectionalDerivative p 1 t Φ = pderiv 0 (reducePolynomial p Φ) + C s * pderiv 1 (reducePolynomial p Φ) := by
        simp only [reducedDirectionalDerivative, map_one, one_mul, hs]
      rw [hg'] at hg
      have e : (C s * X 0 - X 1) * pderiv 1 (reducePolynomial p Φ) =
          X 0 * (pderiv 0 (reducePolynomial p Φ) + C s * pderiv 1 (reducePolynomial p Φ)) - C (δ : ResidueFieldClosure p) * reducePolynomial p Φ := by
        linear_combination (-1 : BivariatePolynomial p) * hEBound
      have h' : π ∣ (C s * X 0 - X 1) * pderiv 1 (reducePolynomial p Φ) := by
        rw [e]
        exact dvd_sub (dvd_mul_of_dvd_right hg _) (dvd_mul_of_dvd_right hF _)
      rcases hπ.dvd_or_dvd h' with hl | h1
      · have hEllNonneg : (C s * X 0 - X 1 : BivariatePolynomial p) ≠ 0 := fun h => by
          simpa using congrArg (eval ![0, 1]) h
        have hLinear9 : (C s * X 0 - X 1 : BivariatePolynomial p).totalDegree ≤ 1 :=
          (totalDegree_sub _ _).trans (max_le ((totalDegree_mul _ _).trans (by simp)) (by simp))
        obtain ⟨G, hG'⟩ := linear_dvd_of_common_prime hEllNonneg hLinear9 hπ hl hF
        apply hRealization
        rw [hG']
        simp
      · have h0 : π ∣ pderiv 0 (reducePolynomial p Φ) := by
          have := dvd_sub hg (dvd_mul_of_dvd_right h1 (C s))
          simpa using this
        exact hM π hπ h0 h1
    obtain ⟨g, hg0, hgDegree, hEvalG2⟩ := exists_nonzero_dehomogenization hiso hF0
    haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    classical
    let good : ZMod p → Prop := fun t => ∀ π : BivariatePolynomial p, Prime π → π ∣ reducedDirectionalDerivative p 1 t Φ → π ∣ reducePolynomial p Φ → False
    have hBadCard : (Finset.univ.filter fun t => ¬ good t).card ≤ δ := by
      have hsub : (Finset.univ.filter fun t => ¬ good t).image (algebraMap (ZMod p) (ResidueFieldClosure p)) ⊆
          g.roots.toFinset := by
        intro s hs
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hs
        have ht' : ¬ good t := (Finset.mem_filter.1 ht).2
        have hz : eval ![1, algebraMap (ZMod p) (ResidueFieldClosure p) t] (reducePolynomial p Φ) = 0 := by
          by_contra h
          exact ht' (hGood t h)
        refine Multiset.mem_toFinset.2 ((Polynomial.mem_roots hg0).2 ?_)
        show g.eval _ = 0
        rw [hEvalG2]
        exact hz
      calc _ = ((Finset.univ.filter fun t => ¬ good t).image (algebraMap (ZMod p) (ResidueFieldClosure p))).card :=
            (Finset.card_image_of_injective _ (algebraMap (ZMod p) (ResidueFieldClosure p)).injective).symm
        _ ≤ g.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ Multiset.card g.roots := Multiset.toFinset_card_le _
        _ ≤ g.natDegree := Polynomial.card_roots' g
        _ ≤ δ := hgDegree
    have hcard : 1 < (Finset.univ \ Finset.univ.filter fun t => ¬ good t).card := by
      rw [Finset.card_univ_diff, ZMod.card]
      omega
    have hmem : ∀ t ∈ (Finset.univ \ Finset.univ.filter fun t => ¬ good t), good t := by
      intro t ht
      by_contra h
      exact (Finset.mem_sdiff.1 ht).2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    obtain ⟨t₁, ht₁, t₂, ht₂, hNonzero⟩ := Finset.one_lt_card.1 hcard
    refine ⟨1, t₁, 1, t₂, δ - 1, δ - 1, by omega, by omega, isRelPrime_of_no_common_prime (hmem t₁ ht₁),
      Or.inl rfl, hw 1 t₁, isRelPrime_of_no_common_prime (hmem t₂ ht₂), Or.inl rfl, hw 1 t₂,
      isRelPrime_of_no_common_prime fun π hπ h₁ h₂ => ?_⟩
    have hGEstimate2 : ∀ t : ZMod p, reducedDirectionalDerivative p 1 t Φ =
        pderiv 0 (reducePolynomial p Φ) + C (algebraMap (ZMod p) (ResidueFieldClosure p) t) * pderiv 1 (reducePolynomial p Φ) := by
      intro t
      simp only [reducedDirectionalDerivative, map_one, one_mul]
    rw [hGEstimate2] at h₁ h₂
    have hd : algebraMap (ZMod p) (ResidueFieldClosure p) t₁ - algebraMap (ZMod p) (ResidueFieldClosure p) t₂ ≠ 0 :=
      sub_ne_zero.2 fun h => hNonzero ((algebraMap (ZMod p) (ResidueFieldClosure p)).injective h)
    have h1 : π ∣ pderiv 1 (reducePolynomial p Φ) := dvd_of_dvd_nonzero_C_mul hd (by
      have := dvd_sub h₁ h₂
      rw [map_sub, sub_mul]
      convert this using 1
      ring)
    have h0 : π ∣ pderiv 0 (reducePolynomial p Φ) := by
      have := dvd_sub h₁ (dvd_mul_of_dvd_right h1 (C (algebraMap (ZMod p) (ResidueFieldClosure p) t₁)))
      simpa using this
    exact hM π hπ h0 h1
  ·
    have hnot : ¬ (a = 1 ∧ b = 1) := fun h => hab (h.1.trans h.2.symm)
    obtain ⟨hXZero, hX1⟩ := hG.2.resolve_left hnot
    have haK : (a : ResidueFieldClosure p) ≠ 0 := nat_cast_ne_zero_of_pos_of_lt_prime ha (by omega)
    have hKAux : (b : ResidueFieldClosure p) ≠ 0 := nat_cast_ne_zero_of_pos_of_lt_prime hb (by omega)
    have hPolyRel : IsRelPrime (pderiv 0 (reducePolynomial p Φ)) (reducePolynomial p Φ) := by
      refine isRelPrime_of_no_common_prime fun π hπ h0 hF => ?_
      have e : C (b : ResidueFieldClosure p) * (X 1 * pderiv 1 (reducePolynomial p Φ)) =
          C (δ : ResidueFieldClosure p) * reducePolynomial p Φ - C (a : ResidueFieldClosure p) * (X 0 * pderiv 0 (reducePolynomial p Φ)) := by
        linear_combination hE
      have h' : π ∣ X 1 * pderiv 1 (reducePolynomial p Φ) := dvd_of_dvd_nonzero_C_mul hKAux (by
        rw [e]
        exact dvd_sub (dvd_mul_of_dvd_right hF _) (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h0 _) _))
      rcases hπ.dvd_or_dvd h' with hx | hx
      · refine hX1 (linear_dvd_of_common_prime (fun h => ?_) (totalDegree_X 1).le hπ hx hF)
        simpa using congrArg (eval ![0, 1]) h
      · exact hM π hπ h0 hx
    have hTriangle2 : IsRelPrime (pderiv 1 (reducePolynomial p Φ)) (reducePolynomial p Φ) := by
      refine isRelPrime_of_no_common_prime fun π hπ h1 hF => ?_
      have e : C (a : ResidueFieldClosure p) * (X 0 * pderiv 0 (reducePolynomial p Φ)) =
          C (δ : ResidueFieldClosure p) * reducePolynomial p Φ - C (b : ResidueFieldClosure p) * (X 1 * pderiv 1 (reducePolynomial p Φ)) := by
        linear_combination hE
      have h' : π ∣ X 0 * pderiv 0 (reducePolynomial p Φ) := dvd_of_dvd_nonzero_C_mul haK (by
        rw [e]
        exact dvd_sub (dvd_mul_of_dvd_right hF _) (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h1 _) _))
      rcases hπ.dvd_or_dvd h' with hx | hx
      · refine hXZero (linear_dvd_of_common_prime (fun h => ?_) (totalDegree_X 0).le hπ hx hF)
        simpa using congrArg (eval ![1, 0]) h
      · exact hM π hπ hx h1
    have hPderiv0 : reducedDirectionalDerivative p 1 0 Φ = pderiv 0 (reducePolynomial p Φ) := by
      simp only [reducedDirectionalDerivative, map_one, map_zero, one_mul, zero_mul, add_zero]
    have hPderiv1 : reducedDirectionalDerivative p 0 1 Φ = pderiv 1 (reducePolynomial p Φ) := by
      simp only [reducedDirectionalDerivative, map_one, map_zero, one_mul, zero_mul, zero_add]
    refine ⟨1, 0, 0, 1, δ - a, δ - b, by omega, by omega, ?_, Or.inr (by simp), ?_, ?_, Or.inr (by simp),
      ?_, ?_⟩
    · rw [hPderiv0]; exact hPolyRel
    · rw [hPderiv0]; exact is_weighted_homogeneous_pderiv hiso 0
    · rw [hPderiv1]; exact hTriangle2
    · rw [hPderiv1]; exact is_weighted_homogeneous_pderiv hiso 1
    · rw [hPderiv0, hPderiv1]
      exact isRelPrime_of_no_common_prime hM

end ArithmeticCore.Roth2.MonicPolynomialData
