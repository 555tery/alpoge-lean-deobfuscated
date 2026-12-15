/- Reading edition
Decomposes two-block polynomials into bihomogeneous components, proves scaling and Euler
identities for them, and shows that the family of components of a difference-representing
law still represents differences.
-/

module
public import P.Consequences.B.BihomogeneousLawPolynomials
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.AdditionLawIdentities
open MvPolynomial

section PolynomialDecomposition
variable {k : Type} [Field k] {r : ℕ}

private theorem weight_left_add_right (α : Fin (r + 1) ⊕ Fin (r + 1) →₀ ℕ) :
    Finsupp.weight leftWeight α + Finsupp.weight rightVariableWeight α = α.degree := by
  simp only [Finsupp.weight_apply, Finsupp.degree, ← Finsupp.sum_add]
  rw [Finsupp.sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases i <;> simp [leftWeight, rightVariableWeight]

theorem bihomComponent_isBihomogeneous (d e : ℕ) (p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) :
    IsBihomogeneous (bihomComponent d e p) d e := by
  refine ⟨?_, weightedHomogeneousComponent_isWeightedHomogeneous _ _⟩
  intro α hα
  rw [bihomComponent, coeff_weightedHomogeneousComponent] at hα
  split_ifs at hα with h
  · exact weightedHomogeneousComponent_isWeightedHomogeneous _ _ hα
  · exact absurd rfl hα

private theorem coeff_bihomComponent (d e : ℕ) (p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) (α) :
    (bihomComponent d e p).coeff α =
      if Finsupp.weight rightVariableWeight α = e then (if Finsupp.weight leftWeight α = d then p.coeff α else 0)
      else 0 := by
  rw [bihomComponent, coeff_weightedHomogeneousComponent, coeff_weightedHomogeneousComponent]

theorem support_bihomComponent_subset (d e : ℕ) (p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) :
    (bihomComponent d e p).support ⊆ p.support := by
  intro α hα
  rw [mem_support_iff, coeff_bihomComponent] at hα
  rw [mem_support_iff]
  split_ifs at hα <;> simp_all

theorem coeff_bihomComponent_of_mem {d e : ℕ} {p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k} {α}
    (hα : α ∈ (bihomComponent d e p).support) : (bihomComponent d e p).coeff α = p.coeff α := by
  rw [mem_support_iff, coeff_bihomComponent] at hα
  rw [coeff_bihomComponent]
  split_ifs at hα ⊢ <;> simp_all

private theorem sum_bihomComponents_eq {p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k} {g : ℕ} (hp : p.totalDegree ≤ g) :
    ∑ d ∈ Finset.range (g + 1), ∑ e ∈ Finset.range (g + 1), bihomComponent d e p = p := by
  ext α
  simp only [coeff_sum, coeff_bihomComponent]
  by_cases h : p.coeff α = 0
  · simp [h]
  · have hIndexWeightEq : α.degree ≤ g := (le_totalDegree (mem_support_iff.mpr h)).trans hp
    have hw := weight_left_add_right α
    have h1 : Finsupp.weight leftWeight α < g + 1 := by omega
    have h2 : Finsupp.weight rightVariableWeight α < g + 1 := by omega
    simp only [Finset.sum_ite_eq, Finset.mem_range, h1, h2, if_true]

private theorem aeval_smul_of_homogeneous {R S σ : Type} [CommSemiring R] [CommSemiring S] [Algebra R S]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : S) (x : σ → S) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hIndexWeightEq : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hIndexWeightEq]
  ring

private theorem aeval_smul_bihomogeneous {q : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k} {d e : ℕ}
    (hq : IsBihomogeneous q d e) {L : Type} [CommRing L] [Algebra k L] (t s : L) (x y : Fin (r + 1) → L) :
    aeval (Sum.elim (t • x) (s • y)) q = t ^ d * s ^ e * aeval (Sum.elim x y) q := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  have h1 : ∑ m, α (Sum.inl m) = d := by
    have := hq.1 (mem_support_iff.mp hα)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fintype.sum_sum_type, leftWeight] using this
  have h2 : ∑ m, α (Sum.inr m) = e := by
    have := hq.2 (mem_support_iff.mp hα)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fintype.sum_sum_type, rightVariableWeight] using this
  simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, mul_pow,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, h1, h2]
  ring

theorem aeval_smul_diagonal {p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k} {d e : ℕ} (hp : IsBihomogeneous p d e)
    {L : Type} [Field L] [Algebra k L] (t : L) (x : Fin (r + 1) → L) :
    aeval (t • x) (diagonal2 p) = t ^ (d + e) * aeval x (diagonal2 p) := by
  rw [aeval_diagonal, aeval_diagonal, aeval_smul_bihomogeneous hp, pow_add]

private theorem pderiv_left_eq_zero_of_weight_zero {p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k}
    (hp : p.IsWeightedHomogeneous leftWeight 0) (m : Fin (r + 1)) : pderiv (Sum.inl m) p = 0 := by
  ext α
  rw [coeff_pderiv]
  by_cases h : p.coeff (α + Finsupp.single (Sum.inl m) 1) = 0
  · simp [h]
  · exfalso
    have := hp h
    have key : Finsupp.weight leftWeight (Finsupp.single (Sum.inl m : Fin (r + 1) ⊕ Fin (r + 1)) 1) = 1 := by
      simp [Finsupp.weight_apply, Finsupp.sum_single_index, leftWeight]
    rw [map_add, key] at this
    omega

private theorem euler_identity_left {p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k} {d e : ℕ}
    (hp : IsBihomogeneous p d e) {L : Type} [Field L] [Algebra k L] (x : Fin (r + 1) → L) :
    ∑ m, x m * aeval x (diagonal2 (pderiv (Sum.inl m) p)) = d * aeval x (diagonal2 p) := by
  have h := congrArg (aeval (Sum.elim x x)) hp.1.sum_weight_X_mul_pderiv
  simp only [Fintype.sum_sum_type, leftWeight, Sum.elim_inl, Sum.elim_inr, one_smul, zero_smul,
    Finset.sum_const_zero, add_zero, map_sum, map_mul, aeval_X, map_nsmul, nsmul_eq_mul] at h
  simpa [aeval_diagonal] using h

theorem cotangentPairing_smul {lam : Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k} {d e : ℕ}
    (hLamLowerBound : ∀ i, IsBihomogeneous (lam i) d e) {R L : Type} [CommRing R] [Field L] [Algebra k L] [Algebra R L]
    (D : Derivation R L L) (o i : Fin (r + 1)) (t : L) (x : Fin (r + 1) → L) :
    cotangentPairing lam o i (t • x) D = t ^ (2 * (d + e)) * cotangentPairing lam o i x D := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have h0 : ∀ j m, pderiv (Sum.inl m) (lam j) = 0 := fun j m => pderiv_left_eq_zero_of_weight_zero (hLamLowerBound j).1 m
    simp [cotangentPairing, crossDerivTerm, h0, diagonal2]
  · have hP : ∀ j m, aeval (t • x) (diagonal2 (pderiv (Sum.inl m) (lam j))) =
        t ^ (d - 1 + e) * aeval x (diagonal2 (pderiv (Sum.inl m) (lam j))) := fun j m =>
      aeval_smul_diagonal ⟨(hLamLowerBound j).1.pderiv (by simp [leftWeight]; omega),
          (hLamLowerBound j).2.pderiv (by simp [rightVariableWeight])⟩ t x
    have hQ : ∀ j, aeval (t • x) (diagonal2 (lam j)) = t ^ (d + e) * aeval x (diagonal2 (lam j)) := fun j =>
      aeval_smul_diagonal (hLamLowerBound j) t x
    have hD : ∀ m, D ((t • x) m) = t * D (x m) + x m * D t := fun m => by
      rw [Pi.smul_apply, smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      try ring
    have hsum : ∑ m, aeval x (crossDerivTerm lam o i m) * x m = 0 := by
      simp only [crossDerivTerm, map_sub, map_mul, sub_mul, Finset.sum_sub_distrib]
      have e1 : ∑ m, aeval x (diagonal2 (pderiv (Sum.inl m) (lam i))) * aeval x (diagonal2 (lam o)) * x m =
          (∑ m, x m * aeval x (diagonal2 (pderiv (Sum.inl m) (lam i)))) * aeval x (diagonal2 (lam o)) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun m _ => by ring
      have e2 : ∑ m, aeval x (diagonal2 (lam i)) * aeval x (diagonal2 (pderiv (Sum.inl m) (lam o))) * x m =
          aeval x (diagonal2 (lam i)) * ∑ m, x m * aeval x (diagonal2 (pderiv (Sum.inl m) (lam o))) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ => by ring
      rw [e1, e2, euler_identity_left (hLamLowerBound i), euler_identity_left (hLamLowerBound o)]
      ring
    set u := t ^ (d - 1 + e)
    have ht : t ^ (2 * (d + e)) = u * t ^ (d + e) * t := by
      rw [show 2 * (d + e) = (d - 1 + e) + (d + e) + 1 by omega, pow_add, pow_add, pow_one]
    have hPointwise : ∀ m, aeval (t • x) (crossDerivTerm lam o i m) * D ((t • x) m) =
        t ^ (2 * (d + e)) * (aeval x (crossDerivTerm lam o i m) * D (x m)) +
          u * t ^ (d + e) * D t * (aeval x (crossDerivTerm lam o i m) * x m) := fun m => by
      simp only [crossDerivTerm, map_sub, map_mul, hP, hQ, hD]
      rw [ht]
      ring
    have hZeroTerm : ∑ m, u * t ^ (d + e) * D t * (aeval x (crossDerivTerm lam o i m) * x m) = 0 := by
      rw [← Finset.mul_sum, hsum, mul_zero]
    unfold cotangentPairing
    rw [Finset.sum_congr rfl fun m _ => hPointwise m, Finset.sum_add_distrib, hZeroTerm, add_zero, Finset.mul_sum]

end PolynomialDecomposition

private theorem coeffs_eq_zero_of_vanishing {E : Type} [Field E] [Infinite E] {g : ℕ} (a : ℕ → E)
    (h : ∀ t : E, t ≠ 0 → ∑ d ∈ Finset.range (g + 1), t ^ d * a d = 0) : ∀ d ≤ g, a d = 0 := by
  classical
  intro d hd
  let p : Polynomial E := ∑ d ∈ Finset.range (g + 1), Polynomial.C (a d) * Polynomial.X ^ d
  have hp : p = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine Set.Infinite.mono ?_ (Set.infinite_univ.diff (Set.finite_singleton (0 : E)))
    intro t ht
    have hPos12 : t ≠ 0 := fun h0 => ht.2 h0
    simp only [Set.mem_setOf_eq, Polynomial.IsRoot, p, Polynomial.eval_finset_sum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [← h t hPos12]
    exact Finset.sum_congr rfl fun d _ => mul_comm _ _
  have hc := congrArg (fun q : Polynomial E => q.coeff d) hp
  simp only [p, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at hc
  rw [Finset.sum_ite_eq] at hc
  simpa [Finset.mem_range, Nat.lt_succ_of_le hd] using hc

theorem lawRepresents_bihomComponents (S : ProductCompatibility) {m n g : ℕ} {σ : Fin m → MvPolynomial (Fin (S.r + 1)) S.k}
    (hσ : Homogeneous2 σ) {law : Fin n → Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k}
    (hL : LawRepresentsDifference S σ law) (hIndexWeightEq : ∀ j l, (law j l).totalDegree ≤ g) :
    LawRepresentsDifference S σ fun (J : Fin n × Fin (g + 1) × Fin (g + 1)) l => bihomComponent J.2.1 J.2.2 (law J.1 l) := by
  classical
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have : Infinite S.E := Infinite.of_injective (Nat.cast : ℕ → S.E) Nat.cast_injective
  intro P Q x y hP hQ hx hy
  obtain ⟨⟨hInvJNonneg, relativeMass, h0⟩, hs⟩ := hL P Q x y hP hQ hx hy
  have hDecomp : ∀ j l, ∑ d ∈ Finset.range (g + 1), ∑ e ∈ Finset.range (g + 1), bihomComponent d e (law j l) = law j l :=
    fun j l => sum_bihomComponents_eq (hIndexWeightEq j l)
  refine ⟨?_, ?_⟩
  · by_contra hc
    push Not at hc
    apply h0
    rw [← hDecomp hInvJNonneg relativeMass, map_sum]
    refine Finset.sum_eq_zero fun d hd => ?_
    rw [map_sum]
    refine Finset.sum_eq_zero fun e he => ?_
    simpa using hc (hInvJNonneg, ⟨d, Finset.mem_range.mp hd⟩, ⟨e, Finset.mem_range.mp he⟩) relativeMass
  · rintro ⟨j, d, e⟩ l hIndexJ
    simp only at hIndexJ ⊢
    have hw : (P - Q).Has2 fun l => aeval (Sum.elim x y) (law hInvJNonneg l) := hs hInvJNonneg relativeMass h0
    set w : Fin (S.r + 1) → S.E := fun l => aeval (Sum.elim x y) (law hInvJNonneg l) with hwInv
    set c : Fin (S.r + 1) → S.E := fun l => aeval (Sum.elim x y) (bihomComponent d e (law j l)) with hcDef
    have hMin2 : ∀ t s : S.E, t ≠ 0 → s ≠ 0 → ∀ a b, w a * aeval (Sum.elim (t • x) (s • y)) (law j b) =
        w b * aeval (Sum.elim (t • x) (s • y)) (law j a) := by
      intro t s ht hs0 a b
      obtain ⟨-, hs'⟩ := hL P Q (t • x) (s • y) hP hQ (hx.smul ht) (hy.smul hs0)
      by_cases hz : ∀ l, aeval (Sum.elim (t • x) (s • y)) (law j l) = 0
      · rw [hz a, hz b, mul_zero, mul_zero]
      · push Not at hz
        obtain ⟨l1, hLamBound2⟩ := hz
        obtain ⟨u, -, hu⟩ := importedLogForms.RationalPoint2.Has2.exists_finite_approx_smul hw (hs' j l1 hLamBound2)
        have ha := congrFun hu a
        have hb := congrFun hu b
        simp only [Pi.smul_apply, smul_eq_mul] at ha hb
        rw [ha, hb]
        ring
    have hExp : ∀ t s : S.E, ∀ b, aeval (Sum.elim (t • x) (s • y)) (law j b) =
        ∑ d' ∈ Finset.range (g + 1), t ^ d' * ∑ e' ∈ Finset.range (g + 1),
          s ^ e' * aeval (Sum.elim x y) (bihomComponent d' e' (law j b)) := by
      intro t s b
      conv_lhs => rw [← hDecomp j b]
      simp only [map_sum, aeval_smul_bihomogeneous (bihomComponent_isBihomogeneous _ _ _), Finset.mul_sum]
      exact Finset.sum_congr rfl fun d' _ => Finset.sum_congr rfl fun e' _ => by ring
    have hCoeffBound : ∀ a b, w a * c b = w b * c a := by
      intro a b
      let F : ℕ → ℕ → S.E := fun d' e' => w a * aeval (Sum.elim x y) (bihomComponent d' e' (law j b)) -
        w b * aeval (Sum.elim x y) (bihomComponent d' e' (law j a))
      have hF : ∀ t s : S.E, t ≠ 0 → s ≠ 0 →
          ∑ d' ∈ Finset.range (g + 1), t ^ d' * ∑ e' ∈ Finset.range (g + 1), s ^ e' * F d' e' = 0 := by
        intro t s ht hs0
        have := hMin2 t s ht hs0 a b
        rw [hExp, hExp, ← sub_eq_zero] at this
        rw [← this, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun d' _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun e' _ => by ring
      have hd : ∀ s : S.E, s ≠ 0 → ∀ d' ≤ g, ∑ e' ∈ Finset.range (g + 1), s ^ e' * F d' e' = 0 :=
        fun s hs0 => coeffs_eq_zero_of_vanishing _ fun t ht => hF t s ht hs0
      have := coeffs_eq_zero_of_vanishing (fun e' => F d e') (fun s hs0 => hd s hs0 d (by omega)) e (by omega)
      simp only [F, sub_eq_zero] at this
      exact this
    obtain ⟨a0, ha0⟩ : ∃ a0, w a0 ≠ 0 := by
      by_contra h
      push Not at h
      exact hw.ne_zero_of_ne_zero (funext h)
    have hc0 : c a0 ≠ 0 := by
      intro h
      apply hIndexJ
      have := hCoeffBound a0 l
      rw [h, mul_zero] at this
      exact (mul_eq_zero.mp this).resolve_left ha0
    have hWeightLeFour : c = (c a0 / w a0) • w := funext fun b => by
      simp only [Pi.smul_apply, smul_eq_mul]
      have := hCoeffBound a0 b
      field_simp
      linear_combination this
    change (P - Q).Has2 c
    rw [hWeightLeFour]
    exact hw.smul (div_ne_zero hc0 ha0)

end ArithmeticResults.LogCotangent2.AdditionLawIdentities
