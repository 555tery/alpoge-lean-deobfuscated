/- Reading edition
Assembles finite and archimedean determinant bounds with Galois averaging to bound the
height, using uniqueness of lying-over primes, factorial valuation bounds and explicit
logarithm estimates.
-/

import P.ExplicitBounds.L.LocalDeterminantFramework
import P.ExplicitBounds.A.AveragedLocalDeterminantEstimates
import P.ExplicitBounds.V.ValuationOrderAtFinitePlaces
import P.ExplicitBounds.I.InertiaPowersFixEmbeddedSubfields
import P.ExplicitBounds.B.BoundedExponentStageIndices

section

noncomputable section
namespace ArithBounds.ProjectiveEstimates.LevelPolynomials
open NumberField IsDedekindDomain ProjectiveEstimates.LevelBounds
  ProjectiveEstimates.IdealPrimes

namespace HeightLowerBoundStatement2

open DeterminantPlaceSums

theorem lies_over_unique {F : Type} [Field F] [NumberField F] {P : Construction6.FinitePlace3 F} {q q' : ℕ} (h
    : Construction6.LiesAbovePrime P q)
    (h' : Construction6.LiesAbovePrime P q') :
    q = q' := by
  by_contra hNonzero
  have hc : IsCoprime (q : ℤ) (q' : ℤ) :=
      Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes h.1 h'.1).2 hNonzero)
  obtain ⟨u, u', hBezout⟩ := hc.map (Int.castRingHom (𝓞 F))
  have h1 : (1 : 𝓞 F) ∈ P.asIdeal := by
    rw [← hBezout]
    exact P.asIdeal.add_mem (P.asIdeal.mul_mem_left _ (by simpa using h.2))
      (P.asIdeal.mul_mem_left _ (by simpa using h'.2))
  exact P.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)

theorem finite_primes_bad_valuation (F : Type) [Field F] [NumberField F] :
    {q : Nat.Primes | ∃ P : Construction6.FinitePlace3 F, Construction6.LiesAbovePrime P q ∧ Construction6.negLogValuation P
        ((q : ℕ) : F) ≠ 1}.Finite := by
  have hD : differentIdeal ℤ (𝓞 F) ≠ 0 := differentIdeal_ne_bot
  refine ((Ideal.finite_factors hD).biUnion fun P _ =>
    (?_ : {q : Nat.Primes | Construction6.LiesAbovePrime P q}.Subsingleton).finite).subset ?_
  · exact fun q hq q' hq' => Subtype.ext (lies_over_unique hq hq')
  · rintro q ⟨P, hP, hNonzero⟩
    refine Set.mem_biUnion (x := P) ?_ hP
    change P.asIdeal ∣ differentIdeal ℤ (𝓞 F)
    rw [dvd_differentIdeal_iff]
    intro hPremise
    apply hNonzero
    rw [IdealPrimes.InertiaPowerRestriction.order_prime_eq_ramification_idx P hP.1 hP.2,
        Ideal.ramificationIdx_eq_one_of_isUnramifiedAt]
    rfl

theorem valuation_galois_conj_eq_one {L : Type} [Field L] [NumberField L] {y : L} {w :
    Construction6.FinitePlace3 L}
    {q : Nat.Primes}
    (hw : Construction6.LiesAbovePrime w q) (hq : q ∉ IdealPrimes.LocalOrbitDeterminants.nonunitPrimes y) (g : L ≃ₐ[ℚ] L) :
        w.valuation L (g y) = 1 := by
  rw [← IdealPrimes.LocalOrbitDeterminants.valuation_comap_place]
  by_contra h
  exact hq ⟨IdealPrimes.LocalOrbitDeterminants.comapPlace g w, IdealPrimes.LocalOrbitDeterminants.lies_over_comap_place g hw,
      h⟩

theorem ratioMatrix_det_galois {F L : Type} [Field F] [NumberField F] [Field L] [CharZero L] {d s : ℕ}
    (x₀ : F)
    (ψ : Fin s → (F →ₐ[ℚ] L)) (u : Fin s → Fin d → ℚ) (g : L ≃ₐ[ℚ] L) :
    (ratioMatrix x₀ (fun a => (g : L →ₐ[ℚ] L).comp (ψ a)) u).det = g (ratioMatrix x₀ ψ u).det := by
  rw [AlgEquiv.map_det]
  rfl

theorem localCorrection_eq {F : Type} [Field F] [NumberField F] (P : Construction6.FinitePlace3 F) (q : ℕ) (x₀ :
    F) :
    localCorrection P q x₀ = if P.valuation F x₀ = 1 ∧ P.valuation F (x₀ - 1) =
        1 then 1 - 1 / (Construction6.negLogValuation P (q : F) : ℝ) else 1 := by
  unfold localCorrection
  split_ifs <;> rfl

theorem average_le_of_le {G : Type} [Fintype G] [Nonempty G] (f : G → ℝ) {c : ℝ} (h : ∀ g, f g ≤ c) :
    (∑ g, f g) / Nat.card G ≤ c := by
  have hn : (0 : ℝ) < Nat.card G := by exact_mod_cast Nat.card_pos
  rw [div_le_iff₀ hn, Nat.card_eq_fintype_card]
  calc ∑ g, f g ≤ ∑ _g : G, c := Finset.sum_le_sum fun g _ => h g
    _ = c * Fintype.card G := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

theorem log_four_pow_le {d : ℕ} (hd : 1 ≤ d) : Real.log (4 * d * 4 ^ d) ≤ 5 * d := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h4 : Real.log 4 ≤ 2 := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [this]
    linarith [Real.log_two_lt_d9]
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_pow]
  have := Real.log_le_self (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
  have hDLogFourLe : (d : ℝ) * Real.log 4 ≤ d * 2 := mul_le_mul_of_nonneg_left h4 (by positivity)
  linarith

theorem padicValNat_factorial_le2 {q : ℕ} (hq : q.Prime) (d : ℕ) :
    padicValNat q d.factorial ≤ d := by
  have := Fact.mk hq
  have h := sub_one_mul_padicValNat_factorial (p := q) d
  have h1 : 1 ≤ q - 1 := by have := hq.two_le; omega
  calc padicValNat q d.factorial ≤ (q - 1) * padicValNat q d.factorial :=
        Nat.le_mul_of_pos_left _ h1
    _ ≤ d := by rw [h]; exact Nat.sub_le _ _

theorem padic_log_bound_le {d s q : ℕ} (hd : 1 ≤ d) (hs : s ≤ d) (hq : q.Prime) (hqLeD : q ≤ d) :
    (s * (1 + d * (padicValNat q d.factorial + Real.logb q (4 * d * 4 ^ d))) : ℝ) * Real.log q ≤
        7 * d ^ 4 := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hs' : (s : ℝ) ≤ d := by exact_mod_cast hs
  have hlq : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  have hLogbMulLog : Real.logb q (4 * d * 4 ^ d) * Real.log q = Real.log (4 * d * 4 ^ d) := by
    rw [Real.logb, div_mul_cancel₀ _ hlq.ne']
  have hLogQLeD : Real.log q ≤ d := by
    have := Real.log_le_sub_one_of_pos (by exact_mod_cast hq.pos : (0 : ℝ) < q)
    have : (q : ℝ) ≤ d := by exact_mod_cast hqLeD
    linarith
  have hFactorialValLeD : (padicValNat q d.factorial : ℝ) ≤ d := by exact_mod_cast padicValNat_factorial_le2 hq d
  have hK := log_four_pow_le hd
  have hK0 : 0 ≤ Real.log (4 * d * 4 ^ d) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ 4 ^ d := one_le_pow₀ (by norm_num)
    nlinarith)
  have e : (s * (1 + d * (padicValNat q d.factorial + Real.logb q (4 * d * 4 ^ d))) : ℝ) *
      Real.log q = s * Real.log q + s * d *
          (padicValNat q d.factorial * Real.log q) + s * d * Real.log (4 * d * 4 ^ d) := by
    rw [← hLogbMulLog]; ring
  have h0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hValuationAux8 : (0 : ℝ) ≤ padicValNat q d.factorial := Nat.cast_nonneg _
  have t1 : (s : ℝ) * Real.log q ≤ d * d := mul_le_mul hs' hLogQLeD hlq.le (by linarith)
  have t2 : (padicValNat q d.factorial : ℝ) * Real.log q ≤ d * d :=
      mul_le_mul hFactorialValLeD hLogQLeD hlq.le (by linarith)
  have hSDLeDSq : (s : ℝ) * d ≤ d * d := mul_le_mul_of_nonneg_right hs' (by linarith)
  have hValLogTermLe : (s : ℝ) * d * (padicValNat q d.factorial * Real.log q) ≤ d * d * (d * d) :=
    mul_le_mul hSDLeDSq t2 (mul_nonneg hValuationAux8 hlq.le) (by positivity)
  have hScaledLogTermLe : (s : ℝ) * d * Real.log (4 * d * 4 ^ d) ≤ d * d * (5 * d) :=
      mul_le_mul hSDLeDSq hK hK0 (by positivity)
  have hOneLeDSq : (1 : ℝ) ≤ d * d := by nlinarith
  have hDSqLeFourth : (d : ℝ) * d ≤ d ^ 4 := by
    calc (d : ℝ) * d = d * d * 1 := by ring
      _ ≤ d * d * (d * d) := mul_le_mul_of_nonneg_left hOneLeDSq (by positivity)
      _ = d ^ 4 := by ring
  have hFiveDCubeLe : (d : ℝ) * d * (5 * d) ≤ 5 * d ^ 4 := by
    have : (d : ℝ) ^ 3 ≤ d ^ 4 := pow_le_pow_right₀ hd' (by norm_num)
    nlinarith
  rw [e]
  nlinarith

theorem log_bound_le {d s : ℕ} (hd : 1 ≤ d) (hs : s ≤ d) :
    s * Real.log 2 + (d + 1) * (7 * d ^ 4) +
        (s * (d * Real.log (4 * d * 4 ^ d) + 2 * Real.log 2) + Real.log s.factorial) ≤
            (factorialSixthPowerBound d : ℝ) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hs' : (s : ℝ) ≤ d := by exact_mod_cast hs
  have h0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hLogTwoLeOne : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hLogTwoNonneg : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have hK := log_four_pow_le hd
  have hfac : Real.log s.factorial ≤ d.factorial := by
    refine (Real.log_le_self (Nat.cast_nonneg _)).trans ?_
    exact_mod_cast Nat.factorial_le hs
  have a1 : (s : ℝ) * Real.log 2 ≤ d := by nlinarith
  have a2 : (s : ℝ) * (d * Real.log (4 * d * 4 ^ d) + 2 * Real.log 2) ≤ d * (d * (5 * d) + 2) := by
    have : (d : ℝ) * Real.log (4 * d * 4 ^ d) + 2 * Real.log 2 ≤ d * (5 * d) + 2 := by
      have := mul_le_mul_of_nonneg_left hK (by linarith : (0 : ℝ) ≤ d)
      linarith
    have hp : 0 ≤ (d : ℝ) * Real.log (4 * d * 4 ^ d) + 2 * Real.log 2 := by
      have hK0 : 0 ≤ Real.log (4 * d * 4 ^ d) := Real.log_nonneg (by
        have : (1 : ℝ) ≤ 4 ^ d := one_le_pow₀ (by norm_num)
        nlinarith)
      positivity
    exact mul_le_mul hs' this hp (by linarith)
  have hTotalLogBound : s * Real.log 2 + (d + 1) * (7 * d ^ 4) +
      (s * (d * Real.log (4 * d * 4 ^ d) + 2 * Real.log 2) + Real.log s.factorial) ≤
      ((22 * d ^ 5 + d.factorial : ℕ) : ℝ) := by
    push_cast
    have p1 : (d : ℝ) ≤ d ^ 5 := by
      calc (d : ℝ) = d ^ 1 := (pow_one _).symm
        _ ≤ d ^ 5 := pow_le_pow_right₀ hd' (by norm_num)
    have hDCubeLeFifth : (d : ℝ) ^ 3 ≤ d ^ 5 := pow_le_pow_right₀ hd' (by norm_num)
    have hDFourthLeFifth : (d : ℝ) ^ 4 ≤ d ^ 5 := pow_le_pow_right₀ hd' (by norm_num)
    have e2 : (d : ℝ) * (d * (5 * d) + 2) = 5 * d ^ 3 + 2 * d := by ring
    have hExpandFourthTerm : ((d : ℝ) + 1) * (7 * d ^ 4) = 7 * d ^ 5 + 7 * d ^ 4 := by ring
    nlinarith
  refine hTotalLogBound.trans ?_
  have hN : 24 ≤ (d + 3).factorial := by
    have := Nat.factorial_le (show 4 ≤ d + 3 by omega)
    simpa [Nat.factorial] using this
  have hDLeFactorial : d ≤ (d + 3).factorial := (by omega : d ≤ d + 3).trans (Nat.self_le_factorial _)
  have hfN : d.factorial ≤ (d + 3).factorial := Nat.factorial_le (by omega)
  have key : 22 * d ^ 5 + d.factorial ≤ (d + 3).factorial ^ 6 := by
    set N := (d + 3).factorial
    have hDFifthLeNFifth : d ^ 5 ≤ N ^ 5 := Nat.pow_le_pow_left hDLeFactorial 5
    have hNLeFifth : N ≤ N ^ 5 := Nat.le_self_pow (by norm_num) N
    have hScaledFifthLeSixth : 23 * N ^ 5 ≤ N ^ 6 := by
      calc 23 * N ^ 5 ≤ N * N ^ 5 := Nat.mul_le_mul_right _ (by omega)
        _ = N ^ 6 := by ring
    omega
  unfold factorialSixthPowerBound
  exact_mod_cast key

end HeightLowerBoundStatement2

open HeightLowerBoundStatement2 DeterminantPlaceSums in
theorem height_lower_bound : HeightLowerBoundStatement2 := by
  intro hGBound hSM hMSq hGProperty hL hKeyLe hCA hAAux hTrans hA2 F ι _ _ d s e x₀ v x V hd hx0 hx1 hli hAlong hsym
  have hInputSpec : IsAdmissibleRatioData d s e x₀ v x V := ⟨hd, hx0, hx1, hli, hAlong, hsym⟩
  have hOneLeD : 1 ≤ d := hd ▸ Module.finrank_pos
  have hSLeD : s ≤ d := by
    have := hli.fintype_card_le_finrank
    simpa using this
  obtain ⟨L, _, _, _, ⟨σ⟩⟩ := hGBound F d hd
  obtain ⟨A, hA⟩ := hSM F L d s x₀ σ v hd hli fun b => by
    obtain ⟨γ, hγ⟩ := hAlong (Pi.single b 1)
    refine ⟨γ, ?_⟩
    have hu : (fun l => ∑ b', (Pi.single b (1 : ℚ) : Fin s → ℚ) b' * v b' l) = v b := by
      funext l
      simp [Pi.single_apply]
    rwa [hu] at hγ
  set M := (ratioMatrix x₀ (fun a => σ (A a)) v).det
  have hMNeZero : M ≠ 0 := hA
  set ψ : (L ≃ₐ[ℚ] L) → Fin s → (F →ₐ[ℚ] L) := fun g a => (g : L →ₐ[ℚ] L).comp (σ (A a))
  have hDetMul : ∀ g (C : Matrix (Fin s) (Fin s) ℚ), (ratioMatrix x₀ (ψ g) (C * v)).det =
      (C.det : L) * g M := fun g C => by
    rw [hMSq F L d s x₀ (ψ g) C v]
    exact congrArg _ (ratioMatrix_det_galois x₀ (fun a => σ (A a)) v g)
  have hψ : ∀ g a y, ψ g a y = g (σ (A a) y) := fun _ _ _ => rfl
  have hMapMNeZero : ∀ g : L ≃ₐ[ℚ] L, g M ≠ 0 := fun g => (map_ne_zero g).2 hMNeZero
  have hDetNeZero : ∀ g, (ratioMatrix x₀ (ψ g) v).det ≠ 0 := fun g => by
    rw [show (ratioMatrix x₀ (ψ g) v).det = g M from ratioMatrix_det_galois x₀ (fun a => σ (A a)) v g]
    exact hMapMNeZero g
  have hExistsPlaceOver : ∀ q : Nat.Primes, ∃ w : Construction6.FinitePlace3 L, Construction6.LiesAbovePrime w q :=
      fun q => IdealPrimes.LocalOrbitDeterminants.exists_lies_over_prime q.2
  choose w hw using hExistsPlaceOver
  obtain ⟨τ⟩ : Nonempty (L →+* ℂ) := inferInstance
  have hPrimeEmbedding :=
      fun (q : Nat.Primes) (g : L ≃ₐ[ℚ] L) (a : Fin s) =>
          IdealPrimes.LocalOrbitDeterminants.exists_range_eq_approxClosure (ψ g a) (hw q)
  choose P hP using hPrimeEmbedding
  have hEmbeddingXNeZero : ∀ a, σ (A a) x₀ ≠ 0 := fun a => (map_ne_zero (σ (A a))).2 hx0
  have hσ1 : ∀ a, 1 - σ (A a) x₀ ≠ 0 := fun a => by
    rw [← map_one (σ (A a)), ← map_sub]
    exact (map_ne_zero (σ (A a))).2 (sub_ne_zero.2 hx1.symm)
  have hfin : ((⋃ a : Fin s, IdealPrimes.LocalOrbitDeterminants.nonunitPrimes (σ (A a) x₀) ∪
      IdealPrimes.LocalOrbitDeterminants.nonunitPrimes
          (1 - σ (A a) x₀)) ∪ IdealPrimes.LocalOrbitDeterminants.nonunitPrimes M ∪
      {q : Nat.Primes | ∃ Q : Construction6.FinitePlace3 F, Construction6.LiesAbovePrime Q q ∧ Construction6.negLogValuation
          Q ((q : ℕ) : F) ≠ 1}).Finite :=
    ((Set.finite_iUnion
        fun a => (IdealPrimes.LocalOrbitDeterminants.finite_nonunit_primes_of_ne_zero (hEmbeddingXNeZero a)).union
            (IdealPrimes.LocalOrbitDeterminants.finite_nonunit_primes_of_ne_zero (hσ1 a))).union
      (IdealPrimes.LocalOrbitDeterminants.finite_nonunit_primes_of_ne_zero hMNeZero)).union (finite_primes_bad_valuation F)
  obtain ⟨S, hPrimeSetEq⟩ : ∃ S : Finset Nat.Primes, S = (Finset.range (d + 1)).preimage
      (fun q : Nat.Primes => (q : ℕ)) (fun _ _ _ _ h => Subtype.ext h) ∪ hfin.toFinset :=
    ⟨_, rfl⟩
  have hoff : ∀ q ∉ S, d < (q : ℕ) ∧ (∀ a, q ∉ IdealPrimes.LocalOrbitDeterminants.nonunitPrimes (σ (A a) x₀) ∧
      q ∉ IdealPrimes.LocalOrbitDeterminants.nonunitPrimes (1 - σ (A a) x₀)) ∧ q ∉
          IdealPrimes.LocalOrbitDeterminants.nonunitPrimes M ∧ ∀ Q : Construction6.FinitePlace3 F,
              Construction6.LiesAbovePrime Q q →
          Construction6.negLogValuation Q ((q : ℕ) : F) = 1 := by
    intro q hq
    have h1 : q ∉ (Finset.range (d + 1)).preimage (fun q : Nat.Primes => (q : ℕ))
        (fun _ _ _ _ h => Subtype.ext h) := fun h => hq (hPrimeSetEq ▸ Finset.mem_union_left _ h)
    have h2 : q ∉ hfin.toFinset := fun h => hq (hPrimeSetEq ▸ Finset.mem_union_right _ h)
    replace h1 : ¬ (q : ℕ) < d + 1 := fun h => h1 (Finset.mem_preimage.2 (Finset.mem_range.2 h))
    rw [Set.Finite.mem_toFinset] at h2
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists, not_and,
        not_not] at h2
    exact ⟨by omega, h2.1.1, h2.1.2, h2.2⟩
  have hn : (0 : ℝ) < Nat.card (L ≃ₐ[ℚ] L) := by exact_mod_cast Nat.card_pos
  have hPlaceOverSpec := fun q : Nat.Primes => ProjectiveEstimates.ValuationBounds3.valuation_order_statement_holds L (w q) q (hw q)
  have hunit : ∀ q ∉ S, ∀ (g : L ≃ₐ[ℚ] L) a, (w q).valuation L (g (σ (A a) x₀)) = 1 ∧
      (w q).valuation L (1 - g (σ (A a) x₀)) = 1 := by
    intro q hq g a
    refine ⟨valuation_galois_conj_eq_one (hw q) ((hoff q hq).2.1 a).1 g, ?_⟩
    rw [show 1 - g (σ (A a) x₀) = g (1 - σ (A a) x₀) by simp]
    exact valuation_galois_conj_eq_one (hw q) ((hoff q hq).2.1 a).2 g
  let primeEmbeddingSum : Nat.Primes → (L ≃ₐ[ℚ] L) → ℝ :=
      fun q g => ∑ a, Construction6.localValuationContribution (Construction6.normalizedOrder (w q) q) (g (σ (A a) x₀))
  let largePrimeSum : Nat.Primes → (L ≃ₐ[ℚ] L) → ℝ :=
      fun q g => if d < (q : ℕ) then ∑ a, localCorrection (P q g a) q x₀ else
    s * (1 + d * (padicValNat q d.factorial + Real.logb q (4 * d * 4 ^ d)))
  let primeValueM : Nat.Primes → (L ≃ₐ[ℚ] L) → ℝ := fun q g => Construction6.normalizedOrder (w q) q (g M)
  let archEmbeddingSum : (L ≃ₐ[ℚ] L) → ℝ :=
      fun g => ∑ a, Construction6.localValuationContribution (fun y => -Real.log ‖τ y‖) (g (σ (A a) x₀))
  let m768693 : (L ≃ₐ[ℚ] L) → ℝ := fun g => -Real.log ‖τ (g M)‖
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = s * (d * Real.log (4 * d * 4 ^ d) + 2 * Real.log 2) + Real.log
      s.factorial :=
    ⟨_, rfl⟩
  have hloc : ∀ (q : Nat.Primes) g (C : Matrix (Fin s) (Fin s) ℚ), C.det ≠ 0 →
      (∀ a, PadicIntegralRow q x ((C * V) a)) → primeEmbeddingSum q g - largePrimeSum q g - primeValueM q g ≤ padicValRat q C.det := by
    intro q g C hC hqCondition
    have hb : primeEmbeddingSum q g - largePrimeSum q g ≤ Construction6.normalizedOrder (w q) q (ratioMatrix x₀ (ψ g) (C *
        v)).det := by
      by_cases hq : d < (q : ℕ)
      · have := hGProperty F L ι d s e x₀ v x V (ψ g) (P q g) (w q) q C hInputSpec (hw q) hq (hP q g)
            (hDetNeZero g) hC hqCondition
        simp only [largePrimeSum, ite_eq_left hq, primeEmbeddingSum, ← Finset.sum_sub_distrib]
        exact this
      · have := hL F L ι d s e x₀ v x V (ψ g) (w q) q C hInputSpec (hw q) (hDetNeZero g) hC hqCondition
        simp only [largePrimeSum, ite_eq_right hq, primeEmbeddingSum]
        exact this
    have hC' : ((C.det : ℚ) : L) ≠ 0 := by exact_mod_cast hC
    rw [hDetMul, (hPlaceOverSpec q).2.1 _ _ hC' (hMapMNeZero g), (hPlaceOverSpec q).1 _ hC] at hb
    simp only [primeValueM]
    linarith
  have hinf : ∀ g (C : Matrix (Fin s) (Fin s) ℚ), C.det ≠ 0 → (∀ a l, |(C * V) a l / x l| ≤ 1) →
      archEmbeddingSum g - K - m768693 g ≤ -Real.log |(C.det : ℝ)| := by
    intro g C hC hTransferCondition
    have := hKeyLe F L ι d s e x₀ v x V (ψ g) τ C hInputSpec (hDetNeZero g) hC hTransferCondition
    have h1 : |((C.det : ℚ) : ℝ)| ≠ 0 := abs_ne_zero.2 (by exact_mod_cast hC)
    have h2 : ‖τ (g M)‖ ≠ 0 := norm_ne_zero_iff.2 ((map_ne_zero τ).2 (hMapMNeZero g))
    rw [hDetMul, map_mul, map_ratCast, norm_mul, Complex.norm_ratCast, Real.log_mul h1 h2,
        ← hK] at this
    simp only [hψ] at this
    simp only [archEmbeddingSum, m768693]
    linarith
  let o : Nat.Primes → ℝ := fun q =>
    if q ∈ S then (∑ g, (primeEmbeddingSum q g - largePrimeSum q g - primeValueM q g)) / Nat.card (L ≃ₐ[ℚ] L) else 0
  let o' : ℝ := (∑ g, (archEmbeddingSum g - K - m768693 g)) / Nat.card (L ≃ₐ[ℚ] L)
  refine ⟨S, o, o', fun q hq => by simp [o, hq], ?_, fun C hC => ⟨fun q hqCondition => ?_, fun hTransferCondition => ?_⟩⟩
  rotate_left
  · by_cases hqMem5 : q ∈ S
    · simp only [o, ite_eq_left hqMem5]
      exact average_le_of_le _ fun g => hloc q g C hC hqCondition
    · simp only [o, ite_eq_right hqMem5]
      have h := hloc q 1 C hC hqCondition
      obtain ⟨hqLeD, -, hMq, hOffAux⟩ := hoff q hqMem5
      have hc : primeEmbeddingSum q 1 = 0 := by
        refine Finset.sum_eq_zero fun a _ => ?_
        have hu := hunit q hqMem5 1 a
        have h0 := ((hPlaceOverSpec q).2.2 _ ((map_ne_zero _).2 (hEmbeddingXNeZero a))).2.1 hu.1
        have h1 := ((hPlaceOverSpec q).2.2 _ (by simpa using hσ1 a)).2.1 hu.2
        simp only [Construction6.localValuationContribution, h0, h1, max_self, neg_zero, add_zero, sub_zero]
      have hl : largePrimeSum q 1 = 0 := by
        simp only [largePrimeSum, ite_eq_left hqLeD]
        refine Finset.sum_eq_zero fun a _ => ?_
        have hPa := hP q 1 a
        have hPLiesOver : Construction6.LiesAbovePrime (P q 1 a) q := ⟨q.2,
            (IdealPrimes.LocalOrbitDeterminants.valuation_nat_lt_one_iff_mem _ q).1 ((hPa q).2 (by
          rw [map_natCast]
          exact (IdealPrimes.LocalOrbitDeterminants.valuation_nat_lt_one_iff_mem _ q).2 (hw q).2))⟩
        have hValuationAux8 : (P q 1 a).valuation F x₀ = 1 :=
            (IdealPrimes.LocalOrbitDeterminants.valuation_eq_one_iff_of_restriction hPa hx0).2 (hunit q hqMem5 1 a).1
        have hv1 : (P q 1 a).valuation F (x₀ - 1) = 1 := by
          refine (IdealPrimes.LocalOrbitDeterminants.valuation_eq_one_iff_of_restriction hPa (sub_ne_zero.2 hx1)).2
              ?_
          rw [map_sub, map_one, Valuation.map_sub_swap]
          exact (hunit q hqMem5 1 a).2
        rw [localCorrection_eq, ite_eq_left ⟨hValuationAux8, hv1⟩, hOffAux _ hPLiesOver]
        simp
      have hm : primeValueM q 1 = 0 := by
        simp only [primeValueM, AlgEquiv.one_apply]
        exact IdealPrimes.LocalOrbitDeterminants.normalized_order_zero_off_exceptional (hw q) hMq
      rw [hc, hl, hm] at h
      linarith
  · exact average_le_of_le _ fun g => hinf g C hC hTransferCondition
  · have hT : ∑ q ∈ S, o q * Real.log (q : ℕ) + o' =
        IdealPrimes.DeterminantPlaceSums.total_layout_size_le S
            (fun q g => primeEmbeddingSum q g - largePrimeSum q g - primeValueM q g) (fun g =>
                archEmbeddingSum g - K - m768693 g) / Nat.card
            (L ≃ₐ[ℚ] L) := by
      simp only [IdealPrimes.DeterminantPlaceSums.total_layout_size_le, o, o']
      rw [add_div, Finset.sum_div S]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun q hq => ?_) rfl
      rw [ite_eq_left hq, div_mul_eq_mul_div, Finset.sum_mul]
    have hsplit : IdealPrimes.DeterminantPlaceSums.total_layout_size_le S
        (fun q g => primeEmbeddingSum q g - largePrimeSum q g - primeValueM q g) (fun g => archEmbeddingSum g - K - m768693 g) =
        IdealPrimes.DeterminantPlaceSums.total_layout_size_le S primeEmbeddingSum archEmbeddingSum - ∑ q ∈ S,
            ∑ g, largePrimeSum q g * Real.log (q : ℕ) -
            Nat.card (L ≃ₐ[ℚ] L) * K -
          IdealPrimes.DeterminantPlaceSums.total_layout_size_le S primeValueM m768693 := by
      simp only [IdealPrimes.DeterminantPlaceSums.total_layout_size_le, sub_mul, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ,
        nsmul_eq_mul, Nat.card_eq_fintype_card]
      ring
    have h1 : (s : ℝ) * ((StatementData.ht x₀ - Real.log 2) * Nat.card (L ≃ₐ[ℚ] L)) ≤
        IdealPrimes.DeterminantPlaceSums.total_layout_size_le S primeEmbeddingSum archEmbeddingSum := by
      have he : IdealPrimes.DeterminantPlaceSums.total_layout_size_le S primeEmbeddingSum archEmbeddingSum = ∑ a,
          IdealPrimes.DeterminantPlaceSums.total_layout_size_le S
              (fun q g => Construction6.localValuationContribution (Construction6.normalizedOrder (w q) q) (g (σ (A a) x₀)))
          (fun g => Construction6.localValuationContribution (fun y => -Real.log ‖τ y‖) (g (σ (A a) x₀))) := by
        rw [← IdealPrimes.DeterminantPlaceSums.weighted_place_sum_sum S Finset.univ
            (fun a q g => Construction6.localValuationContribution (Construction6.normalizedOrder (w q) q) (g (σ (A a) x₀)))
          (fun a g => Construction6.localValuationContribution (fun y => -Real.log ‖τ y‖) (g (σ (A a) x₀)))]
        congr 1
        · funext q g
          simp [primeEmbeddingSum, Finset.sum_apply]
        · funext g
          simp [archEmbeddingSum, Finset.sum_apply]
      rw [he]
      have hper : ∀ a, (StatementData.ht x₀ - Real.log 2) * Nat.card (L ≃ₐ[ℚ] L) ≤
          IdealPrimes.DeterminantPlaceSums.total_layout_size_le S
              (fun q g => Construction6.localValuationContribution (Construction6.normalizedOrder (w q) q) (g (σ (A a) x₀)))
            (fun g => Construction6.localValuationContribution (fun y => -Real.log ‖τ y‖) (g (σ (A a) x₀))) := by
        intro a
        have := hCA L F (σ (A a)) w τ x₀ S hw hx0 hx1 (fun q hq g => hunit q hq g a)
        simp only [finsum_eq_sum_of_fintype] at this
        rw [le_div_iff₀ hn] at this
        exact this
      calc (s : ℝ) * ((StatementData.ht x₀ - Real.log 2) * Nat.card (L ≃ₐ[ℚ] L)) =
            ∑ _a : Fin s, (StatementData.ht x₀ - Real.log 2) * Nat.card (L ≃ₐ[ℚ] L) := by simp
        _ ≤ _ := Finset.sum_le_sum fun a _ => hper a
    have h2 : ∑ q ∈ S, ∑ g, largePrimeSum q g * Real.log (q : ℕ) ≤
        Nat.card (L ≃ₐ[ℚ] L) * (s * (StatementData.logarithmicRadical2 x₀ + Real.log |(discr F : ℝ)| / d)) +
          Nat.card (L ≃ₐ[ℚ] L) * ((d + 1) * (7 * d ^ 4)) := by
      rw [← Finset.sum_filter_add_sum_filter_not S (fun q : Nat.Primes => d < (q : ℕ))]
      refine add_le_add ?_ ?_
      · have hr : ∀ a, ∑ q ∈ S.filter (fun q : Nat.Primes => d < (q : ℕ)), ∑ g,
            localCorrection (P q g a) q x₀ * Real.log (q : ℕ) ≤
              Nat.card (L ≃ₐ[ℚ] L) * (StatementData.logarithmicRadical2 x₀ + Real.log |(discr F : ℝ)| / d) := by
          intro a
          have := hA2 hTrans L F (σ (A a)) w x₀ (fun q g => P q g a)
              (S.filter fun q : Nat.Primes => d < (q : ℕ))
            hw hx0 hx1 (fun q g y => hP q g a y)
          simp only [finsum_eq_sum_of_fintype, hd] at this
          rw [div_le_iff₀ hn] at this
          simp only [localCorrection_eq]
          linarith
        calc ∑ q ∈ S.filter (fun q : Nat.Primes => d < (q : ℕ)), ∑ g, largePrimeSum q g * Real.log (q : ℕ) =
              ∑ q ∈ S.filter (fun q : Nat.Primes => d < (q : ℕ)), ∑ g, ∑ a,
                localCorrection (P q g a) q x₀ * Real.log (q : ℕ) :=
            Finset.sum_congr rfl fun q hq => Finset.sum_congr rfl fun g _ => by
              simp only [largePrimeSum, ite_eq_left (Finset.mem_filter.1 hq).2, Finset.sum_mul]
          _ = ∑ q ∈ S.filter (fun q : Nat.Primes => d < (q : ℕ)), ∑ a, ∑ g,
                localCorrection (P q g a) q x₀ * Real.log (q : ℕ) :=
            Finset.sum_congr rfl fun q _ => Finset.sum_comm
          _ = ∑ a, ∑ q ∈ S.filter (fun q : Nat.Primes => d < (q : ℕ)), ∑ g,
                localCorrection (P q g a) q x₀ * Real.log (q : ℕ) := Finset.sum_comm
          _ ≤ ∑ _a : Fin s, Nat.card (L ≃ₐ[ℚ] L) *
              (StatementData.logarithmicRadical2 x₀ + Real.log |(discr F : ℝ)| / d) :=
            Finset.sum_le_sum fun a _ => hr a
          _ = _ := by simp; ring
      · have hcard : (S.filter fun q : Nat.Primes => ¬ d < (q : ℕ)).card ≤ d + 1 := by
          have := Finset.card_le_card_of_injOn (s := S.filter fun q : Nat.Primes => ¬ d < (q : ℕ))
            (t := Finset.range (d + 1)) (fun q : Nat.Primes => (q : ℕ))
            (fun q hq => by
              rw [Finset.mem_coe, Finset.mem_filter] at hq
              rw [Finset.mem_coe, Finset.mem_range]
              show (q : ℕ) < d + 1
              omega)
            (fun a _ b _ hab => Subtype.ext hab)
          simpa using this
        calc ∑ q ∈ S.filter (fun q : Nat.Primes => ¬ d < (q : ℕ)), ∑ g, largePrimeSum q g * Real.log (q : ℕ)
            ≤ ∑ q ∈ S.filter (fun q : Nat.Primes => ¬ d < (q : ℕ)),
                (Nat.card (L ≃ₐ[ℚ] L) : ℝ) * (7 * d ^ 4) := by
              refine Finset.sum_le_sum fun q hq => ?_
              have hqLeD := (Finset.mem_filter.1 hq).2
              simp only [largePrimeSum, ite_eq_right hqLeD, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
                ← Nat.card_eq_fintype_card]
              exact mul_le_mul_of_nonneg_left (padic_log_bound_le hOneLeD hSLeD q.2 (by omega)) hn.le
          _ = (S.filter fun q : Nat.Primes => ¬ d < (q : ℕ)).card *
              (Nat.card (L ≃ₐ[ℚ] L) * (7 * d ^ 4)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (d + 1) * (Nat.card (L ≃ₐ[ℚ] L) * (7 * d ^ 4)) := by
              refine mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
          _ = _ := by ring
    have h3 : IdealPrimes.DeterminantPlaceSums.total_layout_size_le S primeValueM m768693 = 0 := by
      have := IdealPrimes.DeterminantPlaceSums.averaged_place_sum_mul_card w τ id M S fun q hq g => by
        rw [id, ← IdealPrimes.LocalOrbitDeterminants.normalized_order_comap_place]
        exact IdealPrimes.LocalOrbitDeterminants.normalized_order_zero_off_exceptional
            (IdealPrimes.LocalOrbitDeterminants.lies_over_comap_place g (hw q)) (hoff q hq).2.2.1
      rw [hAAux L w τ M hw hMNeZero, zero_mul] at this
      exact this.symm
    have hc := mul_le_mul_of_nonneg_left (log_bound_le hOneLeD hSLeD) hn.le
    rw [← hK] at hc
    rw [hT, le_div_iff₀ hn, hsplit, h3]
    nlinarith

end ArithBounds.ProjectiveEstimates.LevelPolynomials
