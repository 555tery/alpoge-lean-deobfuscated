/- Reading edition
Combines bounds on discriminant prime powers with inertia conditions to bound the
logarithmic discriminant using exceptional prime norms and the base field discriminant.
-/

import P.ExplicitBounds.E.EtaleChartsAndSectionDifferentials
import P.ExplicitBounds.P.PadicRootsOfUnityAndNormDescent

open ArithBounds.IsArithmeticSubgroup ArithBounds.EffectiveBounds ArithBounds.Embedding6
namespace ArithBounds.TorsionTower

open NumberField Module Real IntermediateField Finset

theorem discr_prime_power_le {k : Type} [Field k] [NumberField k] {n p : ℕ}
    [hp : Fact p.Prime]
    (hn : finrank ℚ k ≤ n) :
      p ^ (discr k).natAbs.factorization p ≤ p ^ ((n ^ n + 1) * (2 * (n ^ n) ^ 2)) := by
  have : IsAlgClosure ℚ AlgebraicClosureRat := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ AlgebraicClosureRat := IsAlgClosure.isGalois ℚ AlgebraicClosureRat
  let _ : Algebra k AlgebraicClosureRat := (IsAlgClosed.lift : k →ₐ[ℚ] AlgebraicClosureRat).toRingHom.toAlgebra
  have : IsScalarTower ℚ k AlgebraicClosureRat := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  let L := normalClosure ℚ k AlgebraicClosureRat
  have : NumberField L := ⟨⟩
  have : Normal ℚ L := normalClosure.normal ℚ k AlgebraicClosureRat
  have : IsGalois ℚ L := ⟨⟩
  have h0 : 0 < n := finrank_pos.trans_le hn
  have h1 : finrank ℚ L ≤ n ^ n := (normal_closure_finrank_le_self_pow k).trans
    ((Nat.pow_le_pow_left hn _).trans (Nat.pow_le_pow_right h0 hn))
  have h2 : 0 < finrank ℚ L * p := Nat.mul_pos finrank_pos hp.out.pos
  have h3 := IndexSet.one_le_pow_mul_discr_norm (p := p) (K := L) (R := (finrank ℚ L * p : ℕ)) (by
    exact_mod_cast h2)
    IndexSet.exists_separating_integer_of_galois
  obtain ⟨c, hc⟩ := discr_dvd_discr k L
  have h4 : ‖(discr L : PadicAlgCl p)‖ ≤ ‖((discr k).natAbs : PadicAlgCl p)‖ := by
    rw [hc, Int.cast_mul, norm_mul, norm_natAbs]
    exact mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one _ _)
  have h5 := torsionInput.norm_natCast_mul_ordProj_eq_one (p := p) (Int.natAbs_ne_zero.2 (discr_ne_zero k))
  have h6 : ((p ^ (discr k).natAbs.factorization p : ℕ) : ℝ) ≤
      ((finrank ℚ L * p : ℕ) : ℝ) ^ (2 * finrank ℚ L ^ 2) := by
    calc _ ≤ ((finrank ℚ L * p : ℕ) : ℝ) ^ (2 * finrank ℚ L ^ 2) *
          ‖((discr k).natAbs : PadicAlgCl p)‖ * (p ^ (discr k).natAbs.factorization p : ℕ) :=
          le_mul_of_one_le_left (by positivity) (h3.trans (by gcongr))
      _ = _ := by rw [mul_assoc, h5, mul_one]
  refine (Nat.cast_le (α := ℝ)).1 (h6.trans ?_)
  norm_cast
  rw [pow_mul p, pow_succ p]
  exact (Nat.pow_le_pow_left (Nat.mul_le_mul_right p (h1.trans (Nat.lt_pow_self hp.out.one_lt).le))
    _).trans
    (Nat.pow_le_pow_right (Nat.mul_pos (pow_pos hp.out.pos _) hp.out.pos) (by gcongr))

theorem discr_le_pow_of_prime_support {k : Type} [Field k] [NumberField k] {n Q : ℕ} (hn : finrank ℚ k ≤ n)
    (hQ : Q ≠ 0)
    (h : ∀ p : ℕ, p.Prime → p ∣ (discr k).natAbs → p ∣ Q) :
    (discr k).natAbs ≤ Q ^ ((n ^ n + 1) * (2 * (n ^ n) ^ 2)) := by
  rw [← Nat.prod_factorization_pow_eq_self (Int.natAbs_ne_zero.2 (discr_ne_zero k)), Finsupp.prod,
    Nat.support_factorization]
  refine (prod_le_prod fun p hp => discr_prime_power_le
    (hp := ⟨Nat.prime_of_mem_primeFactors hp⟩) hn).trans ?_
  rw [prod_pow]
  exact Nat.pow_le_pow_left (Nat.le_of_dvd hQ.bot_lt (prod_primes_dvd Q
    (fun p hp => (Nat.prime_of_mem_primeFactors hp).prime)
    fun p hp => h p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp))) _

variable {K L : AlgebraicIntermediateField2} [NumberField K] [NumberField L]

theorem discr_not_dvd_of_inertia_fixes {p : ℕ} [Fact p.Prime] (hK : ¬ p ∣ (discr K).natAbs)
    (h : ∀ w : Place4 K, dividesInteger w p → ∀ g, IsInertiaElement w g → ∀ z ∈ L, g.1 z = z) :
      ¬ p ∣ (discr L).natAbs := fun hd => by
  have hu : HasIntegralPadicNormExponents L p := fun ι z hz => by
    let _ := ι.toAlgebra
    have : Algebra.IsAlgebraic L AlgebraicClosureRat := Algebra.IsAlgebraic.tower_top (K := ℚ) _
    let e : AlgebraicClosureRat →ₐ[L] PadicAlgCl p := IsAlgClosed.lift
    have he : e.toRingHom z = ι z := e.commutes z
    let j := e.toRingHom.comp (algebraMap K AlgebraicClosureRat)
    obtain ⟨y, hy⟩ :=
      IndexSet.inertia_fixed_norm_descent K p e.toRingHom z fun g hg => h (IndexSet.primeOfPadicEmbedding j)
      (by simpa [dividesInteger] using (IndexSet.natCast_mem_ideal_iff_dvd j).2 dvd_rfl) g ⟨⟨p,
        e.toRingHom, fun _ => Iff.rfl⟩, hg⟩ z z.2
    rw [he] at hy
    rw [hy]
    refine IndexSet.integral_norm_exponents_of_not_dvd_discr (mt Int.natCast_dvd.1 hK) j y ?_
    rintro rfl
    exact hz (by simpa using hy)
  have h2 := IndexSet.one_le_pow_mul_discr_norm le_rfl (IndexSet.exists_separating_integer_unramified hu)
  rw [one_pow, one_mul, ← norm_natAbs] at h2
  exact absurd (torsionInput.norm_natCast_lt_one_iff_dvd.2 hd) (not_lt.2 h2)

theorem computable_discr_exponent_bound : Computable discrExponentBound := by
  have h : Primrec fun n : ℕ => n ^ n := PrimitiveRecursiveBounds.primrec_nat_pow4.comp .id .id
  exact (Primrec.nat_mul.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.succ.comp h)
    (Primrec.nat_mul.comp (.const 2) (PrimitiveRecursiveBounds.primrec_nat_pow4.comp h (.const 2)))) .id)
      (Primrec.succ.comp h)).to_comp

theorem log_discr_tower_le {n : ℕ} (hn : finrank ℚ L ≤ n) (S : Finset (Place4 K))
    (h : ∀ w ∉ S, ¬ dividesInteger w n.factorial → ∀ g, IsInertiaElement w g → ∀ z ∈ L, g.1 z = z) :
    log |(discr L : ℝ)| ≤ discrExponentBound n * (∑ w ∈ S,
      log (Ideal.absNorm w.asIdeal) + log |(discr K : ℝ)| + 1) := by
  have hNonzero (w : Place4 K) : Ideal.absNorm w.asIdeal ≠ 0 :=
    mt Ideal.absNorm_eq_zero_iff.1 w.ne_bot
  have hS := prod_ne_zero_iff.2 fun w (_ : w ∈ S) => hNonzero w
  have hD := Int.natAbs_ne_zero.2 (discr_ne_zero K)
  have hF := n.factorial_ne_zero
  have habs (a : ℤ) : |(a : ℝ)| = a.natAbs := by rw [Nat.cast_natAbs, Int.cast_abs]
  have hf : log n.factorial ≤ (n ^ n : ℕ) :=
    (log_le_self (Nat.cast_nonneg _)).trans (Nat.cast_le.2 n.factorial_le_pow)
  have key {c x : ℝ} {a : ℕ} (hx : 0 ≤ x) (hc : 0 ≤ c) (ha : c ≤ a) :
      c * (log n.factorial + x) ≤ (a * (n ^ n + 1) : ℕ) * (x + 1) := by
    rw [Nat.cast_mul, mul_assoc, Nat.cast_succ]
    exact mul_le_mul ha (by nlinarith [mul_nonneg (n ^ n).cast_nonneg hx]) (by
      positivity) a.cast_nonneg
  rw [← log_prod fun w _ => Nat.cast_ne_zero.2 (hNonzero w), ← Nat.cast_prod, habs, habs]
  have := discr_le_pow_of_prime_support hn (mul_ne_zero hF (mul_ne_zero hS hD)) fun p hp hd => by
    have := Fact.mk hp
    by_contra hc
    simp only [hp.dvd_mul, not_or] at hc
    have hw {w : Place4 K} {a : ℕ} (hp' : dividesInteger w p) (ha : dividesInteger w a) : p ∣ a :=
      by_contra fun hx => by
      obtain ⟨u, v, e⟩ :=
        (Nat.isCoprime_iff_coprime.2 (hp.coprime_iff_not_dvd.2 hx)).map (Int.castRingHom (𝓞 K))
      exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2
        (e ▸ add_mem (Ideal.mul_mem_left _ _ hp') (Ideal.mul_mem_left _ _ ha)))
    exact discr_not_dvd_of_inertia_fixes hc.2.2 (fun w hp' => h w (fun hm => hc.2.1 ((hw hp'
      (by simpa [dividesInteger] using Ideal.absNorm_mem w.asIdeal)).trans (dvd_prod_of_mem _ hm)))
        (mt (hw hp') hc.1)) hd
  refine (log_le_log (Nat.cast_pos.2 (Int.natAbs_pos.2 (discr_ne_zero L)))
    (Nat.cast_le.2 this)).trans ?_
  rw [Nat.cast_pow, log_pow, Nat.cast_mul n.factorial, log_mul (by positivity) (by positivity),
    Nat.cast_mul (∏ w ∈ S, _), log_mul (by positivity) (by positivity)]
  exact key (by positivity) (Nat.cast_nonneg _) (Nat.cast_le.2 le_self_add)

end ArithBounds.TorsionTower
