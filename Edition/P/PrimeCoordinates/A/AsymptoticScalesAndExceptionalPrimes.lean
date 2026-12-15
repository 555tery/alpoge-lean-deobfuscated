/- Reading edition
Defines scales separating log J, λ, and J by arbitrary powers, proves eventual growth
bounds, and controls exceptional fractions of primes between Jᴄ and 2Jᴄ.
-/

module

public import P.AdditionalResults.L.LibraryRootAggregator
import P.PrimeCoordinates.F.FiniteAveragingAndPrimeFactorBound
import P.PrimeCoordinates.D.DyadicPrimeCountingLowerBound

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone

structure Sc where
  J : ℝ
  lam : ℝ
namespace Sc
def t (s : Sc) : ℝ := Real.log s.J
def etaOfScale (s : Sc) : ℝ := (Real.log s.J)⁻¹ ^ 2
def invLogPow (s : Sc) (a : ℕ) : ℝ := s.t⁻¹ ^ a
def invLambdaPow (s : Sc) (c : ℕ) : ℝ := s.lam⁻¹ ^ c
def IsAdmissibleExtension (C : ℕ) (s : Sc) : Prop := (C : ℝ) ≤ s.t ∧ s.t ^ C ≤ s.lam ∧ s.lam ^ C ≤ s.J
def base_proof (s : Sc) (n C₀ : ℕ) : ℕ := ⌈s.J ^ ((n + 4) * C₀ + 20)⌉₊
def logSizeBound (s : Sc) (n C₀ : ℕ) : ℝ := Real.log (s.base_proof n C₀)
end Sc
def scaleFilter : Filter Sc := ⨅ C : ℕ, 𝓟 {s | s.IsAdmissibleExtension C}

theorem Sc.IsAdmissibleExtension.mono {C C' : ℕ} {s : Sc} (h : s.IsAdmissibleExtension C) (hC : C' ≤ C) : s.IsAdmissibleExtension C' := by
  rcases Nat.eq_zero_or_pos C with rfl | hpos
  · rwa [Nat.le_zero.1 hC]
  obtain ⟨h1, h2, h3⟩ := h
  have ht : 1 ≤ s.t := le_trans (by exact_mod_cast hpos) h1
  have hl : 1 ≤ s.lam := (one_le_pow₀ ht).trans h2
  exact ⟨le_trans (by exact_mod_cast hC) h1, (pow_le_pow_right₀ ht hC).trans h2, (pow_le_pow_right₀ hl hC).trans h3⟩
theorem eventually_scale_iff {p : Sc → Prop} : (∀ᶠ s in scaleFilter, p s) ↔ ∃ C, ∀ s : Sc, s.IsAdmissibleExtension C → p s := by
  have hanti : Antitone fun C : ℕ => {s : Sc | s.IsAdmissibleExtension C} := fun _ _ hC _ hs => Sc.IsAdmissibleExtension.mono hs hC
  simpa [scaleFilter] using (HasAntitoneBasis.iInf_principal hanti).1.eventually_iff (q := p)
theorem eventually_admissible (C : ℕ) : ∀ᶠ s : Sc in scaleFilter, s.IsAdmissibleExtension C := eventually_scale_iff.2 ⟨C, fun _ h => h⟩
theorem eventually_le_log (c : ℝ) : ∀ᶠ s : Sc in scaleFilter, c ≤ s.t :=
  (eventually_admissible ⌈c⌉₊).mono fun _ h => (Nat.le_ceil c).trans h.1
theorem eventually_mul_log_pow_le_lambda (c : ℝ) (a : ℕ) : ∀ᶠ s : Sc in scaleFilter, c * s.t ^ a ≤ s.lam := by
  filter_upwards [eventually_le_log c, eventually_le_log 0, eventually_admissible (a + 1)] with s hc h0 h
  calc c * s.t ^ a ≤ s.t * s.t ^ a := by gcongr
    _ = s.t ^ (a + 1) := by ring
    _ ≤ s.lam := h.2.1
theorem eventually_le_lambda (c : ℝ) : ∀ᶠ s : Sc in scaleFilter, c ≤ s.lam := by simpa using eventually_mul_log_pow_le_lambda c 0
theorem eventually_mul_lambda_pow_le_J (c : ℝ) (a : ℕ) : ∀ᶠ s : Sc in scaleFilter, c * s.lam ^ a ≤ s.J := by
  filter_upwards [eventually_le_lambda c, eventually_le_lambda 0, eventually_admissible (a + 1)] with s hc h0 h
  calc c * s.lam ^ a ≤ s.lam * s.lam ^ a := by gcongr
    _ = s.lam ^ (a + 1) := by ring
    _ ≤ s.J := h.2.2
theorem eventually_le_J (c : ℝ) : ∀ᶠ s : Sc in scaleFilter, c ≤ s.J := by simpa using eventually_mul_lambda_pow_le_J c 0
theorem eventually_scale_pos : ∀ᶠ s : Sc in scaleFilter, 2 ≤ s.t ∧ s.t ≤ s.lam ∧ s.lam ≤ s.J := by
  filter_upwards [eventually_le_log 2, eventually_admissible 1] with s h2 h
  exact ⟨h2, by simpa using h.2.1, by simpa using h.2.2⟩
private theorem mul_pow_inv_pow_le {c x : ℝ} (hx : 0 < x) (hc : c ≤ x) (b a : ℕ) :
    c * x ^ b * x⁻¹ ^ (a + b + 1) ≤ x⁻¹ ^ a :=
  calc c * x ^ b * x⁻¹ ^ (a + b + 1) ≤ x * x ^ b * x⁻¹ ^ (a + b + 1) := by gcongr
    _ = (x * x⁻¹) ^ (b + 1) * x⁻¹ ^ a := by ring
    _ = x⁻¹ ^ a := by rw [mul_inv_cancel₀ hx.ne', one_pow, one_mul]
theorem eventually_log_power_absorption (c : ℝ) (b a : ℕ) : ∀ᶠ s : Sc in scaleFilter, c * s.t ^ b * s.invLogPow (a +
    b + 1) ≤ s.invLogPow a := by
  filter_upwards [eventually_le_log c, eventually_le_log 1] with s hc h1
  exact mul_pow_inv_pow_le (one_pos.trans_le h1) hc b a
theorem eventually_lambda_power_absorption (c : ℝ) (b a : ℕ) : ∀ᶠ s : Sc in scaleFilter, c * s.lam ^ b *
    s.invLambdaPow (a + b + 1) ≤ s.invLambdaPow a := by
  filter_upwards [eventually_le_lambda c, eventually_le_lambda 1] with s hc h1
  exact mul_pow_inv_pow_le (one_pos.trans_le h1) hc b a
theorem eventually_invLambda_le_invLogPow (c : ℝ) (a : ℕ) : ∀ᶠ s : Sc in scaleFilter, c * s.invLambdaPow 1 ≤ s.invLogPow a := by
  filter_upwards [eventually_mul_log_pow_le_lambda c a, eventually_le_log 1, eventually_le_lambda 1] with s hc ht hl
  have hTPowPos : 0 < s.t ^ a := by positivity
  rw [Sc.invLambdaPow, Sc.invLogPow, pow_one, inv_pow, ← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) hTPowPos, one_mul]
  exact hc
theorem eventually_one_le_invLogPow_mul_lambda (a : ℕ) : ∀ᶠ s : Sc in scaleFilter, 1 ≤ s.invLogPow a * s.lam := by
  filter_upwards [eventually_mul_log_pow_le_lambda 1 a, eventually_le_log 1] with s hc ht
  rw [Sc.invLogPow, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  exact hc
theorem eventually_invPowers_pos_antitone : ∀ᶠ s : Sc in scaleFilter, (∀ a, 0 < s.invLogPow a) ∧ Antitone s.invLogPow ∧
    (∀ a, 0 < s.invLambdaPow a) ∧ Antitone s.invLambdaPow := by
  filter_upwards [eventually_le_log 1, eventually_le_lambda 1] with s ht hl
  refine ⟨fun a => by unfold Sc.invLogPow; positivity, fun a b hab => ?_, fun a => by unfold Sc.invLambdaPow; positivity,
    fun a b hab => ?_⟩
  · exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ ht) hab
  · exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hl) hab
theorem eventually_size_and_log_bounds (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in scaleFilter, 20 * s.t ≤ s.logSizeBound n C₀ ∧
    s.logSizeBound n C₀ ≤ ((n + 4) * C₀ + 21) * s.t ∧ (2 * s.J ^ C₀) ^ (n + 3) * s.J ^ 20 ≤ s.base_proof n C₀ := by
  filter_upwards [eventually_le_J 2, eventually_le_J (2 ^ (n + 3)), eventually_le_log 0] with s h2 hn ht
  set N := (n + 4) * C₀ + 20 with hN
  have hIndexJ : 0 < s.J := by linarith
  have hOneLeJPow : 1 ≤ s.J ^ N := one_le_pow₀ (by linarith)
  have hJPowLeBase : s.J ^ N ≤ s.base_proof n C₀ := Nat.le_ceil _
  have hBaseLeJPowSucc : (s.base_proof n C₀ : ℝ) ≤ s.J ^ (N + 1) :=
    calc (s.base_proof n C₀ : ℝ) ≤ s.J ^ N + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      _ ≤ s.J ^ N * 2 := by linarith
      _ ≤ s.J ^ N * s.J := by gcongr
      _ = s.J ^ (N + 1) := (pow_succ _ _).symm
  refine ⟨?_, ?_, le_trans ?_ hJPowLeBase⟩
  · calc 20 * s.t ≤ (N : ℝ) * s.t := by gcongr; exact_mod_cast Nat.le_add_left _ _
      _ = Real.log (s.J ^ N) := (Real.log_pow _ _).symm
      _ ≤ s.logSizeBound n C₀ := Real.log_le_log (by positivity) hJPowLeBase
  · calc s.logSizeBound n C₀ ≤ Real.log (s.J ^ (N + 1)) := Real.log_le_log (by linarith) hBaseLeJPowSucc
      _ = ((n + 4) * C₀ + 21) * s.t := by rw [Real.log_pow, hN, Sc.t]; push_cast; ring
  · have hC : (2 : ℝ) ^ (n + 3) ≤ s.J ^ C₀ := hn.trans (le_self_pow₀ (by linarith) (by omega))
    calc (2 * s.J ^ C₀) ^ (n + 3) * s.J ^ 20 = 2 ^ (n + 3) * ((s.J ^ C₀) ^ (n + 3) * s.J ^ 20) := by ring
      _ ≤ s.J ^ C₀ * ((s.J ^ C₀) ^ (n + 3) * s.J ^ 20) := by gcongr
      _ = s.J ^ N := by rw [hN]; ring
theorem eventually_of_lambda_in_log_pow_band {p : Sc → Prop} (h : ∀ᶠ s in scaleFilter, p s) : ∃ b₀ : ℕ, ∀ b ≥ b₀, ∀ᶠ J : ℝ in atTop,
    ∀ l : ℝ, Real.log J ^ b / 2 ≤ l → l ≤ Real.log J ^ b → p ⟨J, l⟩ := by
  obtain ⟨C, hC⟩ := eventually_scale_iff.1 h
  refine ⟨C + 1, fun b hb => ?_⟩
  have hEventuallyLogPowLe : ∀ᶠ J : ℝ in atTop, Real.log J ^ (b * C) ≤ J := by
    filter_upwards [(Real.isLittleO_pow_log_id_atTop (n := b * C)).eventuallyLE, eventually_ge_atTop 0] with J hIndexJ h0
    simpa [abs_of_nonneg h0] using (le_abs_self _).trans hIndexJ
  filter_upwards [hEventuallyLogPowLe, Real.tendsto_log_atTop.eventually_ge_atTop (C : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop 2] with J hIndexJ hLogLe18 h2 l hl hl'
  have hLogPowLeL : Real.log J ^ C ≤ l :=
    calc Real.log J ^ C = Real.log J ^ C * 2 / 2 := by ring
      _ ≤ Real.log J ^ C * Real.log J / 2 := by gcongr
      _ ≤ Real.log J ^ b / 2 := by rw [← pow_succ]; gcongr; linarith
      _ ≤ l := hl
  refine hC _ ⟨hLogLe18, hLogPowLeL, ?_⟩
  calc l ^ C ≤ (Real.log J ^ b) ^ C := pow_le_pow_left₀ (le_trans (by positivity) hLogPowLeL) hl' C
    _ ≤ J := by rwa [← pow_mul]

def PowerOfTwoConstraints (C₀ : ℕ) (J : ℝ) : Type := {p : Nat.Primes // J ^ C₀ ≤ (p : ℕ) ∧ ((p : ℕ) : ℝ) ≤ 2 * J ^ C₀}
theorem PowerOfTwoConstraints.val_injective2 (C₀ : ℕ) (J : ℝ) : Function.Injective fun p : PowerOfTwoConstraints C₀ J => p.1.1 :=
  fun _ _ h => Subtype.ext (Subtype.ext h)
theorem PowerOfTwoConstraints.mem_prime_interval_iff {C₀ : ℕ} {J : ℝ} {q : ℕ} :
    q ∈ (Finset.Icc ⌈J ^ C₀⌉₊ ⌊2 * J ^ C₀⌋₊).filter Nat.Prime ↔ ∃ p : PowerOfTwoConstraints C₀ J, p.1.1 = q := by
  rw [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, hq⟩
    exact ⟨⟨⟨q, hq⟩, Nat.ceil_le.1 h1, (Nat.le_floor_iff' hq.ne_zero).1 h2⟩, rfl⟩
  · rintro ⟨p, rfl⟩
    exact ⟨⟨Nat.ceil_le.2 p.2.1, Nat.le_floor p.2.2⟩, p.1.2⟩
theorem PowerOfTwoConstraints.finite_pairs (C₀ : ℕ) (J : ℝ) : Finite (PowerOfTwoConstraints C₀ J) :=
  Finite.of_injective (β := ↥((Finset.Icc ⌈J ^ C₀⌉₊ ⌊2 * J ^ C₀⌋₊).filter Nat.Prime))
    (fun p => ⟨p.1.1, PowerOfTwoConstraints.mem_prime_interval_iff.2 ⟨p, rfl⟩⟩) fun _ _ h =>
        PowerOfTwoConstraints.val_injective2 C₀ J (Subtype.mk.inj h)
instance (C₀ : ℕ) (J : ℝ) : Finite (PowerOfTwoConstraints C₀ J) := PowerOfTwoConstraints.finite_pairs C₀ J
def goodPrimeCount (C₀ : ℕ) (J : ℝ) : ℕ := ((Finset.Icc ⌈J ^ C₀⌉₊ ⌊2 * J ^ C₀⌋₊).filter Nat.Prime).card
theorem PowerOfTwoConstraints.card_le_pow_two_of_fixed_squares {C₀ : ℕ} {J : ℝ} (T :
    Finset (PowerOfTwoConstraints C₀ J)) : T.card ≤ goodPrimeCount C₀ J :=
  Finset.card_le_card_of_injOn (fun p => p.1.1) (fun p _ => Finset.mem_coe.2 (PowerOfTwoConstraints.mem_prime_interval_iff.2 ⟨p, rfl⟩))
    (PowerOfTwoConstraints.val_injective2 C₀ J).injOn
def ForMostGoodPrimes {C₀ : ℕ} {J : ℝ} (ε : ℝ) (Q : PowerOfTwoConstraints C₀ J → Prop) : Prop :=
  ∃ badLocus : Finset ℕ, (badLocus.card : ℝ) ≤ ε * goodPrimeCount C₀ J ∧ ∀ p : PowerOfTwoConstraints C₀ J, p.1.1 ∉ badLocus → Q p
namespace ForMostGoodPrimes
variable {C₀ : ℕ} {J ε ε' : ℝ} {Q Q' : PowerOfTwoConstraints C₀ J → Prop}
theorem of_forall2 (hε : 0 ≤ ε) (h : ∀ p, Q p) : ForMostGoodPrimes ε Q := ⟨∅, by simpa using by positivity, fun p _ => h p⟩
theorem mono (h : ForMostGoodPrimes ε Q) (hε : ε ≤ ε') (hQ : ∀ p, Q p → Q' p) : ForMostGoodPrimes ε' Q' :=
  let ⟨b, hb, H⟩ := h
  ⟨b, hb.trans (mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg _)), fun p hp => hQ p (H p hp)⟩
theorem of_exceptional_finset (T : Finset (PowerOfTwoConstraints C₀ J)) (hT : (T.card : ℝ) ≤ ε * goodPrimeCount C₀ J)
    (h : ∀ p ∉ T, Q p) : ForMostGoodPrimes ε Q :=
  ⟨T.image fun p => p.1.1, le_trans (by exact_mod_cast Finset.card_image_le) hT,
    fun p hp => h p fun hpT => hp (Finset.mem_image_of_mem _ hpT)⟩
theorem conj2 (h : ForMostGoodPrimes ε Q) (h' : ForMostGoodPrimes ε' Q') : ForMostGoodPrimes (ε + ε') fun p => Q p ∧ Q' p := by
  obtain ⟨b, hb, H⟩ := h
  obtain ⟨b', hb', H'⟩ := h'
  refine ⟨b ∪ b', ?_, fun p hp => ?_⟩
  · have : ((b ∪ b').card : ℝ) ≤ b.card + b'.card := by exact_mod_cast Finset.card_union_le b b'
    linarith
  · rw [Finset.mem_union, not_or] at hp
    exact ⟨H p hp.1, H' p hp.2⟩
theorem forall_fin {N : ℕ} {Q : Fin N → PowerOfTwoConstraints C₀ J → Prop} (h : ∀ i, ForMostGoodPrimes ε (Q i)) :
    ForMostGoodPrimes (N * ε) fun p => ∀ i, Q i p := by
  choose b hb H using h
  refine ⟨Finset.univ.biUnion b, ?_, fun p hp i => H i p fun hi => hp (Finset.mem_biUnion.2 ⟨i, by simp, hi⟩)⟩
  calc ((Finset.univ.biUnion b).card : ℝ) ≤ ∑ i, ((b i).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin N, ε * goodPrimeCount C₀ J := Finset.sum_le_sum fun i _ => hb i
    _ = N * ε * goodPrimeCount C₀ J := by simp [mul_assoc]
theorem exists_of_lt_one (h : ForMostGoodPrimes ε Q) (hε : ε < 1) (hn : 0 < goodPrimeCount C₀ J) : ∃ p, Q p := by
  obtain ⟨b, hb, H⟩ := h
  have hn' : (0 : ℝ) < goodPrimeCount C₀ J := by exact_mod_cast hn
  have hlt : b.card < goodPrimeCount C₀ J := by exact_mod_cast hb.trans_lt (mul_lt_of_lt_one_left hn' hε)
  obtain ⟨q, hq, hqb⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨p, rfl⟩ := PowerOfTwoConstraints.mem_prime_interval_iff.1 hq
  exact ⟨p, H p hqb⟩
theorem of_log_weighted_sum_bound (f : Nat.Primes → ℝ) (h0 : ∀ p, 0 ≤ f p) {B δ : ℝ} (hδ : 0 < δ)
    (h : ∀ s : Finset Nat.Primes, ∑ p ∈ s, f p * Real.log (p : ℕ) ≤ B) (hB : 2 * B ≤ ε * δ * goodPrimeCount C₀ J) :
    ForMostGoodPrimes (C₀ := C₀) (J := J) ε fun p => f p.1 ≤ δ := by
  classical
  have := Fintype.ofFinite (PowerOfTwoConstraints C₀ J)
  have hB0 : 0 ≤ B := by simpa using h ∅
  have hM : 0 ≤ ε * goodPrimeCount C₀ J := nonneg_of_mul_nonneg_right (a := δ) (by linarith) hδ
  have hOneLeTwoLogPrime : ∀ p : Nat.Primes, 1 ≤ 2 * Real.log (p : ℕ) := fun p => by
    have : Real.log 2 ≤ Real.log (p : ℕ) := Real.log_le_log two_pos (by exact_mod_cast p.2.two_le)
    linarith [Real.log_two_gt_d9]
  have hsum : ∑ p : PowerOfTwoConstraints C₀ J, f p.1 ≤ δ * (ε * goodPrimeCount C₀ J) :=
    calc ∑ p : PowerOfTwoConstraints C₀ J, f p.1 ≤ ∑ p : PowerOfTwoConstraints C₀ J, 2 * (f p.1 * Real.log (p.1 : ℕ)) :=
          Finset.sum_le_sum fun p _ => by nlinarith [h0 p.1, hOneLeTwoLogPrime p.1]
      _ = 2 * ∑ q ∈ Finset.univ.image fun p : PowerOfTwoConstraints C₀ J => p.1, f q * Real.log (q : ℕ) := by
          rw [← Finset.mul_sum]
          exact congrArg _ (Finset.sum_image (f := fun q : Nat.Primes => f q * Real.log (q : ℕ))
            fun _ _ _ _ h => Subtype.ext h).symm
      _ ≤ 2 * B := by gcongr; exact h _
      _ ≤ δ * (ε * goodPrimeCount C₀ J) := by linarith
  exact of_exceptional_finset _ (InfiniteDepthScaling.markov_card_gt_le _ _ (fun p _ =>
      h0 p.1) hδ.le hM hsum) fun p hp => by simpa using hp
theorem not_dvd_of_log_bound {m : ℤ} (hm : m ≠ 0) (h : 2 * Real.log |(m : ℝ)| ≤ ε * goodPrimeCount C₀ J) :
    ForMostGoodPrimes (C₀ := C₀) (J := J) ε fun p => ¬ ((p.1.1 : ℕ) : ℤ) ∣ m := by
  have hm' : m.natAbs ≠ 0 := Int.natAbs_ne_zero.2 hm
  refine ⟨m.natAbs.primeFactors, (InfiniteDepthScaling.card_primeFactors_le hm').trans ?_, fun p hp hd => hp ?_⟩
  · rwa [Nat.cast_natAbs, Int.cast_abs]
  · exact Nat.mem_primeFactors.2 ⟨p.1.2, Int.natCast_dvd.1 hd, hm'⟩
theorem choice {Θ : Type} [Fintype Θ] [Nonempty Θ] (f₀ : Θ → ℝ) (f : Θ → PowerOfTwoConstraints C₀ J → ℝ)
    (h₀ : ∀ θ, 0 ≤ f₀ θ) (h : ∀ θ p, 0 ≤ f θ p) {B₀ B : ℝ} (hB₀ : (𝔼 θ, f₀ θ) ≤ B₀) (hε : 0 < ε)
    (hB : ForMostGoodPrimes ε' fun p => (𝔼 θ, f θ p) ≤ B) :
    ∃ θ, f₀ θ ≤ 3 * B₀ ∧ ForMostGoodPrimes (ε + ε') fun p => f θ p ≤ 3 * B / ε := by
  classical
  have := Fintype.ofFinite (PowerOfTwoConstraints C₀ J)
  set good : Finset (PowerOfTwoConstraints C₀ J) := Finset.univ.filter fun p => (𝔼 θ, f θ p) ≤ B
  have hExpectedSumBound : (𝔼 θ, ∑ p ∈ good, f θ p) ≤ B * good.card := by
    rw [Finset.expect_sum_comm, mul_comm, ← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun p hp => (Finset.mem_filter.1 hp).2
  obtain ⟨θ, hθ₀, hθ⟩ := InfiniteDepthScaling.exists_both_le_three_mul_avg f₀ (fun θ => ∑ p ∈ good, f θ p) h₀
    (fun θ => Finset.sum_nonneg fun p _ => h θ p) hB₀ hExpectedSumBound
  refine ⟨θ, hθ₀, ?_⟩
  have hcard : ((good.filter fun p => 3 * B / ε < f θ p).card : ℝ) ≤ ε * good.card := by
    rcases good.eq_empty_or_nonempty with hg | ⟨p, hp⟩
    · simp [hg]
    have hB0 : 0 ≤ B := (Finset.expect_nonneg fun θ _ => h θ p).trans (Finset.mem_filter.1 hp).2
    refine InfiniteDepthScaling.markov_card_gt_le _ _ (fun p _ => h θ p) (by positivity) (by positivity) (hθ.trans_eq ?_)
    field_simp
  have hMostPrimesBound : ForMostGoodPrimes ε fun p => p ∈ good → f θ p ≤ 3 * B / ε := by
    refine of_exceptional_finset _ (hcard.trans ?_) fun p hp hg => not_lt.1 fun hlt => hp (Finset.mem_filter.2 ⟨hg, hlt⟩)
    gcongr
    exact PowerOfTwoConstraints.card_le_pow_two_of_fixed_squares good
  exact (hMostPrimesBound.conj2 hB).mono le_rfl fun p hp => hp.1 (Finset.mem_filter.2 ⟨Finset.mem_univ p, hp.2⟩)
end ForMostGoodPrimes
theorem eventually_J_pow_nine_le_primeCount {C₀ : ℕ} (h : 10 ≤ C₀) : ∀ᶠ s : Sc in scaleFilter, s.J ^ 9 ≤ goodPrimeCount C₀ s.J := by
  filter_upwards [eventually_le_J (361 ^ 2)] with s hIndexJ
  have h1 : 1 ≤ s.J := le_trans (by norm_num) hIndexJ
  have hx : 1 ≤ s.J ^ C₀ := one_le_pow₀ h1
  set m := ⌊s.J ^ C₀⌋₊
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.le_floor (by exact_mod_cast hx)
  have hlt : s.J ^ C₀ < m + 1 := Nat.lt_floor_add_one _
  have hle : (m : ℝ) ≤ s.J ^ C₀ := Nat.floor_le (by positivity)
  have hsub : InfiniteDepthScaling.dyadicPrimes m ⊆ (Finset.Icc ⌈s.J ^ C₀⌉₊ ⌊2 * s.J ^ C₀⌋₊).filter Nat.Prime := by
    refine Finset.filter_subset_filter _ fun q hq => ?_
    obtain ⟨hLowerLtQ, hQLeUpper⟩ := Finset.mem_Ioc.1 hq
    refine Finset.mem_Icc.2 ⟨Nat.ceil_le.2 (hlt.le.trans (by exact_mod_cast hLowerLtQ)), Nat.le_floor ?_⟩
    have : (q : ℝ) ≤ 2 * m := by exact_mod_cast hQLeUpper
    linarith
  have hJPowTenLeTwiceM : s.J ^ 10 ≤ 2 * m := by linarith [pow_le_pow_right₀ h1 h]
  exact (InfiniteDepthScaling.pow_nine_le_card_dyadicPrimes hIndexJ hJPowTenLeTwiceM).trans (by exact_mod_cast Finset.card_le_card hsub)
theorem eventually_goodPrimeCount_pos {C₀ : ℕ} (h : 10 ≤ C₀) : ∀ᶠ s : Sc in scaleFilter, 0 < goodPrimeCount C₀ s.J := by
  filter_upwards [eventually_J_pow_nine_le_primeCount h, eventually_le_J 1] with s hs h1
  exact_mod_cast (one_pos.trans_le (one_le_pow₀ h1)).trans_le hs

end AuxiliaryTheory.PrimeCoordinates
