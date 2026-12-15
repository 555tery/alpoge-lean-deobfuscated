/- Reading edition
Splits an integer by grouping its excess prime factors into classes, proving coprimality,
divisibility and height bounds, and bounds the class-restricted p-adic logarithm sum by
class factor heights.
-/

module
public import P.Arithmetic.W.WittIntegerSpecializationAssembly

@[expose] public section

open scoped BigOperators
noncomputable section

namespace ArithmeticCore.UniformSelection.HasSmallRelation3.ClassFactorization

variable {φ : Type} (cls : Nat.Primes → φ) (a : φ → ℤ) (b : ℤ) (f : φ)

theorem height_nonneg26 (x : ℤ) : 0 ≤ integerLogHeight x := Real.log_nonneg (le_max_left _ _)

theorem height_mono_abs {x y : ℤ} (h : |x| ≤ |y|) : integerLogHeight x ≤ integerLogHeight y := by
  unfold integerLogHeight
  apply Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _))
  apply max_le_max le_rfl
  rw [← Int.cast_abs, ← Int.cast_abs]
  exact_mod_cast h

theorem height_mul_le5 (x y : ℤ) : integerLogHeight (x * y) ≤ integerLogHeight x + integerLogHeight y := by
  unfold integerLogHeight
  have h1 : (1 : ℝ) ≤ max 1 |(x : ℝ)| := le_max_left _ _
  have h2 : (1 : ℝ) ≤ max 1 |(y : ℝ)| := le_max_left _ _
  rw [← Real.log_mul (by linarith) (by linarith)]
  apply Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _))
  push_cast
  rw [abs_mul]
  exact max_le (one_le_mul_of_one_le_of_one_le h1 h2)
    (mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by linarith))

theorem height_natCast3 {n : ℕ} (hn : 1 ≤ n) : integerLogHeight (n : ℤ) = Real.log n := by
  unfold integerLogHeight
  have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [Int.cast_natCast, abs_of_nonneg (by positivity), max_eq_right h]

theorem abs_le_abs_of_dvd {x y : ℤ} (h : x ∣ y) (hy : y ≠ 0) : |x| ≤ |y| :=
  Int.le_of_dvd (abs_pos.mpr hy) ((abs_dvd_abs _ _).mpr h)

theorem finsum_factorization_log {n : ℕ} (hn : n ≠ 0) :
    (Function.support fun q : Nat.Primes => (n.factorization q : ℝ) * Real.log (q : ℕ)).Finite ∧
      ∑ᶠ q : Nat.Primes, (n.factorization q : ℝ) * Real.log (q : ℕ) = Real.log n := by
  have hs : (Function.support fun q : Nat.Primes => (n.factorization q : ℝ) * Real.log (q : ℕ)) ⊆
      ↑(n.primeFactors.preimage (fun q : Nat.Primes => (q : ℕ)) (Function.Injective.injOn (f := fun q : Nat.Primes =>
          (q : ℕ)) fun _ _ h => Subtype.ext h)) := by
    intro q hq
    rw [Finset.mem_coe]
    refine Finset.mem_preimage.mpr ?_
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    intro h0
    apply hq
    simp [h0]
  refine ⟨(Finset.finite_toSet _).subset hs, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ hs]
  refine (Finset.sum_preimage (fun q : Nat.Primes => (q : ℕ)) n.primeFactors _
    (fun p : ℕ => (n.factorization p : ℝ) * Real.log p)
    fun p hp hr => (hr ⟨⟨p, Nat.prime_of_mem_primeFactors hp⟩, rfl⟩).elim).trans ?_
  rw [Real.log_nat_eq_sum_factorization n, Finsupp.sum, Nat.support_factorization]

def modInverse (m : ℤ) (n : ℕ) : ℤ := Int.gcdA m n % n

def bezoutCoeff (m : ℤ) (n : ℕ) : ℤ := Int.gcdB m n + Int.gcdA m n / n * m

theorem bezout_normalized {m : ℤ} {n : ℕ} (hm : m ≠ 0) (hn : 0 < n) (h : IsCoprime m n) :
    modInverse m n * m + bezoutCoeff m n * n = 1 ∧ 0 ≤ modInverse m n ∧ modInverse m n < n ∧
      |bezoutCoeff m n| ≤ |m| := by
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have h1 : (1 : ℤ) = m * Int.gcdA m n + n * Int.gcdB m n := by
    rw [← Int.gcd_eq_gcd_ab, Int.isCoprime_iff_gcd_eq_one.mp h, Nat.cast_one]
  have h2 : Int.gcdA m n % n + n * (Int.gcdA m n / n) = Int.gcdA m n := by
    first
      | exact Int.emod_add_mul_ediv _ _
      | exact Int.natAbs_mul2 _ _
      | (rw [Int.emod_def]; ring)
  have hNonneg22 : 0 ≤ modInverse m n := Int.emod_nonneg _ hn'.ne'
  have hLt3 : modInverse m n < n := Int.emod_lt_of_pos _ hn'
  have hsum : modInverse m n * m + bezoutCoeff m n * n = 1 := by
    unfold modInverse bezoutCoeff
    linear_combination m * h2 - h1
  refine ⟨hsum, hNonneg22, hLt3, ?_⟩
  have hM : 1 ≤ |m| := Int.one_le_abs hm
  have hm1 := le_abs_self m
  have hNegAbsLe := neg_abs_le m
  have p1 : 0 ≤ modInverse m n * (|m| + m) := mul_nonneg hNonneg22 (by linarith)
  have p2 : 0 ≤ modInverse m n * (|m| - m) := mul_nonneg hNonneg22 (by linarith)
  have hRemainderMulAbsNonneg : 0 ≤ ((n : ℤ) - 1 - modInverse m n) * |m| := mul_nonneg (by linarith) (by linarith)
  rw [abs_le]
  constructor
  · by_contra hc
    push_neg at hc
    have hProdNonneg10 : 0 ≤ (-|m| - 1 - bezoutCoeff m n) * (n : ℤ) := mul_nonneg (by linarith) hn'.le
    nlinarith
  · by_contra hc
    push_neg at hc
    have hProdNonneg10 : 0 ≤ (bezoutCoeff m n - |m| - 1) * (n : ℤ) := mul_nonneg (by linarith) hn'.le
    nlinarith

open Classical in
def classFactorization : ℕ →₀ ℕ :=
  ((a f).natAbs.factorization - b.natAbs.factorization).filter fun p => ∃ h : p.Prime, cls ⟨p, h⟩ = f

def coordinateSubmodule : ℕ := (classFactorization cls a b f).prod (· ^ ·)

def classQuotient : ℤ := a f / (coordinateSubmodule cls a b f : ℤ)

def denominatorGcd : ℕ := Int.gcd (classQuotient cls a b f) b

def reducedNumerator3 : ℤ := classQuotient cls a b f / (denominatorGcd cls a b f : ℤ)

def reducedDenominator3 : ℤ := b / (denominatorGcd cls a b f : ℤ)

variable {cls a b f}

theorem prime_of_mem_support {p : ℕ} (hp : p ∈ (classFactorization cls a b f).support) :
    ∃ h : p.Prime, cls ⟨p, h⟩ = f := by
  classical
  unfold classFactorization at hp
  rw [Finsupp.support_filter, Finset.mem_filter] at hp
  exact hp.2

variable (cls a b f)

theorem factorization_classFactor : (coordinateSubmodule cls a b f).factorization = classFactorization cls a b f :=
  Nat.prod_pow_factorization_eq_self fun _ hp => (prime_of_mem_support hp).1

theorem factor_group_pos : 0 < coordinateSubmodule cls a b f := by
  unfold coordinateSubmodule Finsupp.prod
  exact Finset.prod_pos fun p hp => pow_pos (prime_of_mem_support hp).1.pos _

theorem classExponents_apply (q : Nat.Primes) :
    classFactorization cls a b (cls q) q = (a (cls q)).natAbs.factorization q - b.natAbs.factorization q := by
  unfold classFactorization
  rw [Finsupp.filter_apply, if_pos ⟨q.prop, rfl⟩, Finsupp.tsub_apply]

variable {cls a b f}

theorem factor_group_dvd (ha : a f ≠ 0) : coordinateSubmodule cls a b f ∣ (a f).natAbs := by
  refine (Nat.factorization_le_iff_dvd (factor_group_pos cls a b f).ne' (Int.natAbs_ne_zero.mpr ha)).mp ?_
  rw [factorization_classFactor, Finsupp.le_def]
  intro p
  unfold classFactorization
  rw [Finsupp.filter_apply]
  split_ifs
  · rw [Finsupp.tsub_apply]
    exact Nat.sub_le _ _
  · exact Nat.zero_le _

theorem prime_dvd_classFactor {p : ℕ} (hp : p.Prime) (h : p ∣ coordinateSubmodule cls a b f) :
    cls ⟨p, hp⟩ = f ∧ b.natAbs.factorization p < (a f).natAbs.factorization p ∧
      (coordinateSubmodule cls a b f).factorization p = (a f).natAbs.factorization p - b.natAbs.factorization p := by
  have h1 := hp.factorization_pos_of_dvd (factor_group_pos cls a b f).ne' h
  rw [factorization_classFactor] at h1 ⊢
  obtain ⟨_, hc⟩ := prime_of_mem_support (Finsupp.mem_support_iff.mpr h1.ne')
  unfold classFactorization at h1 ⊢
  rw [Finsupp.filter_apply, if_pos ⟨hp, hc⟩, Finsupp.tsub_apply] at h1 ⊢
  exact ⟨hc, by omega, rfl⟩

theorem spec (d : φ → ℤ) (hb : b ≠ 0) (ha : a f ≠ 0) (hDf2 : d f ≠ 0)
    (hd : ∀ q : Nat.Primes, ¬ ((q : ℕ) : ℤ) ∣ d (cls q)) :
    0 < (coordinateSubmodule cls a b f : ℤ) ∧
      reducedNumerator3 cls a b f * coordinateSubmodule cls a b f * b = reducedDenominator3 cls a b f * a f ∧
      modInverse (reducedDenominator3 cls a b f * d f) (coordinateSubmodule cls a b f) * reducedDenominator3 cls a b f * d f +
          bezoutCoeff (reducedDenominator3 cls a b f * d f) (coordinateSubmodule cls a b f) * coordinateSubmodule cls a b f = 1 ∧
      integerLogHeight (coordinateSubmodule cls a b f) ≤ integerLogHeight (a f) ∧
          integerLogHeight (reducedNumerator3 cls a b f) ≤ integerLogHeight (a f) ∧
      integerLogHeight (reducedDenominator3 cls a b f) ≤ integerLogHeight b ∧
      integerLogHeight (modInverse (reducedDenominator3 cls a b f * d f) (coordinateSubmodule cls a b f)) ≤ integerLogHeight (a f) ∧
      integerLogHeight (bezoutCoeff (reducedDenominator3 cls a b f * d f) (coordinateSubmodule cls a b f)) ≤
          integerLogHeight b + integerLogHeight (d f) + 1 := by
  have hu := factor_group_pos cls a b f
  have hu' : (0 : ℤ) < coordinateSubmodule cls a b f := by exact_mod_cast hu
  have hCoordDvd : (coordinateSubmodule cls a b f : ℤ) ∣ a f := Int.ofNat_dvd_left.mpr (factor_group_dvd ha)
  have hKappaBound : classQuotient cls a b f * coordinateSubmodule cls a b f = a f := Int.ediv_mul_cancel hCoordDvd
  have hg : 0 < denominatorGcd cls a b f := Int.gcd_pos_of_ne_zero_right _ hb
  have hg' : ((denominatorGcd cls a b f : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hg.ne'
  have hA : reducedNumerator3 cls a b f * denominatorGcd cls a b f = classQuotient cls a b f :=
    Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)
  have hB : reducedDenominator3 cls a b f * denominatorGcd cls a b f = b := Int.ediv_mul_cancel (Int.gcd_dvd_right _ _)
  have hQuotNeZero : classQuotient cls a b f ≠ 0 := by
    rintro h0
    rw [h0, zero_mul] at hKappaBound
    exact ha hKappaBound.symm
  have hB0 : reducedDenominator3 cls a b f ≠ 0 := by
    rintro h0
    rw [h0, zero_mul] at hB
    exact hb hB.symm
  have heq : reducedNumerator3 cls a b f * coordinateSubmodule cls a b f * b = reducedDenominator3 cls a b f * a f := by
    apply mul_right_cancel₀ hg'
    linear_combination ((coordinateSubmodule cls a b f : ℤ) * b) * hA - a f * hB + b * hKappaBound
  have hcop : IsCoprime (reducedDenominator3 cls a b f * d f) (coordinateSubmodule cls a b f : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs, Int.natAbs_natCast]
    refine Nat.Coprime.symm (Nat.coprime_of_dvd fun p hp hpu hpDvdProduct => ?_)
    obtain ⟨hc, hlt, hSlice⟩ := prime_dvd_classFactor hp hpu
    rw [Int.natAbs_mul] at hpDvdProduct
    rcases (Nat.Prime.dvd_mul hp).mp hpDvdProduct with hMonic | hpd
    ·
      have e1 := congrArg (fun F => F p) (Nat.factorization_mul (Int.natAbs_ne_zero.mpr hQuotNeZero)
        (factor_group_pos cls a b f).ne')
      have e2 := congrArg (fun F => F p) (Nat.factorization_mul (Int.natAbs_ne_zero.mpr hB0)
        hg.ne')
      have e3 := congrArg (fun F => F p) (Nat.factorization_gcd (Int.natAbs_ne_zero.mpr hQuotNeZero)
        (Int.natAbs_ne_zero.mpr hb))
      have hNatAbsMul : (classQuotient cls a b f).natAbs * coordinateSubmodule cls a b f = (a f).natAbs := by
        rw [← hKappaBound, Int.natAbs_mul, Int.natAbs_natCast]
      have hB5 : (reducedDenominator3 cls a b f).natAbs * denominatorGcd cls a b f = b.natAbs := by
        have h := congrArg Int.natAbs hB
        rwa [Int.natAbs_mul, Int.natAbs_natCast] at h
      have hgn : denominatorGcd cls a b f = Nat.gcd (classQuotient cls a b f).natAbs b.natAbs := rfl
      simp only [Finsupp.add_apply, Finsupp.inf_apply] at e1 e2 e3
      rw [hNatAbsMul] at e1
      rw [hB5] at e2
      rw [← hgn] at e3
      have hBFactorizationPos := hp.factorization_pos_of_dvd (Int.natAbs_ne_zero.mpr hB0) hMonic
      have hRelBound : min ((classQuotient cls a b f).natAbs.factorization p) (b.natAbs.factorization p) =
          (denominatorGcd cls a b f).factorization p := e3.symm
      omega
    · exact hd ⟨p, hp⟩ (by rw [hc]; exact Int.ofNat_dvd_left.mpr hpd)
  obtain ⟨hbz, hNonneg22, hLt3, hCoprimeEstimate⟩ := bezout_normalized (mul_ne_zero hB0 hDf2) hu hcop
  have hua : |(coordinateSubmodule cls a b f : ℤ)| ≤ |a f| := abs_le_abs_of_dvd hCoordDvd ha
  rw [abs_of_pos hu'] at hua
  refine ⟨hu', heq, by linear_combination hbz, height_mono_abs (by rw [abs_of_pos hu']; exact hua),
    height_mono_abs (abs_le_abs_of_dvd ⟨denominatorGcd cls a b f *
        coordinateSubmodule cls a b f, by linear_combination -hKappaBound - (coordinateSubmodule cls a b f : ℤ) * hA⟩ ha),
    height_mono_abs (abs_le_abs_of_dvd ⟨denominatorGcd cls a b f, hB.symm⟩ hb),
    height_mono_abs (by rw [abs_of_nonneg hNonneg22]; linarith), ?_⟩
  calc integerLogHeight (bezoutCoeff (reducedDenominator3 cls a b f * d f) (coordinateSubmodule cls a b f))
      ≤ integerLogHeight (reducedDenominator3 cls a b f * d f) := height_mono_abs hCoprimeEstimate
    _ ≤ integerLogHeight (reducedDenominator3 cls a b f) + integerLogHeight (d f) := height_mul_le5 _ _
    _ ≤ integerLogHeight b + integerLogHeight (d f) + 1 := by
        have := height_mono_abs (abs_le_abs_of_dvd ⟨denominatorGcd cls a b f, hB.symm⟩ hb)
        linarith

theorem padicVal_log_le_sum [Fintype φ] (hb : b ≠ 0) (ha : ∀ f, a f ≠ 0) (q : Nat.Primes) :
    (padicValRat q ((a (cls q) : ℚ) / b) : ℝ) * Real.log (q : ℕ) ≤
      ∑ f, ((coordinateSubmodule cls a b f).factorization q : ℝ) * Real.log (q : ℕ) := by
  haveI := Fact.mk q.prop
  have hLogQNonneg : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (by exact_mod_cast q.prop.one_lt.le)
  have hPadicValQuotient : padicValRat q ((a (cls q) : ℚ) / b) =
      ((a (cls q)).natAbs.factorization q : ℤ) - (b.natAbs.factorization q : ℤ) := by
    rw [padicValRat.div (Int.cast_ne_zero.mpr (ha _)) (Int.cast_ne_zero.mpr hb), padicValRat.of_int,
      padicValRat.of_int, Nat.factorization_def _ q.prop, Nat.factorization_def _ q.prop]
    rfl
  calc (padicValRat q ((a (cls q) : ℚ) / b) : ℝ) * Real.log (q : ℕ)
      = (((a (cls q)).natAbs.factorization q : ℝ) - (b.natAbs.factorization q : ℝ)) *
          Real.log (q : ℕ) := by rw [hPadicValQuotient]; push_cast; ring
    _ ≤ ((coordinateSubmodule cls a b (cls q)).factorization q : ℝ) * Real.log (q : ℕ) := by
        apply mul_le_mul_of_nonneg_right _ hLogQNonneg
        rw [factorization_classFactor, classExponents_apply]
        rcases le_total (b.natAbs.factorization q) ((a (cls q)).natAbs.factorization q) with h | h
        · rw [Nat.cast_sub h]
        · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, sub_nonpos]
          exact_mod_cast h
    _ ≤ ∑ f, ((coordinateSubmodule cls a b f).factorization q : ℝ) * Real.log (q : ℕ) :=
        Finset.single_le_sum (f := fun f => ((coordinateSubmodule cls a b f).factorization q : ℝ) * Real.log (q : ℕ))
          (fun f _ => mul_nonneg (Nat.cast_nonneg _) hLogQNonneg) (Finset.mem_univ _)

theorem padic_sum_le_sum_classHeights [Fintype φ] (hb : b ≠ 0) (ha : ∀ f, a f ≠ 0) :
    ∑ᶠ q : Nat.Primes, (padicValRat q ((a (cls q) : ℚ) / b) : ℝ) * Real.log (q : ℕ) ≤
      ∑ f, integerLogHeight (coordinateSubmodule cls a b f : ℤ) := by
  have hfin : ∀ f, (Function.support fun q : Nat.Primes =>
      ((coordinateSubmodule cls a b f).factorization q : ℝ) * Real.log (q : ℕ)).Finite :=
    fun f => (finsum_factorization_log (factor_group_pos cls a b f).ne').1
  by_cases hT : (Function.support fun q : Nat.Primes =>
      (padicValRat q ((a (cls q) : ℚ) / b) : ℝ) * Real.log (q : ℕ)).Finite
  · have hR : (Function.support fun q : Nat.Primes =>
        ∑ f, ((coordinateSubmodule cls a b f).factorization q : ℝ) * Real.log (q : ℕ)).Finite := by
      refine (Set.finite_iUnion hfin).subset fun q hq => ?_
      by_contra h
      simp only [Set.mem_iUnion, Function.mem_support, not_exists, not_not] at h
      exact hq (Finset.sum_eq_zero fun f _ => h f)
    calc _ ≤ ∑ᶠ q : Nat.Primes, ∑ f, ((coordinateSubmodule cls a b f).factorization q : ℝ) * Real.log (q : ℕ) :=
          finsum_le_finsum hT hR (padicVal_log_le_sum hb ha)
      _ = ∑ f, ∑ᶠ q : Nat.Primes, ((coordinateSubmodule cls a b f).factorization q : ℝ) * Real.log (q : ℕ) :=
          finsum_sum_comm _ _ fun f _ => hfin f
      _ = ∑ f, integerLogHeight (coordinateSubmodule cls a b f : ℤ) := Finset.sum_congr rfl fun f _ => by
          rw [(finsum_factorization_log (factor_group_pos cls a b f).ne').2, height_natCast3 (factor_group_pos cls a b f)]
  · rw [finsum_of_infinite_support hT]
    exact Finset.sum_nonneg fun f _ => height_nonneg26 _

theorem classFactor_coprime {f f' : φ} (h : f ≠ f') :
    IsCoprime (coordinateSubmodule cls a b f : ℤ) (coordinateSubmodule cls a b f' : ℤ) :=
  Nat.isCoprime_iff_coprime.mpr (Nat.coprime_of_dvd fun p hp h1 h2 =>
    h ((prime_dvd_classFactor hp h1).1.symm.trans (prime_dvd_classFactor hp h2).1))

end ArithmeticCore.UniformSelection.HasSmallRelation3.ClassFactorization

open ArithmeticCore.UniformSelection.HasSmallRelation3.ClassFactorization in
theorem ArithmeticCore.UniformSelection.HasSmallRelation3.rounding_balance_identity :
    ArithmeticCore.UniformSelection.HasSmallRelation3.ScaledLevelEstimates := by
  intro φ _ cls a d b hb hDep2 hd
  refine ⟨fun f => (coordinateSubmodule cls a b f : ℤ), reducedNumerator3 cls a b, reducedDenominator3 cls a b,
    fun f => modInverse (reducedDenominator3 cls a b f * d f) (coordinateSubmodule cls a b f),
    fun f => bezoutCoeff (reducedDenominator3 cls a b f * d f) (coordinateSubmodule cls a b f),
    fun f => spec d hb (hDep2 f).1 (hDep2 f).2 hd, fun f f' h => classFactor_coprime h,
    padic_sum_le_sum_classHeights hb fun f => (hDep2 f).1⟩
