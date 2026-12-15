/- Reading edition
Constructs positive integer multipliers by grouping prime powers by class and proves their
prescribed valuations and logarithmic height bounds.
-/

module
public import P.Arithmetic.V.ValuationModelReductionStatements

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.UniformSelection.Approximation3

def primeOfPrimeFactor {n : ℕ} (p : n.primeFactors) : Nat.Primes :=
  ⟨p.1, Nat.prime_of_mem_primeFactors p.2⟩

def intPrimeDivisors (v : ℤ) : Finset Nat.Primes :=
  v.natAbs.primeFactors.attach.map
    ⟨primeOfPrimeFactor, fun _ _ h => Subtype.ext (congrArg Subtype.val h :)⟩

theorem mem_int_prime_divisors_iff {v : ℤ} (hWitness : v ≠ 0) (q : Nat.Primes) :
    q ∈ intPrimeDivisors v ↔ ((q : ℕ) : ℤ) ∣ v := by
  rw [intPrimeDivisors, Finset.mem_map, Int.natCast_dvd]
  constructor
  · rintro ⟨p, -, rfl⟩
    exact Nat.dvd_of_mem_primeFactors p.2
  · intro h
    exact ⟨⟨q, Nat.mem_primeFactors.2 ⟨q.2, h, Int.natAbs_ne_zero.2 hWitness⟩⟩,
      Finset.mem_attach _ _, rfl⟩

theorem sum_int_prime_divisors (v : ℤ) (g : ℕ → ℝ) :
    ∑ q ∈ intPrimeDivisors v, g q = ∑ n ∈ v.natAbs.primeFactors, g n := by
  rw [intPrimeDivisors, Finset.sum_map]
  exact Finset.sum_attach _ _

theorem sum_padic_val_mul_log_eq_height {v : ℤ} (hWitness : v ≠ 0) :
    ∑ q ∈ intPrimeDivisors v, (padicValInt q v : ℝ) * Real.log (q : ℕ) = integerLogHeight v := by
  have h1 : (1 : ℝ) ≤ |(v : ℝ)| := by exact_mod_cast Int.one_le_abs hWitness
  have h2 : ((v.natAbs : ℕ) : ℝ) = |(v : ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  have h3 : integerLogHeight v = ∑ n ∈ v.natAbs.primeFactors, (v.natAbs.factorization n : ℝ) * Real.log n := by
    rw [integerLogHeight, max_eq_right h1, ← h2, Real.log_nat_eq_sum_factorization, Finsupp.sum,
      Nat.support_factorization]
  rw [h3, sum_int_prime_divisors v fun n => (padicValInt n v : ℝ) * Real.log n]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [Nat.factorization_def _ (Nat.prime_of_mem_primeFactors hn), padicValInt]

def primeClassProduct {φ : Type} [DecidableEq φ] (Ps : Finset Nat.Primes) (cls : Nat.Primes → φ)
    (multiplier4 : Nat.Primes → ℕ) (f : φ) : ℕ :=
  ∏ q ∈ Ps.filter (fun q => cls q = f), (q : ℕ) ^ multiplier4 q

variable {φ : Type} [DecidableEq φ]

theorem prime_class_product_pos (Ps : Finset Nat.Primes) (cls : Nat.Primes → φ) (multiplier4 : Nat.Primes → ℕ)
    (f : φ) : 0 < primeClassProduct Ps cls multiplier4 f :=
  Finset.prod_pos fun q _ => pow_pos q.2.pos _

theorem log_prime_class_product (Ps : Finset Nat.Primes) (cls : Nat.Primes → φ) (multiplier4 : Nat.Primes → ℕ)
    (f : φ) : Real.log (primeClassProduct Ps cls multiplier4 f) =
      ∑ q ∈ Ps.filter (fun q => cls q = f), (multiplier4 q : ℝ) * Real.log (q : ℕ) := by
  rw [primeClassProduct, Nat.cast_prod,
    Real.log_prod fun q _ => by exact_mod_cast (pow_pos q.2.pos (multiplier4 q)).ne']
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Nat.cast_pow, Real.log_pow]

theorem log_prime_class_product_le {v : ℤ} (hWitness : v ≠ 0) (cls : Nat.Primes → φ) {multiplier4 : Nat.Primes → ℕ}
    (hk : ∀ q : Nat.Primes, ((q : ℕ) : ℤ) ∣ v → multiplier4 q ≤ 2 * padicValInt q v) (f : φ) :
    Real.log (primeClassProduct (intPrimeDivisors v) cls multiplier4 f) ≤ 2 * integerLogHeight v := by
  have hlog : ∀ q : Nat.Primes, 0 ≤ Real.log (q : ℕ) := fun q =>
    Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
  rw [log_prime_class_product, ← sum_padic_val_mul_log_eq_height hWitness, Finset.mul_sum]
  calc ∑ q ∈ (intPrimeDivisors v).filter (fun q => cls q = f), (multiplier4 q : ℝ) * Real.log (q : ℕ)
      ≤ ∑ q ∈ (intPrimeDivisors v).filter (fun q => cls q = f),
          2 * ((padicValInt q v : ℝ) * Real.log (q : ℕ)) := by
        refine Finset.sum_le_sum fun q hq => ?_
        have h := hk q ((mem_int_prime_divisors_iff hWitness q).1 (Finset.mem_filter.1 hq).1)
        have h' : (multiplier4 q : ℝ) ≤ 2 * padicValInt q v := by exact_mod_cast h
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right h' (hlog q)
    _ ≤ ∑ q ∈ intPrimeDivisors v, 2 * ((padicValInt q v : ℝ) * Real.log (q : ℕ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun q _ _ =>
          mul_nonneg zero_le_two (mul_nonneg (Nat.cast_nonneg _) (hlog q))

theorem padic_val_prime_class_product (Ps : Finset Nat.Primes) (cls : Nat.Primes → φ)
    (multiplier4 : Nat.Primes → ℕ) {q : Nat.Primes} (hq : q ∈ Ps) :
    padicValNat q (primeClassProduct Ps cls multiplier4 (cls q)) = multiplier4 q := by
  rw [← Nat.factorization_def _ q.2, primeClassProduct,
    Nat.factorization_prod fun q' _ => (pow_pos q'.2.pos (multiplier4 q')).ne', Finsupp.finsetSum_apply,
    Finset.sum_eq_single q]
  · simp [Nat.factorization_pow, q.2.factorization]
  · intro q' _ hNonzero
    have h : (q' : ℕ) ≠ q := fun h => hNonzero (Subtype.ext h)
    simp [Nat.factorization_pow, q'.2.factorization, h]
  · exact fun h => (h (Finset.mem_filter.2 ⟨hq, rfl⟩)).elim

theorem prime_class_product_spec {v : ℤ} (hWitness : v ≠ 0) (cls : Nat.Primes → φ) {multiplier4 : Nat.Primes → ℕ}
    (hk : ∀ q : Nat.Primes, ((q : ℕ) : ℤ) ∣ v → multiplier4 q ≤ 2 * padicValInt q v) :
    (∀ q, q ∈ intPrimeDivisors v ↔ ((q : ℕ) : ℤ) ∣ v) ∧
    ∑ q ∈ intPrimeDivisors v, (padicValInt q v : ℝ) * Real.log (q : ℕ) = integerLogHeight v ∧
    (∀ f, 0 < primeClassProduct (intPrimeDivisors v) cls multiplier4 f ∧
      Real.log (primeClassProduct (intPrimeDivisors v) cls multiplier4 f) ≤ 2 * integerLogHeight v) ∧
    ∀ q ∈ intPrimeDivisors v,
      padicValNat q (primeClassProduct (intPrimeDivisors v) cls multiplier4 (cls q)) = multiplier4 q :=
  ⟨mem_int_prime_divisors_iff hWitness, sum_padic_val_mul_log_eq_height hWitness,
    fun f => ⟨prime_class_product_pos _ cls multiplier4 f, log_prime_class_product_le hWitness cls hk f⟩,
    fun _ hq => padic_val_prime_class_product _ cls multiplier4 hq⟩

theorem prime_class_multipliers : PrimeClassMultipliers := fun _ _ _ cls _ hWitness hk =>
  ⟨_, _, prime_class_product_spec hWitness cls hk⟩

end ArithmeticCore.UniformSelection.Approximation3
