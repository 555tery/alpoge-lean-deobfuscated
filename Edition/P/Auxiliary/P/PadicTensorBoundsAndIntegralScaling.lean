/- Reading edition
Proves stability of pointwise p-adic tensor bounds under arithmetic and integral
transformations, then constructs integral scalar multiples approximating p-adically
integral tensors to any prescribed precision.
-/

module

public import P.Auxiliary.P.PadicTensorDecompositionCosts

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation
variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {m k : ℤ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}

set_option linter.unusedSectionVars false

private theorem one_lt_prime_cast : (1 : ℚ) < ℓ := by exact_mod_cast hℓ.out.one_lt

private theorem prime_neg_zpow_pos (m : ℤ) : (0 : ℚ) < (ℓ : ℚ) ^ (-m) := zpow_pos (one_pos.trans one_lt_prime_cast) _

private theorem prime_neg_zpow_add (m k : ℤ) : (ℓ : ℚ) ^ (-(m + k)) = (ℓ : ℚ) ^ (-m) * (ℓ : ℚ) ^ (-k) := by
  rw [neg_add, zpow_add₀ (one_pos.trans one_lt_prime_cast).ne']

private theorem padic_norm_le_neg_val_zpow (c : ℚ) : padicNorm ℓ c ≤ (ℓ : ℚ) ^ (-padicValRat ℓ c) := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (padicNorm.eq_zpow_of_nonzero hc).le

namespace PadicTensorBound

theorem mono (h : PadicTensorBound ℓ m S) (hk : k ≤ m) : PadicTensorBound ℓ k S := fun x =>
  (h x).trans (zpow_le_zpow_right₀ one_lt_prime_cast.le (neg_le_neg hk))

theorem of_integral2 (h : Integral S) : PadicTensorBound ℓ 0 S := fun x => by
  obtain ⟨n, hn⟩ := h x
  simpa [hn] using padicNorm.of_int n

theorem sum2 {ι : Type} {s : Finset ι} {t : ι → (∀ v, X v) → ℚ} (h : ∀ j ∈ s, PadicTensorBound ℓ m (t j)) :
    PadicTensorBound ℓ m (∑ j ∈ s, t j) := fun x => by
  rw [Finset.sum_apply]
  exact padicNorm.sum_le' (fun j hj => h j hj x) (prime_neg_zpow_pos m).le

theorem add {S' : (∀ v, X v) → ℚ} (h : PadicTensorBound ℓ m S) (h' : PadicTensorBound ℓ m S') : PadicTensorBound ℓ m (S + S') := fun x =>
  padicNorm.nonarchimedean.trans (max_le (h x) (h' x))

theorem sub2 {S' : (∀ v, X v) → ℚ} (h : PadicTensorBound ℓ m S) (h' : PadicTensorBound ℓ m S') : PadicTensorBound ℓ m (S - S') := fun x =>
  padicNorm.sub.trans (max_le (h x) (h' x))

protected theorem tensor2 (hS : PadicTensorBound ℓ m S) (hT : PadicTensorBound ℓ k T) : PadicTensorBound ℓ (m +
    k) (tensor2 S T) := fun x => by
  rw [tensor2, padicNorm.mul, prime_neg_zpow_add]
  exact mul_le_mul (hS _) (hT _) (padicNorm.nonneg _) (prime_neg_zpow_pos m).le

theorem smul_of_norm_le (h : PadicTensorBound ℓ m S) {c : ℚ} (hc : padicNorm ℓ c ≤ (ℓ : ℚ) ^ (-k)) : PadicTensorBound ℓ (m + k) (c • S) :=
  fun x => by
    rw [Pi.smul_apply, smul_eq_mul, mul_comm, padicNorm.mul, prime_neg_zpow_add]
    exact mul_le_mul (h _) hc (padicNorm.nonneg _) (prime_neg_zpow_pos m).le

theorem smul (h : PadicTensorBound ℓ m S) (c : ℚ) : PadicTensorBound ℓ (m + padicValRat ℓ c) (c • S) :=
    h.smul_of_norm_le (padic_norm_le_neg_val_zpow c)

theorem of_integer_linear_combination (h : PadicTensorBound ℓ m T) (a : (∀ v, X v) → (∀ v, Y v) → ℤ) (hS : ∀ x, S x = ∑ z, a x z * T z) :
    PadicTensorBound ℓ m S := fun x => by
  rw [hS]
  refine padicNorm.sum_le' (fun z _ => ?_) (prime_neg_zpow_pos m).le
  rw [padicNorm.mul]
  exact (mul_le_of_le_one_left (padicNorm.nonneg _) (padicNorm.of_int _)).trans (h z)

protected theorem localApply (h : PadicTensorBound ℓ m T) (A : ∀ v, X v → Y v → ℤ) :
    PadicTensorBound ℓ m (localApply (fun v a b => (A v a b : ℚ)) T) :=
  h.of_integer_linear_combination (fun x z => ∏ v, A v (x v) (z v)) fun x => by simp [localApply]

theorem exists_prime_pow_mul_of_integral {b : ℕ} (h : PadicTensorBound ℓ b S) (hS : Integral S) (x : ∀ v,
    X v) : ∃ k : ℤ, S x = ℓ ^ b * k := by
  obtain ⟨n, hn⟩ := hS x
  obtain ⟨k, hk⟩ := padicNorm.dvd_iff_norm_le.2 (hn ▸ h x)
  exact ⟨k, by rw [hn, hk]; push_cast; rfl⟩

end PadicTensorBound

theorem exists_padic_bound (S : (∀ v, X v) → ℚ) : ∃ m, PadicTensorBound ℓ m S := by
  obtain ⟨m, hm⟩ := Finite.exists_ge fun x => padicValRat ℓ (S x)
  exact ⟨m, fun x => (padic_norm_le_neg_val_zpow _).trans (zpow_le_zpow_right₀ one_lt_prime_cast.le (neg_le_neg (hm x)))⟩

theorem exists_bound_le_val_sum {ι : Type} [Fintype ι] {t : ι → (∀ v, X v) → ℚ} {m : ι → ℤ} (h : ∀ j, PadicTensorBound ℓ (m j) (t j))
    {x : ∀ v, X v} (hx : (∑ j, t j) x ≠ 0) : ∃ j, m j ≤ padicValRat ℓ ((∑ j, t j) x) := by
  by_contra hlt
  have := PadicTensorBound.sum2 (s := univ) (fun j _ => (h j).mono (Int.add_one_le_of_lt (not_le.1 (not_exists.1 hlt j)))) x
  rw [padicNorm.eq_zpow_of_nonzero hx, zpow_le_zpow_iff_right₀ one_lt_prime_cast] at this
  omega

private theorem den_coprime_of_norm_le_one {c : ℚ} (h : padicNorm ℓ c ≤ 1) : c.den.Coprime ℓ := by
  refine ((Nat.Prime.coprime_iff_not_dvd hℓ.out).2 fun hd => ?_).symm
  have hnum : padicNorm ℓ (c.num : ℚ) = 1 := (padicNorm.int_eq_one_iff _).2 fun hn =>
    hℓ.out.one_lt.ne' (Nat.eq_one_of_dvd_coprimes c.reduced (Int.natCast_dvd.1 hn) hd)
  rw [← Rat.mul_den_eq_num, padicNorm.mul] at hnum
  have := (mul_le_of_le_one_left (padicNorm.nonneg _) h).trans_lt ((padicNorm.nat_lt_one_iff _).2 hd)
  exact this.ne hnum

theorem PadicTensorBound.exists_integral_scaling (h : PadicTensorBound ℓ 0 S) (b : ℕ) :
    ∃ M : ℕ, Integral ((M : ℚ) • S) ∧ PadicTensorBound ℓ b (S - (M : ℚ) • S) := by
  set d := ∏ x, (S x).den
  have hd : d.Coprime (ℓ ^ b) :=
    (Nat.Coprime.prod_left fun x _ => den_coprime_of_norm_le_one (by simpa using h x)).pow_right b
  have hφ : (ℓ ^ b).totient ≠ 0 := (Nat.totient_pos.2 (pow_pos hℓ.out.pos b)).ne'
  refine ⟨d ^ (ℓ ^ b).totient, fun x => ?_, ?_⟩
  · obtain ⟨k, hk⟩ := (dvd_prod_of_mem (fun x => (S x).den) (mem_univ x)).trans (dvd_pow_self d hφ)
    refine ⟨k * (S x).num, ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, hk, Int.cast_mul, ← Rat.den_mul_eq_num]
    push_cast
    ring
  · have hdvd := padicNorm.dvd_iff_norm_le.1 (Nat.ModEq.pow_totient hd).dvd
    simpa [sub_smul] using h.smul_of_norm_le hdvd

end AuxiliaryTheory.PlanarValuation
