/- Reading edition
Uses the Chinese remainder theorem to factor the count of residue vectors avoiding
specified prime powers into a product of local counts and densities.
-/

module

public import P.Consequences.P.PowerFreeDensityImplicationChain

public section

noncomputable section

namespace ArithmeticResults.PolynomialSieveBounds

open Finset

variable {n : ℕ}

private lemma card_residue_cube (q : ℕ) :
    #(Icc (0 : Fin n → ℤ) (fun _ => (q : ℤ) - 1)) = q ^ n := by
  rw [Pi.card_Icc]
  simp [Int.card_Icc]

private lemma emod_mem_residue_cube {q : ℕ} (hq : 0 < q) (x : Fin n → ℤ) :
    (fun i => x i % (q : ℤ)) ∈ Icc (0 : Fin n → ℤ) (fun _ => (q : ℤ) - 1) := by
  have hq' : (0 : ℤ) < q := by exact_mod_cast hq
  simp only [mem_Icc, Pi.le_def, Pi.zero_apply]
  exact ⟨fun i => Int.emod_nonneg _ hq'.ne',
    fun i => by have := Int.emod_lt_of_pos (x i) hq'; omega⟩

private lemma emod_eq_self_of_mem_residue_cube {q : ℕ} {x : Fin n → ℤ}
    (hx : x ∈ Icc (0 : Fin n → ℤ) (fun _ => (q : ℤ) - 1)) : (fun i => x i % (q : ℤ)) = x := by
  simp only [mem_Icc, Pi.le_def, Pi.zero_apply] at hx
  funext i
  exact Int.emod_eq_of_lt (hx.1 i) (by have := hx.2 i; omega)

private lemma card_residue_cube_coprime_product {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (A B : (Fin n → ℤ) → Prop) [DecidablePred A] [DecidablePred B] :
    #{x ∈ Icc (0 : Fin n → ℤ) (fun _ => ((a * b : ℕ) : ℤ) - 1) |
        A (fun i => x i % (a : ℤ)) ∧ B (fun i => x i % (b : ℤ))} =
      #{x ∈ Icc (0 : Fin n → ℤ) (fun _ => (a : ℤ) - 1) | A x} *
        #{x ∈ Icc (0 : Fin n → ℤ) (fun _ => (b : ℤ) - 1) | B x} := by
  let φ : (Fin n → ℤ) → (Fin n → ℤ) × (Fin n → ℤ) :=
    fun x => (fun i => x i % (a : ℤ), fun i => x i % (b : ℤ))
  have hinj : Set.InjOn φ (Icc (0 : Fin n → ℤ) (fun _ => ((a * b : ℕ) : ℤ) - 1)) := by
    intro x hx y hy hxy
    simp only [φ, Prod.mk.injEq] at hxy
    rw [← emod_eq_self_of_mem_residue_cube hx, ← emod_eq_self_of_mem_residue_cube hy]
    funext i
    have h1 : (a : ℤ) ∣ y i - x i := Int.ModEq.dvd (congrFun hxy.1 i)
    have h2 : (b : ℤ) ∣ y i - x i := Int.ModEq.dvd (congrFun hxy.2 i)
    have h3 : ((a * b : ℕ) : ℤ) ∣ y i - x i := by
      push_cast
      exact (Nat.isCoprime_iff_coprime.2 hab).mul_dvd h1 h2
    exact Int.modEq_iff_dvd.2 h3
  have himage : (Icc (0 : Fin n → ℤ) (fun _ => ((a * b : ℕ) : ℤ) - 1)).image φ =
      Icc (0 : Fin n → ℤ) (fun _ => (a : ℤ) - 1) ×ˢ Icc (0 : Fin n → ℤ) (fun _ => (b : ℤ) - 1) := by
    apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨x, -, rfl⟩ := mem_image.1 hy
      exact mem_product.2 ⟨emod_mem_residue_cube ha x, emod_mem_residue_cube hb x⟩
    · rw [card_product, card_residue_cube, card_residue_cube, card_image_of_injOn hinj,
        card_residue_cube, mul_pow]
  rw [← card_product, ← filter_product, ← himage, filter_image,
    card_image_of_injOn (hinj.mono (filter_subset _ _))]

private lemma dvd_eval_emod_iff (F : MvPolynomial (Fin n) ℤ) {m q : ℕ} (hRatioBound5 : m ∣ q)
    (x : Fin n → ℤ) :
    (m : ℤ) ∣ MvPolynomial.eval (fun i => x i % (q : ℤ)) F ↔
      (m : ℤ) ∣ MvPolynomial.eval x F := by
  have key : ∀ y : Fin n → ℤ, ((MvPolynomial.eval y F : ℤ) : ZMod m) =
      MvPolynomial.eval₂ (Int.castRingHom (ZMod m)) (fun i => (y i : ZMod m)) F :=
    fun y => MvPolynomial.eval₂_comp (Int.castRingHom (ZMod m)) y F
  have hres : (fun i => ((x i % (q : ℤ) : ℤ) : ZMod m)) = fun i => (x i : ZMod m) := by
    funext i
    rw [← ZMod.intCast_mod (x i % (q : ℤ)) m,
      Int.emod_emod_of_dvd _ (Int.natCast_dvd_natCast.2 hRatioBound5), ZMod.intCast_mod]
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd, key, key, hres]

private lemma prime_pow_dvd_eval_emod_iff (F : MvPolynomial (Fin n) ℤ) {p k q : ℕ} (h : p ^ k ∣ q)
    (x : Fin n → ℤ) :
    (p : ℤ) ^ k ∣ MvPolynomial.eval (fun i => x i % (q : ℤ)) F ↔
      (p : ℤ) ^ k ∣ MvPolynomial.eval x F := by
  simpa using dvd_eval_emod_iff F h x

private lemma card_avoiding_prime_powers_eq_prod (F : MvPolynomial (Fin n) ℤ) (k : ℕ) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) :
    #{x ∈ Icc (0 : Fin n → ℤ) (fun _ => ((∏ p ∈ S, p ^ k : ℕ) : ℤ) - 1) |
        ∀ p ∈ S, ¬ (p : ℤ) ^ k ∣ MvPolynomial.eval x F} =
      ∏ p ∈ S, #{x ∈ Icc (0 : Fin n → ℤ) (fun _ => ((p ^ k : ℕ) : ℤ) - 1) |
        ¬ (p : ℤ) ^ k ∣ MvPolynomial.eval x F} := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [prod_empty, Nat.cast_one, sub_self, notMem_empty, IsEmpty.forall_iff,
      implies_true, filter_true]
    exact (by rw [Icc_self, card_singleton] : #(Icc (0 : Fin n → ℤ) 0) = 1)
  | insert p S hp ih =>
    have hSp : ∀ q ∈ S, q.Prime := fun q hq => hS q (mem_insert_of_mem hq)
    have hpp : p.Prime := hS p (mem_insert_self p S)
    have hcop : (p ^ k).Coprime (∏ q ∈ S, q ^ k) :=
      Nat.Coprime.prod_right fun q hq =>
        Nat.coprime_pow_primes k k hpp (hSp q hq) fun h => hp (h ▸ hq)
    have hpos : 0 < ∏ q ∈ S, q ^ k := prod_pos fun q hq => pow_pos (hSp q hq).pos k
    rw [prod_insert hp, prod_insert hp, ← ih hSp,
      ← card_residue_cube_coprime_product (pow_pos hpp.pos k) hpos hcop]
    congr 1
    refine filter_congr fun x _ => ?_
    rw [forall_mem_insert, prime_pow_dvd_eval_emod_iff F (dvd_refl _) x]
    refine and_congr Iff.rfl (forall₂_congr fun q hq => ?_)
    rw [prime_pow_dvd_eval_emod_iff F (dvd_prod_of_mem (fun q => q ^ k) hq) x]

private lemma avoid_count_add_root_count (F : MvPolynomial (Fin n) ℤ) (k p : ℕ) :
    #{x ∈ Icc (0 : Fin n → ℤ) (fun _ => ((p ^ k : ℕ) : ℤ) - 1) |
        ¬ (p : ℤ) ^ k ∣ MvPolynomial.eval x F} + residueBoxRootCount F (p ^ k) = (p ^ k) ^ n := by
  have h := card_filter_add_card_filter_not (s := Icc (0 : Fin n → ℤ)
    (fun _ => ((p ^ k : ℕ) : ℤ) - 1)) (fun x => ((p ^ k : ℕ) : ℤ) ∣ MvPolynomial.eval x F)
  rw [card_residue_cube] at h
  rw [residueBoxRootCount]
  push_cast at h ⊢
  omega

private lemma avoid_count_eq_card_mul_local_factor (F : MvPolynomial (Fin n) ℤ) (k : ℕ) {p : ℕ}
    (hp : p.Prime) :
    (#{x ∈ Icc (0 : Fin n → ℤ) (fun _ => ((p ^ k : ℕ) : ℤ) - 1) |
        ¬ (p : ℤ) ^ k ∣ MvPolynomial.eval x F} : ℝ) =
      ((p ^ k : ℕ) : ℝ) ^ n * localPowerFreeDensity2 F k p := by
  have h : (#{x ∈ Icc (0 : Fin n → ℤ) (fun _ => ((p ^ k : ℕ) : ℤ) - 1) |
        ¬ (p : ℤ) ^ k ∣ MvPolynomial.eval x F} : ℝ) + (residueBoxRootCount F (p ^ k) : ℝ) =
      ((p : ℝ) ^ k) ^ n := by
    exact_mod_cast avoid_count_add_root_count F k p
  have hp0 : (p : ℝ) ^ (k * n) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hp.ne_zero)
  rw [localPowerFreeDensity2, Nat.cast_pow (α := ℝ), ← pow_mul, mul_sub, mul_one,
    mul_div_cancel₀ _ hp0]
  rw [← pow_mul] at h
  linarith

theorem power_free_cube_count_eq_product : SiftedResidueBoxCardinality := by
  intro n F k z
  have hS : ∀ p ∈ (range (z + 1)).filter Nat.Prime, p.Prime := fun p hp => (mem_filter.1 hp).2
  rw [card_avoiding_prime_powers_eq_prod F k _ hS, partialLocalDensityProduct, Nat.cast_prod, Nat.cast_prod,
    ← prod_pow, ← prod_mul_distrib]
  exact prod_congr rfl fun p hp => avoid_count_eq_card_mul_local_factor F k (hS p hp)

end ArithmeticResults.PolynomialSieveBounds
