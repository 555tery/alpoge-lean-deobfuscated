/- Reading edition
Shows that p-adic integrality and closeness on algebra generators control evaluations at
sufficiently large primes, with a quadratic mixed difference bound for tensor products.
-/

import P.AdditionalResults.A.AlgebraicNumberInertiaPredicates
import P.AdditionalResults.P.PadicEmbeddingPrimesAndValuations
import P.AdditionalResults.E.EventualPadicIntegrality

namespace AbelianVarietyArithmetic.TorsionInertia

open Filter ArithmeticAuxiliaries Algebra.TensorProduct
open scoped TensorProduct

def ForLargePrimes (Φ : ∀ (p : ℕ) [Fact p.Prime], (AlgNumbers →+* PadicAlgCl p) → Prop) : Prop :=
  ∀ᶠ m in atTop, ∀ (p : ℕ) [Fact p.Prime], m < p → ∀ e, Φ p e

variable {Φ Ψ : ∀ (p : ℕ) [Fact p.Prime], (AlgNumbers →+* PadicAlgCl p) → Prop}

theorem ForLargePrimes.mono (h : ForLargePrimes Φ) (k : ∀ p [Fact p.Prime] e, Φ p e → Ψ p e) : ForLargePrimes Ψ :=
  Eventually.mono h fun _ h p _ hp e => k p e (h p hp e)

theorem ForLargePrimes.conj2 (h : ForLargePrimes Φ) (k : ForLargePrimes Ψ) : ForLargePrimes fun p _ e => Φ p e ∧ Ψ p e :=
  (Eventually.and h k).mono fun _ h p _ hp e => ⟨h.1 p hp e, h.2 p hp e⟩

theorem ForLargePrimes.of_forall_primes (k : ∀ p [Fact p.Prime] e, Ψ p e) : ForLargePrimes Ψ := .of_forall fun _ p _ _ e => k p e

theorem ForLargePrimes.all {J : Type} [Finite J] {Φ : J → ∀ (p : ℕ) [Fact p.Prime], (AlgNumbers →+* PadicAlgCl p) → Prop}
    (h : ∀ j, ForLargePrimes (Φ j)) : ForLargePrimes fun p _ e => ∀ j, Φ j p e :=
  (eventually_all.2 h).mono fun _ h p _ hp e j => h j p hp e

variable {M : ComplexSubfield} [NumberField M]

theorem eventually_norm_base_le_one (z : M) : ForLargePrimes fun _ _ e => ‖e (algebraMap M AlgNumbers z)‖ ≤ 1 :=
  (AlgebraicNumberDescent.eventually_norm_embedding_le_one z).mono fun _ h p _ hp e => h p hp (e.comp (algebraMap M AlgNumbers))

variable {R : Type} [CommRing R] [Algebra M R] {n : ℕ} (x : Fin n → R)

structure IntegralCoordinatesClose {p : ℕ} [Fact p.Prime] (e : AlgNumbers →+* PadicAlgCl p) (r : ℝ) (w w' : R →ₐ[M] AlgNumbers) :
    Prop where
  left : ∀ l, ‖e (w (x l))‖ ≤ 1
  right : ∀ l, ‖e (w' (x l))‖ ≤ 1
  sub : ∀ l, ‖e (w (x l)) - e (w' (x l))‖ ≤ r

section
variable {x} {p : ℕ} [Fact p.Prime] {e : AlgNumbers →+* PadicAlgCl p} {r : ℝ} {w w' w'' : R →ₐ[M] AlgNumbers}

omit [NumberField M] in
theorem IntegralCoordinatesClose.symm (h : IntegralCoordinatesClose x e r w w') : IntegralCoordinatesClose x e r w' w :=
  ⟨h.right, h.left, fun l => (norm_sub_rev _ _).trans_le (h.sub l)⟩

omit [NumberField M] in
theorem IntegralCoordinatesClose.trans (h : IntegralCoordinatesClose x e r w w') (k : IntegralCoordinatesClose x e r w' w'') : IntegralCoordinatesClose x e r w w'' :=
  ⟨h.left, k.right, fun l => by simpa using val_add_le (h.sub l) (k.sub l)⟩

omit [NumberField M] in
theorem IntegralCoordinatesClose.refl2 (h : IntegralCoordinatesClose x e r w w') (hr : 0 ≤ r) : IntegralCoordinatesClose x e r w w :=
  ⟨h.left, h.left, fun l => by simpa using hr⟩

theorem mul_le' {a b : PadicAlgCl p} {s t : ℝ} (h : ‖a‖ ≤ s) (k : ‖b‖ ≤ t) : ‖a * b‖ ≤ s * t :=
  (norm_mul _ _).trans_le (mul_le_mul h k (norm_nonneg _) ((norm_nonneg _).trans h))

theorem norm_mul_sub_mul_le {a a' b b' : PadicAlgCl p} (h1 : ‖a‖ ≤ 1) (h2 : ‖b'‖ ≤ 1) (h3 : ‖a - a'‖ ≤ r)
    (h4 : ‖b - b'‖ ≤ r) : ‖a * b - a' * b'‖ ≤ r := by
  rw [show a * b - a' * b' = a * (b - b') + (a - a') * b' by ring]
  exact val_add_le (by simpa using mul_le' h1 h4) (by simpa using mul_le' h3 h2)

end

theorem eventually_integral_and_close_of_generators (hx : Algebra.adjoin M (Set.range x) = ⊤) (a : R) : ForLargePrimes fun _ _ e =>
    ∀ r, 0 ≤ r → ∀ w w' : R →ₐ[M] AlgNumbers, IntegralCoordinatesClose x e r w w' →
      ‖e (w a)‖ ≤ 1 ∧ ‖e (w a) - e (w' a)‖ ≤ r := by
  have ha : a ∈ Algebra.adjoin M (Set.range x) := hx ▸ trivial
  induction ha using Algebra.adjoin_induction with
  | mem _ h =>
    obtain ⟨l, rfl⟩ := h
    exact .of_forall_primes fun _ _ _ _ _ _ _ h => ⟨h.left l, h.sub l⟩
  | algebraMap c =>
    exact (eventually_norm_base_le_one c).mono fun _ _ _ h r hr w w' _ => by simpa [hr] using h
  | add a b _ _ ha hb =>
    refine (ha.conj2 hb).mono fun _ _ _ h r hr w w' k => ?_
    simp only [map_add]
    exact ⟨val_add_le (h.1 r hr w w' k).1 (h.2 r hr w w' k).1, by
      rw [add_sub_add_comm]
      exact val_add_le (h.1 r hr w w' k).2 (h.2 r hr w w' k).2⟩
  | mul a b _ _ ha hb =>
    refine (ha.conj2 hb).mono fun _ _ _ h r hr w w' k => ?_
    simp only [map_mul]
    exact ⟨by simpa using mul_le' (h.1 r hr w w' k).1 (h.2 r hr w w' k).1,
      norm_mul_sub_mul_le (h.1 r hr w w' k).1 (h.2 r hr w' w k.symm).1 (h.1 r hr w w' k).2
        (h.2 r hr w w' k).2⟩

theorem eventually_tensor_difference_bounds (hx : Algebra.adjoin M (Set.range x) = ⊤) (s : R ⊗[M] R) : ForLargePrimes fun _ _ e =>
    ∀ r, 0 ≤ r → ∀ u u' w w' : R →ₐ[M] AlgNumbers, IntegralCoordinatesClose x e r u u' → IntegralCoordinatesClose x e r w w' →
      ‖e (productMap u w s)‖ ≤ 1 ∧ ‖e (productMap u w s) - e (productMap u' w' s)‖ ≤ r ∧
      ‖e (productMap u w s) - e (productMap u' w s) -
        (e (productMap u w' s) - e (productMap u' w' s))‖ ≤ r * r := by
  induction s using TensorProduct.induction_on with
  | zero => exact .of_forall_primes fun _ _ _ r hr _ _ _ _ _ _ => by simp [hr, mul_nonneg]
  | tmul a b =>
    refine ((eventually_integral_and_close_of_generators x hx a).conj2 (eventually_integral_and_close_of_generators x hx b)).mono fun _ _ e h r hr u u' w w' k k' => ?_
    simp only [productMap_apply_tmul, map_mul]
    refine ⟨by simpa using mul_le' (h.1 r hr _ _ k).1 (h.2 r hr _ _ k').1,
      norm_mul_sub_mul_le (h.1 r hr _ _ k).1 (h.2 r hr _ _ k'.symm).1 (h.1 r hr _ _ k).2
        (h.2 r hr _ _ k').2, ?_⟩
    convert mul_le' (h.1 r hr _ _ k).2 (h.2 r hr _ _ k').2 using 2
    ring
  | add a b ha hb =>
    refine (ha.conj2 hb).mono fun _ _ _ h r hr u u' w w' k k' => ?_
    obtain ⟨a1, a2, a3⟩ := h.1 r hr _ _ _ _ k k'
    obtain ⟨hScaledLe, hTagCapacity, hFirstCardLe⟩ := h.2 r hr _ _ _ _ k k'
    simp only [map_add]
    refine ⟨val_add_le a1 hScaledLe, ?_, ?_⟩
    · convert val_add_le a2 hTagCapacity using 2
      ring
    · convert val_add_le a3 hFirstCardLe using 2
      ring

end AbelianVarietyArithmetic.TorsionInertia
