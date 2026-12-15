/- Reading edition
Proves eventual bounds on degrees and coefficients, clears common denominators, preserves
algebraicity under embeddings, and writes elements of the ratio field as quotients of
equal-degree homogeneous evaluations.
-/

import Mathlib
set_option autoImplicit false

namespace ProjectiveVarieties2.C.CliffordSums
open MvPolynomial Filter

theorem eventually_degree_le_and_coeffs {V L : Type} [CommRing L] (q : MvPolynomial V L) {Z : ℕ → L → Prop} (h : ∀ α, ∀ᶠ b in atTop, Z b (q.coeff α)) :
    ∀ᶠ b in atTop, q.totalDegree ≤ b ∧ ∀ α, Z b (q.coeff α) := by
  have f : (Set.range fun α => q.coeff α).Finite := ((q.support.finite_toSet.image fun α => q.coeff α).insert 0).subset (by
    rintro _ ⟨α, rfl⟩
    exact (em _).imp_right fun n => ⟨α, mem_support_iff.2 n, rfl⟩)
  exact (eventually_ge_atTop _).and (((eventually_all_finite f).2 (Set.forall_mem_range.2 h)).mono fun b => Set.forall_mem_range.1)

theorem den {V W : Type} (χ : MvPolynomial V (MvPolynomial W ℚ)) : ∃ M : ℤ, M ≠ 0 ∧ ∀ α, ∃ P : MvPolynomial W ℤ, map (algebraMap ℤ ℚ) P = M * χ.coeff α := by
  have k : ∀ q : MvPolynomial W ℚ, ∃ M : ℤ, M ≠ 0 ∧ ∃ P : MvPolynomial W ℤ, map (algebraMap ℤ ℚ) P = M * q := fun q => by
    induction q using MvPolynomial.induction_on with
    | C a => exact ⟨a.den, by simp, C a.num, by rw [map_C, ← map_intCast (C : ℚ →+* _), ← map_mul]; simp⟩
    | add p q a b =>
      obtain ⟨M, m, P, a⟩ := a
      obtain ⟨M', m', P', b⟩ := b
      exact ⟨M * M', mul_ne_zero m m', M' * P + M * P', by simp only [map_add, map_mul, map_intCast, a, b]; push_cast; ring⟩
    | mul_X p j a => exact a.imp fun M ⟨m, P, a⟩ => ⟨m, P * X j, by rw [map_mul, a, map_X, mul_assoc]⟩
  choose M m P h using k
  refine ⟨∏ α ∈ χ.support, M (χ.coeff α), Finset.prod_ne_zero_iff.2 fun _ _ => m _, fun α => ?_⟩
  by_cases n : α ∈ χ.support
  · obtain ⟨c, e⟩ := Finset.dvd_prod_of_mem (fun α => M (χ.coeff α)) n
    exact ⟨c * P (χ.coeff α), by rw [e, map_mul, map_intCast, h]; push_cast; ring⟩
  · exact ⟨0, by rw [notMem_support_iff.1 n]; simp⟩

theorem isAlgebraic_over_image_adjoin {ι K Ω L : Type} [Field K] [CharZero K] [Field Ω] [Field L] [CharZero L] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] (φ : Ω →+* L) {y : ι → K}
    (h : IntermediateField.adjoin ℚ (Set.range y) = ⊤) (c : Ω) : IsAlgebraic (IntermediateField.adjoin ℚ (Set.range (φ ∘ algebraMap K Ω ∘ y))) (φ c) :=
  (Algebra.IsAlgebraic.isAlgebraic (R := K) c).ringHom_of_comp_eq ((φ.comp (algebraMap K Ω)).codRestrict _ fun a => by
    have := IntermediateField.adjoin_map ℚ (Set.range y) (φ.comp (algebraMap K Ω)).toRatAlgHom
    rw [h, ← Set.range_comp] at this
    exact this.le ⟨a, trivial, rfl⟩) φ (RingHom.injective _) rfl

variable {Ω R S : Type} [Field Ω] [Field R] [Field S] [Algebra Ω R] [Algebra Ω S] {N n : ℕ}
theorem exists_common_denominator32 {V ι : Type} [Fintype ι] (x : V → R) {H : ℕ → MvPolynomial V Ω → Prop} (one : H 0 1) (mul : ∀ {i j a b}, H i a → H j b → H (i + j) (a * b)) {r : ι → R}
    (h : ∀ i, ∃ e a b, H e a ∧ H e b ∧ aeval x b ≠ 0 ∧ aeval x a = aeval x b * r i) : ∃ e b, H e b ∧ aeval x b ≠ 0 ∧ ∀ i, ∃ a, H e a ∧ aeval x a = aeval x b * r i := by
  classical
  suffices ∀ s : Finset ι, ∃ e b, H e b ∧ aeval x b ≠ 0 ∧ ∀ i ∈ s, ∃ a, H e a ∧ aeval x a = aeval x b * r i from
    (this .univ).imp fun e => Exists.imp fun b k => ⟨k.1, k.2.1, fun i => k.2.2 i (Finset.mem_univ i)⟩
  refine Finset.induction ⟨0, 1, one, by simp, by simp⟩ fun i s _ ⟨e, b, p, q, t⟩ => ?_
  obtain ⟨e', a', b', p1, p2, hDenNe10, hQuotEq4⟩ := h i
  refine ⟨e + e', b * b', mul p p2, by rw [map_mul]; exact mul_ne_zero q hDenNe10, (Finset.forall_mem_insert _ _ _).2 ⟨⟨b * a', mul p p1, by rw [map_mul, map_mul, hQuotEq4, mul_assoc]⟩, fun j m => ?_⟩⟩
  obtain ⟨a, u, v⟩ := t j m
  exact ⟨a * b', mul u p2, by rw [map_mul, map_mul, v, mul_right_comm]⟩

theorem rescaleUnit {x : Fin N → R} {r : R} (h : r ∈ IntermediateField.adjoin Ω {w | ∃ i j, w = x i / x j}) :
    ∃ (e : ℕ) (a b : MvPolynomial (Fin N) Ω), a.IsHomogeneous e ∧ b.IsHomogeneous e ∧ aeval x b ≠ 0 ∧ aeval x a = aeval x b * r := by
  induction h using IntermediateField.adjoin_induction with
  | mem _ h =>
    obtain ⟨i, j, rfl⟩ := h
    by_cases z : x j = 0
    · exact ⟨0, 0, 1, isHomogeneous_zero _ _ _, isHomogeneous_one _ _, by simp, by simp [z]⟩
    · exact ⟨1, X i, X j, isHomogeneous_X _ _, isHomogeneous_X _ _, by simpa using z, by simp [mul_div_cancel₀ _ z]⟩
  | algebraMap c => exact ⟨0, C c, 1, isHomogeneous_C _ _, isHomogeneous_one _ _, by simp, by simp⟩
  | add _ _ _ _ p q =>
    obtain ⟨e, a, b, p1, p2, hDenNe10, hQuotEq4⟩ := p
    obtain ⟨e', a', b', hNumMem2, hDenMem, hOtherDenNe, hOtherEq⟩ := q
    exact ⟨e + e', a * b' + b * a', b * b', (p1.mul hDenMem).add (p2.mul hNumMem2), p2.mul hDenMem, by simp [hDenNe10, hOtherDenNe], by simp only [map_add, map_mul, hQuotEq4, hOtherEq]; ring⟩
  | inv r _ p =>
    obtain ⟨e, a, b, p1, p2, hDenNe10, hQuotEq4⟩ := p
    by_cases z : r = 0
    · exact ⟨e, a, b, p1, p2, hDenNe10, by simpa [z] using hQuotEq4⟩
    · exact ⟨e, b, a, p2, p1, by simp [hDenNe10, hQuotEq4, z], by simp [hQuotEq4, z]⟩
  | mul _ _ _ _ p q =>
    obtain ⟨e, a, b, p1, p2, hDenNe10, hQuotEq4⟩ := p
    obtain ⟨e', a', b', hNumMem2, hDenMem, hOtherDenNe, hOtherEq⟩ := q
    exact ⟨e + e', a * a', b * b', p1.mul hNumMem2, p2.mul hDenMem, by simp [hDenNe10, hOtherDenNe], by simp only [map_mul, hQuotEq4, hOtherEq]; ring⟩

theorem hom {e : ℕ} {b : MvPolynomial (Fin N) Ω} {a : Fin n → MvPolynomial (Fin N) Ω} (hb : b.IsHomogeneous e) (ha : ∀ o, (a o).IsHomogeneous e) (F : MvPolynomial (Fin n) Ω) :
    ∃ (D : ℕ) (H : MvPolynomial (Fin N) Ω), H.IsHomogeneous (e * D) ∧ ∀ (T : Type) [Field T] [Algebra Ω T] (z : Fin N → T) (t : Fin n → T),
      (∀ o, aeval z (a o) = aeval z b * t o) → aeval z H = aeval z b ^ D * aeval t F := by
  induction F using MvPolynomial.induction_on with
  | C c => exact ⟨0, C c, isHomogeneous_C _ _, by simp⟩
  | add p q u v =>
    obtain ⟨D, H, u1, hEval63⟩ := u
    obtain ⟨D', H', v1, v2⟩ := v
    exact ⟨D + D', H * b ^ D' + b ^ D * H', mul_add e D D' ▸ (u1.mul (hb.pow _)).add ((hb.pow _).mul v1),
      fun T _ _ z t h => by simp only [map_add, map_mul, map_pow, hEval63 T z t h, v2 T z t h]; ring⟩
  | mul_X p j u =>
    obtain ⟨D, H, u1, hEval63⟩ := u
    exact ⟨D + 1, H * a j, u1.mul (ha j), fun T _ _ z t h => by simp only [map_mul, aeval_X, hEval63 T z t h, h]; ring⟩

theorem exists_specialization_point_nonvanishing [IsAlgClosed S] {x : Fin N → R} {t : Fin n → R} (x0 : x ≠ 0) (top : IntermediateField.adjoin Ω {w | ∃ i j, w = x i / x j} = ⊤)
    (top' : IntermediateField.adjoin Ω (Set.range t) = ⊤) {Z : (Fin N → S) → Prop} (tr : ∀ (f : MvPolynomial (Fin N) Ω) m, f.IsHomogeneous m → aeval x f = 0 → ∀ z, Z z → aeval z f = 0)
    (hDataZ : ∀ z ≠ 0, (∀ f : MvPolynomial (Fin N) Ω, aeval x f = 0 → aeval z f = 0) → Z z) {χ : MvPolynomial (Fin n) Ω} (c : aeval t χ = 0) :
    ∃ (e : ℕ) (a : Option (Fin n) → MvPolynomial (Fin N) Ω) (f : Fin N → MvPolynomial (Fin n) Ω), (∀ o, (a o).IsHomogeneous e) ∧
      (∀ z (s : Fin n → S), Z z → aeval z (a none) ≠ 0 → (∀ o, aeval z (a (some o)) = aeval z (a none) * s o) → aeval s χ = 0 ∧ ∀ i j, z i * aeval s (f j) = z j * aeval s (f i)) ∧
      ∃ (z : _) (s : Fin n → S) (i : _), Z z ∧ aeval z (a none) ≠ 0 ∧ (∀ o, aeval z (a (some o)) = aeval z (a none) * s o) ∧ aeval s (f i) ≠ 0 := by
  obtain ⟨l, hApplyNe⟩ := Function.ne_iff.1 x0
  obtain ⟨e, b, hbProp, hbCond, hbSpec⟩ := exists_common_denominator32 x (H := fun e a => a.IsHomogeneous e) (isHomogeneous_one _ Ω) IsHomogeneous.mul fun o => rescaleUnit (top.ge trivial : t o ∈ _)
  choose a a1 a2 using hbSpec
  obtain ⟨-, q, -, hDenMem, hOtherDenNe⟩ := exists_common_denominator32 (Ω := Ω) t (H := fun _ _ => True) trivial (fun _ _ => trivial) (r := fun i => x i / x l) fun i => by
    obtain ⟨u, v, h⟩ := (IntermediateField.mem_adjoin_range_iff Ω t _).1 (top'.ge trivial : x i / x l ∈ _)
    by_cases z : aeval t v = 0
    · exact ⟨0, 0, 1, trivial, trivial, by simp, by simp [h, z]⟩
    · exact ⟨0, u, v, trivial, trivial, z, by rw [h, mul_div_cancel₀ _ z]⟩
  choose f _ f2 using hOtherDenNe
  choose D H h1 h2 using hom hbProp a1
  refine ⟨e, fun o => o.elim b a, f, fun o => o.casesOn hbProp a1, fun z s m (u : aeval z b ≠ 0) v => ⟨(mul_eq_zero.1 ((h2 χ S z s v).symm.trans
    (tr _ _ (h1 χ) (by rw [h2 χ R x t a2, c, mul_zero]) z m))).resolve_left (pow_ne_zero _ u), fun i j => ?_⟩, ?_⟩
  · have := tr _ _ (((isHomogeneous_X Ω i).mul ((hbProp.pow (D (f i))).mul (h1 (f j)))).sub ((isHomogeneous_X Ω j).mul ((h1 (f i)).mul (hbProp.pow (D (f j)))))) (by
      simp only [map_sub, map_mul, map_pow, aeval_X, h2 _ R x t a2, f2]; ring) z m
    simp only [map_sub, map_mul, map_pow, aeval_X, h2 _ S z s v] at this
    exact mul_left_cancel₀ (pow_ne_zero (D (f i) + D (f j)) u) (by linear_combination this)
  have := RingHom.ker_isPrime (aeval x : MvPolynomial _ Ω →ₐ[Ω] R)
  obtain ⟨z, m, u⟩ : ∃ z ∈ zeroLocus S (RingHom.ker (aeval x : MvPolynomial _ Ω →ₐ[Ω] R)), aeval z (X l * (b * H (f l))) ≠ 0 := by
    by_contra! k
    have := (IsPrime.vanishingIdeal_zeroLocus (K := S) _).le (mem_vanishingIdeal_iff.2 k)
    rw [RingHom.mem_ker, map_mul, map_mul, aeval_X, h2 _ R x t a2, f2, div_self hApplyNe, mul_one] at this
    exact mul_ne_zero hApplyNe (mul_ne_zero hbCond (mul_ne_zero (pow_ne_zero _ hbCond) hDenMem)) this
  rw [map_mul, map_mul, aeval_X, mul_ne_zero_iff, mul_ne_zero_iff] at u
  have v := fun o => (mul_div_cancel₀ (aeval z (a o)) u.2.1).symm
  exact ⟨z, _, l, hDataZ z (fun r => u.1 (congrFun r l)) m, u.2.1, v, right_ne_zero_of_mul ((h2 _ S z _ v).symm.trans_ne u.2.2)⟩
end ProjectiveVarieties2.C.CliffordSums
