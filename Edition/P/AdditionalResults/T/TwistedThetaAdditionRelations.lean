/- Reading edition
Packages the rational symplectic form as a skew-symmetric bilinear map, proves torsion
representative congruences and additive character identities, and derives lattice-shift
scaling and 2r-fold product addition expansions for twisted abstract theta translates.
-/

import P.AdditionalResults.R.RationalThetaAxiomsAndCoords

namespace Torsion5

open Matrix MvPolynomial Transcendence.K
namespace TwistedTheta

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {r : ℕ} {e : ℚ → k} {θ : RatCharSpace n → k}

def hf3 (n : Type) [Fintype n] : RatCharSpace n →ₗ[ℚ] RatCharSpace n →ₗ[ℚ] ℚ := LinearMap.mk₂ ℚ hyPolar
  (fun a b c => by simp only [hyPolar, Prod.fst_add, Prod.snd_add, add_dotProduct]; ring)
  (fun s a b => by simp only [hyPolar, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, smul_eq_mul]; ring)
  (fun a b c => by simp only [hyPolar, Prod.fst_add, Prod.snd_add, dotProduct_add]; ring)
  fun s a b => by simp only [hyPolar, Prod.smul_fst, Prod.smul_snd, dotProduct_smul, smul_eq_mul]; ring

omit [DecidableEq n] in
theorem rat_symp_eq_bilin (a b : RatCharSpace n) : hyPolar a b = hf3 n a b := rfl

omit [DecidableEq n] in
theorem rat_symp_bilin_skew (a b : RatCharSpace n) : hf3 n a b = -hf3 n b a := by
  simp only [← rat_symp_eq_bilin, hyPolar, dotProduct_comm a.1, dotProduct_comm a.2]; ring

def hApprox13 (z : (n → ℤ) × (n → ℤ)) : RatCharSpace n := (fun i => z.1 i, fun i => z.2 i)

omit [Fintype n] [DecidableEq n] in
theorem mem_int_lattice_iff {l : RatCharSpace n} : l ∈ intLattice n ↔ ∃ z, l = hApprox13 z := by
  simp only [intLattice, AddSubgroup.mem_prod, AddSubgroup.mem_pi, Set.mem_univ, true_imp_iff,
    AddSubgroup.mem_zmultiples_iff, zsmul_one]
  constructor
  · rintro ⟨h1, h2⟩
    choose a ha using h1
    choose b hb using h2
    exact ⟨(a, b), Prod.ext (funext fun i => (ha i).symm) (funext fun i => (hb i).symm)⟩
  · rintro ⟨z, rfl⟩
    exact ⟨fun i => ⟨_, rfl⟩, fun i => ⟨_, rfl⟩⟩

omit [Fintype n] [DecidableEq n] in
theorem nsmul_torsion_rep {m : ℕ} (hm : m ≠ 0) (b : LayeredIndex n m) :
    m • hpq2 b = hApprox13 (fun i => b.1 i, fun i => b.2 i) := by
  have : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hm
  ext i <;> simp [hpq2, hApprox13] <;> field_simp

omit [Fintype n] [DecidableEq n] in
theorem nsmul_torsion_rep_mem {m : ℕ} (hm : m ≠ 0) (b : LayeredIndex n m) : m • hpq2 b ∈ intLattice n :=
  mem_int_lattice_iff.2 ⟨_, nsmul_torsion_rep hm b⟩

omit [Fintype n] [DecidableEq n] in
theorem sq_smul_mem_int_lattice {a : RatCharSpace n} (h : r • a ∈ intLattice n) : r ^ 2 • a ∈ intLattice n := by
  rw [sq, mul_smul]
  exact nsmul_mem h r

omit [Fintype n] [DecidableEq n] in
theorem exists_torsion_rep_mod {m : ℕ} (hm : m ≠ 0) {z : (n → ℤ) × (n → ℤ)} {β : RatCharSpace n} (h : m • β = hApprox13 z) :
    ∃ b : LayeredIndex n m, β - hpq2 b ∈ intLattice n ∧ ∀ i, ((b.1 i : ℕ) : ℤ) = z.1 i % m ∧
      ((b.2 i : ℕ) : ℤ) = z.2 i % m := by
  have m0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hm
  have m1 : (0 : ℤ) < m := by omega
  let f : ℤ → Fin m := fun a => ⟨(a % m).toNat, by have := Int.emod_lt_of_pos a m1; omega⟩
  have hf : ∀ a, ((f a : ℕ) : ℤ) = a % m := fun a => Int.toNat_of_nonneg (Int.emod_nonneg _ m1.ne')
  have k : ∀ (a : ℤ) (x : ℚ), m * x = a → x - ((f a : ℕ) : ℚ) / m = (a / m : ℤ) := fun a x h => by
    have := congrArg (Int.cast : ℤ → ℚ) ((congrArg (· + m * (a / m)) (hf a)).trans
      (Int.emod_add_mul_ediv a m))
    push_cast at this
    field_simp
    linear_combination h - this
  refine ⟨(fun i => f (z.1 i), fun i => f (z.2 i)), mem_int_lattice_iff.2
    ⟨(fun i => z.1 i / m, fun i => z.2 i / m), ?_⟩, fun i => ⟨hf _, hf _⟩⟩
  ext i
  · exact k _ _ (by simpa [hApprox13] using congrFun (congrArg Prod.fst h) i)
  · exact k _ _ (by simpa [hApprox13] using congrFun (congrArg Prod.snd h) i)

def T (e : ℚ → k) (θ : RatCharSpace n → k) (A β : RatCharSpace n) : k := e (hyPolar β A) * θ (A + β)

variable (h : AbstractTheta r e θ)
include h

theorem constantCoeff_eq_one : e 0 = 1 := by
  have := h.add 1 0
  rw [add_zero, h.one] at this
  linear_combination this

theorem ne_zero3 (t : ℚ) : e t ≠ 0 :=
  left_ne_zero_of_mul_eq_one ((h.add t (-t)).symm.trans (by rw [add_neg_cancel, constantCoeff_eq_one h]))

theorem prod_char_eq_char_sum {J : Type} (s : Finset J) (f : J → ℚ) : ∏ j ∈ s, e (f j) = e (∑ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [constantCoeff_eq_one h]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, h.add, ih]

theorem char_two_mul_int (z : ℤ) : e (2 * z) = 1 := by
  have h2 : e 2 = 1 := by rw [← one_add_one_eq_two, h.add, h.one]; ring
  induction z with
  | zero => simp [constantCoeff_eq_one h]
  | succ i ih =>
    rw [Int.cast_add, Int.cast_one, mul_add, mul_one, h.add, ih, h2, mul_one]
  | pred i ih =>
    have := h.add (2 * ((-i - 1 : ℤ) : ℚ)) 2
    rw [h2, mul_one, show 2 * ((-i - 1 : ℤ) : ℚ) + 2 = 2 * ((-i : ℤ) : ℚ) by push_cast; ring] at this
    rw [← this, ih]

theorem twisted_theta_neg (A β : RatCharSpace n) : T e θ (-A) (-β) = T e θ A β := by
  rw [T, T, ← neg_add, h.even, rat_symp_eq_bilin, rat_symp_eq_bilin]
  simp

theorem twisted_theta_zero (β : RatCharSpace n) : T e θ 0 β = θ β := by
  rw [T, rat_symp_eq_bilin, map_zero, constantCoeff_eq_one h, zero_add, one_mul]

theorem twisted_theta_shift_lattice {β β' : RatCharSpace n} (hl : β - β' ∈ intLattice n) :
    ∃ u, u ≠ 0 ∧ ∀ A, T e θ A β = u * T e θ A β' := by
  obtain ⟨l, rfl⟩ : ∃ l, β = β' + l := ⟨β - β', by abel⟩
  rw [add_sub_cancel_left] at hl
  refine ⟨e (l.1 ⬝ᵥ l.2 + hyPolar β' l), ne_zero3 h _, fun A => ?_⟩
  rw [T, T, ← add_assoc, h.remaining_condition _ l hl, ← mul_assoc, ← mul_assoc, ← h.add, ← h.add]
  simp only [rat_symp_eq_bilin, map_add, LinearMap.add_apply, rat_symp_bilin_skew l A]
  congr 2
  ring

theorem exists_complex_compatible_form (hr : r ≠ 0) (h₀ : (r : k) ≠ 0) {J : Type} [Fintype J] (hIndexJ : Fintype.card J = 2 * r)
    (β : J → RatCharSpace n) (h₁ : ∀ j, r ^ 2 • β j ∈ intLattice n) (h₂ : r • ∑ j, β j ∈ intLattice n) :
    ∃ (κ : LayeredIndex n r → k) (ι : LayeredIndex n r → J → LayeredIndex n (r ^ 2)), ∀ (A : J → RatCharSpace n) (B : RatCharSpace n),
      ∑ j, A j = r • B → ∏ j, T e θ (A j) (β j) = ∑ b, κ b * ∏ j, T e θ (A j - B) (hpq2 (ι b j)) := by
  have hrZeroCond : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hr
  obtain ⟨c, hc⟩ := h.exists_torsion_shift_prod_norm_le
  obtain ⟨δ, hδ⟩ : ∃ δ, ∑ j, β j = r • δ := ⟨(r : ℚ)⁻¹ • ∑ j, β j, by
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ hrZeroCond]⟩
  have : ∀ (b : LayeredIndex n r) j, ∃ i : LayeredIndex n (r ^ 2), ∃ u, ∀ A,
      T e θ A (β j - δ + hpq2 b) = u * T e θ A (hpq2 i) := fun b j => by
    obtain ⟨z, hz⟩ := mem_int_lattice_iff.1 (show r ^ 2 • (β j - δ + hpq2 b) ∈ intLattice n by
      rw [smul_add, smul_sub]
      exact add_mem (sub_mem (h₁ j) (by rwa [sq, mul_smul, ← hδ])) (sq_smul_mem_int_lattice (nsmul_torsion_rep_mem hr b)))
    obtain ⟨i, h1, -⟩ := exists_torsion_rep_mod (pow_ne_zero 2 hr) hz
    obtain ⟨u, -, hu⟩ := twisted_theta_shift_lattice h h1
    exact ⟨i, u, hu⟩
  choose ι u hu using this
  refine ⟨fun b => ((r : k) ^ Fintype.card n)⁻¹ * e (c b - hyPolar (hpq2 b) (r • δ)) * ∏ j, u b j, ι,
    fun A B hA => ?_⟩
  let q := (Fintype.equivFinOfCardEq hIndexJ).symm
  have s1 : ∀ (A : J → RatCharSpace n) B, ∑ j, A j = r • B → ∑ j, (A j - B) = -(r • B) := fun A B h => by
    rw [Finset.sum_sub_distrib, h, Finset.sum_const, Finset.card_univ, hIndexJ]
    module
  have s2 : ∑ j, (A j - B + (β j - δ)) = -(r • (B + δ)) := by
    rw [Finset.sum_add_distrib, s1 A B hA, s1 β δ hδ]
    module
  have e1 := hc fun i => A (q i) - B + (β (q i) - δ)
  rw [q.sum_comp fun j => A j - B + (β j - δ), s2] at e1
  rw [q.prod_comp fun j => θ (A j - B + (β j - δ) - (r : ℚ)⁻¹ • -(r • (B + δ)))] at e1
  simp only [fun b => q.prod_comp fun j => θ (A j - B + (β j - δ) + hpq2 (m := r) b)] at e1
  have e2 : ∀ j, A j - B + (β j - δ) - (r : ℚ)⁻¹ • -(r • (B + δ)) = A j + β j := fun j => by
    rw [smul_neg, ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ hrZeroCond]
    abel
  simp only [e2] at e1
  simp only [T, Finset.prod_mul_distrib, prod_char_eq_char_sum h]
  rw [← (inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ h₀)).2 e1.symm, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have e3 := Finset.prod_congr (rfl : (Finset.univ : Finset J) = _) fun j _ => hu b j (A j - B)
  simp only [T, Finset.prod_mul_distrib, prod_char_eq_char_sum h, ← add_assoc] at e3
  simp only [← add_assoc, add_sub_assoc'] at e3 ⊢
  rw [mul_assoc _ (∏ j, u b j), ← e3]
  have hEstimate12 : ∑ j, hyPolar (β j) (A j) + (c b + hyPolar (hpq2 b) (-(r • (B + δ)))) =
      c b - hyPolar (hpq2 b) (r • δ) + ∑ j, hyPolar (β j - δ + hpq2 b) (A j - B) := by
    simp only [rat_symp_eq_bilin, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← map_sum, ← LinearMap.sum_apply, hA, hδ,
      map_neg, map_nsmul, LinearMap.smul_apply, Finset.sum_const, Finset.card_univ, hIndexJ]
    simp only [nsmul_eq_mul]
    push_cast
    ring
  rw [mul_left_comm, ← mul_assoc (e _), ← h.add, hEstimate12, h.add]
  ring

end TwistedTheta

open TwistedTheta
variable {k : Type} [Field k] {r : ℕ} {e : ℚ → k} {θ : RatCharSpace (Fin 2) → k}
end Torsion5
