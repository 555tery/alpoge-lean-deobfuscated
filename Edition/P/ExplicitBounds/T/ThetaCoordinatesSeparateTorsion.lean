/- Reading edition
Uses theta translation laws, symplectic lattice duality and primitive roots to show that
proportional level-four coordinates identify torsion classes of order invertible in the
field.
-/

import P.ExplicitBounds.T.ThetaCoordinatesAndPeriodParametrization
import P.ExplicitBounds.T.ThetaConeRelationsAndCompactness
import P.ExplicitBounds.U.UltrametricThetaMaximaAndTorsion
import P.ExplicitBounds.S.SymplecticLatticesAndThetaActions

section

section
open ArithBounds.ThetaUniformization
namespace ArithBounds.CoordinateBoundParameters

open Matrix MvPolynomial
variable {g : ℕ} {k : Type} [Field k] {r : ℕ} {e : ℚ → k} {θ : RationalCoordinatePair (Fin g) → k}

theorem theta_coords_add_lattice (h : RationalThetaLaws r e θ) {m : ℕ} (m0 : m ≠ 0)
    (a : RationalCoordinatePair (Fin g)) {l} (hl : l ∈ integerLattice2 (Fin g)) :
    rationalThetaCoordinates m e θ (a + l) = e (m ^ 2 * (l.1 ⬝ᵥ l.2 + rationalSymplecticPairing a l)) • rationalThetaCoordinates m e θ
      a := by
  funext b
  obtain ⟨z, hz⟩ : ∃ z : ℤ, m * rationalSymplecticForm _ (boundedToRationalPair b) l = z := by
    obtain ⟨w, rfl⟩ := mem_lattice_iff_integer_image.1 hl
    rw [← nsmul_eq_mul, ← LinearMap.smul_apply, ← map_nsmul, nsmul_bounded_to_rational_pair m0]
    exact ⟨(fun i => (b.1 i : ℤ)) ⬝ᵥ w.2 - (fun i => (b.2 i : ℤ)) ⬝ᵥ w.1, by
      simp [← rational_pairing_eq_form, rationalSymplecticPairing, integerToRationalPair, dotProduct]⟩
  rw [Pi.smul_apply, rationalThetaCoordinates, rationalThetaCoordinates, smul_add, add_right_comm,
    h.hPeriodic18 _ _ (nsmul_mem hl m), smul_eq_mul,
    ← mul_assoc, ← mul_assoc, ← h.add, ← h.add, ← mul_one (e (m ^ 2 * _ + _)),
      ← character_two_mul_int2 h z, ← h.add,
    ← hz]
  congr 2
  simp only [rational_pairing_eq_form, map_add, map_nsmul, LinearMap.add_apply,
    LinearMap.smul_apply, Prod.smul_fst,
    Prod.smul_snd, smul_dotProduct, dotProduct_smul]
  simp only [nsmul_eq_mul]
  ring

private theorem add_sub_product_of_proportional {T I : Type} [AddCommGroup T] {x : T → I →
    k} (h : HasAdditionLaw r x)
    {a a' : T} {c : k} (e : x a = c • x a') (b : T) (i j : I) :
    x (a + b) i * x (a - b) j = c ^ 2 * (x (a' + b) i * x (a' - b) j) := by
  obtain ⟨l, hl⟩ := Function.ne_iff.1 (h.ne b)
  obtain ⟨P, h1, h2⟩ := h.law i j fun _ => l
  have := h2 a b
  rw [e, eval_bihomogeneous_smul_left h1, h2, ← mul_assoc] at this
  exact (mul_right_cancel₀ (Finset.prod_ne_zero_iff.2 fun _ _ => hl) this).symm

abbrev rationalIntegers : AddSubgroup ℚ := AddSubgroup.zmultiples 1

private theorem mem_rational_integers_iff {t : ℚ} : t ∈ rationalIntegers ↔ ∃ z : ℤ, (z : ℚ) = t := by
  simp [AddSubgroup.mem_zmultiples_iff]

private theorem mem_lattice_iff_coords_integral {a : RationalCoordinatePair (Fin g)} :
    a ∈ integerLattice2 (Fin g) ↔ (∀ i, a.1 i ∈ rationalIntegers) ∧ ∀ i, a.2 i ∈ rationalIntegers := by
  simp only [integerLattice2, AddSubgroup.mem_prod, AddSubgroup.mem_pi, Set.mem_univ, forall_const]

private theorem dot_product_mem_rational_integers {u v : Fin g → ℚ} (hu : ∀ i,
    u i ∈ rationalIntegers) (hWitness : ∀ i,
    v i ∈ rationalIntegers) : u ⬝ᵥ v ∈ rationalIntegers :=
  sum_mem fun i _ => by
    obtain ⟨x, hx⟩ := mem_rational_integers_iff.1 (hu i)
    obtain ⟨y, hy⟩ := mem_rational_integers_iff.1 (hWitness i)
    exact mem_rational_integers_iff.2 ⟨x * y, by rw [Int.cast_mul, hx, hy]⟩

private theorem symplectic_pair_integral {a b : RationalCoordinatePair (Fin g)} (ha : a ∈ integerLattice2
    (Fin g))
    (hb : b ∈ integerLattice2 (Fin g)) : rationalSymplecticPairing a b ∈ rationalIntegers :=
  sub_mem (dot_product_mem_rational_integers (mem_lattice_iff_coords_integral.1 ha).1
    (mem_lattice_iff_coords_integral.1 hb).2) (dot_product_mem_rational_integers
    (mem_lattice_iff_coords_integral.1 ha).2 (mem_lattice_iff_coords_integral.1 hb).1)

private theorem mem_lattice_of_integral_pairings2 {a : RationalCoordinatePair (Fin g)} (h : ∀ w ∈ integerLattice2
    (Fin g), rationalSymplecticPairing w a ∈ rationalIntegers) : a ∈ integerLattice2 (Fin g) := by
  have s : ∀ i j : Fin g, (Pi.single i 1 : Fin g → ℚ) j ∈ rationalIntegers := fun i j => by
    rw [Pi.single_apply]
    split_ifs
    exacts [AddSubgroup.mem_zmultiples 1, zero_mem _]
  refine mem_lattice_iff_coords_integral.2 ⟨fun i => ?_, fun i => ?_⟩
  · simpa [rationalSymplecticPairing] using h (0, Pi.single i 1) (mem_lattice_iff_coords_integral.2 ⟨fun _ =>
      zero_mem _, s i⟩)
  · simpa [rationalSymplecticPairing] using h (Pi.single i 1, 0) (mem_lattice_iff_coords_integral.2 ⟨s i, fun _ =>
      zero_mem _⟩)

private theorem symplectic_smul_left2 (t : ℚ) (a b : RationalCoordinatePair (Fin g)) :
    rationalSymplecticPairing (t • a) b = t * rationalSymplecticPairing a b := by
  simp [rationalSymplecticPairing, mul_sub]

private theorem symplectic_smul_right2 (t : ℚ) (a b : RationalCoordinatePair (Fin g)) :
    rationalSymplecticPairing a (t • b) = t * rationalSymplecticPairing a b := by
  simp [rationalSymplecticPairing, mul_sub]

private theorem symplectic_add_left2 (a a' b : RationalCoordinatePair (Fin g)) :
    rationalSymplecticPairing (a + a') b = rationalSymplecticPairing a b + rationalSymplecticPairing a' b := by
  simp only [rationalSymplecticPairing, Prod.fst_add, Prod.snd_add, add_dotProduct]
  ring

private theorem symplectic_skew2 (a b : RationalCoordinatePair (Fin g)) :
    rationalSymplecticPairing a b = -rationalSymplecticPairing b a := by
  simp only [rationalSymplecticPairing, dotProduct_comm a.1, dotProduct_comm a.2]
  ring

private theorem symplectic_zero_left (b : RationalCoordinatePair (Fin g)) : rationalSymplecticPairing 0 b = 0 := by
  simp [rationalSymplecticPairing]

private theorem exists_bounded_torsion_rep {M : ℕ} (hM : M ≠ 0) {u : RationalCoordinatePair (Fin g)}
    (hu : M • u ∈ integerLattice2 (Fin g)) :
    ∃ b : BoundedCoordinatePair (Fin g) M, u - boundedToRationalPair b ∈ integerLattice2 (Fin g) := by
  have key : ∀ t : ℚ, M • t ∈ rationalIntegers → ∃ j : Fin M, t - (j : ℚ) / M ∈ rationalIntegers :=
    fun t ht => by
    obtain ⟨z, hz⟩ := mem_rational_integers_iff.1 ht
    have M0 : (0 : ℤ) < M := by exact_mod_cast Nat.pos_of_ne_zero hM
    have h1 := Int.emod_nonneg z M0.ne'
    have h2 := Int.emod_lt_of_pos z M0
    refine ⟨⟨(z % M).toNat, by omega⟩, mem_rational_integers_iff.2 ⟨z / M, ?_⟩⟩
    have h3 : (((z % M).toNat : ℕ) : ℚ) = ((z % M : ℤ) : ℚ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg h1]
    have h4 : ((M * (z / M) + z % M : ℤ) : ℚ) = z := by rw [Int.mul_ediv_add_emod]
    have h5 : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hM
    rw [nsmul_eq_mul] at hz
    push_cast at h4
    simp only [h3]
    field_simp
    linear_combination h4 + hz
  choose b₁ h₁ using fun i => key (u.1 i) ((mem_lattice_iff_coords_integral.1 hu).1 i)
  choose b₂ h₂ using fun i => key (u.2 i) ((mem_lattice_iff_coords_integral.1 hu).2 i)
  exact ⟨(b₁, b₂), mem_lattice_iff_coords_integral.2 ⟨h₁, h₂⟩⟩

section
variable (h : RationalThetaLaws r e θ)
include h

private theorem character_zero3 : e 0 = 1 := by
  have := h.add 1 0
  rw [add_zero, h.one] at this
  linear_combination this

private theorem character_mul_neg (t : ℚ) : e t * e (-t) = 1 := by
  rw [← h.add, add_neg_cancel, character_zero3 h]

private theorem character_ne_zero2 (t : ℚ) : e t ≠ 0 :=
  left_ne_zero_of_mul_eq_one (character_mul_neg h t)

private theorem character_nat_mul2 (n : ℕ) (t : ℚ) : e (n * t) = e t ^ n := by
  induction n with
  | zero => simp [character_zero3 h]
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, h.add, ih, pow_succ]

private theorem character_int_mul_eq_one_iff (z : ℤ) (t : ℚ) :
    e (z * t) = 1 ↔ e t ^ z.natAbs = 1 := by
  rw [← character_nat_mul2 h]
  rcases Int.natAbs_eq z with c | c
  · rw [← Int.cast_natCast, ← c]
  · have := character_mul_neg h (z.natAbs * t)
    rw [← neg_mul, ← Int.cast_natCast, ← Int.cast_neg, ← c, Int.cast_natCast] at this
    exact ⟨fun a => by rwa [a, mul_one] at this, fun a => by rwa [a, one_mul] at this⟩

private theorem character_twice_integral {t : ℚ} (ht : t ∈ rationalIntegers) : e (2 * t) = 1 := by
  obtain ⟨z, rfl⟩ := mem_rational_integers_iff.1 ht
  have : e 2 = 1 := by rw [← one_add_one_eq_two, h.add, h.one]; ring
  rw [mul_comm, character_int_mul_eq_one_iff h, this, one_pow]

private theorem integral_of_character_twice_eq_one (he : hasPrimitiveCharacterValues e) {m : ℕ}
    (hm : (m : k) ≠ 0) {t : ℚ} (ht : m * t ∈ rationalIntegers)
    (h₁ : e (2 * t) = 1) : t ∈ rationalIntegers := by
  obtain ⟨z, hz⟩ := mem_rational_integers_iff.1 ht
  have m0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by rintro rfl; exact hm Nat.cast_zero)
  rw [show 2 * t = z * (2 / m) by
    rw [hz]; field_simp, character_int_mul_eq_one_iff h] at h₁
  obtain ⟨y, rfl⟩ := Int.natCast_dvd.2 ((he m hm).dvd_of_pow_eq_one _ h₁)
  exact mem_rational_integers_iff.2 ⟨y, mul_left_cancel₀ m0 (by exact_mod_cast hz)⟩

private theorem mem_lattice_of_level_r_proportional (h₀ : (r : k) ≠ 0)
    (hs : hasNonvanishingTorsionShift r θ) (he : hasPrimitiveCharacterValues e) {a : RationalCoordinatePair (Fin g)}
    (ha : r • a ∈ integerLattice2 (Fin g)) {c : k}
      (hc : rationalThetaCoordinates (r ^ 2) e θ a = c • rationalThetaCoordinates (r ^ 2) e θ 0) :
    a ∈ integerLattice2 (Fin g) := by
  have hrNe : r ≠ 0 := by rintro rfl; exact h₀ Nat.cast_zero
  have r1 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hrNe
  have hl : r ^ 2 • a ∈ integerLattice2 (Fin g) := by rw [_root_.sq, mul_smul]; exact nsmul_mem ha r
  have key : ∀ u, r ^ 2 • u ∈ integerLattice2 (Fin g) →
      e ((r ^ 2 • a).1 ⬝ᵥ (r ^ 2 • a).2) * e (2 * rationalSymplecticPairing u (r ^ 2 • a)) = c := fun u hu => by
    obtain ⟨β, b1, b2⟩ := hs u
    obtain ⟨b, hb⟩ := exists_bounded_torsion_rep (pow_ne_zero 2 hrNe) (u := u + β) (by
      rw [smul_add]
      exact add_mem hu (by rw [_root_.sq, mul_smul]; exact nsmul_mem b1 r))
    have p1 := h.hPeriodic18 (boundedToRationalPair b) _ hb
    rw [add_sub_cancel] at p1
    have p2 : θ (boundedToRationalPair b) ≠ 0 := right_ne_zero_of_mul (p1 ▸ b2)
    have hStep16 := congrFun hc b
    simp only [rationalThetaCoordinates, Pi.smul_apply, smul_zero, zero_add, smul_eq_mul] at hStep16
    rw [add_comm, h.hPeriodic18 _ _ hl, symplectic_skew2 _ 0, symplectic_zero_left, neg_zero,
      character_zero3 h, one_mul, ← mul_assoc,
      mul_left_inj' p2] at hStep16
    have hSucc : rationalSymplecticPairing β (r ^ 2 • a) ∈ rationalIntegers := by
      have := symplectic_pair_integral b1 ha
      rw [← Nat.cast_smul_eq_nsmul ℚ r β, symplectic_smul_left2, ← symplectic_smul_right2,
        Nat.cast_smul_eq_nsmul,
        ← mul_smul, ← _root_.sq] at this
      exact this
    have hAux12 := character_twice_integral h (sub_mem (symplectic_pair_integral hb hl) hSucc)
    have hScaledG : rationalSymplecticPairing u (r ^ 2 • a) = rationalSymplecticPairing (boundedToRationalPair b) (r ^ 2 • a) +
        (rationalSymplecticPairing (u + β - boundedToRationalPair b) (r ^ 2 • a) - rationalSymplecticPairing β
          (r ^ 2 • a)) := by
      rw [← add_sub_assoc, ← symplectic_add_left2, add_sub_cancel, symplectic_add_left2,
        add_sub_cancel_right]
    rw [hScaledG, mul_add, h.add, hAux12, mul_one, ← hStep16, h.add, two_mul, h.add]
    ring
  have hK6 := key 0 (by simp)
  rw [symplectic_zero_left, mul_zero, character_zero3 h, mul_one] at hK6
  refine mem_lattice_of_integral_pairings2 fun w hw =>
    integral_of_character_twice_eq_one h he h₀ ?_ ?_
  · rw [← symplectic_smul_right2, Nat.cast_smul_eq_nsmul]
    exact symplectic_pair_integral hw ha
  · have := key (((r : ℚ) ^ 2)⁻¹ • w) (by
      rwa [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, Nat.cast_pow, mul_inv_cancel₀ (pow_ne_zero 2 r1),
        one_smul])
    rw [← hK6, mul_eq_left₀ (character_ne_zero2 h _), symplectic_smul_left2,
      ← Nat.cast_smul_eq_nsmul ℚ, symplectic_smul_right2, Nat.cast_pow,
      inv_mul_cancel_left₀ (pow_ne_zero 2 r1)] at this
    exact this

end

theorem translate_proportional {T I : Type} [AddCommGroup T] {x : T → I →
    k} (h : HasAdditionLaw r x)
    {a a' : T} {c : k} (e : x a = c • x a') (b : T) : ∃ d : k, x (a + b) = d • x (a' + b) := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (h.ne (a - b))
  refine ⟨c ^ 2 * x (a' - b) j / x (a - b) j, funext fun i => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hj, add_sub_product_of_proportional h e]
  ring

theorem mem_lattice_of_torsion_proportional (h : RationalThetaLaws r e θ) (hr : r.Prime)
    (h₀ : (r : k) ≠ 0) (hs : hasNonvanishingTorsionShift r θ) (he : hasPrimitiveCharacterValues e)
    {a : RationalCoordinatePair (Fin g)} {m : ℕ} (hm : (m : k) ≠ 0) (ha : m • a ∈ integerLattice2 (Fin g))
      {c : k}
    (hc : rationalThetaCoordinates (r ^ 2) e θ a = c • rationalThetaCoordinates (r ^ 2) e θ 0) :
      a ∈ integerLattice2 (Fin g) := by
  have L := theta_coordinates_addition_law h hr.two_le h₀ hs
  have hPeriodic18 := fun a l hl => theta_coords_add_lattice h (pow_ne_zero 2 hr.ne_zero) a (l := l) hl
  have st := fun a ha c hc => mem_lattice_of_level_r_proportional h h₀ hs he
    (a := a) ha (c := c) hc
  generalize rationalThetaCoordinates (r ^ 2) e θ = x at L hPeriodic18 st hc
  have m0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by rintro rfl; exact hm Nat.cast_zero)
  have inj : ∀ y, ∀ s s' : k, s • x y = s' • x y → s = s' := fun y s s' e =>
    smul_left_injective k (L.ne y) e
  choose C hC using fun y => translate_proportional L hc y
  simp only [zero_add] at hC
  have C0 : ∀ y, C y ≠ 0 := fun y e => L.ne _ (by rw [hC y, e, zero_smul])
  have q : ∀ y z, C (y + z) * C (y - z) = C y ^ 2 := fun y z => by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (L.ne (y + z))
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (L.ne (y - z))
    have := add_sub_product_of_proportional L (hC y) z i j
    rw [add_assoc, add_sub_assoc, hC, hC] at this
    refine mul_right_cancel₀ (mul_ne_zero hi hj) (Eq.trans ?_ this)
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have ad : ∀ y z, C (y + z) * C 0 = C y * C z := fun y z => by
    have e1 : (1 / 2 : ℚ) • (y + z) + (1 / 2 : ℚ) • (y + z) = y + z := by
      rw [← add_smul, add_halves, one_smul]
    generalize (1 / 2 : ℚ) • (y + z) = w at e1
    have hEval65 := q w w
    have hApplied8 := q w (y - w)
    rw [e1, sub_self] at hEval65
    rw [add_sub_cancel, show w - (y - w) = z by rw [sub_sub_eq_add_sub, e1, add_sub_cancel_left]]
      at hApplied8
    rw [hEval65, hApplied8]
  have z0 := C0 0
  have it : ∀ n : ℕ, ∃ K : k, ∀ y, x (y + n • a) = (K * (C y / C 0) ^ n) • x y := fun n => by
    induction n with
    | zero => exact ⟨1, fun y => by simp⟩
    | succ n ih =>
      obtain ⟨K, hK⟩ := ih
      refine ⟨K * C (n • a), fun y => ?_⟩
      rw [succ_nsmul, ← add_assoc, add_comm _ a, hC, hK, smul_smul, eq_div_of_mul_eq z0 (ad y _)]
      congr 1
      ring
  have hCPow : ∀ y, ∀ n : ℕ, C (n • y) / C 0 = (C y / C 0) ^ n := fun y n => by
    induction n with
    | zero => simp [z0]
    | succ n ih =>
      rw [succ_nsmul, eq_div_of_mul_eq z0 (ad _ y), pow_succ, ← ih]
      ring
  obtain ⟨K, hK⟩ := it m
  have K1 := inj 0 _ _ ((hK 0).symm.trans (hPeriodic18 0 _ ha))
  rw [div_self z0, one_pow, mul_one, symplectic_zero_left, add_zero] at K1
  have four : r ^ 4 • a ∈ integerLattice2 (Fin g) :=
    mem_lattice_of_integral_pairings2 fun l hl => integral_of_character_twice_eq_one h he hm (by
    rw [← symplectic_smul_right2, Nat.cast_smul_eq_nsmul, smul_comm]
    exact symplectic_pair_integral hl (nsmul_mem ha _)) (by
    have hEval65 := inj _ _ _ ((hK ((m : ℚ)⁻¹ • l)).symm.trans (hPeriodic18 _ _ ha))
    rw [K1, mul_add, h.add, mul_right_inj' (character_ne_zero2 h _), ← hCPow,
      ← Nat.cast_smul_eq_nsmul ℚ,
      smul_inv_smul₀ m0, symplectic_smul_left2, ← Nat.cast_smul_eq_nsmul ℚ,
        symplectic_smul_right2, inv_mul_cancel_left₀ m0,
      div_eq_iff z0] at hEval65
    have hApplied8 := hPeriodic18 a l hl
    have hZeroCase := hPeriodic18 0 l hl
    have hC0 := hC 0
    rw [add_zero] at hC0
    rw [zero_add, symplectic_zero_left, add_zero] at hZeroCase
    rw [hC, hZeroCase, hC0, smul_smul, smul_smul, hEval65, mul_add, h.add, symplectic_skew2 a] at hApplied8
    have hMulLe18 : e ((r ^ 2 : ℕ) ^ 2 * rationalSymplecticPairing l a) = e ((r ^ 2 : ℕ) ^ 2 * -rationalSymplecticPairing l a) :=
      mul_left_cancel₀ (mul_ne_zero z0 (character_ne_zero2 h ((r ^ 2 : ℕ) ^ 2 * l.1 ⬝ᵥ l.2)))
        (by linear_combination inj 0 _ _ hApplied8)
    have hLeMulL := character_mul_neg h ((r ^ 2 : ℕ) ^ 2 * rationalSymplecticPairing l a)
    rw [← mul_neg, ← hMulLe18, ← h.add] at hLeMulL
    rw [← hLeMulL, ← Nat.cast_smul_eq_nsmul ℚ, symplectic_smul_right2]
    congr 1
    push_cast
    ring)
  have down : ∀ j, r ^ j • a ∈ integerLattice2 (Fin g) → a ∈ integerLattice2 (Fin g) := fun j => by
    induction j with
    | zero => simp
    | succ j ih =>
      intro e
      obtain ⟨K, hK⟩ := it (r ^ j)
      exact ih (st _ (by rwa [pow_succ', mul_smul] at e) _ (by simpa using hK 0))
  exact down 4 four

end ArithBounds.CoordinateBoundParameters

end

section
open ArithBounds.AbelianVariety2 ArithBounds.Embedding6
namespace ArithBounds.CoordinateBoundParameters

open CategoryTheory AlgebraicGeometry Matrix Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : AlgebraicIntermediateField} {e : RationalAlgebraicClosure →+* ℂ} {B : AbelianVariety4 M}
    {w : B.X ⟶ B.X}
  {j : RealCoordinatePair (Fin g) →+ Points2 B (e.comp (algebraMap M RationalAlgebraicClosure))} {σ : RingAut ℂ}

theorem torsion_theta_separates_zero {k : Type} [Field k] {r : ℕ} {E : ℚ →
    k} {θ : RationalCoordinatePair (Fin g) → k} (h : RationalThetaLaws r E θ)
    (hr : r.Prime) (h₀ : (r : k) ≠ 0) (hs : hasNonvanishingTorsionShift r θ) (he : hasPrimitiveCharacterValues E)
      {a : RationalCoordinatePair (Fin g)} {m : ℕ}
    (hm : (m : k) ≠ 0) (ha : m • a ∈ integerLattice2 _) {c : k}
    (hc : rationalThetaCoordinates (r ^ 2) E θ a = c • rationalThetaCoordinates (r ^ 2) E θ 0) : a ∈ integerLattice2 _ :=
  mem_lattice_of_torsion_proportional h hr h₀ hs he hm ha hc

end ArithBounds.CoordinateBoundParameters

end

end

section

section
open ArithBounds.Embedding6
open Matrix Module

noncomputable section
namespace ArithBounds.CoordinateBoundParameters.oddChar

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {E : ℚ → k} {θ : RationalCoordinatePair n →
    k}

theorem theta_four_add_lattice (h : RationalThetaLaws 2 E θ) (a : RationalCoordinatePair n) {l}
    (hl : l ∈ integerLattice2 n) :
    rationalThetaCoordinates 4 E θ (a + l) = E (4 ^ 2 * (l.1 ⬝ᵥ l.2 + rationalSymplecticPairing a l)) • rationalThetaCoordinates 4 E θ
      a := by
  funext b
  obtain ⟨z, hz⟩ : ∃ z : ℤ, (4 : ℕ) * rationalSymplecticForm _ (boundedToRationalPair b) l = z := by
    obtain ⟨w, rfl⟩ := mem_lattice_iff_integer_image.1 hl
    rw [← nsmul_eq_mul, ← LinearMap.smul_apply, ← map_nsmul,
      nsmul_bounded_to_rational_pair four_ne_zero]
    exact ⟨(fun i => (b.1 i : ℤ)) ⬝ᵥ w.2 - (fun i => (b.2 i : ℤ)) ⬝ᵥ w.1, by
      simp [← rational_pairing_eq_form, rationalSymplecticPairing, integerToRationalPair, dotProduct]⟩
  rw [Pi.smul_apply, rationalThetaCoordinates, rationalThetaCoordinates, smul_add, add_right_comm,
    h.hPeriodic18 _ _ (nsmul_mem hl 4), smul_eq_mul,
    ← mul_assoc, ← mul_assoc, ← h.add, ← h.add, ← mul_one (E (4 ^ 2 * _ + _)),
      ← character_two_mul_int2 h z, ← h.add,
    ← hz]
  congr 2
  simp only [rational_pairing_eq_form, map_add, map_nsmul, LinearMap.add_apply,
    LinearMap.smul_apply, Prod.smul_fst,
    Prod.smul_snd, smul_dotProduct, dotProduct_smul]
  simp only [nsmul_eq_mul]
  push_cast
  ring

theorem exists_nsmul_mem_lattice2 (a : RationalCoordinatePair n) :
    ∃ N : ℕ, N ≠ 0 ∧ N • a ∈ integerLattice2 n := by
  have : ∀ (N : ℕ) (x : ℚ), x.den ∣ N → ∃ z : ℤ, N * x = z := by
    rintro _ x ⟨c, rfl⟩
    exact ⟨c * x.num, by push_cast; rw [mul_comm (x.den : ℚ), mul_assoc, Rat.den_mul_eq_num]⟩
  refine ⟨(∏ i, (a.1 i).den) * ∏ i, (a.2 i).den, mul_ne_zero (Finset.prod_ne_zero_iff.2 fun _ _ =>
    Rat.den_nz _) (Finset.prod_ne_zero_iff.2 fun _ _ => Rat.den_nz _),
      mem_lattice_iff_integral_coords.2 ⟨fun i => ?_,
      fun i => ?_⟩⟩
  · rw [← Nat.cast_smul_eq_nsmul ℚ]
    exact this _ _ ((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_right _)
  · rw [← Nat.cast_smul_eq_nsmul ℚ]
    exact this _ _ ((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_left _)

end ArithBounds.CoordinateBoundParameters.oddChar

namespace ArithBounds.CoordinateBoundParameters.oddChar

variable {e : RationalAlgebraicClosure →+* ℂ} {ε : ℚ → RationalAlgebraicClosure}

theorem galois_theta_four_proportional {n : Type} [Fintype n] [DecidableEq n]
    {L : AlgebraicIntermediateField} [NumberField L] (Y : AlgebraicThetaModel L e ε n) {τ : absoluteFixingGroup L}
    (f : FixesTorsion2 Y.Φ τ (2 * 4 ^ 2)) {a a' : RationalCoordinatePair n} (u : Y.Φ τ a = a') :
    ∃ c : RationalAlgebraicClosure, ∀ b, τ.1 (rationalThetaCoordinates 4 ε Y.θ a b) = c * rationalThetaCoordinates 4 ε Y.θ a' b := by
  have h := Y.thetaData2.hThetaRel2 2 le_rfl
  obtain ⟨m, m₀, hm⟩ := exists_nsmul_mem_lattice2 a
  obtain ⟨U, u₁, secondVolume, u₃⟩ := exists_theta_lift_fixing_divisors Y.thetaData2 τ (N := 2 * 4 ^ 2 * m) (by
    positivity)
  have ha : (2 * 4 ^ 2 * m) • a ∈ integerLattice2 n :=
    smul_mem_lattice_of_dvd (dvd_mul_left _ _) hm
  have w := theta_four_add_lattice h a' (QuotientAddGroup.eq_iff_sub_mem.1
    ((secondVolume a ha).symm.trans u))
  rw [add_sub_cancel] at w
  refine ⟨_, fun b => Eq.trans ?_ (congrFun w b)⟩
  have hb := nsmul_bounded_pair_mem_lattice four_ne_zero b
  obtain ⟨y, y₁, y₂, y₃⟩ := exists_lattice_shift_trivial_phase2 h four_ne_zero (u₃ _ (dvd_mul_right _ _) f) hb
  replace hb : (2 * 4 ^ 2 * m) • boundedToRationalPair b ∈ integerLattice2 n :=
    smul_mem_lattice_of_dvd ⟨8 * m, by ring⟩ hb
  replace ha : (2 * 4 ^ 2 * m) • 4 • a ∈ integerLattice2 n :=
    smul_comm 4 (2 * 4 ^ 2 * m) a ▸ nsmul_mem ha 4
  rw [rationalThetaCoordinates, rationalThetaCoordinates, map_mul, (u₁.2 _ hb).2 _ ha, (u₁.2 _ (by
    rw [smul_add]; exact add_mem ha hb)).1, map_add, map_nsmul,
    y₂, ← add_assoc, h.hPeriodic18 _ _ y₁, ← mul_assoc, ← h.add,
      ← mul_one (ε (rationalSymplecticPairing (boundedToRationalPair b) _)), ← y₃, ← h.add]
  congr 2
  simp only [rational_pairing_eq_form, map_add, LinearMap.add_apply]
  linear_combination rational_symplectic_form_swap y (4 • U a)

end ArithBounds.CoordinateBoundParameters.oddChar

end

end

section
open ArithBounds.ThetaUniformization
open Matrix Polynomial
noncomputable section
namespace ArithBounds.CoordinateBoundParameters.oddChar

variable {g q N : ℕ} {k : Type} [Field k] {E : ℚ → k} {θ : RationalCoordinatePair (Fin g) → k}
  {φ : AddMonoid.End (RationalCoordinatePair (Fin g) ⧸ integerLattice2 (Fin g))} (h : QuarticThetaLaws E θ)
    (t : (2 : k) ≠ 0) (s : hasNonvanishingTorsionShift 2 θ) (r : hasPrimitiveCharacterValues E)
include h t s r

theorem torsion_eq_of_theta_four_proportional (z : (N : k) ≠ 0) {b b' : RationalCoordinatePair (Fin g)}
    (o : N • ((b : RationalCoordinatePair (Fin g) ⧸ integerLattice2 (Fin g)) - b') = 0) {c : k}
    (e : rationalThetaCoordinates 4 E θ b = c • rationalThetaCoordinates 4 E θ b') :
      (b : RationalCoordinatePair (Fin g) ⧸ integerLattice2 (Fin g)) = b' := by
  obtain ⟨d, e⟩ :=
    translate_proportional (theta_coordinates_addition_law h.hThetaRel2 le_rfl t s) e (-b')
  rw [add_neg_cancel, ← sub_eq_add_neg] at e
  exact QuotientAddGroup.eq_iff_sub_mem.2 (torsion_theta_separates_zero h.hThetaRel2 Nat.prime_two t s
    r z
    ((QuotientAddGroup.eq_zero_iff _).1 o) e)

end ArithBounds.CoordinateBoundParameters.oddChar

end

end

end
