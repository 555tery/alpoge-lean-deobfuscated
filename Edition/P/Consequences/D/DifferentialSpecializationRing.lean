/- Reading edition
Constructs a specialization homomorphism on fractions whose denominators remain nonzero
and extends compatibility with derivations from the generators to the entire subring.
-/

module
public import P.Consequences.E.ExplicitLogCotangentHeightStatements

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.BoundedAlgebraicityStatement
open MvPolynomial ArithmeticCore.V.Vojta

variable {K K₀ ι : Type} [Field K] [Field K₀]

section Values
variable (z : ArithmeticCore.V.RationalPoint2 K K₀) {x y : K}

private lemma val_eq_of_mem (hx : x ∈ z.A) : z.val x = z.φ ⟨x, hx⟩ := by
  unfold ArithmeticCore.V.RationalPoint2.val
  rw [dif_pos hx]

private lemma val_add3 (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x + y) = z.val x + z.val y := by
  rw [val_eq_of_mem z (add_mem hx hy), val_eq_of_mem z hx, val_eq_of_mem z hy]
  exact map_add z.φ ⟨x, hx⟩ ⟨y, hy⟩

private lemma val_mul7 (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  rw [val_eq_of_mem z (mul_mem hx hy), val_eq_of_mem z hx, val_eq_of_mem z hy]
  exact map_mul z.φ ⟨x, hx⟩ ⟨y, hy⟩

private lemma val_neg2 (hx : x ∈ z.A) : z.val (-x) = -z.val x := by
  rw [val_eq_of_mem z (neg_mem hx), val_eq_of_mem z hx]
  exact map_neg z.φ ⟨x, hx⟩

private lemma val_zero2 : z.val 0 = 0 := by
  rw [val_eq_of_mem z (zero_mem z.A)]
  exact map_zero z.φ

private lemma val_one2 : z.val 1 = 1 := by
  rw [val_eq_of_mem z (one_mem z.A)]
  exact map_one z.φ

private lemma val_intCast2 (n : ℤ) : z.val (n : K) = n := by
  rw [val_eq_of_mem z (intCast_mem z.A n),
    show (⟨(n : K), intCast_mem z.A n⟩ : z.A) = (n : z.A) from Subtype.ext (by simp)]
  exact map_intCast z.φ n

private lemma val_inv5 (hx : x ∈ z.A) (hi : x⁻¹ ∈ z.A) (hWitness : z.val x ≠ 0) : z.val x⁻¹ = (z.val x)⁻¹ := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hWitness (val_zero2 z)
  refine eq_inv_of_mul_eq_one_right ?_
  rw [← val_mul7 z hx hi, mul_inv_cancel₀ hx0, val_one2 z]

end Values

section Compatible
variable [CharZero K] [CharZero K₀]

private def DerivationCompatible (z : ArithmeticCore.V.RationalPoint2 K K₀) (D : Derivation ℚ K K) (D₀ :
    Derivation ℚ K₀ K₀) (x : K) : Prop :=
  x ∈ z.A ∧ D x ∈ z.A ∧ z.val (D x) = D₀ (z.val x)

variable {z : ArithmeticCore.V.RationalPoint2 K K₀} {D : Derivation ℚ K K} {D₀ : Derivation ℚ K₀ K₀} {x y : K}

private lemma DerivationCompatible.add (hx : DerivationCompatible z D D₀ x) (hy : DerivationCompatible z D D₀ y) :
    DerivationCompatible z D D₀ (x + y) := by
  refine ⟨add_mem hx.1 hy.1, ?_, ?_⟩
  · rw [map_add]
    exact add_mem hx.2.1 hy.2.1
  · rw [map_add, val_add3 z hx.2.1 hy.2.1, val_add3 z hx.1 hy.1, map_add, hx.2.2, hy.2.2]

private lemma DerivationCompatible.mul (hx : DerivationCompatible z D D₀ x) (hy : DerivationCompatible z D D₀ y) :
    DerivationCompatible z D D₀ (x * y) := by
  refine ⟨mul_mem hx.1 hy.1, ?_, ?_⟩
  · rw [D.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx.1 hy.2.1) (mul_mem hy.1 hx.2.1)
  · rw [D.leibniz, smul_eq_mul, smul_eq_mul, val_add3 z (mul_mem hx.1 hy.2.1) (mul_mem hy.1 hx.2.1),
      val_mul7 z hx.1 hy.2.1, val_mul7 z hy.1 hx.2.1, val_mul7 z hx.1 hy.1, D₀.leibniz, smul_eq_mul, smul_eq_mul,
      hx.2.2, hy.2.2]

private lemma derivation_compatible_intCast (n : ℤ) : DerivationCompatible z D D₀ (n : K) := by
  refine ⟨intCast_mem z.A n, ?_, ?_⟩
  · rw [D.map_intCast]
    exact zero_mem z.A
  · rw [D.map_intCast, val_zero2 z, val_intCast2 z, D₀.map_intCast]

private lemma DerivationCompatible.inv2 (hx : DerivationCompatible z D D₀ x) (hi : x⁻¹ ∈ z.A) (hWitness : z.val x ≠ 0) :
    DerivationCompatible z D D₀ x⁻¹ := by
  have hD : D x⁻¹ = -(x⁻¹ * x⁻¹ * D x) := by rw [D.leibniz_inv, smul_eq_mul, sq, neg_mul]
  have hm : x⁻¹ * x⁻¹ * D x ∈ z.A := mul_mem (mul_mem hi hi) hx.2.1
  refine ⟨hi, ?_, ?_⟩
  · rw [hD]
    exact neg_mem hm
  · rw [hD, val_neg2 z hm, val_mul7 z (mul_mem hi hi) hx.2.1, val_mul7 z hi hi, val_inv5 z hx.1 hi hWitness, hx.2.2,
      D₀.leibniz_inv, smul_eq_mul, sq, neg_mul]

private lemma derivation_compatible_aeval (W : ι → K) (hW : ∀ i, DerivationCompatible z D D₀ (W i)) (p : MvPolynomial ι ℤ) :
    DerivationCompatible z D D₀ (aeval W p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C, algebraMap_int_eq, eq_intCast]
    exact derivation_compatible_intCast c
  | add p q hp hq =>
    rw [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    rw [map_mul, aeval_X]
    exact hp.mul (hW i)

end Compatible

section CurveEnergy
variable (W : ι → K) (w : ι → K₀) (h : Specialises2 W w)

include h in
private lemma aeval_ne_zero_of_specialisation_ne_zero {q : MvPolynomial ι ℤ} (hq : aeval w q ≠ 0) : aeval W q ≠ 0 :=
  fun h0 => hq (h q h0)

include h in
private lemma specialise_fraction_eq {p q p' q' : MvPolynomial ι ℤ} (hq : aeval w q ≠ 0)
    (hq' : aeval w q' ≠ 0) (he : aeval W p / aeval W q = aeval W p' / aeval W q') :
    aeval w p / aeval w q = aeval w p' / aeval w q' := by
  rw [div_eq_div_iff (aeval_ne_zero_of_specialisation_ne_zero W w h hq) (aeval_ne_zero_of_specialisation_ne_zero W w h hq')] at he
  rw [div_eq_div_iff hq hq']
  have h0 : aeval W (p * q' - p' * q) = 0 := by rw [map_sub, map_mul, map_mul, he, sub_self]
  have h1 := h _ h0
  rwa [map_sub, map_mul, map_mul, sub_eq_zero] at h1

private def specialisationSubring : Subring K where
  carrier := {x | ∃ p q : MvPolynomial ι ℤ, aeval w q ≠ 0 ∧ x = aeval W p / aeval W q}
  mul_mem' := by
    rintro _ _ ⟨p, q, hq, rfl⟩ ⟨p', q', hq', rfl⟩
    exact ⟨p * p', q * q', by rw [map_mul]; exact mul_ne_zero hq hq',
      by rw [map_mul, map_mul, div_mul_div_comm]⟩
  one_mem' := ⟨1, 1, by rw [map_one]; exact one_ne_zero, by rw [map_one, div_one]⟩
  add_mem' := by
    rintro _ _ ⟨p, q, hq, rfl⟩ ⟨p', q', hq', rfl⟩
    exact ⟨p * q' + q * p', q * q', by rw [map_mul]; exact mul_ne_zero hq hq',
      by rw [div_add_div _ _ (aeval_ne_zero_of_specialisation_ne_zero W w h hq)
          (aeval_ne_zero_of_specialisation_ne_zero W w h hq'), map_add, map_mul, map_mul,
        map_mul]⟩
  zero_mem' := ⟨0, 1, by rw [map_one]; exact one_ne_zero, by rw [map_zero, zero_div]⟩
  neg_mem' := by
    rintro _ ⟨p, q, hq, rfl⟩
    exact ⟨-p, q, hq, by rw [map_neg, neg_div]⟩

open Classical in
private def specialiseFraction (x : K) : K₀ :=
  if hx : ∃ p q : MvPolynomial ι ℤ, aeval w q ≠ 0 ∧ x = aeval W p / aeval W q then
    aeval w hx.choose / aeval w hx.choose_spec.choose else 0

include h in
private lemma specialise_fraction_apply {p q : MvPolynomial ι ℤ} (hq : aeval w q ≠ 0) :
    specialiseFraction W w (aeval W p / aeval W q) = aeval w p / aeval w q := by
  have hx : ∃ p' q' : MvPolynomial ι ℤ, aeval w q' ≠ 0 ∧ aeval W p / aeval W q = aeval W p' / aeval W q' :=
    ⟨p, q, hq, rfl⟩
  rw [specialiseFraction, dif_pos hx]
  exact specialise_fraction_eq W w h hx.choose_spec.choose_spec.1 hq hx.choose_spec.choose_spec.2.symm

private lemma aeval_mem_specialisation_subring (p : MvPolynomial ι ℤ) : aeval W p ∈ specialisationSubring W w h :=
  ⟨p, 1, by rw [map_one]; exact one_ne_zero, by rw [map_one, div_one]⟩

private def specialisationHom : specialisationSubring W w h →+* K₀ where
  toFun x := specialiseFraction W w x
  map_one' := by
    have := specialise_fraction_apply W w h (p := 1) (q := 1) (by rw [map_one]; exact one_ne_zero)
    simpa using this
  map_zero' := by
    have := specialise_fraction_apply W w h (p := 0) (q := 1) (by rw [map_one]; exact one_ne_zero)
    simpa using this
  map_mul' := by
    rintro ⟨_, p, q, hq, rfl⟩ ⟨_, p', q', hq', rfl⟩
    have hm : aeval w (q * q') ≠ 0 := by rw [map_mul]; exact mul_ne_zero hq hq'
    show specialiseFraction W w (aeval W p / aeval W q * (aeval W p' / aeval W q')) =
      specialiseFraction W w (aeval W p / aeval W q) * specialiseFraction W w (aeval W p' / aeval W q')
    rw [div_mul_div_comm, ← map_mul (aeval W) p p', ← map_mul (aeval W) q q', specialise_fraction_apply W w h hm,
      specialise_fraction_apply W w h hq, specialise_fraction_apply W w h hq', map_mul, map_mul, div_mul_div_comm]
  map_add' := by
    rintro ⟨_, p, q, hq, rfl⟩ ⟨_, p', q', hq', rfl⟩
    have hm : aeval w (q * q') ≠ 0 := by rw [map_mul]; exact mul_ne_zero hq hq'
    show specialiseFraction W w (aeval W p / aeval W q + aeval W p' / aeval W q') =
      specialiseFraction W w (aeval W p / aeval W q) + specialiseFraction W w (aeval W p' / aeval W q')
    rw [div_add_div _ _ (aeval_ne_zero_of_specialisation_ne_zero W w h hq) (aeval_ne_zero_of_specialisation_ne_zero W w h hq'),
        ← map_mul (aeval W) p q',
      ← map_mul (aeval W) q p', ← map_add (aeval W) (p * q') (q * p'), ← map_mul (aeval W) q q',
      specialise_fraction_apply W w h hm, specialise_fraction_apply W w h hq, specialise_fraction_apply W w h hq',
      div_add_div _ _ hq hq', map_add, map_mul, map_mul, map_mul]

private def specialisationPoint : ArithmeticCore.V.RationalPoint2 K K₀ := ⟨specialisationSubring W w h, specialisationHom W w h⟩

private lemma specialisation_point_val_of_mem {x : K} (hx : x ∈ specialisationSubring W w h) :
    (specialisationPoint W w h).val x = specialiseFraction W w x :=
  val_eq_of_mem (specialisationPoint W w h) (x := x) hx

private lemma specialisation_point_val_aeval (p : MvPolynomial ι ℤ) :
    (specialisationPoint W w h).val (aeval W p) = aeval w p := by
  rw [specialisation_point_val_of_mem W w h (aeval_mem_specialisation_subring W w h p)]
  simpa using specialise_fraction_apply W w h (p := p) (q := 1) (by rw [map_one]; exact one_ne_zero)

end CurveEnergy

theorem exists_point_of_bounded {K K₀ ι : Type} [Field K] [CharZero K] [Field K₀] [CharZero K₀] [Fintype ι] (W : ι → K)
    (w : ι → K₀) (h : Specialises2 W w) :
    ∃ z : ArithmeticCore.V.RationalPoint2 K K₀,
      (∀ p q : MvPolynomial ι ℤ, aeval w q ≠ 0 →
        aeval W p / aeval W q ∈ z.A ∧ z.val (aeval W p / aeval W q) = aeval w p / aeval w q) ∧
      ∀ (D : Derivation ℚ K K) (D₀ : Derivation ℚ K₀ K₀), (∀ i, D (W i) ∈ z.A ∧ z.val (D (W i)) = D₀ (w i)) →
        ∀ a ∈ z.A, D a ∈ z.A ∧ z.val (D a) = D₀ (z.val a) := by
  refine ⟨specialisationPoint W w h, fun p q hq => ⟨⟨p, q, hq, rfl⟩, ?_⟩, fun D D₀ hD a ha => ?_⟩
  · rw [specialisation_point_val_of_mem W w h ⟨p, q, hq, rfl⟩]
    exact specialise_fraction_apply W w h hq
  · have hIndepW : ∀ i, W i ∈ (specialisationPoint W w h).A ∧ (specialisationPoint W w h).val (W i) = w i := by
      intro i
      have h1 := aeval_mem_specialisation_subring W w h (X i)
      have h2 := specialisation_point_val_aeval W w h (X i)
      simp only [aeval_X] at h1 h2
      exact ⟨h1, h2⟩
    have hW : ∀ i, DerivationCompatible (specialisationPoint W w h) D D₀ (W i) := fun i =>
      ⟨(hIndepW i).1, (hD i).1, by rw [(hD i).2, (hIndepW i).2]⟩
    obtain ⟨p, q, hq, rfl⟩ := ha
    have hi : (aeval W q)⁻¹ ∈ (specialisationPoint W w h).A := ⟨1, q, hq, by rw [map_one, one_div]⟩
    have hWitness : (specialisationPoint W w h).val (aeval W q) ≠ 0 := by
      rw [specialisation_point_val_aeval W w h q]
      exact hq
    have hc := (derivation_compatible_aeval W hW p).mul ((derivation_compatible_aeval W hW q).inv2 hi hWitness)
    rw [← div_eq_mul_inv] at hc
    exact hc.2

end ArithmeticResults.LogCotangent2.BoundedAlgebraicityStatement
