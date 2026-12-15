/- Reading edition
Derives weighted theta product identities and uses them to propagate generators under
addition, subtraction, and integer multiplication, establishing nonvanishing of scaled
translates.
-/

import P.ExplicitBounds.T.ThetaProductReflectionIdentities
import P.Periods.S.ScaledThetaRingMembership
import P.Periods.P.ParallelogramLawAndValuationDomination

section

open ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Matrix

variable {h k r : ℕ} {W : Matrix (Fin h) (Fin h) ℂ} {κ : ℂ} {R : Subring ℂ} {z : RealCoordinatePair (Fin h)}

theorem theta_product_addition_formula (hW : IsPeriodMatrix W) (r₀ : r ≠ 0) :
    ∃ c : BoundedCoordinatePair (Fin h) r → ℚ, ∀ (J : Type) [Fintype J],
    Fintype.card J = 2 * r → ∀ (A β : J → RealCoordinatePair (Fin h)) B δ, ∑ j, A j = r • B → ∑ j,
      β j = r • δ →
      (r : ℂ) ^ h * ∏ j, twisted_translate 1 (β j) (theta7 W) (A j) =
        ∑ b, expPiI (c b) * expPiI ((-r : ℤ) * symplecticPairing3 (boundedToRealPair b) δ) * ∏ j,
          twisted_translate 1 (β j - δ + boundedToRealPair b) (theta7 W) (A j - B) := by
  obtain ⟨c, hc⟩ := (theta_satisfies_addition_law hW r₀).hSixProd
  have dense : DenseRange (rationalToRealPair : RationalCoordinatePair (Fin h) → RealCoordinatePair (Fin h)) :=
    (DenseRange.piMap fun _ => Rat.denseRange_cast).prodMap (DenseRange.piMap fun _ =>
      Rat.denseRange_cast)
  have cont := hW.theta_is_theta_form.continuous2
  have real (a : Fin (2 * r) → RealCoordinatePair (Fin h)) :
    (r : ℂ) ^ h * ∏ i, theta7 W (a i - (r : ℝ)⁻¹ • ∑ j, a j) =
      ∑ b, expPiI (c b + symplecticPairing3 (boundedToRealPair b) (∑ j, a j)) * ∏ i,
        theta7 W (a i + boundedToRealPair b) := by
    refine (DenseRange.piMap fun _ => dense).induction_on a (isClosed_eq (by fun_prop) (by
      unfold expPiI symplecticPairing3
      fun_prop)) fun a => ?_
    let ρ := AddMonoidHom.mk' (rationalToRealPair : RationalCoordinatePair (Fin h) → RealCoordinatePair (Fin h)) rat_to_real_add
    have sum : rationalToRealPair (∑ j, a j) = ∑ j, rationalToRealPair (a j) := map_sum ρ _ _
    have sub (u v) : rationalToRealPair (u - v) = rationalToRealPair u - rationalToRealPair v := map_sub ρ u v
    have form (u v : RationalCoordinatePair (Fin h)) :
      ((rationalSymplecticPairing u v : ℚ) : ℂ) = symplecticPairing3 (rationalToRealPair u) (rationalToRealPair v) := by
        rw [symp_rat_to_real, Complex.ofReal_ratCast]
    simpa only [Fintype.card_fin, sub, rat_to_real_smul, sum, rat_to_real_add, rat_to_real_bounded_pair,
      Rat.cast_add, form, Rat.cast_inv,
      Rat.cast_natCast, Pi.map_apply] using hc a
  refine ⟨c, fun J _ hCard A β B δ hA hδ => ?_⟩
  let q := (Fintype.equivFinOfCardEq hCard).symm
  have s₁ (A : J → RealCoordinatePair (Fin h)) (B) (h : ∑ j, A j = r • B) : ∑ j, (A j - B) = -(r • B) := by
    rw [Finset.sum_sub_distrib, h, Finset.sum_const, Finset.card_univ, hCard]
    module
  have s₂ : ∑ j, (A j - B + (β j - δ)) = (r : ℝ) • -(B + δ) := by
    rw [Finset.sum_add_distrib, s₁ A B hA, s₁ β δ hδ]
    module
  have e := real fun i => A (q i) - B + (β (q i) - δ)
  rw [q.sum_comp fun j => A j - B + (β j - δ), s₂, inv_smul_smul₀ (Nat.cast_ne_zero.2 r₀),
    q.prod_comp fun j => theta7 W (A j - B + (β j - δ) - -(B + δ))] at e
  simp only [fun b => q.prod_comp fun j =>
    theta7 W (A j - B + (β j - δ) + boundedToRealPair (m := r) b),
    show ∀ j, A j - B + (β j - δ) - -(B + δ) = A j + β j from fun j => by abel] at e
  simp only [twisted_translate, Finset.prod_mul_distrib, ← exp_pi_i_sum, ← add_assoc]
  rw [mul_left_comm, e, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← mul_assoc, ← mul_assoc, ← exp_pi_i_add, ← exp_pi_i_add, ← exp_pi_i_add]
  congr 2
  let σ := LinearMap.mk₂ ℝ (symplecticPairing3 : RealCoordinatePair (Fin h) → _) symplectic_add_left
    (fun t a b => symplectic_smul_left a b t) symplectic_add_right
    fun t a b => symplectic_smul_right a b t
  have : ∑ j, σ (β j) (A j) + σ (boundedToRealPair b) ((r : ℝ) • -(B + δ)) = -r * σ
    (boundedToRealPair b) δ + ∑ j, σ (β j - δ + boundedToRealPair b) (A j - B) := by
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← map_sum, ← LinearMap.sum_apply, hA, hδ, map_neg, map_nsmul,
        map_smul,
      LinearMap.smul_apply, Finset.sum_const, Finset.card_univ, hCard]
    simp only [nsmul_eq_mul, smul_eq_mul]
    push_cast
    ring
  replace := congrArg Complex.ofReal this
  simp only [σ, LinearMap.mk₂_apply] at this
  push_cast at this ⊢
  simp only [one_mul]
  linear_combination this

noncomputable def scaledLatticeHom2 (h k : ℕ) : (Fin h → ℤ) × (Fin h → ℤ) →+ RealCoordinatePair (Fin h) :=
  .mk' (scaledLatticePoint k) fun a b => by rw [scaledLatticePoint, lattice_cast_add, smul_add, scaledLatticePoint, scaledLatticePoint]

theorem torsionPoint_mul_smul_cancel (k₀ : k ≠ 0) (l : (Fin h → ℤ) × (Fin h → ℤ)) :
    scaledLatticePoint (r * k) (k • l) = scaledLatticePoint r l := by
  rw [scaledLatticePoint, ← natCast_zsmul, lattice_cast_zsmul, smul_smul, Nat.cast_mul, mul_inv,
    Int.cast_natCast,
    inv_mul_cancel_right₀ (Nat.cast_ne_zero.2 k₀), scaledLatticePoint]

theorem scaledThetaTranslate_neg (l) : scaledTwistedTheta W κ k (-z) l = scaledTwistedTheta W κ k z (-l) := by
  rw [scaledTwistedTheta, scaledTwistedTheta, show scaledLatticePoint k (-l) = -scaledLatticePoint k l from map_neg
    (scaledLatticeHom2 h k) l, twisted_translate, twisted_translate,
    ← theta_neg2, neg_add, neg_neg, symplectic_skew, symplectic_neg_left,
      symplectic_neg_left, neg_neg, symplectic_skew]

namespace HasIntegralThetaValues2

theorem exists_invertible_translate (b : HasIntegralThetaValues2 r W κ R) (r₀ : r ≠ 0) (k₀ : k ≠ 0) (l) :
    ∃ p, ∃ u ∈ R, u * scaledTwistedTheta W κ (r * k) 0 (l + k • p) = 1 := by
  obtain ⟨p, u, hu, e⟩ :=
    b.exists_inverse_theta_translate2 (x := scaledLatticePoint (r * k) l) (isTorsionPair_inv_smul (lattice_cast_is_torsion l)
    (mul_ne_zero r₀ k₀))
  refine ⟨p, u, hu, ?_⟩
  rw [scaledTwistedTheta, show scaledLatticePoint _ (l + k • p) = scaledLatticePoint _ l + scaledLatticePoint _ (k • p) from map_add
    (scaledLatticeHom2 h _) _ _,
    torsionPoint_mul_smul_cancel k₀, twisted_translate, real_symplectic_zero_right, zero_add]
  simpa [exp_pi_i_zero] using e

theorem weighted_scaled_theta_product (b : HasIntegralThetaValues2 r W κ R) (hW : IsPeriodMatrix W) (r₀ : r ≠ 0)
    (k₀ : k ≠ 0) {n : ℕ} (m : Fin n → ℕ)
    (A : Fin n → RealCoordinatePair (Fin h)) (l : Fin n → _) (B d) (hm : ∑ i, m i = 2 * r) (hA : ∑ i,
      m i • A i = r • B)
    (hl : ∑ i, m i • l i = r • d) : ∃ u : BoundedCoordinatePair (Fin h) r → ℂ, (∀ c, u c ∈ R) ∧
      ∏ i, scaledTwistedTheta W κ (r * k) (A i) (l i) ^ m i =
        ∑ c, u c * ∏ i,
          scaledTwistedTheta W κ (r * k) (A i - B) (l i - d + k • integerRepresentatives c) ^ m i := by
  obtain ⟨c, hc⟩ := theta_product_addition_formula hW r₀
  let t := scaledLatticeHom2 h (r * k)
  have e := hc (Σ i, Fin (m i)) (by simpa using hm) (A ·.1) (fun j => t (l j.1)) B (t d)
    (by simpa only [Fintype.sum_sigma, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin] using hA)
    (by simpa only [Fintype.sum_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      map_sum, map_nsmul]
      using congrArg t hl)
  have point (c : BoundedCoordinatePair (Fin h) r) (i) :
    scaledLatticePoint (r * k) (l i - d + k • integerRepresentatives c) = t (l i) - t d + boundedToRealPair c := by
    rw [torsion_point_eq_inv_smul_lattice, ← map_sub, ← scaledLatticePoint,
      ← show t (k • integerRepresentatives c) = _ from torsionPoint_mul_smul_cancel k₀ _, ← map_add]
    rfl
  refine ⟨_, fun a =>
    mul_mem (pow_mem b.1 h) (mul_mem (b.2.1 (c a)) (b.expPi_sym_rational_mem
      (torsion_point_is_torsion a)
    (isTorsionPair_inv_smul (lattice_cast_is_torsion d) (mul_ne_zero r₀ k₀)) (-r))), ?_⟩
  simp only [Fintype.prod_sigma, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at e
  simp only [scaledTwistedTheta, mul_pow, Finset.prod_mul_distrib, point, mul_left_comm _ (∏ i,
    κ ^ m i),
    mul_assoc (_⁻¹ ^ h), ← Finset.mul_sum]
  rw [inv_pow]
  exact congrArg _ ((eq_inv_mul_iff_mul_eq₀ (pow_ne_zero h (Nat.cast_ne_zero.2 r₀))).2 e)

end HasIntegralThetaValues2

end Reduction24

end

section

open ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Matrix

variable {h r : ℕ} {W : Matrix (Fin h) (Fin h) ℂ} {κ ν ν' : ℂ} {R : Subring ℂ}
    {x z : RealCoordinatePair (Fin h)}

section
variable {F ι : Type} [Field F] {R : Subring F} {x : ι → F} {ν ν' : F}

private theorem IsProjectiveNormalizer.generator_div_mem (h : IsProjectiveNormalizer R x ν) (h' : ∀ i, x i / ν' ∈ R) : ν / ν' ∈ R :=
  h.2.2.elim fun j k => div_mul_div_cancel₀ k.1 ▸ mul_mem k.2 (h' j)

private theorem IsProjectiveNormalizer.congr (h : IsProjectiveNormalizer R x ν) (ne : ν' ≠ 0) (h₁ : ν / ν' ∈ R)
    (h₂ : ν' / ν ∈ R) : IsProjectiveNormalizer R x ν' :=
  ⟨ne, fun i => div_mul_div_cancel₀ h.1 ▸ mul_mem (h.2.1 i) h₁,
    h.2.2.imp fun _ k => ⟨k.1, div_mul_div_cancel₀ h.1 ▸ mul_mem h₂ k.2⟩⟩

private theorem div_mem_of_eq_sum [Fintype ι] (h : ν = ∑ i, x i) (ν' : F) (k : ∀ i, x i / ν' ∈ R) :
    ν / ν' ∈ R := by
  rw [h, Finset.sum_div]
  exact sum_mem fun i _ => k i

end

namespace HasIntegralThetaValues2

theorem generates_zero_one (b : HasIntegralThetaValues2 r W κ R) (r₀ : r ≠ 0) :
    IsProjectiveNormalizer R (scaledTwistedTheta W κ (r ^ 2) 0) 1 := by
  obtain ⟨p, u, hu, e⟩ := b.exists_invertible_translate r₀ r₀ 0
  refine ⟨one_ne_zero, fun l => by
    simpa using b.scaledTheta_mem (pow_ne_zero 2 r₀)
      (lattice_cast_zero ▸ lattice_cast_is_torsion 0) l,
    0 + r • p, sq r ▸ right_ne_zero_of_mul_eq_one e, ?_⟩
  rwa [sq, one_div, ← eq_inv_of_mul_eq_one_left e]

theorem add_mul_sub_div_mem (b : HasIntegralThetaValues2 r W κ R) (hW : IsPeriodMatrix W) (hr : 2 ≤ r)
    (hx : IsProjectiveNormalizer R (scaledTwistedTheta W κ (r ^ 2) x) ν) (hz : ∀ l,
      scaledTwistedTheta W κ (r ^ 2) z l / ν' ∈ R) (l l') :
    scaledTwistedTheta W κ (r ^ 2) (x + z) l * scaledTwistedTheta W κ (r ^ 2) (x - z) l' /
      (ν ^ 2 * ν' ^ 2) ∈ R := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hr
  have r₀ : s + 2 ≠ 0 := by omega
  have null := (b.generates_zero_one r₀).2.1
  rw [sq (s + 2)] at *
  obtain ⟨hPowNeZero4, hx, l₀, ne, inv⟩ := hx
  obtain ⟨p, u, hu, e⟩ := b.exists_invertible_translate r₀ r₀ (-(l + l' + s • l₀))
  obtain ⟨p', u', hu', e'⟩ := b.exists_invertible_translate r₀ r₀ 0
  obtain ⟨c, hc, sum⟩ := b.weighted_scaled_theta_product hW r₀ r₀ ![1, 1, s, 1, s + 1]
    ![x + z, x - z, x, 0, 0] ![l, l', l₀, -(l + l' + s • l₀) + (s + 2) • p,
      0 + (s + 2) • p'] x (p + (s + 1) • p')
    (by simp only [Fin.sum_univ_five, cons_val]; ring) (by
      simp only [Fin.sum_univ_five, cons_val]; module)
    (by simp only [Fin.sum_univ_five, cons_val]; module)
  simp only [Fin.prod_univ_five, cons_val, pow_one, add_sub_cancel_left, sub_sub_cancel_left,
    sub_self, zero_sub,
    scaledThetaTranslate_neg] at sum
  have := mul_mem
    (mul_mem (mul_mem (div_mem_of_eq_sum sum (ν' * ν' * 1 ^ s * ν * ν ^ (s + 1)) fun a => by
    simp only [mul_div_assoc (c a), ← div_mul_div_comm, ← div_pow]
    exact mul_mem (hc a) (mul_mem (mul_mem (mul_mem (mul_mem (hz _) (hz _)) (pow_mem (null _) _))
      (hx _))
      (pow_mem (hx _) _))) (pow_mem inv s)) hu) (pow_mem hu' (s + 1))
  rw [eq_inv_of_mul_eq_one_left e, eq_inv_of_mul_eq_one_left e'] at this
  replace e := right_ne_zero_of_mul_eq_one e
  replace e' := right_ne_zero_of_mul_eq_one e'
  convert this using 1
  rw [div_pow, inv_pow, one_pow]
  rcases eq_or_ne ν' 0 with rfl | ν₁
  · simp
  field_simp
  ring

variable [IsLocalRing R]

theorem generates_add_sub (b : HasIntegralThetaValues2 r W κ R) (hW : IsPeriodMatrix W) (hr : 2 ≤ r)
    (hx : IsProjectiveNormalizer R (scaledTwistedTheta W κ (r ^ 2) x) ν)
      (hz : IsProjectiveNormalizer R (scaledTwistedTheta W κ (r ^ 2) z) ν') :
    ∃ ξ denom12, IsProjectiveNormalizer R (scaledTwistedTheta W κ (r ^ 2) (x + z)) ξ ∧
      IsProjectiveNormalizer R (scaledTwistedTheta W κ (r ^ 2) (x - z)) denom12 ∧
      ξ * denom12 = ν ^ 2 * ν' ^ 2 := by
  have mem := b.add_mul_sub_div_mem hW hr hx hz.2.1
  obtain ⟨l, l', ne, inv⟩ :
    ∃ l l', scaledTwistedTheta W κ (r ^ 2) (x + z) l * scaledTwistedTheta W κ (r ^ 2) (x - z) l' /
      (ν ^ 2 * ν' ^ 2) ≠ 0 ∧ (scaledTwistedTheta W κ (r ^ 2) (x + z) l * scaledTwistedTheta W κ (r ^ 2)
        (x - z) l' /
        (ν ^ 2 * ν' ^ 2))⁻¹ ∈ R := by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hr
    have r₀ : s + 2 ≠ 0 := by omega
    have null := (b.generates_zero_one r₀).2.1
    rw [sq (s + 2)] at *
    obtain ⟨hPowNeZero4, hx, l₀, ne, inv⟩ := hx
    obtain ⟨ν₁, -, l₁, ne', inv'⟩ := hz
    obtain ⟨p, u, hu, e⟩ := b.exists_invertible_translate r₀ r₀ 0
    obtain ⟨c, hc, sum⟩ := b.weighted_scaled_theta_product hW r₀ r₀ ![1, 1, s, s + 2]
      ![z, -z, 0, -x] ![l₁, -l₁, 0 + (s + 2) • p, -l₀] (-x) (s • p - l₀)
      (by simp only [Fin.sum_univ_four, cons_val]; ring) (by
        simp only [Fin.sum_univ_four, cons_val]; module)
      (by simp only [Fin.sum_univ_four, cons_val]; module)
    simp only [Fin.prod_univ_four, cons_val, pow_one, sub_neg_eq_add, zero_add x, neg_add_cancel,
      add_comm z,
      neg_add_eq_sub z, scaledThetaTranslate_neg, neg_neg] at sum
    have shape (a b c d e : ℂ) : a * (b * c * d ^ s * e ^ (s + 2)) / (ν ^ 2 * ν' ^ 2 * ν ^ s) =
        a * (d / ν) ^ s * (e / 1) ^ (s + 2) * (b * c / (ν ^ 2 * ν' ^ 2)) := by ring
    replace sum := congrArg (· / (ν ^ 2 * ν' ^ 2 * ν ^ s)) sum
    simp only [Finset.sum_div, shape] at sum
    have e₀ := right_ne_zero_of_mul_eq_one e
    obtain ⟨a, k⟩ :=
      exists_unit_of_isUnit_linear_sum (fun a =>
      mul_mem (mul_mem (hc a) (pow_mem (hx _) s)) (pow_mem (null _) (s + 2)))
      (fun a => mem _ _) (sum.symm.trans_ne (by
        simp only [ne_eq, div_eq_zero_iff, mul_eq_zero, pow_eq_zero_iff', hPowNeZero4, ν₁, ne,
        ne', e₀, false_and, or_self, not_false_eq_true])) (by
        rw [← sum]
        convert mul_mem (mul_mem (pow_mem inv' 2) (pow_mem hu s)) (pow_mem inv (s + 2)) using 1
        rw [eq_inv_of_mul_eq_one_left e, div_pow, div_pow, inv_pow]
        field_simp
        ring)
    exact ⟨_, _, k⟩
  obtain ⟨ne, μ₀⟩ := div_ne_zero_iff.1 ne
  obtain ⟨n₁, n₂⟩ := mul_ne_zero_iff.1 ne
  generalize ν ^ 2 * ν' ^ 2 = μ at *
  refine ⟨_, _, ⟨n₁, fun i => ?_, l, n₁, (div_self n₁).symm ▸ one_mem R⟩,
    ⟨div_ne_zero μ₀ n₁, fun i => ?_, l', n₂, ?_⟩,
    mul_div_cancel₀ μ n₁⟩
  · convert mul_mem (mem i l') inv using 1
    field_simp
  · convert mem l i using 1
    field_simp
  · convert inv using 1
    field_simp

theorem generates_nsmul (b : HasIntegralThetaValues2 r W κ R) (hW : IsPeriodMatrix W) (hr : 2 ≤ r)
    (hz : IsProjectiveNormalizer R (scaledTwistedTheta W κ (r ^ 2) z) ν) (n : ℕ) :
    IsProjectiveNormalizer R (scaledTwistedTheta W κ (r ^ 2) (n • z)) (ν ^ n ^ 2) := by
  induction n using Nat.twoStepInduction with
  | zero => simpa using b.generates_zero_one (by omega)
  | one => simpa using hz
  | more n h₀ h₁ =>
    obtain ⟨ξ, denom12, g, g', e⟩ := b.generates_add_sub hW hr h₁ hz
    rw [← succ_nsmul] at g
    rw [succ_nsmul, add_sub_cancel_right] at g'
    have hPowNeZero4 := pow_ne_zero ((n + 2) ^ 2) hz.1
    have : ξ / ν ^ (n + 2) ^ 2 = ν ^ n ^ 2 / denom12 := by
      rw [div_eq_div_iff hPowNeZero4 g'.1, e]
      ring
    exact g.congr hPowNeZero4 (this ▸ h₀.generator_div_mem g'.2.1) (by
      rw [← inv_div, this, inv_div]; exact g'.generator_div_mem h₀.2.1)

theorem div_mem_of_generates_pow (b : HasIntegralThetaValues2 r W κ R) (hW : IsPeriodMatrix W) (hr : 2 ≤ r)
    (hz : IsProjectiveNormalizer R (scaledTwistedTheta W κ (r ^ 2) z) ν) (j : ℕ) (l) :
    scaledTwistedTheta W κ (r ^ 2 * r ^ j) (r ^ j • z) l / ν ^ (r ^ j) ^ 2 ∈ R := by
  induction j generalizing z ν l with
  | zero => simpa using hz.2.1 l
  | succ j ih =>
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' (one_le_two.trans hr)
    have h₁ := ih hz
    have h₂ := ih (b.generates_nsmul hW hr hz s)
    rw [pow_succ' (s + 1) j, mul_left_comm, mul_smul]
    rw [smul_comm] at h₂
    have t₀ : (s + 1) ^ j ≠ 0 := by positivity
    generalize (s + 1) ^ j = t at *
    generalize t • z = y at *
    have k₀ : (s + 1) ^ 2 * t ≠ 0 := by positivity
    obtain ⟨p, u, hu, e⟩ := b.exists_invertible_translate s.add_one_ne_zero k₀ (-(s • l))
    obtain ⟨p', u', hu', e'⟩ := b.exists_invertible_translate s.add_one_ne_zero k₀ l
    obtain ⟨c, hc, sum⟩ :=
      b.weighted_scaled_theta_product hW s.add_one_ne_zero k₀ ![1, 1, 2 * s] ![(s + 1) • y, 0, 0]
      ![l, -(s • l) + ((s + 1) ^ 2 * t) • p, l + ((s + 1) ^ 2 * t) • p'] y
        (l + ((s + 1) * t) • (p + (2 * s) • p'))
      (by simp only [Fin.sum_univ_three, cons_val]; ring) (by
        simp only [Fin.sum_univ_three, cons_val]; module)
      (by simp only [Fin.sum_univ_three, cons_val]; module)
    have down (x) {m} (m') (e : m = (s + 1) • m') :
      scaledTwistedTheta W κ ((s + 1) * ((s + 1) ^ 2 * t)) x m =
        scaledTwistedTheta W κ ((s + 1) ^ 2 * t) x m' := by
      rw [e, scaledTwistedTheta, mul_comm (s + 1), torsionPoint_mul_smul_cancel s.add_one_ne_zero,
        scaledTwistedTheta]
    simp only [Fin.prod_univ_three, cons_val, pow_one, zero_sub, show (s + 1) • y - y = s • y by
      module] at sum
    have := mul_mem (mul_mem (div_mem_of_eq_sum sum ((ν ^ s ^ 2) ^ t ^ 2 * ν ^ t ^ 2 *
      (ν ^ t ^ 2) ^ (2 * s)) fun a => by
      rw [mul_div_assoc, ← div_mul_div_comm, ← div_mul_div_comm, ← div_pow,
        down _ (t • ((s + 1) • integerRepresentatives a - (p + (2 * s) • p'))) (by module),
        down _ (t • ((s + 1) • (integerRepresentatives a + p) - (p + (2 * s) • p')) - l) (by module),
        down _ (t • ((s + 1) • (integerRepresentatives a + p') - (p + (2 * s) • p'))) (by
          module), scaledThetaTranslate_neg, scaledThetaTranslate_neg]
      exact mul_mem (hc a) (mul_mem (mul_mem (h₂ _) (h₁ _)) (pow_mem (h₁ _) _))) hu)
        (pow_mem hu' (2 * s))
    rw [eq_inv_of_mul_eq_one_left e, eq_inv_of_mul_eq_one_left e'] at this
    replace e := right_ne_zero_of_mul_eq_one e
    replace e' := right_ne_zero_of_mul_eq_one e'
    have hPowNeZero4 := hz.1
    convert this using 1
    rw [inv_pow]
    field_simp
    ring

omit [IsLocalRing R] in
theorem exists_scaledTheta_ne_zero (b : HasIntegralThetaValues2 r W κ R) (hW : IsPeriodMatrix W) (hr : 2 ≤ r) (z) :
    ∃ l, scaledTwistedTheta W κ (r ^ 2) z l ≠ 0 := by
  have : IsLocalRing (⊤ : Subring ℂ) := Subring.topEquiv.symm.isLocalRing
  obtain ⟨a, ha⟩ :=
    Function.ne_iff.1 (hW.theta_is_theta_form.mul_ne_zero3 hW
    (hW.theta_is_theta_form.twisted_translate hW z) hW.theta_ne_zero fun e =>
    hW.theta_ne_zero (funext fun y =>
    by simpa [twisted_translate, exp_pi_i_ne_zero] using congrFun e (y - z)))
  have kappa : κ ≠ 0 := (b.2.2 0).2.2.elim fun _ k => left_ne_zero_of_mul k.1
  have one {y} (hy : theta7 W y ≠ 0) : IsProjectiveNormalizer ⊤ (scaledTwistedTheta W κ (r ^ 2) y) 1 :=
    ⟨one_ne_zero, fun _ => trivial, 0,
    mul_ne_zero kappa (by rwa [scaledLatticePoint, lattice_cast_zero, smul_zero, twisted_translate_zero]),
      trivial⟩
  obtain ⟨_, _, -, g, -⟩ := (b.mono le_top).generates_add_sub hW hr
    (one (right_ne_zero_of_mul (right_ne_zero_of_mul ha))) (one (left_ne_zero_of_mul ha))
  exact add_sub_cancel_left a z ▸ g.2.2.imp fun _ k => k.1

end HasIntegralThetaValues2

end Reduction24

end
