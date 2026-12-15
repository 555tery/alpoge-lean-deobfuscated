/- Reading edition
Uses theta projections and rational symplectic pairings to extend submodule membership
from grids of power-of-three denominators to all rational points under unit hypotheses.
-/

import P.Periods.T.ThetaSectionsAndTorsionNonvanishing

open ArithBounds ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Matrix

section
variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ} {m : ℕ} {F : RealCoordinatePair ν → ℂ}

theorem exists_eq_smul_translate [NeZero m] (h : IsPeriodMatrix Ω) (hF : IsThetaForm Ω 1 F)
    (hl : ∀ l, signedLatticeTranslate ((m : ℤ) • l) F = F) (b : BoundedCoordinatePair ν m) :
    ∃ c : ℂ, torsionFourierSum b F = c • twisted_translate 1 (boundedToRealPair b) (theta7 Ω) := by
  have h₀ (l l') : signedLatticeTranslate (l + (m : ℤ) • l') F = signedLatticeTranslate l F := by
    conv_rhs => rw [← hl l', signedLatticeTranslate, translate_signed_lattice_translate, smul_smul, ← exp_pi_i_add,
      ← two_mul, exp_pi_i_two_mul_int, one_smul, add_comm]
  have h₁ : IsThetaForm Ω 1 (torsionFourierSum b F) :=
    Finset.sum_induction _ _ (fun _ _ => IsThetaForm.add)
    (by simpa using hF.smul 0) fun c _ => ((hF.twisted_translate h _).smul _).smul _
  obtain ⟨u, hu⟩ := smul_torsion_point_is_lattice b
  have h₂ (l) :
    twisted_translate 1 (integerToRealPair l) (torsionFourierSum b F) = expPiI (l.1 ⬝ᵥ l.2 : ℤ) • expPiI
    (2 * symplecticPairing3 (boundedToRealPair b) (integerToRealPair l)) • torsionFourierSum b F := by
    rw [torsionFourierSum, twisted_translate_sum, ← sum_periodic_residues_add (fun c =>
      expPiI (-2 * symplecticPairing3 (boundedToRealPair b) (integerToRealPair c)) • signedLatticeTranslate c F)
        (fun c c' => by
      rw [h₀]
      congr 1
      refine exp_pi_i_eq_of_add_two_int (-(u.1 ⬝ᵥ c'.2 - u.2 ⬝ᵥ c'.1)) ?_
      rw [lattice_cast_add, lattice_cast_zsmul, symplectic_add_right, symplectic_smul_right,
        ← symplectic_smul_left, Int.cast_natCast, hu, symplectic_lattice_pair]
      push_cast
      ring) l, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [twisted_translate_smul, translate_signed_lattice_translate, smul_comm,
      smul_smul (expPiI (2 * _)), ← exp_pi_i_add, lattice_cast_add, symplectic_add_right]
    congr 3
    push_cast
    ring
  obtain ⟨c, hc⟩ :=
    h.exists_smul_theta_of_level_one (h₁.twisted_translate h (-boundedToRealPair b)) fun l => by
    have e := congrArg (twisted_translate 1 (-boundedToRealPair b)) (h₂ l)
    rw [twisted_translate_comp, twisted_translate_smul, twisted_translate_smul,
      exp_pi_i_int, smul_comm, ← inv_smul_eq_iff₀ (exp_pi_i_ne_zero _)] at e
    rw [← e, twisted_translate_comp, add_comm, smul_smul,
      symplectic_skew (integerToRealPair l), symplectic_neg_left]
    congr 1
    rw [eq_inv_mul_iff_mul_eq₀ (exp_pi_i_ne_zero _), ← exp_pi_i_add]
    congr 1
    push_cast
    ring
  refine ⟨c, ?_⟩
  rw [← twisted_translate_smul, ← hc, twisted_translate_comp, symplectic_neg_left,
    symplectic_self, add_neg_cancel, twisted_translate_zero]
  simp [exp_pi_i_zero]

omit [DecidableEq ν] in
theorem exists_rat_eq_sym_of_rational {a b : RealCoordinatePair ν} (ha : isTorsionPair a)
    (hb : isTorsionPair b) : ∃ q : ℚ, (symplecticPairing3 a b : ℂ) = q := by
  obtain ⟨n, l, n₀, e⟩ := ha
  obtain ⟨n', l', n₀', e'⟩ := hb
  have := symplectic_lattice_pair l l'
  rw [← e, ← e', symplectic_smul_left, symplectic_smul_right] at this
  refine ⟨(l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1 : ℤ) / (n * n'), ?_⟩
  rw [Rat.cast_div, Rat.cast_intCast, ← Complex.ofReal_intCast, ← this]
  push_cast
  field_simp

omit [Fintype ν] [DecidableEq ν] in
theorem isTorsionPair_inv_smul {a : RealCoordinatePair ν} (ha : isTorsionPair a) {n : ℕ} (n₀ : n ≠ 0) :
    isTorsionPair ((n : ℝ)⁻¹ • a) :=
  have ⟨k, l, k₀, e⟩ := ha
  ⟨k * n, l, mul_ne_zero k₀ n₀, by
    rw [Nat.cast_mul, mul_smul, smul_inv_smul₀ (Nat.cast_ne_zero.2 n₀), e]⟩

theorem ex_pow_nat_eq_ex_mul (t : ℂ) (r : ℕ) : expPiI t ^ r = expPiI (r * t) := by
  rw [expPiI, expPiI, ← Complex.exp_nat_mul, mul_left_comm]

variable {R : Subring ℂ} {Q : Submodule R ℂ} {κ : ℂ}

theorem theta_form_torsion_value_mem (h : IsPeriodMatrix Ω) {j : ℕ} (hF : IsThetaForm Ω 1 F) (hl : ∀ l,
    signedLatticeTranslate (((3 ^ j : ℕ) : ℤ) • l) F = F)
    (root : ∀ q : ℚ, expPiI q ∈ R) (three : (3 : ℂ)⁻¹ ∈ R) (int : ∀ a, isTorsionPair a →
      κ * theta7 Ω a ∈ R)
    (unit : ∀ a, isTorsionPair a → ∃ l, ∃ z ∈ R, z * (κ * theta7 Ω (a + scaledLatticePoint 3 l)) = 1)
    (small : ∀ l, F (scaledLatticePoint 3 l) ∈ Q) {a : RealCoordinatePair ν} (ha : isTorsionPair a) : F a ∈ Q := by
  have mul {r x} (hr : r ∈ R) (hx : x ∈ Q) : r * x ∈ Q := Q.smul_mem ⟨r, hr⟩ hx
  have phase (k : ℤ) {a b : RealCoordinatePair ν} (ha : isTorsionPair a) (hb : isTorsionPair b) :
    expPiI (k * symplecticPairing3 a b) ∈ R := by
    obtain ⟨q, e⟩ := exists_rat_eq_sym_of_rational ha hb
    simpa [e] using root (k * q)
  have e := congrFun (sum_torsion_fourier_sum (m := 3 ^ j) (F := F)) a
  rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← inv_mul_eq_iff_eq_mul₀ (by simp)] at e
  refine e ▸ mul (by
    simpa [← inv_pow] using R.mul_mem (R.pow_mem (R.pow_mem three j) _)
      (R.pow_mem (R.pow_mem three j) _))
    (Q.sum_mem fun b _ => ?_)
  obtain ⟨c, hc⟩ := exists_eq_smul_translate h hF hl b
  obtain ⟨l, z, hz, one⟩ := unit _ (torsion_point_is_torsion b)
  have u : isTorsionPair (scaledLatticePoint 3 l) :=
    isTorsionPair_inv_smul (lattice_cast_is_torsion l) three_ne_zero
  have h₁ : torsionFourierSum b F (scaledLatticePoint 3 l) ∈ Q := by
    rw [torsionFourierSum, Finset.sum_apply]
    refine Q.sum_mem fun c _ => mul (by
      simpa using phase (-2) (torsion_point_is_torsion b)
        (lattice_cast_is_torsion _))
      (mul (by simpa using root ((integerRepresentatives c).1 ⬝ᵥ (integerRepresentatives c).2 : ℤ)) (mul (by
        simpa using phase 1 (lattice_cast_is_torsion _) u) ?_))
    convert small (l + (3 : ℤ) • integerRepresentatives c) using 2
    rw [scaledLatticePoint, scaledLatticePoint, lattice_cast_add, lattice_cast_zsmul, smul_add, smul_smul]
    norm_num
  convert mul (R.mul_mem (R.mul_mem (R.mul_mem (phase 1 (torsion_point_is_torsion b) ha)
    (int _ (torsion_add ha (torsion_point_is_torsion b)))) hz)
    (phase (-1) (torsion_point_is_torsion b) u)) h₁ using 1
  have h₂ : expPiI ((-1 : ℤ) * symplecticPairing3 (boundedToRealPair b) (scaledLatticePoint 3 l)) * expPiI
    ((1 : ℝ) * symplecticPairing3 (boundedToRealPair b) (scaledLatticePoint 3 l)) = 1 := by
    simp [← exp_pi_i_add, exp_pi_i_zero]
  simp only [hc, Pi.smul_apply, smul_eq_mul, twisted_translate, add_comm _ (boundedToRealPair b),
    Int.cast_one, Complex.ofReal_one] at h₂ ⊢
  linear_combination (-c * expPiI (1 * symplecticPairing3 (boundedToRealPair b) a) * theta7 Ω
    (boundedToRealPair b + a)) * (one + z * κ * theta7 Ω (boundedToRealPair b + scaledLatticePoint 3 l) *
    h₂)

end

theorem PeriodicThetaForm.mem_of_torsion {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ} {N : ℕ}
    {G : RealCoordinatePair ν → ℂ}
    (hG : PeriodicThetaForm N Ω 1 G) (h : IsPeriodMatrix Ω) (hN : Even N) (N₀ : N ≠ 0) {R : Subring ℂ}
      {P : Submodule R ℂ} {κ : ℂ}
    (root : ∀ q : ℚ, expPiI q ∈ R) (three : (3 : ℂ)⁻¹ ∈ R) (int : ∀ a, isTorsionPair a →
      κ * theta7 Ω a ∈ R)
    (unit : ∀ a, isTorsionPair a → ∃ l, ∃ z ∈ R, z * (κ * theta7 Ω (a + scaledLatticePoint 3 l)) = 1)
    (small : ∀ i l, G ((N : ℝ) • scaledLatticePoint (3 ^ i) l) ∈ P) {a : RealCoordinatePair ν}
      (ha : isTorsionPair a) : G a ∈ P := by
  have mul {r x} (hr : r ∈ R) (hx : x ∈ P) : r * x ∈ P := P.smul_mem ⟨r, hr⟩ hx
  obtain ⟨n, hn⟩ : ∃ n, n = 3 ^ N := ⟨_, rfl⟩
  have n₀ : n ≠ 0 := hn ▸ pow_ne_zero _ three_ne_zero
  have n₁ : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n₀
  obtain ⟨r, hr⟩ :=
    Nat.exists_eq_add_of_le (Nat.pow_le_pow_left (hn ▸ (Nat.lt_pow_self (by decide)).le : N ≤ n) 2)
  have hr' : (r : ℂ) = n ^ 2 - N ^ 2 := eq_sub_of_add_eq' (by exact_mod_cast hr.symm)
  obtain ⟨k, rfl⟩ := hN
  have a' := isTorsionPair_inv_smul ha N₀
  obtain ⟨l₀, z, hz, one⟩ := unit _ a'
  have c : isTorsionPair (scaledLatticePoint 3 l₀) :=
    isTorsionPair_inv_smul (lattice_cast_is_torsion l₀) three_ne_zero
  have val {x} (hx : isTorsionPair x) :
    κ * twisted_translate 1 (scaledLatticePoint 3 l₀) (theta7 Ω) x ∈ R := by
    obtain ⟨q, e⟩ := exists_rat_eq_sym_of_rational c hx
    rw [twisted_translate, mul_left_comm, Complex.ofReal_one, one_mul, e]
    exact R.mul_mem (root q) (int _ (torsion_add hx c))
  have key := theta_form_torsion_value_mem (j := k + k + 1) (Q := P) (F := fun x =>
    (κ * twisted_translate 1 (scaledLatticePoint 3 l₀) (theta7 Ω) ((n : ℝ)⁻¹ • x)) ^ r *
    G (((k + k : ℕ) : ℝ) • (n : ℝ)⁻¹ • x)) h ?_ (fun l => funext fun x =>
      ?_) root three int unit (fun l => ?_)
    (torsion_int_smul a' n)
  · obtain ⟨q, e⟩ := exists_rat_eq_sym_of_rational c a'
    convert mul (R.pow_mem (R.mul_mem hz (root (-q))) r) key using 1
    rw [Int.cast_natCast, inv_smul_smul₀ (Nat.cast_ne_zero.2 n₀),
      smul_inv_smul₀ (Nat.cast_ne_zero.2 N₀), ← mul_assoc,
      ← mul_pow, twisted_translate, e, mul_left_comm κ, mul_comm z, mul_mul_mul_comm, one,
        ← exp_pi_i_add]
    simp [exp_pi_i_zero]
  · obtain ⟨f, f₁, f₂⟩ := h.theta_is_theta_form.twisted_translate h (scaledLatticePoint 3 l₀)
    obtain ⟨g, g₁, g₂⟩ := hG.hTranslate6
    refine ⟨fun w => (κ * f ((n : ℂ)⁻¹ • w)) ^ r * g (((k + k : ℕ) : ℂ) • (n : ℂ)⁻¹ • w), by
      fun_prop, fun x => ?_⟩
    simp only [f₂, g₂, period_map_smul, Prod.smul_fst, complexify_vector_smul, smul_dotProduct,
      dotProduct_smul, smul_eq_mul,
      Complex.ofReal_inv, Complex.ofReal_natCast, mul_left_comm κ]
    rw [mul_pow, ex_pow_nat_eq_ex_mul, mul_mul_mul_comm, ← exp_pi_i_add, hr']
    congr 2
    push_cast
    field_simp
    ring
  · have e : (n : ℝ)⁻¹ • integerToRealPair (((3 ^ (k + k + 1) : ℕ) : ℤ) • l) = integerToRealPair
      ((3 : ℤ) • l) := by
      rw [pow_succ, ← hn, Nat.cast_mul, mul_smul, lattice_cast_zsmul, Int.cast_natCast,
        inv_smul_smul₀ (Nat.cast_ne_zero.2 n₀)]
      rfl
    rw [← congrFun (hG.period ((3 : ℤ) • l)) _]
    simp only [signedLatticeTranslate, Pi.smul_apply, smul_eq_mul]
    rw [twisted_translate, smul_add, e, smul_add, translated_theta_add_lattice h,
      CoordinateBoundParameters.twisted_translate.eq_1 _ _ G, ← exp_pi_i_int, ← exp_pi_i_add, ← exp_pi_i_add,
      mul_left_comm κ, mul_pow, ex_pow_nat_eq_ex_mul,
      mul_left_comm (_ ^ r) (expPiI _), mul_assoc (expPiI _), ← mul_assoc, ← mul_assoc,
        ← exp_pi_i_add, ← exp_pi_i_add, pow_succ, ← hn]
    congr 1
    refine exp_pi_i_eq_of_add_two_int ((9 * r + 18 * k ^ 2) * (l.1 ⬝ᵥ l.2) + r * (l₀.1 ⬝ᵥ l.2 - l₀.2 ⬝ᵥ l.1)) ?_
    simp only [scaledLatticePoint, lattice_cast_zsmul, symplectic_smul_left, symplectic_smul_right,
      symplectic_lattice_pair, Prod.smul_fst, Prod.smul_snd, smul_dotProduct,
      dotProduct_smul, smul_eq_mul]
    push_cast at hr' ⊢
    rw [hr']
    field_simp
    ring
  · refine mul (R.pow_mem
      (val (isTorsionPair_inv_smul (isTorsionPair_inv_smul (lattice_cast_is_torsion l) three_ne_zero) n₀)) r)
      ?_
    convert small (k + k + 1) l using 3
    rw [scaledLatticePoint, scaledLatticePoint, smul_smul, pow_succ, ← hn, Nat.cast_mul, mul_inv]

end Reduction24
