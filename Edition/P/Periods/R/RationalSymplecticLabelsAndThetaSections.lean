/- Reading edition
Develops rational symplectic coordinates, integral lattice duality and quotient label
actions, then derives translation formulas and finite expansions for theta sections.
-/

import P.Periods.S.SymplecticBidualityAndThetaSeparation
import P.Periods.T.ThetaSectionsAndTorsionNonvanishing
import P.AdditionalResults.T.ThetaSystemsAndHeightInduction

section

open ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Matrix

variable {g k m n : ℕ} {L : AddSubgroup (RationalCoordinatePair (Fin g))} {a a' a'' b b' l t : RationalCoordinatePair (Fin g)}

theorem rat_to_real_add (a b : RationalCoordinatePair (Fin g)) :
    rationalToRealPair (a + b) = rationalToRealPair a + rationalToRealPair b := by ext <;> simp [rationalToRealPair]

theorem rat_to_real_zero : rationalToRealPair (0 : RationalCoordinatePair (Fin g)) = 0 := by ext <;> simp [rationalToRealPair]

theorem rat_to_real_smul (c : ℚ) (a : RationalCoordinatePair (Fin g)) :
    rationalToRealPair (c • a) = (c : ℝ) • rationalToRealPair a := by ext <;> simp [rationalToRealPair]

theorem rat_to_real_nsmul (c : ℕ) (a : RationalCoordinatePair (Fin g)) :
    rationalToRealPair (c • a) = (c : ℝ) • rationalToRealPair a := by ext <;> simp [rationalToRealPair]

theorem rat_to_real_bounded_pair (b : BoundedCoordinatePair (Fin g) m) :
    rationalToRealPair (boundedToRationalPair b) = boundedToRealPair b := by
      ext <;> simp [rationalToRealPair, boundedToRationalPair, boundedToRealPair]

theorem symp_rat_to_real (a b : RationalCoordinatePair (Fin g)) :
    symplecticPairing3 (rationalToRealPair a) (rationalToRealPair b) = rationalSymplecticPairing a b := by
      simp [symplecticPairing3, rationalSymplecticPairing, rationalToRealPair, dotProduct]

private theorem rat_symp_add_left (a a' b : RationalCoordinatePair (Fin g)) :
    rationalSymplecticPairing (a + a') b = rationalSymplecticPairing a b + rationalSymplecticPairing a' b := by
      simp [rationalSymplecticPairing]; ring

private theorem rat_symp_add_right (a b b' : RationalCoordinatePair (Fin g)) :
    rationalSymplecticPairing a (b + b') = rationalSymplecticPairing a b + rationalSymplecticPairing a b' := by
      simp [rationalSymplecticPairing]; ring

private theorem rat_symp_smul_left (c : ℚ) (a b : RationalCoordinatePair (Fin g)) :
    rationalSymplecticPairing (c • a) b = c * rationalSymplecticPairing a b := by simp [rationalSymplecticPairing]; ring

private theorem rat_symp_smul_right (c : ℚ) (a b : RationalCoordinatePair (Fin g)) :
    rationalSymplecticPairing a (c • b) = c * rationalSymplecticPairing a b := by simp [rationalSymplecticPairing]; ring

theorem rat_symp_nsmul_left (c : ℕ) (a b : RationalCoordinatePair (Fin g)) :
    rationalSymplecticPairing (c • a) b = c * rationalSymplecticPairing a b := by
  rw [← Nat.cast_smul_eq_nsmul ℚ, rat_symp_smul_left]

theorem rat_symp_nsmul_right (c : ℕ) (a b : RationalCoordinatePair (Fin g)) :
    rationalSymplecticPairing a (c • b) = c * rationalSymplecticPairing a b := by
  rw [← Nat.cast_smul_eq_nsmul ℚ, rat_symp_smul_right]

theorem rat_symp_skew2 (a b : RationalCoordinatePair (Fin g)) : rationalSymplecticPairing a b = -rationalSymplecticPairing b a := by
  simp [rationalSymplecticPairing, dotProduct_comm]

theorem nsmul_inv_nat_cast_smul (n₀ : n ≠ 0) (a : RationalCoordinatePair (Fin g)) : n • (n : ℚ)⁻¹ • a = a := by
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 n₀)]

def intPairToRat2 (l : (Fin g → ℤ) × (Fin g → ℤ)) : RationalCoordinatePair (Fin g) :=
  (fun i => l.1 i, fun i => l.2 i)

theorem rat_to_real_int_pair (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    rationalToRealPair (intPairToRat2 l) = integerToRealPair l := by
  ext <;> simp [rationalToRealPair, integerToRealPair, intPairToRat2]

theorem mem_integral_lattice_iff_int_pair : a ∈ integerLattice2 (Fin g) ↔ ∃ l, a = intPairToRat2 l := by
  constructor
  · rintro ⟨h₁, h₂⟩
    choose x hx using fun i => AddSubgroup.mem_zmultiples_iff.1 (h₁ i trivial)
    choose y hy using fun i => AddSubgroup.mem_zmultiples_iff.1 (h₂ i trivial)
    exact ⟨(x, y), by ext <;> simp [intPairToRat2, ← hx, ← hy]⟩
  · rintro ⟨l, rfl⟩
    exact ⟨fun i _ => ⟨l.1 i, by simp [intPairToRat2]⟩, fun i _ => ⟨l.2 i, by simp [intPairToRat2]⟩⟩

theorem int_pair_mem_integral_lattice (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    intPairToRat2 l ∈ integerLattice2 (Fin g) :=
  mem_integral_lattice_iff_int_pair.2 ⟨l, rfl⟩

theorem rat_to_real_injective : Function.Injective (rationalToRealPair : RationalCoordinatePair (Fin g) → RealCoordinatePair (Fin g)) :=
    fun a b h => by
  ext i
  exacts [Rat.cast_injective (α := ℝ) (congrFun (congrArg Prod.fst h) i),
    Rat.cast_injective (α := ℝ) (congrFun (congrArg Prod.snd h) i)]

theorem rat_symp_integral_of_mem_lattice (ha : a ∈ integerLattice2 (Fin g)) (hb : b ∈ integerLattice2 (Fin g)) :
    ∃ z : ℤ, rationalSymplecticPairing a b = z := by
  obtain ⟨l, rfl⟩ := mem_integral_lattice_iff_int_pair.1 ha
  obtain ⟨l', rfl⟩ := mem_integral_lattice_iff_int_pair.1 hb
  exact ⟨l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1, by simp [rationalSymplecticPairing, intPairToRat2, dotProduct]⟩

theorem mem_lattice_of_integral_rat_symp (h : ∀ l ∈ integerLattice2 (Fin g), ∃ z : ℤ, rationalSymplecticPairing l a = z) :
    a ∈ integerLattice2 (Fin g) := by
  obtain ⟨l, e⟩ :=
    exists_int_pair_of_integral_symp2 (x := rationalToRealPair a) fun l =>
    (h _ (int_pair_mem_integral_lattice l)).imp fun z hz => by
    rw [← rat_to_real_int_pair, symp_rat_to_real, hz, Rat.cast_intCast]
  exact mem_integral_lattice_iff_int_pair.2 ⟨l, rat_to_real_injective (by rw [e, rat_to_real_int_pair])⟩

theorem exists_rat_preimage_of_is_rat {x : RealCoordinatePair (Fin g)} (h : isTorsionPair x) :
    ∃ a, rationalToRealPair a = x := by
  obtain ⟨m, l, m₀, h⟩ := h
  exact ⟨(m : ℚ)⁻¹ • intPairToRat2 l, by
    rw [rat_to_real_smul, rat_to_real_int_pair, ← h, Rat.cast_inv, Rat.cast_natCast,
      inv_smul_smul₀ (Nat.cast_ne_zero.2 m₀)]⟩

theorem exists_nsmul_mem_integral_lattice (a : RationalCoordinatePair (Fin g)) :
    ∃ n ≠ 0, n • a ∈ integerLattice2 (Fin g) := by
  have key (x : ℚ) (m : ℕ) (h : x.den ∣ m) : m • x ∈ AddSubgroup.zmultiples (1 : ℚ) := by
    obtain ⟨c, rfl⟩ := h
    exact ⟨c * x.num, by simp [mul_comm x.den, mul_assoc]⟩
  refine ⟨(∏ i, (a.1 i).den) * ∏ i, (a.2 i).den, by
    positivity, fun i _ => key _ _ ?_, fun i _ => key _ _ ?_⟩
  · exact (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_right _
  · exact (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_left _

theorem nsmul_mem_of_dvd2 (h : m • a ∈ L) (hm : m ∣ n) : n • a ∈ L := by
  obtain ⟨c, rfl⟩ := hm
  rw [mul_comm, mul_smul]
  exact nsmul_mem h c

namespace MapsDivided

variable {u v : AddMonoid.End (RationalCoordinatePair (Fin g) ⧸ L)}

theorem add (h : MapsDivided u n a a') (h' : MapsDivided u n b b') : MapsDivided u n (a + b) (a' + b') := by
  rw [MapsDivided, smul_add, smul_add, QuotientAddGroup.mk_add, QuotientAddGroup.mk_add, map_add, h, h']

theorem nsmul5 (h : MapsDivided u n a a') (c : ℕ) : MapsDivided u n (c • a) (c • a') := by
  rw [MapsDivided, smul_comm, smul_comm _ c, QuotientAddGroup.mk_nsmul, QuotientAddGroup.mk_nsmul,
    map_nsmul, h]

theorem inv_smul_of_mul (h : MapsDivided u (n * m) a a') : MapsDivided u n ((m : ℚ)⁻¹ • a) ((m : ℚ)⁻¹ • a') := by
  rwa [MapsDivided, smul_smul, smul_smul, ← mul_inv, ← Nat.cast_mul]

theorem mono (h : MapsDivided u n a a') (n₀ : n ≠ 0) (hm : m ∣ n) : MapsDivided u m a a' := by
  obtain ⟨c, rfl⟩ := hm
  simpa only [nsmul_inv_nat_cast_smul (right_ne_zero_of_mul n₀)] using h.inv_smul_of_mul.nsmul5 c

theorem exists_eq_add_nsmul (h : MapsDivided u n a a') (h' : MapsDivided u n a a'') (n₀ : n ≠ 0) :
    ∃ l ∈ L, a'' = a' + n • l :=
  ⟨_, QuotientAddGroup.eq.1 (h.symm.trans h'), by
    rw [smul_add, smul_neg, nsmul_inv_nat_cast_smul n₀, nsmul_inv_nat_cast_smul n₀, add_neg_cancel_left]⟩

theorem smul_mem_of_mem_integral_lattice (h : MapsDivided u n a a') (n₀ : n ≠ 0) (ha : m • a ∈ L) : m • a' ∈ L := by
  have e := (h.mono n₀ (one_dvd n)).nsmul5 m
  rw [MapsDivided, Nat.cast_one, inv_one, one_smul, one_smul, (QuotientAddGroup.eq_zero_iff _).2 ha,
    map_zero] at e
  exact (QuotientAddGroup.eq_zero_iff _).1 e.symm

theorem of_mul3 (h : MapsDivided (v * u) n a a'') (h' : MapsDivided u n a a') : MapsDivided v n a' a'' := by
  rw [MapsDivided, ← h', ← h]
  rfl

end MapsDivided

namespace GaloisThetaSystem

variable {Γ : Subgroup (RingAut ℂ)} {X : GaloisThetaSystem g k Γ} {σ : Γ}

variable (X) in
theorem exists_nsmul_mem_lattice3 (a : RationalCoordinatePair (Fin g)) : ∃ n ≠ 0, n • a ∈ X.lattice := by
  obtain ⟨n, n₀, h⟩ := exists_nsmul_mem_integral_lattice a
  exact ⟨k * n, mul_ne_zero X.ne_zero n₀, by rw [mul_smul]; exact X.exponent _ h⟩

theorem rat_symp_integral_of_mem_lattice (ha : a ∈ X.lattice) (hb : b ∈ X.lattice) : ∃ z : ℤ, rationalSymplecticPairing a b = z :=
  Reduction24.rat_symp_integral_of_mem_lattice (X.le ha) (X.le hb)

theorem exists_galois_label_image (σ : Γ) (n₀ : n ≠ 0) (a : RationalCoordinatePair (Fin g)) :
    ∃ a', MapsDivided (X.action σ) n a a' := by
  obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective (X.action σ ((n : ℚ)⁻¹ • a : RationalCoordinatePair (Fin g)))
  exact ⟨n • y, by rw [MapsDivided, smul_comm, nsmul_inv_nat_cast_smul n₀, hy]⟩

theorem MapsDivided.of_dvd3 {m : ℕ} (n₀ : n ≠ 0) (hm : m ∣ n) (h : MapsDivided (X.action σ) n a a') :
    MapsDivided (X.action σ) m a a' :=
  h.mono n₀ hm

private theorem label_symmetry_inv (h : MapsDivided (X.action σ) n a a') : MapsDivided (X.action σ⁻¹) n a' a :=
  MapsDivided.of_mul3 (by rw [← map_mul, inv_mul_cancel, map_one]; rfl) h

theorem exists_label_preimage_preserving_order (σ : Γ) (n₀ : n ≠ 0) (a' : RationalCoordinatePair (Fin g)) :
    ∃ a, MapsDivided (X.action σ) n a a' ∧ ∀ m : ℕ, m • a' ∈ X.lattice → m • a ∈ X.lattice :=
  (exists_galois_label_image σ⁻¹ n₀ a').imp fun _ h => ⟨by
    simpa only [inv_inv] using label_symmetry_inv h, fun _ => h.smul_mem_of_mem_integral_lattice n₀⟩

theorem action_symp_phase_of_label_symmetry {b b' : RationalCoordinatePair (Fin g)} (n₀ : n ≠ 0) (ha : n • a ∈ X.lattice)
    (hb : n • b ∈ X.lattice)
    (h : MapsDivided (X.action σ) (2 * n) a a') (h' : MapsDivided (X.action σ) (2 * n) b b') :
    σ.1 (expPiI (rationalSymplecticPairing a b : ℚ)) = expPiI (rationalSymplecticPairing a' b' : ℚ) := by
  obtain ⟨m, m₀, e⟩ := X.pairing σ a b
  have n₁ : 2 * n ≠ 0 := by positivity
  have N₀ : 2 * n * m ≠ 0 := by positivity
  obtain ⟨x, hx⟩ := exists_galois_label_image (X := X) σ N₀ a
  obtain ⟨y, hy⟩ := exists_galois_label_image (X := X) σ N₀ b
  rw [e x y (hx.mono N₀ (dvd_mul_left _ _)) (hy.mono N₀ (dvd_mul_left _ _))]
  obtain ⟨l, hl, rfl⟩ := h.exists_eq_add_nsmul (hx.mono N₀ (dvd_mul_right _ _)) n₁
  obtain ⟨l', hl', rfl⟩ := h'.exists_eq_add_nsmul (hy.mono N₀ (dvd_mul_right _ _)) n₁
  obtain ⟨z₁, h₁⟩ := rat_symp_integral_of_mem_lattice (h.smul_mem_of_mem_integral_lattice n₁ ha) hl'
  obtain ⟨z₂, h₂⟩ := rat_symp_integral_of_mem_lattice hl (h'.smul_mem_of_mem_integral_lattice n₁ hb)
  obtain ⟨z₃, h₃⟩ := rat_symp_integral_of_mem_lattice hl hl'
  refine exp_pi_i_eq_of_add_two_int (z₁ + z₂ + 2 * n * n * z₃) ?_
  rw [rat_symp_nsmul_left] at h₁
  rw [rat_symp_nsmul_right] at h₂
  simp only [rat_symp_add_left, rat_symp_add_right, rat_symp_nsmul_left, rat_symp_nsmul_right, h₃]
  norm_cast
  push_cast
  linear_combination 2 * h₁ + 2 * h₂

end GaloisThetaSystem

end Reduction24

end

section

open ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Matrix

variable {g k q q' r n : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {L : AddSubgroup (RationalCoordinatePair (Fin g))}
    {F F' F'' G G' : RealCoordinatePair (Fin g) → ℂ}
  {Γ : Subgroup (RingAut ℂ)} {X : GaloisThetaSystem g k Γ} {σ τ : Γ} {a a' t t' : RationalCoordinatePair (Fin g)}

def IsIntegralDualVector (L : AddSubgroup (RationalCoordinatePair (Fin g))) (q : ℕ) (t : RationalCoordinatePair (Fin g)) : Prop :=
  ∀ l ∈ L, ∃ z : ℤ, q * rationalSymplecticPairing t l = z

def latticeSectionSpace (Ω : Matrix (Fin g) (Fin g) ℂ) (L : AddSubgroup (RationalCoordinatePair (Fin g))) (q : ℕ) :
    Submodule ℂ (RealCoordinatePair (Fin g) → ℂ) where
  carrier := {F | IsPeriodicThetaForm Ω L q F}
  add_mem' h h' := ⟨h.1.add h'.1, fun l hl => funext fun x =>
    (mul_add _ _ _).trans (congrArg₂ (· + ·) (congrFun (h.2 l hl) x) (congrFun (h'.2 l hl) x))⟩
  zero_mem' := ⟨⟨0, differentiable_const 0, fun _ => (mul_zero _).symm⟩, fun _ _ => funext fun _ =>
    mul_zero _⟩
  smul_mem' c _ h := ⟨h.1.smul c, fun l hl => funext fun x =>
    (mul_left_comm _ _ _).trans (congrArg (c * ·) (congrFun (h.2 l hl) x))⟩

theorem IsPeriodicThetaForm.mul (h : IsPeriodicThetaForm Ω L q F) (h' : IsPeriodicThetaForm Ω L q' G) :
    IsPeriodicThetaForm Ω L (q + q') (F * G) := by
  obtain ⟨⟨f, hf, e⟩, p⟩ := h
  obtain ⟨⟨f', hf', e'⟩, p'⟩ := h'
  refine ⟨⟨f * f', hf.mul hf', fun x => ?_⟩, fun l hl => funext fun x => ?_⟩
  · simp only [Pi.mul_apply, e, e', Nat.cast_add, Complex.ofReal_add, add_mul, exp_pi_i_add]
    ring
  · rw [Pi.mul_apply, ← congrFun (p l hl) x, ← congrFun (p' l hl) x]
    simp only [twisted_translate, Pi.mul_apply, Nat.cast_add, Complex.ofReal_add, add_mul, exp_pi_i_add]
    ring

theorem IsPeriodicThetaForm.translatedTheta (hPeriod12 : IsPeriodMatrix Ω) (h : IsPeriodicThetaForm Ω L q F)
    (ht : IsIntegralDualVector L q t) :
    IsPeriodicThetaForm Ω L q (twisted_translate q (rationalToRealPair t) F) := by
  refine ⟨h.1.twisted_translate hPeriod12 _, fun l hl => ?_⟩
  obtain ⟨z, hz⟩ := ht l hl
  conv_rhs => rw [← h.2 l hl]
  rw [twisted_translate_comp, twisted_translate_comp, add_comm,
    symp_rat_to_real, symp_rat_to_real, rat_symp_skew2 l]
  refine congrArg (· • _) (exp_pi_i_eq_of_add_two_int z ?_)
  have : (q : ℂ) * (rationalSymplecticPairing t l : ℚ) = z := by exact_mod_cast hz
  push_cast
  linear_combination 2 * this

theorem eq_zero_of_vanishing_rational (hOmega9 : IsPeriodMatrix Ω) {c : ℝ} (h : IsThetaForm Ω c F)
    (z : ∀ a, F (rationalToRealPair a) = 0) : F = 0 := by
  exact h.continuous2.ext_on dense_torsion_pairs continuous_zero fun x hx =>
    (exists_rat_preimage_of_is_rat hx).elim fun a e => e ▸ z a

theorem uniformCoordIndex_ne_zero (hPeriod12 : IsPeriodMatrix Ω) (r₀ : r ≠ 0) (t : RationalCoordinatePair (Fin g)) :
    coordinate10 Ω r t ≠ 0 := by
  refine fun e => hPeriod12.theta_ne_zero (funext fun x => ?_)
  have := congrFun e ((r : ℝ)⁻¹ • (x - rationalToRealPair t))
  rw [coordinate10, smul_inv_smul₀ (Nat.cast_ne_zero.2 r₀), twisted_translate, sub_add_cancel] at this
  exact (mul_eq_zero.1 this).resolve_left (exp_pi_i_ne_zero _)

theorem isThetaForm_comp_smul {c : ℝ} (h : IsThetaForm Ω c F) (s : ℝ) :
    IsThetaForm Ω (s ^ 2 * c) fun x => F (s • x) := by
  obtain ⟨f, hf, e⟩ := h
  have cast (v : Fin g → ℝ) : complexifyVector (s • v) = (s : ℂ) • complexifyVector v :=
    funext fun i => by simp [complexifyVector]
  refine ⟨fun z => f ((s : ℂ) • z), by fun_prop, fun x => ?_⟩
  have p : periodMap Ω (s • x) = (s : ℂ) • periodMap Ω x := by
    simp only [periodMap, Prod.smul_fst, Prod.smul_snd, cast, mulVec_smul, smul_add]
  simp only [e, p, Prod.smul_fst, cast, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  congr 2
  push_cast
  ring

theorem translate_scaled_argument2 (c s : ℝ) (b : RealCoordinatePair (Fin g)) (F : RealCoordinatePair (Fin g) → ℂ) :
    (twisted_translate (s ^ 2 * c) b fun x => F (s • x)) = fun x =>
      twisted_translate c (s • b) F (s • x) := by
  funext x
  rw [twisted_translate, twisted_translate, smul_add, symplectic_smul_left, symplectic_smul_right]
  congr 2
  push_cast
  ring

private theorem translate_nat_scaled_argument2 (a : RationalCoordinatePair (Fin g)) (G : RealCoordinatePair (Fin g) → ℂ) :
    (twisted_translate (r ^ 2 : ℕ) (rationalToRealPair a) fun x => G ((r : ℝ) • x)) = fun x =>
      twisted_translate 1 (rationalToRealPair (r • a)) G ((r : ℝ) • x) := by
  rw [rat_to_real_nsmul, ← translate_scaled_argument2, mul_one, Nat.cast_pow]

private theorem exists_rescaled_thetaForm (r₀ : r ≠ 0) (h : IsThetaForm Ω (r ^ 2 : ℕ) F) :
    ∃ G, IsThetaForm Ω 1 G ∧ F = fun x => G ((r : ℝ) • x) := by
  have z : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 r₀
  refine ⟨fun x => F ((r : ℝ)⁻¹ • x), ?_, funext fun x => congrArg F (inv_smul_smul₀ z x).symm⟩
  simpa [z] using isThetaForm_comp_smul h (r : ℝ)⁻¹

private theorem eq_of_comp_smul_eq (r₀ : r ≠ 0) (h : (fun x => F ((r : ℝ) • x)) = fun x =>
    G ((r : ℝ) • x)) :
    F = G :=
  funext fun x => by
    simpa [smul_inv_smul₀ (Nat.cast_ne_zero.2 r₀ : (r : ℝ) ≠ 0)] using congrFun h ((r : ℝ)⁻¹ • x)

theorem translate_scaled_theta2 (a t : RationalCoordinatePair (Fin g)) :
    twisted_translate (r ^ 2 : ℕ) (rationalToRealPair a) (coordinate10 Ω r t) =
    expPiI (rationalSymplecticPairing t (r • a) : ℚ) • coordinate10 Ω r (r • a + t) := by
  refine (translate_nat_scaled_argument2 a _).trans (funext fun x => ?_)
  simp [twisted_translate_comp, symp_rat_to_real, coordinate10, rat_to_real_add]

theorem exists_eq_smul_of_invariant (hPeriod12 : IsPeriodMatrix Ω) (r₀ : r ≠ 0) (h : IsThetaForm Ω
    (r ^ 2 : ℕ) F) (e : ∀ a, r • a ∈ integerLattice2 _ →
    twisted_translate (r ^ 2 : ℕ) (rationalToRealPair a) F = expPiI ((r • a).1 ⬝ᵥ (r • a).2 : ℚ) • F) :
      ∃ d : ℂ, F = d • coordinate10 Ω r 0 := by
  obtain ⟨G, hG, rfl⟩ := exists_rescaled_thetaForm r₀ h
  refine (hPeriod12.exists_smul_theta_of_level_one hG fun l => eq_of_comp_smul_eq r₀ ?_).imp fun d hd =>
    funext fun x => by
    simp [hd, coordinate10, twisted_translate, rat_to_real_zero, symplecticPairing3, expPiI]
  have := e ((r : ℚ)⁻¹ • intPairToRat2 l) ((nsmul_inv_nat_cast_smul r₀ _).symm ▸ int_pair_mem_integral_lattice l)
  rw [translate_nat_scaled_argument2, nsmul_inv_nat_cast_smul r₀, rat_to_real_int_pair] at this
  rw [this, ← exp_pi_i_int]
  exact congrArg (expPiI · • _) (by simp [intPairToRat2, dotProduct])

theorem translate_theta_of_integral_multiple2 (hPeriod12 : IsPeriodMatrix Ω) (ha : r • a ∈ integerLattice2 _)
    (t : RationalCoordinatePair (Fin g)) : twisted_translate (r ^ 2 : ℕ) (rationalToRealPair a) (coordinate10 Ω r t) =
    expPiI ((r • a).1 ⬝ᵥ (r • a).2 + 2 * rationalSymplecticPairing t (r • a) : ℚ) • coordinate10 Ω r t := by
  obtain ⟨l, hl⟩ := mem_integral_lattice_iff_int_pair.1 ha
  have := twisted_translate_comp 1 (rationalToRealPair t) (rationalToRealPair (intPairToRat2 l))
    (theta7 Ω)
  rw [rat_to_real_int_pair, hPeriod12.theta_lattice_translation, ← rat_to_real_int_pair,
    twisted_translate_smul, ← exp_pi_i_int, add_comm, ← rat_to_real_add,
    symp_rat_to_real, rat_symp_skew2] at this
  rw [translate_scaled_theta2, hl]
  funext x
  have e := congrFun this ((r : ℝ) • x)
  simp only [Pi.smul_apply, smul_eq_mul, coordinate10] at e ⊢
  rw [Rat.cast_add, exp_pi_i_add, show (((intPairToRat2 l).1 ⬝ᵥ (intPairToRat2 l).2 : ℚ) : ℂ) =
    (l.1 ⬝ᵥ l.2 : ℤ) by
    simp [intPairToRat2, dotProduct], mul_right_comm, e, mul_right_comm, ← exp_pi_i_add]
  congr 2
  push_cast
  ring

private theorem translate_theta_of_even_scale2 (hPeriod12 : IsPeriodMatrix Ω) (hr : Even r)
    (ha : a ∈ integerLattice2 _) (t : RationalCoordinatePair (Fin g)) :
    twisted_translate (r ^ 2 : ℕ) (rationalToRealPair a) (coordinate10 Ω r t) = expPiI
      ((2 * (r * rationalSymplecticPairing t a : ℚ) : ℝ) : ℂ) • coordinate10 Ω r t := by
  rw [translate_theta_of_integral_multiple2 hPeriod12 (nsmul_mem ha r), rat_symp_nsmul_right]
  obtain ⟨l, rfl⟩ := mem_integral_lattice_iff_int_pair.1 ha
  obtain ⟨s, rfl⟩ := hr
  refine congrArg (· • _) (exp_pi_i_eq_of_add_two_int (2 * s ^ 2 * (l.1 ⬝ᵥ l.2)) ?_)
  have : (((intPairToRat2 l).1 ⬝ᵥ (intPairToRat2 l).2 : ℚ) : ℂ) = (l.1 ⬝ᵥ l.2 : ℤ) := by
    simp [intPairToRat2, dotProduct]
  rw [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, nsmul_eq_mul, nsmul_eq_mul,
    Int.cast_mul, ← this]
  push_cast
  ring

namespace GaloisThetaSystem

theorem scaled_theta_is_lattice_section (hr : Even r) (ht : IsIntegralDualVector X.lattice r t) :
    IsPeriodicThetaForm X.Ω X.lattice (r ^ 2) (coordinate10 X.Ω r t) := by
  have := isThetaForm_comp_smul (X.isPeriodMatrix.theta_is_theta_form.twisted_translate X.isPeriodMatrix
    (rationalToRealPair t)) r
  rw [mul_one, ← Nat.cast_pow] at this
  refine ⟨this, fun l hl => ?_⟩
  obtain ⟨z, hz⟩ := ht l hl
  rw [translate_theta_of_even_scale2 X.isPeriodMatrix hr (X.le hl), hz, exp_pi_i_eq_of_add_two_int (t := 0) z (by simp)]
  simp [expPiI]

private theorem twisted_translate_lattice_eq_self (r₀ : r ≠ 0) (h : IsPeriodicThetaForm X.Ω X.lattice (r ^ 2) fun x =>
    G ((r : ℝ) • x)) (l) :
    twisted_translate 1 (((r * k : ℕ) : ℝ) • integerToRealPair l) G = G := eq_of_comp_smul_eq r₀ (by
  rw [← h.2 _ (X.exponent _ (int_pair_mem_integral_lattice l)), translate_nat_scaled_argument2, smul_smul, rat_to_real_nsmul,
    rat_to_real_int_pair])

theorem exists_translate_decomposition (r₀ : r ≠ 0) (hr : Even r) (h : IsPeriodicThetaForm X.Ω X.lattice (r ^ 2) F) :
    ∃ c : BoundedCoordinatePair (Fin g) (r * k) → ℂ, (∀ b, ¬ IsIntegralDualVector X.lattice r (boundedToRationalPair b) →
      c b = 0) ∧
      F = ∑ b, c b • coordinate10 X.Ω r (boundedToRationalPair b) ∧ ∀ b,
        ∃ u : BoundedCoordinatePair (Fin g) (r * k) → ℚ, ((r * k) ^ (2 * g) : ℕ) • c b •
        coordinate10 X.Ω r (boundedToRationalPair b) = ∑ l,
          expPiI (u l) • twisted_translate (r ^ 2 : ℕ) (rationalToRealPair (k • boundedToRationalPair l)) F := by
  obtain ⟨G, hG, rfl⟩ := exists_rescaled_thetaForm r₀ h.1
  have := NeZero.mk (mul_ne_zero r₀ X.ne_zero)
  choose c hc using torsion_fourier_sum_eq_smul_theta X.isPeriodMatrix (hr.mul_right k) hG (twisted_translate_lattice_eq_self r₀ h)
  have card : Fintype.card (BoundedCoordinatePair (Fin g) (r * k)) = (r * k) ^ (2 * g) := by
    simp [two_mul, pow_add]
  have z : (((r * k) ^ (2 * g) : ℕ) : ℂ) ≠ 0 := NeZero.ne _
  have vector (l : BoundedCoordinatePair (Fin g) (r * k)) :
    r • k • boundedToRationalPair l = intPairToRat2 (integerRepresentatives l) := rat_to_real_injective (by
    rw [smul_smul, rat_to_real_nsmul, rat_to_real_bounded_pair,
      torsion_point_eq_inv_smul_lattice, smul_inv_smul₀ (NeZero.ne _), rat_to_real_int_pair])
  have part (b) :
    ∃ u : BoundedCoordinatePair (Fin g) (r * k) → ℚ, c b • coordinate10 X.Ω r (boundedToRationalPair b) =
      ∑ l, expPiI (u l) • twisted_translate (r ^ 2 : ℕ) (rationalToRealPair (k • boundedToRationalPair l))
        fun x => G ((r : ℝ) • x) := by
    refine ⟨fun l => -2 * rationalSymplecticPairing (boundedToRationalPair b) (intPairToRat2 (integerRepresentatives l)) +
      ((integerRepresentatives l).1 ⬝ᵥ (integerRepresentatives l).2 : ℤ), funext fun x =>
      (rat_to_real_bounded_pair b ▸ congrFun (hc b).symm ((r : ℝ) • x) :).trans ?_⟩
    simp only [torsionFourierSum, signedLatticeTranslate, translate_nat_scaled_argument2, vector, ← rat_to_real_int_pair,
      ← rat_to_real_bounded_pair, symp_rat_to_real, Finset.sum_apply,
      Pi.smul_apply,
      smul_eq_mul, Rat.cast_add, exp_pi_i_add, Rat.cast_intCast, exp_pi_i_int, mul_assoc]
    simp
  refine ⟨fun b => (((r * k) ^ (2 * g) : ℕ) : ℂ)⁻¹ * c b, fun b nd =>
    mul_eq_zero_of_right _ (by_contra fun c₀ =>
    nd fun l hl => ?_), funext fun x => ?_, fun b => (part b).imp fun u e => ?_⟩
  · obtain ⟨u, e⟩ := part b
    have m : coordinate10 X.Ω r (boundedToRationalPair b) ∈ latticeSectionSpace X.Ω X.lattice (r ^ 2) :=
      (Submodule.smul_mem_iff _ c₀).1
      (e ▸ Submodule.sum_mem _ fun a _ =>
        Submodule.smul_mem _ _ (h.translatedTheta X.isPeriodMatrix fun y hy => by
        obtain ⟨z, hz⟩ := Reduction24.rat_symp_integral_of_mem_lattice (int_pair_mem_integral_lattice (integerRepresentatives a)) (X.le hy)
        exact ⟨r * z, by rw [Int.cast_mul, ← hz, ← vector, rat_symp_nsmul_left r]; push_cast; ring⟩))
    obtain ⟨w, hw⟩ :=
      is_integer_of_exp_two_pi_i_eq_one (smul_left_injective ℂ (uniformCoordIndex_ne_zero X.isPeriodMatrix r₀
      (boundedToRationalPair b))
      (((translate_theta_of_even_scale2 X.isPeriodMatrix hr (X.le hl) _).symm.trans (m.2 l hl)).trans
        (one_smul _ _).symm))
    exact ⟨w, by exact_mod_cast hw⟩
  · have := congrFun (sum_torsion_fourier_sum (m := r * k) (F := G)) ((r : ℝ) • x)
    simp only [hc, card, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, coordinate10,
      rat_to_real_bounded_pair, mul_assoc, ← Finset.mul_sum, this,
      inv_mul_cancel_left₀ z]
  · rw [← e, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_inv_cancel_left₀ z]

theorem eq_zero_of_vanishes_on_torsion (r₀ : r ≠ 0) (hr : Even r) (h : IsPeriodicThetaForm X.Ω X.lattice (r ^ 2) F)
    (z : ∀ a, (r ^ 2 * k ^ 2) • a ∈ X.lattice → F (rationalToRealPair a) = 0) : F = 0 := by
  obtain ⟨G, hG, rfl⟩ := exists_rescaled_thetaForm r₀ h.1
  have m₀ := mul_ne_zero r₀ X.ne_zero
  obtain rfl : G = 0 := by_contra fun G₀ => by
    obtain ⟨l, hl⟩ :=
      PeriodicThetaForm.exists_nonzero_torsion_eval (k := 1) ⟨by simpa using hG, by simpa using twisted_translate_lattice_eq_self r₀ h⟩
      X.isPeriodMatrix (hr.mul_right k) m₀ (by simp) G₀
    have := z ((r : ℚ)⁻¹ • ((r * k : ℕ) : ℚ)⁻¹ • intPairToRat2 l) (by
      rw [show r ^ 2 * k ^ 2 = k * (r * k * r) by
        ring, mul_smul, mul_smul, nsmul_inv_nat_cast_smul r₀, nsmul_inv_nat_cast_smul m₀]
      exact X.exponent _ (int_pair_mem_integral_lattice l))
    beta_reduce at this
    rw [← rat_to_real_nsmul, nsmul_inv_nat_cast_smul r₀, rat_to_real_smul, rat_to_real_int_pair, Rat.cast_inv,
      Rat.cast_natCast] at this
    exact hl this
  rfl

end GaloisThetaSystem

end Reduction24

end
