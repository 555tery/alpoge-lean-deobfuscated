/- Reading edition
Uses reduction of theta values to extend inertia fixation of 32-torsion to prime-to-p
torsion and derives the reduction hypothesis from fixation of all 2-power torsion.
-/

import P.ExplicitBounds.T.ThetaModelsAndTwoPrimaryInertia
import P.ExplicitBounds.Q.QuarticThetaBoundsAndReduction
import P.ExplicitBounds.T.ThetaCoordinatesSeparateTorsion
import P.Periods.F.FinitePeriodCertificateTests
import P.Periods.T.ThetaSectionsAndTorsionNonvanishing

section

open ArithBounds.IsArithmeticSubgroup ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Matrix

def firstTorsionDigit (s g L i : ℕ) : ℕ := L / s ^ g / s ^ i % s

def secondTorsionDigit (s g L i : ℕ) : ℕ := L % s ^ g / s ^ i % s

def encodeTorsionDigits (s g : ℕ) (f f' : ℕ → ℕ) : ℕ :=
  ((List.range g).map fun i => f' i * s ^ i).sum + s ^ g * ((List.range g).map fun i =>
    f i * s ^ i).sum

def ThetaTableEntryRelation (g N M : ℕ) {R : Type} [CommRing R] (ζ : R) (W : ℕ → ℕ → R) (L B : ℕ) : Prop :=
  let u := fun i => M / N * firstTorsionDigit N g B i
  let u' := fun i => M / N * secondTorsionDigit N g B i
  let l := firstTorsionDigit (N * M) g L
  let l' := secondTorsionDigit (N * M) g L
  W L B * ζ ^ ((List.range g).map fun i =>
    u' i * l i + M * ((l i + u i) / M * ((l' i + u' i) % M))).sum =
    ζ ^ ((List.range g).map fun i => u i * l' i + M ^ 2 * ((l i + u i) / M * ((l' i + u' i) / M)) +
      M * ((l' i + u' i) / M * ((l i + u i) % M))).sum *
        W (encodeTorsionDigits (N * M) g (fun i => (l i + u i) % M) fun i => (l' i + u' i) % M) 0

variable {g N M s : ℕ}

private theorem list_sum_range_eq_fin_sum (f : ℕ → ℕ) : ((List.range g).map f).sum = ∑ i : Fin g, f i :=
  Finset.sum_range f

theorem torsionDigits_torsionPairIndex (b : BoundedCoordinatePair (Fin g) s) (i : Fin g) :
    firstTorsionDigit s g (encodeCoordinatePair b) i = b.1 i ∧
      secondTorsionDigit s g (encodeCoordinatePair b) i = b.2 i :=
  ⟨congrArg (fun c : BoundedCoordinatePair (Fin g) s =>
    (c.1 i : ℕ)) ((oddChar.characteristicEquivFin g s).symm_apply_apply b),
    congrArg (fun c : BoundedCoordinatePair (Fin g) s =>
      (c.2 i : ℕ)) ((oddChar.characteristicEquivFin g s).symm_apply_apply b)⟩

theorem encodeTorsionDigits_eq_torsionPairIndex {f f' : ℕ → ℕ} (b : BoundedCoordinatePair (Fin g) s) (h : ∀ i : Fin g, f i = b.1 i ∧
    f' i = b.2 i) :
    encodeTorsionDigits s g f f' = encodeCoordinatePair b := by
  simp [encodeTorsionDigits, list_sum_range_eq_fin_sum, encodeCoordinatePair, h]

theorem table_iff_theta_eq [NeZero M] (hM : N ∣ M) {Ω : Matrix (Fin g) (Fin g) ℂ} (h : IsPeriodMatrix Ω)
    {W : ℕ → ℕ → ℂ}
    (firstVariableCoeff : ∀ r : BoundedCoordinatePair (Fin g) M,
      thetaNullValue M Ω r = W (encodeTorsionDigits (N * M) g (firstTorsionDigit M g (encodeCoordinatePair r))
      (secondTorsionDigit M g (encodeCoordinatePair r))) 0) (l : BoundedCoordinatePair (Fin g) (N * M))
        (b : BoundedCoordinatePair (Fin g) N) :
    ThetaTableEntryRelation g N M (expPiI (1 / M ^ 2)) W (encodeCoordinatePair l) (encodeCoordinatePair b) ↔
      thetaCoordinate2 N Ω (scaledLatticePoint M (integerRepresentatives l)) b = W (encodeCoordinatePair l)
        (encodeCoordinatePair b) := by
  obtain ⟨j, hj⟩ := hM
  have N₀ : N ≠ 0 := left_ne_zero_of_mul (hj ▸ NeZero.ne M)
  have N₁ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have M₁ : (M : ℝ) ≠ 0 := NeZero.ne _
  have M₂ : (M : ℂ) ≠ 0 := NeZero.ne _
  have d : M / N = j := by rw [hj, Nat.mul_div_cancel_left _ N₀.bot_lt]
  let r : BoundedCoordinatePair (Fin g) M :=
    (fun i => Fin.ofNat M (l.1 i + j * b.1 i), fun i => Fin.ofNat M (l.2 i + j * b.2 i))
  let q : (Fin g → ℤ) × (Fin g → ℤ) :=
    (fun i => ((l.1 i + j * b.1 i) / M : ℕ), fun i => ((l.2 i + j * b.2 i) / M : ℕ))
  have hRatioEq (c : ℕ) : (c : ℝ) / N = j * c / M := by
    rw [div_eq_div_iff N₁ M₁, hj]
    push_cast
    ring
  have one (a c : ℕ) :
    (M : ℝ)⁻¹ * ((a : ℤ) : ℝ) + c / N = ((a + j * c) % M : ℕ) / M +
    (((a + j * c) / M : ℕ) : ℤ) := by
    have : (((a + j * c) % M : ℕ) : ℝ) + M * ((a + j * c) / M : ℕ) = a + j * c := by
      exact_mod_cast Nat.mod_add_div _ M
    rw [hRatioEq, Int.cast_natCast, Int.cast_natCast]
    field_simp
    linarith
  have e : scaledLatticePoint M (integerRepresentatives l) + boundedToRealPair b = boundedToRealPair r + integerToRealPair
    q := Prod.ext (funext fun i => one _ _) (funext fun i => one _ _)
  have power (n : ℕ) (t : ℂ) : expPiI t ^ n = expPiI (n * t) := by
    rw [expPiI, expPiI, ← Complex.exp_nat_mul, mul_left_comm]
  have col := firstVariableCoeff r
  simp only [encodeTorsionDigits, list_sum_range_eq_fin_sum, torsionDigits_torsionPairIndex] at col
  simp only [ThetaTableEntryRelation, encodeTorsionDigits, list_sum_range_eq_fin_sum, torsionDigits_torsionPairIndex, d]
  erw [← col]
  rw [eq_comm, ← div_eq_iff (pow_ne_zero _ (exp_pi_i_ne_zero _))]
  refine iff_of_eq (congrArg (· = _) ?_)
  rw [div_eq_iff (pow_ne_zero _ (exp_pi_i_ne_zero _)), theta_coord_eq_translate h, twisted_translate, e,
    theta_add_integral_pair h, ← exp_pi_i_int, ← exp_pi_i_add, ← mul_assoc,
    ← exp_pi_i_add, mul_right_comm, power, power, ← exp_pi_i_add, thetaNullValue]
  congr 2
  simp only [symplecticPairing3, dotProduct, boundedToRealPair, hRatioEq, scaledLatticePoint, integerToRealPair,
    integerRepresentatives, q, r, Fin.val_ofNat, Prod.smul_fst, Prod.smul_snd,
    Pi.smul_apply, smul_eq_mul, Int.cast_natCast, Nat.cast_sum, Int.cast_sum, Int.cast_mul,
      Complex.ofReal_sub,
    Complex.ofReal_sum, Complex.ofReal_one, one_mul, Finset.sum_mul, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  generalize (l.1 i + j * b.1 i) / M = a, (l.2 i + j * b.2 i) / M = a', (l.1 i + j * b.1 i) % M = c,
    (l.2 i + j * b.2 i) % M = c'
  push_cast
  field_simp
  ring

theorem isPrimitiveRoot_iff_exists_embedding2 [NeZero M] {ζ : AlgebraicClosureRat} :
    IsPrimitiveRoot ζ (2 * M ^ 2) ↔ ∃ e : AlgebraicClosureRat →+* ℂ, e ζ = expPiI (1 / M ^ 2) := by
  have M₂ : (M : ℂ) ≠ 0 := NeZero.ne _
  have p : IsPrimitiveRoot (expPiI (1 / M ^ 2)) (2 * M ^ 2) := by
    convert Complex.isPrimitiveRoot_exp _ (NeZero.ne (2 * M ^ 2)) using 1
    rw [expPiI]
    congr 1
    push_cast
    field_simp
  refine ⟨fun h => ?_, fun ⟨e, h⟩ => (h ▸ p).of_map_of_injective e.injective⟩
  have : Algebra.IsAlgebraic ℚ AlgebraicClosureRat := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨e, he⟩ :=
    (Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly (F := ℚ) ℂ ζ).ge (Polynomial.mem_rootSet.2
    ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral ζ), by
      rw [← Polynomial.cyclotomic_eq_minpoly_rat h (NeZero.pos _),
        Polynomial.cyclotomic_eq_minpoly_rat p (NeZero.pos _), minpoly.aeval]⟩)
  exact ⟨e, he⟩

end Reduction24

end

section

open ArithBounds.AbelianVariety2 ArithBounds.Embedding6 ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Matrix Polynomial

theorem exists_padic_theta_model {L : AlgebraicIntermediateField} [NumberField L] {e E g} (X : AlgebraicThetaModel L e E (Fin g))
    {p : ℕ} [Fact p.Prime] {ε : RationalAlgebraicClosure →+* PadicAlgCl p} (t : p ≠ 2)
    {r : ℕ} (r₀ : r ≠ 0) (hEightDvd : 8 ∣ r) (u : oddChar.HasPadicMaximalSupport ε fun b : BoundedCoordinatePair (Fin g) r =>
      X.θ (boundedToRationalPair b)) :
    ∃ (F : Type) (_ : Field F) (_ : CharP F p) (E' : ℚ → F) (θ' : RationalCoordinatePair (Fin g) → F),
      oddChar.QuarticThetaLaws E' θ' ∧
      hasNonvanishingTorsionShift 2 θ' ∧ hasPrimitiveCharacterValues E' ∧ ∀ τ q, q ≠ 0 → IsResiduePowerAction ε q τ.1 →
        FixesTorsion2 X.Φ τ 32 → ∀ a a' : RationalCoordinatePair (Fin g), X.Φ τ a = a' →
        ∃ c, ∀ b, rationalThetaCoordinates 4 E' θ' a b ^ q = c * rationalThetaCoordinates 4 E' θ' a' b := by
  have h := oddChar.quartic_laws_of_complex_realization X.thetaRelation
  obtain ⟨R, F, _, _, _, ρ, -, hR, hρ, -⟩ := exists_residue_map_with_surjective_integers ε
  obtain ⟨m, ϑ, m0, hθ, selectByKeyOrder⟩ := oddChar.exists_normalization_with_support hR hρ t h hEightDvd r₀ u
  let w (s : ℚ) : R := ⟨E s, (hR _).2 (oddChar.padic_norm_character_eq_one h s).le⟩
  have k := oddChar.quartic_laws_reduce ρ h (e := w) m0 (fun _ => rfl) hθ
  have t' := oddChar.two_ne_zero_of_odd_characteristic (F := F) t
  have s := k.dyadic_nonvanishing_of_support t' hEightDvd r₀ selectByKeyOrder
  have un {x : R} : ρ x ≠ 0 ↔ ‖ε x‖ = 1 := by
    rw [Ne, hρ, not_lt, ((hR _).1 x.2).ge_iff_eq]
  have k' : oddChar.QuarticThetaLaws (fun s => ε (E s)) fun a => ε (ϑ a) :=
    oddChar.quartic_laws_reduce (ε.comp R.subtype) h (e := w) m0 (fun _ => rfl) hθ
  have two : ‖(2 : PadicAlgCl p)‖ = 1 := by
    rw [← map_ofNat (ε.comp R.subtype) 2]
    exact (un (x := 2)).1 ((map_ofNat ρ 2).trans_ne t')
  have ne (a) : ∃ b : BoundedCoordinatePair (Fin g) 4, ε (ϑ (a + boundedToRationalPair b)) ≠ 0 := by
    obtain ⟨b, o⟩ :=
      Function.ne_iff.1 (X.thetaRelation.sg.theta_coordinates_ne_zero (m := 4) (by
        decide) four_ne_zero (rationalToRealPair ((4 : ℚ)⁻¹ • a)))
    rw [Abelian2.theta_coordinates_four_eq_scaled X.thetaRelation, rationalThetaCoordinates, show 4 • (4 : ℚ)⁻¹ • a = a by
      module, hθ] at o
    exact ⟨b, fun z => o (by simp [(map_eq_zero ε).1 z])⟩
  have s' := oddChar.two_torsion_nonvanishing_of_dyadic k t' s fun a => by
    obtain ⟨b, o⟩ :=
      oddChar.exists_unit_norm_four_torsion_shift k' two (oddChar.padic_norm_character_eq_one h) (fun a =>
      (hR _).1 (ϑ a).2)
      (fun a d => (s a d).imp fun b o => ⟨o.1, un.1 o.2⟩) ne a
    exact ⟨b, un.2 o⟩
  refine ⟨F, _, inferInstance, _, _, k, s', fun m hm => ?_, fun τ q q₀ f fx a a' u => ?_⟩
  · have m0 : m ≠ 0 := by
      rintro rfl
      simp at hm
    have : NeZero (m : F) := ⟨hm⟩
    have p1 : IsPrimitiveRoot (w (2 / m)) m := by
      refine IsPrimitiveRoot.of_map_of_injective (f := e.comp R.subtype) ?_
        (e.injective.comp Subtype.val_injective)
      convert Complex.isPrimitiveRoot_exp m m0 using 1
      change e (E _) = _
      rw [X.thetaRelation.ex, expPiI]
      congr 1
      push_cast
      ring
    rw [← isRoot_cyclotomic_iff, ← map_cyclotomic m ρ]
    exact (p1.isRoot_cyclotomic (Nat.pos_of_ne_zero m0)).map
  obtain ⟨x, v, v'⟩ : ∃ x : RationalCoordinatePair (Fin g) → BoundedCoordinatePair (Fin g) 4 → R,
      (∀ a b, rationalThetaCoordinates 4 (fun s => ρ (w s)) (fun a => ρ (ϑ a)) a b = ρ (x a b)) ∧ ∀ a b,
        rationalThetaCoordinates 4 E X.θ a b = m * x a b :=
    ⟨fun a b => w (rationalSymplecticPairing (boundedToRationalPair b) (4 • a)) * ϑ (4 • a + boundedToRationalPair b),
      fun a b => (map_mul ρ _ _).symm, fun a b => by
      rw [rationalThetaCoordinates, hθ, mul_left_comm, MulMemClass.coe_mul]⟩
  obtain ⟨y, hy⟩ := oddChar.galois_theta_four_proportional X fx u
  simp only [v]
  refine (oddChar.residue_power_proportional hR hρ q₀ f (κ := y * m / τ.1 m) (fun b => ?_) (by
    simpa only [v] using oddChar.exists_theta_four_coord_ne_zero k s' a)
    (by simpa only [v] using oddChar.exists_theta_four_coord_ne_zero k s' a')).imp fun _ => And.right
  have := hy b
  rw [v', v', map_mul] at this
  rw [div_mul_eq_mul_div, eq_div_iff ((_root_.map_ne_zero τ.1).2 m0), mul_comm, this, mul_assoc]

variable {L : AlgebraicIntermediateField} [NumberField L] {e : RationalAlgebraicClosure →+* ℂ} {E : ℚ →
    RationalAlgebraicClosure} {g p : ℕ} (X : AlgebraicThetaModel L e E (Fin g)) [Fact p.Prime]
  {ε : RationalAlgebraicClosure →+* PadicAlgCl p} (t : p ≠ 2) {r : ℕ} (r₀ : r ≠ 0) (hEightDvd : 8 ∣ r)
include t r₀ hEightDvd

theorem fixes_prime_to_p_of_fixes_32 (u : oddChar.HasPadicMaximalSupport ε fun b : BoundedCoordinatePair (Fin g) r =>
    X.θ (boundedToRationalPair b)) {τ} (f : IsResiduePowerAction ε 1 τ.1)
    (fx : FixesTorsion2 X.Φ τ 32) {N} (n : ¬ p ∣ N) : FixesTorsion2 X.Φ τ N := fun y o => by
  obtain ⟨F, _, _, E, θ, h, s, prim, k⟩ := exists_padic_theta_model X t r₀ hEightDvd u
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
  obtain ⟨a', e⟩ := QuotientAddGroup.mk_surjective (X.Φ τ a)
  obtain ⟨c, w⟩ := k τ 1 one_ne_zero f fx a a' e.symm
  exact e.symm.trans (oddChar.torsion_eq_of_theta_four_proportional h (oddChar.two_ne_zero_of_odd_characteristic t) s
    prim (mt (CharP.cast_eq_zero_iff F p N).1 n) (by
    rw [e, smul_sub, ← map_nsmul, o, map_zero, sub_zero]) (funext fun b =>
      (pow_one _).symm.trans (w b))).symm

theorem theta_reduction_of_fixes_two_power (u : ∀ τ : absoluteFixingGroup L, IsResiduePowerAction ε 1 τ.1 → ∀ j,
    FixesTorsion2 X.Φ τ (2 ^ j)) :
    oddChar.HasPadicMaximalSupport ε fun b : BoundedCoordinatePair (Fin g) r => X.θ (boundedToRationalPair b) := fun c => by
  obtain ⟨a, -, z, m⟩ :=
    exists_padic_theta_max_at_two_torsion X.thetaData2 X.thetaRelation (fun d =>
    t ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 d)) ε u
  obtain ⟨b, hb, q⟩ := (m (boundedToRationalPair c)).2
  obtain ⟨d, hd⟩ := exists_bounded_lattice_representative r₀ (c := boundedToRationalPair c + b) (by
    rw [smul_add]
    exact add_mem (nsmul_bounded_pair_mem_lattice r₀ c) (smul_mem_lattice_of_dvd
      (.trans (by decide) hEightDvd) hb))
  have := (oddChar.quartic_laws_of_complex_realization X.thetaRelation).hThetaRel2.hPeriodic18 (boundedToRationalPair d) _ hd
  rw [add_sub_cancel] at this
  rw [this, map_mul, norm_mul,
    oddChar.padic_norm_character_eq_one (oddChar.quartic_laws_of_complex_realization X.thetaRelation), one_mul] at q
  refine ⟨d, ?_, fun o => z (by simpa [o] using q.symm), fun d' => q ▸ (m _).1⟩
  convert sub_mem (smul_mem_lattice_of_dvd (by
    decide : 2 ∣ 4) hb) (nsmul_mem hd 4) using 1
  module

end Reduction24

end
