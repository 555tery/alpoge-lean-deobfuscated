/- Reading edition
Constructs compatible actions on rational characteristics modulo the integral lattice,
proves their invertibility, and uses families of conjugate theta functions to reduce
finite-index systems.
-/

import P.ExplicitBounds.T.ThetaPullbacksAndGaloisRealizations
import P.ExplicitBounds.S.SymplecticLatticesAndThetaActions
import P.Periods.G.GaloisRepresentationOnThetaSections
import P.Periods.B.BlockThetaProductsAndTorsionBounds

section

open ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Matrix Filter

variable {g : ℕ} {Ω Ω' : Matrix (Fin g) (Fin g) ℂ} {F : RealCoordinatePair (Fin g) →
    ℂ} {a a' l t : RationalCoordinatePair (Fin g)} {n : ℕ}

abbrev TorsionCharacteristics (g : ℕ) : Type := RationalCoordinatePair (Fin g) ⧸ integerLattice2 (Fin g)

def AffineCompatible (σ : RingAut ℂ) (u : AddMonoid.End (TorsionCharacteristics g)) (F F' : RealCoordinatePair (Fin g) → ℂ) :
    Prop :=
  ∀ n ≠ 0, ∀ a a', n • a ∈ integerLattice2 _ → MapsDivided u (2 * n) a a' →
    σ (F (rationalToRealPair a)) = F' (rationalToRealPair a')

def PairingCompatible (σ : RingAut ℂ) (u : AddMonoid.End (TorsionCharacteristics g)) : Prop :=
  ∀ n ≠ 0, ∀ a a' b b', n • a ∈ integerLattice2 _ → n • b ∈ integerLattice2 _ →
    MapsDivided u (2 * n) a a' → MapsDivided u (2 * n) b b' →
    σ (expPiI (rationalSymplecticPairing a b : ℚ)) = expPiI (rationalSymplecticPairing a' b' : ℚ)

theorem MapsDivided.smul_mem_lattice {u : AddMonoid.End (TorsionCharacteristics g)} {m : ℕ} (h : MapsDivided u m a a')
    (m₀ : m ≠ 0)
    (ha : n • a ∈ integerLattice2 _) : n • a' ∈ integerLattice2 _ := by
  have k : ∀ x : RationalCoordinatePair (Fin g),
    (n * m) • (((m : ℚ)⁻¹ • x : RationalCoordinatePair (Fin g)) : TorsionCharacteristics g) =
    (n • x : RationalCoordinatePair (Fin g)) := fun x => by
    rw [← QuotientAddGroup.mk_nsmul, mul_smul, ← Nat.cast_smul_eq_nsmul ℚ m,
      smul_inv_smul₀ (Nat.cast_ne_zero.2 m₀)]
  rw [← QuotientAddGroup.eq_zero_iff, ← k, ← show _ = _ from h, ← map_nsmul, k,
    (QuotientAddGroup.eq_zero_iff _).2 ha, map_zero]

theorem exists_label_symmetry (u : AddMonoid.End (TorsionCharacteristics g)) (n₀ : n ≠ 0) (a : RationalCoordinatePair (Fin g)) :
    ∃ a', MapsDivided u n a a' := by
  obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective (u ((n : ℚ)⁻¹ • a : RationalCoordinatePair (Fin g)))
  exact ⟨(n : ℚ) • x, by rw [MapsDivided, inv_smul_smul₀ (Nat.cast_ne_zero.2 n₀), hx]⟩

private theorem complex_sym_eq_rat_symp2 (a b : RationalCoordinatePair (Fin g)) :
    ((symplecticPairing3 (rationalToRealPair a) (rationalToRealPair b) : ℝ) : ℂ) = (rationalSymplecticPairing a b : ℚ) := by
  simp [symplecticPairing3, rationalSymplecticPairing, rationalToRealPair, dotProduct]

private theorem two_smul_rat_embedding (a : RationalCoordinatePair (Fin g)) :
    ((2 : ℕ) : ℝ) • rationalToRealPair a = rationalToRealPair (2 • a) := by
  ext <;> simp [rationalToRealPair]

private theorem rat_symp_nsmul_nsmul (c d : ℕ) (a b : RationalCoordinatePair (Fin g)) :
    rationalSymplecticPairing (c • a) (d • b) = c * d * rationalSymplecticPairing a b := by
  simp only [rationalSymplecticPairing, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul]
  ring

private theorem ex_eq_of_add_two_mul_int2 {x y : ℚ} (z : ℤ) (h : x = y + 2 * z) : expPiI x = expPiI y := by
  rw [h, Rat.cast_add, exp_pi_i_add, show ((2 * z : ℚ) : ℂ) = 2 * z by
    push_cast; rfl, exp_pi_i_two_mul_int, mul_one]

private theorem translate_witt_comp_rat2 (a b : RationalCoordinatePair (Fin g)) (F : RealCoordinatePair (Fin g) → ℂ) :
    twisted_translate 1 (rationalToRealPair a) (twisted_translate 1 (rationalToRealPair b) F) = expPiI
      (rationalSymplecticPairing b a : ℚ) • twisted_translate 1 (rationalToRealPair (a + b)) F := by
  rw [twisted_translate_comp, real_pair_cast_add, complex_sym_eq_rat_symp2,
    Complex.ofReal_one, one_mul]

private theorem translate_twice_lattice_eq_self (h : IsSignedThetaSection Ω (integerLattice2 _) F)
    (hl : l ∈ integerLattice2 _) : twisted_translate 1 (rationalToRealPair (2 • l)) F = F := by
  obtain ⟨ε, e, k⟩ := h.2 l hl
  have : twisted_translate 1 (rationalToRealPair l) (ε • F) = ε • twisted_translate 1 (rationalToRealPair l) F :=
    funext fun _ => mul_left_comm _ _ _
  have z : rationalSymplecticPairing l l = 0 := by linarith [rat_symp_skew2 l l]
  rw [two_nsmul, ← one_smul ℂ (twisted_translate _ _ _), ← exp_pi_i_zero, ← Rat.cast_zero, ← z,
    ← translate_witt_comp_rat2, k, this, k, smul_smul, ← sq,
    e, one_smul]

private theorem level_four_of_half_lattice_translate (hPeriod12 : IsPeriodMatrix Ω) (h : IsSignedThetaSection Ω
    (integerLattice2 _) F) (ht : 2 • t ∈ integerLattice2 _) :
    IsPeriodicThetaForm Ω (integerLattice2 _) (2 ^ 2) fun x =>
      twisted_translate 1 (rationalToRealPair t) F (((2 : ℕ) : ℝ) • x) := by
  refine ⟨?_, fun l hl => funext fun x => ?_⟩
  · obtain ⟨f, d, hf⟩ := h.1.twisted_translate hPeriod12 (rationalToRealPair t)
    refine ⟨fun z => f ((2 : ℂ) • z), by fun_prop, fun x => ?_⟩
    have c : ∀ y : Fin g → ℝ, complexifyVector (((2 : ℕ) : ℝ) • y) = (2 : ℂ) • complexifyVector y :=
      fun y => funext fun i => by simp [complexifyVector]
    have p : periodMap Ω (((2 : ℕ) : ℝ) • x) = (2 : ℂ) • periodMap Ω x := by
      rw [periodMap, periodMap, Prod.smul_fst, Prod.smul_snd, c, c, mulVec_smul, smul_add]
    beta_reduce
    rw [hf, p, Prod.smul_fst, c, smul_dotProduct, dotProduct_smul]
    congr 2
    simp only [smul_eq_mul]
    push_cast
    ring
  · obtain ⟨s, -, hs, -⟩ := lattice_pairing_and_dot_integral2 ht hl
    have : twisted_translate 1 (rationalToRealPair (2 • l)) (twisted_translate 1 (rationalToRealPair t) F) =
      twisted_translate 1 (rationalToRealPair t) F := by
      conv_rhs => rw [← translate_twice_lattice_eq_self h hl]
      rw [translate_witt_comp_rat2, translate_witt_comp_rat2, add_comm, ex_eq_of_add_two_mul_int2 s]
      have a := rat_symp_nsmul_nsmul 2 1 t l
      have b := rat_symp_nsmul_nsmul 1 2 t l
      rw [one_smul] at a b
      rw [rat_symp_skew2 (2 • l), ← hs, a, b]
      push_cast
      ring
    conv_rhs => rw [← this]
    rw [twisted_translate, twisted_translate, twisted_translate, twisted_translate, smul_add, two_smul_rat_embedding]
    congr 2
    rw [← two_smul_rat_embedding]
    simp only [symplecticPairing3, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul,
      smul_eq_mul]
    push_cast
    ring

private theorem exists_ultralimit_torsion_endomorphism (U : ℕ → RationalCoordinatePair (Fin g) →ₗ[ℚ] RationalCoordinatePair (Fin g)) (hU : ∀ N,
    ∀ l ∈ integerLattice2 _, U N l ∈ integerLattice2 _) :
    ∃ u : AddMonoid.End (TorsionCharacteristics g), ∀ n ≠ 0, ∀ a a', MapsDivided u n a a' →
      ∀ᶠ N in hyperfilter ℕ, ∃ l ∈ integerLattice2 _, a' = U N a + n • l := by
  let W (N) : TorsionCharacteristics g →+ TorsionCharacteristics g :=
    QuotientAddGroup.map _ _ (U N).toAddMonoidHom (hU N)
  choose u hu using fun y : TorsionCharacteristics g => show ∃ z, ∀ᶠ N in hyperfilter ℕ, W N y = z by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨m, m₀, hm⟩ := exists_nsmul_mem_lattice a
    obtain ⟨z, -, hz⟩ := ((hyperfilter ℕ).eventually_exists_mem_iff (P := fun z N => W N a = z)
      (torsion_finite_and_ncard_le (g := g) m₀).1).1 (.of_forall fun N =>
        ⟨_, show m • W N a = 0 by
        rw [← map_nsmul, ← QuotientAddGroup.mk_nsmul, (QuotientAddGroup.eq_zero_iff _).2 hm,
          map_zero], rfl⟩)
    exact ⟨z, hz⟩
  refine ⟨AddMonoidHom.mk' u fun x y => ?_, fun n n₀ a a' h =>
    (hu ((n : ℚ)⁻¹ • a : RationalCoordinatePair (Fin g))).mono fun N k => ?_⟩
  · obtain ⟨N, p, q, r⟩ := ((hu x).and ((hu y).and (hu (x + y)))).exists
    rw [← p, ← q, ← r, map_add]
  · refine ⟨_, QuotientAddGroup.eq_iff_sub_mem.1 (k.trans h).symm, ?_⟩
    change _ = _ + n • (_ - U N _)
    rw [map_smul, ← smul_sub, ← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 n₀),
      add_sub_cancel]

theorem exists_conjugate_period_matrix (hPeriod12 : IsPeriodMatrix Ω) (σ : RingAut ℂ) :
    ∃ Ω' u, IsPeriodMatrix Ω' ∧ PairingCompatible σ u ∧ ∀ t, 2 • t ∈ integerLattice2 _ →
    ∃ F', IsPeriodicThetaForm Ω' (integerLattice2 _) (2 ^ 2) F' ∧ AffineCompatible σ u (coordinate10 Ω 2 t) F' := by
  obtain ⟨Ω', F, s, sec, k⟩ := exists_conjugate_theta_realization hPeriod12 σ
  choose U keep hU using fun N : ℕ => k N.factorial N.factorial_ne_zero
  obtain ⟨u, hu⟩ := exists_ultralimit_torsion_endomorphism U keep
  have deep : ∀ a : RationalCoordinatePair (Fin g), ∀ᶠ N :
    ℕ in hyperfilter ℕ, N.factorial • a ∈ integerLattice2 _ := fun a => by
    obtain ⟨m, m₀, hm⟩ := exists_nsmul_mem_lattice a
    refine Nat.hyperfilter_le_atTop ((eventually_ge_atTop m).mono fun N h => ?_)
    obtain ⟨c, hc⟩ := Nat.dvd_factorial (Nat.pos_of_ne_zero m₀) h
    rw [hc, mul_nsmul]
    exact nsmul_mem hm c
  have int : ∀ N {n : ℕ} {a l}, n • a ∈ integerLattice2 _ → l ∈ integerLattice2 _ → ∃ z : ℤ,
    rationalSymplecticPairing ((2 * n) • l) (U N a) = 2 * z := by
    intro N n a l ha hl
    obtain ⟨z, -, hz, -⟩ := lattice_pairing_and_dot_integral2 hl (keep N _ ha)
    refine ⟨z, ?_⟩
    rw [← hz, map_nsmul, ← one_smul ℕ (U N a), rat_symp_nsmul_nsmul, one_smul, ← one_smul ℕ l, rat_symp_nsmul_nsmul,
      one_smul]
    push_cast
    ring
  refine ⟨Ω', u, s, fun n n₀ a a' b b' ha hb p q => ?_, fun t ht => ?_⟩
  · obtain ⟨N, ⟨⟨l, hl, rfl⟩, m, hm, rfl⟩, d, d'⟩ := (((hu _ (by positivity) _ _ p).and
      (hu _ (by positivity) _ _ q)).and ((deep a).and (deep b))).exists
    obtain ⟨x, hx⟩ := int N hb hl
    obtain ⟨y, hy⟩ := int N ha hm
    obtain ⟨z, -, hz, -⟩ := lattice_pairing_and_dot_integral2 hl hm
    have w := rat_symp_nsmul_nsmul (2 * n) (2 * n) l m
    rw [(hU N a d).2 b d', eq_comm]
    refine ex_eq_of_add_two_mul_int2 (x - y + 2 * n * n * z) ?_
    rw [rat_symp_skew2] at hy
    simp only [rational_pairing_eq_form, map_add, LinearMap.add_apply] at hx hy hz w ⊢
    push_cast at w ⊢
    rw [w, hx, hz]
    linear_combination -hy
  obtain ⟨t', p⟩ := exists_label_symmetry u (n := 2 * 2) (by decide) t
  have form := level_four_of_half_lattice_translate s sec (p.smul_mem_lattice (by decide) ht)
  refine ⟨_, form, fun n n₀ a a' ha q => ?_⟩
  obtain ⟨N, ⟨⟨l, hl, rfl⟩, m, hm, rfl⟩, d, d', d''⟩ := (((hu _ (by decide) _ _ p).and
    (hu _ (by positivity) _ _ q)).and ((deep t).and ((deep (2 • a)).and (deep (2 • a + t))))).exists
  obtain ⟨x, hx⟩ := int N ht hl
  obtain ⟨y, hy⟩ := int N ha hm
  have shift := congrFun (form.2 _ (nsmul_mem hm (2 * n))) (rationalToRealPair (U N a))
  rw [twisted_translate, complex_sym_eq_rat_symp2, hy,
    show expPiI (((2 ^ 2 : ℕ) : ℝ) * ((2 * y : ℚ) : ℂ)) = 1 from
    (congrArg expPiI (by push_cast; ring)).trans (exp_pi_i_two_mul_int (4 * y)), one_mul,
      ← real_pair_cast_add] at shift
  have move := translate_witt_comp_rat2 (U N t) ((2 * 2) • l) F
  rw [ex_eq_of_add_two_mul_int2 (y := 0) x (by rw [hx, zero_add]), Rat.cast_zero, exp_pi_i_zero, one_smul,
    mul_smul,
    translate_twice_lattice_eq_self sec (nsmul_mem hl 2), ← mul_smul] at move
  rw [shift, ← move, coordinate10, two_smul_rat_embedding, two_smul_rat_embedding, twisted_translate, twisted_translate,
    complex_sym_eq_rat_symp2, complex_sym_eq_rat_symp2, Complex.ofReal_one, one_mul,
    one_mul,
    ← real_pair_cast_add, ← real_pair_cast_add, map_mul, (hU N t d).2 _ d', (hU N _ d'').1,
      map_add, map_nsmul]

end Reduction24

end

section

open ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Matrix

variable {g n : ℕ} {σ τ : RingAut ℂ} {u v : AddMonoid.End (TorsionCharacteristics g)}
    {F G H : RealCoordinatePair (Fin g) → ℂ}
  {a a' a'' : RationalCoordinatePair (Fin g)}

private theorem MapsDivided.right (h : MapsDivided (v * u) n a a'') (k : MapsDivided u n a a') : MapsDivided v n a' a'' :=
  (congrArg v k).symm.trans h

private theorem MapsDivided.symm_of_mul_eq_one (h : MapsDivided v n a a') (one : u * v = 1) : MapsDivided u n a' a :=
  MapsDivided.right (one ▸ rfl) h

private theorem AffineCompatible.mul (h : AffineCompatible τ v G H) (k : AffineCompatible σ u F G) :
    AffineCompatible (τ * σ) (v * u) F H := by
  intro n n₀ a a'' ha p
  obtain ⟨a', q⟩ := exists_label_symmetry u (mul_ne_zero two_ne_zero n₀) a
  rw [RingAut.mul_apply, k n n₀ a a' ha q, h n n₀ a' a'' (q.smul_mem_lattice (by
    positivity) ha) (p.right q)]

private theorem AffineCompatible.inv_of_mul_eq_one (h : AffineCompatible σ u F G) (one : u * v = 1) : AffineCompatible σ⁻¹ v G F :=
    fun n n₀ a a' ha p => by
  rw [← h n n₀ a' a (p.smul_mem_lattice (by positivity) ha) (p.symm_of_mul_eq_one one)]
  exact σ.symm_apply_apply _

private theorem PairingCompatible.mul (h : PairingCompatible τ v) (k : PairingCompatible σ u) :
    PairingCompatible (τ * σ) (v * u) := by
  intro n n₀ a a'' b b'' ha hb p p'
  obtain ⟨a', q⟩ := exists_label_symmetry u (mul_ne_zero two_ne_zero n₀) a
  obtain ⟨b', q'⟩ := exists_label_symmetry u (mul_ne_zero two_ne_zero n₀) b
  rw [RingAut.mul_apply, k n n₀ a a' b b' ha hb q q', h n n₀ a' a'' b' b'' (q.smul_mem_lattice (by
    positivity) ha)
    (q'.smul_mem_lattice (by positivity) hb) (p.right q) (p'.right q')]

private theorem PairingCompatible.inv_of_mul_eq_one (h : PairingCompatible σ u) (one : u * v = 1) : PairingCompatible σ⁻¹ v := by
  intro n n₀ a a' b b' ha hb p p'
  rw [← h n n₀ a' a b' b (p.smul_mem_lattice (by positivity) ha) (p'.smul_mem_lattice (by
    positivity) hb) (p.symm_of_mul_eq_one one) (p'.symm_of_mul_eq_one one)]
  exact σ.symm_apply_apply _

theorem PairingCompatible.exists_two_sided_inverse2 (h : PairingCompatible σ u) : ∃ v, u * v = 1 ∧ v * u = 1 := by
  have inj : Function.Injective u := (injective_iff_map_eq_zero u).2 fun y hy => by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨n, n₀, hn⟩ := exists_nsmul_mem_lattice a
    have m₀ := mul_ne_zero two_ne_zero n₀
    obtain ⟨a', p⟩ := exists_label_symmetry u m₀ a
    have k : ∀ x : RationalCoordinatePair (Fin g), (2 * n) • (((2 * n : ℕ) : ℚ)⁻¹ • x : RationalCoordinatePair (Fin g)) = x :=
      fun x => by
      rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 m₀)]
    have mem : a' ∈ integerLattice2 _ := by
      rw [← QuotientAddGroup.eq_zero_iff, ← k a', QuotientAddGroup.mk_nsmul, ← show _ = _ from p,
        ← map_nsmul,
        ← QuotientAddGroup.mk_nsmul, k, hy]
    have int : ∀ b ∈ integerLattice2 _, rationalSymplecticPairing a b ∈ AddSubgroup.zmultiples 1 :=
      fun b hb => by
      obtain ⟨b', q⟩ := exists_label_symmetry u m₀ b
      obtain ⟨s, -, hs, -⟩ :=
        lattice_pairing_and_dot_integral2 mem (one_smul ℕ b' ▸ q.smul_mem_lattice m₀
        (nsmul_mem hb 1))
      have e := h n n₀ a a' b b' hn (nsmul_mem hb n) p q
      obtain ⟨z, hz⟩ :=
        Complex.exp_eq_one_iff.1 (show expPiI ((rationalSymplecticPairing a b : ℚ) + (rationalSymplecticPairing a b : ℚ)) =
        1 from σ.injective (by
        rw [exp_pi_i_add, map_mul, e, hs, ← exp_pi_i_add, ← two_mul, Rat.cast_intCast,
          exp_pi_i_two_mul_int, map_one]))
      refine ⟨z, (zsmul_one z).trans (Rat.cast_injective (α := ℂ)
        (mul_right_cancel₀ Complex.two_pi_I_ne_zero ?_))⟩
      rw [Rat.cast_intCast]
      linear_combination -hz
    have unit : ∀ i, (Pi.single i 1 : Fin g → ℚ) ∈ AddSubgroup.pi Set.univ fun _ =>
      AddSubgroup.zmultiples 1 :=
      fun i => AddSubgroup.single_mem_pi i _ |>.2 fun _ => AddSubgroup.mem_zmultiples 1
    refine (QuotientAddGroup.eq_zero_iff _).2 ⟨fun i _ => ?_, fun i _ => ?_⟩
    · simpa [rationalSymplecticPairing] using int (0, Pi.single i 1) ⟨zero_mem _, unit i⟩
    · simpa [rationalSymplecticPairing] using int (Pi.single i 1, 0) ⟨unit i, zero_mem _⟩
  have hSurjective : Function.Surjective u := fun y => by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨n, n₀, hn⟩ := exists_nsmul_mem_lattice a
    exact (((torsion_finite_and_ncard_le (g := g) n₀).1.injOn_iff_bijOn_of_mapsTo (f := u) fun y
      (hy : n • y = 0) =>
      show n • u y = 0 by rw [← map_nsmul, hy, map_zero]).1 inj.injOn).surjOn
        ((QuotientAddGroup.eq_zero_iff _).2 hn : n • (a : TorsionCharacteristics g) = 0) |>.imp fun _ =>
          And.right
  let e := AddEquiv.ofBijective u ⟨inj, hSurjective⟩
  exact ⟨e.symm.toAddMonoidHom, AddMonoidHom.ext e.apply_symm_apply,
    AddMonoidHom.ext e.symm_apply_apply⟩

private theorem ex_finset_sum2 {I : Type} (s : Finset I) (x : I → ℚ) :
    expPiI (∑ i ∈ s, x i : ℚ) = ∏ i ∈ s, expPiI (x i) := by
  simp only [expPiI, Rat.cast_sum, Finset.mul_sum, Complex.exp_sum]

private theorem exists_cover_bounding_fixed_tuples {h : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    [MulAction (RingAut ℂ) I]
    (ε : Fin h ≃ Fin g × I) {Ω : I → Matrix (Fin g) (Fin g) ℂ} (hPeriod12 : ∀ i, IsPeriodMatrix (Ω i))
    (m : RingAut ℂ → I → AddMonoid.End (TorsionCharacteristics g)) (one : ∀ i, m 1 i = 1)
    (mul : ∀ σ τ i, m (σ * τ) i = m σ i * m τ (σ⁻¹ • i)) (pair : ∀ σ i, PairingCompatible σ (m σ i))
    {F : I → RealCoordinatePair (Fin g) → ℂ} (F₀ : ∀ i, F i ≠ 0) (form : ∀ i,
      IsPeriodicThetaForm (Ω i) (integerLattice2 _) (2 ^ 2) (F i))
    (conj : ∀ σ i, ∃ G, IsPeriodicThetaForm (Ω i) (integerLattice2 _) (2 ^ 2) G ∧
      AffineCompatible σ (m σ i) (F (σ⁻¹ • i)) G) :
    ∃ Y : GaloisThetaSystem h 1 ⊤,
      {y : I → TorsionCharacteristics g | ∀ σ i, m σ i (y (σ⁻¹ • i)) = y i}.encard ≤ Y.fixedPoints2.encard := by
  obtain ⟨Q, hQ⟩ := exists_quotient_block_equiv ε
  obtain ⟨A, hA⟩ : ∃ A : RingAut ℂ → AddMonoid.End (TorsionCharacteristics h), ∀ σ y i,
    Q (A σ y) i = m σ i (Q y (σ⁻¹ • i)) :=
    ⟨fun σ => Q.symm.toAddMonoidHom.comp ((AddMonoidHom.pi fun i => (m σ i).comp
      (Pi.evalAddMonoidHom (fun _ => TorsionCharacteristics g) (σ⁻¹ • i))).comp Q.toAddMonoidHom),
      fun σ y i => congrFun (Q.apply_symm_apply _) i⟩
  have hSymmetry : ∀ {σ n a a'}, MapsDivided (A σ) n a a' → ∀ i,
      MapsDivided (m σ i) n (blockComponent ε (σ⁻¹ • i) a) (blockComponent ε i a') := fun {σ n a a'} p i => by
    have := hA σ ((n : ℚ)⁻¹ • a : RationalCoordinatePair (Fin h)) i
    rw [show _ = _ from p, hQ, hQ] at this
    exact this.symm
  have mem : ∀ {n : ℕ} {a}, n • a ∈ integerLattice2 (Fin h) → ∀ i,
    n • blockComponent ε i a ∈ integerLattice2 (Fin g) := fun k i =>
    ⟨fun _ _ => k.1 _ trivial, fun _ _ => k.2 _ trivial⟩
  choose G hG carry using conj
  refine ⟨⟨blockPeriodMatrix ε Ω, integerLattice2 _, ⟨⟨fun σ => A σ, AddMonoidHom.ext fun y =>
    Q.injective (funext fun i => ?_)⟩,
    fun σ τ => AddMonoidHom.ext fun y => Q.injective (funext fun i => ?_)⟩,
      block_period_matrix_is_siegel ε hPeriod12, one_ne_zero,
    le_rfl, fun l hl => nsmul_mem hl 1, fun σ a b => ?_, fun σ =>
      ⟨2, two_ne_zero, _, prod_block_functions_ne_zero ε F₀, _,
      periodicThetaForm_prod_blockComponents ε form, periodicThetaForm_prod_blockComponents ε (hG σ), fun a => ?_⟩⟩,
    Set.encard_le_encard_of_injOn (f := Q.symm) (fun y hy σ => Q.injective (funext fun i =>
      ?_)) Q.symm.injective.injOn⟩
  · exact (hA 1 y i).trans (by rw [one, inv_one, one_smul]; rfl)
  · refine (hA (σ * τ) y i).trans (Eq.trans ?_ (hA σ (A τ y) i).symm)
    rw [hA, mul, _root_.mul_inv_rev, mul_smul]
    rfl
  · obtain ⟨n, n₀, ha⟩ := exists_nsmul_mem_lattice a
    obtain ⟨k, k₀, hb⟩ := exists_nsmul_mem_lattice b
    refine ⟨2 * (n * k), by positivity, fun a' b' p q => ?_⟩
    rw [rat_symp_eq_sum_blocks ε, rat_symp_eq_sum_blocks ε, ex_finset_sum2, ex_finset_sum2, map_prod,
      ← Equiv.prod_comp (MulAction.toPerm σ.1⁻¹)]
    exact Finset.prod_congr rfl fun i _ => pair σ i _ (by positivity) _ _ _ _
      (mem (mul_nsmul a n k ▸ nsmul_mem ha k) _) (mem (mul_smul n k b ▸ nsmul_mem hb n) _)
        (hSymmetry p i) (hSymmetry q i)
  · obtain ⟨n, n₀, ha⟩ := exists_nsmul_mem_lattice a
    refine ⟨2 * n, by positivity, fun a' p => ?_⟩
    rw [map_prod, ← Equiv.prod_comp (MulAction.toPerm σ.1⁻¹)]
    exact Finset.prod_congr rfl fun i _ => carry σ i n n₀ _ _ (mem ha _) (hSymmetry p i)
  · exact (hA σ _ i).trans (by rw [Q.apply_symm_apply, hy])

theorem arithmetic_theta_index_reduction : FullGroupFixedClassReduction := by
  classical
  rintro g Γ ⟨Ω₀, L, α, s₀, k₀, le, ge, pairing, conjugate⟩ index
  obtain rfl : L = integerLattice2 _ := le.antisymm fun l hl => one_smul ℕ l ▸ ge l hl
  set X : GaloisThetaSystem g 1 Γ := ⟨Ω₀, _, α, s₀, k₀, le, ge, pairing, conjugate⟩
  have := Subgroup.fintypeOfIndexNeZero index
  choose Ω u hPeriod12 pair coord using fun i : RingAut ℂ ⧸ Γ => exists_conjugate_period_matrix s₀ i.out
  choose v right left using fun i => (pair i).exists_two_sided_inverse2
  have transport : ∀ i F, IsPeriodicThetaForm Ω₀ (integerLattice2 _) (2 ^ 2) F →
      ∃ G, IsPeriodicThetaForm (Ω i) (integerLattice2 _) (2 ^ 2) G ∧ AffineCompatible i.out (u i) F G :=
        fun i F hF => by
    obtain ⟨c, -, rfl, -⟩ := X.exists_translate_decomposition two_ne_zero even_two hF
    choose G hG carry using fun b : BoundedCoordinatePair (Fin g) (2 * 1) =>
      coord i (boundedToRationalPair b) (nsmul_bounded_pair_mem_lattice two_ne_zero b)
    refine ⟨∑ b, i.out (c b) • G b, (latticeSectionSpace _ _ _).sum_mem fun b _ =>
      (latticeSectionSpace _ _ _).smul_mem _ (hG b),
      fun n n₀ a a' ha p => ?_⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul]
    exact Finset.sum_congr rfl fun b _ => congrArg _ (carry b n n₀ a a' ha p)
  let γ (σ : RingAut ℂ) (i : RingAut ℂ ⧸ Γ) : Γ :=
    ⟨i.out⁻¹ * (σ * (σ⁻¹ • i).out), QuotientGroup.eq.1 (by
    rw [← smul_eq_mul, MulAction.Quotient.coe_smul_out, smul_inv_smul, QuotientGroup.out_eq'])⟩
  have split : ∀ σ i, i.out * ((γ σ i).1 * (σ⁻¹ • i).out⁻¹) = σ := fun σ i => by simp [γ, mul_assoc]
  obtain ⟨ρ, hρ, -⟩ := X.exists_galois_rep_on_sections two_ne_zero even_two
  have base : IsPeriodicThetaForm Ω₀ (integerLattice2 _) (2 ^ 2) (coordinate10 Ω₀ 2 0) :=
    X.scaled_theta_is_lattice_section even_two fun l _ => ⟨0, by simp [rationalSymplecticPairing]⟩
  choose F form carry using fun i => transport i _ base
  obtain ⟨Y, hY⟩ := exists_cover_bounding_fixed_tuples (finProdFinEquiv.symm.trans ((Equiv.refl _).prodCongr
    (Finite.equivFinOfCardEq Γ.index_eq_card.symm).symm)) hPeriod12 (fun σ i =>
      u i * (α (γ σ i) * v (σ⁻¹ • i)))
    (fun i => by rw [show γ 1 i = 1 from Subtype.ext (by simp [γ]), map_one, one_mul, inv_one,
      one_smul, right])
    (fun σ τ i => by
      rw [show γ (σ * τ) i = γ σ i * γ τ (σ⁻¹ • i) from Subtype.ext (by
        simp [γ, mul_assoc, mul_smul]), map_mul,
        mul_assoc (u i), mul_assoc (α _) (v _), ← mul_assoc (v _), left, one_mul,
          _root_.mul_inv_rev, mul_smul,
        mul_assoc])
    (fun σ i => (congrArg (PairingCompatible · _) (split σ i)).mp ((pair i).mul (PairingCompatible.mul
      (fun _ n₀ _ _ _ _ => X.action_symp_phase_of_label_symmetry n₀) ((pair _).inv_of_mul_eq_one (right _)))))
    (fun i z => uniformCoordIndex_ne_zero s₀ two_ne_zero 0 (eq_zero_of_vanishing_rational s₀ base.1 fun a => by
      obtain ⟨n, n₀, ha⟩ := exists_nsmul_mem_lattice a
      obtain ⟨a', p⟩ := exists_label_symmetry (u i) (mul_ne_zero two_ne_zero n₀) a
      exact (map_eq_zero i.out).1 ((carry i n n₀ a a' ha p).trans (congrFun z _)))) form fun σ i =>
    (transport i _ (ρ (γ σ i) ⟨_, base⟩).2).imp fun G k =>
      ⟨k.1, (congrArg (AffineCompatible · _ _ _) (split σ i)).mp
      (k.2.mul (AffineCompatible.mul (fun _ n₀ _ _ => X.galois_apply_eval (ρ (γ σ i) ⟨_, base⟩).2 (hρ _ _) n₀)
        ((carry _).inv_of_mul_eq_one (right _))))⟩
  refine ⟨Y, le_trans ?_ hY⟩
  refine Set.encard_le_encard_of_injOn (f := fun y i => u i y) (fun y hy σ i => congrArg (u i)
    ((congrArg (α _) (DFunLike.congr_fun (left _) y)).trans (hy _))) fun x _ y _ e => ?_
  exact (DFunLike.congr_fun (left default) x).symm.trans
    ((congrArg (v default) (congrFun e default)).trans
    (DFunLike.congr_fun (left default) y))

end Reduction24

end
