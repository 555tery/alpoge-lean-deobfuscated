/- Reading edition
For primes other than three, relates global theta balance to level-nine values and uses
balance to extend torsion fixing from level 162 to prime-to-p levels.
-/

import P.Periods.C.CertificateReductionAwayFromDivisors

section

open ArithBounds.IsArithmeticSubgroup ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Matrix NumberField IntermediateField

def IsPadicDominant {p g : ℕ} [Fact p.Prime] (ι : AlgebraicClosureRat →+* PadicAlgCl p) (y : BoundedCoordinatePair (Fin g) 9 →
    AlgebraicClosureRat) : Prop :=
  ∀ a b : BoundedCoordinatePair (Fin g) 9, ∃ b' t, integerRepresentatives b' = integerRepresentatives b + 3 • t ∧ y b' ≠ 0 ∧
    ‖ι (y a)‖ ≤ ‖ι (y b')‖

def IsPadicMaximizer {p g : ℕ} [Fact p.Prime] (ι : AlgebraicClosureRat →+* PadicAlgCl p) (θ : RationalCoordinatePair (Fin g) →
    AlgebraicClosureRat) (a₀ : RationalCoordinatePair (Fin g)) : Prop :=
  θ a₀ ≠ 0 ∧ ∀ a, ‖ι (θ a)‖ ≤ ‖ι (θ a₀)‖ ∧ ∃ b, 3 • b ∈ integerLattice2 (Fin g) ∧
    ‖ι (θ (a + b))‖ = ‖ι (θ a₀)‖

def HasThetaPresentation {K : AlgebraicIntermediateField2} (A : AbelianVariety5 K) : Prop :=
  ∀ e g (F : AnalyticUniformization2 A e g), ∃ k, ∃ X : GaloisThetaSystem2 g k _ _, F.CoversSystem X

structure ThetaCertificate2.CertificateRationality {g k m : ℕ} (c : ThetaCertificate2 g k m) (K : AlgebraicIntermediateField2) (δ : AlgebraicClosureRat) :
    Prop where
  dist_reduction_is_little_o : ∀ l, integerRepresentatives l = 0 → ∀ a b : BoundedCoordinatePair (Fin g) (16 * k),
    (∃ t, integerRepresentatives a = (16 * k / 9) • t) →
    (∃ t, integerRepresentatives b = (16 * k / 9) • t) →
      IsNormDominatedAwayFrom δ (c.table l a) (c.table l '' {b' | ∃ t,
        integerRepresentatives b' = integerRepresentatives b + (16 * k / 3) • t})
  fixed : ∀ l, ∀ a ∈ c.classes, ∀ t,
    integerRepresentatives l = (16 * certificateDenominator g k / 3) • (integerRepresentatives a + k • t) →
    ∀ i j, IsInertiaFixedAwayFrom K δ (c.value i l / c.value j l)

end Reduction24

end

section

open ArithBounds.Embedding6 ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Matrix

variable {L : AlgebraicIntermediateField} [NumberField L] {e : RationalAlgebraicClosure →+* ℂ} {E : ℚ →
    RationalAlgebraicClosure} {g p : ℕ} {X : AlgebraicThetaModel L e E (Fin g)} [Fact p.Prime]
  {ι : RationalAlgebraicClosure →+* PadicAlgCl p} {a₀ : RationalCoordinatePair (Fin g)}

private theorem six_factor_product_le {α : Type} {f : α → ℝ} (hfNe : ∀ x, 0 ≤ f x) {a b c d u v : α}
    {A B C D U V : ℝ}
    (h : f a ≤ A ∧ f b ≤ B ∧ f c ≤ C ∧ f d ≤ D ∧ f u ≤ U ∧ f v ≤ V) :
    f a * f b * f c * f d * f u * f v ≤ A * B * C * D * U * V := by
  simpa only [Fin.prod_univ_six, cons_val] using Finset.prod_le_prod₀ (s := .univ) (f := fun i =>
    f (![a, b, c, d, u, v] i))
    (g := ![A, B, C, D, U, V]) (fun _ _ => hfNe _) fun i _ => by fin_cases i <;> simp [h]

private theorem mem_of_eq_of_mem3 {A : Type} [AddCommGroup A] {S : AddSubgroup A} {x y : A} (h : x ∈ S)
    (e : y = x) : y ∈ S :=
  e ▸ h

section Size
variable {n : Type} [Fintype n] {f : RationalCoordinatePair n → ℝ} {m : ℝ} {t : RationalCoordinatePair n} (hfNe : ∀ a,
    0 ≤ f a) (even : ∀ a, f (-a) = f a)
  (hSixProd : ∀ a b c d u v s, 3 • s = a + b + c + d + u + v → ∃ β ∈ divisionLattice2 n 3,
    f a * f b * f c * f d * f u * f v ≤
    f (a - s + β) * f (b - s + β) * f (c - s + β) * f (d - s + β) * f (u - s + β) * f (v - s + β))
  (m0 : 0 < m)
include hfNe even hSixProd m0

private theorem global_bound_of_level_nine_max (hPeriodic18 : ∀ a, ∀ l ∈ integerLattice2 n,
    f (a + l) = f a) (nine : ∀ b ∈ divisionLattice2 n 9, f b ≤ m)
    (t₁ : t ∈ divisionLattice2 n 9) (secondVolume : f (3 • t) = m) (a' : RationalCoordinatePair n) : f a' ≤ m := by
  have up : ∀ {x}, x ∈ divisionLattice2 n 3 → x ∈ divisionLattice2 n 9 :=
    fun h => division_lattice_mono_of_dvd (by decide) h
  classical
  obtain ⟨N, hNNe6, o⟩ := oddChar.exists_common_lattice_denominator a'
  obtain ⟨a, a₁, a₂⟩ :=
    periodic_max_on_division_lattice (mul_ne_zero hNNe6 (by decide : 9 ≠ 0)) hPeriodic18
  refine (a₂ a' (division_lattice_mono_of_dvd (dvd_mul_right _ _) o)).trans ?_
  obtain ⟨β, b₁, b₂⟩ := hSixProd a (-a) a a a (3 • t) (a + t) (by module)
  have w : ∀ {x}, x ∈ divisionLattice2 n 9 → x ∈ divisionLattice2 n (N * 9) :=
    fun h => division_lattice_mono_of_dvd (dvd_mul_left _ _) h
  have e₁ : f (a - (a + t) + β) ≤ m := nine _ (by simpa using add_mem (neg_mem t₁) (up b₁))
  have e₂ := a₂ _ (add_mem (sub_mem (neg_mem a₁) (add_mem a₁ (w t₁))) (w (up b₁)))
  have e₃ := a₂ _ (add_mem (sub_mem (w (nsmul_mem t₁ 3)) (add_mem a₁ (w t₁))) (w (up b₁)))
  have p : 0 < f a := m0.trans_le (secondVolume ▸ a₂ _ (w (nsmul_mem t₁ 3)))
  rw [even, secondVolume] at b₂
  have : f a * f a * f a * f a * f a * m ≤ m * f a * m * m * m * f a :=
    b₂.trans (six_factor_product_le hfNe ⟨e₁, e₂, e₁, e₁, e₁, e₃⟩)
  refine le_of_pow_le_pow_left₀ three_ne_zero m0.le (le_of_mul_le_mul_right (a := f a ^ 2 * m) ?_
    (by positivity))
  linarith

omit [Fintype n] in
private theorem exists_sq_le_mul_max (le : ∀ a, f a ≤ m) (secondVolume : f (3 • t) = m) (a b : RationalCoordinatePair n)
    (o : f b = m) :
    ∃ β ∈ divisionLattice2 n 3, f a ^ 2 ≤ f (a - (b + t) + β) * m := by
  obtain ⟨β, b₁, b₂⟩ := hSixProd a (-a) b b b (3 • t) (b + t) (by module)
  rw [even, o, secondVolume] at b₂
  have : f a * f a * m * m * m * m ≤ f (a - (b + t) + β) * m * m * m * m * m :=
    b₂.trans (six_factor_product_le hfNe ⟨le_rfl, le _, le _, le _, le _, le _⟩)
  refine ⟨β, b₁, le_of_mul_le_mul_right (a := m ^ 4) ?_ (by positivity)⟩
  linarith

omit [Fintype n] in
private theorem max_bound_mul_pow (le : ∀ a, f a ≤ m) (top : ∀ b ∈ divisionLattice2 n 9, ∃ c,
    c - b ∈ divisionLattice2 n 3 ∧ f c = m) {a x : RationalCoordinatePair n}
    {N : ℝ} (hMaxLe6 : ∀ y, y - a ∈ divisionLattice2 n 9 → f y ≤ N) (hx : x ∈ divisionLattice2 n 9) :
      f (3 • a + x) * m ^ 4 ≤ N ^ 5 := by
  have up : ∀ {x}, x ∈ divisionLattice2 n 3 → x ∈ divisionLattice2 n 9 :=
    fun h => division_lattice_mono_of_dvd (by decide) h
  obtain ⟨c, c₁, c₂⟩ := top _ hx
  obtain ⟨y, y₁, y₂⟩ : ∃ y ∈ divisionLattice2 n 9, 3 • y = c - x :=
    ⟨_, (inv_smul_mem_division_lattice three_ne_zero c₁ :), by module⟩
  obtain ⟨β, b₁, b₂⟩ := hSixProd (-(3 • a + x)) c c c (-c) (-c) (y - a) (by rw [smul_sub, y₂]; abel)
  have c₃ : c ∈ divisionLattice2 n 9 := by simpa using add_mem (up c₁) hx
  have k : ∀ x ∈ divisionLattice2 n 9, f (x - (y - a) + β) ≤ N := fun x h => hMaxLe6 _
    (mem_of_eq_of_mem3 (add_mem (sub_mem h y₁) (up b₁)) (by abel))
  have k₁ := k c c₃
  have k₂ := k _ (neg_mem c₃)
  rw [even, even, c₂] at b₂
  have : f (3 • a + x) * m * m * m * m * m ≤ m * N * N * N * N * N :=
    b₂.trans (six_factor_product_le hfNe ⟨le _, k₁, k₁, k₁, k₂, k₂⟩)
  refine le_of_mul_le_mul_right (a := m) ?_ m0
  linarith

private theorem balance_of_level_nine_maxima {j : ℕ} (hPeriodic18 : ∀ a, ∀ l ∈ integerLattice2 n, f (a + l) = f a)
    (low : ∀ a, ∃ x, 3 ^ j • x ∈ integerLattice2 n ∧
      f (a + x) ≠ 0) (nine : ∀ b ∈ divisionLattice2 n 9, f b ≤ m)
    (top : ∀ b ∈ divisionLattice2 n 9, ∃ c, c - b ∈ divisionLattice2 n 3 ∧
      f c = m) (a : RationalCoordinatePair n) :
    f a ≤ m ∧ ∃ b ∈ divisionLattice2 n 3, f (a + b) = m := by
  obtain ⟨u, u₁, secondVolume⟩ := top 0 (zero_mem _)
  obtain ⟨t, t₁, rfl⟩ : ∃ t ∈ divisionLattice2 n 9, 3 • t = u :=
    ⟨_, (inv_smul_mem_division_lattice three_ne_zero
      (sub_zero u ▸ u₁ : u ∈ divisionLattice2 n 3) :), by module⟩
  have le := global_bound_of_level_nine_max hfNe even hSixProd m0 hPeriodic18 nine t₁ secondVolume
  have step := exists_sq_le_mul_max hfNe even hSixProd m0 le secondVolume
  choose B B₁ B₂ using fun a => periodic_max_on_division_lattice (n := n) (by
    decide : 9 ≠ 0) (g := fun b => f (a + b))
    fun b l hl => by rw [← add_assoc, hPeriodic18 _ l hl]
  have hMaxLe6 : ∀ a x, x - a ∈ divisionLattice2 n 9 → f x ≤ f (a + B a) :=
    fun a x h => by simpa using B₂ a _ h
  have triple := fun a => max_bound_mul_pow hfNe even hSixProd m0 le top (hMaxLe6 a) (B₁ (3 • a))
  have deep : ∀ i a, 3 ^ i • a ∈ integerLattice2 n → m ≤ f (a + B a) := fun i => by
    induction i with
    | zero =>
      exact fun a h =>
        secondVolume ▸ hMaxLe6 a _ (sub_mem (nsmul_mem t₁ 3) (division_lattice_mono_of_dvd (one_dvd _) h))
    | succ i ih =>
      refine fun a h => le_of_pow_le_pow_left₀ (n := 5) (by decide) (hfNe _) (le_trans ?_ (triple a))
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_right (ih _ (by rwa [← mul_smul, ← pow_succ])) (by positivity)
  have pos : ∀ a, 0 < f (a + B a) := fun a => by
    obtain ⟨x, x₁, x₂⟩ := low a
    obtain ⟨β, b₁, b₂⟩ := step (a + x) _ ((le _).antisymm (deep j x x₁))
    refine (pos_of_mul_pos_left ((pow_pos ((hfNe _).lt_of_ne' x₂) 2).trans_le b₂) m0.le).trans_le
      (hMaxLe6 a _ ?_)
    exact mem_of_eq_of_mem3 (sub_mem (division_lattice_mono_of_dvd (by decide) b₁) (add_mem (B₁ x) t₁)) (by
      abel)
  have all : m ≤ f (a + B a) := by
    classical
    obtain ⟨N, hNNe6, o⟩ := oddChar.exists_common_lattice_denominator a
    obtain ⟨c, c₁, c₂⟩ :=
      periodic_max_on_division_lattice hNNe6 (g := fun a => -f (a + B a)) fun a l hl => by
      have : l ∈ divisionLattice2 n 9 := nsmul_mem hl 9
      exact congrArg _ ((hMaxLe6 a _ (mem_of_eq_of_mem3 (add_mem this (B₁ (a + l))) (by abel))).antisymm
        (hMaxLe6 _ _ (mem_of_eq_of_mem3 (sub_mem (B₁ a) this) (by abel))))
    simp only [neg_le_neg_iff] at c₂
    refine le_trans (le_of_pow_le_pow_left₀ four_ne_zero (hfNe _) (le_of_mul_le_mul_left ?_ (pos c)))
      (c₂ a o)
    rw [← pow_succ']
    exact (mul_le_mul_of_nonneg_right (c₂ _ (nsmul_mem c₁ 3)) (by positivity)).trans (triple c)
  obtain ⟨c, c₁, c₂⟩ := top _ (sub_mem (B₁ a) t₁)
  obtain ⟨β, b₁, b₂⟩ := step (a + B a) c c₂
  rw [(le _).antisymm all, sq] at b₂
  refine ⟨le a, _, sub_mem b₁ c₁,
    (le _).antisymm ((le_of_mul_le_mul_right b₂ m0).trans_eq (congrArg f ?_))⟩
  abel

end Size

private theorem congr_mod_three_iff_diff_torsion {b b' : BoundedCoordinatePair (Fin g) 9} :
    (∃ t, integerRepresentatives b' = integerRepresentatives b + 3 • t) ↔
      3 • (boundedToRationalPair b' - boundedToRationalPair b) ∈ integerLattice2 (Fin g) := by
  have k : ∀ {x y : ℕ} {z : ℤ}, (x : ℤ) = y + 3 • z ↔ 3 • ((x : ℚ) / 9 - y / 9) = z :=
    fun {x y z} => by
    rw [← Int.cast_inj (α := ℚ), nsmul_eq_mul, nsmul_eq_mul]
    push_cast
    constructor <;> intro <;> linarith
  simp only [mem_lattice_iff_integer_image, Prod.ext_iff, funext_iff, integerRepresentatives,
    boundedToRationalPair, integerToRationalPair, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
      Nat.cast_ofNat, k]

omit [NumberField L] in
theorem balanced_iff_balanced_at_level_nine (t : p ≠ 3) : (∃ a₀, IsPadicMaximizer ι X.θ a₀) ↔ IsPadicDominant ι fun c =>
    X.θ (boundedToRationalPair c) := by
  have h := theta_laws_map (X.thetaData2.hThetaRel2 3 (by decide)) ι
  have hPeriodic18 : ∀ a, ∀ l ∈ integerLattice2 (Fin g), ‖ι (X.θ (a + l))‖ = ‖ι (X.θ a)‖ := fun a l hl => by
    rw [h.hPeriodic18 a l hl, norm_mul, norm_theta_phase_eq_one2 h, one_mul]
  have red : ∀ x, 9 • x ∈ integerLattice2 (Fin g) → ∃ d : BoundedCoordinatePair (Fin g) 9,
    x - boundedToRationalPair d ∈ integerLattice2 (Fin g) ∧
    ‖ι (X.θ x)‖ = ‖ι (X.θ (boundedToRationalPair d))‖ :=
    fun x o => (exists_bounded_lattice_representative (by decide) o).imp fun d l => ⟨l, by
      rw [← hPeriodic18 (boundedToRationalPair d) _ l, add_sub_cancel]⟩
  constructor
  · rintro ⟨a₀, z, m⟩ a b
    obtain ⟨β, b₁, b₂⟩ := (m (boundedToRationalPair b)).2
    obtain ⟨d, d₁, d₂⟩ :=
      red (boundedToRationalPair b + β) (smul_add 9 _ β ▸ add_mem (nsmul_bounded_pair_mem_lattice (by
        decide) b) (smul_mem_lattice_of_dvd (by decide) b₁))
    rw [d₂] at b₂
    refine ⟨d, ?_⟩
    obtain ⟨s, hs⟩ := (congr_mod_three_iff_diff_torsion (b := b) (b' := d)).2 (by
      convert sub_mem b₁ (nsmul_mem d₁ 3) using 1
      module)
    exact ⟨s, hs, fun o => z (by simpa [o] using b₂.symm), b₂ ▸ (m _).1⟩
  intro u
  obtain ⟨c, hc⟩ :=
    Finite.exists_max fun c : BoundedCoordinatePair (Fin g) 9 => ‖ι (X.θ (boundedToRationalPair c))‖
  obtain ⟨d, -, -, d₀, -⟩ := u c c
  have m0 : 0 < ‖ι (X.θ (boundedToRationalPair c))‖ :=
    (norm_pos_iff.2 ((_root_.map_ne_zero ι).2 d₀)).trans_le (hc d)
  obtain ⟨j, C, hj⟩ := theta_translate_norm_bound_of_model X.thetaRelation.sg (r := 3) (by decide) e X.thetaRelation.hFourier ι
  refine ⟨boundedToRationalPair c, fun z => by
    simp [z] at m0, balance_of_level_nine_maxima (f := fun a => ‖ι (X.θ a)‖) (j := j)
    (fun _ => norm_nonneg _) (fun a => congrArg _ (h.even a)) (fun a b c d u v s o => ?_) m0 hPeriodic18
    (fun a => (hj a 0 (by simp)).imp fun _ o => ⟨o.1, norm_ne_zero_iff.2 o.2.1⟩)
    (fun b o => (red b o).elim fun d l => l.2.trans_le (hc d)) fun b o => ?_⟩
  · have := exists_translate_prod_norm_ge h three_ne_zero
      (padic_norm_nat_eq_one_of_not_dvd2 fun d =>
      t ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_three).1 d))
      (Fintype.card_fin 6) ![a, b, c, d, u, v]
    simp only [Fin.prod_univ_six, Fin.sum_univ_six, cons_val, ← o] at this
    rwa [show ((3 : ℕ) : ℚ)⁻¹ • 3 • s = s by module] at this
  · obtain ⟨d, d₁, -⟩ := red b o
    obtain ⟨d', s, hs, -, l⟩ := u c d
    refine ⟨boundedToRationalPair d', ?_, (hc d').antisymm l⟩
    change 3 • _ ∈ integerLattice2 _
    convert sub_mem (congr_mod_three_iff_diff_torsion.1 ⟨s, hs⟩) (nsmul_mem d₁ 3) using 1
    module

end Reduction24

end

section

open ArithBounds.ThetaUniformization ArithBounds.Embedding6 ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Matrix

variable {L : AlgebraicIntermediateField} [NumberField L] {e : RationalAlgebraicClosure →+* ℂ} {E : ℚ →
    RationalAlgebraicClosure} {g p : ℕ} {X : AlgebraicThetaModel L e E (Fin g)} [Fact p.Prime]
  {ι : RationalAlgebraicClosure →+* PadicAlgCl p} {a₀ : RationalCoordinatePair (Fin g)}

omit [NumberField L] in
theorem IsPadicMaximizer.sub_mem_lattice_of_close (h : IsPadicMaximizer ι X.θ a₀) (t : p ≠ 3) {a a' : RationalCoordinatePair (Fin g)} {N : ℕ}
    (n : ¬ p ∣ N)
    (o : N • (a - a') ∈ integerLattice2 _) {κ : RationalAlgebraicClosure} (k : ∀ b,
      ‖ι (rationalThetaCoordinates 9 E X.θ a b - κ * rationalThetaCoordinates 9 E X.θ a' b)‖ < ‖ι (X.θ a₀)‖) :
    a - a' ∈ integerLattice2 _ := by
  obtain ⟨R, F, _, _, _, ρ, -, hR, hρ, -⟩ := exists_residue_map_with_surjective_integers ι
  have m₀ := h.1
  have pos : 0 < ‖ι (X.θ a₀)‖ := norm_pos_iff.2 ((_root_.map_ne_zero ι).2 m₀)
  let w (s : ℚ) : R :=
    ⟨E s, (hR _).2 (oddChar.padic_norm_character_eq_one (oddChar.quartic_laws_of_complex_realization X.thetaRelation) s).le⟩
  let ϑ (c : RationalCoordinatePair (Fin g)) : R := ⟨X.θ c / X.θ a₀, (hR _).2 (by
    rw [map_div₀, norm_div]
    exact div_le_one_of_le₀ (h.2 c).1 pos.le)⟩
  have hθ (c) : X.θ c = X.θ a₀ * ϑ c := (mul_div_cancel₀ _ m₀).symm
  have hThetaRel2 : RationalThetaLaws 3 (fun s => ρ (w s)) fun c => ρ (ϑ c) :=
    RationalThetaLaws.map_of_injective_and_smul (f := R.subtype) R.subtype_injective ρ m₀ (by
      have := X.thetaData2.hThetaRel2 3 (by decide)
      rwa [funext hθ] at this)
  have three : ((3 : ℕ) : F) ≠ 0 := fun q =>
    t ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_three).1 ((CharP.cast_eq_zero_iff F p 3).1 q))
  have supp : hasNonvanishingTorsionShift 3 fun c => ρ (ϑ c) :=
    fun c => (h.2 c).2.imp fun b hb => ⟨hb.1, fun q => by
    have := (hρ _).1 q
    rw [map_div₀, norm_div, hb.2, div_self pos.ne'] at this
    exact lt_irrefl _ this⟩
  have prim : hasPrimitiveCharacterValues fun s => ρ (w s) := fun m hm => by
    have m0 : m ≠ 0 := by
      rintro rfl
      simp at hm
    have : NeZero (m : F) := ⟨hm⟩
    have root : IsPrimitiveRoot (w (2 / m)) m := by
      refine IsPrimitiveRoot.of_map_of_injective (f := e.comp R.subtype) ?_
        (e.injective.comp Subtype.val_injective)
      convert Complex.isPrimitiveRoot_exp m m0 using 1
      change e (E _) = _
      rw [X.thetaRelation.ex, expPiI]
      congr 1
      push_cast
      ring
    rw [← Polynomial.isRoot_cyclotomic_iff, ← Polynomial.map_cyclotomic m ρ]
    exact (root.isRoot_cyclotomic (Nat.pos_of_ne_zero m0)).map
  obtain ⟨x, v, v'⟩ : ∃ x : RationalCoordinatePair (Fin g) → BoundedCoordinatePair (Fin g) 9 → R,
      (∀ c b, rationalThetaCoordinates 9 (fun s => ρ (w s)) (fun c => ρ (ϑ c)) c b = ρ (x c b)) ∧ ∀ c b,
        rationalThetaCoordinates 9 E X.θ c b = X.θ a₀ * x c b :=
    ⟨fun c b => w (rationalSymplecticPairing (boundedToRationalPair b) (9 • c)) * ϑ (9 • c + boundedToRationalPair b),
      fun c b => (map_mul ρ _ _).symm, fun c b => by
      rw [rationalThetaCoordinates, hθ (9 • c + boundedToRationalPair b), mul_left_comm, MulMemClass.coe_mul]⟩
  have controlled_approx_of_same_point (b) : ‖ι (x a b - κ * x a' b)‖ < 1 := by
    have := k b
    rwa [v', v', mul_left_comm, ← mul_sub, map_mul, norm_mul, mul_lt_iff_lt_one_right pos] at this
  have law : HasAdditionLaw 3 (rationalThetaCoordinates 9 (fun s => ρ (w s)) fun c => ρ (ϑ c)) :=
    theta_coordinates_addition_law hThetaRel2 (by decide) three supp
  have κ₁ : κ ∈ R := by
    obtain ⟨b, hb⟩ := Function.ne_iff.1 (law.ne a')
    rw [v] at hb
    have := (hR _).1 (R.sub_mem (x a b).2 ((hR _).2 (controlled_approx_of_same_point b).le))
    rw [sub_sub_cancel, map_mul, norm_mul] at this
    exact (hR _).2 ((le_mul_of_one_le_right (norm_nonneg _) (not_lt.1 (mt (hρ _).2 hb))).trans this)
  obtain ⟨d, hd⟩ := translate_proportional law (a := a) (a' :=
    a') (c := ρ ⟨κ, κ₁⟩) (funext fun b => by
    rw [Pi.smul_apply, v, v, smul_eq_mul, ← map_mul, ← sub_eq_zero, ← map_sub]
    exact (hρ _).2 (controlled_approx_of_same_point b)) (-a')
  rw [add_neg_cancel, ← sub_eq_add_neg] at hd
  exact torsion_theta_separates_zero hThetaRel2 Nat.prime_three three supp prim
    (mt (CharP.cast_eq_zero_iff F p N).1 n) o hd

private theorem exists_scalar_of_fixes_level_162 {τ : absoluteFixingGroup L} (f : FixesTorsion2 X.Φ τ (2 * 9 ^ 2))
    {a a' : RationalCoordinatePair (Fin g)} (u : X.Φ τ a = a') :
    ∃ c : RationalAlgebraicClosure, ∀ b, τ.1 (rationalThetaCoordinates 9 E X.θ a b) = c * rationalThetaCoordinates 9 E X.θ a' b := by
  have h := X.thetaData2.hThetaRel2 2 le_rfl
  have nine : (9 : ℕ) ≠ 0 := by decide
  obtain ⟨m, m₀, hm⟩ := oddChar.exists_nsmul_mem_lattice2 a
  obtain ⟨U, u₁, secondVolume, u₃⟩ := exists_theta_lift_fixing_divisors X.thetaData2 τ (N := 2 * 9 ^ 2 * m) (by
    positivity)
  have ha : (2 * 9 ^ 2 * m) • a ∈ integerLattice2 _ :=
    smul_mem_lattice_of_dvd (dvd_mul_left _ _) hm
  have w := theta_coords_add_lattice h nine a' (QuotientAddGroup.eq_iff_sub_mem.1
    ((secondVolume a ha).symm.trans u))
  rw [add_sub_cancel] at w
  refine ⟨_, fun b => Eq.trans ?_ (congrFun w b)⟩
  have hb := nsmul_bounded_pair_mem_lattice nine b
  obtain ⟨y, y₁, y₂, y₃⟩ := exists_lattice_shift_trivial_phase2 h nine (u₃ _ (dvd_mul_right _ _) f) hb
  replace hb : (2 * 9 ^ 2 * m) • boundedToRationalPair b ∈ integerLattice2 _ :=
    smul_mem_lattice_of_dvd ⟨18 * m, by ring⟩ hb
  replace ha : (2 * 9 ^ 2 * m) • 9 • a ∈ integerLattice2 _ :=
    smul_comm 9 (2 * 9 ^ 2 * m) a ▸ nsmul_mem ha 9
  rw [rationalThetaCoordinates, rationalThetaCoordinates, map_mul, (u₁.2 _ hb).2 _ ha, (u₁.2 _ (by
    rw [smul_add]; exact add_mem ha hb)).1, map_add, map_nsmul,
    y₂, ← add_assoc, h.hPeriodic18 _ _ y₁, ← mul_assoc, ← h.add,
      ← mul_one (E (rationalSymplecticPairing (boundedToRationalPair b) _)), ← y₃, ← h.add]
  congr 2
  simp only [rational_pairing_eq_form, map_add, LinearMap.add_apply]
  linear_combination rational_symplectic_form_swap y (9 • U a)

theorem IsPadicMaximizer.fixesTorsion_of_coprime2 (h : IsPadicMaximizer ι X.θ a₀) (t : p ≠ 3) {τ : absoluteFixingGroup L}
    (f : IsResiduePowerAction ι 1 τ.1) (fx : FixesTorsion2 X.Φ τ 162)
    {N : ℕ} (n : ¬ p ∣ N) : FixesTorsion2 X.Φ τ N := by
  intro y o
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
  obtain ⟨a', q⟩ := QuotientAddGroup.mk_surjective (X.Φ τ a)
  obtain ⟨c, hc⟩ := exists_scalar_of_fixes_level_162 fx q.symm
  have pos : 0 < ‖ι (X.θ a₀)‖ := norm_pos_iff.2 ((_root_.map_ne_zero ι).2 h.1)
  refine q.symm.trans (QuotientAddGroup.eq_iff_sub_mem.2
    (h.sub_mem_lattice_of_close t n (κ := c * X.θ a₀ / τ.1 (X.θ a₀))
    ((QuotientAddGroup.eq_zero_iff _).1 ?_) fun b => ?_)).symm
  · rw [QuotientAddGroup.mk_nsmul, QuotientAddGroup.mk_sub, q, smul_sub, ← map_nsmul, o, map_zero,
      sub_zero]
  have := f (rationalThetaCoordinates 9 E X.θ a b / X.θ a₀) (by
    rw [map_div₀, norm_div, rationalThetaCoordinates, map_mul, norm_mul,
      oddChar.padic_norm_character_eq_one (oddChar.quartic_laws_of_complex_realization X.thetaRelation), one_mul]
    exact div_le_one_of_le₀ (h.2 _).1 pos.le)
  rw [← mul_lt_iff_lt_one_right pos, ← norm_neg (ι (_ - _)), ← norm_mul, ← map_neg, ← map_mul,
    map_div₀ τ.1, hc] at this
  convert this using 3
  have := h.1
  field_simp
  ring

omit [NumberField L] in
private theorem fixes_torsion_mul_three_pow {τ : absoluteFixingGroup L} {A : ℕ} (hA : A ≠ 0)
    (h₁ : FixesTorsion2 X.Φ τ A)
    (h₂ : ∀ j, FixesTorsion2 X.Φ τ (3 ^ j)) (j : ℕ) : FixesTorsion2 X.Φ τ (A * 3 ^ j) := by
  intro D h
  obtain ⟨k, c, hc, d, hd⟩ := exists_coprime_mul_pow_dvd (r := 3) A hA
  obtain ⟨x, y, u⟩ := Nat.isCoprime_iff_coprime.2 (hc.pow_right (k + j))
  have split : D = x • c • D + y • 3 ^ (k + j) • D := by
    rw [← natCast_zsmul, ← natCast_zsmul, smul_smul, smul_smul, ← add_smul, u, one_smul]
  rw [split, map_add, map_zsmul, map_zsmul, h₂ (k + j) (c • D) (by
    rw [smul_smul, show 3 ^ (k + j) * c = d * (A * 3 ^ j) by
      rw [pow_add]; linear_combination 3 ^ j * hd, mul_smul, h, smul_zero]), h₁ _ (by
    rw [smul_smul, show A * 3 ^ (k + j) = 3 ^ k * (A * 3 ^ j) by ring, mul_smul, h, smul_zero])]

theorem exists_padic_maximizer (t : p ≠ 3) (u : ∀ τ : absoluteFixingGroup L, IsResiduePowerAction ι 1 τ.1 → ∀ j,
    FixesTorsion2 X.Φ τ (3 ^ j)) :
    ∃ a₀, 3 • a₀ ∈ integerLattice2 _ ∧ IsPadicMaximizer ι X.θ a₀ := by
  obtain ⟨a₀, z₀, hMaxLe6⟩ :=
    (theta_laws_map (X.thetaData2.hThetaRel2 3 (by decide)) ι).exists_global_theta_norm_maximum (by
      decide)
    (padic_norm_nat_eq_one_of_not_dvd2 fun d =>
      t ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_three).1 d))
    (theta_translate_norm_bound_of_model X.thetaRelation.sg (by decide) e X.thetaRelation.hFourier ι) fun N N₀ => by
      obtain ⟨K, _, le, hK⟩ := exists_number_field_fixing_torsion2 X.thetaData2 (A := 2 * N ^ 2) (by positivity)
      obtain ⟨ρ, ρ₁, hρ⟩ := exists_padic_norm_base ι K
      refine ⟨ρ, ρ₁, fun a j ha => ?_⟩
      obtain ⟨w, hw⟩ := IndexSet.inertia_fixed_norm_descent K p ι (X.θ a) fun σ hσ =>
        theta_fixed_of_fixes_twice_square X.thetaData2 (g := transfer15 le σ) (m := N * 3 ^ j) (by
          positivity) (by
          rw [show 2 * (N * 3 ^ j) ^ 2 = 2 * N ^ 2 * 3 ^ (2 * j) by ring]
          exact fixes_torsion_mul_three_pow (by positivity) (hK σ) (u _ hσ) _) ha
      by_cases w₀ : w = 0
      · left
        simpa [w₀] using hw
      · exact Or.inr (hw ▸ hρ w w₀)
  obtain ⟨b, b₁, b₂⟩ := (hMaxLe6 0).2
  rw [zero_add] at b₂
  refine ⟨b, b₁, fun d => z₀ (norm_eq_zero.1 (by rw [← b₂, d, map_zero, norm_zero])), ?_⟩
  rwa [b₂]

end Reduction24

end
