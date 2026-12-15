/- Reading edition
Constructs theta data for compatible families of period maps and transfers prime-to-p
torsion invariance to a new model over a suitable field extension.
-/

import P.ExplicitBounds.T.ThetaModelsAndTwoPrimaryInertia
import P.ExplicitBounds.E.EightfoldSymplecticLatticeDuality
import P.ExplicitBounds.T.ThetaPullbacksAndGaloisRealizations
import P.ExplicitBounds.U.UltrametricThetaMaximaAndTorsion

section

section
open ArithBounds.Embedding6 ArithBounds.CoordinateBoundParameters
open Matrix Module
noncomputable section
namespace ArithBounds.AbelianVariety2.Abelian2

variable {K M L : AlgebraicIntermediateField} [NumberField K] [NumberField M] [NumberField L] {A : AbelianVariety4 K}
    {e : RationalAlgebraicClosure →+* ℂ}
  {ε : ℚ → RationalAlgebraicClosure} {g l : ℕ} {X : AlgebraicThetaModel M e ε (Fin g)}
    {π : RationalCoordinatePair (Fin g) →+ AlgebraicPoints2 A} {n ι : Type} [Fintype n]
  [DecidableEq n] [Fintype ι] {W : Matrix n n ℂ} {φ : ι → RationalCoordinatePair n →ₗ[ℚ] RationalCoordinatePair (Fin g)}

structure IsCompatiblePeriodFamily (X : AlgebraicThetaModel M e ε (Fin g))
    (π : RationalCoordinatePair (Fin g) →+ AlgebraicPoints2 A) (W : Matrix n n ℂ)
    (φ : ι → RationalCoordinatePair n →ₗ[ℚ] RationalCoordinatePair (Fin g)) (l : ℕ) : Prop where
  exists_model_with_given_periods : IsCompatibleTorsionModel A X π
  sg : IsPeriodMatrix W
  iso : PeriodCompatiblePairingFamily W X.Ω φ l
  hSurj28 : ∀ x : ι → RationalCoordinatePair (Fin g), ∃ a, ∀ i, φ i a = x i
  low : ∀ a, (∀ i, π (φ i a) = 0) → a ∈ integerLattice2 n
  up : ∀ a ∈ integerLattice2 n, ∀ i, π (l • φ i a) = 0

def HasLevelEightActionLift (ε : ℚ → RationalAlgebraicClosure) (π : RationalCoordinatePair (Fin g) →+ AlgebraicPoints2 A) (φ : ι →
    RationalCoordinatePair n →ₗ[ℚ] RationalCoordinatePair (Fin g)) (γ : absoluteFixingGroup K) :
    Prop :=
  FixesEightTorsionAndRoot A ε γ ∧ ∃ c : ℕ, c ≠ 0 ∧
    ∀ (N : ℕ) (U : RationalCoordinatePair (Fin g) →ₗ[ℚ] RationalCoordinatePair (Fin g)), c ∣ N →
    (∀ a, π (N • a) = 0 → γ • π a = π (U a) ∧
      ∀ b, π (N • b) = 0 → γ.1 (ε (rationalSymplecticPairing a b)) = ε (rationalSymplecticPairing (U a) (U b))) →
    ∃ U' : RationalCoordinatePair n →ₗ[ℚ] RationalCoordinatePair n, (∀ i a, φ i (U' a) = U (φ i a)) ∧
      ∀ a, 8 • a ∈ integerLattice2 n → U' a - a ∈ integerLattice2 n

def InertiaFixesTorsionAbove {C : Type} [AddCommGroup C] (w : absoluteFixingGroup K → C → C) (m : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (i : RationalAlgebraicClosure →+* PadicAlgCl p) (γ : absoluteFixingGroup K), m < p →
    IsResiduePowerAction i 1 γ.1 →
    ∀ (N : ℕ) y, ¬ p ∣ N → N • y = 0 → w γ y = y

end ArithBounds.AbelianVariety2.Abelian2

end

end

section
open ArithBounds.Embedding6 ArithBounds.CoordinateBoundParameters
open Matrix Module
noncomputable section
namespace ArithBounds.AbelianVariety2.Abelian2

variable {K M : AlgebraicIntermediateField} {A B C : AbelianVariety4 K} {e : RationalAlgebraicClosure →+* ℂ} {ε : ℚ →
    RationalAlgebraicClosure} {g : ℕ} {π : RationalCoordinatePair (Fin g) →+ AlgebraicPoints2 A}
variable {l : ℕ}

theorem exists_theta_product_pullback {n n' ι : Type} [Fintype n] [DecidableEq n] [Fintype n']
    [DecidableEq n'] [Fintype ι]
    {Ω : Matrix n n ℂ} {Ω' : Matrix n' n' ℂ} {φ : ι → RationalCoordinatePair n →ₗ[ℚ] RationalCoordinatePair n'} {N : ℕ}
      (h : PeriodCompatiblePairingFamily Ω Ω' φ N)
    (hPeriod12 : IsPeriodMatrix Ω) (hPeriodLower : IsPeriodMatrix Ω') :
      ∃ T : ι → RealCoordinatePair n → RealCoordinatePair n', (∀ i a, T i (rationalToRealPair a) = rationalToRealPair (φ i a)) ∧
      ∀ F, IsThetaForm Ω' 1 F → IsThetaForm Ω 1 (fun a => ∏ i, F (T i a)) ∧ ∀ w,
        (∀ i, twisted_translate 1 (rationalToRealPair (φ i w)) F = F) →
        twisted_translate 1 (rationalToRealPair w) (fun a => ∏ i, F (T i a)) = fun a => ∏ i, F (T i a) := by
  choose T hT using fun i => exists_continuous_real_extension2 (φ i)
  choose A hA using h.lin
  have s : ∀ x y, ∑ i, symplecticPairing3 (T i x) (T i y) = symplecticPairing3 x y :=
    fun x y => denseRange_real_pair_cast.induction_on₂
    (p := fun x y => ∑ i, symplecticPairing3 (T i x) (T i y) = symplecticPairing3 x y)
    (isClosed_eq (by unfold symplecticPairing3; fun_prop) (by
      unfold symplecticPairing3; fun_prop)) (fun a b => by
      simp only [hT, symplectic_real_pair_cast]
      exact_mod_cast h.sum a b) x y
  refine ⟨fun i => T i, hT, fun u hu => ⟨IsThetaForm.abelianProd hPeriod12 (l := fun _ => 1) (fun _ =>
    hPeriodLower)
    (fun _ => hu) (fun i => (T i).toLinearMap) A (fun i x => denseRange_real_pair_cast.induction_on
      (p := fun x => periodMap Ω' (T i x) = A i *ᵥ periodMap Ω x) x
      (isClosed_eq (by unfold periodMap complexifyVector; fun_prop) (by
        unfold periodMap complexifyVector; fun_prop)) fun a => by
        rw [hT, hA]) (by simpa using s), fun w hw => funext fun x => ?_⟩⟩
  rw [twisted_translate, ← s, Complex.ofReal_sum, Finset.mul_sum,
    show ∀ f : ι → ℂ, expPiI (∑ i, f i) = ∏ i, expPiI (f i) from fun f => by
      rw [expPiI, Finset.mul_sum, Complex.exp_sum]; rfl, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  beta_reduce
  rw [map_add, hT]
  exact congrFun (hw i) _

end ArithBounds.AbelianVariety2.Abelian2

end

end

section
open ArithBounds.Embedding6 ArithBounds.CoordinateBoundParameters
open Matrix Module
noncomputable section
namespace ArithBounds.AbelianVariety2.Abelian2

variable {K M L : AlgebraicIntermediateField} [NumberField K] [NumberField M] [NumberField L] {A : AbelianVariety4 K}
    {e : RationalAlgebraicClosure →+* ℂ}
  {ε : ℚ → RationalAlgebraicClosure} {g l : ℕ} {X : AlgebraicThetaModel M e ε (Fin g)}
    {π : RationalCoordinatePair (Fin g) →+ AlgebraicPoints2 A} {n ι : Type} [Fintype n]
  [DecidableEq n] [Fintype ι] {W : Matrix n n ℂ} {φ : ι → RationalCoordinatePair n →ₗ[ℚ] RationalCoordinatePair (Fin g)}

theorem IsCompatiblePeriodFamily.exists_theta_data_with_action_lifts (z : IsCompatiblePeriodFamily X π W φ l) :
    ∃ c θ, ComplexThetaRealization e W c ε θ ∧ ∀ γ : absoluteFixingGroup K, HasLevelEightActionLift ε π φ γ → ∀ N : ℕ, N ≠ 0 →
      ∃ U, respectsThetaAndPairingOnTorsion ε θ γ.1 N U ∧
      ∀ a, N • a ∈ integerLattice2 _ → ∀ i, γ • π (φ i a) = π (φ i (U a)) := by
  classical
  have h := z.exists_model_with_given_periods
  have s := z.sg
  have iso := z.iso
  obtain ⟨d₀, G, y2⟩ :
    ∃ (d : ℂ) (G : RationalCoordinatePair n → RationalAlgebraicClosure), ∀ a, theta7 W (rationalToRealPair a) = d * e (G a) :=
    let ⟨_, _, d, _, _, k⟩ := iso.exists_theta_pullback_sum s X.thetaRelation
    ⟨d, _, k⟩
  obtain ⟨β, hβ⟩ := exists_nonzero_half_theta_translate ⟨s, X.thetaRelation.ex, y2⟩ 0
  have b1 := nsmul_bounded_pair_mem_lattice two_ne_zero β
  generalize boundedToRationalPair β = b at b1 hβ
  have hStepAux5 : G b ≠ 0 := fun z => hβ (by simp [algebraicThetaTranslate2, z])
  obtain ⟨c, θ, thetaRelation, hThetaProp⟩ : ∃ c θ, ComplexThetaRealization e W c ε θ ∧ θ b = 1 :=
    ⟨d₀ * e (G b), fun a => G a / G b,
    ⟨s, X.thetaRelation.ex, fun a => by rw [y2, mul_assoc, ← map_mul, mul_div_cancel₀ _ hStepAux5]⟩, div_self hStepAux5⟩
  have c0 := left_ne_zero_of_mul (exists_nonzero_half_theta_translate thetaRelation 0).choose_spec
  have t' : RationalThetaLaws 2 ε θ := RationalThetaLaws.map_of_injective_and_smul e.injective (RingHom.id _) c0 (by
    convert theta_satisfies_addition_law s two_ne_zero using 2
    exacts [thetaRelation.ex _, (thetaRelation.hFourier _).symm])
  obtain ⟨R, r₁, r₂⟩ := exists_theta_product_pullback iso s X.thetaRelation.sg
  refine ⟨c, θ, thetaRelation, fun γ ⟨f, k, hK6, hk⟩ N hNNe6 => ?_⟩
  have : Countable RationalAlgebraicClosure := Cardinal.mk_le_aleph0_iff.1 (by
    have : Algebra.IsAlgebraic ℚ RationalAlgebraicClosure := AlgebraicClosure.isAlgebraic ℚ
    exact (Algebra.IsAlgebraic.cardinalMk_le_max ℚ RationalAlgebraicClosure).trans (by simp))
  obtain ⟨σ, hσ⟩ := exists_complex_aut_of_countable_field e (e.comp (γ.1 : RationalAlgebraicClosure →+* RationalAlgebraicClosure))
  replace hσ : ∀ x, σ (e x) = e (γ.1 x) := hσ
  obtain ⟨F, f₁, f₂, f₃⟩ := h.theta_and_pairing_lifts_of_fix_eight f
  have hlNe6 := iso.ne
  obtain ⟨J, hJ⟩ : ∃ J, J = 16 * l * N := ⟨_, rfl⟩
  obtain ⟨U, d, hU⟩ := f₃ (k * (l * J)) (by rw [hJ]; positivity)
  obtain ⟨U', pu, fx⟩ := hk _ U (dvd_mul_right _ _) fun a m => ⟨(hU a m).1, (hU a m).2.2⟩
  have lv : ∀ a, J • a ∈ integerLattice2 _ → ∀ i, π ((k * (l * J)) • φ i a) = 0 := fun a m i => by
    rw [mul_smul, map_nsmul, mul_smul, ← map_nsmul (φ i),
      show π (l • φ i _) = 0 from z.up _ m i, smul_zero]
  have ul : ∀ a ∈ integerLattice2 _, U' a ∈ integerLattice2 _ :=
    fun a m => by simpa using add_mem (fx a (nsmul_mem m 8)) m
  have hNegS := character_finset_sum t' (Finset.univ : Finset ι)
  have sg : ∀ a, J • a ∈ integerLattice2 _ → ∀ a', J • a' ∈ integerLattice2 _ →
    γ.1 (ε (rationalSymplecticPairing a a')) = ε (rationalSymplecticPairing (U' a) (U' a')) :=
    fun a m a' m' => by
      rw [← iso.sum, ← iso.sum (U' a), hNegS, hNegS, map_prod]
      exact Finset.prod_congr rfl fun i _ => by
        rw [pu, pu, (hU _ (lv a m i)).2.2 _ (lv a' m' i)]
  obtain ⟨V', hV⟩ := exists_continuous_real_extension2 U'
  have m0 : 16 * l ≠ 0 := by positivity
  have := NeZero.mk m0
  have progression2 : ∀ x, ∃ a ∈ integerLattice2 n, rationalToRealPair a = integerToRealPair x := fun x =>
    (exists_rational_pair_of_torsion (lattice_cast_is_torsion x)).imp fun a k =>
      ⟨mem_lattice_iff_real_int_pair.2 ⟨x, k⟩, k⟩
  have carryDifference : 16 * l ∣ J := hJ ▸ dvd_mul_right _ _
  obtain ⟨d', hd⟩ := transformed_theta_proportional (σ := σ) (m := 16 * l) s s ⟨8 * l, by
    ring⟩ (r₂ _ X.thetaRelation.sg.theta_is_theta_form).1
    (r₂ F f₁).1 (by
      obtain ⟨β, k⟩ := exists_nonzero_half_theta_translate X.thetaRelation 0
      obtain ⟨a, ha⟩ := z.hSurj28 fun _ => boundedToRationalPair β
      refine Function.ne_iff.2 ⟨rationalToRealPair a, Finset.prod_ne_zero_iff.2 fun i _ => ?_⟩
      rw [r₁, ha, X.thetaRelation.hFourier]
      intro o
      refine k ?_
      rw [algebraicThetaTranslate2, map_mul, mul_left_comm, zero_add, o, mul_zero])
    (fun x => by
      obtain ⟨a, m, q⟩ := progression2 x
      rw [← q, ← real_pair_cast_nsmul]
      refine (r₂ _ X.thetaRelation.sg.theta_is_theta_form).2 _ fun i => ?_
      obtain ⟨y, p⟩ := mem_lattice_iff_real_int_pair.1 (nsmul_mem (iso.den i a m) 8)
      rw [map_nsmul, show 16 * l = 2 * (8 * l) by
        ring, mul_smul, real_pair_cast_nsmul, mul_smul, p]
      exact theta_translate_double_lattice X.thetaRelation.sg y)
    (fun x => by
      obtain ⟨a, m, q⟩ := progression2 x
      rw [← q, ← real_pair_cast_nsmul]
      refine (r₂ F f₁).2 _ fun i => ?_
      rw [map_nsmul, mul_smul]
      exact f₂ _ (z.up a m i))
    V'.toLinearMap (((integerLattice2 _).comap (nsmulAddMonoidHom J)).map
      ratPairToRealLinear.toAddMonoidHom)
    (c := ∏ _i : ι, σ X.c * d)
    (fun x => by
      obtain ⟨a, m, q⟩ := progression2 x
      obtain ⟨a, rfl⟩ := exists_nsmul_eq_rational_pair two_ne_zero a
      obtain ⟨y, p⟩ :=
        mem_lattice_iff_real_int_pair.1 (fx a (nsmul_mem_lattice_of_dvd3 (by
          decide) m))
      refine ⟨y, ?_⟩
      rw [lattice_cast_add, lattice_cast_zsmul, ← p, ← q, Int.cast_ofNat,
        ← Nat.cast_ofNat (R := ℝ), ← real_pair_cast_nsmul,
        ← real_pair_cast_add, smul_sub, add_sub_cancel, ← map_nsmul]
      exact hV _)
    (fun x x' p => by
      obtain ⟨a, m, q⟩ := progression2 x
      obtain ⟨a', m', q'⟩ := progression2 x'
      obtain ⟨a, rfl⟩ := exists_nsmul_eq_rational_pair m0 a
      rw [← q, ← q', ← real_pair_cast_nsmul] at p
      obtain rfl : U' a = a' := nsmul_right_injective m0
        ((map_nsmul U' _ _).symm.trans (rational_to_real_injective2 ((hV _).symm.trans p)))
      obtain ⟨y, o⟩ :=
        mem_lattice_iff_real_int_pair.1 (mem_lattice_of_integral_pairings
        (a := a) fun w n => by
        obtain ⟨j, hj⟩ := symplectic_pairing_integral2 m' (ul w n)
        have u := congrArg (fun t => t * t) (sg a (nsmul_mem_lattice_of_dvd3 carryDifference m) w
          (nsmul_mem n _))
        beta_reduce at u
        rw [← map_mul, ← t'.add, ← t'.add, hj, ← two_mul (j : ℚ), character_two_mul_int2 t',
          map_eq_one_iff _
          γ.1.injective] at u
        obtain ⟨i, hi⟩ := is_integer_of_exp_two_pi_i_eq_one (r := (rationalSymplecticPairing a w : ℚ)) (by
          rw [← map_one e, ← u, thetaRelation.ex]
          push_cast
          rw [two_mul])
        exact ⟨i, by exact_mod_cast hi⟩)
      exact ⟨y, by rw [← q, real_pair_cast_nsmul, o]⟩)
    (by
      rintro _ ⟨a, m, rfl⟩
      change σ (∏ i, theta7 X.Ω (R i (rationalToRealPair a))) = _ * ∏ i, F (R i (V' (rationalToRealPair a)))
      rw [hV, map_prod, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => by
        rw [r₁, r₁, X.thetaRelation.hFourier, map_mul, hσ, (hU _ (lv a m i)).2.1, pu, mul_assoc])
    (by
      rintro _ ⟨a, m, rfl⟩ _ ⟨a', m', rfl⟩
      change σ (expPiI (symplecticPairing3 (rationalToRealPair a) (rationalToRealPair a'))) = expPiI
        (symplecticPairing3 (V' (rationalToRealPair a)) (V' (rationalToRealPair a')))
      rw [hV, hV, symplectic_real_pair_cast, symplectic_real_pair_cast, Complex.ofReal_ratCast,
        Complex.ofReal_ratCast, ← thetaRelation.ex, ← thetaRelation.ex,
        hσ, sg a m a' m'])
    (fun x => (progression2 x).imp fun a k => ⟨nsmul_mem k.1 J, k.2⟩)
    fun β => ⟨boundedToRationalPair β,
      nsmul_mem_lattice_of_dvd3 carryDifference (nsmul_bounded_pair_mem_lattice m0 β),
      real_cast_torsion_representative β⟩
  have key : ∀ a, J • a ∈ integerLattice2 _ → σ c * e (γ.1 (θ a)) = d' * c * e (θ (U' a)) :=
    fun a m => by
    have : σ (theta7 W (rationalToRealPair a)) = d' * theta7 W (V' (rationalToRealPair a)) :=
      hd _ ⟨a, m, rfl⟩
    rwa [hV, thetaRelation.hFourier, thetaRelation.hFourier, map_mul, hσ, ← mul_assoc] at this
  have hK6 := key b (nsmul_mem_lattice_of_dvd3 (Dvd.dvd.trans ⟨8 * l, by ring⟩ carryDifference) b1)
  obtain ⟨w, hWidthBound, two_mul_dist_le_of_geodesics, hMul7⟩ := exists_lattice_shift_trivial_phase2 t' two_ne_zero fx b1
  rw [two_mul_dist_le_of_geodesics, t'.hPeriodic18 b w hWidthBound, hMul7, hThetaProp, one_mul, map_one, map_one, mul_one, mul_one] at hK6
  have up : ∀ {a : RationalCoordinatePair n}, N • a ∈ integerLattice2 _ → J • a ∈ integerLattice2 _ :=
    nsmul_mem_lattice_of_dvd3 (hJ ▸ dvd_mul_left _ _)
  refine ⟨U', ⟨ul, fun a m => ⟨e.injective (mul_left_cancel₀ ((_root_.map_ne_zero σ).2 c0) ?_),
    fun a' m' => sg a (up m) a' (up m')⟩⟩, fun a m i => (hU _ (lv a (up m) i)).1.trans
      (congrArg π (pu i a).symm)⟩
  rw [key a (up m), hK6]

end ArithBounds.AbelianVariety2.Abelian2

end

end

section
open ArithBounds.Embedding6 ArithBounds.CoordinateBoundParameters
open Matrix Module
noncomputable section
namespace ArithBounds.AbelianVariety2.Abelian2

variable {K M L : AlgebraicIntermediateField} [NumberField K] [NumberField M] [NumberField L] {A : AbelianVariety4 K}
    {e : RationalAlgebraicClosure →+* ℂ}
  {ε : ℚ → RationalAlgebraicClosure} {g l : ℕ} {X : AlgebraicThetaModel M e ε (Fin g)}
    {π : RationalCoordinatePair (Fin g) →+ AlgebraicPoints2 A} {n ι : Type} [Fintype n]
  [DecidableEq n] [Fintype ι] {W : Matrix n n ℂ} {φ : ι → RationalCoordinatePair n →ₗ[ℚ] RationalCoordinatePair (Fin g)}
omit [NumberField K] [NumberField M]

theorem IsCompatibleTorsionModel.identity_period_family (h : IsCompatibleTorsionModel A X π) (hlNe6 : l ≠ 0)
    (k : ∀ a ∈ integerLattice2 _, π (l • a) = 0) :
    IsCompatiblePeriodFamily X π X.Ω (fun _ : Unit => .id) l :=
  ⟨h, X.thetaRelation.sg, ⟨fun _ => period_compatible_id2, by simp, hlNe6, fun _ _ q => nsmul_mem q _⟩,
    fun x => ⟨x (), fun _ => rfl⟩, fun _ q => h.ker.1 (q ()), fun a q _ => k a q⟩

theorem IsCompatibleTorsionModel.identity_level_eight_action_lift (h : IsCompatibleTorsionModel A X π) (hlNe6 : l ≠ 0)
    (k : ∀ a ∈ integerLattice2 _, π (l • a) = 0) {γ : absoluteFixingGroup K}
    (r : γ.1 (ε (1 / 8)) = ε (1 / 8)) (f : ∀ P : AlgebraicPoints2 A, (8 * l) • P = 0 → γ • P = P) :
    HasLevelEightActionLift ε π (fun _ : Unit => .id) γ := by
  refine ⟨⟨fun P q => f P (by rw [mul_comm, mul_smul, q, smul_zero]), r⟩, 8 * l, by positivity,
    fun N U ⟨d, hd⟩ u => ⟨U, fun _ _ => rfl, fun a q => h.ker.1 ?_⟩⟩
  have : (8 * l) • π a = 0 := by rw [← map_nsmul, mul_comm, mul_smul, k _ q]
  rw [AddMonoidHom.mem_ker, map_sub, ← (u a (by
    rw [map_nsmul, hd, mul_comm, mul_smul, this, smul_zero])).1, f _ this, sub_self]

end ArithBounds.AbelianVariety2.Abelian2

end

end

section
open ArithBounds.ThetaUniformization ArithBounds.Embedding6 ArithBounds.CoordinateBoundParameters
open Matrix Module
noncomputable section
namespace ArithBounds.AbelianVariety2.Abelian2

variable {K M : AlgebraicIntermediateField} {A : AbelianVariety4 K} {e : RationalAlgebraicClosure →+* ℂ} {ε : ℚ →
    RationalAlgebraicClosure} {g : ℕ} {X : AlgebraicThetaModel M e ε (Fin g)}
  {π : RationalCoordinatePair (Fin g) →+ AlgebraicPoints2 A} {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n']
    [DecidableEq n']

theorem exists_eightfold_change_with_factor {L : AddSubgroup (RationalCoordinatePair n)} (h : L ≤ integerLattice2 n) {m : ℕ}
    (m0 : m ≠ 0)
    (k : ∀ a ∈ integerLattice2 n, m • a ∈ L) : ∃ T l, IsEightfoldSymplecticChange L T l ∧
      ∃ i, ∀ a, T.symm (blockInclusion (m := fun _ : Fin 8 => n) i a) ∈ integerLattice2 _ → a ∈ L := by
  obtain ⟨A, s, a₁, a₂, e⟩ := exists_fourfold_scaled_orthogonal m0
  let σ : Fin 4 ⊕ Fin 4 ≃ Fin 8 := finSumFinEquiv
  let p : RationalCoordinatePair (EightfoldIndex n) →ₗ[ℚ] Fin 4 → RationalCoordinatePair n :=
    LinearMap.pi fun i => rationalBlockProjection (σ (.inl i))
  let q : RationalCoordinatePair (EightfoldIndex n) →ₗ[ℚ] Fin 4 → RationalCoordinatePair n :=
    LinearMap.pi fun i => rationalBlockProjection (σ (.inr i))
  have all : ∀ {P : RationalCoordinatePair n → Prop} {a : RationalCoordinatePair (EightfoldIndex n)}, (∀ i, P (p a i)) →
    (∀ i, P (q a i)) →
      ∀ i, P (rationalBlockProjection i a) := fun h₁ h₂ i => by
    obtain ⟨i | i, rfl⟩ := σ.surjective i
    exacts [h₁ i, h₂ i]
  have pathValue : ∀ u v, ∃ a, p a = u ∧ q a = v := fun u v =>
    ⟨assembleRationalBlocks fun i => Sum.elim u v (σ.symm i), funext fun i => congrArg (Sum.elim u v)
      (σ.symm_apply_apply (.inl i)), funext fun i => congrArg (Sum.elim u v)
      (σ.symm_apply_apply (.inr i))⟩
  have sp : ∀ a b, rationalSymplecticPairing a b = fourfoldPairing (p a) (p b) + fourfoldPairing (q a) (q b) :=
    fun a b => by
    rw [symplectic_eq_sum_blocks, ← σ.sum_comp, Fintype.sum_sum_type, fourfold_pairing_apply,
      fourfold_pairing_apply]
    rfl
  let r := q - fourfoldMatrixAction A ∘ₗ p
  let L' : AddSubgroup (RationalCoordinatePair (EightfoldIndex n)) :=
    { carrier := {a | (∀ i, p a i ∈ symplecticDual L) ∧ ∀ i, r a i ∈ L}
      zero_mem' := by
        rw [Set.mem_ofPred_eq, map_zero, map_zero]
        exact ⟨fun _ => zero_mem _, fun _ => zero_mem _⟩
      add_mem' := fun x y => by
        rw [Set.mem_ofPred_eq, map_add, map_add]
        exact ⟨fun i => add_mem (x.1 i) (y.1 i), fun i => add_mem (x.2 i) (y.2 i)⟩
      neg_mem' := fun x => by
        rw [Set.mem_ofPred_eq, map_neg, map_neg]
        exact ⟨fun i => neg_mem (x.1 i), fun i => neg_mem (x.2 i)⟩ }
  have le : L ≤ symplecticDual L :=
    fun a p b q => integral_pairing_of_mem_lattice (h p) (h q)
  have low : ∀ a, (∀ i, rationalBlockProjection i a ∈ L) → a ∈ L' := fun a x =>
    ⟨fun i => le (x _), fun i => sub_mem (x _) (fourfold_action_mem_subgroup A (u := p a) (fun i => x _) i)⟩
  have up : ∀ a ∈ L', ∀ i, m • rationalBlockProjection i a ∈ integerLattice2 n := fun a x =>
    all (P := fun y => m • y ∈ integerLattice2 n) (fun i =>
      smul_dual_mem_integral_lattice k (x.1 i)) fun i =>
        smul_dual_mem_integral_lattice k (by
      have := add_mem (le (x.2 i)) (fourfold_action_mem_subgroup A x.1 i)
      exact sub_add_cancel (q a i) _ ▸ this)
  have st : StableSelfDualLattice2 (M := ⊥) 1 m L' :=
    ⟨m0, fun a => (eightfold_graph_self_dual2 h m0 k a₁ a₂ e (p a) (q a)).trans
      ⟨fun x b y => sp a b ▸ x _ _ y.1 y.2, fun x u v y₁ y₂ => by
        obtain ⟨b, rfl, rfl⟩ := pathValue u v
        exact sp a b ▸ x b ⟨y₁, y₂⟩⟩,
    fun a x => mem_lattice_iff_blocks.2 fun i => map_nsmul (rationalBlockProjection i) m a ▸ up a x i,
      fun g a a' x y => by
      have := mem_lattice_iff_blocks.1 (QuotientAddGroup.eq_iff_sub_mem.1 x)
      have := sub_mem y (low (m • (a - a')) fun i =>
        map_nsmul (rationalBlockProjection i) m (a - a') ▸ k _ (this i))
      rwa [smul_sub, sub_sub_cancel] at this⟩
  have : NumberField (⊥ : AlgebraicIntermediateField) :=
    { to_finiteDimensional :=
      (inferInstance : FiniteDimensional ℚ (⊥ : IntermediateField ℚ RationalAlgebraicClosure)) }
  obtain ⟨T, t₁, t₂⟩ := st.exists_symplectic_equiv_lattice
  refine ⟨T, m * m, ⟨t₁, mul_ne_zero m0 m0, fun a x => (t₂ a).1 (low _ x), fun a x i =>
    mul_smul m m (rationalBlockProjection i (T a)) ▸ k _ (up _ ((t₂ a).2 x) i), fun y y₁ y₂ a x => (t₂ _).1 ?_⟩,
    σ (.inr 0), fun a x => ?_⟩
  swap
  · have := ((t₂ _).2 x).2 0
    rw [T.apply_symm_apply] at this
    change rationalBlockProjection (n := fun _ : Fin 8 => n) _ _ - fourfoldMatrixAction A (p _) 0 ∈ L at this
    rwa [show p _ = 0 from funext fun i => (block_projection_inclusion _ _ _).trans
      (Pi.single_eq_of_ne (σ.injective.ne Sum.inl_ne_inr) _), map_zero, block_projection_inclusion,
        Pi.single_eq_same,
      Pi.zero_apply, sub_zero] at this
  rw [T.apply_symm_apply]
  have x' := (t₂ a).2 x
  refine ⟨fun i => y₂ _ (x'.1 i), fun i => ?_⟩
  convert y₁ _ (x'.2 i) using 1
  change _ - fourfoldMatrixAction A _ i = y (_ - fourfoldMatrixAction A _ i)
  rw [map_sub, fourfold_matrix_action_apply, fourfold_matrix_action_apply, map_sum]
  simp only [map_zsmul]
  rfl

theorem period_linear_reindex (q : n ≃ n') (W : Matrix n' n' ℂ) :
    IsPeriodCompatible W (W.submatrix q q) (reindexRatPair q) :=
  ⟨(1 : Matrix n' n' ℂ).submatrix q (Equiv.refl _), fun a =>
    (period_map_reindex2 q W (rationalToRealPair a)).trans (by
    rw [submatrix_mulVec_equiv, one_mulVec]; rfl)⟩

end ArithBounds.AbelianVariety2.Abelian2

end

end

end

section

open ArithBounds.AbelianVariety2 ArithBounds.Embedding6 ArithBounds.CoordinateBoundParameters
namespace ArithBounds.TorsionTower

open Matrix Module IntermediateField

variable {K M L : AlgebraicIntermediateField} [NumberField K] [NumberField M] [NumberField L]

theorem exists_torsion_field_of_bounded_degree {C : Type} [AddCommGroup C] (w : absoluteFixingGroup K →* AddMonoid.End C)
    {N c : ℕ}
    (hf : {y : C | N • y = 0}.Finite) (hc : {y : C | N • y = 0}.ncard ≤ c)
    (ho : ∃ S : Finset RationalAlgebraicClosure, ∀ γ : absoluteFixingGroup K, (∀ z ∈ S, γ.1 z = z) → ∀ y, N • y = 0 →
      w γ y = y) :
    ∃ (L : AlgebraicIntermediateField) (_ : NumberField L), K ≤ L ∧ finrank ℚ L ≤ c.factorial * finrank ℚ K ∧
      ∀ γ : absoluteFixingGroup K, (∀ z ∈ L, γ.1 z = z) ↔ ∀ y, N • y = 0 → w γ y = y := by
  have : IsAlgClosure ℚ RationalAlgebraicClosure := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ RationalAlgebraicClosure := IsAlgClosure.isGalois ℚ RationalAlgebraicClosure
  obtain ⟨G, -, h2, h3, h4⟩ := Abelian2.exists_torsion_kernel_index_bound w hf hc
  have h1 : ContainsFiniteSetFixer G := ho.imp fun S k γ q => (h4 γ).2 (k γ q)
  have h5 : finrank ℚ (fixedField (G.map (fixingGroupToRationalAlgAut K))) = G.index * finrank ℚ K := by
    rw [finrank_eq_fixingSubgroup_index, fixing_subgroup_fixed_field_of_open h1,
      Subgroup.index_map_of_injective _ (fixing_group_to_alg_aut_injective K),
        range_fixing_group_to_alg_aut, ← finrank_eq_fixingSubgroup_index]
  refine ⟨fixedField (G.map (fixingGroupToRationalAlgAut K)),
    @NumberField.mk _ _ inferInstance (.of_finrank_pos
    (h5 ▸ Nat.mul_pos h2.bot_lt finrank_pos)), fun z hz => (mem_fixedField_iff _ _).2 ?_,
    h5 ▸ Nat.mul_le_mul_right _ h3, fun γ => Iff.trans ?_ (h4 γ)⟩
  · rintro _ ⟨g, -, rfl⟩
    exact g.2 z hz
  refine (IntermediateField.mem_fixingSubgroup_iff _ (fixingGroupToRationalAlgAut K γ)).symm.trans ?_
  rw [fixing_subgroup_fixed_field_of_open h1,
    Subgroup.mem_map_iff_mem (fixing_group_to_alg_aut_injective K)]

theorem exists_bounded_extension_root_of_unity {ζ : RationalAlgebraicClosure} {N : ℕ} (hN : N ≠ 0) (hζ : ζ ^ N = 1) :
    ∃ (L : AlgebraicIntermediateField) (_ : NumberField L), K ≤ L ∧ ζ ∈ L ∧ finrank ℚ L ≤ finrank ℚ K * N ∧
      ∀ γ : absoluteFixingGroup K, γ.1 ζ = ζ → ∀ z ∈ L, γ.1 z = z := by
  have hi : IsIntegral ℚ ζ := .of_pow hN.bot_lt (hζ ▸ isIntegral_one)
  have := adjoin.finiteDimensional hi
  refine ⟨K ⊔ ℚ⟮ζ⟯, {}, le_sup_left, (le_sup_right : ℚ⟮ζ⟯ ≤ _) (mem_adjoin_simple_self ℚ ζ),
    (finrank_sup_le _ _).trans (Nat.mul_le_mul_left _ ?_), fun γ h z hz => ?_⟩
  · rw [adjoin.finrank hi]
    exact (Polynomial.natDegree_le_natDegree (minpoly.min ℚ ζ (Polynomial.monic_X_pow_sub_C 1 hN)
      (by simp [hζ]))).trans Polynomial.natDegree_X_pow_sub_C.le
  have : K ⊔ ℚ⟮ζ⟯ ≤ ((γ.1 : RationalAlgebraicClosure →+* RationalAlgebraicClosure).eqLocusField
    (RingHom.id RationalAlgebraicClosure)).toIntermediateField
      fun q => SubfieldClass.ratCast_mem _ q := sup_le γ.2 (adjoin_simple_le_iff.2 h)
  exact this hz

variable {A : AbelianVariety4 K} {e : RationalAlgebraicClosure →+* ℂ} {ε : ℚ →
    RationalAlgebraicClosure} {g l : ℕ} {X : AlgebraicThetaModel M e ε (Fin g)}
  {π : RationalCoordinatePair (Fin g) →+ AlgebraicPoints2 A} {n ι : Type} [Fintype n] [DecidableEq n] [Fintype ι]
    {W : Matrix n n ℂ}
  {φ : ι → RationalCoordinatePair n →ₗ[ℚ] RationalCoordinatePair (Fin g)}

theorem exists_model_preserving_torsion_fixing (z : Abelian2.IsCompatiblePeriodFamily X π W φ l) (le : K ≤ L)
    (f : ∀ γ : absoluteFixingGroup L, Abelian2.HasLevelEightActionLift ε π φ (Embedding6.transfer15 le γ)) :
    ∃ Y : AlgebraicThetaModel L e ε n, Y.Ω = W ∧ ∀ (γ : absoluteFixingGroup L) (p : ℕ), p.Prime →
      (∀ (N : ℕ) (P : AlgebraicPoints2 A), ¬ p ∣ N → N • P = 0 → Embedding6.transfer15 le γ • P = P) → ∀ N,
        ¬ p ∣ N → FixesTorsion2 Y.Φ γ N := by
  classical
  obtain ⟨c, θ, thetaRelation, law⟩ := z.exists_theta_data_with_action_lifts
  let w : absoluteFixingGroup L →* AddMonoid.End (AlgebraicPoints2 A) :=
    (DistribMulAction.toAddMonoidEnd (absoluteFixingGroup K) (AlgebraicPoints2 A)).comp (Embedding6.transfer15 le)
  let ρ : ι → RationalCoordinatePair n →+ AlgebraicPoints2 A := fun i => π.comp (φ i).toAddMonoidHom
  have t : ∀ γ a, ∃ a', ∀ i, w γ (ρ i a) = ρ i a' := fun γ a => by
    obtain ⟨N, hNNe6, hN⟩ := exists_nsmul_mem_lattice a
    obtain ⟨U, -, u⟩ := law _ (f γ) N hNNe6
    exact ⟨U a, u a hN⟩
  have low : ∀ a, (∀ i, ρ i a = 0) → a ∈ integerLattice2 n := z.low
  have up : ∀ a ∈ integerLattice2 n, ∀ i, l • ρ i a = 0 :=
    fun a ha i => (map_nsmul π _ _).symm.trans (z.up a ha i)
  obtain ⟨Φ, hΦ⟩ := Abelian2.exists_quotient_action w ρ (integerLattice2 n) low t fun γ a ha => by
    obtain ⟨U, v, u⟩ := law _ (f γ) 1 one_ne_zero
    exact ⟨U a, v.1 a ha, u a (by rwa [one_smul])⟩
  obtain ⟨k, d, hd, coordWeight⟩ := exists_coprime_mul_pow_dvd (r := 2) l z.iso.ne
  have fx : ∀ γ : absoluteFixingGroup L, (∀ (j : ℕ) (P : AlgebraicPoints2 A), 2 ^ j • P = 0 →
    Embedding6.transfer15 le γ • P = P) →
      ∀ j, FixesTorsion2 Φ γ (2 ^ j) := fun γ q j y hy => by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine sub_eq_zero.1 (Abelian2.eq_zero_of_odd_and_two_power_smul (j := j) hd ?_ (by
      rw [smul_sub, ← map_nsmul, hy]; simp))
    rw [smul_sub, ← map_nsmul, ← QuotientAddGroup.mk_nsmul, sub_eq_zero]
    refine hΦ γ _ _ fun i => q (k + j) _ ?_
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hy
    obtain ⟨s, hs⟩ := coordWeight
    have := up _ hy i
    rw [map_nsmul] at this
    rw [map_nsmul, smul_smul, pow_add, mul_right_comm, mul_comm _ d, hs, mul_comm l, mul_smul,
      mul_smul, this, smul_zero]
  have mollify : ArithmeticThetaData ε θ Φ := by
    refine theta_model_of_action_and_inertia thetaRelation ⟨fun γ N hNNe6 => ?_, fun N hNNe6 => ?_⟩ ?_
    · obtain ⟨U, v, u⟩ := law _ (f γ) N hNNe6
      exact ⟨U, v, fun a ha => hΦ γ _ _ (u a ha)⟩
    · choose S hS using fun x : BoundedCoordinatePair n N × ι =>
        exists_finite_fixer_of_point (ρ x.2 (boundedToRationalPair x.1))
      refine ⟨Finset.univ.biUnion S, fun γ q y hy => ?_⟩
      obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hy
      obtain ⟨b, hb⟩ := exists_bounded_lattice_representative hNNe6 hy
      rw [QuotientAddGroup.eq_iff_sub_mem.2 hb]
      exact hΦ γ _ _ fun i => hS (b, i) (Embedding6.transfer15 le γ) fun x hx =>
        q x (Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, hx⟩)
    · exact z.exists_model_with_given_periods.eventually_inertia_fixes_two_primary.imp fun m hm γ i => fx γ (hm _ i)
  refine ⟨⟨θ, Φ, W, c, mollify, thetaRelation⟩, rfl, fun γ p pp u N nd y hy => ?_⟩
  obtain ⟨s, l', q, e₁⟩ := Nat.exists_eq_pow_mul_and_not_dvd z.iso.ne p pp.ne_one
  obtain ⟨x, v, e₂⟩ := Nat.isCoprime_iff_coprime.2 ((pp.coprime_iff_not_dvd.2 nd).pow_left s)
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
  have e₃ : (a : RationalCoordinatePair n ⧸ integerLattice2 n) = x • (p ^ s • a : RationalCoordinatePair n) := by
    rw [QuotientAddGroup.mk_nsmul, ← add_zero (x • _), ← smul_zero v, ← hy, ← natCast_zsmul,
      ← natCast_zsmul, smul_smul, smul_smul, ← add_smul, e₂, one_smul]
  change Φ γ _ = _
  rw [e₃, map_zsmul]
  refine congrArg _ (hΦ γ _ _ fun j => u (l' * N) _
    (fun r => (pp.dvd_mul.1 r).elim q nd) ?_)
  have := up _ ((QuotientAddGroup.eq_zero_iff (N • a)).1 hy) j
  rw [map_nsmul, smul_smul] at this
  rw [map_nsmul, smul_smul, mul_comm, ← mul_assoc, ← e₁, this]

end ArithBounds.TorsionTower

end
