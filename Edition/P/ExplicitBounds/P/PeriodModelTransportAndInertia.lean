/- Reading edition
Transports a period model to a larger field under a compatibility hypothesis and transfers
prime-to-p torsion invariance from geometric points to the resulting action.
-/

import P.ExplicitBounds.T.ThetaProductsAndLevelActionTransfer
import P.ExplicitBounds.E.ExplicitNumberFieldTowerDiscriminantBound
import P.Periods.T.ThetaJetAnalyticityAndDerivativesPart2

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

theorem IsCompatiblePeriodFamily.exists_restricted_galois_action (z : IsCompatiblePeriodFamily X π W φ l) (le : K ≤ L) (f : ∀ γ : absoluteFixingGroup L,
    HasLevelEightActionLift ε π φ (transfer15 le γ)) :
    ∃ Y : AlgebraicThetaModel L e ε n, Y.Ω = W ∧ (∀ γ (a a' : RationalCoordinatePair n),
      (∀ i, transfer15 le γ • π (φ i a) = π (φ i a')) → Y.Φ γ a = a') ∧
      ∀ m, InertiaFixesTorsionAbove (fun (γ : absoluteFixingGroup K) (P : AlgebraicPoints2 A) => γ • P) m →
        InertiaFixesTorsionAbove (fun γ => Y.Φ γ) m := by
  classical
  obtain ⟨c, θ, thetaRelation, law⟩ := z.exists_theta_data_with_action_lifts
  let w : absoluteFixingGroup L →* AddMonoid.End (AlgebraicPoints2 A) :=
    (DistribMulAction.toAddMonoidEnd (absoluteFixingGroup K) (AlgebraicPoints2 A)).comp (transfer15 le)
  let ρ : ι → RationalCoordinatePair n →+ AlgebraicPoints2 A := fun i => π.comp (φ i).toAddMonoidHom
  have t : ∀ γ a, ∃ a', ∀ i, w γ (ρ i a) = ρ i a' := fun γ a => by
    obtain ⟨N, hNNe6, hN⟩ := exists_nsmul_mem_lattice a
    obtain ⟨U, -, u⟩ := law _ (f γ) N hNNe6
    exact ⟨U a, u a hN⟩
  have low : ∀ a, (∀ i, ρ i a = 0) → a ∈ integerLattice2 n := z.low
  have up : ∀ a ∈ integerLattice2 n, ∀ i, l • ρ i a = 0 :=
    fun a ha i => (map_nsmul π _ _).symm.trans (z.up a ha i)
  obtain ⟨Φ, hΦ⟩ := exists_quotient_action w ρ (integerLattice2 n) low t fun γ a ha => by
    obtain ⟨U, v, u⟩ := law _ (f γ) 1 one_ne_zero
    exact ⟨U a, v.1 a ha, u a (by rwa [one_smul])⟩
  obtain ⟨k, d, hd, coordWeight⟩ := exists_coprime_mul_pow_dvd (r := 2) l z.iso.ne
  have fx : ∀ γ : absoluteFixingGroup L, (∀ (j : ℕ) (P : AlgebraicPoints2 A), 2 ^ j • P = 0 →
    transfer15 le γ • P = P) →
      ∀ j, FixesTorsion2 Φ γ (2 ^ j) := fun γ q j y hy => by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine sub_eq_zero.1 (eq_zero_of_odd_and_two_power_smul (j := j) hd ?_ (by
      rw [smul_sub, ← map_nsmul, hy]; simp))
    rw [smul_sub, ← map_nsmul, ← QuotientAddGroup.mk_nsmul, sub_eq_zero]
    refine hΦ γ _ _ fun i => q (k + j) _ ?_
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hy
    obtain ⟨s, hs⟩ := coordWeight
    have := up _ hy i
    rw [map_nsmul] at this
    rw [map_nsmul, smul_smul, pow_add, mul_right_comm, mul_comm _ d, hs, mul_comm l, mul_smul,
      mul_smul, this, smul_zero]
  have thetaData2 : ArithmeticThetaData ε θ Φ := by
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
      exact hΦ γ _ _ fun i => hS (b, i) (transfer15 le γ) fun x hx =>
        q x (Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, hx⟩)
    · exact z.exists_model_with_given_periods.eventually_inertia_fixes_two_primary.imp fun m hm γ i => fx γ (hm _ i)
  refine ⟨⟨θ, Φ, W, c, thetaData2, thetaRelation⟩, rfl, hΦ, fun m u p _ i γ lt fr N y nd hy => ?_⟩
  have pp : p.Prime := Fact.out
  obtain ⟨s, l', q, e₁⟩ := Nat.exists_eq_pow_mul_and_not_dvd z.iso.ne p pp.ne_one
  obtain ⟨x, v, e₂⟩ := Nat.isCoprime_iff_coprime.2 ((pp.coprime_iff_not_dvd.2 nd).pow_left s)
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
  have e₃ : (a : RationalCoordinatePair n ⧸ integerLattice2 n) = x • (p ^ s • a : RationalCoordinatePair n) := by
    rw [QuotientAddGroup.mk_nsmul, ← add_zero (x • _), ← smul_zero v, ← hy, ← natCast_zsmul,
      ← natCast_zsmul, smul_smul, smul_smul, ← add_smul, e₂, one_smul]
  change Φ γ _ = _
  rw [e₃, map_zsmul]
  refine congrArg _ (hΦ γ _ _ fun j => u p i (transfer15 le γ) lt fr (l' * N) _
    (fun r => (pp.dvd_mul.1 r).elim q nd) ?_)
  have := up _ ((QuotientAddGroup.eq_zero_iff (N • a)).1 hy) j
  rw [map_nsmul, smul_smul] at this
  rw [map_nsmul, smul_smul, mul_comm, ← mul_assoc, ← e₁, this]

end ArithBounds.AbelianVariety2.Abelian2

end

end

section

open ArithBounds.AbelianVariety2 ArithBounds.IsArithmeticSubgroup ArithBounds.Embedding6 ArithBounds.CoordinateBoundParameters
namespace ArithBounds.TorsionTower

open Matrix Module NumberField

theorem level_model_arithmetic_bound {K M : AlgebraicIntermediateField} [NumberField K] [NumberField M]
    {A : AbelianVariety5 K} {n R : ℕ}
    (hK : finrank ℚ K ≤ n) (hA : dimension6 A ≤ n) (hR : R ≠ 0) (hRStep2 : R ≤ n) (hEightDvdR : 8 ∣ R)
    {S : Finset (Place4 K)} (good : ∀ w ∉ S, InertiaFixesTorsion2 A w) {e ε} {X : AlgebraicThetaModel M e ε
      (Fin (dimension6 A))}
    {π} {g l m : ℕ} {ι : Type} [Fintype ι] {W : Matrix (Fin g) (Fin g) ℂ} {φ : ι → _}
    (z : Abelian2.IsCompatiblePeriodFamily (A := Abelian2.toVariety4 A) X π W φ l) (hg : g ≤ 8 * n) (hm : m ≠ 0)
      (hmn : m ≤ n)
    (lift : ∀ γ : absoluteFixingGroup K, γ.1 (ε (1 / 8)) = ε (1 / 8) →
      (∀ P : AlgebraicPoints2 (Abelian2.toVariety4 A), (8 * m) • P = 0 → γ • P = P) →
        Abelian2.HasLevelEightActionLift ε π φ γ) :
    ∃ (L : AlgebraicIntermediateField) (_ : NumberField L) (y : Reduction24.AlgebraicThetaPoint g R L), y.Ω = W ∧
      finrank ℚ L ≤ extensionDegreeBound n ∧
      K ≤ L ∧ ∀ w ∉ S, ¬ dividesInteger w (extensionDegreeBound n).factorial → ∀ γ, IsInertiaElement w γ → ∀ x ∈ L,
        γ.1 x = x := by
  have hε := X.thetaRelation.ex
  have hR' : (R : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hR
  have hPowEqOne : ε (1 / R ^ 2) ^ (2 * R ^ 2) = 1 := e.injective (by
    rw [map_pow, hε, map_one, expPiI, ← Complex.exp_nat_mul, ← Complex.exp_two_pi_mul_I]
    congr 1
    push_cast
    field_simp)
  have height : ε (1 / 8) = ε (1 / R ^ 2) ^ (R * (R / 8)) := e.injective (by
    rw [map_pow, hε, hε, expPiI, expPiI, ← Complex.exp_nat_mul, Nat.cast_mul,
      Nat.cast_div_charZero hEightDvdR]
    congr 1
    push_cast
    field_simp)
  have hN : 2 * R ^ 2 ≠ 0 := by positivity
  have hRLeN : 2 * R ^ 2 ≤ 2 * n ^ 2 := by gcongr
  obtain ⟨K₁, _, le₁, hζ, hZetaSpec, hDegBound⟩ := exists_bounded_extension_root_of_unity (K := K) hN hPowEqOne
  have hAuxBound : 8 * m ≠ 0 := by omega
  have fin := finite_geometric_torsion2 geometric_division_and_torsion
    (Abelian2.toVariety4 A) hAuxBound
  obtain ⟨K₂, _, le₂, logGap, hFixTwo⟩ := exists_torsion_field_of_bounded_degree
    ((DistribMulAction.toAddMonoidEnd (absoluteFixingGroup K) (AlgebraicPoints2 (Abelian2.toVariety4 A))).comp
      (transfer15 le₁)) fin
    ((geometric_division_and_torsion _ (Abelian2.toVariety4 A) _ hAuxBound).2.le.trans
      ((Nat.pow_le_pow_right hAuxBound.bot_lt
      (Nat.mul_le_mul_left 2 hA)).trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left 8 hmn) _)))
    ((exists_finite_fixer_of_finite_set fin).imp fun S k γ => k (transfer15 le₁ γ))
  obtain ⟨Y, rfl, hY⟩ := exists_model_preserving_torsion_fixing z (le₁.trans le₂) fun γ =>
    lift _ (γ.2 _ (le₂ (by rw [height]; exact pow_mem hζ _))) ((hFixTwo (transfer15 le₂ γ)).1 γ.2)
  obtain ⟨L, _, hScaleBound2, hLSpec2, hFixThree⟩ :=
    exists_torsion_field_of_bounded_degree Y.Φ (torsion_finite_and_ncard_le hN).1
    (((torsion_finite_and_ncard_le hN).2.trans (Nat.pow_le_pow_right hN.bot_lt
    (Nat.mul_le_mul_left 2 hg))).trans (Nat.pow_le_pow_left hRLeN _)) (Y.thetaData2.cont _ hN)
  have mem (b : BoundedCoordinatePair (Fin g) R) : Y.θ (boundedToRationalPair b) ∈ L :=
    mem_of_fixed_by_all fun γ =>
    theta_fixed_of_fixes_twice_square Y.thetaData2 (g := transfer15 hScaleBound2 γ) hR ((hFixThree _).1 γ.2)
      (nsmul_bounded_pair_mem_lattice hR b)
  have deg : finrank ℚ L ≤ extensionDegreeBound n := (hLSpec2.trans (Nat.mul_le_mul_left _ (logGap.trans
    (Nat.mul_le_mul_left _ (hZetaSpec.trans (Nat.mul_le_mul hK hRLeN)))))).trans (Nat.le_add_right _ n)
  have hn : n ≤ extensionDegreeBound n := Nat.le_add_left n _
  generalize extensionDegreeBound n = D at deg hn
  refine ⟨L, inferInstance, ⟨Y.Ω, e.comp (algebraMap _ _), fun b => ⟨_, mem b⟩, z.sg,
    ⟨⟨_, hScaleBound2 (le₂ hζ)⟩, (hε _).trans (by
      simp)⟩, Y.c, (exists_nonzero_half_theta_translate Y.thetaRelation 0).elim fun _ => left_ne_zero_of_mul,
    funext fun b => ?_⟩, rfl, deg,
    (le₁.trans le₂).trans hScaleBound2, fun w hw hf γ h => ?_⟩
  · rw [Reduction24.thetaNullValue, show boundedToRealPair b = rationalToRealPair (boundedToRationalPair b) by
      ext <;> simp [boundedToRealPair, rationalToRealPair, boundedToRationalPair], Y.thetaRelation.hFourier]
    rfl
  obtain ⟨F, h⟩ := h
  let E : PadicEmbeddingAbove w := ⟨F.p, F.e, F.above⟩
  have hp := E.prime.out
  have hPowLe {a : ℕ} (ha : a ≠ 0) (han : a ≤ n) : ¬ E.p ∣ a := fun c => hf ((E.factor_membership_iff_prime_dvd _).2
    (Int.natCast_dvd_natCast.2 (c.trans (Nat.dvd_factorial ha.bot_lt (han.trans hn)))))
  have hPrimeAux := hPowLe hR hRStep2
  have hNotDvdTwoR : ¬ E.p ∣ 2 * R ^ 2 := fun c => hPrimeAux ((hp.dvd_mul.1 c).elim
    (fun c => c.trans (.trans (by norm_num) hEightDvdR)) hp.dvd_of_dvd_pow)
  have hWeightEq {a : ℕ} (c : PlaceDividesInt w a) : E.p ∣ a :=
    Int.natCast_dvd_natCast.1 ((E.factor_membership_iff_prime_dvd _).1 c)
  have activeTorusProduct (a : ℕ) (P : AlgebraicPoints2 (Abelian2.toVariety4 A)) (c : ¬ E.p ∣ a) :
    a • P = 0 → (⟨γ.1, γ.2⟩ : absoluteFixingGroup K) • P = P :=
    good w hw γ ⟨F, h⟩ a P (mt hWeightEq c)
  have h₁ := hDegBound γ (inertia_fixes_root_of_unity2 E (mt hWeightEq hNotDvdTwoR) h hPowEqOne)
  have h₂ := (hFixTwo ⟨γ.1, h₁⟩).2 fun P => activeTorusProduct _ P fun c =>
    (hp.dvd_mul.1 c).elim (fun c => hPrimeAux (c.trans hEightDvdR)) (hPowLe hm hmn)
  exact (hFixThree ⟨γ.1, h₂⟩).2 (hY ⟨γ.1, h₂⟩ _ hp activeTorusProduct _ hNotDvdTwoR)

theorem level_bounds_of_period_model_transport {K M : AlgebraicIntermediateField} [NumberField K] [NumberField M]
    {A : AbelianVariety5 K} {n R : ℕ}
    (hK : finrank ℚ K ≤ n) (hA : dimension6 A ≤ n) (hR : R ≠ 0) (hRStep2 : R ≤ n) (hEightDvdR : 8 ∣ R)
    {S : Finset (Place4 K)} (good : ∀ w ∉ S, InertiaFixesTorsion2 A w) {e ε} {X : AlgebraicThetaModel M e ε
      (Fin (dimension6 A))}
    {π} {g l m : ℕ} {ι : Type} [Fintype ι] {W : Matrix (Fin g) (Fin g) ℂ} {φ : ι → _}
    (z : Abelian2.IsCompatiblePeriodFamily (A := Abelian2.toVariety4 A) X π W φ l) (hg : g ≤ 8 * n) (hm : m ≠ 0)
      (hmn : m ≤ n)
    (lift : ∀ γ : absoluteFixingGroup K, γ.1 (ε (1 / 8)) = ε (1 / 8) →
      (∀ P : AlgebraicPoints2 (Abelian2.toVariety4 A), (8 * m) • P = 0 → γ • P = P) →
        Abelian2.HasLevelEightActionLift ε π φ γ) :
    ∃ (L : AlgebraicIntermediateField) (_ : NumberField L) (y : Reduction24.AlgebraicThetaPoint g R L), y.Ω = W ∧
      finrank ℚ L ≤ extensionDegreeBound n ∧
      Real.log |(discr L : ℝ)| ≤ discrExponentBound (extensionDegreeBound n) *
        (∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)| + 1) := by
  obtain ⟨L, _, y, h₁, h₂, -, h₃⟩ :=
    level_model_arithmetic_bound hK hA hR hRStep2 hEightDvdR good z hg hm hmn lift
  exact ⟨L, _, y, h₁, h₂, log_discr_tower_le h₂ S h₃⟩

end ArithBounds.TorsionTower

end
