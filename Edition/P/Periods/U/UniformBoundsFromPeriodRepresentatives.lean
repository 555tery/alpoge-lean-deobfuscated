/- Reading edition
Combines bounded polarized period representatives and Galois representation counts with
theta height estimates to derive uniform arithmetic bounds from weighted tangent height
hypotheses.
-/

import P.Periods.P.PeriodLatticeFieldAndHeightBounds
import P.Periods.B.BoundedRelationDescentAndCertificates
import P.Periods.I.InertiaThetaBoundsAndLatticeSpanning
import P.Periods.F.FourfoldPeriodLatticesAndPolarizations
import P.Periods.T.ThetaDiscriminantToPeriodBounds
import P.Periods.E.EffectivePolarizationAndComputability

section

open ArithBounds ArithBounds.AbelianVariety2 ArithBounds.IsArithmeticSubgroup ArithBounds.Embedding6 ArithBounds.CoordinateBoundParameters ArithBounds.TorsionTower
namespace Reduction24.Presentation3

section
open Matrix Module Height

theorem logHeight_le_bound2 : ∀ (g h k M n : ℕ) (L : Type) [Field L] [NumberField L]
    (z : AlgebraicThetaPoint g M L) (W : Matrix (Fin h) (Fin h) ℂ), g + h + k + M ≤ n → k ≠ 0 → M ≠ 0 →
      finrank ℚ L ≤ n → IsPeriodMatrix W →
      HasAlgebraicThetaNullOfHeight n W → HasPolarizedPeriodMaps z.Ω W k → logHeight z.y ≤ heightBound15 n := by
  unfold heightBound15
  rintro g h k M n L _ _ z W hn k₀ hM hL hW ⟨L', _, i', w, κ, e, -, hw⟩ s
  obtain ⟨r, hr, c, c₀, hc⟩ := s.exists_theta_proportional k₀ hM z.isPeriodMatrix hW
  obtain ⟨μ, μ₀, hμ⟩ := z.hMatches
  have M₀ : 2 * M * k * k ≠ 0 := by positivity
  have two : 2 ∣ 2 * M * k * k := ⟨M * k * k, by ring⟩
  have ne : κ • (i' ∘ w) ≠ 0 := fun q => thetaNullValues_ne_zero hW (M := 8) (by decide) (by
    decide) (funext fun b => by
    rw [thetaNull_eight_eq_phase_mul hW, e, q, Pi.zero_apply, mul_zero])
  have kappa := left_ne_zero_of_smul ne
  have := NeZero.mk (mul_ne_zero two_ne_zero k₀)
  have key := logHeight_ratio_bound_of_theta_relations (δ := BoundedCoordinatePair (Fin h) 2) (ε := BoundedCoordinatePair (Fin g)
    (2 * k)) z.i i' (y := z.y) (w := w)
    (fun q => ne (by ext; simp [q])) (θ := κ⁻¹ • thetaNullValue (2 * M * k * k) W)
    (smul_ne_zero (inv_ne_zero kappa) (thetaNullValues_ne_zero hW (even_iff_two_dvd.2 two) M₀)) (m := 2 ^ h)
      (n := r)
    (by positivity) (c := κ⁻¹ ^ r * (c * μ)) (by positivity) (fun b => by
      obtain ⟨u, s, t, hu, q⟩ := thetaNull_pow_four_eq_sum hW M₀ two b
      refine ⟨u, s, t, hu, ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, e, Function.comp_apply] at q ⊢
      rw [mul_pow, mul_left_comm, q, Finset.mul_sum]
      exact Finset.sum_congr rfl fun d _ => by field_simp) fun b => by
      obtain ⟨u, s, hu, q⟩ := hc b
      refine ⟨u, s, hu, ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, hμ, Function.comp_apply, Finset.prod_mul_distrib,
        Finset.prod_const,
        Finset.card_univ, Fintype.card_fin] at q ⊢
      rw [mul_assoc, mul_assoc, q, Finset.mul_sum]
      exact Finset.sum_congr rfl fun d _ => mul_left_comm ..
  have low : logHeight w / finrank ℚ L' ≤ n :=
    (div_le_self (logHeight_nonneg w) (Nat.one_le_cast.2 finrank_pos)).trans
      ((Real.log_le_self (mulHeight_pos w).le).trans hw)
  have card (a m b : ℕ) (ha : a ≤ n) (hm : m ≤ b) (hb : 0 < b) :
    Fintype.card (BoundedCoordinatePair (Fin a) m) ≤ b ^ n * b ^ n := by
    have := (Nat.pow_le_pow_left hm a).trans (Nat.pow_le_pow_right hb ha)
    simpa using Nat.mul_le_mul this this
  have := logHeight_nonneg w
  rw [div_le_iff₀' (Nat.cast_pos.2 finrank_pos)] at key
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul n, Nat.cast_add]
  refine key.trans ?_
  gcongr
  exacts [card _ _ _ (by omega) (by omega) (by omega), by
    omega, card _ _ _ (by omega) le_rfl two_pos]

theorem hasBoundedThetaHeight_of_level8 : ∀ (g h k n : ℕ) (L : AlgebraicIntermediateField2) [NumberField L]
    (z : AlgebraicThetaPoint g 8 L) (W : Matrix (Fin h) (Fin h) ℂ), g + h + k ≤ n → k ≠ 0 → finrank ℚ L ≤ n →
      IsPeriodMatrix W →
    HasAlgebraicThetaNullOfHeight n W → HasPolarizedPeriodMaps z.Ω W k → HasAlgebraicThetaNullOfHeight (exponentialCutoffBound n) z.Ω := by
  have bound := logHeight_le_bound2
  unfold exponentialCutoffBound
  generalize heightBound15 = H at bound ⊢
  rintro g h k n L _ z W hn k₀ hL hW ⟨L', _, i', w, κ, e, d, hw⟩ s
  exact z.period_bound_of_height (by decide) dvd_rfl (hL.trans le_add_self) ((bound g h k 8 (n + 8) L z W (by
    omega) k₀ (by decide)
    (hL.trans le_self_add) hW ⟨L', ‹_›, i', w, κ, e, d.trans le_self_add,
      hw.trans (Nat.cast_le.2 le_self_add)⟩
      s).trans (Nat.cast_le.2 le_self_add))

end

variable {β n S : ℕ}

open Matrix in
def GeneratedByShort (β n S : ℕ) : Prop :=
  HoldsForBoundedPeriodKernels β n fun {g} Λ => ∃ (Ω : Matrix (Fin (8 * g)) _ ℂ) (j : _),
  IsPeriodLatticeRetract2 Λ Ω ∧ HasAlgebraicThetaNullOfHeight S Ω ∧ IsComplexStructure (periodMatrix Ω) j ∧ GeneratedBySmallTrace j (-J _ ℤ) S

section
open Matrix NumberField Module

theorem isPolarizedBound_of_level {M : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (h : UniformThetaHeightBound M C) (level : ∀ g,
    twiceFactorialPeriodBound g ∣ M g) {E : ℕ}
    (p : aggregateLevelHeightBound M C β ≤ E) : GeneratedByShort β n (heightSupportEncodingBound β n E) := by
  have s {f : ℕ → ℕ} {i k : ℕ} (o : i ≤ k) : f i ≤ ∑ i ∈ .range (k + 1), f i :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range_succ_iff.2 o)
  have hm := fun g (o : g ≤ 32 * β) => s (f := M) o
  simp only [aggregateLevelHeightBound, heightSupportEncodingBound] at p ⊢
  generalize ∑ g ∈ .range (32 * β + 1), M g = m at hm p
  generalize hD : TorsionTower.extensionDegreeBound (levelThirtyTwoDegreeBound β + m) = D at p
  have q := fun g (o : g ≤ 32 * β) => ((s o).trans le_add_self).trans p
  have hc := fun g o d (o' : d ≤ D) => ((s o').trans le_add_self).trans (q g o)
  have he := fun g o => le_self_add.trans (q g o)
  have hE : D ≤ E := le_self_add.trans p
  have τ : TorsionTower.discrExponentBound D ≤ TorsionTower.discrExponentBound E := by
    have : D ^ D ≤ E ^ E := E.eq_zero_or_pos.elim (fun o => by rw [o, show D = 0 by omega])
      fun o => (Nat.pow_le_pow_left hE _).trans (Nat.pow_le_pow_right o hE)
    unfold TorsionTower.discrExponentBound
    generalize D ^ D = u, E ^ E = v at this ⊢
    gcongr
  generalize y : TorsionTower.discrExponentBound E * _ = Y
  clear p
  intro K _ A σ U t u hb hA hK good x
  have g₁ : 8 * dimension6 A ≤ 32 * β := by omega
  have g₄ : 8 * dimension6 A * 4 ≤ 32 * β := by omega
  obtain ⟨Ω, factor, own, k⟩ := holds_exists_period_matrix β n K A σ U t u hb hA hK good x
  obtain ⟨j, hPeriodic18, pr⟩ := exists_principal_complexStructure factor.1
  refine ⟨Ω, j, factor, ?_, hPeriodic18, ?_⟩
  · obtain ⟨M₀, hBound104, θ⟩ := h (8 * dimension6 A)
    obtain ⟨L, _, z, rfl, deg, additional_joint_input_proof⟩ := own _ (levelThirtyTwoDegreeBound β + m) M₀ hBound104
      (le_add_right (le_add_left (by omega))) (le_add_left (hm _ g₁))
    rw [hD] at deg additional_joint_input_proof
    have le : n ≤ degreeTowerHeightBound β n := le_add_right le_add_self
    exact (z.period_bound_of_height M₀ hBound104 (le_add_left (deg.trans hE)) (θ.logHeight_le3 z (hc _ g₁ _ deg)
      (additional_joint_input_proof.trans (Nat.cast_le.2 (by rw [← y]; gcongr))))).mono le_add_self
  obtain ⟨M₀, hBound104, θ⟩ := h (8 * dimension6 A * 4)
  obtain ⟨Λ, p, T, hT⟩ := k _ (holds_bounded_algebraic_point (b := levelThirtyTwoDegreeBound β + m) M₀ hBound104 le_self_add
    (le_add_left (hm _ g₄)))
  refine (generatedBySmallTrace_of_finite2 _ j _ _ (le_add_left (by rw [Fintype.card_sum, Fintype.card_fin]; omega)) pr
    (hPeriodic18.power2.finitelyManyPolarizations_of_height (H := 3 ^ (E * (1 + Y) + E)) M₀ hBound104 (level _) (le_add_right ?_)
      fun V ⟨hV, N, hN, localShiftPoint⟩ => ?_)).mono le_self_add
  · rw [thetaHeightPigeonholeBound, ← boundedListsTotalLength2]
    exact (Nat.pow_le_pow_left (Nat.le_succ _) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _)
      (he _ g₄))
  obtain ⟨L, _, z, rfl, deg, additional_joint_input_proof⟩ :=
    p V ((N.toLinearEquiv' (N.invertibleOfIsUnitDet hN.isUnit)).trans T.symm)
    hV fun z => by
      rw [localShiftPoint, ← mem_fourfold_period_lattice_iff, ← hT, LinearEquiv.trans_apply, T.apply_symm_apply]
      rfl
  rw [hD] at deg additional_joint_input_proof
  exact ⟨L, ‹_›, z, rfl, (le_add_left (deg.trans hE)).trans (Nat.lt_pow_self (by decide)).le,
    mul_height_le_three_pow_of_log_height (θ.logHeight_le3 z (hc _ g₄ _ deg)
      (additional_joint_input_proof.trans (Nat.cast_le.2 (by rw [← y]; gcongr))))⟩

theorem GeneratedByShort.auxiliary_bound_of_effective_height (s : GeneratedByShort β n S) (k : ℕ) :
    HoldsForBoundedPeriodKernels β n fun Λ => ∀ Ω, IsCommensuratePeriodLattice Λ Ω k.factorial → HasAlgebraicThetaNullOfHeight (discriminantPointCountBound β S k) Ω := by
  obtain ⟨f, q⟩ := And.intro effective_polarized_period_comparison hasBoundedThetaHeight_of_level8
  unfold discriminantPointCountBound
  generalize adjustedCurvePointCountBound = F, exponentialCutoffBound = Q at f q ⊢
  intro K _ A σ U t u hb hA hK good x Ω ⟨hOmegaPos, N, hN, ker, exp⟩
  obtain ⟨W, j, factor, low, hPeriodic18, span⟩ := s K A σ U t u hb hA hK good x
  have inside := f _ _ (S + 16 * β + k) _ W j Ω (by omega) factor hPeriodic18 (span.mono (by omega))
    ⟨hOmegaPos, N, hN, ker, fun v hWitness => by
      obtain ⟨a, ha⟩ := Nat.factorial_dvd_factorial (Nat.le_add_left k (S + 16 * β))
      rw [ha, mul_nsmul]
      exact nsmul_mem (exp v hWitness) a⟩
  have k₀ := k.factorial_ne_zero
  obtain ⟨T, out, -⟩ := exists_small_prime_places K n
  obtain ⟨_, ε, _, _, X, ρ, B, rfl, -, r⟩ :=
    Abelian2.period_uniformization_of_kernel_data (A := Abelian2.toVariety4 A) (g := dimension6 A)
    (u := u) rfl
    ⟨x.1, x.2, x.3, x.4⟩ hOmegaPos hN k₀ (fun z o => (ker z o).imp fun _ => Eq.symm)
    fun m => (u.map_nsmul _ _).symm.trans (exp _ ⟨m, rfl⟩)
  obtain ⟨L, _, z, eq, deg, -⟩ :=
    level_bounds_of_period_model_transport (n := β + 8 + k.factorial) (R := 8) (hb.trans (by omega))
    (by omega) (by decide) (by
      omega) dvd_rfl (fun w hw γ i => i.elim fun E _ => good w E (out w hw E) γ i)
        (B.identity_period_family k₀ r)
    (by omega) k₀ le_add_self fun _ => B.identity_level_eight_action_lift k₀ r
  exact eq ▸ q _ _ _ _ L z W (le_add_left (by omega)) (Nat.factorial_ne_zero _)
    (le_add_right (le_add_right (le_add_right deg))) factor.1 (low.mono (le_add_right le_add_self))
      (eq.symm ▸ inside)

end

section
open Matrix

theorem GeneratedByShort.trace_duality_and_polarization (s : GeneratedByShort β n S) {t : ℕ} (ht : S + 16 * β ≤ t) :
    HoldsForBoundedPeriodData β n fun F =>
    HasTraceDuality F.complex (sumOfFactorialBounds t).factorial ∧
      ∃ E, IsPolarizationForm F.complex E (sumOfFactorialBounds t).factorial := by
  unfold sumOfFactorialBounds
  intro K _ A e g F hb hd hK good
  have dim := F.dim_eq
  subst dim
  obtain ⟨Ω, j, fac, -, hPeriodic18, span⟩ := s K A _ _ _ _ hb hd hK good F.exponential
  obtain ⟨j', exists_pow_fixed, pr⟩ := exists_principal_complexStructure fac.1
  obtain rfl : j = j' := hPeriodic18.real_matrix_eq_of_mul_eq (hPeriodic18.1.trans exists_pow_fixed.1.symm)
  have card : Fintype.card (Fin (8 * dimension6 A) ⊕ Fin (8 * dimension6 A)) ≤ t := by
    rw [Fintype.card_sum, Fintype.card_fin]
    omega
  replace span : GeneratedBySmallTrace j (-J _ ℤ) t := fun T hT => (span T hT).imp fun _ h =>
    ⟨h.1, AddSubgroup.closure_mono (fun _ => And.imp_right (·.trans (Nat.cast_le.2 (by
      omega)))) h.2⟩
  exact ⟨(IsPeriodLatticeRetract2.hasTraceDuality fac F.riemann_form F.kernel hPeriodic18
    (IsPrincipalPolarization.hasTraceDuality pr card span)).of_dvd3
    (Nat.factorial_dvd_factorial (Nat.le_add_right _ _)), (IsIsogenousToPeriodLattice.exists_polarization
      (fac.exists_bounded_period_realization hPeriodic18 (Nat.factorial_ne_zero _) (idempotent_bounded _ j _ _ card pr span))
      (Nat.factorial_ne_zero _) F.riemann_form F.kernel).imp
      fun E h => h.of_dvd3 (Nat.dvd_factorial (by positivity) (Nat.le_add_left _ _))⟩

theorem GeneratedByShort.exists_polarization2 (s : GeneratedByShort β n S) : HoldsForBoundedPeriodData β n fun F => ∀ χ, IsCyclotomicCharacter χ →
    ∃ P, IsPolarizationForm F.complex P (dimensionAdjustedFactorialBound β S).factorial ∧ ∀ s,
      ScalesPolarization (F.law s) (χ s) P P := by
  intro K _ A e g F hb hg hK good χ hχ
  obtain ⟨hd, E, hE⟩ := s.trace_duality_and_polarization le_rfl K A e g F hb hg hK good
  unfold dimensionAdjustedFactorialBound
  generalize sumOfFactorialBounds _ = H at hd hE ⊢
  have hdvd : H.factorial ∣ (H + 2 * β).factorial :=
    Nat.factorial_dvd_factorial (Nat.le_add_right _ _)
  exact exists_bounded_equivariant_pol _ _ F.complex F.law χ E _ (by simp; omega) (hd.of_dvd3 hdvd) (hE.of_dvd3 hdvd)
    (polarized_period_galois_compat K A e g F χ hχ E _ hE) fun s a ha => (galois_descent_of_period_matrices K A A e g F F a ha).1 s

end

open Matrix Module NumberField Height

theorem GeneratedByShort.exists_bounded_split_torsion_values (s : GeneratedByShort β n S) (t : ℕ) : HoldsForBoundedPeriodData β n fun {_ _ _ g} F =>
    ∀ k M (X : GaloisThetaSystem2 g k _ _), M ≠ 0 → M ≤ t → 16 * k ∣ M → F.CoversSystem X → ∃ c ω : ℂ, c ≠ 0 ∧
      X.IsAdmissible16 M (presentationInputBound β n S t) ω ∧ ∀ b,
        X.HasBoundedTorsionValues M (presentationInputBound β n S t) (c • X.translatedTheta b) ∧
        ∀ σ : RingAut ℂ, σ ω = ω → ∀ x, X.map (M • x) = 0 →
          σ (c * X.translatedTheta b x) = c * X.translatedTheta b x := by
  obtain ⟨h, q⟩ := And.intro (s.auxiliary_bound_of_effective_height t) logHeight_le_bound2
  simp only [presentationInputBound]
  generalize discriminantPointCountBound β S t = H, heightBound15 = Q at h q ⊢
  generalize hD : (((16 * t) ^ 2) ^ (2 * β)).factorial * β + (16 * t) ^ 2 = D
  generalize b : D + _ + _ + (H + _) = B
  clear s
  intro K _ A e g F hb hg hK good k M X M₀ SquareMatrix d c
  obtain ⟨L', _, hDeg6, hBoundL2, fix⟩ := F.torsion_field_bounds c (N := (16 * M) ^ 2) (D := D) (by
    positivity) hb hg
    (by rw [← hD]; gcongr) hK good
  obtain rfl := F.dim_eq
  obtain ⟨N, hN, map⟩ := c.1
  have kt : k ≤ t := (Nat.le_of_dvd M₀.bot_lt ((dvd_mul_left _ _).trans d)).trans SquareMatrix
  have hBound104 : 8 ∣ M := .trans (.mul_right (by decide) _) d
  have exists_pow_fixed (m : symplecticIndex (dimension6 A) → ℤ) :
      periodMap X.Ω (integerToRealPair (m ∘ .inl, m ∘ .inr)) = fromCols X.Ω 1 *ᵥ fun j =>
        (m j : ℂ) := by
    simp [fromCols_mulVec, periodMap]
    rfl
  have ker (z) (o : F.exp (N *ᵥ z) = 0) :
      ∃ m : symplecticIndex (dimension6 A) → ℤ, z = fromCols X.Ω 1 *ᵥ fun j => (m j : ℂ) := by
    obtain ⟨P, hP⟩ := X.isPeriodMatrix.exists_period_map_equiv
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP, ← map] at o
    obtain ⟨l, rfl⟩ := X.integral a o
    exact ⟨Sum.elim l.1 l.2, (congrFun hP _).trans (exists_pow_fixed (Sum.elim l.1 l.2))⟩
  have exp (m : symplecticIndex (dimension6 A) → ℤ) :
    k • F.exp (N *ᵥ fromCols X.Ω 1 *ᵥ fun j => (m j : ℂ)) = 0 := by
    rw [← exists_pow_fixed, ← map, ← map_nsmul, X.exponent]
  have low := h K A _ _ _ _ hb hg hK good F.exponential X.Ω ⟨X.isPeriodMatrix, N, hN, fun z o =>
    (ker z o).imp fun _ => Eq.symm, by
    rintro _ ⟨m, rfl⟩
    obtain ⟨a, ha⟩ := Nat.dvd_factorial X.ne_zero.bot_lt kt
    rw [ha, mul_nsmul]
    exact nsmul_mem (show _ ∈ F.exp.ker from (F.exp.map_nsmul _ _).trans (exp m)) a⟩
  obtain ⟨_, out, size⟩ := exists_small_prime_places K n
  obtain ⟨e', ε, _, _, Y, ρ, exists_model_with_given_periods, eq', -, r⟩ :=
    Abelian2.period_uniformization_of_kernel_data (A := Abelian2.toVariety4 A) (g := dimension6 A)
    (u := F.exp) rfl
    ⟨F.exponential.1, F.exponential.2, F.exponential.3, F.exponential.4⟩ X.isPeriodMatrix hN X.ne_zero ker exp
  obtain ⟨L, _, z, eq, deg, additional_joint_input_proof⟩ :=
    level_bounds_of_period_model_transport (n := β + t) (le_add_right hb) (le_add_right hg) M₀
    (le_add_left SquareMatrix) hBound104 (fun w hw γ i => i.elim fun E _ => good w E (out w hw E) γ i)
      (exists_model_with_given_periods.identity_period_family X.ne_zero r)
    (by omega) X.ne_zero (le_add_left kt) fun _ => exists_model_with_given_periods.identity_level_eight_action_lift X.ne_zero r
  replace additional_joint_input_proof := natAbs_le_three_pow_of_log_bound hK size additional_joint_input_proof
  replace eq := eq.trans eq'
  have thetaRelation := eq' ▸ Y.thetaRelation
  generalize 3 ^ (TorsionTower.discrExponentBound D * _) = x₁, 3 ^ (TorsionTower.discrExponentBound _ * _) = x₂,
    TorsionTower.extensionDegreeBound _ = x₃ at b deg additional_joint_input_proof hBoundL2
  have hL : finrank ℚ L ≤ B := deg.trans (by omega)
  have ht := q _ _ 1 M B L z _ (by omega) one_ne_zero M₀ hL z.isPeriodMatrix (eq ▸ low.mono (by
    omega)) (period_comparison_refl _)
  obtain ⟨ω, l₁, o₁, f₁⟩ := exists_bounded_field_separator z.i hL (additional_joint_input_proof.trans (by omega))
  obtain ⟨ω', l₂, o₂, f₂⟩ :=
    exists_bounded_field_separator (B := B) (e.comp (algebraMap L' RationalAlgebraicClosure)) (hDeg6.trans (by omega))
    (hBoundL2.trans (by omega))
  obtain ⟨s, hs, o, f⟩ := exists_bounded_orbit_separator o₁ o₂
  obtain ⟨b₀, n₀⟩ :=
    Function.ne_iff.1 (thetaNullValues_ne_zero X.isPeriodMatrix (even_iff_two_dvd.2 (.trans (by decide) hBound104)) M₀)
  have val := fun a x => X.exists_normalized_translate_height_le M₀ d z eq b₀ a (x := x)
  refine ⟨(thetaNullValue M X.Ω b₀)⁻¹, ω + s * ω', inv_ne_zero n₀,
    ⟨(l₁.add ((height_bound_nat_cast s).mul l₂)).mono ?_,
    (Set.encard_le_encard (by rintro _ ⟨σ, rfl⟩; exact ⟨_, rfl⟩)).trans (o.trans (Nat.cast_le.2 (by
      omega))),
    fun σ u => fix σ (f₂ _ (f _ u).2)⟩, fun a => ⟨⟨fun m x m₀ hx => ?_, fun x hx => ?_⟩,
      fun σ u x hx => ?_⟩⟩
  · exact_mod_cast (by omega)
  · exact X.normalized_translate_isAlgebraic M₀ d thetaRelation n₀ a m₀ hx
  · obtain ⟨y, v, l⟩ := val a x hx
    exact ⟨L, _, _, z.i, y, v.symm, (l.trans ht).trans ((Nat.cast_le.2 le_add_self).trans
      (le_mul_of_one_le_right (Nat.cast_nonneg _) (Nat.one_le_cast.2 finrank_pos)))⟩
  · obtain ⟨y, v, -⟩ := val a x hx
    rw [v, f₁ σ (f σ u).1]

end Reduction24.Presentation3

end

section

open ArithBounds.IsArithmeticSubgroup
namespace Reduction24.Presentation3

open NumberField Module Height in
theorem exists_finset_unramified_characters : ∀ (n : ℕ) (K : AlgebraicIntermediateField2) [NumberField K] (G : Type) [Monoid G]
    [Fintype G], Module.finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n → Fintype.card G ≤ n →
    ∃ S : Finset (absoluteFixingGroup2 K →* G), S.card ≤ supportPowerCountBound n ∧ ∀ ρ : absoluteFixingGroup2 K →* G,
      (∃ Z : Finset AlgebraicClosureRat, ∀ s : absoluteFixingGroup2 K, (∀ z ∈ Z, s.1 z = z) → ρ s = 1) →
      (∀ (w : Place4 K) (E : PadicEmbeddingAtPlace w) (s : absoluteFixingGroup2 K), n < E.p →
        IsResiduePowerAction2 E.e 1 s.1 → ρ s = 1) → ρ ∈ S := by
  classical
  unfold supportPowerCountBound
  intro n K _ G _ _ hK hG
  obtain ⟨Z, c, m⟩ := exists_finset_roots (boundedIntegerLists ((factorialExponentialBound n * factorialExponentialBound n) ^ factorialExponentialBound n *
    2 ^ factorialExponentialBound n * factorialExponentialBound n ^ factorialExponentialBound n) (factorialExponentialBound n + 1))
  rw [← boundedListsTotalLength2] at c
  let ι : AlgebraicClosureRat →+* ℂ := (IsAlgClosed.lift : AlgebraicClosureRat →ₐ[ℚ] ℂ)
  let P (x : ℂ × (Z → G)) (ρ : absoluteFixingGroup2 K →* G) : Prop :=
    ∃ a, ι a = x.1 ∧ ∀ s : absoluteFixingGroup2 K, ∃ z : Z, ι (s.1 a) = z ∧ ρ s = x.2 z
  refine ⟨(Z ×ˢ Finset.univ).image fun x => if h : ∃ ρ, P x ρ then h.choose else 1,
    Finset.card_image_le.trans ?_, fun ρ h u => ?_⟩
  · rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_coe]
    exact Nat.mul_le_mul c ((Nat.pow_le_pow_left hG _).trans (Nat.pow_le_pow_right
      (finrank_pos.trans_le hK.1) c))
  obtain ⟨L, _, a, d, l, k⟩ := exists_bounded_galois_separator hK hG h u
  have mem (s : absoluteFixingGroup2 K) : ι (s.1 a) ∈ Z := by
    obtain ⟨q, p, o, r⟩ :=
      exists_bounded_annihilating_list (ι.comp (s.1.toRingHom.comp (algebraMap L AlgebraicClosureRat))) d l
    exact m _ q p o r
  have p : P (ι a, fun z => if h : ∃ s : absoluteFixingGroup2 K,
    ι (s.1 a) = z then ρ h.choose else 1) ρ :=
    ⟨a, rfl, fun s => ⟨⟨_, mem s⟩, rfl, by
      have h : ∃ t : absoluteFixingGroup2 K, ι (t.1 a) = ι (s.1 a) := ⟨s, rfl⟩
      dsimp only
      rw [dite_eq_left h]
      exact k _ _ (ι.injective h.choose_spec).symm⟩⟩
  refine Finset.mem_image.2 ⟨_, Finset.mem_product.2 ⟨mem 1, Finset.mem_univ _⟩,
    (dite_eq_left ⟨ρ, p⟩).trans (MonoidHom.ext fun s => ?_)⟩
  obtain ⟨b, hb, q⟩ := (⟨ρ, p⟩ : ∃ ρ, P _ ρ).choose_spec
  obtain ⟨b', hb', q'⟩ := p
  obtain ⟨z, z₁, z₂⟩ := q s
  obtain ⟨z', z₃, hmLeZ⟩ := q' s
  rw [z₂, hmLeZ, Subtype.ext (z₁.symm.trans ((ι.injective (hb.trans hb'.symm) ▸ rfl : ι (s.1 b) = ι
    (s.1 b')).trans z₃))]

open Matrix

variable {β n S : ℕ}

theorem GeneratedByShort.exists_bounded_polarized_reps (s : GeneratedByShort β n S) (k : ℕ) :
    ∃ R : ∀ g, Finset (Matrix (symplecticIndex g) (symplecticIndex g) ℝ × Matrix (symplecticIndex g) (symplecticIndex g) ℤ),
      (∀ g, (R g).card ≤ thetaPigeonholeSumBound β S k) ∧ HoldsForBoundedPeriodData β n fun {_ _ _ g} F =>
        ∀ E, IsPolarizationForm F.complex E k.factorial → ∃ x ∈ R g, ∃ a, IsUnit a ∧
          IntertwinesComplex F.complex x.1 a ∧
          aᵀ * x.2 * a = E := by
  classical
  obtain ⟨low, q⟩ := And.intro (s.auxiliary_bound_of_effective_height k) logHeight_le_bound2
  obtain ⟨M, e, M₀, hBound104, level⟩ : ∃ M : ℕ → ℕ, (∀ g, 8 * twiceFactorialPeriodBound g = M g) ∧ (∀ g, M g ≠ 0) ∧
    (∀ g, 8 ∣ M g) ∧
      ∀ g, twiceFactorialPeriodBound g ∣ M g :=
    ⟨_, fun _ => rfl, fun g => by unfold twiceFactorialPeriodBound; positivity, fun _ => dvd_mul_right _ _,
      fun _ => dvd_mul_left _ _⟩
  obtain ⟨Y, y⟩ : ∃ Y : ℕ → ℕ, ∀ g,
    fieldDegreeTowerBound (β + M g + k.factorial) + discriminantPointCountBound β S k + (g + g + 1 + M g) = Y g :=
      ⟨_, fun _ => rfl⟩
  have sum : ∀ g ≤ β, thetaHeightPigeonholeBound g (M g) (3 ^ (heightBound15 (Y g) + Y g)) * 2 ^ k.factorial ^ (g + g)
    ≤
      thetaPigeonholeSumBound β S k := fun g o => by
    simp only [thetaPigeonholeSumBound, e, y]
    exact Finset.single_le_sum (f := fun g => thetaHeightPigeonholeBound g (M g) (3 ^ (heightBound15 (Y g) + Y g)) *
      2 ^ k.factorial ^ (g + g)) (fun _ _ => Nat.zero_le _) (Finset.mem_range_succ_iff.2 o)
  generalize thetaPigeonholeSumBound β S k = B, discriminantPointCountBound β S k = G, heightBound15 = Q at low q y sum ⊢
  clear s
  have k₀ := k.factorial_ne_zero
  have := NeZero.mk k₀
  choose R c m using fun g =>
    exists_bounded_period_representatives (M₀ g) (hBound104 g) (level g) (3 ^ (Q (Y g) + Y g))
  choose S' c' m' using fun g => exists_cover_list_of_pair_bound (R g ×ˢ Finset.univ)
    fun x y t => EncodesPolarizedStructure.unique2 (g := g) (x := x) (y := y) (t := t) k₀
  refine ⟨fun g => if g ≤ β then S' g else ∅, fun g => ?_, fun K _ A σ g F hb hg hK good E hE => ?_⟩
  · beta_reduce
    split_ifs with hg
    · refine (c' g).trans (le_trans ?_ (sum g hg))
      rw [Finset.card_product]
      exact Nat.mul_le_mul (c g) (by simp)
    · exact Nat.zero_le _
  obtain rfl := F.dim_eq
  obtain ⟨Ω, N, X, s, d, hPeriodic18, f⟩ := exists_normalized_period_matrix2 F.riemann_form hE.alternating hE.positive
  obtain ⟨E', hEPrime⟩ := hE.exponent
  have i : E' * (Xᵀ * -J _ ℤ) * X = k.factorial • 1 := by rw [Matrix.mul_assoc, f, hEPrime]
  have cast (m : symplecticIndex _ → ℤ) :
      (F.period *ᵥ fun i => (m i : ℂ)) = N *ᵥ periodMatrix Ω *ᵥ fun i => ((X *ᵥ m) i : ℂ) := by
    rw [← hPeriodic18, ← mulVec_mulVec, ← mulVec_mulVec]
    congr 2
    ext i
    simp [mulVec, dotProduct]
  have cover : IsCommensuratePeriodLattice F.exp.ker Ω k.factorial := by
    refine ⟨s, N, d, fun v q => ((F.kernel _).1 q).elim fun m q => ⟨X *ᵥ m, Eq.symm
      (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 d.isUnit) (q.trans (cast m)))⟩,
        ?_⟩
    rintro _ ⟨v, rfl⟩
    refine (F.kernel _).2 ⟨(E' * (Xᵀ * -J _ ℤ)) *ᵥ v, ?_⟩
    rw [cast, mulVec_mulVec v, mul_eq_smul_one_of_reverse_mul k₀ i, smul_mulVec, one_mulVec, ← mulVec_smul]
    exact congrArg _ (map_nsmul ((periodMatrix Ω).mulVecLin.toAddMonoidHom.comp
      ((Int.castAddHom ℂ).compLeft _)) _ v).symm
  have small := low K A _ _ _ _ hb hg hK good F.exponential Ω cover
  obtain ⟨L, _, z, rfl, deg⟩ :=
    cover.exists_bounded_field_of_definition k₀ (M₀ (dimension6 A)) (hBound104 _) hb hg good F.exponential
  replace deg := y _ ▸ le_add_right (le_add_right deg)
  obtain ⟨Ω, mem, T, U, t, u⟩ := m _ L z ((le_add_left deg).trans (Nat.lt_pow_self (by decide)).le)
    (mul_height_le_three_pow_of_log_height ((q _ _ 1 _ _ L z _ (y _ ▸ le_add_left le_rfl) one_ne_zero
      (M₀ _) deg z.isPeriodMatrix
      (small.mono (y _ ▸ le_add_right le_add_self)) (period_comparison_refl _)).trans
        (Nat.cast_le.2 le_self_add)))
  simp only [hg, ite_true]
  exact m' _ (F.complex, E) _ (Finset.mem_product.2 ⟨mem, Finset.mem_univ _⟩)
    (encode_of_symplectic_period_change d (hPeriodic18 ▸ F.riemann_form) f i t u)

theorem GeneratedByShort.bound_of_le2 (s : GeneratedByShort β n S) :
    ∀ g ≤ β, HasEquivalentPair g (min β n) n (combinedEncodingCountBound β n S) := by
  classical
  unfold combinedEncodingCountBound
  intro g hg K _ A hd hD hA good
  obtain ⟨hBeta2, hd⟩ := le_min_iff.1 hd
  obtain ⟨⟨χ, hχ⟩, f⟩ := exists_period_data_and_finite_fixers K
  let e : AlgebraicClosureRat →+* ℂ := (IsAlgClosed.lift (R := ℚ) (S := AlgebraicClosureRat) (M := ℂ)).toRingHom
  have F : ∀ i, AnalyticUniformization2 (A i) e g := fun i => hA i ▸ (f (A i) e).1.some
  obtain ⟨R, hS, p⟩ := s.exists_bounded_polarized_reps (dimensionAdjustedFactorialBound β S)
  have hn : n + 3 ≤ 3 ^ (2 * β * (2 * β)) + n + 3 := Nat.add_le_add_right (Nat.le_add_left _ _) _
  obtain ⟨U, hU, t⟩ :=
    exists_finset_unramified_characters (3 ^ (2 * β * (2 * β)) + n + 3) K (Matrix (symplecticIndex g) (symplecticIndex g) (ZMod (3 : ℕ+)))
    ⟨hd.trans (le_of_add_le_left hn), hD.trans (le_of_add_le_left hn)⟩ (by
      have : Fintype.card (Matrix (symplecticIndex g) (symplecticIndex g) (ZMod (3 : ℕ+))) = 3 ^ ((g + g) * (g + g)) := by
        rw [← Nat.card_eq_fintype_card, Matrix.card_matrix, Nat.card_zmod]
        simp
      rw [this, add_assoc]
      exact (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul (by omega) (by
        omega))).trans (Nat.le_add_right _ _))
  choose E hE hinv using fun i => s.exists_polarization2 K (A i) e g (F i) hBeta2 hg ⟨hd, hD⟩ (good i) χ hχ
  choose x hx a ha hLin2 hCancels using fun i => p K (A i) e g (F i) hBeta2 hg ⟨hd,
    hD⟩ (good i) (E i) (hE i)
  choose b hb using fun i => (ha i).exists_right_inv
  have hmem : ∀ i, conjugateReduction (F i).law 3 (hb i) ∈ U := fun i => t _
    (((f (A i) e).2 g (F i) 3).imp fun Z hDataZ s hs => conjugateReduction_eq_one (hb i) (hDataZ s hs))
    fun w E s hp hs => conjugateReduction_eq_one (hb i) (AnalyticUniformization2.law_reduction_eq_one (F i) E
      (good i w E ((le_of_add_le_left hn).trans_lt hp)) (N := 3)
        ((le_of_add_le_right hn).trans_lt hp) hs)
  obtain ⟨i, -, i', -, hNonzero, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := Finset.univ) (t := R g ×ˢ U)
    (f := fun i => (x i, conjugateReduction (F i).law 3 (hb i)))
    (by rw [Finset.card_product, Finset.card_fin]; exact Nat.lt_succ_of_le (Nat.mul_le_mul
      (hS g) hU))
    fun i _ => Finset.mem_coe.2 (Finset.mem_product.2 ⟨hx i, hmem i⟩)
  obtain ⟨hxx, hTMul⟩ := Prod.mk.inj heq
  have lin : IntertwinesComplex (F i).complex (F i').complex (b i' * a i) :=
    IntertwinesComplex.mul (IntertwinesComplex.symm9 (hLin2 i') (hb i')) (hxx ▸ hLin2 i)
  have inv : b i * a i' * (b i' * a i) = 1 := by
    rw [mul_assoc, ← mul_assoc (a i'), hb i', one_mul, mul_eq_one_comm.1 (hb i)]
  have keep : (b i' * a i)ᵀ * E i' * (b i' * a i) = E i := by
    calc _ = (a i)ᵀ * ((a i' * b i')ᵀ * (x i').2 * (a i' * b i')) * a i := by
          simp only [← hCancels i', transpose_mul, mul_assoc]
      _ = E i := by rw [hb i', transpose_one, one_mul, mul_one, ← hxx, hCancels i]
  obtain ⟨conj, iso⟩ := galois_descent_of_period_matrices K (A i) (A i') e g (F i) (F i') _ lin
  obtain ⟨u, φ, hφ, -⟩ := iso (IsUnit.of_mul_eq_one_right _ inv) fun s => by
    obtain ⟨f', hLocal15, cf'⟩ := conj s
    rwa [eq_of_residue_intertwines (hE i) (Nat.factorial_ne_zero _) inv lin hLocal15 keep ((Group.isUnit s).map
      (F i).law)
      (hinv i s) (hinv i' s) cf' (N := 3) le_rfl (residue_conj_of_eq (hb i) (hb i') hTMul s)] at cf'
  exact ⟨i, i', hNonzero, u, φ, hφ⟩

end Reduction24.Presentation3

end

section

open ArithBounds.IsArithmeticSubgroup
namespace Reduction24.Presentation3

open NumberField Module

theorem GeneratedByShort.bounded_of_polarized {β n S : ℕ} (s : GeneratedByShort β n S) : Bounded2 β n S := by
  have := AlgebraicClosure.isAlgebraic ℚ
  let e : AlgebraicClosureRat →+* ℂ := (IsAlgClosed.lift : AlgebraicClosureRat →ₐ[ℚ] ℂ)
  have key (K : AlgebraicIntermediateField2) [NumberField K] (A : AbelianVariety5 K) (hd : finrank ℚ K ≤ min β n)
    (additional_joint_input_proof : (discr K).natAbs ≤ n)
      (good : HasBoundedReduction β n A) (F : AnalyticUniformization2 A e (dimension6 A)) :=
    have ⟨d₁, d₃⟩ := le_min_iff.1 hd
    have ⟨χ, hχ⟩ := (exists_period_data_and_finite_fixers K).1
    have ⟨_, hE, inv⟩ := s.exists_polarization2 K A e _ F d₁ good.1 ⟨d₃, additional_joint_input_proof⟩ good.2 χ hχ
    show ∃ X, F.CoversSystem X ∧
      _ from (F.exists_affinePairCover2 hχ hE (Nat.factorial_ne_zero _) inv).imp fun X cover => ⟨cover,
      s.exists_bounded_split_torsion_values (presentationTorsionLevel β (dimensionAdjustedFactorialBound β S).factorial) K A e _ F d₁ good.1 ⟨d₃,
        additional_joint_input_proof⟩ good.2 _
        (presentationTorsionLevel (dimension6 A) (dimensionAdjustedFactorialBound β S).factorial) X (by
          unfold presentationTorsionLevel relationDegree2; positivity)
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (theta_dimension_bound_mono (by
          positivity) good.1)))
        ((dvd_mul_right _ _).mul_right _) cover⟩
  refine ⟨s.exists_polarization2, fun K _ A hd additional_joint_input_proof good => ?_, fun K _ A hn hd additional_joint_input_proof good => ?_, s.bound_of_le2⟩
  all_goals
    obtain ⟨F⟩ := ((exists_period_data_and_finite_fixers K).2 A e).1
    obtain ⟨X, cover, c, ω, c₀, h, low⟩ := key K A hd additional_joint_input_proof good F
  · unfold projectivePresentationBound
    exact cover.hasBoundedProjectivePresentation exists_period_data_and_finite_fixers galois_descent_of_period_matrices good.1 (le_min_iff.1 hd).2 c₀ h low
  · obtain ⟨m, C, p, q, u, -⟩ :=
      exists_small_standard_certificate exists_period_data_and_finite_fixers galois_descent_of_period_matrices theta_reduction_criterion lattice_theta_spanning cover good.1 hn
      (le_min_iff.1 hd).2 ((inertia_discriminant_criterion K n).2 fun p _ lt q => lt.not_ge ((Nat.le_of_dvd
        (Int.natAbs_pos.2 (discr_ne_zero K)) (Int.natCast_dvd.1 q)).trans additional_joint_input_proof)) ⟨le_rfl,
          good.2⟩ c₀ h low rfl rfl
    simp only [presentationCoefficientBound]
    exact ⟨m, C, p, q, u⟩

theorem nine_dvd_adjusted_factorial (b S : ℕ) : 9 ∣ (dimensionAdjustedFactorialBound b S).factorial := by
  unfold dimensionAdjustedFactorialBound levelSixteenFactorialBound combinedFactorialProductBound
  generalize sumOfFactorialBounds _ + _ = t
  have : 0 < (16 ^ t) ^ t := by positivity
  exact Nat.dvd_factorial (by decide) (le_trans (by omega) ((Nat.self_le_factorial _).trans
    (Nat.le_mul_of_pos_left _ (by positivity))))

theorem uniform_bounds_of_weighted_tangent : UniformBoundsOfWeightedTangent := fun e _ h _ _ _ p =>
  (isPolarizedBound_of_level (theta_bounds_of_weighted_tangent h) (rigidity_level_dvd_scaled_level e) p).bounded_of_polarized

end Reduction24.Presentation3

end
