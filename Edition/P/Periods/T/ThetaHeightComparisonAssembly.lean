/- Reading edition
Combines Fourier expansion bounds, Wronskian nonvanishing and cusp estimates on a
reduction domain to prove a computable logarithmic height comparison between theta stage
coordinates.
-/

import P.AdditionalResults.F.FourierSystemCoordinateHeightBounds
import P.Periods.R.ReducedSiegelThetaBounds

section

open ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Matrix

open NumberField Height Module BoundedFourierSystems

variable {g N M : ℕ}

theorem height_comparison_of_slot_bound (hP : JetsQuasiperiodicity) (hC : ThetaNonvanishingInClass) (hM : M ≠ 0) (h₄ : 4 ∣ M)
    {c : ℕ} (h : ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (Ω : Matrix (Fin g) (Fin g) ℂ)
      l χ u w (α β : ℂ),
      IsPeriodMatrix Ω → CoversQuarterClasses χ → α ≠ 0 →
        thetaExpressionValue N M (scaledLatticePoint M l) χ (jets2 Ω) ∘ .inr ∘ .inl = α • (i ∘ u) →
      thetaExpressionValue N M (scaledLatticePoint M l) χ (jets2 Ω) ∘ .inr ∘ .inr = β • (i ∘ w) →
        logHeight u ≤ logHeight w + c * finrank ℚ L) :
    TangentHeightComparison g N M c := by
  rintro L _ _ z l w ⟨μ, -, hw⟩
  obtain ⟨κ, hKappaNeZero, hy⟩ := z.hMatches
  obtain ⟨χ, m, n⟩ := exists_nonvanishing_characteristics hP hC hM h₄ z.isPeriodMatrix
  have exceptionRateNNReal (b) : theta7 z.Ω (boundedToRealPair b) = κ * z.i (z.y b) := congrFun hy b
  have aevalTower_aeval_scaled (b) : jets2 z.Ω (boundedToRealPair b) none = κ * z.i (z.y b) :=
    (hP g _ z.isPeriodMatrix _).1.trans (exceptionRateNNReal b)
  have ne (c) : z.y (χ c) ≠ 0 := fun o => n c (by rw [exceptionRateNNReal, o, map_zero, mul_zero])
  have hFourPowerNeZero : fourPowerFactor g ≠ 0 := by
    unfold fourPowerFactor
    positivity
  have k := h L z.i z.Ω l χ (z.y ^ ((g + 2) * fourPowerFactor g + 1)) (fun x =>
    (w ^ fourPowerFactor g) x.1 * z.y x.2)
    ((∏ c, theta7 z.Ω (boundedToRealPair (χ c))) ^ 4 * κ ^ ((g + 2) * fourPowerFactor g + 1))
      ((M ^ g * μ) ^ fourPowerFactor g * κ) z.isPeriodMatrix m
    (mul_ne_zero (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun c _ => n c)) (pow_ne_zero _ hKappaNeZero))
    (funext fun b => by simp [thetaExpressionValue, aevalTower_aeval_scaled, exceptionRateNNReal, mul_pow, mul_assoc]) (funext fun ⟨I, b⟩ => by
      change (M ^ g * jetMinor N z.Ω (scaledLatticePoint M l) I) ^ fourPowerFactor g * jets2 z.Ω
        (boundedToRealPair b) none = _
      simp only [hw, aevalTower_aeval_scaled, Pi.smul_apply, Function.comp_apply, smul_eq_mul, map_mul, Pi.pow_apply,
        map_pow, mul_pow]
      ring)
  have hyPos := logHeight_nonneg z.y
  have u : logHeight (fun x : _ × _ => (w ^ fourPowerFactor g) x.1 * z.y x.2) ≤ fourPowerFactor g * logHeight w +
    logHeight z.y := by
    rw [← logHeight_pow]
    rcases eq_or_ne (w ^ fourPowerFactor g) 0 with o | o
    · rw [o]
      simpa [← Pi.zero_def] using hyPos
    · exact (logHeight_fun_mul_eq o (Function.ne_iff.2 ⟨_, ne (0, 0)⟩)).le
  have D1 : (1 : ℝ) ≤ fourPowerFactor g := Nat.one_le_cast.2 hFourPowerNeZero.bot_lt
  rw [logHeight_pow] at k
  push_cast at k
  refine le_of_mul_le_mul_left ?_ (one_pos.trans_le D1)
  nlinarith [mul_le_mul_of_nonneg_right D1 (by positivity : (0 : ℝ) ≤ c * finrank ℚ L)]

theorem computable_combinedCoordinateBound {α : Type} [Primcodable α] {g M R : α →
    ℕ} (hg : Computable g) (hM : Computable M)
    (hR : Computable R) : Computable fun x => combinedCoordinateBound (g x) (M x) (R x) := by
  unfold combinedCoordinateBound symplecticClassCountBound coordinateFactorialTerm thetaValueBound coordinateHeightExponent fourPowerFactor
  fun_prop

end Reduction24

end

section

open ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Matrix

open BoundedFourierSystems

variable {g N M : ℕ} {a : RealCoordinatePair (Fin g)} {χ : BoundedCoordinatePair (Fin g) 2 →
    BoundedCoordinatePair (Fin g) M} {γ : ThetaTransformation3 (Fin g)}

private theorem hasBoundedFourierExpansion_transformed_jet (hP : JetsQuasiperiodicity) (hE : JetsHolomorphic) (hM : M ≠ 0) (h₂ : Even M)
    (ha : TorsionCongruent M a 0) (j : Option (Fin g)) :
      HasBoundedFourierExpansion {ξ | IsPeriodMatrix (periodMatrixOfCoords M ξ)} (2 * g + 2)
      fun ξ => j.elim 1 (fun _ => (M : ℂ)) * γ.transformedJets2 (periodMatrixOfCoords M ξ) a j := by
  obtain ⟨b, η, h₁, h₃⟩ := γ.exists_transformation_theta_formula hP hM h₂ ha
  refine ((hE g M b j).root_of_unity_mul (isOfFinOrder_iff_pow_eq_one.2 ⟨4 * M, by
    omega, h₁⟩)).congr fun ξ hξ => ?_
  rw [h₃ _ hξ, mul_left_comm]

private theorem isOfFinOrder_exp_sym_of_reduces2 (hM : M ≠ 0) {a' : RealCoordinatePair (Fin g)} (ha : TorsionCongruent M a 0)
    (ha' : TorsionCongruent M a' 0) :
    IsOfFinOrder (expPiI (symplecticPairing3 a' a)) := by
  obtain ⟨l, rfl⟩ := reduces_to_zero_iff.1 ha
  obtain ⟨l', rfl⟩ := reduces_to_zero_iff.1 ha'
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨2 * M ^ 2, by positivity, ?_⟩
  rw [expPiI, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
  refine ⟨l'.1 ⬝ᵥ l.2 - l'.2 ⬝ᵥ l.1, ?_⟩
  have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
  simp only [symplecticPairing3, scaledLatticePoint, integerToRealPair, dotProduct, Prod.smul_fst, Prod.smul_snd,
    Pi.smul_apply, smul_eq_mul,
    mul_mul_mul_comm _ _ (M : ℝ)⁻¹, ← Finset.mul_sum]
  push_cast
  field_simp

theorem hasBoundedFourierExpansion_stageSlot (hP : JetsQuasiperiodicity) (hE : JetsHolomorphic) (hM : M ≠ 0) (h₂ : Even M)
    (hN : N ∣ M)
    (ha : TorsionCongruent M a 0) (i : ThetaExpressionIndex g N M) :
      HasBoundedFourierExpansion {ξ | IsPeriodMatrix (periodMatrixOfCoords M ξ)} (coordinateFactorialTerm g)
      fun ξ => thetaExpressionValue N M a χ (γ.transformedJets2 (periodMatrixOfCoords M ξ)) i := by
  have hn : Fintype.card (Sym2 (Fin g)) ≤ (g + 1) ^ 2 := by
    rw [Sym2.card, Fintype.card_fin]
    exact Nat.choose_le_pow _ _
  have hp : ∀ {n} (b : BoundedCoordinatePair (Fin g) n), n ∣ M → TorsionCongruent M (boundedToRealPair b) 0 :=
    fun b hn => by
    simpa using (add_torsion_point_reduces_to2 0 b).of_dvd3 hM hn
  have h₀ : ∀ b : BoundedCoordinatePair (Fin g) M,
    HasBoundedFourierExpansion {ξ | IsPeriodMatrix (periodMatrixOfCoords M ξ)} (2 * g + 2) fun ξ =>
    γ.transformedJets2 (periodMatrixOfCoords M ξ) (boundedToRealPair b) none :=
    fun b => by simpa using hasBoundedFourierExpansion_transformed_jet hP hE hM h₂ (hp b dvd_rfl) none
  obtain ⟨e, he⟩ : ∃ e, e = (g + 2) ^ 3 := ⟨_, rfl⟩
  obtain ⟨n, hn'⟩ : ∃ n, n = Fintype.card (Sym2 (Fin g)) := ⟨_, rfl⟩
  have e₁ : (g + 1) * (2 * g + 2 + n) ≤ e := by
    rw [he, hn']
    nlinarith [Nat.mul_le_mul_left (g + 1) hn, Nat.zero_le (g ^ 2)]
  have e₂ : 2 * g + 2 + n ≤ e := le_trans (Nat.le_mul_of_pos_left _ g.succ_pos) e₁
  have e₃ : 1 ≤ 4 ^ g := Nat.one_le_pow _ _ (by norm_num)
  rcases i with b | b | ⟨I, b⟩
  · refine ((h₀ b).pow _).mono (Nat.mul_le_mul_left _ ?_)
    omega
  · refine (((HasBoundedFourierExpansion.abelianProd fun c _ => h₀ (χ c)).pow 4).mul ((h₀ b).pow _)).mono ?_
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← mul_pow,
      ← hn',
      coordinateFactorialTerm, coordinateHeightExponent, fourPowerFactor, ← he, Nat.reduceMul]
    generalize 4 ^ g = k at e₃
    nlinarith [Nat.mul_le_mul_left k e₂, Nat.mul_le_mul_left (g * k) e₂, Nat.zero_le (g * k * e),
      Nat.zero_le (k * e),
      Nat.zero_le (((g + 3) * (4 * k) + 1) * (g + 1).factorial)]
  · have hd := HasBoundedFourierExpansion.det (F := fun ξ => of fun i j =>
      expPiI (symplecticPairing3 (boundedToRealPair (I i)) a) *
      (j.elim 1 (fun _ => (M : ℂ)) * γ.transformedJets2 (periodMatrixOfCoords M ξ) (a + boundedToRealPair (I i)) j)) fun i
        j =>
        (hasBoundedFourierExpansion_transformed_jet hP hE hM h₂ (((add_torsion_point_reduces_to2 a (I i)).of_dvd3 hM hN).trans
          ha) j).root_of_unity_mul
          (isOfFinOrder_exp_sym_of_reduces2 hM ha (hp _ hN))
    refine (((hd.pow (fourPowerFactor g)).mul (h₀ b)).congr fun ξ _ => ?_).mono ?_
    · simp only [thetaExpressionValue, mul_left_comm (expPiI _)]
      congr 2
      refine (det_mul_row (fun j : Option (Fin g) => j.elim 1 fun _ => (M : ℂ))
        (of fun i j => expPiI (symplecticPairing3 (boundedToRealPair (I i)) a) * γ.transformedJets2 (periodMatrixOfCoords M ξ)
          (a + boundedToRealPair (I i)) j)).trans ?_
      simp [Fintype.prod_option]
    · simp only [Fintype.card_option, Fintype.card_fin, ← hn', coordinateFactorialTerm, coordinateHeightExponent, ← he]
      generalize fourPowerFactor g = k
      generalize (g + 1).factorial = q
      nlinarith [Nat.mul_le_mul_left k e₁, Nat.mul_le_mul_left k e₂, Nat.zero_le (g * k * e),
        Nat.zero_le (k * e),
        Nat.zero_le (g * k * q), Nat.zero_le (k * q), Nat.zero_le (k * g)]

end Reduction24

end

section

open ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Matrix

variable {g N M R : ℕ} {Ω Ω' : Matrix (Fin g) (Fin g) ℂ} {F : Set (Matrix (Fin g) (Fin g) ℂ)}
    {a a' : RealCoordinatePair (Fin g)}
  {χ : BoundedCoordinatePair (Fin g) 2 → BoundedCoordinatePair (Fin g) M} {γ : ThetaTransformation3 (Fin g)}

theorem layered_point_reduces_to_zero2 (b : BoundedCoordinatePair (Fin g) N) :
    TorsionCongruent N (boundedToRealPair b) (0 : RealCoordinatePair (Fin g)) := by
  simpa using add_torsion_point_reduces_to2 (0 : RealCoordinatePair (Fin g)) b

theorem ThetaTransformation3.norm_transformed_jet2 (γ : ThetaTransformation3 (Fin g)) (a : RealCoordinatePair (Fin g))
    (j : Option (Fin g)) :
    ‖γ.transformedJets2 Ω a j‖ = ‖jets2 Ω (γ.map a) j‖ := by
  rw [ThetaTransformation3.transformedJets2, norm_mul, γ.phaseNorm, one_mul]

theorem norm_stageSlot_inr_inr (I : Option (Fin g) → BoundedCoordinatePair (Fin g) N) (b : BoundedCoordinatePair (Fin g) M) :
    ‖thetaExpressionValue N M a χ (γ.transformedJets2 Ω) (.inr (.inr (I, b)))‖ =
      (M ^ g * ‖jetDeterminant2 Ω fun i => γ.map (a + boundedToRealPair (I i))‖) ^ fourPowerFactor g * ‖γ.transformedJets2
        Ω (boundedToRealPair b) none‖ := by
  have e : (of fun i j => expPiI (symplecticPairing3 (boundedToRealPair (I i)) a) * γ.transformedJets2 Ω
    (a + boundedToRealPair (I i)) j) =
      of fun i j =>
        (expPiI (symplecticPairing3 (boundedToRealPair (I i)) a) * γ.phase (a + boundedToRealPair
          (I i))) * jets2 Ω (γ.map (a + boundedToRealPair (I i))) j := by
    ext i j
    simp only [of_apply, ThetaTransformation3.transformedJets2, mul_assoc]
  have p : ‖∏ i, expPiI (symplecticPairing3 (boundedToRealPair (I i)) a) * γ.phase
    (a + boundedToRealPair (I i))‖ = 1 := by
    rw [norm_prod]
    exact Finset.prod_eq_one fun i _ => by rw [norm_mul, norm_ex_ofReal, γ.phaseNorm, one_mul]
  simp only [thetaExpressionValue]
  rw [e, det_scaled_jets_eq_prod_mul_wronskian2, norm_mul, norm_pow, norm_mul, norm_mul, p, one_mul, norm_pow,
    Complex.norm_natCast]

theorem ThetaTransformation3.exists_wronskian_norm_eq_translate (hP : JetsQuasiperiodicity) (γ : ThetaTransformation3 (Fin g)) (hN : N ≠ 0)
    (hPeriod12 : IsPeriodMatrix Ω) (a : RealCoordinatePair (Fin g))
    (I : Option (Fin g) → BoundedCoordinatePair (Fin g) N) : ∃ J : Option (Fin g) → BoundedCoordinatePair (Fin g) N,
      ‖jetDeterminant2 Ω fun i => γ.map (a + boundedToRealPair (J i))‖ = ‖jetDeterminant2 Ω fun i =>
        γ.map a + boundedToRealPair (I i)‖ := by
  choose J hIndexJ using fun i => γ.exists_torsion_translate_mod_lattice a hN (I i)
  exact ⟨J, norm_wronskian_eq_of_reduces hP hPeriod12 hIndexJ⟩

theorem hasDerivAt_proportional_of_weighted {κ : Type} {w : ℂ → ℂ} {f : κ → ℂ → ℂ} {c : ℂ} {b₀ : κ}
    (hd : ∀ b, HasDerivAt (fun t => w t * f b t) (c * (w 0 * f b 0)) 0) (hb : DifferentiableAt ℂ
      (f b₀) 0)
    (ne : w 0 * f b₀ 0 ≠ 0) : ∃ c', ∀ b, HasDerivAt (f b) (c' * f b 0) 0 := by
  have hw₀ := left_ne_zero_of_mul ne
  have hf₀ := right_ne_zero_of_mul ne
  have hw : DifferentiableAt ℂ w 0 := by
    refine ((hd b₀).differentiableAt.div hb hf₀).congr_of_eventuallyEq ?_
    filter_upwards [hb.continuousAt.eventually_ne hf₀] with t ht
    simp [ht]
  refine ⟨c - deriv w 0 / w 0, fun b => ?_⟩
  have key := ((hd b).div hw.hasDerivAt hw₀).congr_of_eventuallyEq (f₁ := f b) (by
    filter_upwards [hw.continuousAt.eventually_ne hw₀] with t ht
    simp [ht])
  convert key using 1
  field_simp

theorem IsFundamentalDomain2.stageSlot_ne_zero (hP : JetsQuasiperiodicity) (hA : ReductionStepRealization) (hC : ThetaNonvanishingInClass)
    (h : IsFundamentalDomain2 N R F)
    (hM : M ≠ 0) (h₂ : Even M) (hN : N ∣ M) (hPeriod12 : IsPeriodMatrix Ω) :
      thetaExpressionValue N M a χ (γ.transformedJets2 Ω) ∘ .inr ∘ .inr ≠ 0 := by
  have hN₀ : N ≠ 0 := ne_zero_of_dvd_ne_zero hM hN
  obtain ⟨I, hI⟩ := h.exists_nonvanishing_wronskian hP hA hN₀ hPeriod12 (γ.map a)
  obtain ⟨J, hIndexJ⟩ := γ.exists_wronskian_norm_eq_translate hP hN₀ hPeriod12 a I
  obtain ⟨q, hq, hq₀⟩ := hC g Ω hPeriod12 0
  obtain ⟨b, hb⟩ := γ.exists_torsion_preimage_mod_lattice2 hM h₂ (hq.of_dvd3 hM h₂.two_dvd)
  obtain ⟨η, hη, -, hj⟩ := hb.exists_unit_phase_mul_jets2 hP
  intro e
  have e' : ‖thetaExpressionValue N M a χ (γ.transformedJets2 Ω) (.inr (.inr (J, b)))‖ = 0 :=
    norm_eq_zero.2 (congrFun e (J, b))
  rw [norm_stageSlot_inr_inr, hIndexJ, γ.norm_transformed_jet2, hj Ω hPeriod12, norm_mul, hη, one_mul,
    (hP g Ω hPeriod12 q).1] at e'
  exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 hM))
    (norm_ne_zero_iff.2 hI)))
    (norm_ne_zero_iff.2 hq₀) e'

theorem IsFundamentalDomain2.exists_im_trace_bound_of_ratio (hP : JetsQuasiperiodicity) (hB : JetBound) (h : IsFundamentalDomain2 N R F) (hR : R ≠ 0)
    (hM : M ≠ 0)
    (h₂ : Even M) (hN : N ∣ M) (hχ : CoversQuarterClasses χ) {δ : ℝ} (hδ : 0 < δ) : ∃ r : ℝ, ∀ Ω ∈ F, ∀ b,
      δ * ‖thetaExpressionValue N M a χ (γ.transformedJets2 Ω) ∘ .inr ∘ .inr‖ ≤ ‖thetaExpressionValue N M a χ (γ.transformedJets2 Ω)
        (.inr (.inl b))‖ → Ω.trace.im ≤ r := by
  have hN₀ : N ≠ 0 := ne_zero_of_dvd_ne_zero hM hN
  obtain ⟨c, C, s, t, hc, hst, hd⟩ := h.decay
  rw [Fintype.card_fin] at hst
  set B : ℝ := (10 * R) ^ (g + 1) with hBDef
  set A : ℝ := δ * ((M ^ g * c) ^ fourPowerFactor g * (1 / 2)) with hADef
  set K : ℝ := (C * B ^ (Fintype.card (BoundedCoordinatePair (Fin g) 2) - 1)) ^ 4 * B ^ ((g + 2) * fourPowerFactor g +
    1) with hKDef
  have hMCastPos : (0 : ℝ) < M := Nat.cast_pos.2 (Nat.pos_of_ne_zero hM)
  have hAPos : 0 < A := by positivity
  have hu : 0 < 4 * t - fourPowerFactor g * s := by
    simp only [fourPowerFactor, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    linarith
  refine ⟨K / A / (4 * t - fourPowerFactor g * s), fun Ω hPeriod12 b hb => ?_⟩
  have hS := h.isPeriodMatrix Ω hPeriod12
  obtain ⟨hW, q, hq, hT⟩ := hd Ω hPeriod12
  set T := Ω.trace.im
  have hOmegaInvR : ImaginaryPartLowerBound (1 / R) Ω := fun x => by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ ?_) (h.imLowerBound Ω hPeriod12 x)
    · gcongr
      norm_num
    · exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hNormGammaLeB : ∀ x, ‖γ.transformedJets2 Ω x none‖ ≤ B := fun x => by
    rw [γ.norm_transformed_jet2]
    exact hB g R Ω hR hOmegaInvR _ _
  have low : A * Real.exp (-(fourPowerFactor g * s) * T) ≤ δ * ‖thetaExpressionValue N M a χ
    (γ.transformedJets2 Ω) ∘ .inr ∘ .inr‖ := by
    obtain ⟨I, hI⟩ := hW (γ.map a)
    obtain ⟨J, hIndexJ⟩ := γ.exists_wronskian_norm_eq_translate hP hN₀ hS a I
    obtain ⟨b₀, hb₀⟩ := h.exists_half_le_norm_transformed_theta hP hM h₂ hN hPeriod12 γ
    have e : A * Real.exp (-(fourPowerFactor g * s) * T) =
        δ * ((M ^ g * (c * Real.exp (-s * T))) ^ fourPowerFactor g * (1 / 2)) := by
      rw [show -(fourPowerFactor g * s) * T = fourPowerFactor g * (-s * T) by ring, Real.exp_nat_mul, hADef]
      simp only [mul_pow]
      ring
    rw [e]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (norm_le_pi_norm _ (J, b₀))) hδ.le
    change _ ≤ ‖thetaExpressionValue N M a χ (γ.transformedJets2 Ω) (.inr (.inr (J, b₀)))‖
    rw [norm_stageSlot_inr_inr, hIndexJ]
    gcongr
  have up : ‖thetaExpressionValue N M a χ (γ.transformedJets2 Ω) (.inr (.inl b))‖ ≤ K * Real.exp (-(4 * t) * T) := by
    have hq' : TorsionCongruent 4 (γ.map.symm q) 0 := by
      rw [← γ.reducesIff, Equiv.apply_symm_apply]
      exact hq.trans (γ.map_zero.of_dvd3 (by norm_num) (by norm_num)).symm
    obtain ⟨c₀, hc₀⟩ := hχ _ hq'
    rw [← γ.reducesIff, Equiv.apply_symm_apply] at hc₀
    have small : ‖γ.transformedJets2 Ω (boundedToRealPair (χ c₀)) none‖ ≤ C * Real.exp (-t * T) := by
      rw [γ.norm_transformed_jet2, (hP g Ω hS _).1]
      exact hT _ hc₀
    have combined_hypotheses : ∏ c ∈ Finset.univ.erase c₀,
      ‖γ.transformedJets2 Ω (boundedToRealPair (χ c)) none‖ ≤ B ^ (Fintype.card
      (BoundedCoordinatePair (Fin g) 2) - 1) := by
      rw [← Finset.card_univ, ← Finset.card_erase_of_mem (Finset.mem_univ c₀), ← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun _ _ => hNormGammaLeB _
    have all : ‖∏ c, γ.transformedJets2 Ω (boundedToRealPair (χ c)) none‖ ≤ C * Real.exp
      (-t * T) * B ^ (Fintype.card (BoundedCoordinatePair (Fin g) 2) - 1) := by
      rw [norm_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ c₀)]
      exact mul_le_mul small combined_hypotheses (Finset.prod_nonneg fun _ _ =>
        norm_nonneg _) ((norm_nonneg _).trans small)
    have e : K * Real.exp (-(4 * t) * T) = (C * Real.exp (-t * T) * B ^ (Fintype.card
      (BoundedCoordinatePair (Fin g) 2) - 1)) ^ 4 *
        B ^ ((g + 2) * fourPowerFactor g + 1) := by
      rw [show -(4 * t) * T = (4 : ℕ) * (-t * T) by push_cast; ring, Real.exp_nat_mul, hKDef]
      simp only [mul_pow]
      ring
    rw [e]
    simp only [thetaExpressionValue]
    rw [norm_mul, norm_pow, norm_pow]
    have := hNormGammaLeB (boundedToRealPair b)
    gcongr
  have key : A * Real.exp ((4 * t - fourPowerFactor g * s) * T) ≤ K := by
    have := mul_le_mul_of_nonneg_right (low.trans (hb.trans up)) (Real.exp_pos (4 * t * T)).le
    rw [mul_assoc A, mul_assoc K, ← Real.exp_add, ← Real.exp_add,
      show -(4 * t) * T + 4 * t * T = 0 by ring,
      Real.exp_zero, mul_one] at this
    rwa [show (4 * t - fourPowerFactor g * s) * T = -(fourPowerFactor g * s) * T + 4 * t * T by ring]
  rw [le_div_iff₀ hu, le_div_iff₀ hAPos]
  have := Real.add_one_le_exp ((4 * t - fourPowerFactor g * s) * T)
  nlinarith

theorem IsFundamentalDomain2.eq_zero_of_hasDerivAt_eq_smul (hP : JetsQuasiperiodicity) (h : IsFundamentalDomain2 N R F) (hM : M ≠ 0)
    (h₂ : Even M)
    (hN : N ∣ M) (hPeriod12 : Ω ∈ F) {Z : Matrix (Fin g) (Fin g) ℂ} (hDataZ : Z.IsSymm)
    (hEventually56 : ∀ᶠ t : ℂ in nhds 0, IsPeriodMatrix (Ω + t • Z))
    (diff : ∀ b : BoundedCoordinatePair (Fin g) M, DifferentiableAt ℂ (fun t : ℂ =>
      theta7 (Ω + t • Z) (boundedToRealPair b)) 0)
    (ne : thetaExpressionValue N M a χ (γ.transformedJets2 Ω) ∘ .inr ∘ .inr ≠ 0) {c : ℂ}
    (hd : ∀ l, HasDerivAt (fun t : ℂ => thetaExpressionValue N M a χ (γ.transformedJets2 (Ω + t • Z)) (.inr (.inr l)))
      (c * thetaExpressionValue N M a χ (γ.transformedJets2 Ω) (.inr (.inr l))) 0) : Z = 0 := by
  obtain ⟨⟨I, b₀⟩, hNonzero⟩ := Function.ne_iff.1 ne
  have hf : DifferentiableAt ℂ (fun t : ℂ =>
    γ.transformedJets2 (Ω + t • Z) (boundedToRealPair b₀) none) 0 := by
    obtain ⟨b, η, -, hb⟩ := γ.exists_transformation_theta_formula hP hM h₂ (layered_point_reduces_to_zero2 b₀)
    refine ((diff b).const_mul η).congr_of_eventuallyEq ?_
    filter_upwards [hEventually56] with t ht
    rw [hb _ ht, (hP g _ ht _).1]
  obtain ⟨c', hc'⟩ := hasDerivAt_proportional_of_weighted (c := c) (b₀ := b₀)
    (f := fun (b : BoundedCoordinatePair (Fin g) M) (t : ℂ) =>
      γ.transformedJets2 (Ω + t • Z) (boundedToRealPair b) none)
    (w := fun t : ℂ =>
      (M ^ g * (of fun i j => expPiI (symplecticPairing3 (boundedToRealPair (I i)) a) * γ.transformedJets2
        (Ω + t • Z) (a + boundedToRealPair (I i)) j).det) ^
      fourPowerFactor g)
    (fun b => by simpa only [thetaExpressionValue, zero_smul, add_zero] using hd (I, b)) hf
    (by simpa only [thetaExpressionValue, zero_smul, add_zero, Function.comp, Pi.zero_apply] using hNonzero)
  refine h.hDerivNondeg Ω hPeriod12 c' Z hDataZ fun b => ?_
  obtain ⟨b', hb'⟩ :=
    γ.exists_torsion_preimage_mod_lattice2 hM h₂ ((layered_point_reduces_to_zero2 b).of_dvd3 hM hN)
  obtain ⟨η, hη, -, hj⟩ := hb'.exists_unit_phase_mul_jets2 hP
  have hu : γ.phase (boundedToRealPair b') * η ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_mul, γ.phaseNorm, hη, one_mul]
    exact one_ne_zero
  have row : ∀ Ω', IsPeriodMatrix Ω' →
    theta7 Ω' (boundedToRealPair b) = (γ.phase (boundedToRealPair b') * η)⁻¹ * γ.transformedJets2 Ω'
    (boundedToRealPair b') none := fun Ω' h' => by
    rw [ThetaTransformation3.transformedJets2, hj _ h', (hP g _ h' _).1, ← mul_assoc (γ.phase _), inv_mul_cancel_left₀ hu]
  have key := ((hc' b').const_mul (γ.phase (boundedToRealPair b') * η)⁻¹).congr_of_eventuallyEq
    (f₁ := fun t : ℂ => theta7 (Ω + t • Z) (boundedToRealPair b)) (by
      filter_upwards [hEventually56] with t ht
      exact row _ ht)
  convert key using 1
  rw [row Ω (h.isPeriodMatrix Ω hPeriod12), zero_smul, add_zero]
  ring

end Reduction24

end

section

open ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Matrix

open BoundedFourierSystems Filter Topology

variable {g N M R : ℕ} {F : Set (Matrix (Fin g) (Fin g) ℂ)}

theorem IsFundamentalDomain2.height_comparison_of_reduction_domain (hP : JetsQuasiperiodicity) (hA : ReductionStepRealization) (hC : ThetaNonvanishingInClass)
    (hB : JetBound)
    (hE : JetsHolomorphic) (h : IsFundamentalDomain2 N R F) (hR : R ≠ 0) (hM : M ≠ 0) (h₄ : 4 ∣ N) (hN : N ∣ M) :
    TangentHeightComparison g N M (logHeightComparisonConstant (combinedCoordinateBound g M R)) := by
  have h₂ : Even M := even_iff_two_dvd.2 ((show 2 ∣ 4 by norm_num).trans (h₄.trans hN))
  refine height_comparison_of_slot_bound hP hC hM (h₄.trans hN) fun L _ _ i Ω l χ u w α β hPeriod12 hχ hα hu hw =>
    ?_
  have ha : TorsionCongruent M (scaledLatticePoint M l) 0 := reduces_to_zero_iff.2 ⟨l, rfl⟩
  obtain ⟨S, _, δ, card, mod, all⟩ := exists_bounded_finite_data hP hM h₂ hN ha χ
  have red : ∀ Ω, IsPeriodMatrix Ω → ∃ s ξ, periodMatrixOfCoords M ξ ∈ F ∧ ∃ c : ℂ, c ≠ 0 ∧
      thetaExpressionValue N M (scaledLatticePoint M l) χ (jets2 Ω) = c • thetaExpressionValue N M (scaledLatticePoint M l) χ
        ((δ s).transformedJets2 (periodMatrixOfCoords M ξ)) := fun Ω hPeriod12 => by
    obtain ⟨Ω', hF, st⟩ := h.reduce Ω hPeriod12
    obtain ⟨γ, h₁, h₃⟩ := hA g Ω Ω' hPeriod12 st
    obtain ⟨s, hs⟩ := all γ h₁
    obtain ⟨ξ, rfl⟩ := exists_period_coords_of_is_symm hM (h.isPeriodMatrix _ hF).1
    exact ⟨s, ξ, hF, hs _ (h.isPeriodMatrix _ hF) ▸ h₃.exists_ne_zero_smul_stageSlot hP hPeriod12 (h.isPeriodMatrix _ hF)⟩
  have back : ∀ s Ω', IsPeriodMatrix Ω' → ∃ Ω, IsPeriodMatrix Ω ∧ ∃ c : ℂ, c ≠ 0 ∧
      thetaExpressionValue N M (scaledLatticePoint M l) χ ((δ s).transformedJets2 Ω') = c • thetaExpressionValue N M (scaledLatticePoint M l) χ (jets2 Ω) :=
        fun s Ω' h' => by
    obtain ⟨Ω, h₁, h₃⟩ := (mod s).2 Ω' h'
    obtain ⟨c, hc, e⟩ := h₃.exists_ne_zero_smul_stageSlot (N := N) (a := scaledLatticePoint M l) (χ := χ) hP h₁ h'
    exact ⟨Ω, h₁, c⁻¹, inv_ne_zero hc, by rw [e, inv_smul_smul₀ hc]⟩
  let X : System (Sym2 (Fin g)) (ThetaExpressionIndex g N M) S (combinedCoordinateBound g M R) :=
    { domain := {ξ | IsPeriodMatrix (periodMatrixOfCoords M ξ)}
      reduced := {ξ | periodMatrixOfCoords M ξ ∈ F}
      value := fun s ξ => thetaExpressionValue N M (scaledLatticePoint M l) χ ((δ s).transformedJets2 (periodMatrixOfCoords M ξ))
      pos := by unfold combinedCoordinateBound; positivity
      hCard19 := by
        rw [Sym2.card, Fintype.card_fin]
        exact (Nat.choose_le_pow _ _).trans (Nat.le_add_left _ _)
      cardBound3 := card.trans (by unfold combinedCoordinateBound; omega)
      isOpen := is_open_period_domain
      isPreconnected := is_preconnected_period_domain
      hSiegel4 := fun ξ hξ => h.isPeriodMatrix _ hξ
      stageCompat := fun ξ hξ t ht => siegel_period_shift_of_im_nonneg hξ ht
      boundedFourier := fun s i => (hasBoundedFourierExpansion_stageSlot hP hE hM h₂ hN ha i).mono (by
        unfold combinedCoordinateBound; omega)
      conjugate := fun s s' ξ hξ => by
        obtain ⟨Ω, h₁, c, hc, e⟩ := back s _ hξ
        obtain ⟨Ω', h₃, h₅⟩ := (mod s').1 Ω h₁
        obtain ⟨d, hd, e'⟩ := h₅.exists_ne_zero_smul_stageSlot (N := N) (a := scaledLatticePoint M l) (χ := χ) hP h₁ h₃
        obtain ⟨hsMem20, rfl⟩ := exists_period_coords_of_is_symm hM h₃.1
        exact ⟨hsMem20, h₃, c * d, mul_ne_zero hc hd, by rw [e, e', smul_smul]⟩
      reduce := fun s ξ hξ => by
        obtain ⟨Ω, h₁, c, hc, e⟩ := back s _ hξ
        obtain ⟨s', hsMem20, h₃, d, hd, e'⟩ := red Ω h₁
        exact ⟨s', hsMem20, h₃, c * d, mul_ne_zero hc hd, by rw [e, e', smul_smul]⟩
      lower := fun ξ hξ t ht => by
        have k := (h.imLowerBound _ hξ).shift hR (B := combinedCoordinateBound g M R) (by
          unfold combinedCoordinateBound; omega) ht
        refine ⟨k.isPeriodMatrix2 (by positivity), fun s => (norm_transformed_stageSlot_le hB hM hR k).trans ?_⟩
        refine (le_mul_of_one_le_right (Nat.cast_nonneg _)
          (h.one_le_scaled_stageSlot_norm (a := scaledLatticePoint M l) (χ := χ) (γ := δ s) hP hM h₂ hN hξ)).trans ?_
        rw [← mul_assoc, mul_comm (thetaValueBound g M R : ℝ)]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        exact_mod_cast show 2 ^ coordinateHeightExponent g * thetaValueBound g M R ≤ combinedCoordinateBound g M R by
          unfold combinedCoordinateBound; omega }
  have hNM := Nat.le_of_dvd (Nat.pos_of_ne_zero hM) hN
  have hb : M ^ (2 * g * (g + 2)) ≤ combinedCoordinateBound g M R := by unfold combinedCoordinateBound; omega
  obtain ⟨s, ξ, hξ, e⟩ := red Ω hPeriod12
  refine coordinate_log_height_comparison _ _ _ _ _ _ X (.inr ∘ .inr) (.inr ∘ .inl) (le_trans ?_ hb) (le_trans ?_ hb)
    (fun s ξ hξ c v hd => ?_) (fun b s ε hε => ?_) L i u w _ ⟨s, ξ, h.isPeriodMatrix _ hξ, e⟩ α β hα hu hw
  · simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_option]
    calc (N ^ g * N ^ g) ^ (g + 1) * (M ^ g * M ^ g) ≤
          (M ^ g * M ^ g) ^ (g + 1) * (M ^ g * M ^ g) := by
            gcongr
      _ = _ := by ring
  · simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← pow_add]
    exact Nat.pow_le_pow_right (Nat.pos_of_ne_zero hM) (by nlinarith)
  · have line : DifferentiableAt ℂ (fun t : ℂ => ξ + t • v) 0 := by fun_prop
    have hEventually56 : ∀ᶠ t : ℂ in 𝓝 0, IsPeriodMatrix (periodMatrixOfCoords M (ξ + t • v)) :=
      line.continuousAt.eventually (is_open_period_domain.mem_nhds (by simpa using h.isPeriodMatrix _ hξ))
    refine eq_zero_of_period_matrix_eq_zero hM (h.eq_zero_of_hasDerivAt_eq_smul (a := scaledLatticePoint M l) (χ := χ)
      (γ := δ s) (c := c)
      hP hM h₂ hN hξ (period_matrix_is_symm v)
      (by simpa only [period_matrix_add_smul] using hEventually56) (fun b => ?_)
      (h.stageSlot_ne_zero hP hA hC hM h₂ hN (h.isPeriodMatrix _ hξ)) fun j => by
        simp only [← period_matrix_add_smul]; exact hd j)
    have hAtBasePoint := (hE g M b none).choose_spec.1.analytic_on_nhd is_open_period_domain _ hEventually56.self_of_nhds
    refine (hAtBasePoint.differentiableAt.comp 0 line).congr_of_eventuallyEq (hEventually56.mono fun t ht => ?_)
    simp only [← period_matrix_add_smul, Function.comp_apply, Option.elim, one_mul, (hP g _ ht _).1]
  · obtain ⟨r, hr⟩ := h.exists_im_trace_bound_of_ratio (a := scaledLatticePoint M l) (γ := δ s) hP hB hR hM h₂ hN hχ hε
    obtain ⟨K, k₁, k₂, k₃⟩ := h.compact r
    exact ⟨_, is_compact_period_preimage hM k₁, fun ξ hξ => k₂ _ hξ,
      fun ξ hξ => h.stageSlot_ne_zero hP hA hC hM h₂ hN (k₂ _ hξ), fun ξ hξ k => k₃ _ hξ (hr _ hξ b k)⟩

theorem exists_computable_height_comparison : ComputableTangentComparison := by
  obtain ⟨N, R, h₁, h₂, h⟩ := exists_computable_reduction_domain
  refine ⟨N, fun g M => logHeightComparisonConstant (combinedCoordinateBound g M (R g)), h₁, computable_log_height_comparison.comp
    (computable_combinedCoordinateBound Computable.fst Computable.snd (h₂.comp Computable.fst)), fun g => ?_⟩
  obtain ⟨h₃, h₄, h₅, F, hF⟩ := h g
  exact ⟨h₃, h₄, hF.theta_nonvanishing_of_reduction theta_first_jet_translation_law exists_change_of_forward_steps h₃, fun M hM hN =>
    hF.height_comparison_of_reduction_domain theta_first_jet_translation_law exists_change_of_forward_steps exists_nonzero_theta_level_two jet_norm_le_of_reduced bounded_theta_coordinate_expansion h₅ hM
      ((show 4 ∣ 8 by norm_num).trans h₄) hN⟩

end Reduction24

end
