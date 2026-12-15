/- Reading edition
Derives a quantitative estimate involving specialised logarithmic Jacobians, the sum of
exceptional prime norms and a growth term depending on the number field degree.
-/

module
public import P.Consequences.S.SpecialisedShiftedDeterminantExpansion
public import P.Consequences.C.CoordinateFrameAlgebraicSizeBounds
public import P.Consequences.G.GlobalLogarithmicFactorBound
public import P.Consequences.L.LocalHeightAndBoundaryEstimates

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.CoordinateHeightReduction
open NumberField Height Module MvPolynomial StatementData ArithmeticCore.V ArithmeticCore.V.Vojta

open Classical in
theorem specialised_log_jacobian_estimate {G : ℕ → ℕ} (hL : Size2.BoxEstimates G) (hG : Good G) (S : ProductCompatibility) (g : ℕ) (θ : S.k)
    (hS : S.DataAndLawsOfSize g θ) (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (C : Type) [Field C] [CharZero C]
    [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C] (N p : ℕ) (n : Fin N → ℕ)
    (o : Fin N → Fin (S.r + 1)) (y : Fin N × Fin (S.r + 1) → C) (lam : Fin p × Fin S.ω.g → S.E)
    (w : Derivation S.E C C → Fin p → C) (hLamLowerBound : ∀ i, Exceptional2 g fun _ : Unit => lam i)
    (hy : ∀ j, 0 < n j ∧ n j ≤ g ∧ S.ω.InChart2 (o j) (fun l => y (j, l)) ∧ ∀ (D : Derivation S.E C C) i,
      ∑ b, lam (i, b) • S.ω.value2 b (o j) (fun l => y (j, l)) D = n j • w D i) (m : ℕ) (hgm : g ≤ m)
    (hcard : Fintype.card (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) + 2 ≤ m)
    (T₀ : Finset (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))))
    (hind : AlgebraicIndependent ℚ fun t : T₀ => coordinateGenerators θ lam y t)
    (hAtomCount2 : ∀ i, AlgOfSize2 m (fun t : T₀ => coordinateGenerators θ lam y t) (coordinateGenerators θ lam y i))
    (shiftDerivation : Basis (Fin T₀.card) (gen (coordinateGenerators θ lam y)) (Derivation ℚ (gen (coordinateGenerators θ lam y)) (gen (coordinateGenerators θ lam y))))
    (hDual : ExplicitBoundsAndTwoVarietyInputs.IsAdmissiblePair2 (pairOfGenerators (coordinateGenerators θ lam y) shiftDerivation) (pairCoordIndex T₀)) (j₀ : Fin N) {e : ℕ}
    (J : Fin e → Fin T₀.card → Fin p) :
    ∃ (B : Finset (Fin T₀.card → gen (coordinateGenerators θ lam y))) (𝒢 : Finset (gen (coordinateGenerators θ lam y))),
      B.card ≤ G^[20] m ∧
      (∀ β ∈ B, (∀ i, QuotOfSize2 2 (pairOfGenerators (coordinateGenerators θ lam y) shiftDerivation).x (β i)) ∧
        (pairOfGenerators (coordinateGenerators θ lam y) shiftDerivation).logJacobian2 β ≠ 0) ∧
      Field.IsAdmissible8 (G^[20] m) ((pairOfGenerators (coordinateGenerators θ lam y) shiftDerivation).x ∘ pairCoordIndex T₀) 𝒢 ∧
      ∀ (F : Type) [Field F] [NumberField F] (z : RationalPoint2 (gen (coordinateGenerators θ lam y)) F), (∀ t ∈ 𝒢, t ∈ z.A) →
        (∀ b, (pairOfGenerators (coordinateGenerators θ lam y) shiftDerivation).x b ∈ z.A) →
        (∃ s, z.val (selectedRowDet S θ lam y hθ n o j₀ shiftDerivation (J s)) ≠ 0) → ∀ T : Finset (FinitePlace F),
        (∀ v ∉ T, ∃ j, IntegralAtFinitePlace S.ω.Λ v fun l => z.val (trivialAbelianVariety S θ lam y j l)) →
        ∃ (a : InfinitePlace F → B) (b : FinitePlace F → B),
          logHeight (fun s => z.val (selectedRowDet S θ lam y hθ n o j₀ shiftDerivation (J s))) ≤
            placeLogSum (fun β : B => z.val ((pairOfGenerators (coordinateGenerators θ lam y) shiftDerivation).logJacobian2 (β : Fin T₀.card → gen (coordinateGenerators θ lam y))))
              (fun β i => z.val ((β : Fin T₀.card → gen (coordinateGenerators θ lam y)) i)) a b +
            ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) + G^[20] (m + finrank ℚ F) := by
  obtain ⟨_, hD, -⟩ := id hS
  have hr : S.r + 1 ≤ g := hD.2.2.2.1
  have hGenusLe : S.ω.g ≤ g := hD.2.2.2.2.2.1
  obtain ⟨hBCard, hAbsAux, hFewOpt⟩ := exists_dual_basis_and_few_coordinates hL hG S g θ hS hθ C N p n o y lam hLamLowerBound
    (fun j => ⟨(hy j).1, (hy j).2.1, (hy j).2.2.1⟩) m hgm hcard T₀ hind hAtomCount2 shiftDerivation hDual
  refine ⟨frames S θ lam y shiftDerivation, specialisationGenerators S θ lam y hθ n shiftDerivation, hBCard,
    fun β hβ => ⟨hAbsAux β hβ, (Finset.mem_filter.1 hβ).2⟩, hFewOpt, ?_⟩
  intro F _ _ z hAnalyticAux hxA ⟨s₀, hs₀⟩ T hT
  have hx : ∀ b, pairCoords (coordinateGenerators θ lam y) b ∈ z.A := hxA
  have hy' : ∀ j, 0 < n j ∧ S.ω.InChart2 (o j) (fun l => y (j, l)) ∧ ∀ (D : Derivation S.E C C) i,
      ∑ b, lam (i, b) • S.ω.value2 b (o j) (fun l => y (j, l)) D = n j • w D i :=
    fun j => ⟨(hy j).1, (hy j).2.2.1, (hy j).2.2.2⟩
  have hThetaMem : thetaInGen S θ lam y hθ ∈ z.A := hAnalyticAux _ (by simp [specialisationGenerators])
  have hzEq : z.val (trivialAbelianVariety S θ lam y j₀ (o j₀)) = 1 := by
    rw [show trivialAbelianVariety S θ lam y j₀ (o j₀) = 1 from Subtype.ext (hy j₀).2.2.1.2.1, val_one2]
  set degree5 : Fin e → F := fun s => z.val (selectedRowDet S θ lam y hθ n o j₀ shiftDerivation (J s))
  set PB : (F → ℝ) → ℝ := fun f => weightProduct f g (specialisedParameters S θ lam y hθ z)
  have hBControl : ∀ f, 0 ≤ PB f := fun f => Finset.prod_nonneg fun q _ =>
    pow_nonneg ((zero_le_one).trans (le_max_left _ _)) _
  have hCoord2 : ∀ (j : Fin N) (b : Fin (S.r + 1)) (τ : Fin T₀.card → Fin (S.r + 1)) (ε : Fin (S.r + 1) → Fin 2) i,
      shiftedChartRatio2 S θ lam y j b (τ i) (ε (τ i)) ∈ shiftedChartRatios S θ lam y := fun j b τ ε i =>
    Finset.mem_image.2 ⟨(j, b, τ i, ε (τ i)), Finset.mem_univ _, rfl⟩
  have hframe : ∀ (j : Fin N) (b : Fin (S.r + 1)) (τ : Fin T₀.card → Fin (S.r + 1)) (ε : Fin (S.r + 1) → Fin 2),
      z.val (frameLogJacobian3 S θ lam y shiftDerivation fun i => shiftedChartRatio2 S θ lam y j b (τ i) (ε (τ i))) ≠ 0 →
      (fun i => shiftedChartRatio2 S θ lam y j b (τ i) (ε (τ i))) ∈ frames S θ lam y shiftDerivation := fun j b τ ε h =>
    (mem_frames_and_log_jacobian_mem S θ lam y hθ n shiftDerivation _ (hCoord2 j b τ ε)
      fun h0 => h (by rw [h0, val_zero2])).1
  have hRightFactorNeZero : ∀ (f : F → ℝ) (K L : ℝ), f (degree5 s₀) ≤ K * L → 0 < f (degree5 s₀) → L ≠ 0 := by
    intro f K L h1 h2 h3
    rw [h3, mul_zero] at h1
    linarith
  set branchChoice : Fin (S.r + 1) → Fin (S.r + 1) → Fin 2 := fun b l =>
    if l ∉ S.ω.Λ b ∧ z.val (trivialAbelianVariety S θ lam y j₀ l) = 0 then 1 else 0 with hEpsLower
  have hChoiceZeroOnLambda : ∀ b, ∀ l ∈ S.ω.Λ b, branchChoice b l = 0 := fun b l hl => by simp [hEpsLower, hl]
  have hBranchAll : ∀ b, z.val (trivialAbelianVariety S θ lam y j₀ b) ≠ 0 → ∀ l,
      z.val (shiftedChartRatio2 S θ lam y j₀ b l (branchChoice b l)) ≠ 0 := by
    intro b hb l
    rw [val_shifted_chart_ratio2 S θ lam y hθ n shiftDerivation z hAnalyticAux hx j₀ b l _ hb]
    by_cases hl : l ∈ S.ω.Λ b
    · rw [hChoiceZeroOnLambda b l hl]
      simpa using div_ne_zero (val_ne_zero_of_mem_log_indices S θ lam y g hS hθ o (fun j => (hy j).2.2.1) z hThetaMem
        hx j₀ b hb l hl) hb
    · by_cases h0 : z.val (trivialAbelianVariety S θ lam y j₀ l) = 0
      · simp [hEpsLower, hl, h0]
      · simpa [hEpsLower, hl, h0] using div_ne_zero h0 hb
  have hBranchOutside : ∀ b, z.val (trivialAbelianVariety S θ lam y j₀ b) ≠ 0 → ∀ l ∉ S.ω.Λ b,
      z.val (shiftedChartRatio2 S θ lam y j₀ b l (branchChoice b l)) ≠ 0 := fun b hb l _ => hBranchAll b hb l
  have hmax : ∀ f : F → ℝ, f 1 = 1 → f 0 = 0 →
      ∃ b, z.val (trivialAbelianVariety S θ lam y j₀ b) ≠ 0 ∧
        ∀ l, f (z.val (trivialAbelianVariety S θ lam y j₀ l)) ≤ f (z.val (trivialAbelianVariety S θ lam y j₀ b)) := by
    intro f h1 hZeroAux
    obtain ⟨b, -, hbmax⟩ := Finset.exists_max_image Finset.univ
      (fun b => f (z.val (trivialAbelianVariety S θ lam y j₀ b))) Finset.univ_nonempty
    refine ⟨b, fun h0 => ?_, fun l => hbmax l (Finset.mem_univ _)⟩
    have := hbmax (o j₀) (Finset.mem_univ _)
    rw [hzEq, h1, h0, hZeroAux] at this
    linarith
  set A : ℕ := ((S.r + 1) * 2 * (S.ω.g + 1) * 2 ^ g) ^ T₀.card with hADef
  have hinf : ∀ v : InfinitePlace F, ∃ β ∈ frames S θ lam y shiftDerivation, ∀ s,
      v (degree5 s) ≤ ((A : ℝ) * PB (fun x => v x) ^ T₀.card) * v (z.val (frameLogJacobian3 S θ lam y shiftDerivation β)) := by
    intro v
    obtain ⟨b, hb, hbmax⟩ := hmax (fun x => v x) (map_one v) (map_zero v)
    have hvb : 0 < v (z.val (trivialAbelianVariety S θ lam y j₀ b)) := (InfinitePlace.pos_iff (w := v)).2 hb
    have hwAux7 : ∀ l, v (z.val (trivialAbelianVariety S θ lam y j₀ l) / z.val (trivialAbelianVariety S θ lam y j₀ b)) ≤ 1 := fun l => by
      rw [map_div₀, div_le_one hvb]; exact hbmax l
    have hcc := fun i l => infinite_place_val_chart_coeff_le S θ lam y g hS hθ n shiftDerivation z hAnalyticAux hx j₀ b hb v hwAux7 i l
    have hg2 : ∀ l, v (if l ∈ S.ω.Λ b then 1 else z.val (shiftedChartRatio2 S θ lam y j₀ b l (branchChoice b l))) ≤ 2 := by
      intro l
      split_ifs
      · rw [map_one]; norm_num
      · rw [val_shifted_chart_ratio2 S θ lam y hθ n shiftDerivation z hAnalyticAux hx j₀ b l _ hb]
        refine (AbsoluteValue.add_le v.1 _ _).trans ?_
        show v _ + v _ ≤ 2
        rw [InfinitePlace.map_natCast]
        have : ((branchChoice b l : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.1 (branchChoice b l).isLt
        linarith [hwAux7 l]
    have hB0 : 0 ≤ (S.ω.g : ℝ) * 2 ^ g * PB (fun x => v x) * 2 := by
      have := hBControl (fun x => v x); positivity
    have ha : ∀ (s : Fin e) (τ : Fin T₀.card → Fin (S.r + 1)), v ((n j₀ : F)⁻¹ ^ T₀.card *
        ∏ i, z.val (chartCoeff S θ lam y hθ j₀ b (J s i) (τ i)) *
          (if τ i ∈ S.ω.Λ b then 1 else z.val (shiftedChartRatio2 S θ lam y j₀ b (τ i) (branchChoice b (τ i))))) ≤
        ((S.ω.g : ℝ) * 2 ^ g * PB (fun x => v x) * 2) ^ T₀.card := by
      intro s τ
      rw [map_mul, map_pow, map_inv₀, InfinitePlace.map_natCast, map_prod]
      have hn1 : ((n j₀ : ℝ))⁻¹ ^ T₀.card ≤ 1 :=
        pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by exact_mod_cast (hy j₀).1))
      have hProdBound : ∏ i, v (z.val (chartCoeff S θ lam y hθ j₀ b (J s i) (τ i)) *
          (if τ i ∈ S.ω.Λ b then 1 else z.val (shiftedChartRatio2 S θ lam y j₀ b (τ i) (branchChoice b (τ i))))) ≤
          ((S.ω.g : ℝ) * 2 ^ g * PB (fun x => v x) * 2) ^ T₀.card := by
        rw [← Fin.prod_const]
        refine Finset.prod_le_prod₀ (fun i _ => apply_nonneg _ _) fun i _ => ?_
        rw [map_mul]
        exact mul_le_mul (hcc _ _) (hg2 _) (apply_nonneg _ _) (by have := hBControl (fun x => v x); positivity)
      calc ((n j₀ : ℝ))⁻¹ ^ T₀.card * _ ≤ 1 * _ :=
            mul_le_mul hn1 hProdBound (Finset.prod_nonneg fun i _ => apply_nonneg _ _) zero_le_one
        _ = _ := one_mul _
    have hloc : ∀ s, degree5 s = ∑ τ : Fin T₀.card → Fin (S.r + 1), ((n j₀ : F)⁻¹ ^ T₀.card *
        ∏ i, z.val (chartCoeff S θ lam y hθ j₀ b (J s i) (τ i)) *
          (if τ i ∈ S.ω.Λ b then 1 else z.val (shiftedChartRatio2 S θ lam y j₀ b (τ i) (branchChoice b (τ i))))) *
        z.val (frameLogJacobian3 S θ lam y shiftDerivation fun i => shiftedChartRatio2 S θ lam y j₀ b (τ i) (branchChoice b (τ i))) := fun s => by
      have h0 := val_shifted_determinant_expansion S θ lam y hθ n o w hy' j₀ shiftDerivation (J s) z
      have h1 := h0 hAnalyticAux j₀ b hb
      have h2 := h1 (branchChoice b) (hChoiceZeroOnLambda b)
      have h := h2 (hBranchOutside b hb)
      convert h using 4
    obtain ⟨τ, hτ⟩ := SimultaneousNonintegrality.exists_infinite_place_dominating_term (S := Fin e)
      (Θ := Fin T₀.card → Fin (S.r + 1)) v degree5
      (fun s τ => (n j₀ : F)⁻¹ ^ T₀.card *
        ∏ i, z.val (chartCoeff S θ lam y hθ j₀ b (J s i) (τ i)) *
          (if τ i ∈ S.ω.Λ b then 1 else z.val (shiftedChartRatio2 S θ lam y j₀ b (τ i) (branchChoice b (τ i)))))
      (fun τ => z.val (frameLogJacobian3 S θ lam y shiftDerivation fun i => shiftedChartRatio2 S θ lam y j₀ b (τ i) (branchChoice b (τ i))))
      (((S.ω.g : ℝ) * 2 ^ g * PB (fun x => v x) * 2) ^ T₀.card) ha hloc
    have hK : (Fintype.card (Fin T₀.card → Fin (S.r + 1)) : ℝ) *
        ((S.ω.g : ℝ) * 2 ^ g * PB (fun x => v x) * 2) ^ T₀.card ≤ (A : ℝ) * PB (fun x => v x) ^ T₀.card := by
      have := hBControl (fun x => v x)
      simp only [hADef, Fintype.card_fun, Fintype.card_fin]
      push_cast
      rw [← mul_pow, ← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ _
      nlinarith [mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ ((S.r : ℝ) + 1) * 2)
        (by positivity : (0 : ℝ) ≤ 2 ^ g)) this]
    refine ⟨_, hframe j₀ b τ (branchChoice b) fun h0 => ?_, fun s => (hτ s).trans
      (mul_le_mul_of_nonneg_right hK (apply_nonneg _ _))⟩
    have h1 := hτ s₀
    rw [h0, map_zero, mul_zero] at h1
    exact absurd ((InfinitePlace.pos_iff (w := v)).2 hs₀) (not_lt.2 h1)
  have hEstimate20 : ∀ (ν : FinitePlace F) (k : ℕ), ν (k : F) ≤ 1 := fun ν k =>
    SimultaneousNonintegrality.finite_place_le_one_of_is_integral5 ν
      (by simpa using isIntegral_algebraMap (R := ℤ) (A := F) (x := (k : ℤ)))
  set PrimeFieldClosure : FinitePlace F → ℝ := fun ν => ((∏ j, (ν (n j : F))⁻¹) * PB (fun x => ν x)) ^ T₀.card
  have hNatInv : ∀ (ν : FinitePlace F) j, 1 ≤ (ν (n j : F))⁻¹ := fun ν j => by
    have hpos : 0 < ν (n j : F) := (FinitePlace.pos_iff (w := ν)).2 (Nat.cast_ne_zero.2 (hy j).1.ne')
    exact (one_le_inv₀ hpos).2 (hEstimate20 ν _)
  have hnle : ∀ (ν : FinitePlace F) j, (ν (n j : F))⁻¹ ≤ ∏ j', (ν (n j' : F))⁻¹ := by
    intro ν j
    calc (ν (n j : F))⁻¹ = ∏ j', if j' = j then (ν (n j' : F))⁻¹ else 1 := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun j' _ => by split_ifs <;> positivity) fun j' _ => by
          split_ifs with h
          · exact le_rfl
          · exact hNatInv ν j'
  have hResidueNonneg : ∀ ν, 0 ≤ PrimeFieldClosure ν := fun ν => pow_nonneg (mul_nonneg (Finset.prod_nonneg fun j _ =>
    inv_nonneg.2 (apply_nonneg _ _)) (hBControl _)) _
  have hgen : ∀ (ν : FinitePlace F) (j : Fin N) (b : Fin (S.r + 1)), z.val (trivialAbelianVariety S θ lam y j b) ≠ 0 →
      (∀ l, ν (z.val (trivialAbelianVariety S θ lam y j l) / z.val (trivialAbelianVariety S θ lam y j b)) ≤ 1) →
      ∀ ε : Fin (S.r + 1) → Fin 2, (∀ l ∈ S.ω.Λ b, ε l = 0) →
      (∀ l, z.val (shiftedChartRatio2 S θ lam y j b l (ε l)) ≠ 0) →
      ∃ τ : Fin T₀.card → Fin (S.r + 1), (fun i => shiftedChartRatio2 S θ lam y j b (τ i) (ε (τ i))) ∈ frames S θ lam y shiftDerivation ∧
        ∀ s, ν (degree5 s) ≤ PrimeFieldClosure ν *
          ν (z.val (frameLogJacobian3 S θ lam y shiftDerivation fun i => shiftedChartRatio2 S θ lam y j b (τ i) (ε (τ i)))) := by
    intro ν j b hb hwAux7 ε hε0 hUnitVal
    have hloc : ∀ s, degree5 s = ∑ τ : Fin T₀.card → Fin (S.r + 1), ((n j : F)⁻¹ ^ T₀.card *
        ∏ i, z.val (chartCoeff S θ lam y hθ j b (J s i) (τ i)) *
          (if τ i ∈ S.ω.Λ b then 1 else z.val (shiftedChartRatio2 S θ lam y j b (τ i) (ε (τ i))))) *
        z.val (frameLogJacobian3 S θ lam y shiftDerivation fun i => shiftedChartRatio2 S θ lam y j b (τ i) (ε (τ i))) := fun s => by
      have h0 := val_shifted_determinant_expansion S θ lam y hθ n o w hy' j₀ shiftDerivation (J s) z
      have h := h0 hAnalyticAux j b hb ε hε0 (fun l _ => hUnitVal l)
      convert h using 4
    have hLamBound2 : ∀ l, ν (if l ∈ S.ω.Λ b then 1 else z.val (shiftedChartRatio2 S θ lam y j b l (ε l))) ≤ 1 := by
      intro l
      split_ifs
      · rw [map_one]
      · rw [val_shifted_chart_ratio2 S θ lam y hθ n shiftDerivation z hAnalyticAux hx j b l _ hb]
        exact (FinitePlace.add_le ν _ _).trans (max_le (hwAux7 l) (hEstimate20 ν _))
    have ha : ∀ (s : Fin e) (τ : Fin T₀.card → Fin (S.r + 1)), ν ((n j : F)⁻¹ ^ T₀.card *
        ∏ i, z.val (chartCoeff S θ lam y hθ j b (J s i) (τ i)) *
          (if τ i ∈ S.ω.Λ b then 1 else z.val (shiftedChartRatio2 S θ lam y j b (τ i) (ε (τ i))))) ≤ PrimeFieldClosure ν := by
      intro s τ
      rw [map_mul, map_pow, map_inv₀, map_prod]
      show _ ≤ ((∏ j, (ν (n j : F))⁻¹) * PB (fun x => ν x)) ^ T₀.card
      rw [mul_pow]
      refine mul_le_mul (pow_le_pow_left₀ (inv_nonneg.2 (apply_nonneg _ _)) (hnle ν j) _) ?_
        (Finset.prod_nonneg fun i _ => apply_nonneg _ _)
        (pow_nonneg (Finset.prod_nonneg fun j _ => inv_nonneg.2 (apply_nonneg _ _)) _)
      rw [← Fin.prod_const]
      refine Finset.prod_le_prod₀ (fun i _ => apply_nonneg _ _) fun i _ => ?_
      rw [map_mul]
      calc _ ≤ PB (fun x => ν x) * 1 :=
            mul_le_mul (finite_place_val_chart_coeff_le S θ lam y g hS hθ n shiftDerivation z hAnalyticAux hx j b hb ν hwAux7 _ _) (hLamBound2 _)
              (apply_nonneg _ _) (hBControl _)
        _ = _ := mul_one _
    obtain ⟨τ, hτ⟩ := exists_uniform_finite_place_bound (ι := Fin e)
      (Θ := Fin T₀.card → Fin (S.r + 1)) ν degree5
      (fun s τ => (n j : F)⁻¹ ^ T₀.card *
        ∏ i, z.val (chartCoeff S θ lam y hθ j b (J s i) (τ i)) *
          (if τ i ∈ S.ω.Λ b then 1 else z.val (shiftedChartRatio2 S θ lam y j b (τ i) (ε (τ i)))))
      (fun τ => z.val (frameLogJacobian3 S θ lam y shiftDerivation fun i => shiftedChartRatio2 S θ lam y j b (τ i) (ε (τ i))))
      (PrimeFieldClosure ν) (hResidueNonneg ν) ha hloc
    refine ⟨τ, hframe j b τ ε fun h0 => ?_, hτ⟩
    have h1 := hτ s₀
    rw [h0, map_zero, mul_zero] at h1
    exact absurd ((FinitePlace.pos_iff (w := ν)).2 hs₀) (not_lt.2 h1)
  have hfin : ∀ ν : FinitePlace F, ∃ β ∈ frames S θ lam y shiftDerivation,
      (∀ s, ν (degree5 s) ≤ PrimeFieldClosure ν * ν (z.val (frameLogJacobian3 S θ lam y shiftDerivation β))) ∧ (∀ i, z.val (β i) ≠ 0) ∧
        (ν ∉ T → ∀ i, ν (z.val (β i)) = 1) := by
    intro ν
    by_cases hNuEq6 : ν ∈ T
    · obtain ⟨b, hb, hbmax⟩ := hmax (fun x => ν x) (map_one ν) (map_zero ν)
      have hNu2 : 0 < ν (z.val (trivialAbelianVariety S θ lam y j₀ b)) := (FinitePlace.pos_iff (w := ν)).2 hb
      have hwAux7 : ∀ l, ν (z.val (trivialAbelianVariety S θ lam y j₀ l) / z.val (trivialAbelianVariety S θ lam y j₀ b)) ≤ 1 := fun l => by
        rw [map_div₀, div_le_one hNu2]; exact hbmax l
      obtain ⟨τ, hTau3, hτ⟩ := hgen ν j₀ b hb hwAux7 (branchChoice b) (hChoiceZeroOnLambda b) (hBranchAll b hb)
      exact ⟨_, hTau3, hτ, fun i => hBranchAll b hb _, fun h => absurd hNuEq6 h⟩
    · obtain ⟨j, b, hΛ, hb, hOrderBound2⟩ := hT ν hNuEq6
      have hNu2 : 0 < ν (z.val (trivialAbelianVariety S θ lam y j b)) := (FinitePlace.pos_iff (w := ν)).2 hb
      have hwAux7 : ∀ l, ν (z.val (trivialAbelianVariety S θ lam y j l) / z.val (trivialAbelianVariety S θ lam y j b)) ≤ 1 := fun l => by
        rw [map_div₀, div_le_one hNu2]; exact hOrderBound2 l
      set ε : Fin (S.r + 1) → Fin 2 := fun l =>
        if ν (z.val (trivialAbelianVariety S θ lam y j l) / z.val (trivialAbelianVariety S θ lam y j b)) = 1 then 0 else 1
      have hunit : ∀ l, ν (z.val (trivialAbelianVariety S θ lam y j l) / z.val (trivialAbelianVariety S θ lam y j b) + ((ε l : ℕ) : F)) = 1 := by
        intro l
        by_cases h : ν (z.val (trivialAbelianVariety S θ lam y j l) / z.val (trivialAbelianVariety S θ lam y j b)) = 1
        · have h0 : ε l = 0 := if_pos h
          rw [h0, Fin.val_zero, Nat.cast_zero, add_zero]
          exact h
        · have hlt := lt_of_le_of_ne (hwAux7 l) h
          have h0 : ε l = 1 := if_neg h
          rw [h0, Fin.val_one, Nat.cast_one]
          have h1 := FinitePlace.add_le ν (z.val (trivialAbelianVariety S θ lam y j l) / z.val (trivialAbelianVariety S θ lam y j b)) 1
          have h2 := FinitePlace.add_le ν (z.val (trivialAbelianVariety S θ lam y j l) / z.val (trivialAbelianVariety S θ lam y j b) + 1)
            (-(z.val (trivialAbelianVariety S θ lam y j l) / z.val (trivialAbelianVariety S θ lam y j b)))
          rw [map_one] at h1
          rw [show z.val (trivialAbelianVariety S θ lam y j l) / z.val (trivialAbelianVariety S θ lam y j b) + 1 +
            -(z.val (trivialAbelianVariety S θ lam y j l) / z.val (trivialAbelianVariety S θ lam y j b)) = 1 by ring, map_one,
            map_neg_eq_map] at h2
          exact le_antisymm (h1.trans (max_le hlt.le le_rfl))
            (not_lt.1 fun hc => absurd h2 (not_le.2 (max_lt hc hlt)))
      have hUnitVal : ∀ l, z.val (shiftedChartRatio2 S θ lam y j b l (ε l)) ≠ 0 := fun l h0 => by
        have h1 := hunit l
        rw [← val_shifted_chart_ratio2 S θ lam y hθ n shiftDerivation z hAnalyticAux hx j b l _ hb, h0, map_zero] at h1
        exact zero_ne_one h1
      obtain ⟨τ, hTau3, hτ⟩ := hgen ν j b hb hwAux7 ε (fun l hl => by rw [hΛ] at hl; simp at hl) hUnitVal
      refine ⟨_, hTau3, hτ, fun i => hUnitVal _, fun _ i => ?_⟩
      show ν (z.val (shiftedChartRatio2 S θ lam y j b (τ i) (ε (τ i)))) = 1
      rw [val_shifted_chart_ratio2 S θ lam y hθ n shiftDerivation z hAnalyticAux hx j b _ _ hb]
      exact hunit _
  choose basis4 hBeta3 hInfBound3 using hinf
  choose basis3 hBetaBound hFinBound3 hNonzero hunit using hfin
  refine ⟨fun v => ⟨basis4 v, hBeta3 v⟩, fun ν => ⟨basis3 ν, hBetaBound ν⟩, ?_⟩
  have hCardCast := hcard
  simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at hCardCast
  have hHalfBound : 2 ≤ m := by omega
  have hκ : Fintype.card (Option (Fin p × Fin S.ω.g)) ≤ m := by
    simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]; omega
  have hd : T₀.card ≤ m := (Finset.card_le_univ T₀).trans (by rw [Fintype.card_option, Fintype.card_sum,
    Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]; omega)
  have hN : N ≤ m := (Nat.le_mul_of_pos_right N (by omega : 0 < S.r + 1)).trans (by omega)
  have hA : 1 ≤ A ∧ A ≤ (2 ^ (m + 2) * m ^ 2) ^ m := by
    have hbase : (S.r + 1) * 2 * (S.ω.g + 1) * 2 ^ g ≤ 2 ^ (m + 2) * m ^ 2 := by
      have h1 : S.r + 1 ≤ m := hr.trans hgm
      have h2 : S.ω.g + 1 ≤ 2 * m := by omega
      have h3 : 2 ^ g ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hgm
      calc (S.r + 1) * 2 * (S.ω.g + 1) * 2 ^ g ≤ m * 2 * (2 * m) * 2 ^ m := by gcongr
        _ = 2 ^ (m + 2) * m ^ 2 := by ring
    have hm0 : 0 < m := by omega
    exact ⟨Nat.one_le_iff_ne_zero.2 (pow_ne_zero _ (by positivity)),
      (Nat.pow_le_pow_left hbase _).trans (Nat.pow_le_pow_right (by positivity) hd)⟩
  have hLogDerivEq3 : ∀ ia, lambdaInGen S θ lam y ia ∈ z.A := fun ia => hAnalyticAux _ (by simp [specialisationGenerators])
  obtain ⟨hFirstFactorGeOne, hSecondFactorGeOne, hSupportFinite3, hbound⟩ := factor_log_sum_le hL hG (specialisedParameters S θ lam y hθ z) g m T₀.card N A n
    (exists_bounded_relation_parameter S θ lam y g hS hθ hLamLowerBound z hThetaMem hLogDerivEq3) hHalfBound hκ hgm hd hN
    (fun j => ⟨(hy j).1, (hy j).2.1.trans hgm⟩) hA
  have hPIn := LocalHeightEstimates.log_height_le_of_local_estimates degree5 s₀ hs₀
    (fun β : frames S θ lam y shiftDerivation =>
      z.val ((pairOfGenerators (coordinateGenerators θ lam y) shiftDerivation).logJacobian2 (β : Fin T₀.card → gen (coordinateGenerators θ lam y))))
    (fun β i => z.val ((β : Fin T₀.card → gen (coordinateGenerators θ lam y)) i))
    (fun v => ⟨basis4 v, hBeta3 v⟩) (fun ν => ⟨basis3 ν, hBetaBound ν⟩)
    (fun v h0 => absurd ((InfinitePlace.pos_iff (w := v)).2 hs₀)
      (not_lt.2 (by have h1 := hInfBound3 v s₀; rw [show z.val (frameLogJacobian3 S θ lam y shiftDerivation (basis4 v)) = 0 from h0,
        map_zero, mul_zero] at h1; exact h1)))
    (fun ν h0 => absurd ((FinitePlace.pos_iff (w := ν)).2 hs₀)
      (not_lt.2 (by have h1 := hFinBound3 ν s₀; rw [show z.val (frameLogJacobian3 S θ lam y shiftDerivation (basis3 ν)) = 0 from h0,
        map_zero, mul_zero] at h1; exact h1)))
    (fun ν t => hNonzero ν t)
    (fun v => (A : ℝ) * PB (fun x => v x) ^ T₀.card) hFirstFactorGeOne hInfBound3 PrimeFieldClosure hSecondFactorGeOne hSupportFinite3 hFinBound3
  have hbound' : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log ((A : ℝ) * PB (fun x => v x) ^ T₀.card) +
      ∑ᶠ ν : FinitePlace F, Real.log (PrimeFieldClosure ν) ≤ G^[20] (m + finrank ℚ F) := hbound
  have step : ∀ {a b c d u t : ℝ}, b + c ≤ t → d ≤ u → a + b + c + d ≤ a + u + t := by
    intros; linarith
  refine le_trans hPIn (step hbound' ?_)
  rw [finsum_eq_sum_of_support_subset _ (s := T) ?_]
  · refine Finset.sum_le_sum fun ν _ => ?_
    split_ifs
    · exact le_rfl
    · exact Real.log_natCast_nonneg _
  · intro ν hν
    by_contra hNuEq6
    exact hν (if_neg (by push_neg; exact hunit ν hNuEq6))

end ArithmeticResults.LogCotangent2.CoordinateHeightReduction
