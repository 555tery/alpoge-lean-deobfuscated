/- Reading edition
Combines auxiliary models, Witt polynomial bounds, height estimates, and place sums to
derive the valuation model criterion from the algebraic point criterion.
-/

module
public import P.Arithmetic.V.ValuationModelReductionStatements

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.UniformSelection.Approximation3
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField ArithmeticCore.UniformSelection.Core

namespace ValuationModelProof

theorem mem_weight_at_most_of_le32 {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K] {ω : ι → ℝ} {γ γ' : ℝ}
    {Q : CoordPolynomial K dep} (hQ : Q ∈ weightAtMost p dep K ω γ) (h : γ ≤ γ') : Q ∈ weightAtMost p dep K ω γ' :=
  fun _ ha => le_trans (hQ ha) h

theorem rel_mono_antitone {σ : Type} {κ κ' m : ℕ} {J : ℝ} {t : σ → ℚ} (h : IsTranslationBound κ m J t) (hκ : κ ≤ κ') :
    IsTranslationBound κ' m J t := by
  obtain ⟨H, hH, ⟨hdeg, hSelection⟩, homogeneousEvaluation⟩ := h
  exact ⟨H, hH, ⟨hdeg.trans hκ, hSelection⟩, homogeneousEvaluation⟩

theorem eval_with_parameters_comp_rename {γ ι ι' S : Type} [CommRing S] (c : γ → ℤ) (e : ι → ι') (x : ι' → S) :
    (evalParameters c x).comp (rename (Sum.map id e) : MvPolynomial (γ ⊕ ι) ℤ →ₐ[ℤ] MvPolynomial (γ ⊕ ι') ℤ).toRingHom =
      evalParameters c (fun i => x (e i)) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [evalParameters]
  · rintro (g | i) <;> simp [evalParameters]

theorem eval_constraint_map_rename {γ ι ι' S : Type} [CommRing S] (c : γ → ℤ) (e : ι → ι') (x : ι' → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    evalConstraintExpr c x Θ (a.map (rename (Sum.map id e) : MvPolynomial (γ ⊕ ι) ℤ →ₐ[ℤ] MvPolynomial (γ ⊕ ι') ℤ).toRingHom) =
      evalConstraintExpr c (fun i => x (e i)) Θ a := by
  rw [evalConstraintExpr, Polynomial.eval₂_map, eval_with_parameters_comp_rename, evalConstraintExpr]

theorem map_eval_after_rename {γ ι ι' S : Type} [CommRing S] (c : γ → ℤ) (e : ι → ι') (x : ι' → S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    (a.map (rename (Sum.map id e) : MvPolynomial (γ ⊕ ι) ℤ →ₐ[ℤ] MvPolynomial (γ ⊕ ι') ℤ).toRingHom).map
      (evalParameters c x) = a.map (evalParameters c fun i => x (e i)) := by
  rw [Polynomial.map_map, eval_with_parameters_comp_rename]

theorem eval_constraint_zero {γ ι S : Type} [CommRing S] (c : γ → ℤ) (x : ι → S) (Θ : S) : evalConstraintExpr c x Θ 0 = 0 := by
  simp [evalConstraintExpr]

theorem eval_with_parameters_rat_cast {γ ι L : Type} [Field L] [CharZero L] (c : γ → ℤ) (t : ι → ℚ)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : evalParameters c (fun i => ((t i : ℚ) : L)) P = ((evalParameters c t P : ℚ) : L) := by
  have h : (Rat.castHom L).comp (evalParameters c t) = evalParameters c (fun i => ((t i : ℚ) : L)) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [evalParameters]
    · rintro (g | i) <;> simp [evalParameters]
  exact (RingHom.congr_fun h P).symm

theorem zpow_eq_nat_pow_div {L : Type} [Field L] {u : L} (hu : u ≠ 0) (z : ℤ) :
    u ^ z = u ^ z.toNat / u ^ (-z).toNat := by
  conv_lhs => rw [← Int.toNat_sub_toNat_neg z]
  rw [zpow_sub₀ hu, zpow_natCast, zpow_natCast]

theorem padic_val_nonneg_of_clear_denom {q : ℕ} [Fact q.Prime] {v z : ℤ} {x : ℚ} (hWitness : v ≠ 0)
    (hq : ¬ (q : ℤ) ∣ v) (hz : (z : ℚ) = v * x) : 0 ≤ padicValRat q x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hZNeZero : z ≠ 0 := by
    rintro rfl
    simp [hWitness, hx] at hz
  have hx' : x = z / v := by
    rw [hz]
    field_simp
  rw [hx', padicValRat.div (by exact_mod_cast hZNeZero) (by exact_mod_cast hWitness), padicValRat.of_int,
    padicValRat.of_int, padicValInt.eq_zero_of_not_dvd hq]
  simp

theorem sum_log_prime_divisors_le_height (hM : PrimeClassMultipliers) {v : ℤ} (hWitness : v ≠ 0) {Ps : Finset Nat.Primes}
    (hPs : ∀ q : Nat.Primes, q ∈ Ps ↔ ((q : ℕ) : ℤ) ∣ v) : ∑ q ∈ Ps, Real.log (q : ℕ) ≤ integerLogHeight v := by
  obtain ⟨Ps', -, hPrimesBound, hsum, -, -⟩ := hM Unit v (fun _ => ()) (fun _ => 0) hWitness (fun _ _ => Nat.zero_le _)
  have hP : Ps' = Ps := Finset.ext fun q => (hPrimesBound q).trans (hPs q).symm
  rw [← hP, ← hsum]
  refine Finset.sum_le_sum fun q hq => ?_
  haveI : Fact (q : ℕ).Prime := ⟨q.2⟩
  have h1 : 1 ≤ padicValInt q v :=
    one_le_padicValNat_of_dvd (Int.natAbs_ne_zero.mpr hWitness) (Int.natCast_dvd.mp ((hPrimesBound q).mp hq))
  have hLogQNonneg : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
  calc Real.log (q : ℕ) = 1 * Real.log (q : ℕ) := (one_mul _).symm
    _ ≤ (padicValInt q v : ℝ) * Real.log (q : ℕ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast h1) hLogQNonneg

theorem auxiliary_model_admissible {γ Φ B : Type} {s A l c W D₀ : ℕ} {𝓜 : ImportedModel γ s Φ B} {𝒜 : AuxiliaryModel γ Φ B s A}
    (h : IsAuxiliaryModel 𝓜 l c W D₀ 𝒜) {cp : γ → ℤ} (hH : 𝓜.IsGradeExposed cp) : 𝒜.IsGradeExposed cp := by
  obtain ⟨-, hW, hnone, hsome, homogeneousEvaluation⟩ := h
  intro S _ x Θ hD hWNeZero
  obtain ⟨hD', -⟩ := homogeneousEvaluation cp S x Θ
  have hdl := (hD'.mp hD).1
  rw [hW, eval_constraint_map_rename] at hWNeZero
  obtain ⟨hDerivative, hinv, -⟩ := hH S (fun i => x (.inl i)) Θ
    (fun f => ↑hdl.unit⁻¹ * evalConstraintExpr cp (fun i => x (.inl i)) Θ (𝓜.el f)) hdl hWNeZero
    (fun f => by rw [← mul_assoc, hdl.mul_val_inv, one_mul])
  refine ⟨?_, ?_⟩
  · rw [hW, Polynomial.derivative_map, eval_constraint_map_rename]
    exact hDerivative
  · rintro f (_ | i)
    · rw [(hnone f).1, (hnone f).2, eval_constraint_zero]
      simp [evalConstraintExpr]
    · rw [(hsome f i).1, (hsome f i).2, eval_constraint_map_rename, eval_constraint_map_rename]
      exact (hinv _).2

theorem auxiliary_model_eval_identities {γ Φ B : Type} {s A l c W D₀ : ℕ} {𝓜 : ImportedModel γ s Φ B} {𝒜 : AuxiliaryModel γ Φ B s A}
    (h : IsAuxiliaryModel 𝓜 l c W D₀ 𝒜) (cp : γ → ℤ) (t : Fin s → ℚ) (a : PrimeClassIndex B s A × Bool → ℚ)
    {L : Type} [Field L] [NumberField L] (ϑ : L) (hdl : evalParameters cp (fun i => ((t i : ℚ) : L)) 𝓜.dl ≠ 0)
    (ha : ∀ n, a n ≠ 0) (f : PrimeClassIndex B s A) :
    (∀ P : L → Prop, ((∀ y, P ((a (f, true) : L) * 𝓜.val cp t ϑ y)) ∧ P (a (f, true) : L) ∧
        P (a (f, false) : L) ∧ ∀ i, P ((a (f, false) : L) ^ (f.exponent17 i + f.firstErrorBound) * 𝓜.val cp t ϑ (𝓜.inv (𝓜.fr f.1 i))) ∧
          P (𝓜.val cp t ϑ (𝓜.fr f.1 i) * (a (f, false) : L) ^ (-f.exponent17 i))) →
      (∀ i, P (𝒜.normalizedY cp (Sum.elim t a) ϑ f i)) ∧ ∀ i, P (𝒜.normalizedTraceOrthogonalCenter cp (Sum.elim t a) ϑ f i)) ∧
    𝒜.normalizedBe cp (Sum.elim t a) ϑ f =
      𝓜.val cp t ϑ (𝓜.twistedBlock f.1) ^ l / ((a (f, true) : L) ^ D₀ * (a (f, false) : L) ^ f.scalingExponent l c W) ∧
    𝒜.evaluatedRoot cp (Sum.elim t a) ϑ f none = 0 ∧
    ∀ i, 𝒜.evaluatedRoot cp (Sum.elim t a) ϑ f (some i) = evalParameters cp (fun i => ((t i : ℚ) : L)) 𝓜.dl * 𝓜.val cp t ϑ (𝓜.fr f.1 i) := by
  obtain ⟨-, -, hnone, hsome, homogeneousEvaluation⟩ := h
  obtain ⟨hD, hf⟩ := homogeneousEvaluation cp L (MonicPolynomialData.point2 (Sum.elim t a) L) ϑ
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hf f
  have hu : ((a (f, false) : ℚ) : L) ≠ 0 := Rat.cast_ne_zero.mpr (ha _)
  have hϖ : ((a (f, true) : ℚ) : L) ≠ 0 := Rat.cast_ne_zero.mpr (ha _)
  have hD0 : evalParameters cp (MonicPolynomialData.point2 (Sum.elim t a) L) 𝒜.D ≠ 0 :=
    (hD.mpr ⟨isUnit_iff_ne_zero.mpr hdl, fun n => isUnit_iff_ne_zero.mpr (Rat.cast_ne_zero.mpr (ha n))⟩).ne_zero
  simp only [MonicPolynomialData.point2, Sum.elim_inl, Sum.elim_inr] at h1 h2 h3 h4 h5 h6 hD0
  have hxi : ∀ i, 𝒜.evaluatedRoot cp (Sum.elim t a) ϑ f (some i) = evalConstraintExpr cp (fun i => ((t i : ℚ) : L)) ϑ (𝓜.el (𝓜.fr f.1 i)) := by
    intro i
    rw [MonicPolynomialData.evaluatedRoot, (hsome f i).2, eval_constraint_map_rename]
    rfl
  have hy1 : ∀ y, 𝒜.normalizedY cp (Sum.elim t a) ϑ f (.inl y) = (a (f, true) : L) * 𝓜.val cp t ϑ y := by
    intro y
    simp only [MonicPolynomialData.normalizedY, MonicPolynomialData.point2, ImportedModel.val]
    rw [div_eq_iff hD0]
    field_simp
    linear_combination h1 y
  have hy2 : 𝒜.normalizedY cp (Sum.elim t a) ϑ f (.inr (.inl ())) = (a (f, true) : L) := by
    simp only [MonicPolynomialData.normalizedY, MonicPolynomialData.point2]
    rw [div_eq_iff hD0, h2]
    ring
  have hCubeBound3 : ∀ i, 𝒜.normalizedY cp (Sum.elim t a) ϑ f (.inr (.inr i)) =
      (a (f, false) : L) ^ (f.exponent17 i + f.firstErrorBound) * 𝓜.val cp t ϑ (𝓜.inv (𝓜.fr f.1 i)) := by
    intro i
    simp only [MonicPolynomialData.normalizedY, MonicPolynomialData.point2, ImportedModel.val]
    rw [zpow_eq_nat_pow_div hu, div_eq_iff hD0]
    field_simp
    linear_combination h3 i
  have hLt : 𝒜.normalizedTraceOrthogonalCenter cp (Sum.elim t a) ϑ f none = (a (f, false) : L) := by
    simp only [MonicPolynomialData.normalizedTraceOrthogonalCenter, MonicPolynomialData.evaluatedRoot, (hnone f).2, eval_constraint_zero, MonicPolynomialData.point2]
    rw [div_eq_iff hD0, h5]
    ring
  have hz2 : ∀ i, 𝒜.normalizedTraceOrthogonalCenter cp (Sum.elim t a) ϑ f (some i) =
      𝓜.val cp t ϑ (𝓜.fr f.1 i) * (a (f, false) : L) ^ (-f.exponent17 i) := by
    intro i
    rw [MonicPolynomialData.normalizedTraceOrthogonalCenter, hxi]
    simp only [MonicPolynomialData.point2, ImportedModel.val]
    rw [zpow_eq_nat_pow_div hu, neg_neg, div_eq_iff hD0]
    field_simp
    linear_combination h6 i (evalConstraintExpr cp (fun i => ((t i : ℚ) : L)) ϑ (𝓜.el (𝓜.fr f.1 i)))
  refine ⟨fun P hP => ⟨?_, ?_⟩, ?_, ?_, fun i => ?_⟩
  · rintro (y | ⟨⟩ | i)
    · rw [hy1]
      exact hP.1 y
    · rw [hy2]
      exact hP.2.1
    · rw [hCubeBound3]
      exact (hP.2.2.2 i).1
  · rintro (_ | i)
    · rw [hLt]
      exact hP.2.2.1
    · rw [hz2]
      exact (hP.2.2.2 i).2
  · simp only [MonicPolynomialData.normalizedBe, MonicPolynomialData.point2, ImportedModel.val]
    rw [div_pow, div_div, eq_div_iff (mul_ne_zero (pow_ne_zero _ hdl) (mul_ne_zero (pow_ne_zero _ hϖ)
      (pow_ne_zero _ hu))), div_mul_eq_mul_div, div_eq_iff hD0]
    linear_combination h4
  · simp only [MonicPolynomialData.evaluatedRoot, (hnone f).2, eval_constraint_zero]
  · rw [hxi, ImportedModel.val]
    field_simp

theorem div_le_scaled_value_sub_height_costs (J X eta4 : ℝ) (k k' l D₀ c s C₁ W A dg : ℕ) (hk : 0 < k)
    (hl : l = k * ((2 * D₀ + c + s + 3) * C₁ + 3)) (hk' : 1 ≤ k') (hJNonneg : 0 ≤ J)
    (hPowLe : (D₀ : ℝ) + W + A * dg ^ 2 ≤ J) (hE : (A : ℝ) * eta4 ≤ J) (hX : J / k ≤ X) :
    J / k' ≤ l * X - (2 * (D₀ : ℝ) + c + s + 3) * ((C₁ : ℝ) * J) - D₀ - W - A * (eta4 + (dg : ℝ) ^ 2) := by
  have hkReal : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hkNotMem : (k : ℝ) * (J / k) = J := by field_simp
  have hLogX2 : (l : ℝ) * (J / k) ≤ l * X := mul_le_mul_of_nonneg_left hX (Nat.cast_nonneg _)
  have hLamJ : (l : ℝ) * (J / k) = (2 * (D₀ : ℝ) + c + s + 3) * ((C₁ : ℝ) * J) + 3 * J := by
    calc (l : ℝ) * (J / k) = ((2 * (D₀ : ℝ) + c + s + 3) * C₁ + 3) * ((k : ℝ) * (J / k)) := by
          rw [hl]
          push_cast
          ring
      _ = _ := by
          rw [hkNotMem]
          ring
  have hJDivLe : J / k' ≤ J := div_le_self hJNonneg (by exact_mod_cast hk')
  have hA : (A : ℝ) * (eta4 + (dg : ℝ) ^ 2) = A * eta4 + A * dg ^ 2 := by ring
  linarith

end ValuationModelProof

open ValuationModelProof in
theorem valuation_model_reduction : ValuationModelReduction := by
  intro hAE hCF hSBasic hCReal hM exists_bound5
  intro γ Φ B _ _ _ s 𝓜 k hs hk
  obtain ⟨c, D₀, hc, hRatCase⟩ := hCF γ Φ B s 𝓜 hs
  obtain ⟨C₁, J₁, hApproximation11⟩ := hSBasic γ Φ B s 𝓜 k hk
  set l : ℕ := k * ((2 * D₀ + c + s + 3) * C₁ + 3) with hl
  set W : ℕ := 2 ^ l * s * (l + c) + c with hW
  set dg : ℕ := k + 1 + 𝓜.W.natDegree + ∑ f, (𝓜.mp f).natDegree with third_joint_of_generation_and_bounds
  obtain ⟨C, hCSpec15⟩ := exists_bound5 dg (2 ^ l + 1) (Nat.succ_pos _)
  set A : ℕ := W + C * (4 * W + 1) with hA
  set k' : ℕ := k + 2 * C₁ + 1 + 2 * 2 ^ l + A + D₀ + 4 * W with hk'
  have hWNeZero : 0 < W := Nat.lt_of_lt_of_le hc (Nat.le_add_left _ _)
  choose 𝒜 hInfEq2 h𝒜 using fun stage4 : PrimeClassIndex B s A => hAE γ Φ B s A l c W D₀ 𝓜 stage4
  have hDegreeBound6 : ∀ stage4, (𝒜 stage4).W.natDegree ≤ dg := by
    intro stage4
    obtain ⟨-, hWEq10, -, -, -⟩ := h𝒜 stage4
    rw [hWEq10]
    exact Polynomial.natDegree_map_le.trans (by omega)
  have hNatDegree6 : ∀ stage4 f i, ((𝒜 stage4).secondaryRate f i).natDegree ≤ dg := by
    intro stage4 f i
    obtain ⟨-, -, hnone, hsome, -⟩ := h𝒜 stage4
    rcases i with _ | i
    · rw [(hnone f).1, Polynomial.natDegree_X]
      omega
    · rw [(hsome f i).1]
      refine Polynomial.natDegree_map_le.trans ?_
      have := Finset.single_le_sum (f := fun g => (𝓜.mp g).natDegree) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ (𝓜.fr f.1 i))
      omega
  choose weights10 hKappaSpec3 using fun stage4 => hCSpec15 γ (Fin s) (PrimeClassIndex B s A × Bool) (Φ ⊕ Unit ⊕ Fin s) (Option (Fin s))
    (PrimeClassIndex B s A) (𝒜 stage4) (4 * W) k' (by omega) (hDegreeBound6 stage4) (hNatDegree6 stage4)
  refine ⟨∑ stage4, weights10 stage4, fun m => ?_⟩
  choose counts IsQuadraticBound hJQ using fun stage4 => hKappaSpec3 stage4 m
  refine ⟨J₁ + D₀ + W + A * dg ^ 2 + 1 + ∑ stage4, counts stage4, A + 1 + ∑ stage4, IsQuadraticBound stage4, ?_⟩
  intro J cp t E hIndexJ hQ htSpec7 ht hdl hsep hE hELeQ L _ _ _ ϑ w β τ βi hcard hBeta16 hTau11 hEvalW hw hAux5
  have hLogHeight2 : ∀ x : ℤ, 0 ≤ integerLogHeight x := fun x => Real.log_nonneg (le_max_left _ _)
  have hUpper6 : ∀ stage4, counts stage4 ≤ J₁ + D₀ + W + A * dg ^ 2 + 1 + ∑ stage4, counts stage4 := fun stage4 =>
    (Finset.single_le_sum (f := counts) (fun _ _ => Nat.zero_le _) (Finset.mem_univ stage4)).trans (Nat.le_add_left _ _)
  have hQBound3 : ∀ stage4, IsQuadraticBound stage4 ≤ A + 1 + ∑ stage4, IsQuadraticBound stage4 := fun stage4 =>
    (Finset.single_le_sum (f := IsQuadraticBound) (fun _ _ => Nat.zero_le _) (Finset.mem_univ stage4)).trans (Nat.le_add_left _ _)
  have hJ' : (D₀ : ℝ) + W + A * dg ^ 2 + J₁ + 1 ≤ J := by
    refine le_trans ?_ hIndexJ
    push_cast
    have : (0 : ℝ) ≤ ∑ stage4, (counts stage4 : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith
  have hpos : (0 : ℝ) ≤ D₀ + W + A * dg ^ 2 := by positivity
  have hJOneNonneg : (0 : ℝ) ≤ J₁ := Nat.cast_nonneg _
  have hJ1 : (1 : ℝ) ≤ J := by linarith
  have hJNonneg : (0 : ℝ) ≤ J := by linarith
  have hJ₁ : (J₁ : ℝ) ≤ J := by linarith
  have hPowLe : (D₀ : ℝ) + W + A * dg ^ 2 ≤ J := by linarith
  have hQLower : (1 : ℝ) ≤ ((A + 1 + ∑ stage4, IsQuadraticBound stage4 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ A + 1 + ∑ stage4, IsQuadraticBound stage4 by omega)
  have hRelation6 : (A : ℝ) ≤ ((A + 1 + ∑ stage4, IsQuadraticBound stage4 : ℕ) : ℝ) := by exact_mod_cast (show A ≤ A + 1 + ∑ stage4, IsQuadraticBound stage4 by omega)
  have hCpHeight : ∀ g, integerLogHeight (cp g) ≤ J := fun g =>
    le_trans (by simpa using mul_le_mul_of_nonneg_right hQLower (hLogHeight2 (cp g))) (hQ g)
  have hAE : (A : ℝ) * integerLogHeight E ≤ J := (mul_le_mul_of_nonneg_right hRelation6 (hLogHeight2 E)).trans hELeQ
  have hkk' : (k : ℝ) ≤ k' := by exact_mod_cast (show k ≤ k' by omega)
  have hCOneLe2 : (C₁ : ℝ) ≤ k' := by exact_mod_cast (show C₁ ≤ k' by omega)
  have hTwoCOneLe : 2 * (C₁ : ℝ) + 1 ≤ k' := by exact_mod_cast (show 2 * C₁ + 1 ≤ k' by omega)
  have hDenNeZero6 : evalParameters cp (fun i => ((t i : ℚ) : L)) 𝓜.dl ≠ 0 := by
    rw [eval_with_parameters_rat_cast]
    exact_mod_cast hdl
  obtain ⟨-, hinv, hRoot5, -, -⟩ := htSpec7 L (fun i => ((t i : ℚ) : L)) ϑ (𝓜.val cp t ϑ)
    (isUnit_iff_ne_zero.mpr hDenNeZero6) hEvalW (fun f => by rw [ImportedModel.val]; field_simp)
  have hValNeZero9 : ∀ y, 𝓜.val cp t ϑ y ≠ 0 := fun y => left_ne_zero_of_mul_eq_one (hinv y).1
  obtain ⟨v, hNz2, hVecMulZero, hIntegral19⟩ := hApproximation11 J cp t L ϑ hJ₁ hCpHeight htSpec7 ht hdl hEvalW
  obtain ⟨a, Ps, cls, stage4, ha, hPs, hRel, hfi, hineq⟩ := hCReal Φ B s A l c W D₀ (C * (4 * W + 1)) dg L
    (𝓜.val cp t ϑ) 𝓜.inv 𝓜.fr 𝓜.twistedBlock w β τ βi v E ((C₁ : ℝ) * J) hs hWNeZero le_rfl hNz2 hE hVecMulZero
    (fun y => ⟨(hinv y).1, (hIntegral19 y).1, (hIntegral19 y).2 τ⟩) hw
  beta_reduce at hRel hfi hineq
  obtain ⟨hUpper2, hWEq10, hnone, hsome, -⟩ := h𝒜 stage4
  have hcAux3 := fun f => auxiliary_model_eval_identities (h𝒜 stage4) cp t a ϑ hDenNeZero6 (fun n => (ha n).1) f
  have hif : ∀ f : PrimeClassIndex B s A, (if (𝒜 stage4).isActive2 f then (C : ℝ) * (((4 * W : ℕ) : ℝ) + 1) else 0) =
      if f.2.1 = 0 then 0 else ((C * (4 * W + 1) : ℕ) : ℝ) := by
    intro f
    cases hb : (𝒜 stage4).isActive2 f
    · simp [(hUpper2 f).mp hb]
    · have : f.2.1 ≠ 0 := fun h0 => by simp [(hUpper2 f).mpr h0] at hb
      simp [this]
  refine rel_mono_antitone (hJQ stage4 J cp (Sum.elim t a) 1 ?_ ?_ (auxiliary_model_admissible (h𝒜 stage4) htSpec7) ?_ ?_ ?_ one_ne_zero ?_
    L ϑ Ps cls w τ (hcard.trans (by omega)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    (Finset.single_le_sum (f := weights10) (fun _ _ => Nat.zero_le _) (Finset.mem_univ stage4))
  · exact (by exact_mod_cast hUpper6 stage4 : (counts stage4 : ℝ) ≤ _).trans hIndexJ
  · exact fun g => (mul_le_mul_of_nonneg_right (by exact_mod_cast hQBound3 stage4) (hLogHeight2 _)).trans (hQ g)
  · rintro (i | n)
    · exact (ht i).trans (mul_le_mul_of_nonneg_right hkk' hJNonneg)
    · have h2 := (ha n).2
      have h3 := mul_le_mul_of_nonneg_right hTwoCOneLe hJNonneg
      simp only [Sum.elim_inr]
      linarith
  · obtain ⟨-, -, -, -, homogeneousEvaluation⟩ := h𝒜 stage4
    obtain ⟨hD, -⟩ := homogeneousEvaluation cp ℚ (Sum.elim t a) 0
    exact (hD.mpr ⟨isUnit_iff_ne_zero.mpr hdl, fun n => isUnit_iff_ne_zero.mpr (ha n).1⟩).ne_zero
  · rintro f (_ | i)
    · rw [(hnone f).1, Polynomial.map_X]
      exact Polynomial.separable_X
    · rw [(hsome f i).1, map_eval_after_rename]
      exact hsep _
  · exact (le_of_eq (by simp [integerLogHeight] : integerLogHeight 1 = 0)).trans (mul_nonneg (Nat.cast_nonneg _) hJNonneg)
  · rw [hWEq10, map_eval_after_rename]
    exact hBeta16
  · rintro f (_ | i)
    · rw [(hnone f).1, Polynomial.map_X]
      exact Polynomial.Splits.X
    · rw [(hsome f i).1, map_eval_after_rename]
      exact hTau11 _
  · rw [hWEq10, eval_constraint_map_rename]
    exact hEvalW
  · intro f
    rw [(hcAux3 f).2.1]
    exact div_ne_zero (pow_ne_zero _ (hValNeZero9 _))
      (mul_ne_zero (pow_ne_zero _ (Rat.cast_ne_zero.mpr (ha _).1)) (pow_ne_zero _ (Rat.cast_ne_zero.mpr (ha _).1)))
  · intro q hq i
    haveI : Fact (q : ℕ).Prime := ⟨q.2⟩
    have hint : IsIntegral ℤ ((((v : ℚ) * t i : ℚ)) : L) := by
      have := (hIntegral19 (𝓜.fr 𝓜.root i)).1
      rw [hRoot5 i] at this
      rw [Rat.cast_mul, Rat.cast_intCast]
      exact this
    obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp
      ((isIntegral_algHom_iff (x := (v : ℚ) * t i) ((Algebra.ofId ℚ L).restrictScalars ℤ)
        (algebraMap ℚ L).injective).mp (by simpa using hint))
    exact padic_val_nonneg_of_clear_denom hNz2 (fun h => hq ((hPs q).mpr h)) (by simpa using hz)
  · exact (sum_log_prime_divisors_le_height hM hNz2 hPs).trans (hVecMulZero.trans (mul_le_mul_of_nonneg_right hCOneLe2 hJNonneg))
  · intro q hq
    obtain ⟨hβ, projectiveStar, hAgreeUpper⟩ := hRel q hq
    have hyz := (hcAux3 (cls q)).1 (fun y => (w q).valuation L y ≤ 1) projectiveStar
    refine ⟨(hw q).1, hyz.1, hyz.2, fun hc0 => ?_⟩
    obtain ⟨hδ, hEPrime⟩ := hAgreeUpper ((hUpper2 (cls q)).mp hc0)
    refine ⟨hδ, ?_⟩
    rintro (_ | j) g hg
    · rw [(hcAux3 (cls q)).2.2.1, map_zero]
    · rw [(hcAux3 (cls q)).2.2.2 j, hβ, eval_with_parameters_rat_cast, map_mul, map_ratCast, (hw q).2 hEPrime j g hg]
  · rw [hInfEq2 stage4]
    intro i
    have hn := ((hcAux3 stage4).1 (fun y => ‖τ y‖ ≤ 1) hfi).1 i
    beta_reduce at hn
    rw [max_eq_left hn, Real.log_one, mul_zero]
    exact hJNonneg
  · rw [hInfEq2 stage4]
    intro i
    have hn := ((hcAux3 stage4).1 (fun y => ‖τ y‖ ≤ 1) hfi).2 i
    beta_reduce at hn
    rw [max_eq_left hn, Real.log_one, mul_zero]
    exact hJNonneg
  · rw [hInfEq2 stage4]
    simp only [fun f => (hcAux3 f).2.1, hif]
    refine le_trans ?_ hineq
    exact div_le_scaled_value_sub_height_costs J _ (integerLogHeight E) k k' l D₀ c s C₁ W A dg hk hl (by omega) hJNonneg hPowLe hAE hAux5
  · intro p _ hp _
    obtain ⟨Q₀, R, hQNonneg, hDegBound2, hR⟩ := hRatCase l A (𝒜 stage4) (h𝒜 stage4) cp htSpec7 p (by omega) (by omega)
    refine ⟨Q₀, R, hQNonneg, mem_weight_at_most_of_le32 hDegBound2 (by exact_mod_cast (show 4 * W ≤ k' by omega)), fun f =>
      ⟨mem_weight_at_most_of_le32 (hR f).1 (by exact_mod_cast (show D₀ + 4 * W ≤ k' by omega)), (hR f).2.1, (hR f).2.2⟩⟩

end ArithmeticCore.UniformSelection.Approximation3
