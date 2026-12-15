/- Reading edition
Constructs a polynomial nonvanishing at the original tuple whose admissible
specialisations admit a valuation subring containing prescribed elements and making every
component nonintegral.
-/

module
public import P.Consequences.L.LogCotangentSpecializationStatements
public import P.Consequences.L.LogFormSpecialisationContradiction
public import P.Consequences.N.NumberFieldPlaceEstimates
public import P.Consequences.S.SpecializationOfFiniteAlgebras
public import P.Consequences.N.NormalizedChartDerivativeFormula
public import P.Consequences.R.RationalExpressionsOverSubfields
public import P.Consequences.L.LogDerivativeDeterminantExpansion

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open Module MvPolynomial StatementData NumberField NoNumberFieldSpecialisation

namespace SimultaneousNonintegrality

private theorem aeval_smul_of_homogeneous {R S σ : Type} [CommSemiring R] [CommSemiring S] [Algebra R S]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : S) (x : σ → S) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  ring

set_option maxHeartbeats 1000000 in
theorem exists_nonintegrality_witness_poly (hGeneric13 : LogJacobianPlaceObstruction) {k : Type} [Field k] [NumberField k] {r : ℕ} {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} (hρ : Homogeneous2 ρ) (ω : importedLogForms ρ) {E C : Type} [Field E] [Field C]
    [Algebra k E] [Algebra.IsAlgebraic k E] [Algebra E C] [Algebra k C] [IsScalarTower k E C] {N p : ℕ}
    (n : Fin (N + 1) → ℕ) (o : Fin (N + 1) → Fin (r + 1)) (y : Fin (N + 1) × Fin (r + 1) → C)
    (lam : Fin p → Fin ω.g → E) (w : Derivation E C C → Fin p → C)
    (hy : ∀ j, 0 < n j ∧ ω.InChart2 (o j) (fun l => y (j, l)) ∧
      ∀ (D : Derivation E C C) i, ∑ a, lam i a • ω.value2 a (o j) (fun l => y (j, l)) D = n j • w D i)
    (hNonzero : ∃ D : Derivation E C C, D ≠ 0) (hinj : ∀ D, w D = 0 → D = 0) (hPreserves3 : ∀ D, PreservesFormImage w D → D = 0)
    (F : IntermediateField k E) [FiniteDimensional k F] (T : Finset E) :
    ∃ q : MvPolynomial (Fin (N + 1) × Fin (r + 1)) E, aeval y q ≠ 0 ∧
      ∀ z : Fin (N + 1) × Fin (r + 1) → E, (∀ i, z i ∈ F) → SpecializesPolynomialRelations E y z → aeval z q ≠ 0 →
        ∃ O : ValuationSubring E, (∀ t ∈ T, t ∈ O) ∧ ∀ j, ¬ HasIntegralChartWithEmptyBoundary ω.Λ O fun l => z (j, l) := by
  classical
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  haveI : CharZero C := charZero_of_injective_algebraMap (algebraMap E C).injective
  haveI : Algebra.IsAlgebraic ℚ E := Algebra.IsAlgebraic.trans ℚ k E
  have hE : ∀ e : E, IsAlgebraic ℚ (algebraMap E C e) := fun e => (Algebra.IsAlgebraic.isAlgebraic e).algebraMap
  let scaledBoxBudget := Module.finBasis ℚ k
  let γ₀ : Fin (finrank ℚ k + p * ω.g) → E := Fin.append (fun i => algebraMap k E (scaledBoxBudget i))
    fun t => lam (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2
  let nonzeroGamma : Fin (finrank ℚ k + p * ω.g) → E := fun j => if γ₀ j = 0 then 1 else γ₀ j
  let γ : Fin (finrank ℚ k + p * ω.g) → C := fun j => algebraMap E C (nonzeroGamma j)
  have hγ : ∀ j, γ j ≠ 0 := fun j => by
    simp only [γ, nonzeroGamma, ne_eq, map_eq_zero_iff _ (algebraMap E C).injective]
    split_ifs with h
    · exact one_ne_zero
    · exact h
  have hGammaProp : ∀ j, algebraMap E C (γ₀ j) ∈ Algebra.adjoin ℚ (Set.range γ) := by
    intro j
    by_cases h : γ₀ j = 0
    · rw [h, map_zero]; exact zero_mem _
    · exact Algebra.subset_adjoin ⟨j, by simp [γ, nonzeroGamma, h]⟩
  have hLamBound : ∀ i a, algebraMap E C (lam i a) ∈ Algebra.adjoin ℚ (Set.range γ) := by
    intro i a
    have h := hGammaProp (Fin.natAdd _ (finProdFinEquiv (i, a)))
    simp only [γ₀, Fin.append_right, Equiv.symm_apply_apply] at h
    exact h
  have hk : ∀ t : k, algebraMap k C t ∈ Algebra.adjoin ℚ (Set.range γ) := by
    intro t
    rw [← scaledBoxBudget.sum_repr t, map_sum]
    refine sum_mem fun i _ => ?_
    rw [map_rat_smul]
    refine Subalgebra.smul_mem _ ?_ _
    simpa [γ₀, IsScalarTower.algebraMap_apply k E C] using hGammaProp (Fin.castAdd _ i)
  let e := finsetEnum (N := N) (o 0)
  let y' : Fin (N * (r + 1) + r + 1) → C := fun i => y (e i)
  have hyo : y' 0 = 1 := by simp only [y', e, finsetEnum_zero]; exact (hy 0).2.1.2.1
  set K₀ := functionField2 y' γ with hK₀
  have hyAux : ∀ idx34, y idx34 ∈ K₀ := fun idx34 => by
    simpa [y'] using y_mem_coordField y' γ (e.symm idx34)
  have hGK : Algebra.adjoin ℚ (Set.range γ) ≤ K₀.toSubalgebra :=
    Algebra.adjoin_le (Set.range_subset_iff.2 fun j => gamma_mem_coordField y' γ j)
  have hnNonneg : (n 0 : C) ≠ 0 := Nat.cast_ne_zero.2 (hy 0).1.ne'
  have hV : ∀ i l, (n 0 : C)⁻¹ * ∑ a, algebraMap E C (lam i a) * aeval (fun m => y (0, m)) (ω.c a (o 0) l) ∈ K₀ :=
    fun i l => mul_mem (inv_mem (natCast_mem _ _)) (sum_mem fun a _ => mul_mem (hGK (hLamBound i a))
      (aeval_mem_subalgebra K₀.toSubalgebra (fun t => hGK (hk t)) (fun m => hyAux (0, m)) _))
  let V : Fin p → Fin (r + 1) → K₀ := fun i l => ⟨_, hV i l⟩
  let traceOrthogonalCenter : Fin (r + 1) → K₀ := fun l => ⟨y (0, l), hyAux (0, l)⟩
  have hwW : ∀ D : Derivation E C C, w D = fun i => ∑ l, (V i l : C) * D (traceOrthogonalCenter l : C) := by
    intro D
    funext i
    have h := (hy 0).2.2 D i
    rw [nsmul_eq_mul] at h
    have h2 : w D i = (n 0 : C)⁻¹ * ∑ a, lam i a • ω.value2 a (o 0) (fun l => y (0, l)) D := by
      rw [h, inv_mul_cancel_left₀ hnNonneg]
    rw [h2]
    simp only [importedLogForms.value2, Algebra.smul_def, Finset.mul_sum, V, traceOrthogonalCenter, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => by ring
  have hfg : ∃ (m : ℕ) (ξ : Fin m → K₀), IntermediateField.adjoin ℚ (Set.range ξ) = ⊤ :=
    ⟨_, _, adjoin_coords_eq_top γ hyo⟩
  obtain ⟨hSubNeZero, hDescend5, hDerivConditions⟩ := descend_derivation_conditions K₀ hfg hE V traceOrthogonalCenter hNonzero
    (fun D hD => hinj D (by rw [hwW]; exact hD)) (fun D hD => hPreserves3 D (by rw [funext hwW]; exact hD))
  have hK : (⊤ : IntermediateField ℚ K₀).FG := by
    obtain ⟨m, ξ, hξ⟩ := hfg
    exact ⟨Finset.univ.image ξ, by simpa using hξ⟩
  obtain ⟨d, shiftDerivation, J, hd, -, hind⟩ := exists_algIndep_det_ratios hK V traceOrthogonalCenter hSubNeZero hDescend5 hDerivConditions
  let P := pair2 y' γ 0 hyo hγ shiftDerivation
  let f : Fin (d + 1) → K₀ := fun s => (Matrix.of fun i t => ∑ l, V (J s i) l * shiftDerivation t (traceOrthogonalCenter l)).det
  let hLabel : (Fin d → K₀) → K₀ := fun u => (Matrix.of fun i t => shiftDerivation t (u i) / u i).det
  have hxK : ∀ j b l, y (j, l) / y (j, b) ∈ K₀ := fun j b l => div_mem (hyAux _) (hyAux _)
  let xr : Fin (N + 1) → Fin (r + 1) → Fin (r + 1) → K₀ := fun j b l => ⟨_, hxK j b l⟩
  let U : Finset K₀ := Finset.univ.image fun q : Fin (N + 1) × Fin (r + 1) × Fin (r + 1) × Fin 2 =>
    xr q.1 q.2.1 q.2.2.1 + ((q.2.2.2 : ℕ) : K₀)
  have hNondeg8 : ∀ j b l (ε : Fin 2), xr j b l + ((ε : ℕ) : K₀) ∈ U := fun j b l ε =>
    Finset.mem_image.2 ⟨(j, b, l, ε), Finset.mem_univ _, rfl⟩
  have hAK : ∀ j b i l,
      ∑ a, algebraMap E C (lam i a) * aeval (fun m => y (j, m) / y (j, b)) (ω.c a b l) ∈ K₀ :=
    fun j b i l => sum_mem fun a _ => mul_mem (hGK (hLamBound i a))
      (aeval_mem_subalgebra K₀.toSubalgebra (fun t => hGK (hk t)) (fun m => hxK j b m) _)
  let coeffs2 : Fin (N + 1) → Fin (r + 1) → Fin p → Fin (r + 1) → K₀ := fun j b i l => ⟨_, hAK j b i l⟩
  let θ : Fin p → Derivation ℚ K₀ K₀ → K₀ := fun i D => ∑ l, V i l * D (traceOrthogonalCenter l)
  have hθ : ∀ (Δ : Derivation E C C) (D : Derivation ℚ K₀ K₀), (∀ t : K₀, Δ (t : C) = (D t : C)) →
      ∀ i, w Δ i = (θ i D : C) := by
    intro Δ D hΔ i
    rw [hwW]
    simp only [θ, IntermediateField.coe_sum, IntermediateField.coe_mul, hΔ]
  have hExp : ∀ j b, y (j, b) ≠ 0 → ∀ ε : Fin (r + 1) → Fin 2, (∀ l ∈ ω.Λ b, ε l = 0) →
      (∀ l ∉ ω.Λ b, xr j b l + ((ε l : ℕ) : K₀) ≠ 0) → ∀ s, f s = ((n j : K₀)⁻¹) ^ d *
        ∑ τ : Fin d → Fin (r + 1), (∏ i, coeffs2 j b (J s i) (τ i) *
          (if τ i ∈ ω.Λ b then 1 else xr j b (τ i) + ((ε (τ i) : ℕ) : K₀))) *
          hLabel fun i => xr j b (τ i) + ((ε (τ i) : ℕ) : K₀) := by
    intro j b hb ε hε0 hε s
    let ℓ : Fin (r + 1) → K₀ := fun l => xr j b l + ((ε l : ℕ) : K₀)
    let scaledCoeffs : Fin p → Fin (r + 1) → K₀ := fun i l => coeffs2 j b i l * (if l ∈ ω.Λ b then 1 else ℓ l)
    have hK : ∀ i D, θ i D = (n j : K₀)⁻¹ * ∑ l, coeffs2 j b i l *
        (if l ∈ ω.Λ b then D (xr j b l) / xr j b l else D (xr j b l)) := by
      intro i D
      apply Subtype.val_injective
      rw [weighted_forms_normalized_chart_eq hρ ω n o y lam w hy K₀ hE θ hθ j b hb (hxK j b) D i]
      push_cast
      congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      split_ifs <;> push_cast <;> rfl
    have hPointwise : ∀ (i : Fin p) (D : Derivation ℚ K₀ K₀) l, scaledCoeffs i l * (D (ℓ l) / ℓ l) =
        coeffs2 j b i l * (if l ∈ ω.Λ b then D (xr j b l) / xr j b l else D (xr j b l)) := by
      intro i D l
      by_cases hl : l ∈ ω.Λ b
      · have h0 : ℓ l = xr j b l := by simp [ℓ, hε0 l hl]
        simp only [scaledCoeffs, hl, if_true, mul_one, h0]
      · have hD : D (ℓ l) = D (xr j b l) := by simp [ℓ]
        simp only [scaledCoeffs, hl, if_false]
        rw [hD, mul_assoc, mul_div_cancel₀ _ (hε     l hl)]
    have hh : ∀ i D, θ i D = (n j : K₀)⁻¹ * ∑ l, scaledCoeffs i l * (D (ℓ l) / ℓ l) := fun i D => by
      rw [hK]; exact congrArg _ (Finset.sum_congr rfl fun l _ => (hPointwise i D l).symm)
    exact det_log_derivative_expansion shiftDerivation θ _ scaledCoeffs ℓ hh (J s)
  let F' : IntermediateField k E := F ⊔ IntermediateField.adjoin k (Set.range nonzeroGamma ∪ (T : Set E))
  haveI : FiniteDimensional k (IntermediateField.adjoin k (Set.range nonzeroGamma ∪ (T : Set E))) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  haveI : FiniteDimensional k F' := IntermediateField.finiteDimensional_sup _ _
  haveI : CharZero F' := charZero_of_injective_algebraMap (algebraMap k F').injective
  haveI : FiniteDimensional ℚ F' := Module.Finite.trans k F'
  haveI : NumberField F' := ⟨⟩
  have hF3 : F ≤ F' := le_sup_left
  have hAdjoinLe : IntermediateField.adjoin k (Set.range nonzeroGamma ∪ (T : Set E)) ≤ F' := le_sup_right
  have hTransform : ∀ t ∈ T, t ∈ F' := fun t ht => hAdjoinLe (IntermediateField.subset_adjoin k _ (Or.inr ht))
  have hLamMem3 : ∀ i a, lam i a ∈ F' := by
    intro i a
    by_cases h0 : lam i a = 0
    · rw [h0]; exact zero_mem _
    · have h1 : γ₀ (Fin.natAdd _ (finProdFinEquiv (i, a))) = lam i a := by
        simp only [γ₀, Fin.append_right, Equiv.symm_apply_apply]
      refine hAdjoinLe (IntermediateField.subset_adjoin k _ (Or.inl ⟨Fin.natAdd _ (finProdFinEquiv (i, a)), ?_⟩))
      simp only [nonzeroGamma, h1, h0, if_false]
  let secantSlope : Fin p → Fin ω.g → F' := fun i a => ⟨lam i a, hLamMem3 i a⟩
  let cF : Fin ω.g → Fin (r + 1) → Fin (r + 1) → ((Fin (r + 1)) →₀ ℕ) → F' :=
    fun a b l m => algebraMap k F' ((ω.c a b l).coeff m)
  obtain ⟨R, D₀, β, hRBound, hnR, hDAux8, hDZeroBound2, hDAux, hβ, hBetaMulBound⟩ : ∃ (R D₀ : ℕ) (β : ℝ), 0 < R ∧ (∀ j, n j ∣ R) ∧
      n 0 ^ d * D₀ ^ (2 * d) ∣ R ∧ D₀ ∣ R ∧
      (∀ w : FinitePlace F', (∀ i a, w ((D₀ : F') * secantSlope i a) ≤ 1) ∧ (∀ a b l m, w ((D₀ : F') * cF a b l m) ≤ 1) ∧
        ∀ t (ht : t ∈ T), w ((D₀ : F') * ⟨t, hTransform t ht⟩) ≤ 1) ∧
      (∀ (v : InfinitePlace F') i b l,
        ∑ a, v (secantSlope i a) * ∑ m ∈ (ω.c a b l).support, v (cF a b l m) ≤ β) ∧
      ((r + 1 : ℕ) : ℝ) ^ d * (2 * β) ^ d ≤ R := by
    let s₁ : Finset F' := Finset.univ.image fun q : Fin p × Fin ω.g => secantSlope q.1 q.2
    let s₂ : Finset F' := Finset.univ.biUnion fun q : Fin ω.g × Fin (r + 1) × Fin (r + 1) =>
      (ω.c q.1 q.2.1 q.2.2).support.image (cF q.1 q.2.1 q.2.2)
    let s₃ : Finset F' := T.attach.image fun t => ⟨t.1, hTransform t.1 t.2⟩
    obtain ⟨D₀, hDZero8, hDZero2⟩ := exists_common_finite_place_denominator (s₁ ∪ s₂ ∪ s₃)
    let β : ℝ := ∑ v : InfinitePlace F', ∑ i : Fin p, ∑ b : Fin (r + 1), ∑ l : Fin (r + 1),
      ∑ a, v (secantSlope i a) * ∑ m ∈ (ω.c a b l).support, v (cF a b l m)
    let latticeBound : ℕ := ⌈((r + 1 : ℕ) : ℝ) ^ d * (2 * β) ^ d⌉₊ + 1
    have hnpos : 0 < ∏ j, n j := Finset.prod_pos fun j _ => (hy j).1
    have h0 : ∀ (v : InfinitePlace F') i b l,
        0 ≤ ∑ a, v (secantSlope i a) * ∑ m ∈ (ω.c a b l).support, v (cF a b l m) := fun v i b l =>
      Finset.sum_nonneg fun a _ => mul_nonneg (apply_nonneg _ _) (Finset.sum_nonneg fun m _ => apply_nonneg _ _)
    refine ⟨(∏ j, n j) ^ d * D₀ ^ (2 * d) * latticeBound, D₀, β,
      Nat.mul_pos (Nat.mul_pos (pow_pos hnpos _) (pow_pos hDZero8 _)) (Nat.succ_pos _), fun j => ?_, ?_, ?_,
      fun w => ⟨fun i a => ?_, fun a b l m => ?_, fun t ht => ?_⟩, fun v i b l => ?_, ?_⟩
    · exact (((Finset.dvd_prod_of_mem n (Finset.mem_univ j)).trans (dvd_pow_self _ hd.ne')).mul_right _).mul_right _
    · exact (mul_dvd_mul (pow_dvd_pow_of_dvd (Finset.dvd_prod_of_mem n (Finset.mem_univ 0)) d) dvd_rfl).mul_right _
    · exact ((dvd_pow_self D₀ (by omega)).mul_left _).mul_right _
    · exact hDZero2 w _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image.2 ⟨(i, a), Finset.mem_univ _, rfl⟩)))
    · by_cases hm : m ∈ (ω.c a b l).support
      · exact hDZero2 w _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.2
          ⟨(a, b, l), Finset.mem_univ _, Finset.mem_image.2 ⟨m, hm, rfl⟩⟩)))
      · rw [show cF a b l m = 0 by simp [cF, MvPolynomial.notMem_support_iff.1 hm], mul_zero, map_zero]
        exact zero_le_one
    · exact hDZero2 w _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨⟨t, ht⟩, Finset.mem_attach _ _, rfl⟩))
    · refine le_trans ?_ (Finset.single_le_sum (fun v' _ => Finset.sum_nonneg fun i' _ =>
        Finset.sum_nonneg fun b' _ => Finset.sum_nonneg fun l' _ => h0 v' i' b' l') (Finset.mem_univ v))
      refine le_trans ?_ (Finset.single_le_sum (fun i' _ => Finset.sum_nonneg fun b' _ =>
        Finset.sum_nonneg fun l' _ => h0 v i' b' l') (Finset.mem_univ i))
      refine le_trans ?_ (Finset.single_le_sum (fun b' _ => Finset.sum_nonneg fun l' _ => h0 v i b' l')
        (Finset.mem_univ b))
      exact Finset.single_le_sum (fun l' _ => h0 v i b l') (Finset.mem_univ l)
    · have h1 : ((r + 1 : ℕ) : ℝ) ^ d * (2 * β) ^ d ≤ latticeBound :=
        (Nat.le_ceil _).trans (Nat.cast_le.2 (Nat.le_succ _))
      have h2 : (1 : ℝ) ≤ (((∏ j, n j) ^ d * D₀ ^ (2 * d) : ℕ) : ℝ) := by
        exact Nat.one_le_cast.2 (Nat.mul_pos (pow_pos hnpos _) (pow_pos hDZero8 _))
      calc _ ≤ (latticeBound : ℝ) := h1
        _ ≤ (((∏ j, n j) ^ d * D₀ ^ (2 * d) : ℕ) : ℝ) * (latticeBound : ℝ) :=
          le_mul_of_one_le_left (Nat.cast_nonneg _) h2
        _ = _ := by push_cast; ring
  obtain ⟨𝒢, h𝒢⟩ := hGeneric13 P f hd hind U R hRBound F'
  let S : Finset K₀ := 𝒢 ∪ Finset.univ.image f ∪
    (Finset.univ.image fun u : Fin d → U => hLabel fun i => (u i : K₀)) ∪
    (Finset.univ.image fun q : Fin (N + 1) × Fin (r + 1) × Fin (r + 1) => xr q.1 q.2.1 q.2.2) ∪
    (Finset.univ.image fun q : Fin (N + 1) × Fin (r + 1) × Fin p × Fin (r + 1) =>
      coeffs2 q.1 q.2.1 q.2.2.1 q.2.2.2)
  let A := Algebra.adjoin ℚ (S : Set K₀)
  have hSA : ∀ t ∈ S, t ∈ A := fun t ht => Algebra.subset_adjoin ht
  have hFamilyMem4 : ∀ g ∈ 𝒢, g ∈ A := fun g hg => hSA g (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_union_left _ hg))))
  have hfA : ∀ s, f s ∈ A := fun s => hSA _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ s))))))
  have hDerivMem9 : ∀ u : Fin d → K₀, (∀ i, u i ∈ U) → hLabel u ∈ A := fun u hu => hSA _ (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image.2 ⟨fun i => ⟨u i, hu i⟩, Finset.mem_univ _, rfl⟩))))
  have hxA : ∀ j b l, xr j b l ∈ A := fun j b l => hSA _ (Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_image.2 ⟨(j, b, l), Finset.mem_univ _, rfl⟩)))
  have hCoeffsMem2 : ∀ j b i l, coeffs2 j b i l ∈ A := fun j b i l => hSA _ (Finset.mem_union_right _
    (Finset.mem_image.2 ⟨(j, b, i, l), Finset.mem_univ _, rfl⟩))
  have hMemF2 : ∀ j, nonzeroGamma j ∈ F'.toSubfield := fun j => hAdjoinLe (IntermediateField.subset_adjoin k _ (Or.inl ⟨j, rfl⟩))
  obtain ⟨q, hq, hqz⟩ := exists_denominator_for_adjoin_map K₀.val.toRingHom y F'.toSubfield S fun t _ =>
    exists_fraction_with_subfield_coeffs y e nonzeroGamma F'.toSubfield hMemF2 t.2
  refine ⟨q, hq, fun z hzAux6 hzs hzCond2 => ?_⟩
  obtain ⟨φ, hPhiEq5, hφ⟩ := hqz z (fun i => hF3 (hzAux6 i)) hzs hzCond2
  by_contra hcon
  push_neg at hcon
  let φ' : A →+* F' := φ.codRestrict F' hPhiEq5
  let hNormLe9 : ArithmeticCore.V.RationalPoint2 K₀ F' := ⟨A.toSubring, φ'⟩
  have hVal2 : ∀ t (ht : t ∈ A), hNormLe9.val t = φ' ⟨t, ht⟩ := fun t ht => dif_pos ht
  have hch : ∀ t (ht : t ∈ A) (polyA polyB : MvPolynomial (Fin (N + 1) × Fin (r + 1)) E), aeval y polyB ≠ 0 →
      (t : C) * aeval y polyB = aeval y polyA → ((φ' ⟨t, ht⟩ : F') : E) * aeval z polyB = aeval z polyA :=
    fun t ht polyA polyB h1 h2 => hφ ⟨t, ht⟩ polyA polyB h1 h2
  let finiteBlockFiltration : Fin (N + 1) × Fin (r + 1) → F' := fun i => ⟨z i, hF3 (hzAux6 i)⟩
  have hyz : ∀ i, z i ≠ 0 → y i ≠ 0 := fun i hz hy0 => hz (by simpa using hzs (X i) (by simpa using hy0))
  have hzEq : z (0, o 0) = 1 := by
    have h := hzs (X (0, o 0) - 1) (by simp [(hy 0).2.1.2.1])
    simpa [sub_eq_zero] using h
  have hPhi3 : ∀ j b l, z (j, b) ≠ 0 → φ' ⟨xr j b l, hxA j b l⟩ = finiteBlockFiltration (j, l) / finiteBlockFiltration (j, b) := by
    intro j b l hb
    have h := hch _ (hxA j b l) (X (j, l)) (X (j, b)) (by simpa using hyz _ hb)
      (by simp [xr, div_mul_cancel₀ _ (hyz _ hb)])
    simp only [aeval_X] at h
    apply Subtype.ext
    show ((φ' ⟨xr j b l, hxA j b l⟩ : F') : E) = z (j, l) / z (j, b)
    exact eq_div_of_mul_eq hb h
  have hφA : ∀ j b i l, z (j, b) ≠ 0 → φ' ⟨coeffs2 j b i l, hCoeffsMem2 j b i l⟩ =
      ∑ a, secantSlope i a * aeval (fun m => finiteBlockFiltration (j, m) / finiteBlockFiltration (j, b)) (ω.c a b l) := by
    intro j b i l hb
    have hyb := hyz _ hb
    let polyA : MvPolynomial (Fin (N + 1) × Fin (r + 1)) E := ∑ a, MvPolynomial.C (lam i a) *
      rename (fun m => (j, m)) (MvPolynomial.map (algebraMap k E) (ω.c a b l))
    have hRealization : ∀ {L : Type} [Field L] [Algebra E L] [Algebra k L] [IsScalarTower k E L]
        (x : Fin (N + 1) × Fin (r + 1) → L),
        aeval x polyA = ∑ a, algebraMap E L (lam i a) * aeval (fun m => x (j, m)) (ω.c a b l) := by
      intro L _ _ _ _ x
      simp [polyA, aeval_rename, Function.comp_def, aeval_map_algebraMap]
    have hom : ∀ {L : Type} [Field L] [Algebra k L] (a : Fin ω.g) (x : Fin (r + 1) → L) (t : L),
        aeval (fun m => x m / t) (ω.c a b l) = t⁻¹ ^ ω.M * aeval x (ω.c a b l) := by
      intro L _ _ a x t
      rw [show (fun m => x m / t) = t⁻¹ • x from funext fun m => by simp [div_eq_inv_mul]]
      exact aeval_smul_of_homogeneous (ω.homogeneous a b l) _ _
    have h := hch _ (hCoeffsMem2 j b i l) polyA (X (j, b) ^ ω.M) (by simpa using pow_ne_zero ω.M hyb) (by
      rw [hRealization]
      simp only [map_pow, aeval_X, coeffs2, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hom a (fun m => y (j, m)) (y (j, b)), inv_pow]
      field_simp)
    rw [hRealization] at h
    simp only [map_pow, aeval_X, Algebra.algebraMap_self, RingHom.id_apply] at h
    apply Subtype.ext
    have hcoe : ((∑ a, secantSlope i a * aeval (fun m => finiteBlockFiltration (j, m) / finiteBlockFiltration (j, b)) (ω.c a b l) : F') : E) =
        ∑ a, lam i a * aeval (fun m => z (j, m) / z (j, b)) (ω.c a b l) := by
      change F'.val _ = _
      simp only [map_sum, map_mul, comp_aeval_apply, map_div₀]
      rfl
    rw [hcoe]
    simp only [hom _ (fun m => z (j, m)) (z (j, b))]
    rw [show (∑ a, lam i a * ((z (j, b))⁻¹ ^ ω.M * aeval (fun m => z (j, m)) (ω.c a b l))) =
        (∑ a, lam i a * aeval (fun m => z (j, m)) (ω.c a b l)) * (z (j, b))⁻¹ ^ ω.M by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ => by ring]
    rw [← h, inv_pow, mul_inv_cancel_right₀ (pow_ne_zero _ hb)]
  have hLocal6 : ∀ j b l (ε : Fin 2) (h : xr j b l + ((ε : ℕ) : K₀) ∈ A), z (j, b) ≠ 0 →
      φ' ⟨_, h⟩ = finiteBlockFiltration (j, l) / finiteBlockFiltration (j, b) + ((ε : ℕ) : F') := by
    intro j b l ε h hb
    have h1 : (⟨_, h⟩ : A) = ⟨xr j b l, hxA j b l⟩ + ((ε : ℕ) : A) := Subtype.ext (by simp)
    rw [h1, map_add, map_natCast, hPhi3 j b l hb]
  have hShiftMem2 : ∀ j b l (ε : Fin 2), xr j b l + ((ε : ℕ) : K₀) ∈ A := fun j b l ε =>
    add_mem (hxA j b l) (natCast_mem _ _)
  have hloc : ∀ j b, z (j, b) ≠ 0 → ∀ ε : Fin (r + 1) → Fin 2, (∀ l ∈ ω.Λ b, ε l = 0) →
      (∀ l ∉ ω.Λ b, xr j b l + ((ε l : ℕ) : K₀) ≠ 0) → ∀ s, hNormLe9.val (f s) =
        ∑ τ : Fin d → Fin (r + 1), ((n j : F')⁻¹ ^ d * ∏ i, (∑ a, secantSlope (J s i) a *
          aeval (fun m => finiteBlockFiltration (j, m) / finiteBlockFiltration (j, b)) (ω.c a b (τ i))) *
            (if τ i ∈ ω.Λ b then 1 else finiteBlockFiltration (j, τ i) / finiteBlockFiltration (j, b) + ((ε (τ i) : ℕ) : F'))) *
          hNormLe9.val (hLabel fun i => xr j b (τ i) + ((ε (τ i) : ℕ) : K₀)) := by
    intro j b hb ε hε0 hε s
    have hEPrime := hExp j b (hyz _ hb) ε hε0 hε s
    let g : Fin (r + 1) → A := fun l => if l ∈ ω.Λ b then 1 else ⟨_, hShiftMem2 j b l (ε l)⟩
    have hg : ∀ l, (g l : K₀) = if l ∈ ω.Λ b then 1 else xr j b l + ((ε l : ℕ) : K₀) := fun l => by
      by_cases h : l ∈ ω.Λ b <;> simp [g, h]
    have hφg : ∀ l, φ' (g l) = if l ∈ ω.Λ b then 1 else finiteBlockFiltration (j, l) / finiteBlockFiltration (j, b) + ((ε l : ℕ) : F') := fun l => by
      by_cases h : l ∈ ω.Λ b
      · simp [g, h]
      · simp only [g, h, if_false]; exact hLocal6 j b l (ε l) _ hb
    have key : (⟨f s, hfA s⟩ : A) = algebraMap ℚ A ((n j : ℚ)⁻¹) ^ d * ∑ τ : Fin d → Fin (r + 1),
        (∏ i, (⟨coeffs2 j b (J s i) (τ i), hCoeffsMem2 _ _ _ _⟩ : A) * g (τ i)) *
        ⟨hLabel fun i => xr j b (τ i) + ((ε (τ i) : ℕ) : K₀), hDerivMem9 _ fun i => hNondeg8 _ _ _ _⟩ := by
      apply Subtype.ext
      rw [show ((⟨f s, hfA s⟩ : A) : K₀) = f s from rfl, hEPrime]
      push_cast [hg]
      rfl
    rw [hVal2 _ (hfA s), key]
    simp only [map_mul, map_pow, map_sum, map_prod, RingHom.map_rat_algebraMap, hφg]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [hVal2 _ (hDerivMem9 _ fun i => hNondeg8 _ _ _ _)]
    simp only [fun i => hφA j b (J s i) (τ i) hb, map_inv₀, map_natCast]
    ring
  have hEstimate20 : ∀ (w : FinitePlace F') (m : ℕ), w (m : F') ≤ 1 := fun w m =>
    finite_place_le_one_of_is_integral5 w (by simpa using isIntegral_algebraMap (R := ℤ) (A := F') (x := (m : ℤ)))
  have hzoNe : finiteBlockFiltration (0, o 0) = 1 := Subtype.ext hzEq
  let branchChoice : Fin (r + 1) → Fin (r + 1) → Fin 2 := fun b l => if l ∉ ω.Λ b ∧ xr 0 b l = 0 then 1 else 0
  have hChoiceZeroOnLambda : ∀ b, ∀ l ∈ ω.Λ b, branchChoice b l = 0 := fun b l hl => by simp [branchChoice, hl]
  have hEpsLower : ∀ b, ∀ l ∉ ω.Λ b, xr 0 b l + ((branchChoice b l : ℕ) : K₀) ≠ 0 := fun b l hl => by
    by_cases h : xr 0 b l = 0 <;> simp [branchChoice, hl, h]
  have hinf : ∀ v : InfinitePlace F', ∃ u : Fin d → K₀, (∀ t, u t ∈ U) ∧
      ∀ i, v (hNormLe9.val (f i)) ≤ R * v (hNormLe9.val (P.logJacobian2 u)) := by
    intro v
    obtain ⟨b, -, hbmax⟩ := Finset.exists_max_image Finset.univ (fun b => v (finiteBlockFiltration (0, b))) Finset.univ_nonempty
    have hb : z (0, b) ≠ 0 := by
      intro h0
      have h1 := hbmax (o 0) (Finset.mem_univ _)
      rw [hzoNe, map_one, show finiteBlockFiltration (0, b) = 0 from Subtype.ext h0, map_zero] at h1
      linarith
    have hbF : finiteBlockFiltration (0, b) ≠ 0 := fun h => hb (congrArg Subtype.val h)
    have hvb : 0 < v (finiteBlockFiltration (0, b)) := lt_of_le_of_ne (apply_nonneg _ _) (Ne.symm ((map_ne_zero v).2 hbF))
    have hRatioLe20 : ∀ l, v (finiteBlockFiltration (0, l) / finiteBlockFiltration (0, b)) ≤ 1 := fun l => by
      rw [map_div₀, div_le_one hvb]; exact hbmax l (Finset.mem_univ _)
    have hA : ∀ (s : Fin (d + 1)) (τ : Fin d → Fin (r + 1)), v ((n 0 : F')⁻¹ ^ d * ∏ i, (∑ a, secantSlope (J s i) a *
        aeval (fun m => finiteBlockFiltration (0, m) / finiteBlockFiltration (0, b)) (ω.c a b (τ i))) *
          (if τ i ∈ ω.Λ b then 1 else finiteBlockFiltration (0, τ i) / finiteBlockFiltration (0, b) + ((branchChoice b (τ i) : ℕ) : F'))) ≤ (2 * β) ^ d := by
      intro s τ
      rw [map_mul, map_pow, map_inv₀, InfinitePlace.map_natCast, map_prod]
      have hn1 : ((n 0 : ℝ))⁻¹ ^ d ≤ 1 :=
        pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by exact_mod_cast (hy 0).1))
      have hProdBound : ∏ i, v ((∑ a, secantSlope (J s i) a * aeval (fun m => finiteBlockFiltration (0, m) / finiteBlockFiltration (0, b)) (ω.c a b (τ i))) *
          (if τ i ∈ ω.Λ b then 1 else finiteBlockFiltration (0, τ i) / finiteBlockFiltration (0, b) + ((branchChoice b (τ i) : ℕ) : F'))) ≤ (2 * β) ^ d := by
        rw [← Fin.prod_const]
        refine Finset.prod_le_prod₀ (fun i _ => apply_nonneg _ _) fun i _ => ?_
        rw [map_mul]
        have h1 : v (∑ a, secantSlope (J s i) a * aeval (fun m => finiteBlockFiltration (0, m) / finiteBlockFiltration (0, b)) (ω.c a b (τ i))) ≤ β := by
          refine (AbsoluteValue.sum_le v.1 _ _).trans ((Finset.sum_le_sum fun a _ => ?_).trans (hβ v (J s i) b (τ i)))
          show v (_ * _) ≤ _
          rw [map_mul]
          exact mul_le_mul_of_nonneg_left (infinite_place_aeval_le_coeff_sum v _ _ hRatioLe20) (apply_nonneg _ _)
        have h2 : v (if τ i ∈ ω.Λ b then 1 else finiteBlockFiltration (0, τ i) / finiteBlockFiltration (0, b) + ((branchChoice b (τ i) : ℕ) : F')) ≤ 2 := by
          split_ifs
          · rw [map_one]; norm_num
          · refine (AbsoluteValue.add_le v.1 _ _).trans ?_
            show v _ + v _ ≤ 2
            rw [InfinitePlace.map_natCast]
            have : ((branchChoice b (τ i) : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.1 (branchChoice b (τ i)).isLt
            linarith [hRatioLe20 (τ i)]
        have hBeta : 0 ≤ β := (apply_nonneg _ _).trans h1
        calc v _ * v _ ≤ β * 2 := mul_le_mul h1 h2 (apply_nonneg _ _) hBeta
          _ = 2 * β := by ring
      calc ((n 0 : ℝ))⁻¹ ^ d * _ ≤ 1 * (2 * β) ^ d :=
            mul_le_mul hn1 hProdBound (Finset.prod_nonneg fun i _ => apply_nonneg _ _) zero_le_one
        _ = _ := one_mul _
    obtain ⟨τ, hτ⟩ := exists_infinite_place_dominating_term (S := Fin (d + 1)) (Θ := Fin d → Fin (r + 1)) v (fun s => hNormLe9.val (f s)) _ _ _ hA
      (hloc 0 b hb (branchChoice b) (hChoiceZeroOnLambda b) (hEpsLower b))
    refine ⟨fun i => xr 0 b (τ i) + ((branchChoice b (τ i) : ℕ) : K₀), fun i => hNondeg8 _ _ _ _, fun s => (hτ s).trans ?_⟩
    have hc : (Fintype.card (Fin d → Fin (r + 1)) : ℝ) * (2 * β) ^ d ≤ R := by simpa using hBetaMulBound
    exact mul_le_mul_of_nonneg_right hc (apply_nonneg _ _)
  have hfin : ∀ w : FinitePlace F', ∃ u : Fin d → K₀, (∀ t, u t ∈ U) ∧
      (∀ i, w (R * hNormLe9.val (f i)) ≤ w (hNormLe9.val (P.logJacobian2 u))) ∧
        (w R = 1 → ∀ t, w (hNormLe9.val (u t)) = 1) := by
    intro w
    by_cases hw : w (R : F') = 1
    ·
      obtain ⟨O, hO⟩ := exists_valuation_subring_extension (E := E) w
      have hPlaceOne : w (D₀ : F') = 1 := finite_place_eq_one_of_dvd w hDZeroBound2 hw
      have hint : ∀ x : F', w ((D₀ : F') * x) ≤ 1 → w x ≤ 1 := fun x hx => by
        rwa [map_mul, hPlaceOne, one_mul] at hx
      have hTMem9 : ∀ t ∈ T, t ∈ O := fun t ht => (hO ⟨t, hTransform t ht⟩).2 (hint _ ((hDAux w).2.2 t ht))
      obtain ⟨j, b, hΛ, hb, hjMem⟩ := hcon O hTMem9
      have hRatioLe20 : ∀ l, w (finiteBlockFiltration (j, l) / finiteBlockFiltration (j, b)) ≤ 1 := fun l => (hO _).1 (by
        rw [map_div₀]; exact hjMem l)
      let ε : Fin (r + 1) → Fin 2 := fun l => if w (finiteBlockFiltration (j, l) / finiteBlockFiltration (j, b)) = 1 then 0 else 1
      have hunit : ∀ l, w (finiteBlockFiltration (j, l) / finiteBlockFiltration (j, b) + ((ε l : ℕ) : F')) = 1 := fun l => by
        by_cases h : w (finiteBlockFiltration (j, l) / finiteBlockFiltration (j, b)) = 1
        · have h0 : ε l = 0 := if_pos h
          rw [h0, Fin.val_zero, Nat.cast_zero, add_zero]
          exact h
        · have hlt : w (finiteBlockFiltration (j, l) / finiteBlockFiltration (j, b)) < 1 := lt_of_le_of_ne (hRatioLe20 l) h
          have h0 : ε l = 1 := if_neg h
          rw [h0, Fin.val_one, Nat.cast_one]
          have h1 := FinitePlace.add_le w (finiteBlockFiltration (j, l) / finiteBlockFiltration (j, b)) 1
          have h2 := FinitePlace.add_le w (finiteBlockFiltration (j, l) / finiteBlockFiltration (j, b) + 1) (-(finiteBlockFiltration (j, l) / finiteBlockFiltration (j, b)))
          rw [map_one] at h1
          rw [show finiteBlockFiltration (j, l) / finiteBlockFiltration (j, b) + 1 + -(finiteBlockFiltration (j, l) / finiteBlockFiltration (j, b)) = 1 by ring, map_one,
            map_neg_eq_map] at h2
          exact le_antisymm (h1.trans (max_le hlt.le le_rfl))
            (not_lt.1 fun hc => absurd h2 (not_le.2 (max_lt hc hlt)))
      have hε : ∀ l ∉ ω.Λ b, xr j b l + ((ε l : ℕ) : K₀) ≠ 0 := by
        intro l _ h0
        have h1 := hLocal6 j b l (ε l) (hShiftMem2 j b l (ε l)) hb
        have h2 : (⟨_, hShiftMem2 j b l (ε l)⟩ : A) = 0 := Subtype.ext h0
        rw [h2, map_zero] at h1
        have h3 := hunit l
        rw [← h1, map_zero] at h3
        exact zero_ne_one h3
      have hε0 : ∀ l ∈ ω.Λ b, ε l = 0 := fun l hl => by rw [hΛ] at hl; simp at hl
      have hA : ∀ (s : Fin (d + 1)) (τ : Fin d → Fin (r + 1)), w ((R : F') * ((n j : F')⁻¹ ^ d *
          ∏ i, (∑ a, secantSlope (J s i) a * aeval (fun m => finiteBlockFiltration (j, m) / finiteBlockFiltration (j, b)) (ω.c a b (τ i))) *
            (if τ i ∈ ω.Λ b then 1 else finiteBlockFiltration (j, τ i) / finiteBlockFiltration (j, b) + ((ε (τ i) : ℕ) : F')))) ≤ 1 := by
        intro s τ
        rw [map_mul, hw, one_mul, map_mul, map_pow, map_inv₀, finite_place_eq_one_of_dvd w (hnR j) hw, inv_one,
          one_pow, one_mul, map_prod]
        refine Finset.prod_le_one₀ (fun i _ => apply_nonneg _ _) fun i _ => ?_
        rw [map_mul, if_neg (by rw [hΛ]; exact Finset.notMem_empty _), hunit, mul_one]
        refine finite_place_sum_le w _ _ zero_le_one fun a _ => ?_
        rw [map_mul]
        refine mul_le_one₀ (hint _ ((hDAux w).1 _ _)) (apply_nonneg _ _) ?_
        simpa using finite_place_mul_aeval_le_one w 1 (ω.c a b (τ i)) _
          (fun m => by rw [one_mul]; exact hint _ ((hDAux w).2.1 a b _ m)) hRatioLe20
      obtain ⟨τ, hτ⟩ := exists_finite_place_dominating_term (S := Fin (d + 1)) (Θ := Fin d → Fin (r + 1)) w (fun s => (R : F') * hNormLe9.val (f s)) _
        (fun τ => hNormLe9.val (hLabel fun i => xr j b (τ i) + ((ε (τ i) : ℕ) : K₀))) hA
        (fun s => by rw [hloc j b hb ε hε0 hε s, Finset.mul_sum]; exact Finset.sum_congr rfl fun τ _ => by ring)
      refine ⟨fun i => xr j b (τ i) + ((ε (τ i) : ℕ) : K₀), fun i => hNondeg8 _ _ _ _, fun s => hτ s,
        fun _ t => ?_⟩
      rw [hVal2 _ (hShiftMem2 _ _ _ _), hLocal6 _ _ _ _ _ hb]
      exact hunit _
    ·
      obtain ⟨b, -, hbmax⟩ := Finset.exists_max_image Finset.univ (fun b => w (finiteBlockFiltration (0, b))) Finset.univ_nonempty
      have hb : z (0, b) ≠ 0 := by
        intro h0
        have h1 := hbmax (o 0) (Finset.mem_univ _)
        rw [hzoNe, map_one, show finiteBlockFiltration (0, b) = 0 from Subtype.ext h0, map_zero] at h1
        linarith
      have hbF : finiteBlockFiltration (0, b) ≠ 0 := fun h => hb (congrArg Subtype.val h)
      have hwb : 0 < w (finiteBlockFiltration (0, b)) := lt_of_le_of_ne (apply_nonneg _ _) (Ne.symm ((map_ne_zero w).2 hbF))
      have hRatioLe20 : ∀ l, w (finiteBlockFiltration (0, l) / finiteBlockFiltration (0, b)) ≤ 1 := fun l => by
        rw [map_div₀, div_le_one hwb]; exact hbmax l (Finset.mem_univ _)
      obtain ⟨Q, hQ⟩ := hDAux8
      have hN0Ne2 : (n 0 : F') ≠ 0 := Nat.cast_ne_zero.2 (hy 0).1.ne'
      have hA : ∀ (s : Fin (d + 1)) (τ : Fin d → Fin (r + 1)), w ((R : F') * ((n 0 : F')⁻¹ ^ d *
          ∏ i, (∑ a, secantSlope (J s i) a * aeval (fun m => finiteBlockFiltration (0, m) / finiteBlockFiltration (0, b)) (ω.c a b (τ i))) *
            (if τ i ∈ ω.Λ b then 1 else finiteBlockFiltration (0, τ i) / finiteBlockFiltration (0, b) + ((branchChoice b (τ i) : ℕ) : F')))) ≤ 1 := by
        intro s τ
        set c : Fin d → F' := fun i => ∑ a, secantSlope (J s i) a * aeval (fun m => finiteBlockFiltration (0, m) / finiteBlockFiltration (0, b)) (ω.c a b (τ i))
        set g : Fin d → F' := fun i =>
          if τ i ∈ ω.Λ b then 1 else finiteBlockFiltration (0, τ i) / finiteBlockFiltration (0, b) + ((branchChoice b (τ i) : ℕ) : F')
        have heq : (R : F') * ((n 0 : F')⁻¹ ^ d * ∏ i, c i * g i) = Q * ∏ i, ((D₀ : F') ^ 2 * c i) * g i := by
          have hn : ((n 0 : F') ^ d) ≠ 0 := pow_ne_zero _ hN0Ne2
          rw [hQ, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Fin.prod_const]
          push_cast
          rw [pow_mul, inv_pow]
          calc _ = (Q : F') * ((D₀ : F') ^ 2) ^ d * ((n 0 : F') ^ d * ((n 0 : F') ^ d)⁻¹) *
                ((∏ i, c i) * ∏ i, g i) := by ring
            _ = _ := by rw [mul_inv_cancel₀ hn]; ring
        rw [heq, map_mul, map_prod]
        refine mul_le_one₀ (hEstimate20 w Q) (Finset.prod_nonneg fun i _ => apply_nonneg _ _)
          (Finset.prod_le_one₀ (fun i _ => apply_nonneg _ _) fun i _ => ?_)
        rw [map_mul]
        refine mul_le_one₀ ?_ (apply_nonneg _ _) ?_
        · simp only [c, Finset.mul_sum]
          refine finite_place_sum_le w _ _ zero_le_one fun a _ => ?_
          rw [show (D₀ : F') ^ 2 * (secantSlope (J s i) a * aeval (fun m => finiteBlockFiltration (0, m) / finiteBlockFiltration (0, b)) (ω.c a b (τ i))) =
            ((D₀ : F') * secantSlope (J s i) a) * ((D₀ : F') * aeval (fun m => finiteBlockFiltration (0, m) / finiteBlockFiltration (0, b)) (ω.c a b (τ i)))
            by ring, map_mul]
          exact mul_le_one₀ ((hDAux w).1 _ _) (apply_nonneg _ _)
            (finite_place_mul_aeval_le_one w _ _ _ (fun m => (hDAux w).2.1 a b _ m) hRatioLe20)
        · simp only [g]
          split_ifs
          · rw [map_one]
          · exact (FinitePlace.add_le w _ _).trans (max_le (hRatioLe20 _) (hEstimate20 w _))
      obtain ⟨τ, hτ⟩ := exists_finite_place_dominating_term (S := Fin (d + 1)) (Θ := Fin d → Fin (r + 1)) w (fun s => (R : F') * hNormLe9.val (f s)) _
        (fun τ => hNormLe9.val (hLabel fun i => xr 0 b (τ i) + ((branchChoice b (τ i) : ℕ) : K₀))) hA
        (fun s => by
          rw [hloc 0 b hb (branchChoice b) (hChoiceZeroOnLambda b) (hEpsLower b) s, Finset.mul_sum]
          exact Finset.sum_congr rfl fun τ _ => by ring)
      exact ⟨fun i => xr 0 b (τ i) + ((branchChoice b (τ i) : ℕ) : K₀), fun i => hNondeg8 _ _ _ _,
        fun s => hτ s, fun h => absurd h hw⟩
  refine h𝒢 hNormLe9 hFamilyMem4 (fun q => ?_) hinf hfin
  have h := A.algebraMap_mem q
  rw [eq_ratCast (algebraMap ℚ K₀) q] at h
  exact h

end SimultaneousNonintegrality

theorem simultaneous_nonintegrality : SimultaneousNonintegrality := by
  intro hGeneric13 k _ _ r ι ρ hρ ω E C _ _ _ _ _ _ _ N p n o y lam w hy hNonzero hinj hPreserves3 F hF T
  rcases N with _ | N
  · exact ⟨1, by simp, fun z _ _ _ => ⟨⊤, fun _ _ => trivial, fun j => j.elim0⟩⟩
  · exact SimultaneousNonintegrality.exists_nonintegrality_witness_poly hGeneric13 hρ ω n o y lam w hy hNonzero hinj hPreserves3 F T

end ArithmeticResults.LogCotangent2
