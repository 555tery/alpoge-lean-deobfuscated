/- Reading edition
Establishes specialisation identities for shifted ratios and reciprocal integers, then
expresses the specialised determinant using chart coefficients and logarithmic Jacobians.
-/

module
public import P.Consequences.L.LocalBoundsForSpecialisedChartCoefficients

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.CoordinateHeightReduction
open NumberField MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Vojta

section Values
variable {K F : Type} [Field K] [Field F] (z : RationalPoint2 K F)

theorem val_eq_phi_of_mem4 {x : K} (h : x ∈ z.A) : z.val x = z.φ ⟨x, h⟩ := dif_pos h

theorem val_zero2 : z.val 0 = 0 := by
  rw [val_eq_phi_of_mem4 z (zero_mem _)]; exact map_zero z.φ

theorem mem_and_val_add {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x + y) = z.val x + z.val y := by
  rw [val_eq_phi_of_mem4 z (add_mem hx hy), val_eq_phi_of_mem4 z hx, val_eq_phi_of_mem4 z hy, ← map_add]; rfl

theorem mem_and_val_mul {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  rw [val_eq_phi_of_mem4 z (mul_mem hx hy), val_eq_phi_of_mem4 z hx, val_eq_phi_of_mem4 z hy, ← map_mul]; rfl

theorem val_nat_cast4 (k : ℕ) : z.val (k : K) = k := by
  have hk : (⟨(k : K), natCast_mem _ k⟩ : z.A) = (k : z.A) := Subtype.ext (by simp)
  rw [val_eq_phi_of_mem4 z (natCast_mem _ k), hk, map_natCast]

theorem val_one2 : z.val 1 = 1 := by simpa using val_nat_cast4 z 1

theorem val_sum {ι : Type} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, f i ∈ z.A) :
    z.val (∑ i ∈ s, f i) = ∑ i ∈ s, z.val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using val_zero2 z
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      mem_and_val_add z (h i (Finset.mem_insert_self _ _)) (sum_mem fun t ht => h t (Finset.mem_insert_of_mem ht)),
      ih fun t ht => h t (Finset.mem_insert_of_mem ht)]

theorem val_prod {ι : Type} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, f i ∈ z.A) :
    z.val (∏ i ∈ s, f i) = ∏ i ∈ s, z.val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using val_one2 z
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi,
      mem_and_val_mul z (h i (Finset.mem_insert_self _ _)) (prod_mem fun t ht => h t (Finset.mem_insert_of_mem ht)),
      ih fun t ht => h t (Finset.mem_insert_of_mem ht)]

theorem val_pow2 {x : K} (hx : x ∈ z.A) (k : ℕ) : z.val (x ^ k) = z.val x ^ k := by
  simpa using val_prod z (Finset.univ : Finset (Fin k)) (fun _ => x) fun _ _ => hx

theorem val_inv_natCast [CharZero F] (k : ℕ) (hk : 0 < k) (h : (k : K)⁻¹ ∈ z.A) : z.val ((k : K)⁻¹) = (k : F)⁻¹ := by
  have hK : (k : K) ≠ 0 := by
    intro h0
    have := congrArg z.val h0
    rw [val_nat_cast4, val_zero2] at this
    exact (Nat.cast_ne_zero.2 hk.ne') this
  have h1 := mem_and_val_mul z (natCast_mem _ k) h
  rw [mul_inv_cancel₀ hK, val_one2, val_nat_cast4] at h1
  exact (eq_inv_of_mul_eq_one_right h1.symm)

end Values

theorem exists_uniform_finite_place_bound {F : Type} [Field F] [NumberField F] (w : FinitePlace F) {Θ ι : Type} [Fintype Θ]
    [Nonempty Θ] (f : ι → F) (a : ι → Θ → F) (L : Θ → F) (B : ℝ) (hB : 0 ≤ B) (ha : ∀ s θ, w (a s θ) ≤ B)
    (hf : ∀ s, f s = ∑ θ, a s θ * L θ) : ∃ θ, ∀ s, w (f s) ≤ B * w (L θ) := by
  obtain ⟨thetaZero, -, hθ₀⟩ := Finset.exists_max_image Finset.univ (fun θ => w (L θ)) Finset.univ_nonempty
  refine ⟨thetaZero, fun s => ?_⟩
  rw [hf s]
  refine SimultaneousNonintegrality.finite_place_sum_le w _ _ (mul_nonneg hB (apply_nonneg w _)) fun θ _ => ?_
  rw [map_mul]
  exact mul_le_mul (ha s θ) (hθ₀ θ (Finset.mem_univ _)) (apply_nonneg w _) hB

variable (S : ProductCompatibility) {C : Type} [Field C] [CharZero C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C]
  {N p : ℕ} (θ : S.k) (lam : Fin p × Fin S.ω.g → S.E) (y : Fin N × Fin (S.r + 1) → C)

open Classical in
theorem shifted_ratio_mem_aux_coordinates (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (n : Fin N → ℕ) {d : ℕ}
    (shiftDerivation : Basis (Fin d) (gen (coordinateGenerators θ lam y)) (Derivation ℚ (gen
        (coordinateGenerators θ lam y)) (gen (coordinateGenerators θ lam y))))
    (j : Fin N) (b l : Fin (S.r + 1)) (ε : Fin 2) : shiftedChartRatio2 S θ lam y j b l ε ∈
        specialisationGenerators S θ lam y hθ n shiftDerivation := by
  simp only [specialisationGenerators, shiftedChartRatios, Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Finset.mem_image.2 ⟨(j, b, l, ε), Finset.mem_univ _, rfl⟩)))))

open Classical in
theorem chart_coeff_mem_aux_coordinates (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (n : Fin N → ℕ) {d : ℕ}
    (shiftDerivation : Basis (Fin d) (gen (coordinateGenerators θ lam y)) (Derivation ℚ (gen
        (coordinateGenerators θ lam y)) (gen (coordinateGenerators θ lam y))))
    (j : Fin N) (b : Fin (S.r + 1)) (i : Fin p) (l : Fin (S.r + 1)) :
    chartCoeff S θ lam y hθ j b i l ∈ specialisationGenerators S θ lam y hθ n shiftDerivation := by
  simp only [specialisationGenerators, Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Finset.mem_image.2 ⟨(j, b, i, l), Finset.mem_univ _, rfl⟩)))))

open Classical in
theorem inv_natCast_mem_aux_coordinates (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (n : Fin N → ℕ) {d : ℕ}
    (shiftDerivation : Basis (Fin d) (gen (coordinateGenerators θ lam y)) (Derivation ℚ (gen
        (coordinateGenerators θ lam y)) (gen (coordinateGenerators θ lam y))))
    (j : Fin N) : ((n j : gen (coordinateGenerators θ lam y)))⁻¹ ∈ specialisationGenerators S θ lam y hθ n shiftDerivation := by
  simp only [specialisationGenerators, Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inr (Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩))))

open Classical in
theorem mem_frames_and_log_jacobian_mem (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (n : Fin N → ℕ) {d : ℕ}
    (shiftDerivation : Basis (Fin d) (gen (coordinateGenerators θ lam y)) (Derivation ℚ (gen
        (coordinateGenerators θ lam y)) (gen (coordinateGenerators θ lam y))))
    (β : Fin d → gen (coordinateGenerators θ lam y)) (hβ : ∀ i, β i ∈ shiftedChartRatios S θ lam y)
    (h0 : frameLogJacobian3 S θ lam y shiftDerivation β ≠ 0) : β ∈ frames S θ lam y shiftDerivation ∧
      frameLogJacobian3 S θ lam y shiftDerivation β ∈ specialisationGenerators S θ lam y hθ n shiftDerivation := by
  have hF : β ∈ frames S θ lam y shiftDerivation := Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 hβ, h0⟩
  refine ⟨hF, ?_⟩
  simp only [specialisationGenerators, Finset.mem_union]
  exact Or.inr (Finset.mem_image.2 ⟨β, hF, rfl⟩)

theorem val_shifted_chart_ratio2 (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (n : Fin N → ℕ) {d : ℕ}
    (shiftDerivation : Basis (Fin d) (gen (coordinateGenerators θ lam y)) (Derivation ℚ (gen
        (coordinateGenerators θ lam y)) (gen (coordinateGenerators θ lam y))))
    {F : Type} [Field F] (z : RationalPoint2 (gen (coordinateGenerators θ lam y)) F) (hA :
        ∀ t ∈ specialisationGenerators S θ lam y hθ n shiftDerivation, t ∈ z.A)
    (hx : ∀ b, pairCoords (coordinateGenerators θ lam y) b ∈ z.A) (j : Fin N) (b l : Fin (S.r + 1)) (ε : Fin 2)
    (hb : z.val (trivialAbelianVariety S θ lam y j b) ≠ 0) :
    z.val (shiftedChartRatio2 S θ lam y j b l ε) =
      z.val (trivialAbelianVariety S θ lam y j l) / z.val (trivialAbelianVariety S θ lam y j b) + ((ε : ℕ) : F) := by
  have hAAux6 := hA _ (shifted_ratio_mem_aux_coordinates S θ lam y hθ n shiftDerivation j b l ε)
  have hLabelBound := coordinate_mem_local_ring S θ lam y z hx j l
  have hpb := coordinate_mem_local_ring S θ lam y z hx j b
  have hyb : trivialAbelianVariety S θ lam y j b ≠ 0 := fun h0 => hb (by rw [h0, val_zero2])
  have hq : shiftedChartRatio2 S θ lam y j b l ε - ((ε : ℕ) : gen (coordinateGenerators θ lam y)) ∈ z.A :=
      sub_mem hAAux6 (natCast_mem _ _)
  have hK : (shiftedChartRatio2 S θ lam y j b l ε - ((ε : ℕ) : gen (coordinateGenerators θ lam y))) *
      trivialAbelianVariety S θ lam y j b =
      trivialAbelianVariety S θ lam y j l := by
    simp [shiftedChartRatio2, div_mul_cancel₀ _ hyb]
  have h1 := mem_and_val_mul z hq hpb
  rw [hK] at h1
  have h2 : z.val (shiftedChartRatio2 S θ lam y j b l ε) =
      z.val (shiftedChartRatio2 S θ lam y j b l ε - ((ε : ℕ) : gen (coordinateGenerators θ lam y))) + ((ε : ℕ) : F) := by
    rw [← val_nat_cast4 z (K := gen (coordinateGenerators θ lam y)) (ε : ℕ), ← mem_and_val_add z hq (natCast_mem _ _), sub_add_cancel]
  rw [h2, h1, mul_div_cancel_right₀ _ hb]

open Classical in
theorem val_shifted_determinant_expansion (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (n : Fin N → ℕ) (o : Fin N → Fin (S.r + 1))
    (w : Derivation S.E C C → Fin p → C)
    (hy : ∀ j, 0 < n j ∧ S.ω.InChart2 (o j) (fun l => y (j, l)) ∧ ∀ (D : Derivation S.E C C) i,
      ∑ b, lam (i, b) • S.ω.value2 b (o j) (fun l => y (j, l)) D = n j • w D i)
    (j₀ : Fin N) {d : ℕ}
    (shiftDerivation : Basis (Fin d) (gen (coordinateGenerators θ lam y)) (Derivation ℚ (gen
        (coordinateGenerators θ lam y)) (gen (coordinateGenerators θ lam y))))
    (J : Fin d → Fin p) {F : Type} [Field F] [CharZero F] (z : RationalPoint2 (gen (coordinateGenerators θ lam y)) F)
    (hA : ∀ t ∈ specialisationGenerators S θ lam y hθ n shiftDerivation, t ∈ z.A) (j : Fin N) (b : Fin (S.r + 1))
    (hb : z.val (trivialAbelianVariety S θ lam y j b) ≠ 0) (ε : Fin (S.r + 1) → Fin 2) (hε0 : ∀ l ∈ S.ω.Λ b, ε l = 0)
    (hε : ∀ l ∉ S.ω.Λ b, z.val (shiftedChartRatio2 S θ lam y j b l (ε l)) ≠ 0) :
    z.val (selectedRowDet S θ lam y hθ n o j₀ shiftDerivation J) = ∑ τ : Fin d → Fin (S.r + 1),
      ((n j : F)⁻¹ ^ d * ∏ i, z.val (chartCoeff S θ lam y hθ j b (J i) (τ i)) *
        (if τ i ∈ S.ω.Λ b then 1 else z.val (shiftedChartRatio2 S θ lam y j b (τ i) (ε (τ i))))) *
        z.val (frameLogJacobian3 S θ lam y shiftDerivation fun i => shiftedChartRatio2 S θ lam y j b (τ i) (ε (τ i))) := by
  have hyb : y (j, b) ≠ 0 := fun h0 => hb (by
    rw [show trivialAbelianVariety S θ lam y j b = 0 from Subtype.ext h0, val_zero2])
  have hEpsSmall4 : ∀ l ∉ S.ω.Λ b, shiftedChartRatio2 S θ lam y j b l (ε l) ≠ 0 := fun l hl h0 => hε l hl (by rw [h0, val_zero2])
  rw [shifted_determinant_expansion2 S θ lam y hθ n o w hy j₀ shiftDerivation J j b hyb ε hε0 hEpsSmall4]
  have hc : ∀ i l, chartCoeff S θ lam y hθ j b i l ∈ z.A := fun i l =>
    hA _ (chart_coeff_mem_aux_coordinates S θ lam y hθ n shiftDerivation j b i l)
  have hg : ∀ l, (if l ∈ S.ω.Λ b then 1 else shiftedChartRatio2 S θ lam y j b l (ε l)) ∈ z.A := by
    intro l
    split_ifs
    · exact one_mem _
    · exact hA _ (shifted_ratio_mem_aux_coordinates S θ lam y hθ n shiftDerivation j b l (ε l))
  have hgEq : ∀ l, z.val (if l ∈ S.ω.Λ b then 1 else shiftedChartRatio2 S θ lam y j b l (ε l)) =
      if l ∈ S.ω.Λ b then 1 else z.val (shiftedChartRatio2 S θ lam y j b l (ε l)) := by
    intro l
    split_ifs
    · exact val_one2 z
    · rfl
  have hlj : ∀ τ : Fin d → Fin (S.r + 1),
      frameLogJacobian3 S θ lam y shiftDerivation (fun i => shiftedChartRatio2 S θ lam y j b (τ i) (ε (τ i))) ∈ z.A := by
    intro τ
    by_cases h0 : frameLogJacobian3 S θ lam y shiftDerivation (fun i => shiftedChartRatio2 S θ lam y j b (τ i) (ε (τ i))) = 0
    · rw [h0]; exact zero_mem _
    · exact hA _ (mem_frames_and_log_jacobian_mem S θ lam y hθ n shiftDerivation _
        (fun i => Finset.mem_image.2 ⟨(j, b, τ i, ε (τ i)), Finset.mem_univ _, rfl⟩) h0).2
  have hinv := hA _ (inv_natCast_mem_aux_coordinates S θ lam y hθ n shiftDerivation j)
  have hp : ∀ τ : Fin d → Fin (S.r + 1), ∏ i, chartCoeff S θ lam y hθ j b (J i) (τ i) *
      (if τ i ∈ S.ω.Λ b then 1 else shiftedChartRatio2 S θ lam y j b (τ i) (ε (τ i))) ∈ z.A := fun τ =>
    prod_mem fun i _ => mul_mem (hc _ _) (hg _)
  have hPointwise : ∀ τ : Fin d → Fin (S.r + 1), (∏ i, chartCoeff S θ lam y hθ j b (J i) (τ i) *
      (if τ i ∈ S.ω.Λ b then 1 else shiftedChartRatio2 S θ lam y j b (τ i) (ε (τ i)))) *
      frameLogJacobian3 S θ lam y shiftDerivation (fun i => shiftedChartRatio2 S θ lam y j b (τ i) (ε (τ i))) ∈ z.A := fun τ =>
    mul_mem (hp τ) (hlj τ)
  rw [mem_and_val_mul z (pow_mem hinv _) (sum_mem fun τ _ => hPointwise τ), val_pow2 z hinv,
    val_inv_natCast z _ (hy j).1 hinv, val_sum z _ _ fun τ _ => hPointwise τ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [mem_and_val_mul z (hp τ) (hlj τ), val_prod z _ _ fun i _ => mul_mem (hc _ _) (hg _)]
  rw [Finset.prod_congr rfl fun i _ => by rw [mem_and_val_mul z (hc _ _) (hg _), hgEq]]
  ring

end ArithmeticResults.LogCotangent2.CoordinateHeightReduction
