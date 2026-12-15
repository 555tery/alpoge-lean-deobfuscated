/- Reading edition
Combines discriminant and height estimates with subfield descent to bound distinct
parameter values, then controls the resulting point count by an iterate of the growth
function.
-/

module
public import P.Consequences.C.CurvesProofDependencyStatements
public import P.Consequences.F.FixedDegreePointBoundReduction

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2
open NumberField Module Polynomial IntermediateField StatementData ArithmeticCore.V.Vojta ArithmeticResults.RelativeHeightBounds

namespace ExplicitCurvePointBoundReduction

private theorem image_encard_le_of_finite_subsets {α β : Type} (f : α → β) {A : Set α} {B : ℕ}
    (h : ∀ P ⊆ A, P.Finite → (f '' P).encard ≤ B) : (f '' A).encard ≤ B := by
  by_contra hlt
  have hk : ((B + 1 : ℕ) : ℕ∞) ≤ (f '' A).encard := by
    push_cast
    exact Order.add_one_le_of_lt (not_le.mp hlt)
  obtain ⟨X, hX, hXCard⟩ := Set.exists_subset_encard_eq hk
  have hXFinite : X.Finite := Set.finite_of_encard_eq_coe hXCard
  obtain ⟨P, hPSub, hPf, hImageEq⟩ := Set.exists_subset_image_finite_and.1 ⟨X, hX, hXFinite, rfl⟩
  have := h P hPSub hPf
  rw [← hImageEq, hXCard] at this
  norm_cast at this
  omega

private theorem add_two_sq_le_growth3 {G : ℕ → ℕ} (hG : Good G) (x : ℕ) : (x + 2) ^ 2 ≤ G x :=
  (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 x)

private theorem self_le_growth {G : ℕ → ℕ} (hG : Good G) (x : ℕ) : x ≤ G x := by
  have := add_two_sq_le_growth3 hG x
  nlinarith

private theorem iterate_mono_both {G : ℕ → ℕ} (hG : Good G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤
    b') :
    G^[i] b ≤ G^[j] b' := by
  refine ((hG.1.iterate i) hb).trans ?_
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [add_comm, Function.iterate_add_apply]
  exact Function.id_le_iterate_of_id_le (fun x => self_le_growth hG x) m _

private theorem le_iterate_of_le_of_le3 {G : ℕ → ℕ} (hG : Good G) {i j b x : ℕ} (hx : x ≤ G^[i] b) (hij :
    i ≤ j) :
    x ≤ G^[j] b :=
  hx.trans (iterate_mono_both hG hij le_rfl)

private theorem add_le_iterate_succ5 {G : ℕ → ℕ} (hG : Good G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤
    G^[i] b) :
    x + y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  have := add_two_sq_le_growth3 hG (G^[i] b)
  nlinarith

private theorem mul_le_iterate_succ6 {G : ℕ → ℕ} (hG : Good G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤
    G^[i] b) :
    x * y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  have := add_two_sq_le_growth3 hG (G^[i] b)
  have := Nat.mul_le_mul hx hy
  nlinarith

private theorem apply_le_iterate_succ3 {G : ℕ → ℕ} (hG : Good G) {i b x : ℕ} (hx : x ≤ G^[i] b) :
    G x ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact hG.1 hx

private theorem le_growth_iterate_one_of_le_four {G : ℕ → ℕ} (hG : Good G) {x : ℕ} (b : ℕ) (hx : x ≤ 4) : x ≤ G^[1]
    b := by
  have := add_two_sq_le_growth3 hG b
  have h4 : 2 ^ 2 ≤ (b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  simp only [Function.iterate_one]
  omega

private theorem height_add_sigma_explicit_bound {a e c κ h σ m w u E₁ p : ℝ} (ha : 0 ≤ a) (he : 0 ≤ e)
    (hh : 0 ≤ h) (hσ : 0 ≤ σ) (hm0 : 0 ≤ m) (hw : 4 * (a + 2) * a * w ≤ 1 + h + σ)
    (hm : m ≤ w + e) (hκ : 4 * (a + 2) ^ 2 ≤ κ) (hu : u * κ = a * (1 + h + m) + h) (hE : E₁ = u + a
        * m + c)
    (hPoint4 : σ ≤ a * h + E₁) (hCongr3 : h ≤ p + 1) (hp : p ≤ E₁) :
    h + σ ≤ 1 + 2 * (a * e + (a + 2) * (a * e + c) + a + 1) := by
  have hKappaPos : 0 < κ := by nlinarith
  have haw : a * w ≤ 1 + h + σ := by nlinarith
  have hH : a * (1 + h + m) + h ≤ (a + 2) * (1 + h + σ) + a * e := by
    nlinarith [mul_le_mul_of_nonneg_left hm ha]
  have hu0 : 0 ≤ u := by
    by_contra hneg
    have : u * κ < 0 := mul_neg_of_neg_of_pos (not_le.mp hneg) hKappaPos
    nlinarith [mul_nonneg ha hm0]
  have h1 : (a + 2) * u * (4 * (a + 2) ^ 2) ≤ (a + 2) * u * κ :=
    mul_le_mul_of_nonneg_left hκ (by positivity)
  have h2 : (a + 2) * u * κ = (a + 2) * (a * (1 + h + m) + h) := by rw [mul_assoc, hu]
  have h3 : (a + 2) * (a * (1 + h + m) + h) ≤ (a + 2) * ((a + 2) * (1 + h + σ) + a * e) :=
    mul_le_mul_of_nonneg_left hH (by linarith)
  have h4 : (a + 2) * (a * e) ≤ 4 * (a + 2) ^ 2 * (a * e) :=
    mul_le_mul_of_nonneg_right (by nlinarith) (mul_nonneg ha he)
  have hu' : (a + 2) * u ≤ (1 + h + σ) / 4 + a * e := by
    by_contra hlt
    have h5 := mul_lt_mul_of_pos_right (not_le.mp hlt) (by positivity : (0 : ℝ) < 4 * (a + 2) ^ 2)
    nlinarith
  have hProductQuarter : (a + 2) * (a * w) ≤ (1 + h + σ) / 4 := by nlinarith
  have hScaledLe : (a + 2) * E₁ ≤ (a + 2) * u + (a + 2) * (a * w) + (a + 2) * (a * e + c) := by
    rw [hE]
    nlinarith [mul_le_mul_of_nonneg_left hm ha]
  have hHLe : (a + 1) * h ≤ (a + 1) * (E₁ + 1) := mul_le_mul_of_nonneg_left (by linarith) (by
      linarith)
  nlinarith


private def growthAtModelDegreeBound (G : ℕ → ℕ) (g : ℕ) : ℕ := G (modelDegreeBound g)

private def heightScale3 (G : ℕ → ℕ) (g : ℕ) : ℕ := 4 * (growthAtModelDegreeBound G g + 2) ^ 2

private def discriminantScale (G : ℕ → ℕ) (g k : ℕ) : ℕ :=
  G (modelDegreeBound g + heightScale3 G g + k) + 4 * (growthAtModelDegreeBound G g + 2) * growthAtModelDegreeBound G g * G k

private def heightSumBound (G : ℕ → ℕ) (g k : ℕ) : ℕ :=
  1 + 2 * (growthAtModelDegreeBound G g * G (discriminantScale G g k) +
    (growthAtModelDegreeBound G g + 2) * (growthAtModelDegreeBound G g * G (discriminantScale G g k) + G (modelDegreeBound g + heightScale3 G
        g)) +
      growthAtModelDegreeBound G g + 1)

private def coordinateHeightBound (G : ℕ → ℕ) (g k : ℕ) : ℕ :=
  growthAtModelDegreeBound G g * (1 + G k) * (1 + heightSumBound G g k) + growthAtModelDegreeBound G g * G (discriminantScale G g k)

private def subfieldCountBound (G : ℕ → ℕ) (g k : ℕ) : ℕ :=
  G (modelDegreeBound g) + (G (modelDegreeBound g + G (discriminantScale G g k)) +
    (G (modelDegreeBound g + heightScale3 G g + G (discriminantScale G g k)) + G (k + coordinateHeightBound G g k)))

private theorem scaled_ratio_mul_le {a c γ X : ℝ} (hγ : 0 < γ) (hX : 0 ≤ X) (h : 4 * (a + 2) * a * c ≤
    γ) :
    4 * (a + 2) * a * (c * X / γ) ≤ X := by
  rw [mul_div_assoc', div_le_iff₀ hγ]
  nlinarith [mul_le_mul_of_nonneg_right h hX]

private theorem max_zero_div_add_le {L c X γ e : ℝ} (hγ : 0 < γ) (hConstLe : 0 ≤ c * X) (he : 0 ≤ e)
    (hL : L ≤ c * X) : max 0 (L / γ + e) ≤ c * X / γ + e :=
  max_le (by positivity) (by linarith [div_le_div_of_nonneg_right hL hγ.le])

private theorem coordinate_height_le_of_sum_bound {a c e h σ m M : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hσ : 0 ≤ σ)
    (hm : m ≤ c * (1 + h + σ) + e) (hM : h + σ ≤ M) : a * (1 + h + m) ≤ a * (1 + c) * (1 + M) + a *
        e := by
  have e0 : c * (1 + h + σ) ≤ c * (1 + M) := mul_le_mul_of_nonneg_left (by linarith) hc
  have e1 : 1 + h + m ≤ (1 + c) * (1 + M) + e := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left e1 ha]

private theorem encard_bound_of_discriminant_estimate {G : ℕ → ℕ} (hG : Good G) (hW : DiscriminantAndHeightCountBound G) (hK : SmallModelAndPointExistence G)
    (hB : BoundedDegreeDenseHeightBound G) {g : ℕ} (hg : 2 ≤ g) {E K₀ : Type} [Field E] [NumberField E] [Field K₀]
    [Algebra E K₀] (G₁ : E[X][X]) (t₀ y₀ : K₀) (hK₀ : IsCurveFunctionField E K₀) (hg₀ : genus2 E K₀ = g)
    (hm₀ : importedIsModel G₁ t₀ y₀) (hIndexWeightEq : DegreeLe2 G₁ (modelDegreeBound g)) {σ : ℝ} (hσ : 0 ≤ σ)
    (hLBound3 : Real.log |(discr E : ℝ)| ≤ G (finrank ℚ E) * (1 + height2 G₁ + σ))
    (hBelowFind : ∀ (P : E[X][X]) (t' y' : K₀), importedIsModel P t' y' → DegreeLe2 P (modelDegreeBound g) →
      height2 G₁ ≤ height2 P + 1) :
    ((fun O => residueValue O t₀) '' {O : points2 E K₀ | σ ≤ ht (residueValue O t₀) + ht (residueValue O y₀) ∧
      ht (residueValue O t₀) + ht (residueValue O y₀) ≤ G (modelDegreeBound g) * (1 + height2 G₁ +
        max 0 (Real.log |(discr E : ℝ)| / ((discriminantScale G g (finrank ℚ E) : ℝ) + 1) +
          G (discriminantScale G g (finrank ℚ E))))}).encard ≤
      ((G (modelDegreeBound g + heightScale3 G g + G (discriminantScale G g (finrank ℚ E))) +
        G (finrank ℚ E + coordinateHeightBound G g (finrank ℚ E)) : ℕ) : ℕ∞) := by
  set n := modelDegreeBound g with hn
  set k := finrank ℚ E with hk
  set a := G n with ha
  set c := G k with hc
  set k' := heightScale3 G g with hk'
  set g' := discriminantScale G g k with hg'
  set e := G g' with he
  set gNK := G (n + k') with hParamEq7
  set h := height2 G₁ with hDef2
  have h0 : 0 ≤ h := FixedDegreePointBoundReduction.height_nonneg16 G₁
  have hPowLe : n + k' + k ≤ g' := (self_le_growth hG _).trans (Nat.le_add_right _ _)
  have hKLeG : k ≤ g' := by omega
  have hAuxLeG : gNK ≤ g' := (hG.1 (by omega : n + k' ≤ n + k' + k)).trans (Nat.le_add_right _ _)
  have hgg : 4 * (a + 2) * a * c ≤ g' := Nat.le_add_left _ _
  set L := Real.log |(discr E : ℝ)| with hLDef
  set m := max 0 (L / ((g' : ℝ) + 1) + (e : ℝ)) with hmDef
  have hm0 : 0 ≤ m := le_max_left _ _
  set Λ₀ := (a : ℝ) * (1 + h + m) with hLambdaLe
  set Small := {O : points2 E K₀ | σ ≤ ht (residueValue O t₀) + ht (residueValue O y₀) ∧
    ht (residueValue O t₀) + ht (residueValue O y₀) ≤ Λ₀} with hInvariant
  by_cases hN : ((G (n + k' + e)) : ℕ∞) < Small.encard
  · have hLambdaNonneg : 0 ≤ Λ₀ := mul_nonneg (Nat.cast_nonneg _) (by linarith)
    set H := Λ₀ + h with hH
    set E₁ := H / ((k' : ℝ) + 1) + (a : ℝ) * m + (gNK : ℝ) with hWithin
    obtain ⟨⟨P', t', y', hPPrimeMonic, hPCoeff, hPPrimeSpec⟩, O, hTerm, hO⟩ := hK G (fun g d => d ≤ g)
      (fun g _ L => L / (g + 1) + G g) hB E K₀ G₁ t₀ y₀ n k' g' H E₁ Small hK₀ (by rw [hg₀]; exact
          hg) hm₀ hIndexWeightEq
      (by linarith) (fun O hO => by linarith [hO.2, FixedDegreePointBoundReduction.ht_nonneg (residueValue O y₀)]) hAuxLeG
          hKLeG hN le_rfl
    rw [hg₀] at hPCoeff
    have hMinApp := hBelowFind P' t' y' hPPrimeMonic hPCoeff
    have hX : 0 ≤ 1 + h + σ := by linarith
    have hγ : (0 : ℝ) < (g' : ℝ) + 1 := by positivity
    have hgg' : 4 * ((a : ℝ) + 2) * a * c ≤ (g' : ℝ) + 1 := by
      have : ((4 * (a + 2) * a * c : ℕ) : ℝ) ≤ g' := by exact_mod_cast hgg
      push_cast at this
      linarith
    have hConstLe : (0 : ℝ) ≤ c * (1 + h + σ) := mul_nonneg (Nat.cast_nonneg _) hX
    have hw := scaled_ratio_mul_le hγ hX hgg'
    have hmw : m ≤ c * (1 + h + σ) / ((g' : ℝ) + 1) + e :=
      max_zero_div_add_le hγ hConstLe (Nat.cast_nonneg _) hLBound3
    have hκ : 4 * ((a : ℝ) + 2) ^ 2 ≤ (k' : ℝ) + 1 := by
      have : (k' : ℝ) = 4 * ((a : ℝ) + 2) ^ 2 := by simp [hk', heightScale3, growthAtModelDegreeBound, ha, hn]
      linarith
    have hu : H / ((k' : ℝ) + 1) * ((k' : ℝ) + 1) = a * (1 + h + m) + h :=
      div_mul_cancel₀ _ (by positivity)
    have hsum := height_add_sigma_explicit_bound (e := (e : ℝ)) (c := (gNK : ℝ)) (Nat.cast_nonneg a) (Nat.cast_nonneg
        e)
      h0 hσ hm0 hw hmw hκ hu rfl (by linarith [hTerm.1]) hMinApp hPPrimeSpec
    have hM : h + σ ≤ heightSumBound G g k := by
      have : (heightSumBound G g k : ℝ) = 1 + 2 * (a * e + (a + 2) * (a * e + gNK) + a + 1) := by
        simp [heightSumBound, growthAtModelDegreeBound, ha, he, hParamEq7, hk', hg', hn]
      linarith
    have hm' : m ≤ c * (1 + h + σ) + e := by
      have : c * (1 + h + σ) / ((g' : ℝ) + 1) ≤ c * (1 + h + σ) :=
        div_le_self hConstLe (by linarith [(Nat.cast_nonneg g' : (0 : ℝ) ≤ g')])
      linarith
    have hΛ : Λ₀ ≤ coordinateHeightBound G g k := by
      have hCoordEq : (coordinateHeightBound G g k : ℝ) = a * (1 + c) * (1 + heightSumBound G g k) + a * e := by
        simp [coordinateHeightBound, growthAtModelDegreeBound, ha, hc, he, hg', hn]
      rw [hCoordEq]
      exact coordinate_height_le_of_sum_bound (Nat.cast_nonneg _) (Nat.cast_nonneg _) hσ hm' hM
    have hsub : (fun O => residueValue O t₀) '' Small ⊆ {x : E | ht x ≤ (coordinateHeightBound G g k : ℕ)} := by
      rintro _ ⟨O, hO, rfl⟩
      change ht (residueValue O t₀) ≤ _
      linarith [hO.2, FixedDegreePointBoundReduction.ht_nonneg (residueValue O y₀)]
    refine (Set.encard_le_encard hsub).trans (((hW E).2 _).trans ?_)
    exact_mod_cast Nat.le_add_left _ _
  · refine (Set.encard_image_le _ _).trans ((not_lt.mp hN).trans ?_)
    exact_mod_cast Nat.le_add_right _ _

private theorem parameter_image_bound_over_adjoin {G : ℕ → ℕ} (hG : Good G) (hF : NumberFieldHeightFacts) (hW :
    DiscriminantAndHeightCountBound G)
    (hSub : NumberFieldDescentModel G) (hL : LargeHeightPointCountBound G) (hK : SmallModelAndPointExistence G) (hB : BoundedDegreeDenseHeightBound G) {g : ℕ}
        (hg : 2 ≤ g)
    {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] (G₀ : F[X][X]) (t y : K) (T :
        Set F) (σ : ℝ)
    (Q : Set (points2 F K)) (hKc : IsCurveFunctionField F K) (hGrowthBound7 : genus2 F K = g) (hm : importedIsModel G₀ t y)
    (hd : DegreeLe2 G₀ (modelDegreeBound g))
    (hBelowFind : ∀ (P : F[X][X]) (t' y' : K), importedIsModel P t' y' → DegreeLe2 P (modelDegreeBound g) →
      height2 G₀ ≤ height2 P + 1)
    (hσ : 0 ≤ σ) (hT : ∀ x ∈ T, ht x ≤ height2 G₀ + σ) (hCoeffBound : ∀ i j, (G₀.coeff i).coeff j ∈ adjoin
        ℚ T)
    (hQ : ∀ O ∈ Q, residueValue O t ∈ adjoin ℚ T ∧ residueValue O y ∈ adjoin ℚ T ∧ σ ≤ ht (residueValue O t) + ht (residueValue
        O y)) :
    ((fun O => residueValue O t) '' Q).encard ≤ subfieldCountBound G g (finrank ℚ (adjoin ℚ T)) := by
  set E := adjoin ℚ T
  set f : E →+* F := algebraMap E F with hf
  have h3 : ∀ x : E, ht (f x) = ht x := hF.2.2 E F f
  obtain ⟨G₁, hG₁⟩ := FixedDegreePointBoundReduction.exists_preimage_exactWeight E G₀ hCoeffBound
  have hCongr3 : importedIsModel (G₁.map (mapRingHom (algebraMap E F))) t y := by rw [hG₁]; exact hm
  have hIndexWeightEq : DegreeLe2 G₁ (modelDegreeBound g) :=
    (FixedDegreePointBoundReduction.degree_le_map_iff f G₁ _).1 (by rw [hG₁]; exact hd)
  have hh₁ : height2 G₁ = height2 G₀ := by rw [← hG₁, FixedDegreePointBoundReduction.family_height_map_eq f h3]
  obtain ⟨K₀, _, _, t₀, y₀, B, hK₀, hm₀, hgen, hBc, hModelAux, hValLift⟩ :=
    hSub E F K G₁ t y (modelDegreeBound g) hKc hIndexWeightEq hCongr3
  have hg₀ : genus2 E K₀ = g := hgen.trans hGrowthBound7
  have h2 : 2 ≤ genus2 E K₀ := by rw [hg₀]; exact hg
  have hLBound3 : Real.log |(discr E : ℝ)| ≤ G (finrank ℚ E) * (1 + height2 G₁ + σ) := by
    have := (hW E).1 (((↑) : E → F) ⁻¹' T) (height2 G₀ + σ) (FixedDegreePointBoundReduction.adjoin_preimage_coe_eq_top
        T)
      (by linarith [FixedDegreePointBoundReduction.height_nonneg16 G₀]) fun x hx => by rw [← h3 x]; exact hT _ hx
    rw [hh₁]
    linarith
  have hModelBound : ∀ (P : E[X][X]) (t' y' : K₀), importedIsModel P t' y' → DegreeLe2 P (modelDegreeBound g) →
      height2 G₁ ≤ height2 P + 1 := by
    intro P t' y' hP hDeg
    obtain ⟨t'', y'', hModelSpec⟩ := hModelAux P t' y' hP
    have := hBelowFind _ t'' y'' hModelSpec ((FixedDegreePointBoundReduction.degree_le_map_iff f P _).2 hDeg)
    rwa [FixedDegreePointBoundReduction.family_height_map_eq f h3, ← hh₁] at this
  have hPowLe : modelDegreeBound g + heightScale3 G g + finrank ℚ E ≤ discriminantScale G g (finrank ℚ E) :=
    (self_le_growth hG _).trans (Nat.le_add_right _ _)
  have hGLeScale : G (modelDegreeBound g) ≤ discriminantScale G g (finrank ℚ E) :=
    (hG.1 (by omega)).trans (Nat.le_add_right _ _)
  have hMainBound := encard_bound_of_discriminant_estimate hG hW hK hB hg G₁ t₀ y₀ hK₀ hg₀ hm₀ hIndexWeightEq hσ hLBound3 hModelBound
  have hEstimate4 := hL G (fun g d => d ≤ g) (fun g _ L => L / (g + 1) + G g) hB E K₀ G₁ t₀ y₀
      (modelDegreeBound g)
    (discriminantScale G g (finrank ℚ E)) hK₀ h2 hm₀ hIndexWeightEq hGLeScale (show finrank ℚ E ≤ _ by omega)
  set Λ₀ : ℝ := G (modelDegreeBound g) * (1 + height2 G₁ +
    max 0 (Real.log |(discr E : ℝ)| / ((discriminantScale G g (finrank ℚ E) : ℝ) + 1) +
      G (discriminantScale G g (finrank ℚ E)))) with hLambdaLe
  set s : points2 E K₀ → ℝ := fun O => ht (residueValue O t₀) + ht (residueValue O y₀) with hs
  have hsub : (fun O => residueValue O t) '' Q ⊆ (fun O => residueValue O t) '' B ∪
      f '' ((fun O => residueValue O t₀) '' {O | Λ₀ < s O} ∪
        (fun O => residueValue O t₀) '' {O | σ ≤ s O ∧ s O ≤ Λ₀}) := by
    rintro _ ⟨O, hOMem, rfl⟩
    by_cases hProp4 : O ∈ B
    · exact Or.inl ⟨O, hProp4, rfl⟩
    · right
      obtain ⟨ht', hy', hQO⟩ := hQ O hOMem
      obtain ⟨valuationRing4, e1, e2⟩ := hValLift O hProp4 ⟨residueValue O t, ht'⟩ ⟨residueValue O y, hy'⟩ rfl rfl
      refine ⟨residueValue valuationRing4 t₀, ?_, by rw [e1]; rfl⟩
      have hSigmaLe : σ ≤ s valuationRing4 := by
        have hHtT : ht (residueValue valuationRing4 t₀) = ht (residueValue O t) := by rw [e1, ← h3]; rfl
        have hHtY : ht (residueValue valuationRing4 y₀) = ht (residueValue O y) := by rw [e2, ← h3]; rfl
        change σ ≤ ht (residueValue valuationRing4 t₀) + ht (residueValue valuationRing4 y₀)
        rw [hHtT, hHtY]
        exact hQO
      by_cases hΛ : s valuationRing4 ≤ Λ₀
      · exact Or.inr ⟨valuationRing4, ⟨hSigmaLe, hΛ⟩, rfl⟩
      · exact Or.inl ⟨valuationRing4, not_le.mp hΛ, rfl⟩
  refine (Set.encard_le_encard hsub).trans ((Set.encard_union_le _ _).trans ?_)
  refine (add_le_add ((Set.encard_image_le _ _).trans hBc)
    ((Set.encard_image_le _ _).trans ((Set.encard_union_le _ _).trans
      (add_le_add ((Set.encard_image_le _ _).trans hEstimate4) hMainBound)))).trans ?_
  simp only [subfieldCountBound]
  push_cast
  exact le_rfl

private theorem finite_parameter_image_bound {G : ℕ → ℕ} (hG : Good G) (hF : NumberFieldHeightFacts) (hW : DiscriminantAndHeightCountBound G)
    (hSub : NumberFieldDescentModel G) (hL : LargeHeightPointCountBound G) (hK : SmallModelAndPointExistence G) (hB : BoundedDegreeDenseHeightBound G) {g : ℕ}
        (hg : 2 ≤ g)
    (d : ℕ) {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] (G₀ : F[X][X]) (t y : K)
    (hDiff : finrank ℚ F = d) (hKc : IsCurveFunctionField F K) (hGrowthBound7 : genus2 F K = g) (hm : importedIsModel G₀ t y)
    (hd : DegreeLe2 G₀ (modelDegreeBound g))
    (hBelowFind : ∀ (P : F[X][X]) (t' y' : K), importedIsModel P t' y' → DegreeLe2 P (modelDegreeBound g) →
      height2 G₀ ≤ height2 P + 1)
    (S : Set (points2 F K)) (hS : S.Finite) :
    ((fun O => residueValue O t) '' S).encard ≤ ∑ k ∈ Finset.range (d + 1), subfieldCountBound G g k := by
  set s : points2 F K → ℝ := fun O => ht (residueValue O t) + ht (residueValue O y) with hsDef
  have hs0 : ∀ O, 0 ≤ s O := fun O => add_nonneg (FixedDegreePointBoundReduction.ht_nonneg _)
      (FixedDegreePointBoundReduction.ht_nonneg _)
  set Z : Set F := {x | ∃ i j, (G₀.coeff i).coeff j = x ∧ x ≠ 0}
  set T : points2 F K → Set F :=
    fun O => Z ∪ {x | ∃ O' ∈ S, s O' ≤ s O ∧ (x = residueValue O' t ∨ x = residueValue O' y)}
  set Φ : points2 F K → IntermediateField ℚ F := fun O => adjoin ℚ (T O)
  have hmono : ∀ O O', s O ≤ s O' → Φ O ≤ Φ O' := fun O O' hSLe =>
    adjoin.mono _ _ _ (Set.union_subset_union_right _ fun _ ⟨r, hr, hrs, hx⟩ => ⟨r, hr, hrs.trans
        hSLe, hx⟩)
  have hle : ∀ O, finrank ℚ (Φ O) ≤ d := fun O =>
    (finrank_le_of_le_right le_top).trans_eq (finrank_top'.trans hDiff)
  have hcov : (fun O => residueValue O t) '' S ⊆
      ⋃ k ∈ Finset.range (d + 1), (fun O => residueValue O t) '' {O ∈ S | finrank ℚ (Φ O) = k} := by
    rintro _ ⟨O, hO, rfl⟩
    exact Set.mem_biUnion (Finset.mem_range.2 (Nat.lt_succ_of_le (hle O))) ⟨O, ⟨hO, rfl⟩, rfl⟩
  refine (Set.encard_le_encard hcov).trans ((FixedDegreePointBoundReduction.encard_bi_union_le_sum _ _).trans ?_)
  push_cast
  refine Finset.sum_le_sum fun k _ => ?_
  set R := {O ∈ S | finrank ℚ (Φ O) = k}
  rcases R.eq_empty_or_nonempty with hR | hR
  · rw [hR, Set.image_empty, Set.encard_empty]
    exact zero_le
  obtain ⟨valuationRing4, hValMem, hValMin⟩ := Set.exists_min_image R s (hS.subset (Set.sep_subset _ _)) hR
  have hΦ : ∀ O ∈ R, Φ O = Φ valuationRing4 := fun O hO => by
    rcases le_total (s O) (s valuationRing4) with h' | h'
    · exact IntermediateField.eq_of_le_of_finrank_eq (hmono _ _ h') (hO.2.trans hValMem.2.symm)
    · exact (IntermediateField.eq_of_le_of_finrank_eq (hmono _ _ h') (hValMem.2.trans hO.2.symm)).symm
  have hT : ∀ x ∈ T valuationRing4, ht x ≤ height2 G₀ + s valuationRing4 := by
    rintro x (⟨i, j, rfl, hx⟩ | ⟨O, hO, hOAux5, rfl | rfl⟩)
    · linarith [FixedDegreePointBoundReduction.ht_coeff_coeff_le_height2 G₀ hx, hs0 valuationRing4]
    · linarith [FixedDegreePointBoundReduction.ht_nonneg (residueValue O y), FixedDegreePointBoundReduction.height_nonneg16 G₀]
    · linarith [FixedDegreePointBoundReduction.ht_nonneg (residueValue O t), FixedDegreePointBoundReduction.height_nonneg16 G₀]
  have hCoeffBound : ∀ i j, (G₀.coeff i).coeff j ∈ Φ valuationRing4 := fun i j => by
    by_cases hx : (G₀.coeff i).coeff j = 0
    · rw [hx]
      exact zero_mem _
    · exact subset_adjoin ℚ _ (Or.inl ⟨i, j, rfl, hx⟩)
  have hmem : ∀ O ∈ R, residueValue O t ∈ Φ valuationRing4 ∧ residueValue O y ∈ Φ valuationRing4 := fun O hO => by
    rw [← hΦ O hO]
    exact ⟨subset_adjoin ℚ _ (Or.inr ⟨O, hO.1, le_rfl, Or.inl rfl⟩),
      subset_adjoin ℚ _ (Or.inr ⟨O, hO.1, le_rfl, Or.inr rfl⟩)⟩
  have := parameter_image_bound_over_adjoin hG hF hW hSub hL hK hB hg G₀ t y (T valuationRing4) (s valuationRing4) R hKc hGrowthBound7 hm hd
      hBelowFind
    (hs0 valuationRing4) hT hCoeffBound fun O hO => ⟨(hmem O hO).1, (hmem O hO).2, hValMin O hO⟩
  rwa [show finrank ℚ (adjoin ℚ (T valuationRing4)) = k from hValMem.2] at this

private theorem subfield_count_le_iterate_twenty_eight {G : ℕ → ℕ} (hG : Good G) {g k b : ℕ} (hgb : g ≤ b) (hKindsBound : k ≤ b) :
    subfieldCountBound G g k ≤ G^[28] b := by
  have up : ∀ {i j x : ℕ}, x ≤ G^[i] b → i ≤ j → x ≤ G^[j] b := fun hx hij => le_iterate_of_le_of_le3 hG
      hx hij
  have hg0 : g ≤ G^[0] b := hgb
  have hKLeIter : k ≤ G^[0] b := hKindsBound
  have h4 : 4 ≤ G^[1] b := le_growth_iterate_one_of_le_four hG b le_rfl
  have h1 : 1 ≤ G^[1] b := le_growth_iterate_one_of_le_four hG b (by norm_num)
  have h2 : 2 ≤ G^[1] b := le_growth_iterate_one_of_le_four hG b (by norm_num)
  have hgg : g * g ≤ G^[1] b := mul_le_iterate_succ6 hG hg0 hg0
  have hCubeLe10 : g * g * g ≤ G^[2] b := mul_le_iterate_succ6 hG hgg (up hg0 (by norm_num))
  have hSixteenLe : 4 * 4 ≤ G^[2] b := mul_le_iterate_succ6 hG h4 h4
  have hn : modelDegreeBound g ≤ G^[3] b := by
    have := mul_le_iterate_succ6 hG hSixteenLe hCubeLe10
    calc modelDegreeBound g = 12 * (g * g * g) := by simp only [modelDegreeBound]; ring
      _ ≤ 4 * 4 * (g * g * g) := Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ _ := this
  have ha : G (modelDegreeBound g) ≤ G^[4] b := apply_le_iterate_succ3 hG hn
  have hc : G k ≤ G^[1] b := apply_le_iterate_succ3 hG hKLeIter
  have hGPlusTwoLe : G (modelDegreeBound g) + 2 ≤ G^[5] b := add_le_iterate_succ5 hG ha (up h2 (by norm_num))
  have hsq : (G (modelDegreeBound g) + 2) ^ 2 ≤ G^[6] b := by
    rw [pow_two]
    exact mul_le_iterate_succ6 hG hGPlusTwoLe hGPlusTwoLe
  have hk' : heightScale3 G g ≤ G^[7] b := mul_le_iterate_succ6 hG (up h4 (by norm_num)) hsq
  have hSumLeIter : modelDegreeBound g + heightScale3 G g ≤ G^[8] b := add_le_iterate_succ5 hG (up hn (by norm_num)) hk'
  have hDegreeSumLe3 : modelDegreeBound g + heightScale3 G g + k ≤ G^[9] b := add_le_iterate_succ5 hG hSumLeIter (up hKLeIter (by
      norm_num))
  have hFourMulLe : 4 * (G (modelDegreeBound g) + 2) ≤ G^[6] b := mul_le_iterate_succ6 hG (up h4 (by norm_num)) hGPlusTwoLe
  have hDegreeProductLe : 4 * (G (modelDegreeBound g) + 2) * G (modelDegreeBound g) ≤ G^[7] b :=
    mul_le_iterate_succ6 hG hFourMulLe (up ha (by norm_num))
  have hDegreeProductMulLe : 4 * (G (modelDegreeBound g) + 2) * G (modelDegreeBound g) * G k ≤ G^[8] b :=
    mul_le_iterate_succ6 hG hDegreeProductLe (up hc (by norm_num))
  have hg' : discriminantScale G g k ≤ G^[11] b :=
    add_le_iterate_succ5 hG (up (apply_le_iterate_succ3 hG hDegreeSumLe3) (by norm_num)) (up hDegreeProductMulLe (by norm_num))
  have he : G (discriminantScale G g k) ≤ G^[12] b := apply_le_iterate_succ3 hG hg'
  have hEstimate4 : G (modelDegreeBound g + G (discriminantScale G g k)) ≤ G^[14] b :=
    apply_le_iterate_succ3 hG (add_le_iterate_succ5 hG (up hn (by norm_num)) he)
  have hGSumLe : G (modelDegreeBound g + heightScale3 G g + G (discriminantScale G g k)) ≤ G^[14] b :=
    apply_le_iterate_succ3 hG (add_le_iterate_succ5 hG (up hSumLeIter (by norm_num)) he)
  have hKc : G (modelDegreeBound g + heightScale3 G g) ≤ G^[9] b := apply_le_iterate_succ3 hG hSumLeIter
  have hae : G (modelDegreeBound g) * G (discriminantScale G g k) ≤ G^[13] b := mul_le_iterate_succ6 hG (up ha (by
      norm_num)) he
  have hs1 : G (modelDegreeBound g) * G (discriminantScale G g k) + G (modelDegreeBound g + heightScale3 G g) ≤ G^[14]
      b :=
    add_le_iterate_succ5 hG hae (up hKc (by norm_num))
  have hProdLe : (G (modelDegreeBound g) + 2) *
      (G (modelDegreeBound g) * G (discriminantScale G g k) + G (modelDegreeBound g + heightScale3 G g)) ≤ G^[15] b :=
    mul_le_iterate_succ6 hG (up hGPlusTwoLe (by norm_num)) hs1
  have hAuxBound := add_le_iterate_succ5 hG (up hae (by norm_num)) hProdLe
  have hsAux := add_le_iterate_succ5 hG hAuxBound (up ha (by norm_num))
  have hStepBound := add_le_iterate_succ5 hG hsAux (up h1 (by norm_num))
  have hMulStep2 := mul_le_iterate_succ6 hG (up h2 (by norm_num)) hStepBound
  have hM : heightSumBound G g k ≤ G^[20] b := add_le_iterate_succ5 hG (up h1 (by norm_num)) hMulStep2
  have hc1 : 1 + G k ≤ G^[5] b := add_le_iterate_succ5 hG (up h1 (by norm_num)) (up hc (by norm_num))
  have hac : G (modelDegreeBound g) * (1 + G k) ≤ G^[6] b := mul_le_iterate_succ6 hG (up ha (by norm_num)) hc1
  have hM1 : 1 + heightSumBound G g k ≤ G^[21] b := add_le_iterate_succ5 hG (up h1 (by norm_num)) hM
  have hMulStep := mul_le_iterate_succ6 hG (up hac (by norm_num)) hM1
  have hΛ : coordinateHeightBound G g k ≤ G^[23] b := add_le_iterate_succ5 hG hMulStep (up hae (by norm_num))
  have hGLeIter : G (k + coordinateHeightBound G g k) ≤ G^[25] b :=
    apply_le_iterate_succ3 hG (add_le_iterate_succ5 hG (up hKLeIter (by norm_num)) hΛ)
  have hStepAux := add_le_iterate_succ5 hG (up hGSumLe (by norm_num)) hGLeIter
  have hStepNext := add_le_iterate_succ5 hG (up hEstimate4 (by norm_num)) hStepAux
  exact add_le_iterate_succ5 hG (up ha (by norm_num)) hStepNext

private theorem subfield_count_sum_mul_le_iterate {G : ℕ → ℕ} (hG : Good G) (g d : ℕ) :
    (∑ k ∈ Finset.range (d + 1), subfieldCountBound G g k) * (2 * modelDegreeBound g) ≤ G^[99] (g + d) := by
  set b := g + d
  have up : ∀ {i j x : ℕ}, x ≤ G^[i] b → i ≤ j → x ≤ G^[j] b := fun hx hij => le_iterate_of_le_of_le3 hG
      hx hij
  have hsum : ∑ k ∈ Finset.range (d + 1), subfieldCountBound G g k ≤ (d + 1) * G^[28] b := by
    calc ∑ k ∈ Finset.range (d + 1), subfieldCountBound G g k ≤ ∑ _k ∈ Finset.range (d + 1), G^[28] b :=
          Finset.sum_le_sum fun k hk => subfield_count_le_iterate_twenty_eight hG (by omega)
            (by have := Finset.mem_range.1 hk; omega)
      _ = (d + 1) * G^[28] b := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hDLeIter : d + 1 ≤ G^[2] b := add_le_iterate_succ5 hG (up (show d ≤ G^[0] b by simp [b]) (by norm_num))
    (le_growth_iterate_one_of_le_four hG b (by norm_num))
  have hs := mul_le_iterate_succ6 hG (up hDLeIter (by norm_num)) (le_refl (G^[28] b))
  have hg0 : g ≤ G^[0] b := by simp [b]
  have hgg : g * g ≤ G^[1] b := mul_le_iterate_succ6 hG hg0 hg0
  have hCubeLe10 : g * g * g ≤ G^[2] b := mul_le_iterate_succ6 hG hgg (up hg0 (by norm_num))
  have h4 : 4 ≤ G^[1] b := le_growth_iterate_one_of_le_four hG b le_rfl
  have hSixteenLe : 4 * 4 ≤ G^[2] b := mul_le_iterate_succ6 hG h4 h4
  have h2 : 2 ≤ G^[1] b := le_growth_iterate_one_of_le_four hG b (by norm_num)
  have h2n : 2 * modelDegreeBound g ≤ G^[4] b := by
    have hMulCube := mul_le_iterate_succ6 hG hSixteenLe hCubeLe10
    have := mul_le_iterate_succ6 hG (up h2 (by norm_num)) hMulCube
    calc 2 * modelDegreeBound g = 2 * (12 * (g * g * g)) := by simp only [modelDegreeBound]; ring
      _ ≤ 2 * (4 * 4 * (g * g * g)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by norm_num))
      _ ≤ _ := this
  have hMulLe := mul_le_iterate_succ6 hG (hsum.trans hs) (up h2n (by norm_num))
  exact up hMulLe (by norm_num)

end ExplicitCurvePointBoundReduction

theorem explicit_curve_point_bound_reduction : ExplicitCurvePointBoundReduction := by
  intro hV hM hF G G' hGG' hW hSub hL hK hB F _ _ K _ _ hKc hg2
  obtain ⟨hG, hG'⟩ := hGG'
  obtain ⟨G₀, t, y, hm, hIndexWeightEq, hBelowFind⟩ := FixedDegreePointBoundReduction.exists_near_minimal_height_model hM hKc rfl hg2
  set n := modelDegreeBound (genus2 F K) with hn
  set boundSum := ∑ k ∈ Finset.range (finrank ℚ F + 1), ExplicitCurvePointBoundReduction.subfieldCountBound G (genus2 F K) k
      with hBAux
  have hImageCard : ((fun O : points2 F K => residueValue O t) '' Set.univ).encard ≤ boundSum :=
    ExplicitCurvePointBoundReduction.image_encard_le_of_finite_subsets _ fun S _ hS =>
      ExplicitCurvePointBoundReduction.finite_parameter_image_bound hG hF hW hSub hL hK hB hg2 _ G₀ t y rfl hKc rfl hm hIndexWeightEq
          hBelowFind S hS
  have hfin : ((fun O : points2 F K => residueValue O t) '' Set.univ).Finite := Set.finite_of_encard_le_coe
      hImageCard
  have hpos : 0 < finrank F⟮t⟯ K := by
    rw [← hm.natDegree_eq]
    exact hm.natDegree_pos
  have hfd : FiniteDimensional F⟮t⟯ K := Module.finite_of_finrank_pos hpos
  have hFiberCard : ∀ c : F, {O : points2 F K | residueValue O t = c}.encard ≤ ((2 * n : ℕ) : ℕ∞) := by
    intro c
    refine ((hV F K).2 t hm.transcendental hfd c).trans ?_
    have : finrank F⟮t⟯ K ≤ n := by
      rw [← hm.natDegree_eq]
      exact hIndexWeightEq.1
    exact_mod_cast (by omega : 2 * finrank F⟮t⟯ K ≤ 2 * n)
  have hcover : (Set.univ : Set (points2 F K)) ⊆ ⋃ c ∈ hfin.toFinset, {O | residueValue O t = c} := by
    intro O _
    exact Set.mem_biUnion (hfin.mem_toFinset.2 ⟨O, trivial, rfl⟩) rfl
  have hPointsCard : (points2 F K).encard ≤ ((boundSum * (2 * n) : ℕ) : ℕ∞) := by
    have e1 : (points2 F K).encard = (Set.univ : Set (points2 F K)).encard := by
      rw [Set.encard_univ]
      rfl
    rw [e1]
    refine (Set.encard_le_encard hcover).trans ((FixedDegreePointBoundReduction.encard_bi_union_le_sum _ _).trans ?_)
    refine (Finset.sum_le_sum fun c _ => hFiberCard c).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : (hfin.toFinset.card : ℕ∞) ≤ boundSum := by
      rw [← Set.Finite.encard_eq_coe_toFinset_card]
      exact hImageCard
    push_cast
    gcongr
  refine hPointsCard.trans ?_
  exact_mod_cast (ExplicitCurvePointBoundReduction.subfield_count_sum_mul_le_iterate hG (genus2 F K) (finrank ℚ F)).trans (hG' _)

end ArithmeticResults.Curves2
