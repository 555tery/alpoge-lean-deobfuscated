/- Reading edition
Bounds the number of locally integral points on y² = x³ + ax + b with weighted mass at
least W, given generators of bounded height, by an explicit growth expression in the
degree.
-/

module
public import P.Consequences.Q.QuantitativeIntegralAndThueStatements
public import P.Consequences.I.IteratedGrowthComplexityBound

@[expose] public section

noncomputable section
namespace ArithmeticResults.Integral
open NumberField Height Module Polynomial StatementData ArithmeticCore.V.Vojta ArithmeticResults.RelativeHeightBounds
    ArithmeticResults.Curves2

theorem large_mass_points_encard_le (importedMixedShimuraHeightsProof : ExplicitWeightedMassHeightBounds) (sum :
    FibreImpliesExplicitSmallMass) {G : ℕ → ℕ} (hG : Good G)
    (facts : DiscriminantAndHeightCountBound G) (fibre : BoundedDegreeDenseHeightBound G) (d H : ℕ) {K : Type} [Field K] [NumberField K]
    (a b c : K) (S : Set K) (T : Set (K × K)) (W : ℝ) (hd : finrank ℚ K ≤ d) (hc : c ≠ 0) (hcHAux : ht c ≤ H)
    (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (hS : IntermediateField.adjoin ℚ S = ⊤) (hW : 0 ≤ W)
    (hSLe7 : ∀ z ∈ S, ht z ≤ 10100 * (1 + W) + H) (hab : ht a + ht b ≤ 10100 * (1 + W))
    (hT : ∀ p ∈ T, p.2 ^ 2 = p.1 ^ 3 + a * p.1 + b ∧ W ≤ weightedPointHeight2 a b p.1 ∧ ∀ w : FinitePlace K, w 6 = 1 →
      w c = 1 → w a ≤ 1 → w b ≤ 1 → w (4 * a ^ 3 + 27 * b ^ 2) = 1 → w p.1 ≤ 1) :
    T.encard ≤ auxComplexityBound G d H := by
  obtain ⟨hmono, hCoeffBound2⟩ := hG
  obtain ⟨hdisc, hBoxBound6⟩ := facts K
  set k : ℕ := 40400 * (G d + 1) with hk
  set g : ℕ := 10 ^ 4 * (k + 1) with hg
  set B : ℕ := 25 + 6 * H + 4 * G g with hB
  set Db : ℕ := G d * (1 + 10100 * (1 + B) + H) with hUpperBound2
  set box : ℕ := 100 * (1 + 10100 * (1 + B) + (10100 * (1 + B) + H + 2 * Db + 2 * G g + 10)) with hProduct3
  have hbound : auxComplexityBound G d H = 2 * G g + 20 + G (d + box) ^ 2 := rfl
  rw [hbound]
  set d' := finrank ℚ K
  set D : ℝ := Real.log |(discr K : ℝ)|
  have htBound6 : ∀ x : K, 0 ≤ ht x := fun x => div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg _)
  have hD0 : 0 ≤ D := by
    apply Real.log_nonneg
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  have hDLeG : d < G d := by
    have h1 : d + 2 ≤ (d + 2) ^ (d + 2) := Nat.le_self_pow (by omega) _
    have h2 := hCoeffBound2 d
    omega
  have hkLeG2 : k ≤ g := by
    have h4 : (10 : ℕ) ^ 4 = 10000 := by norm_num
    rw [hg, h4]
    omega
  have hQ : d' ≤ g := by omega
  have hGValue : (0 : ℝ) ≤ G d := Nat.cast_nonneg _
  have hGRealNonneg : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  have hHNonneg : (0 : ℝ) ≤ H := Nat.cast_nonneg _
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have hCast : (k : ℝ) + 1 = 40400 * ((G d : ℝ) + 1) + 1 := by rw [hk]; push_cast; ring
  have hgAux : (g : ℝ) + 1 = 10 ^ 4 * ((k : ℝ) + 1) + 1 := by rw [hg]; push_cast; ring
  have hGMonoReal : ((G d' : ℕ) : ℝ) ≤ G d := Nat.cast_le.mpr (hmono hd)
  have hXZero : (0 : ℝ) ≤ 10100 * (1 + W) + H := by positivity
  have hDX : D ≤ G d * (1 + (10100 * (1 + W) + H)) :=
    (hdisc S _ hS hXZero hSLe7).trans (mul_le_mul_of_nonneg_right hGMonoReal (by linarith))
  have hETBound : ∀ p ∈ T, p.2 ^ 2 = p.1 ^ 3 + a * p.1 + b ∧ ∀ w : FinitePlace K, w 6 = 1 → w c = 1 → w a ≤ 1 →
      w b ≤ 1 → w (4 * a ^ 3 + 27 * b ^ 2) = 1 → w p.1 ≤ 1 := fun p hp => ⟨(hT p hp).1, (hT p hp).2.2⟩
  have hFew : ∀ T' ⊆ T, ((2 * G g + 20 : ℕ) : ℕ∞) < T'.encard → ∃ p ∈ T', weightedPointHeight2 a b p.1 ≤
      (ht a + ht b + ht c) / ((k : ℝ) + 1) + 2 * max 0 (D / ((g : ℝ) + 1) + G g) + 10 :=
    fun T' hsub hlt => sum G (fun e f => f ≤ e) (fun e _ L => L / (e + 1) + G e) fibre k K a b c T' hQ hc hΔ
      (fun p hp => hETBound p (hsub hp)) hlt
  clear_value box Db B g k D
  rcases le_or_gt T.encard ((2 * G g + 20 : ℕ) : ℕ∞) with h1 | h1
  · exact h1.trans (Nat.cast_le.mpr (Nat.le_add_right _ _))
  obtain ⟨p, hp, hwp⟩ := hFew T subset_rfl h1
  have hAux6 : W ≤ weightedPointHeight2 a b p.1 := (hT p hp).2.1
  have hkLower2 : (40400 : ℝ) ≤ (k : ℝ) + 1 := by rw [hCast]; nlinarith
  have hkBound5 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith
  have hA1 : (ht a + ht b + ht c) / ((k : ℝ) + 1) ≤ (1 + W) / 4 + H := by
    rw [div_le_iff₀ (by linarith)]
    have e1 : (1 + W) / 4 * 40400 ≤ (1 + W) / 4 * ((k : ℝ) + 1) := mul_le_mul_of_nonneg_left hkLower2 (by linarith)
    have e2 : (H : ℝ) * 1 ≤ H * ((k : ℝ) + 1) := mul_le_mul_of_nonneg_left hkBound5 hHNonneg
    nlinarith
  have hgLower : 404000000 * ((G d : ℝ) + 1) ≤ (g : ℝ) + 1 := by rw [hgAux, hCast]; nlinarith
  have hA2 : D / ((g : ℝ) + 1) ≤ (1 + W) / 8 + 1 + H := by
    rw [div_le_iff₀ (by linarith)]
    have e1 : ((1 + W) / 8 + 1 + H) * (404000000 * ((G d : ℝ) + 1)) ≤ ((1 + W) / 8 + 1 + H) * ((g : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left hgLower (by linarith)
    nlinarith [mul_nonneg hGValue hW, mul_nonneg hGValue hHNonneg]
  have hmax : max 0 (D / ((g : ℝ) + 1) + G g) ≤ (1 + W) / 8 + 1 + H + G g :=
    max_le (by linarith) (by linarith)
  have hBReal : ((B : ℕ) : ℝ) = 25 + 6 * H + 4 * G g := by rw [hB]; push_cast; ring
  have hWeightedCoeffBound : W ≤ B := by rw [hBReal]; linarith
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have hHeightBoundCast : ((Db : ℕ) : ℝ) = G d * (1 + 10100 * (1 + (B : ℝ)) + H) := by rw [hUpperBound2]; push_cast; ring
  have hDLeHeightBound : D ≤ Db := by
    rw [hHeightBoundCast]
    refine hDX.trans (mul_le_mul_of_nonneg_left ?_ hGValue)
    linarith
  have habHeight : ht a + ht b ≤ 10100 * (1 + (B : ℝ)) := hab.trans (by linarith)
  set B₂ : ℝ := 10100 * (1 + (B : ℝ)) + H + 2 * Db + 2 * G g + 10 with hB₂
  set T₂ : Set (K × K) := {q ∈ T | B₂ < weightedPointHeight2 a b q.1}
  have hTTwoCard : T₂.encard ≤ ((2 * G g + 20 : ℕ) : ℕ∞) := by
    by_contra hlt
    obtain ⟨q, hq, hwq⟩ := hFew T₂ (fun q hq => hq.1) (not_le.mp hlt)
    have e1 : (ht a + ht b + ht c) / ((k : ℝ) + 1) ≤ ht a + ht b + ht c :=
      div_le_self (by linarith [htBound6 a, htBound6 b, htBound6 c]) hkBound5
    have e2 : D / ((g : ℝ) + 1) ≤ D := div_le_self hD0 (by linarith)
    have e3 : max 0 (D / ((g : ℝ) + 1) + G g) ≤ Db + G g := max_le (by positivity) (by linarith)
    have hEstimate12 := hq.2
    linarith
  have hBoxCast : ((box : ℕ) : ℝ) = 100 * (1 + 10100 * (1 + (B : ℝ)) + B₂) := by
    rw [hProduct3, hB₂]; push_cast; ring
  set ShiftedBaseIndex : Set K := {x | ht x ≤ ((box : ℕ) : ℝ)}
  have hsub : T ⊆ T₂ ∪ ShiftedBaseIndex ×ˢ ShiftedBaseIndex := by
    intro q hq
    by_cases hPowLe : B₂ < weightedPointHeight2 a b q.1
    · exact Or.inl ⟨hq, hPowLe⟩
    · have hle := not_lt.mp hPowLe
      have h2 := (importedMixedShimuraHeightsProof K a b q.1 q.2 (hT q hq).1 hΔ).1
      have h3 : ht q.1 + ht q.2 ≤ ((box : ℕ) : ℝ) := by rw [hBoxCast]; linarith
      have hPair2 := htBound6 q.1
      have hNondeg9 := htBound6 q.2
      exact Or.inr ⟨show ht q.1 ≤ ((box : ℕ) : ℝ) by linarith, show ht q.2 ≤ ((box : ℕ) : ℝ) by linarith⟩
  have hBoxCard : ShiftedBaseIndex.encard ≤ G (d + box) :=
    (hBoxBound6 box).trans (Nat.cast_le.mpr (hmono (by omega)))
  calc T.encard ≤ T₂.encard + (ShiftedBaseIndex ×ˢ ShiftedBaseIndex).encard := (Set.encard_mono hsub).trans (Set.encard_union_le _ _)
    _ ≤ ((2 * G g + 20 : ℕ) : ℕ∞) + (G (d + box) : ℕ∞) * G (d + box) := by
      rw [Set.encard_prod]
      gcongr
    _ = _ := by push_cast; ring

end ArithmeticResults.Integral
