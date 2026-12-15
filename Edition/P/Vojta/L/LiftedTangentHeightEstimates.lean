/- Reading edition
Combines auxiliary estimates for bounded polynomial systems and tangent data with growth
inequalities and nonnegativity of the logarithmic absolute discriminant.
-/

module
public import P.Vojta.P.PlaceSumCompatibilityAndHeightReductions

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Main7.Compatibility
open StatementData NumberField Height MvPolynomial Module ArithmeticCore.V.Vojta ArithmeticCore.V.Main7
open Fintype (card)

private theorem bounded_mono54 {σ : Type} {e e' : ℕ} {H : MvPolynomial σ ℤ} (h : e ≤ e') (hH : Bounded2 e H) :
    Bounded2 e' H :=
  ⟨hH.1.trans h, hH.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem exceptional_mono {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : e ≤ e')
    (ht : Exceptional2 e t) : Exceptional2 e' t :=
  let ⟨H, h0, hb, hz⟩ := ht
  ⟨H, h0, bounded_mono54 h hb, hz⟩

private theorem le_growth10 {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : b ≤ G b := by
  have h1 : b + 2 ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
  exact le_trans (by omega) (h1.trans (hG.2 b))

private theorem growth_iterate_mono7 {G : ℕ → ℕ} (hG : Good G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b :=
  Function.monotone_iterate_of_id_le (le_growth10 hG) hij b

private theorem degree_growth_product_le_lift {G G' : ℕ → ℕ} (hL : Lift G G') {g d : ℕ} (third_joint_of_generation_and_bounds : d ≤ g) :
    (g + 1) ^ g * d * G (G g) * (1 + G g) ≤ G' g := by
  obtain ⟨hG, hG'⟩ := hL
  set A := G (G g) with hA
  have hg2 : (g + 2) ^ (g + 2) ≤ G g := hG.2 g
  have hG0 : G g ≤ A := le_growth10 hG _
  have hgg : (g + 1) ^ g ≤ A := by
    calc (g + 1) ^ g ≤ (g + 2) ^ g := Nat.pow_le_pow_left (by omega) _
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ A := hg2.trans hG0
  have hd : d ≤ A := by
    have : g ≤ (g + 2) ^ (g + 2) := le_trans (by omega) (Nat.le_self_pow (by omega) (g + 2))
    exact le_trans third_joint_of_generation_and_bounds (this.trans (hg2.trans hG0))
  have h4 : 4 ≤ (g + 2) ^ (g + 2) :=
    calc 4 ≤ (g + 2) ^ 2 := by nlinarith
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hProdBound : (g + 1) ^ g * d * G (G g) * (1 + G g) ≤ (A + 2) ^ 4 := by
    calc (g + 1) ^ g * d * G (G g) * (1 + G g) ≤ (A + 2) * (A + 2) * (A + 2) * (A + 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)) (by omega)
      _ = (A + 2) ^ 4 := by ring
  calc (g + 1) ^ g * d * G (G g) * (1 + G g) ≤ (A + 2) ^ 4 := hProdBound
    _ ≤ (A + 2) ^ (A + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G A := hG.2 A
    _ = G^[3] g := by simp [hA, Function.iterate_succ_apply']
    _ ≤ G^[99] g := growth_iterate_mono7 hG (by norm_num) g
    _ ≤ G' g := hG' g

private theorem log_abs_discr_nonneg24 (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  exact Real.log_nonneg h

theorem tangent_height_bound_of_estimates : TangentSumOfExceptionalness := by
  intro hle G G' hL hq hCeilLtSize hNormV g σ ν _ _ _ _ ρ hcard hρ F _ _ hdeg x v htan
  have hGG' : G g ≤ G' g := (growth_iterate_mono7 hL.1 (by norm_num : 1 ≤ 99) g).trans (hL.2 g)
  have hD := log_abs_discr_nonneg24 F
  set d := finrank ℚ F with hd
  have hdPos : (0 : ℝ) < d := by exact_mod_cast Module.finrank_pos
  set S : ℝ := ∑ l, ht (x l)
  have hSum : 0 ≤ (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun l _ => zero_le_logHeight₁ _)
  by_cases hPowLe : (G g : ℝ) ≤ S
  · by_cases hWitness : ∃ (a : InfinitePlace F → σ → σ ⊕ ν) (b : FinitePlace F → σ → σ ⊕ ν),
        (∀ w, tangentLogMinor x v (a w) ≠ 0) ∧ (∀ w, tangentLogMinor x v (b w) ≠ 0) ∧
        (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) + Real.log |(discr F : ℝ)| <
          placeLogSum (tangentLogMinor x v) (fun I s => x (I s)) a b
    · obtain ⟨a, b, ha, hb, hlt⟩ := hWitness
      exact .inl (exceptional_mono hGG' (hNormV g σ ν ρ hcard hρ F hdeg x v a b htan hPowLe ha hb hlt))
    · right
      intro a b ha hb
      have hnot : ¬ ((1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) + Real.log |(discr F : ℝ)| <
          placeLogSum (tangentLogMinor x v) (fun I s => x (I s)) a b) := fun h => hWitness ⟨a, b, ha, hb, h⟩
      push Not at hnot
      have : (0 : ℝ) ≤ G' g := Nat.cast_nonneg _
      linarith
  · right
    intro a b _ _
    push Not at hPowLe
    have hquot := (hCeilLtSize g σ ν F ρ x v hcard hρ htan).2.2
    have hIndexJ : ∀ I : σ → σ ⊕ ν, logHeight₁ (tangentLogMinor x v I) ≤ d * (G (G g) * (1 + S)) := by
      intro I
      have h := hq (G g) F (σ ⊕ ν) x (tangentLogMinor x v I) (hquot I)
      have : logHeight₁ (tangentLogMinor x v I) = d * ht (tangentLogMinor x v I) := by
        simp only [ht, ← hd]; field_simp
      rw [this]
      exact mul_le_mul_of_nonneg_left h hdPos.le
    have hFrameEstimate := hle F (σ → σ ⊕ ν) σ (tangentLogMinor x v) (fun I s => x (I s)) a b
    have hCard9 : (card (σ → σ ⊕ ν) : ℝ) ≤ ((g + 1) ^ g : ℕ) := by
      rw [Fintype.card_fun]
      have h1 : card σ ≤ g := le_trans (by rw [Fintype.card_sum]; omega) hcard
      have h2 : card (σ ⊕ ν) ≤ g + 1 := by omega
      exact_mod_cast (Nat.pow_le_pow_left h2 _).trans (Nat.pow_le_pow_right (by omega) h1)
    have hc := degree_growth_product_le_lift hL hdeg
    calc placeLogSum (tangentLogMinor x v) (fun I s => x (I s)) a b
        ≤ ∑ I : σ → σ ⊕ ν, logHeight₁ (tangentLogMinor x v I) := hFrameEstimate
      _ ≤ ∑ _I : σ → σ ⊕ ν, d * (G (G g) * (1 + S)) := Finset.sum_le_sum fun I _ => hIndexJ I
      _ = card (σ → σ ⊕ ν) * (d * (G (G g) * (1 + S))) := by simp
      _ ≤ ((g + 1) ^ g : ℕ) * (d * (G (G g) * (1 + G g))) := by
        have hS0 : 0 ≤ S := Finset.sum_nonneg fun l _ => div_nonneg (zero_le_logHeight₁ _) hdPos.le
        gcongr
      _ = (((g + 1) ^ g * d * G (G g) * (1 + G g) : ℕ) : ℝ) := by push_cast; ring
      _ ≤ G' g := by exact_mod_cast hc
      _ ≤ (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) + Real.log |(discr F : ℝ)| + G' g := by linarith

end ArithmeticCore.V.Main7.Compatibility
