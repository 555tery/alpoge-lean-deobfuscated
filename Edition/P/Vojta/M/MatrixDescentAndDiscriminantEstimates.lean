/- Reading edition
Combines matrix descent with auxiliary estimates for tangent systems, using lifted growth
bounds and nonnegativity of the logarithmic absolute discriminant.
-/

module
public import P.Vojta.E.ExplicitHeightBoundImplications

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Vojta.ExplicitBoundsAndTwoVarietyInputs
open StatementData NumberField Height MvPolynomial Module
open Fintype (card)

private theorem bounded_mono113 {σ : Type} {e e' : ℕ} {H : MvPolynomial σ ℤ} (h : e ≤ e') (hH : Bounded2 e H) :
    Bounded2 e' H :=
  ⟨hH.1.trans h, hH.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem exceptional_mono {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : e ≤ e')
    (ht : Exceptional2 e t) : Exceptional2 e' t :=
  let ⟨H, h0, hb, hz⟩ := ht
  ⟨H, h0, bounded_mono113 h hb, hz⟩

private theorem le_growth13 {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : b ≤ G b := by
  have h1 : b + 2 ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
  exact le_trans (by omega) (h1.trans (hG.2 b))

private theorem growth_iterate_mono_index3 {G : ℕ → ℕ} (hG : Good G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b :=
  Function.monotone_iterate_of_id_le (le_growth13 hG) hij b

private theorem succ_pow_mul_growth_product_le_lift {G G' : ℕ → ℕ} (hL : Lift G G') {g d n : ℕ} (hn : g + d ≤ n) :
    (g + 1) ^ g * d * G (G g) * (1 + G n) ≤ G' n := by
  obtain ⟨hG, hG'⟩ := hL
  set A := G (G n) with hA
  have hn2 : (n + 2) ^ (n + 2) ≤ G n := hG.2 n
  have hG0 : G n ≤ A := le_growth13 hG _
  have h4 : 4 ≤ (n + 2) ^ (n + 2) :=
    calc 4 ≤ (n + 2) ^ 2 := by nlinarith
      _ ≤ (n + 2) ^ (n + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hgg : (g + 1) ^ g ≤ A := by
    calc (g + 1) ^ g ≤ (n + 2) ^ g := Nat.pow_le_pow_left (by omega) _
      _ ≤ (n + 2) ^ (n + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ A := hn2.trans hG0
  have hd : d ≤ A := by
    have : n ≤ (n + 2) ^ (n + 2) := le_trans (by omega) (Nat.le_self_pow (by omega) (n + 2))
    exact le_trans (by omega) (this.trans (hn2.trans hG0))
  have hGLePow : G (G g) ≤ A := hG.1 (hG.1 (by omega))
  have hProdBound : (g + 1) ^ g * d * G (G g) * (1 + G n) ≤ (A + 2) ^ 4 := by
    calc (g + 1) ^ g * d * G (G g) * (1 + G n) ≤ (A + 2) * (A + 2) * (A + 2) * (A + 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)) (by omega)
      _ = (A + 2) ^ 4 := by ring
  calc (g + 1) ^ g * d * G (G g) * (1 + G n) ≤ (A + 2) ^ 4 := hProdBound
    _ ≤ (A + 2) ^ (A + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G A := hG.2 A
    _ = G^[3] n := by simp [hA, Function.iterate_succ_apply']
    _ ≤ G^[99] n := growth_iterate_mono_index3 hG (by norm_num) n
    _ ≤ G' n := hG' n

private theorem one_le_one_add_log_abs_discr3 (F : Type) [Field F] [NumberField F] : 1 ≤ 1 + Real.log |(discr F : ℝ)| := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  linarith [Real.log_nonneg h]

theorem tangent_bound_of_local_estimates : TangentBoundOfLocalEstimates := by
  intro hle G G' hL hq hCeilLtSize hNormV g σ ν _ _ _ _ ρ hcard hρ F _ _ x v htan
  have hGG' : G g ≤ G' g := ((growth_iterate_mono_index3 hL.1 (by norm_num : 1 ≤ 99) g).trans (hL.2 g))
  set L : ℝ := 1 + Real.log |(discr F : ℝ)|
  have hLBound2 : 1 ≤ L := one_le_one_add_log_abs_discr3 F
  set d := finrank ℚ F with hd
  have hdPos : (0 : ℝ) < d := by exact_mod_cast Module.finrank_pos
  set S : ℝ := ∑ l, ht (x l)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun l _ => div_nonneg (zero_le_logHeight₁ _) hdPos.le
  have hSum : 0 ≤ (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun l _ => zero_le_logHeight₁ _)
  by_cases hWitness : IsExceptionalPoint g x v
  · by_cases hPowLe : (G (g + d) : ℝ) * L ≤ S
    · exact .inl (exceptional_mono hGG' (hNormV g σ ν ρ hcard hρ F x v htan hWitness hPowLe))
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
      have hc := succ_pow_mul_growth_product_le_lift (d := d) hL (le_refl (g + d))
      calc placeLogSum (tangentLogMinor x v) (fun I s => x (I s)) a b
          ≤ ∑ I : σ → σ ⊕ ν, logHeight₁ (tangentLogMinor x v I) := hFrameEstimate
        _ ≤ ∑ _I : σ → σ ⊕ ν, d * (G (G g) * (1 + S)) := Finset.sum_le_sum fun I _ => hIndexJ I
        _ = card (σ → σ ⊕ ν) * (d * (G (G g) * (1 + S))) := by simp
        _ ≤ ((g + 1) ^ g : ℕ) * (d * (G (G g) * ((1 + G (g + d)) * L))) := by
          gcongr
          nlinarith
        _ = (((g + 1) ^ g * d * G (G g) * (1 + G (g + d)) : ℕ) : ℝ) * L := by push_cast; ring
        _ ≤ G' (g + d) * L := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by linarith)
        _ ≤ (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) + G' (g + d) * L := by linarith
        _ = (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) + growthValue G' g d * L := rfl
  · right
    intro a b ha hb
    have hnot : ¬ ((1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) <
        placeLogSum (tangentLogMinor x v) (fun I s => x (I s)) a b) := fun h => hWitness ⟨a, b, ha, hb, h⟩
    have hpos : (0 : ℝ) ≤ G' (g + d) * L := mul_nonneg (Nat.cast_nonneg _) (by linarith)
    push Not at hnot
    show _ ≤ _ + (G' (g + d) : ℝ) * L
    linarith

end ArithmeticCore.V.Vojta.ExplicitBoundsAndTwoVarietyInputs
