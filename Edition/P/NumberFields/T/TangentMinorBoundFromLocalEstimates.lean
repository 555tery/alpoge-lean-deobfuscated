/- Reading edition
Combines quotient height estimates, tangent uniqueness and exceptional point bounds to
control logarithmic tangent minor sums outside the exceptional locus.
-/

import P.NumberFields.E.ExplicitHeightReductionStatements

noncomputable section
namespace ArithmeticCore.NumberFields.Constants2.ExplicitInequalities2
open NumberField Height MvPolynomial Module ArithmeticCore.V
open StatementData (ht)
open ArithmeticCore.V.Vojta (Good Lift Bounded2 Exceptional2 QuotientHeightBound TangentUniquenessAndQuotientBounds tangentLogMinor)
open Fintype (card)

private theorem bounded_of_le8 {σ : Type} {e e' : ℕ} {H : MvPolynomial σ ℤ} (h : e ≤ e') (hH : Bounded2 e H) :
    Bounded2 e' H :=
  ⟨hH.1.trans h, hH.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem exceptional_mono {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : e ≤ e')
    (ht : Exceptional2 e t) : Exceptional2 e' t :=
  let ⟨H, h0, hb, hz⟩ := ht
  ⟨H, h0, bounded_of_le8 h hb, hz⟩

private theorem self_le_growth3 {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : b ≤ G b := by
  have h1 : b + 2 ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
  exact le_trans (by omega) (h1.trans (hG.2 b))

private theorem iterate_le_iterate_of_le40 {G : ℕ → ℕ} (hG : Good G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b :=
  Function.monotone_iterate_of_id_le (self_le_growth3 hG) hij b

private theorem two_mul_pow_mul_growth_product_le_lift {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) :
    2 * (g + 1) ^ g * G (G g) * G g ≤ G' g := by
  obtain ⟨hG, hG'⟩ := hL
  set A := G (G g) with hA
  have hg2 : (g + 2) ^ (g + 2) ≤ G g := hG.2 g
  have hG0 : G g ≤ A := self_le_growth3 hG _
  have h4 : 4 ≤ (g + 2) ^ (g + 2) :=
    calc 4 ≤ (g + 2) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega : 2 ≤ g + 2) (by omega : 2 ≤ g + 2)
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hgg : (g + 1) ^ g ≤ A := by
    calc (g + 1) ^ g ≤ (g + 2) ^ g := Nat.pow_le_pow_left (by omega) _
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ A := hg2.trans hG0
  have hProdBound : 2 * (g + 1) ^ g * A * G g ≤ (A + 2) ^ 4 := by
    calc 2 * (g + 1) ^ g * A * G g ≤ (A + 2) * (A + 2) * (A + 2) * (A + 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)) (by omega)
      _ = (A + 2) ^ 4 := by ring
  calc 2 * (g + 1) ^ g * A * G g ≤ (A + 2) ^ 4 := hProdBound
    _ ≤ (A + 2) ^ (A + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G A := hG.2 A
    _ = G^[3] g := by simp [hA, Function.iterate_succ_apply']
    _ ≤ G^[99] g := iterate_le_iterate_of_le40 hG (by norm_num) g
    _ ≤ G' g := hG' g

theorem tangent_bound_of_local_estimates : TangentBoundOfLocalEstimates := by
  intro hT hle G G' hL hq hCeilLtSize hNormV g σ ν _ _ _ _ ρ hcard hρ F _ _ x v htan
  have hGG' : G g ≤ G' g := (iterate_le_iterate_of_le40 hL.1 (by norm_num : 1 ≤ 99) g).trans (hL.2 g)
  obtain ⟨-, hmono, hGrowthLe3, -, hmul⟩ := hT F
  set d := finrank ℚ F with hd
  have hdPos : (0 : ℝ) < d := by exact_mod_cast Module.finrank_pos
  set T : ℝ := parameterBound4 (G g) F with hTDef
  have hGOne : (1 : ℝ) ≤ G g := by
    have : 1 ≤ G g := le_trans (Nat.one_le_pow _ _ (by omega)) (hL.1.2 g)
    exact_mod_cast this
  have hT1 : 1 ≤ T := hGOne.trans (hGrowthLe3 (G g))
  set S : ℝ := ∑ l, ht (x l)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun l _ => div_nonneg (zero_le_logHeight₁ _) hdPos.le
  have hSum : 0 ≤ (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun l _ => zero_le_logHeight₁ _)
  have hTPos : (0 : ℝ) ≤ d * parameterBound4 (G' g) F :=
    mul_nonneg hdPos.le ((Nat.cast_nonneg _).trans (hGrowthLe3 (G' g)))
  by_cases hWitness : Vojta.IsExceptionalPoint g x v
  · by_cases hPowLe : T ≤ S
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
      have hc : ((2 * (g + 1) ^ g * G (G g) : ℕ) : ℝ) * T ≤ parameterBound4 (G' g) F :=
        (hmul (G g) (2 * (g + 1) ^ g * G (G g))).trans (hmono _ _ (two_mul_pow_mul_growth_product_le_lift hL g))
      have hGCastNonneg : (0 : ℝ) ≤ G (G g) := Nat.cast_nonneg _
      calc placeLogSum (tangentLogMinor x v) (fun I s => x (I s)) a b
          ≤ ∑ I : σ → σ ⊕ ν, logHeight₁ (tangentLogMinor x v I) := hFrameEstimate
        _ ≤ ∑ _I : σ → σ ⊕ ν, d * (G (G g) * (1 + S)) := Finset.sum_le_sum fun I _ => hIndexJ I
        _ = card (σ → σ ⊕ ν) * (d * (G (G g) * (1 + S))) := by simp
        _ ≤ ((g + 1) ^ g : ℕ) * (d * (G (G g) * (2 * T))) := by
          gcongr
          linarith
        _ = d * (((2 * (g + 1) ^ g * G (G g) : ℕ) : ℝ) * T) := by push_cast; ring
        _ ≤ d * parameterBound4 (G' g) F := mul_le_mul_of_nonneg_left hc hdPos.le
        _ ≤ (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) + d * parameterBound4 (G' g) F := by linarith
  · right
    intro a b ha hb
    have hnot : ¬ ((1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) <
        placeLogSum (tangentLogMinor x v) (fun I s => x (I s)) a b) := fun h => hWitness ⟨a, b, ha, hb, h⟩
    push Not at hnot
    linarith

end ArithmeticCore.NumberFields.Constants2.ExplicitInequalities2
