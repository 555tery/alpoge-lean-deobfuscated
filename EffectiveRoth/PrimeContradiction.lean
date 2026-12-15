import EffectiveRoth.Basic
import EffectiveRoth.ValueBounds
import EffectiveRoth.PointWeights
import RationalAbc.WeightedPoint.Vanishing

/-!
# Positive-input lower bound from prime selection and nonvanishing witness

Reading edition of Alpöge–Anonymous–Claude, project 11, P.M07083
(with `stageExponent`, `stageWeight`, `nonvanishingAtPrime`, `NonvanishingWitness`,
and `PositiveInputFromPrimeSelection` matching P.M10391).

Given a squarefree homogeneous binary form `F` of degree `d ≥ 3` with `F(1, 0) ≠ 0`,
suppose positive coprime inputs `(x, y)` within a factor `d + 2` of each other
violate `PositiveInputBound d κ (scaledCutoff J₀ Q k) F`. Setting
`H = min x y` and `J = 4 (d + 2) log H`, we apply two-stage prime selection to
`z = (x, y, F(x, y))` with excluded integer `x * y * D`. The chosen prime `p > k`
forces every element of the two-stage `nullFiltration` to vanish at the Witt point
for `z`, contradicting the `NonvanishingWitness` polynomial at `p`.
-/

open MvPolynomial
open RationalAbcReading
open RationalAbcReading.Certificates
open RationalAbcReading.WeightedCount.Support
open RationalAbcReading.WeightedPoint

noncomputable section

namespace EffectiveRothReading.PrimeContradiction

open EffectiveRothReading.ValueBounds
open EffectiveRothReading.PointWeights

-- Project 11 · P.M10391 · lines 40–46
/-- Factor exponents in the two-stage filtration: `![K, 0]` at stage `0`,
and `![g, g]` at positive stages. -/
def stageExponent (K g : ℕ) : ℕ → Fin 2 → ℕ
  | 0 => ![K, 0]
  | _ + 1 => ![g, g]

/-- Stage weight function selecting `γ₀` at stage `0` and `γ₁` at positive stages. -/
def stageWeight (γ₀ γ₁ : ℝ) : ℕ → ℝ
  | 0 => γ₀
  | _ + 1 => γ₁

-- Project 11 · P.M10391 · lines 48–62
/-- Existence of a polynomial in the two-stage null filtration not vanishing at `encodedPoint F x y`. -/
def nonvanishingAtPrime (p : ℕ) [Fact p.Prime] (n k K h : ℕ) (F : MvPolynomial (Fin 2) ℤ)
    (x y : ℤ) (τ : Fin 3 → ℝ) (γ₀ γ₁ : ℝ) : Prop :=
  ∃ P ∈ nullFiltration p (PrimeFieldClosure p) n k
      (fun j => aeval (wittVariables p (fun _ : Fin 3 => n) (PrimeFieldClosure p))
        (valueRelation F j))
      τ (stageWeight γ₀ γ₁)
      (fun j f => liftForm p _ _
        (MvPolynomial.map (Int.castRingHom _) (stageFactor j f)) ^ stageExponent K (3 * h) j f) 2,
    evalWitt (PrimeFieldClosure p) (fun _ : Fin 3 => n)
      (integerWittPoint p (PrimeFieldClosure p) (encodedPoint F x y)) P ≠ 0

/-- Witness hypothesis supplying a nonzero integer `D` (depending only on `F`) and, for every
prime `p > k` avoiding `x * y * D`, a nonvanishing element of the two-stage null filtration. -/
def NonvanishingWitness (n d k K h e t₀ : ℕ) (κ : ℝ) : Prop :=
  ∀ F : MvPolynomial (Fin 2) ℤ, IsSquarefreeForm d F → evalForm F 1 0 ≠ 0 →
  ∃ D : ℤ, D ≠ 0 ∧ integerLogHeight D ≤ k * (1 + Real.log (formNorm F)) ∧
  ∀ x y : ℤ, 0 < x → 0 < y → IsCoprime x y → evalForm F x y ≠ 0 →
  ∀ (p : ℕ) (_ : Fact p.Prime), k < p → ¬ (p : ℤ) ∣ x * y * D →
  ∀ (lam s : ℝ) (τ : Fin 3 → ℝ), 0 ≤ lam → 0 ≤ s → 0 ≤ τ 0 → τ 0 ≤ (1 + s) * lam →
    0 ≤ τ 1 → τ 1 ≤ (1 + s) * lam → 0 ≤ τ 2 → τ 2 ≤ (d * (1 + s) - κ) * lam →
    nonvanishingAtPrime p n k K h F x y τ
      (lam * ((1 + s) * (K + e) - κ * ((t₀ : ℝ) - 1))) (lam * (4 * h * (1 + s)))

-- Project 11 · P.M10391 · lines 84–87
/-- Positive-input binary form lower bound deduced from `GoodParams`, `NonvanishingWitness`,
and two-stage `PrimeSelection terminalVanishing`. -/
def PositiveInputFromPrimeSelection : Prop :=
  ∀ (n d k K h e t₀ J₀ Q : ℕ) (κ : ℝ), 3 ≤ d →
    GoodParams n d k K h e t₀ κ → NonvanishingWitness n d k K h e t₀ κ →
    PrimeSelection terminalVanishing (Fin 3) Unit (Fin 2) n 2 k J₀ Q →
    ∀ F : MvPolynomial (Fin 2) ℤ, IsSquarefreeForm d F → evalForm F 1 0 ≠ 0 →
      PositiveInputBound d κ (scaledCutoff J₀ Q k) F

-- Project 11 · P.M07083 · lines 11–247
/-- Derives `PositiveInputBound d κ (scaledCutoff J₀ Q k) F` from uniform prime selection
and the nonvanishing witness (`w294477 : w155979`). -/
theorem positive_input_bound : PositiveInputFromPrimeSelection := by
  intro n d k K h e t₀ J₀ Q κ _ hG hN hC F hF hF10 x y hx hy hxy hxH hyH hm hT
  by_contra hcon
  push Not at hcon
  have hG' := hG
  obtain ⟨_, hh, hKe4, _, _, hhk, hKek, hdk, hκ, _, _⟩ := hG'
  have hk1 : 1 ≤ k := by omega
  have hdk_le : d ≤ k := by omega
  have hdk' : 4 * ((d : ℝ) + 2) ≤ k := by exact_mod_cast hdk
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hkpos : (0 : ℝ) < k := by linarith
  have hKek' : ((K : ℝ) + e) ≤ k := by exact_mod_cast hKek
  have hKe4' : (4 : ℝ) ≤ (K : ℝ) + e := by exact_mod_cast hKe4
  have hF0 : F ≠ 0 := by
    rintro rfl
    exact hF10 (by simp [evalForm])
  have hL : 1 ≤ formNorm F := @EffectiveRothReading.one_le_formNorm F hF0
  have hlogL0 : 0 ≤ Real.log (formNorm F) := Real.log_nonneg hL
  obtain ⟨H, hHeq⟩ : ∃ H : ℝ, H = min (x : ℝ) (y : ℝ) := ⟨_, rfl⟩
  rw [← hHeq] at hT hcon
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hy1 : (1 : ℝ) ≤ y := by exact_mod_cast hy
  have hHx : H ≤ x := hHeq ▸ min_le_left _ _
  have hHy : H ≤ y := hHeq ▸ min_le_right _ _
  have hH1 : 1 ≤ H := hHeq ▸ le_min hx1 hy1
  have hHpos : 0 < H := by linarith
  have hxH' : (x : ℝ) ≤ ((d : ℝ) + 2) * H := by
    have h1 : (x : ℝ) ≤ ((d : ℝ) + 2) * y := by exact_mod_cast hxH
    rcases min_cases (x : ℝ) (y : ℝ) with ⟨h2, _⟩ | ⟨h2, _⟩
    · rw [hHeq, h2]
      nlinarith
    · rw [hHeq, h2]
      exact h1
  have hyH' : (y : ℝ) ≤ ((d : ℝ) + 2) * H := by
    have h1 : (y : ℝ) ≤ ((d : ℝ) + 2) * x := by exact_mod_cast hyH
    rcases min_cases (x : ℝ) (y : ℝ) with ⟨h2, _⟩ | ⟨h2, _⟩
    · rw [hHeq, h2]
      exact h1
    · rw [hHeq, h2]
      nlinarith
  obtain ⟨lH, hlH⟩ : ∃ lH : ℝ, lH = Real.log H := ⟨_, rfl⟩
  rw [← hlH] at hT hcon
  unfold scaledCutoff at hT
  push_cast at hT
  have hA1 : (1 : ℝ) ≤ 1 + Real.log (formNorm F) := by linarith
  have hksq_le : ((k : ℝ) + 1) ^ 2 ≤ ((J₀ : ℝ) + Q + 1) * ((k : ℝ) + 1) ^ 2 := by
    have : (1 : ℝ) ≤ (J₀ : ℝ) + Q + 1 := by
      have h1 : (0 : ℝ) ≤ J₀ := Nat.cast_nonneg _
      have h2 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
      linarith
    exact le_mul_of_one_le_left (sq_nonneg _) this
  have hJ₀Q_le : (J₀ : ℝ) + Q + 1 ≤ ((J₀ : ℝ) + Q + 1) * ((k : ℝ) + 1) ^ 2 := by
    have : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith)
    exact le_mul_of_one_le_right (by positivity) this
  have hcut_nonneg : (0 : ℝ) ≤ ((J₀ : ℝ) + Q + 1) * ((k : ℝ) + 1) ^ 2 := by positivity
  have hCA : ((J₀ : ℝ) + Q + 1) * ((k : ℝ) + 1) ^ 2 ≤ lH := by
    have := mul_le_mul_of_nonneg_left hA1 hcut_nonneg
    linarith
  have hJ₀ : (J₀ : ℝ) ≤ lH := by
    have : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
    linarith
  have hQl : (Q : ℝ) * Real.log (formNorm F) ≤ lH := by
    have h1 : (Q : ℝ) * Real.log (formNorm F) ≤ ((J₀ : ℝ) + Q + 1) * (1 + Real.log (formNorm F)) := by
      have h0 : (0 : ℝ) ≤ ((J₀ : ℝ) + 1) * (1 + Real.log (formNorm F)) :=
        mul_nonneg (by positivity) (by linarith)
      have hq : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
      have e : ((J₀ : ℝ) + Q + 1) * (1 + Real.log (formNorm F)) =
          Q * Real.log (formNorm F) + (((J₀ : ℝ) + 1) * (1 + Real.log (formNorm F)) + Q) := by ring
      rw [e]
      linarith
    have h2 : ((J₀ : ℝ) + Q + 1) * (1 + Real.log (formNorm F)) ≤
        ((J₀ : ℝ) + Q + 1) * ((k : ℝ) + 1) ^ 2 * (1 + Real.log (formNorm F)) :=
      mul_le_mul_of_nonneg_right hJ₀Q_le (by linarith)
    linarith
  have hklogL : (k : ℝ) * (1 + Real.log (formNorm F)) ≤ lH := by
    have h1 : (k : ℝ) ≤ ((J₀ : ℝ) + Q + 1) * ((k : ℝ) + 1) ^ 2 := by linarith [sq_nonneg (k : ℝ)]
    have h2 := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ 1 + Real.log (formNorm F))
    linarith
  have hkk : (k : ℝ) * k ≤ lH := by linarith
  have hlH1 : 1 ≤ lH := by
    have : (0 : ℝ) ≤ J₀ := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
    linarith
  have hlHpos : 0 < lH := by linarith
  have hdl : (d : ℝ) + 1 ≤ ((d : ℝ) + 1) * lH := le_mul_of_one_le_right (by linarith) hlH1
  have hdlH0 : 0 ≤ (d : ℝ) * lH := mul_nonneg hd0 hlHpos.le
  have hκlH0 : 0 ≤ κ * lH := mul_nonneg hκ hlHpos.le
  have hlogd2 : Real.log ((d : ℝ) + 2) ≤ (d : ℝ) + 1 := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (d : ℝ) + 2)
    linarith
  have hcoordUpper : ∀ v : ℤ, 1 ≤ (v : ℝ) → (v : ℝ) ≤ ((d : ℝ) + 2) * H →
      integerLogHeight v ≤ Real.log ((d : ℝ) + 2) + lH := by
    intro v hv1 hvH
    have hvpos : (0 : ℝ) < v := by linarith
    have hv0 : v ≠ 0 := by exact_mod_cast hvpos.ne'
    have hd2ne : ((d : ℝ) + 2) ≠ 0 := by positivity
    rw [integerLogHeight_eq_log_abs hv0, abs_of_pos hvpos, hlH,
      ← Real.log_mul hd2ne hHpos.ne']
    exact Real.log_le_log hvpos hvH
  have hcoordLower : ∀ v : ℤ, H ≤ (v : ℝ) → lH ≤ integerLogHeight v := by
    intro v hvH
    have hvpos : (0 : ℝ) < v := by linarith
    have hv0 : v ≠ 0 := by exact_mod_cast hvpos.ne'
    rw [integerLogHeight_eq_log_abs hv0, abs_of_pos hvpos, hlH]
    exact Real.log_le_log hHpos hvH
  have hxUpper := hcoordUpper x hx1 hxH'
  have hyUpper := hcoordUpper y hy1 hyH'
  have hxLower := hcoordLower x hHx
  have hyLower := hcoordLower y hHy
  have hKelogd : ((K : ℝ) + e) * Real.log ((d : ℝ) + 2) ≤ lH := by
    have h1 : Real.log ((d : ℝ) + 2) ≤ k := by linarith
    have h2 : 0 ≤ Real.log ((d : ℝ) + 2) := Real.log_nonneg (by linarith)
    have h3 : ((K : ℝ) + e) * Real.log ((d : ℝ) + 2) ≤ k * Real.log ((d : ℝ) + 2) :=
      mul_le_mul_of_nonneg_right hKek' h2
    have h4 : (k : ℝ) * Real.log ((d : ℝ) + 2) ≤ k * k := mul_le_mul_of_nonneg_left h1 hkpos.le
    linarith
  have hlm : integerLogHeight (evalForm F x y) = Real.log |(evalForm F x y : ℝ)| :=
    integerLogHeight_eq_log_abs hm
  have hΦ0 : 0 ≤ integerLogHeight (evalForm F x y) := Real.log_nonneg (le_max_left _ _)
  rw [← hlm] at hcon
  obtain ⟨J, hJeq⟩ : ∃ J : ℝ, J = 4 * ((d : ℝ) + 2) * lH := ⟨_, rfl⟩
  have hJpos : 0 < J := by
    rw [hJeq]
    have : (0 : ℝ) < 4 * ((d : ℝ) + 2) := by positivity
    exact mul_pos this hlHpos
  have hJ4 : J / 4 = ((d : ℝ) + 2) * lH := by rw [hJeq]; ring
  have hlHJ : lH ≤ J := by rw [hJeq]; linarith
  obtain ⟨lam, hlameq⟩ : ∃ lam : ℝ, lam = lH / J := ⟨_, rfl⟩
  obtain ⟨s, hseq⟩ : ∃ s : ℝ, s = 1 / ((K : ℝ) + e) := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by rw [hseq]; positivity
  have hlam0 : 0 ≤ lam := by
    rw [hlameq]
    exact div_nonneg hlHpos.le hJpos.le
  obtain ⟨τ, hτeq⟩ : ∃ τ : Fin 3 → ℝ, τ = fun l => integerLogHeight (encodedPoint F x y l) / J :=
    ⟨_, rfl⟩
  have hτJ : ∀ l, τ l * J = integerLogHeight (encodedPoint F x y l) := fun l => by
    rw [hτeq, div_mul_cancel₀ _ hJpos.ne']
  have hτ0 : ∀ l, 0 ≤ τ l := fun l => by
    rw [hτeq]
    exact div_nonneg (Real.log_nonneg (le_max_left _ _)) hJpos.le
  have hz0 : encodedPoint F x y 0 = x := rfl
  have hz1 : encodedPoint F x y 1 = y := rfl
  have hz2 : encodedPoint F x y 2 = evalForm F x y := rfl
  have hzJ : ∀ l, integerLogHeight (encodedPoint F x y l) ≤ J / 4 := by
    intro l
    rw [hJ4]
    fin_cases l
    · show integerLogHeight x ≤ _
      linarith
    · show integerLogHeight y ≤ _
      linarith
    · show integerLogHeight (evalForm F x y) ≤ _
      linarith
  have hdivlam : ∀ a c : ℝ, a ≤ c * lH → a / J ≤ c * lam := fun a c h => by
    rw [hlameq, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right h hJpos.le
  have hslogd : Real.log ((d : ℝ) + 2) ≤ s * lH := by
    rw [hseq, one_div, inv_mul_eq_div, le_div_iff₀ (show (0 : ℝ) < (K : ℝ) + e by linarith)]
    linarith
  obtain ⟨D, hD0, hDHeight, hWitness⟩ := hN F hF hF10
  have hM0 : x * y * D ≠ 0 := mul_ne_zero (mul_ne_zero hx.ne' hy.ne') hD0
  have hMHeight : integerLogHeight (x * y * D) ≤ k * J := by
    have h1 := integerLogHeight_mul_le (x * y) D
    have h2 := integerLogHeight_mul_le x y
    have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have h3 : J ≤ (k : ℝ) * J := le_mul_of_one_le_left hJpos.le hk1'
    linarith
  have hτdef : ∀ l, τ l = integerLogHeight (encodedPoint F x y l) / J := fun l => by rw [hτeq]
  obtain ⟨p, hp, hpDvd, hkp, hVanish⟩ := hC J (encodedPoint F x y) (valueRelation F) stageFactor
    (stageExponent K (3 * h)) τ
    (stageWeight (lam * ((1 + s) * (K + e) - κ * ((t₀ : ℝ) - 1))) (lam * (4 * h * (1 + s))))
    (x * y * D) (by linarith)
    (fun l => ⟨(hτJ l).ge, le_of_mul_le_mul_right (by rw [hτJ l]; linarith [hzJ l]) hJpos⟩)
    (fun i => ⟨polynomialBound_valueRelation hF.1 hdk_le hk1 hL (hQl.trans hlHJ) i,
      eval_encodedPoint_valueRelation F x y i⟩)
    (by
      intro j hj
      rcases j with _ | _ | j
      · obtain ⟨hγ0_nonneg, hγ0_slack⟩ :=
          stage_zero_weight_bounds hG hlHpos hyLower hJeq hlameq hseq
        refine ⟨fun f => ⟨polynomialBound_stageFactor hk1 hJpos.le 0 f, ?_, ?_, ?_⟩, ?_,
          hγ0_nonneg, ?_⟩
        · fin_cases f
          · show K ≤ k
            omega
          · show 0 ≤ k
            omega
        · rw [eval_encodedPoint_stageFactor_zero]
          fin_cases f
          · exact hy
          · exact one_pos
        · rw [eval_encodedPoint_stageFactor_zero]
          fin_cases f
          · exact hzJ 1
          · show integerLogHeight 1 ≤ J / 4
            rw [integerLogHeight_eq_zero_of_abs_le_one (by norm_num)]
            positivity
        · intro f f' hff
          rw [eval_encodedPoint_stageFactor_zero, eval_encodedPoint_stageFactor_zero]
          fin_cases f <;> fin_cases f' <;> simp at hff ⊢ <;>
            first | exact isCoprime_one_right | exact isCoprime_one_left
        · rw [Fin.sum_univ_two, eval_encodedPoint_stageFactor_zero, eval_encodedPoint_stageFactor_zero]
          show _ ≤ ((K : ℕ) : ℝ) * (integerLogHeight y / J) +
              ((0 : ℕ) : ℝ) * (integerLogHeight 1 / J)
          rw [Nat.cast_zero, zero_mul, add_zero]
          exact hγ0_slack
      · obtain ⟨hγ1_nonneg, hγ1_slack⟩ :=
          stage_one_weight_bounds hG hlHpos hxLower hyLower hJeq hlameq hseq
        refine ⟨fun f => ⟨polynomialBound_stageFactor hk1 hJpos.le (0 + 1) f, ?_, ?_, ?_⟩, ?_,
          hγ1_nonneg, ?_⟩
        · fin_cases f
          · show 3 * h ≤ k
            omega
          · show 3 * h ≤ k
            omega
        · rw [eval_encodedPoint_stageFactor_succ]
          fin_cases f
          · exact hx
          · exact hy
        · rw [eval_encodedPoint_stageFactor_succ]
          fin_cases f
          · exact hzJ 0
          · exact hzJ 1
        · intro f f' hff
          rw [eval_encodedPoint_stageFactor_succ, eval_encodedPoint_stageFactor_succ]
          fin_cases f <;> fin_cases f' <;> simp at hff ⊢ <;>
            first | exact hxy | exact hxy.symm
        · rw [Fin.sum_univ_two, eval_encodedPoint_stageFactor_succ, eval_encodedPoint_stageFactor_succ]
          exact hγ1_slack
      · omega)
    hM0 hMHeight
  have hτ0_le : τ 0 ≤ (1 + s) * lam := by
    rw [hτdef 0]
    exact hdivlam _ _ (by rw [hz0]; linarith)
  have hτ1_le : τ 1 ≤ (1 + s) * lam := by
    rw [hτdef 1]
    exact hdivlam _ _ (by rw [hz1]; linarith)
  have hτ2_le : τ 2 ≤ ((d : ℝ) * (1 + s) - κ) * lam := by
    rw [hτdef 2]
    refine hdivlam _ _ ?_
    rw [hz2]
    have := mul_nonneg (mul_nonneg hd0 hs0) hlHpos.le
    linarith
  obtain ⟨P, hPmem, hPne⟩ := hWitness x y hx hy hxy hm p hp hkp hpDvd lam s τ hlam0 hs0
    (hτ0 0) hτ0_le (hτ0 1) hτ1_le (hτ0 2) hτ2_le
  exact hPne (hVanish P hPmem)

end EffectiveRothReading.PrimeContradiction
