import EffectiveRoth.Basic
import EffectiveRoth.ValueBounds
import RationalAbc.WeightedPoint.Vanishing

/-!
# Polynomial bounds, coordinate evaluations, and stage weights

Reading edition of Alpöge–Anonymous–Claude, project 11, P.M02479 and P.M71398
(with `stageFactor` and `GoodParams` from P.M10391).

For a homogeneous binary form `F` and positive coprime inputs `(x, y)`, the
encoded point `z = (x, y, F(x, y))` annihilates `X₂ - F(X₀, X₁)`. The two-stage
filtration uses factor polynomials evaluating to `(y, 1)` at stage 0 and `(x, y)`
at stage 1. Under `GoodParams`, the normalized stage weights `γ₀` and `γ₁`
remain nonnegative and clear the required weighted logarithmic height sums with
`1 / k` slack.
-/

open MvPolynomial
open RationalAbcReading

noncomputable section

namespace EffectiveRothReading.PointWeights

open EffectiveRothReading.ValueBounds

-- Project 11 · P.M10391 · lines 36–38
/-- Factor polynomials in the two-stage filtration: `![X₁, 1]` at stage `0`,
and `![X₀, X₁]` at positive stages. -/
def stageFactor : ℕ → Fin 2 → MvPolynomial (Fin 3) ℤ
  | 0 => ![X 1, 1]
  | _ + 1 => ![X 0, X 1]

-- Project 11 · P.M10391 · lines 64–66
/-- Admissible parameter tuple `(n, d, k, K, h, e, t₀, κ)` for the positive-input
prime-selection contradiction. -/
def GoodParams (n d k K h e t₀ : ℕ) (κ : ℝ) : Prop :=
  1 ≤ t₀ ∧ 1 ≤ h ∧ 4 ≤ K + e ∧ 0 < n ∧ n ≤ k ∧ 3 * h ≤ k ∧ K + e ≤ k ∧ 4 * (d + 2) ≤ k ∧
    0 ≤ κ ∧ κ * ((t₀ : ℝ) - 1) ≤ K + e + 1 ∧
    (e : ℝ) + 1 + 4 * ((d : ℝ) + 2) / k ≤ κ * ((t₀ : ℝ) - 1)

section PolynomialAndEvalBounds

-- Project 11 · P.M02479 · lines 10–23
/-- Degree and coefficient logarithmic height bound for `valueRelation F j`. -/
theorem polynomialBound_valueRelation {d k Q : ℕ} {J : ℝ} {F : MvPolynomial (Fin 2) ℤ}
    (hF : F.IsHomogeneous d) (hdk : d ≤ k) (hk : 1 ≤ k) (hL : 1 ≤ formNorm F)
    (hQ : (Q : ℝ) * Real.log (formNorm F) ≤ J) (j : Unit) :
    PolynomialBound k Q J (valueRelation F j) := by
  refine ⟨?_, fun a => ?_⟩
  · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · rw [totalDegree_X]
      exact hk
    · exact (totalDegree_rename_le _ _).trans (hF.totalDegree_le.trans hdk)
  · have h1 := integerLogHeight_le_log hL (abs_coeff_valueRelation_le_formNorm F hL a j)
    have h2 : (Q : ℝ) * integerLogHeight ((valueRelation F j).coeff a) ≤ Q * Real.log (formNorm F) :=
      mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    linarith

-- Project 11 · P.M02479 · lines 25–32
/-- The encoded point `(x, y, F(x, y))` is a root of `valueRelation F j`. -/
theorem eval_encodedPoint_valueRelation (F : MvPolynomial (Fin 2) ℤ) (x y : ℤ) (j : Unit) :
    eval (encodedPoint F x y) (valueRelation F j) = 0 := by
  simp only [valueRelation, map_sub, eval_X, eval_rename]
  have hcomp : (encodedPoint F x y ∘ Fin.castSucc : Fin 2 → ℤ) = ![x, y] := by
    funext i
    fin_cases i <;> rfl
  rw [hcomp]
  exact sub_self _

-- Project 11 · P.M02479 · lines 34–53
/-- Degree and coefficient logarithmic height bound for every factor polynomial `stageFactor j f`. -/
theorem polynomialBound_stageFactor {k Q : ℕ} {J : ℝ} (hk : 1 ≤ k) (hJ : 0 ≤ J)
    (j : ℕ) (f : Fin 2) :
    PolynomialBound k Q J (stageFactor j f) := by
  have key : ∀ P : MvPolynomial (Fin 3) ℤ,
      P.totalDegree ≤ 1 → (∀ a, |P.coeff a| ≤ 1) → PolynomialBound k Q J P :=
    fun P hP hc => ⟨hP.trans hk, fun a => by
      rw [integerLogHeight_eq_zero_of_abs_le_one (hc a), mul_zero]
      exact hJ⟩
  have hX : ∀ i : Fin 3, PolynomialBound k Q J (X i) := fun i =>
    key _ (totalDegree_X i).le fun a => by
      rw [coeff_X]
      split_ifs <;> simp
  have h1 : PolynomialBound k Q J (1 : MvPolynomial (Fin 3) ℤ) :=
    key _ (by rw [totalDegree_one]; omega) fun a => by
      rw [coeff_one]
      split_ifs <;> simp
  rcases j with _ | j <;> fin_cases f
  · exact hX 1
  · exact h1
  · exact hX 0
  · exact hX 1

-- Project 11 · P.M02479 · lines 55–57
/-- Evaluating `stageFactor 0` at `encodedPoint F x y` gives `![y, 1]`. -/
theorem eval_encodedPoint_stageFactor_zero (F : MvPolynomial (Fin 2) ℤ) (x y : ℤ) (f : Fin 2) :
    eval (encodedPoint F x y) (stageFactor 0 f) = ![y, 1] f := by
  fin_cases f <;> simp [stageFactor, encodedPoint]

-- Project 11 · P.M02479 · lines 59–61
/-- Evaluating `stageFactor (j + 1)` at `encodedPoint F x y` gives `![x, y]`. -/
theorem eval_encodedPoint_stageFactor_succ (F : MvPolynomial (Fin 2) ℤ) (x y : ℤ)
    (j : ℕ) (f : Fin 2) :
    eval (encodedPoint F x y) (stageFactor (j + 1) f) = ![x, y] f := by
  fin_cases f <;> simp [stageFactor, encodedPoint]

end PolynomialAndEvalBounds

section StageWeightInequalities

-- Project 11 · P.M71398 · lines 9–37
/-- Nonnegativity and `1 / k` slack inequality for the stage-0 weight `γ₀`. -/
theorem stage_zero_weight_bounds {n d k K h e t₀ : ℕ} {κ lH ly J lam s : ℝ}
    (hG : GoodParams n d k K h e t₀ κ) (hlH : 0 < lH) (hly : lH ≤ ly)
    (hJ : J = 4 * ((d : ℝ) + 2) * lH) (hlam : lam = lH / J) (hs : s = 1 / ((K : ℝ) + e)) :
    0 ≤ lam * ((1 + s) * (K + e) - κ * ((t₀ : ℝ) - 1)) ∧
      lam * ((1 + s) * (K + e) - κ * ((t₀ : ℝ) - 1)) + 1 / k ≤ K * (ly / J) := by
  obtain ⟨-, -, hKe4, -, -, -, -, -, -, hκup, hκlow⟩ := hG
  have hD : (0 : ℝ) < (d : ℝ) + 2 := by positivity
  have hKe4' : (4 : ℝ) ≤ (K : ℝ) + e := by exact_mod_cast hKe4
  have hJpos : 0 < J := by rw [hJ]; positivity
  have hlamval : lam = 1 / (4 * ((d : ℝ) + 2)) := by
    rw [hlam, hJ]; field_simp
  have hlam0 : 0 ≤ lam := by rw [hlamval]; positivity
  have hsK : (1 + s) * ((K : ℝ) + e) = K + e + 1 := by
    rw [hs]; field_simp
  rw [hsK]
  refine ⟨mul_nonneg hlam0 (by linarith), ?_⟩
  have h1 : (K : ℝ) * lam ≤ K * (ly / J) := by
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg K)
    rw [hlam]; exact div_le_div_of_nonneg_right hly hJpos.le
  have h2 : 1 / (k : ℝ) ≤ lam * (κ * ((t₀ : ℝ) - 1) - e - 1) := by
    have h3 : 4 * ((d : ℝ) + 2) / k ≤ κ * ((t₀ : ℝ) - 1) - e - 1 := by linarith
    calc 1 / (k : ℝ) = 1 / (4 * ((d : ℝ) + 2)) * (4 * ((d : ℝ) + 2) / k) := by
          field_simp
      _ ≤ _ := by rw [hlamval]; exact mul_le_mul_of_nonneg_left h3 (by positivity)
  have h4 : lam * ((K : ℝ) + e + 1 - κ * ((t₀ : ℝ) - 1)) =
      K * lam - lam * (κ * ((t₀ : ℝ) - 1) - e - 1) := by ring
  rw [h4]
  linarith

-- Project 11 · P.M71398 · lines 39–73
/-- Nonnegativity and `1 / k` slack inequality for the stage-1 weight `γ₁`. -/
theorem stage_one_weight_bounds {n d k K h e t₀ : ℕ} {κ lH lx ly J lam s : ℝ}
    (hG : GoodParams n d k K h e t₀ κ) (hlH : 0 < lH) (hlx : lH ≤ lx) (hly : lH ≤ ly)
    (hJ : J = 4 * ((d : ℝ) + 2) * lH) (hlam : lam = lH / J) (hs : s = 1 / ((K : ℝ) + e)) :
    0 ≤ lam * (4 * h * (1 + s)) ∧
      lam * (4 * h * (1 + s)) + 1 / k ≤ (3 * h : ℕ) * (lx / J) + (3 * h : ℕ) * (ly / J) := by
  obtain ⟨-, hh, hKe4, -, -, -, -, hdk, -, -, -⟩ := hG
  have hD : (0 : ℝ) < (d : ℝ) + 2 := by positivity
  have hKe4' : (4 : ℝ) ≤ (K : ℝ) + e := by exact_mod_cast hKe4
  have hh' : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hdk' : 4 * ((d : ℝ) + 2) ≤ k := by exact_mod_cast hdk
  have hJpos : 0 < J := by rw [hJ]; positivity
  have hlamval : lam = 1 / (4 * ((d : ℝ) + 2)) := by
    rw [hlam, hJ]; field_simp
  have hlam0 : 0 ≤ lam := by rw [hlamval]; positivity
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have hsle : s ≤ 1 / 4 := by
    rw [hs]; exact one_div_le_one_div_of_le (by norm_num) hKe4'
  refine ⟨mul_nonneg hlam0 (by positivity), ?_⟩
  have hx : lam ≤ lx / J := by rw [hlam]; exact div_le_div_of_nonneg_right hlx hJpos.le
  have hy : lam ≤ ly / J := by rw [hlam]; exact div_le_div_of_nonneg_right hly hJpos.le
  have hx3 : (3 * h : ℕ) * lam ≤ (3 * h : ℕ) * (lx / J) :=
    mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)
  have hy3 : (3 * h : ℕ) * lam ≤ (3 * h : ℕ) * (ly / J) :=
    mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg _)
  have hs4 : (lam * 4 * h) * s ≤ (lam * 4 * h) * (1 / 4) :=
    mul_le_mul_of_nonneg_left hsle (by positivity)
  have hk : 1 / (k : ℝ) ≤ h * lam := by
    calc 1 / (k : ℝ) ≤ 1 / (4 * ((d : ℝ) + 2)) := one_div_le_one_div_of_le (by positivity) hdk'
      _ = 1 * lam := by rw [hlamval, one_mul]
      _ ≤ h * lam := mul_le_mul_of_nonneg_right hh' hlam0
  push_cast at hx3 hy3 ⊢
  have h5 : lam * (4 * h * (1 + s)) = 4 * h * lam + (lam * 4 * h) * s := by ring
  rw [h5]
  linarith

end StageWeightInequalities

end EffectiveRothReading.PointWeights
