/- Reading edition
Proves that bounded curve representations persist under addition, multiplication,
inversion and differentiation, using coefficient estimates and implicit differentiation of
the model equation.
-/

module
public import P.Consequences.S.SylvesterCofactorHeightBounds

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2.CurveHeightComparison
open ArithmeticResults.Curves2
open NumberField Module Polynomial IntermediateField ArithmeticCore.V ArithmeticCore.V.Vojta StatementData

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {G : ℕ → ℕ}

lemma degree_compatible_mono {t y : K} {g g' : ℕ} {H H' : ℝ} {f : K} (hf : DegreeCompatible F t y g H f) (hg : g ≤ g')
    (hH : H ≤ H') : DegreeCompatible F t y g' H' f := by
  obtain ⟨A, B, hB, hA, hBAux, hAH, hB8, he⟩ := hf
  exact ⟨A, B, hB, ⟨hA.1.trans hg, fun i => (hA.2 i).trans hg⟩, hBAux.trans hg,
    fun i j => (hAH i j).trans hH, fun j => (hB8 j).trans hH, he⟩

lemma ht_zero_le : ht (0 : F) ≤ 0 := by
  simpa using ht_sum_le_log_card_add_sum3 (∅ : Finset ℕ) (fun _ => (0 : F))

lemma ht_sum_le_of_uniform_bound {ι : Type*} (s : Finset ι) (x : ι → F) {M : ℝ}
    (hx : ∀ i ∈ s, ht (x i) ≤ M) : ht (∑ i ∈ s, x i) ≤ Real.log s.card + s.card * M := by
  refine (ht_sum_le_log_card_add_sum3 s x).trans ?_
  have := Finset.sum_le_card_nsmul s (fun i => ht (x i)) M hx
  simp only [nsmul_eq_mul] at this
  linarith

lemma quadratic_and_linear_le_self_power (g : ℕ) :
    2 * (2 * g + 1) ^ 2 ≤ (g + 2) ^ (g + 2) ∧ 4 * (2 * g + 1) ≤ (g + 2) ^ (g + 2) := by
  rcases Nat.lt_or_ge g 2 with hg | hg
  · interval_cases g <;> norm_num
  · have h4 : (g + 2) ^ 4 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have e : (g + 2) ^ 4 = (g + 2) ^ 2 * (g + 2) ^ 2 := by ring
    have hSixteenLe : 16 ≤ (g + 2) ^ 2 := by nlinarith
    constructor <;> nlinarith

lemma log_two_mul_add_one_bounds (g : ℕ) :
    0 ≤ Real.log (2 * g + 1) ∧ Real.log (2 * g + 1) ≤ 2 * g := by
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  refine ⟨Real.log_nonneg (by linarith), ?_⟩
  have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * g + 1 by positivity)
  linarith

lemma ht_coeff_mul_le2 {p q : F[X]} {d : ℕ} {h k : ℝ} (hp : p.natDegree ≤ d)
    (hq : q.natDegree ≤ d) (hph : ∀ j, ht (p.coeff j) ≤ h) (hSumLeHalf : ∀ j, ht (q.coeff j) ≤ k)
    (h0 : 0 ≤ h) (hK6 : 0 ≤ k) (j : ℕ) :
    ht ((p * q).coeff j) ≤ Real.log (2 * d + 1) + (2 * d + 1) * (h + k) := by
  obtain ⟨hLBound, -⟩ := log_two_mul_add_one_bounds d
  have hR : 0 ≤ Real.log (2 * d + 1) + (2 * d + 1) * (h + k) := by positivity
  by_cases hj : j ≤ 2 * d
  · rw [coeff_mul]
    refine (ht_sum_le_of_uniform_bound _ _ (M := h + k) fun x _ =>
      (ht_mul_le2 _ _).trans (add_le_add (hph _) (hSumLeHalf _))).trans ?_
    rw [Finset.Nat.card_antidiagonal]
    have hc : ((j + 1 : ℕ) : ℝ) ≤ 2 * d + 1 := by exact_mod_cast (by omega : j + 1 ≤ 2 * d + 1)
    exact add_le_add (Real.log_le_log (by positivity) hc)
      (mul_le_mul_of_nonneg_right hc (by linarith))
  · rw [coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt (natDegree_mul_le.trans (add_le_add hp hq)) (by omega))]
    exact ht_zero_le.trans hR

lemma represents_add (hG : Good G) {t y : K} {g : ℕ} {H : ℝ} (hH : 0 ≤ H) {a b : K}
    (ha : DegreeCompatible F t y g H a) (hb : DegreeCompatible F t y g H b) : DegreeCompatible F t y (G g) (G g * (1 + H)) (a + b) := by
  obtain ⟨A₁, B₁, hB₁, hA₁, hBFirstAux, hAFirstSpec, hBFirstSpec, he₁⟩ := ha
  obtain ⟨A₂, B₂, hB₂, hA₂, hBSecondAux, hASecondSpec, hBSecondSpec, he₂⟩ := hb
  obtain ⟨hLBound, hL⟩ := log_two_mul_add_one_bounds g
  obtain ⟨s1, s2⟩ := quadratic_and_linear_le_self_power g
  have hgGrowth := hG.2 g
  have hIndexWeightEq : 2 * g ≤ G g := by nlinarith
  have hβ : (4 * (2 * g + 1) : ℝ) ≤ G g := by exact_mod_cast s2.trans hgGrowth
  have hLogTwoLeOne : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  refine ⟨A₁ * C B₂ + A₂ * C B₁, B₁ * B₂, mul_ne_zero hB₁ hB₂, ⟨?_, fun i => ?_⟩, ?_,
    fun i j => ?_, fun j => ?_, ?_⟩
  · refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact natDegree_mul_le.trans (by rw [natDegree_C, add_zero]; exact hA₁.1.trans (by omega))
    · exact natDegree_mul_le.trans (by rw [natDegree_C, add_zero]; exact hA₂.1.trans (by omega))
  · rw [coeff_add, coeff_mul_C, coeff_mul_C]
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact natDegree_mul_le.trans (by have := hA₁.2 i; omega)
    · exact natDegree_mul_le.trans (by have := hA₂.2 i; omega)
  · exact natDegree_mul_le.trans (by omega)
  · rw [coeff_add, coeff_mul_C, coeff_mul_C, coeff_add]
    refine (ht_add_le2 _ _).trans ?_
    have h1 := ht_coeff_mul_le2 (hA₁.2 i) hBSecondAux (hAFirstSpec i) hBSecondSpec hH hH j
    have h2 := ht_coeff_mul_le2 (hA₂.2 i) hBFirstAux (hASecondSpec i) hBFirstSpec hH hH j
    nlinarith
  · have h1 := ht_coeff_mul_le2 hBFirstAux hBSecondAux hBFirstSpec hBSecondSpec hH hH j
    nlinarith
  · rw [eval₂_add, eval₂_mul, eval₂_mul, ← he₁, ← he₂, eval₂_C, eval₂_C]
    simp only [map_mul, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    ring

lemma ht_coeff_coeff_mul_le {A₁ A₂ : F[X][X]} {g : ℕ} {H : ℝ} (hA₁ : DegreeLe2 A₁ g)
    (hA₂ : DegreeLe2 A₂ g) (hAFirstSpec : ∀ i j, ht ((A₁.coeff i).coeff j) ≤ H)
    (hASecondSpec : ∀ i j, ht ((A₂.coeff i).coeff j) ≤ H) (hH : 0 ≤ H) (i j : ℕ) :
    ht (((A₁ * A₂).coeff i).coeff j) ≤
      Real.log (2 * g + 1) + (2 * g + 1) * (Real.log (2 * g + 1) + (2 * g + 1) * (H + H)) := by
  obtain ⟨hLBound, -⟩ := log_two_mul_add_one_bounds g
  have hR : 0 ≤ Real.log (2 * g + 1) + (2 * g + 1) * (H + H) := by positivity
  by_cases hi : i ≤ 2 * g
  · have hValLe7 : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal i,
        ht ((A₁.coeff x.1 * A₂.coeff x.2).coeff j) ≤
          Real.log (2 * g + 1) + (2 * g + 1) * (H + H) := fun x _ =>
      ht_coeff_mul_le2 (hA₁.2 x.1) (hA₂.2 x.2) (hAFirstSpec x.1) (hASecondSpec x.2) hH hH j
    have hs := ht_sum_le_of_uniform_bound _ _ hValLe7
    rw [coeff_mul, finsetSum_coeff]
    refine hs.trans ?_
    rw [Finset.Nat.card_antidiagonal]
    have hc : ((i + 1 : ℕ) : ℝ) ≤ 2 * g + 1 := by exact_mod_cast (by omega : i + 1 ≤ 2 * g + 1)
    exact add_le_add (Real.log_le_log (by positivity) hc) (mul_le_mul_of_nonneg_right hc hR)
  · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (natDegree_mul_le.trans
      (add_le_add hA₁.1 hA₂.1)) (by omega)), coeff_zero]
    refine ht_zero_le.trans ?_
    positivity

lemma represents_real_smul (hG : Good G) {t y : K} {g : ℕ} {H : ℝ} (hH : 0 ≤ H) {a b : K}
    (ha : DegreeCompatible F t y g H a) (hb : DegreeCompatible F t y g H b) : DegreeCompatible F t y (G g) (G g * (1 + H)) (a * b) := by
  obtain ⟨A₁, B₁, hB₁, hA₁, hBFirstAux, hAFirstSpec, hBFirstSpec, he₁⟩ := ha
  obtain ⟨A₂, B₂, hB₂, hA₂, hBSecondAux, hASecondSpec, hBSecondSpec, he₂⟩ := hb
  obtain ⟨hLBound, hL⟩ := log_two_mul_add_one_bounds g
  obtain ⟨s1, s2⟩ := quadratic_and_linear_le_self_power g
  have hgGrowth := hG.2 g
  have hIndexWeightEq : 2 * g ≤ G g := by nlinarith
  have hβ : (2 * (2 * g + 1) ^ 2 : ℝ) ≤ G g := by exact_mod_cast s1.trans hgGrowth
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have p1 := mul_le_mul_of_nonneg_right hβ hH
  have p2 : (2 * g + 1) * Real.log (2 * g + 1) ≤ (2 * g + 1) * (2 * g) :=
    mul_le_mul_of_nonneg_left hL (by positivity)
  refine ⟨A₁ * A₂, B₁ * B₂, mul_ne_zero hB₁ hB₂, ⟨?_, fun i => ?_⟩, ?_,
    fun i j => ?_, fun j => ?_, ?_⟩
  · exact natDegree_mul_le.trans (by have := hA₁.1; have := hA₂.1; omega)
  · rw [coeff_mul]
    refine natDegree_sum_le_of_forall_le _ _ fun x _ => natDegree_mul_le.trans ?_
    have := hA₁.2 x.1; have := hA₂.2 x.2; omega
  · exact natDegree_mul_le.trans (by omega)
  · refine (ht_coeff_coeff_mul_le hA₁ hA₂ hAFirstSpec hASecondSpec hH i j).trans ?_
    have e : (2 * (g : ℝ) + 1) * (Real.log (2 * g + 1) + (2 * g + 1) * (H + H)) =
        (2 * g + 1) * Real.log (2 * g + 1) + 2 * (2 * g + 1) ^ 2 * H := by ring
    rw [e]
    nlinarith
  · have h1 := ht_coeff_mul_le2 hBFirstAux hBSecondAux hBFirstSpec hBSecondSpec hH hH j
    have hFirstProduct : (2 * g + 1 : ℝ) ≤ (2 * g + 1) ^ 2 := by nlinarith
    have hSecondProduct : (2 * g + 1 : ℝ) * (H + H) ≤ 2 * (2 * g + 1) ^ 2 * H := by nlinarith
    nlinarith
  · rw [eval₂_mul, ← he₁, ← he₂]
    simp only [map_mul]
    ring

lemma size_bound_C_mul_of_le {G : ℕ → ℕ} (hG : Good G) {B : F[X]} {V : F[X][X]}
    {g c : ℕ} {H : ℝ} (hH : 0 ≤ H) (hSign5 : g ≤ c) (hBAux : B.natDegree ≤ g)
    (hB8 : ∀ j, ht (B.coeff j) ≤ H) (hV : DegreeHeightBound2 V c (c * (1 + H))) :
    DegreeHeightBound2 (C B * V) (G c) (G c * (1 + H)) := by
  have hPowBound8 : (2 * c + 1) * (c + 2) ≤ G c := by
    refine le_trans ?_ (hG.2 c)
    have h1 : 2 * c + 1 ≤ (c + 2) ^ (c + 1) := by
      rcases c with _ | c
      · simp
      · have : (c + 1 + 2) ^ 2 ≤ (c + 1 + 2) ^ (c + 1 + 1) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        nlinarith
    calc (2 * c + 1) * (c + 2) ≤ (c + 2) ^ (c + 1) * (c + 2) := Nat.mul_le_mul_right _ h1
      _ = (c + 2) ^ (c + 2) := by ring
  have hMonoEq : 2 * c ≤ G c := le_trans (by nlinarith) hPowBound8
  refine ⟨⟨?_, fun i => ?_⟩, fun i j => ?_⟩
  · exact (natDegree_C_mul_le _ _).trans (hV.1.1.trans (by omega))
  · rw [coeff_C_mul]
    exact (natDegree_mul_le).trans (by have := hV.1.2 i; omega)
  · rw [coeff_C_mul]
    have hGNonneg : (0 : ℝ) ≤ G c * (1 + H) := by positivity
    by_cases hj : g + c < j
    · rw [coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt (natDegree_mul_le) (by have := hV.1.2 i; omega))]
      have := ht_nat_cast_le_log2 (F := F) 0
      simp only [Nat.cast_zero, Real.log_zero] at this
      linarith
    · replace hj := not_lt.mp hj
      rw [coeff_mul]
      refine (ht_sum_le_log_card_add_sum3 _ _).trans ?_
      have hValLe7 : ∀ x : ℕ × ℕ,
          ht (B.coeff x.1 * (V.coeff i).coeff x.2) ≤ H + c * (1 + H) := fun x =>
        (ht_mul_le2 _ _).trans (add_le_add (hB8 _) (hV.2 _ _))
      refine (add_le_add le_rfl (Finset.sum_le_sum fun x _ => hValLe7 x)).trans ?_
      rw [Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]
      have hj1 : ((j + 1 : ℕ) : ℝ) ≤ 2 * c + 1 := by exact_mod_cast (by omega : j + 1 ≤ 2 * c + 1)
      have hLogBound28 : Real.log ((j + 1 : ℕ) : ℝ) ≤ (j + 1 : ℕ) := by
        have := Real.log_le_sub_one_of_pos (x := ((j + 1 : ℕ) : ℝ)) (by positivity)
        linarith
      have hPowBound28 : ((2 * c + 1 : ℕ) : ℝ) * ((c + 2 : ℕ) : ℝ) ≤ G c := by exact_mod_cast hPowBound8
      push_cast at hPowBound28 hj1 hLogBound28 ⊢
      have hc : (0 : ℝ) ≤ c := by positivity
      have e1 : Real.log (↑j + 1) + (↑j + 1) * (H + ↑c * (1 + H)) ≤
          (↑j + 1) * ((1 + c) * (1 + H)) := by nlinarith
      have e2 : (↑j + 1) * ((1 + (c : ℝ)) * (1 + H)) ≤ (2 * c + 1) * (c + 2) * (1 + H) := by
        have : (1 + (c : ℝ)) ≤ c + 2 := by linarith
        have hOneH : (0 : ℝ) ≤ 1 + H := by linarith
        calc (↑j + 1) * ((1 + (c : ℝ)) * (1 + H)) ≤ (2 * c + 1) * ((c + 2) * (1 + H)) := by
              apply mul_le_mul hj1 (mul_le_mul_of_nonneg_right this hOneH) (by positivity)
                (by positivity)
          _ = (2 * c + 1) * (c + 2) * (1 + H) := by ring
      have e3 : (2 * (c : ℝ) + 1) * (c + 2) * (1 + H) ≤ G c * (1 + H) :=
        mul_le_mul_of_nonneg_right hPowBound28 (by linarith)
      linarith

lemma degree_compatible_inv2 (hG : Good G) {P : F[X][X]} {t y : K} {g : ℕ} {H : ℝ} (hM : importedIsModel P t y)
    (hP : DegreeLe2 P g) (hPointMem2 : height2 P ≤ H) {a : K} (ha : DegreeCompatible F t y g H a) :
    DegreeCompatible F t y (G^[4] g) (G^[4] g * (1 + H)) a⁻¹ := by
  have hH : 0 ≤ H := (height_nonneg_and_coeff_ht_le P 0 0).1.trans hPointMem2
  have hc0 : (0 : ℝ) ≤ G^[4] g * (1 + H) := by positivity
  have hz : ht (0 : F) ≤ 0 := by
    have := ht_nat_cast_le_log2 (F := F) 0
    simpa using this
  have ho : ht (1 : F) ≤ 0 := by
    have := ht_nat_cast_le_log2 (F := F) 1
    simpa using this
  have mono : ∀ i j, i ≤ j → G^[i] g ≤ G^[j] g := fun i j hij =>
    (growth_closure_properties_hold G hG).2.2.2.1 i j g g hij le_rfl
  obtain ⟨A, B, hB, hA, hBAux, hAH, hB8, he⟩ := ha
  by_cases ha0 : a = 0
  · subst ha0
    refine ⟨0, 1, one_ne_zero, ⟨by simp, fun i => by simp⟩, by simp, fun i j => ?_, fun j => ?_,
      by simp⟩
    · simpa using hz.trans hc0
    · rw [coeff_one]
      split_ifs
      · exact ho.trans hc0
      · exact hz.trans hc0
  · have hBt : aeval t B ≠ 0 := fun h => hM.transcendental ⟨B, hB, h⟩
    have hNonneg : evalBivariate5 t y A ≠ 0 := by
      rw [evalBivariate5, ← he]
      exact mul_ne_zero hBt ha0
    have hPs : DegreeHeightBound2 P g H := ⟨hP, fun i j => (height_nonneg_and_coeff_ht_le P i j).2.trans hPointMem2⟩
    have hAs : DegreeHeightBound2 A g H := ⟨hA, hAH⟩
    obtain ⟨V, R, hR, hV, hEval6, hVAux8⟩ := exists_bounded_multiplier_and_denominator hG hM hPs hAs hH hNonneg
    have hThreeLtFour : G^[4] g = G (G^[3] g) := Function.iterate_succ_apply' G 3 g
    have key := size_bound_C_mul_of_le hG hH (mono 0 3 (by norm_num)) hBAux hB8 hV
    rw [← hThreeLtFour] at key
    have hRAux : R.natDegree ≤ G^[3] g := by simpa using hEval6.1.2 0
    have hThreeLeL : ((G^[3] g : ℕ) : ℝ) * (1 + H) ≤ G^[4] g * (1 + H) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast mono 3 4 (by norm_num)) (by linarith)
    refine ⟨C B * V, R, hR, key.1, hRAux.trans (mono 3 4 (by norm_num)), key.2,
      fun j => ?_, ?_⟩
    · have := hEval6.2 0 j
      simp only [coeff_C_zero] at this
      exact this.trans hThreeLeL
    · have hResultant2 : evalBivariate5 t y V * (aeval t B * a) = aeval t R := by rw [he]; exact hVAux8
      rw [eval₂_mul, eval₂_C]
      change aeval t R * a⁻¹ = aeval t B * evalBivariate5 t y V
      rw [← hResultant2]
      field_simp

def coeffDerivative6 (A : F[X][X]) : F[X][X] := A.sum fun n c => monomial n (derivative c)

omit [NumberField F] in
lemma coeff_derivative_add4 (A B : F[X][X]) :
    coeffDerivative6 (A + B) = coeffDerivative6 A + coeffDerivative6 B := by
  unfold coeffDerivative6
  exact Polynomial.sum_add_index _ _ _ (fun _ => by simp) (fun _ _ _ => by simp)

omit [NumberField F] in
lemma coeff_derivative_monomial3 (n : ℕ) (c : F[X]) :
    coeffDerivative6 (monomial n c) = monomial n (derivative c) := by
  unfold coeffDerivative6
  exact Polynomial.sum_monomial_index _ _ (by simp)

omit [NumberField F] in
lemma coeff_coeff_derivative2 (A : F[X][X]) (i : ℕ) :
    (coeffDerivative6 A).coeff i = derivative (A.coeff i) := by
  induction A using Polynomial.induction_on' with
  | add p q hp hq => rw [coeff_derivative_add4, coeff_add, hp, hq, coeff_add, derivative_add]
  | monomial n c =>
    rw [coeff_derivative_monomial3, coeff_monomial, coeff_monomial]
    split_ifs <;> simp

omit [NumberField F] in
lemma derivation_chart_pair_eval {D : Derivation F K K} {t y : K} (hD : D t = 1) (A : F[X][X]) :
    D (evalBivariate5 t y A) =
      evalBivariate5 t y (coeffDerivative6 A) + evalBivariate5 t y (derivative A) * D y := by
  induction A using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [evalBivariate5, eval₂_add, map_add, coeff_derivative_add4] at hp hq ⊢
    rw [hp, hq]; ring
  | monomial n c =>
    simp only [evalBivariate5, coeff_derivative_monomial3, derivative_monomial, eval₂_monomial,
      Derivation.leibniz, Derivation.leibniz_pow, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      Derivation.map_aeval, hD, smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast]
    ring

omit [NumberField F] in
lemma model_implicit_derivative_identity {P : F[X][X]} {D : Derivation F K K} {t y : K}
    (hM : importedIsModel P t y) (hD : D t = 1) :
    D y * evalBivariate5 t y (derivative P) = -evalBivariate5 t y (coeffDerivative6 P) := by
  have h0 : evalBivariate5 t y P = 0 := hM.root
  have := derivation_chart_pair_eval (D := D) (y := y) hD P
  rw [h0, map_zero] at this
  linear_combination -this

lemma ht_zero_eq_zero : ht (0 : F) = 0 := by
  simp [StatementData.ht]

lemma ht_mul_index_succ_le {c : F} {i d : ℕ} {h : ℝ} (hc : ht c ≤ h) (h0 : 0 ≤ h)
    (hcz : d < i + 1 → c = 0) : ht (c * ((i : F) + 1)) ≤ Real.log (d + 1) + h := by
  by_cases hi : i + 1 ≤ d
  · have h1 : ht ((i : F) + 1) ≤ Real.log ((i : ℝ) + 1) := by
      have := ht_nat_cast_le_log2 (F := F) (i + 1); push_cast at this; exact this
    have hl : Real.log ((i : ℝ) + 1) ≤ Real.log ((d : ℝ) + 1) :=
      Real.log_le_log (by positivity) (by exact_mod_cast (by omega : i + 1 ≤ d + 1))
    linarith [ht_mul_le2 c ((i : F) + 1)]
  · rw [hcz (by omega), zero_mul, ht_zero_eq_zero]
    have : 0 ≤ Real.log ((d : ℝ) + 1) := Real.log_nonneg (by linarith [(d.cast_nonneg : (0 : ℝ) ≤ d)])
    linarith

lemma size_bound_derivative {X : F[X][X]} {d : ℕ} {h : ℝ} (hX : DegreeHeightBound2 X d h) (h0 : 0 ≤ h) :
    DegreeHeightBound2 (derivative X) d (Real.log (d + 1) + h) := by
  have e : ∀ i : ℕ, ((i : F[X]) + 1) = C ((i : F) + 1) := fun i => by simp
  refine ⟨⟨(natDegree_derivative_le X).trans (by have := hX.1.1; omega), fun i => ?_⟩, fun i j => ?_⟩
  · rw [coeff_derivative, e]
    exact (natDegree_mul_C_le _ _).trans (hX.1.2 (i + 1))
  · rw [coeff_derivative, e, coeff_mul_C]
    refine ht_mul_index_succ_le (hX.2 (i + 1) j) h0 fun hi => ?_
    rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hX.1.1 hi), coeff_zero]

lemma size_bound_coeff_derivative {X : F[X][X]} {d : ℕ} {h : ℝ} (hX : DegreeHeightBound2 X d h)
    (h0 : 0 ≤ h) : DegreeHeightBound2 (coeffDerivative6 X) d (Real.log (d + 1) + h) := by
  refine ⟨⟨?_, fun i => ?_⟩, fun i j => ?_⟩
  · refine natDegree_le_iff_coeff_eq_zero.2 fun i hi => ?_
    rw [coeff_coeff_derivative2,
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hX.1.1 (by exact_mod_cast hi)), derivative_zero]
  · rw [coeff_coeff_derivative2]
    exact (natDegree_derivative_le _).trans (by have := hX.1.2 i; omega)
  · rw [coeff_coeff_derivative2, coeff_derivative]
    refine ht_mul_index_succ_le (hX.2 i (j + 1)) h0 fun hj => ?_
    exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hX.1.2 i) hj)

lemma size_bound_C_derivative {B : F[X]} {d : ℕ} {h : ℝ} (hB : B.natDegree ≤ d)
    (hh : ∀ j, ht (B.coeff j) ≤ h) (h0 : 0 ≤ h) :
    DegreeHeightBound2 (C (derivative B)) d (Real.log (d + 1) + h) := by
  refine size_bound_C ((natDegree_derivative_le B).trans (by omega)) (fun j => ?_)
    (by have := Real.log_nonneg (show (1 : ℝ) ≤ d + 1 by linarith [(d.cast_nonneg : (0 : ℝ) ≤ d)])
        linarith)
  rw [coeff_derivative]
  exact ht_mul_index_succ_le (hh (j + 1)) h0 fun hj => coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hB hj)

lemma size_bound_absorb_log (hG : Good G) {X : F[X][X]} {g : ℕ} {H : ℝ} (hH : 0 ≤ H)
    (hX : DegreeHeightBound2 X g (Real.log (g + 1) + H)) : DegreeHeightBound2 X (G^[1] g) (G^[1] g * (1 + H)) := by
  have h1 : g + 1 ≤ G^[1] g := by simpa using (growth_closure_properties_hold G hG).1 g
  have h1r : (g : ℝ) + 1 ≤ G^[1] g := by exact_mod_cast h1
  refine hX.mono (by omega) ?_
  have hl : Real.log (g + 1) ≤ g := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < g + 1 by positivity); linarith
  nlinarith [mul_nonneg (sub_nonneg.2 h1r) (by linarith : (0 : ℝ) ≤ 1 + H),
    mul_nonneg (Nat.cast_nonneg g : (0 : ℝ) ≤ g) hH]

lemma size_bound_iterate_mono (hG : Good G) {X : F[X][X]} {g k k' : ℕ} {H : ℝ} (hH : 0 ≤ H)
    (hk : k ≤ k') (hX : DegreeHeightBound2 X (G^[k] g) (G^[k] g * (1 + H))) :
    DegreeHeightBound2 X (G^[k'] g) (G^[k'] g * (1 + H)) := by
  have hm : G^[k] g ≤ G^[k'] g := (growth_closure_properties_hold G hG).2.2.2.1 k k' g g hk le_rfl
  refine hX.mono hm ?_
  have : (G^[k] g : ℝ) ≤ G^[k'] g := by exact_mod_cast hm
  exact mul_le_mul_of_nonneg_right this (by linarith)

lemma size_bound_absorb_nested_growth (hG : Good G) {X : F[X][X]} {g k j : ℕ} {H : ℝ} (hH : 0 ≤ H)
    (hkj : k < j) (hX : DegreeHeightBound2 X (G^[j] g) (G^[j] g * (1 + G^[k] g * (1 + H)))) :
    DegreeHeightBound2 X (G^[j + 1] g) (G^[j + 1] g * (1 + H)) := by
  have shiftedVertexProduct := growth_closure_properties_hold G hG
  have hj : G^[j] g ≤ G^[j + 1] g := shiftedVertexProduct.2.2.2.1 j (j + 1) g g (by omega) le_rfl
  have hk : G^[k] g + 1 ≤ G^[j] g := by
    have h1 : G^[k] g < G (G^[k] g) := shiftedVertexProduct.1 _
    have h2 : G (G^[k] g) ≤ G^[j] g := by
      rw [← Function.iterate_succ_apply' G k g]
      exact shiftedVertexProduct.2.2.2.1 (k + 1) j g g hkj le_rfl
    omega
  have hsq : G^[j] g * G^[j] g ≤ G^[j + 1] g := (shiftedVertexProduct.2.2.2.2.1 j g _ _ le_rfl le_rfl).2.1
  refine hX.mono hj ?_
  have hCast : (G^[k] g : ℝ) + 1 ≤ G^[j] g := by exact_mod_cast hk
  have hSquareBound7 : (G^[j] g : ℝ) * G^[j] g ≤ G^[j + 1] g := by exact_mod_cast hsq
  have hLBound : (0 : ℝ) ≤ G^[k] g := Nat.cast_nonneg _
  have hIterAux4 : (0 : ℝ) ≤ G^[j] g := Nat.cast_nonneg _
  calc (G^[j] g : ℝ) * (1 + G^[k] g * (1 + H))
      ≤ G^[j] g * ((G^[k] g + 1) * (1 + H)) := by gcongr; nlinarith
    _ ≤ G^[j] g * (G^[j] g * (1 + H)) := by gcongr
    _ ≤ G^[j + 1] g * (1 + H) := by rw [← mul_assoc]; gcongr

lemma size_bound_mul_iterate (hG : Good G) {X Y : F[X][X]} {g k : ℕ} {H : ℝ} (hH : 0 ≤ H)
    (hX : DegreeHeightBound2 X (G^[k] g) (G^[k] g * (1 + H))) (hY : DegreeHeightBound2 Y (G^[k] g) (G^[k] g * (1 + H))) :
    DegreeHeightBound2 (X * Y) (G^[k + 2] g) (G^[k + 2] g * (1 + H)) := by
  have h0 : (0 : ℝ) ≤ G^[k] g * (1 + H) := by positivity
  have := size_bound_mul hG hX hY h0
  rw [← Function.iterate_succ_apply' G k g] at this
  exact size_bound_absorb_nested_growth hG hH (Nat.lt_succ_self k) this

lemma size_bound_add_iterate (hG : Good G) {X Y : F[X][X]} {g k : ℕ} {H : ℝ} (hH : 0 ≤ H)
    (hX : DegreeHeightBound2 X (G^[k] g) (G^[k] g * (1 + H))) (hY : DegreeHeightBound2 Y (G^[k] g) (G^[k] g * (1 + H))) :
    DegreeHeightBound2 (X + Y) (G^[k + 2] g) (G^[k + 2] g * (1 + H)) := by
  have h0 : (0 : ℝ) ≤ G^[k] g * (1 + H) := by positivity
  have := size_bound_add hG hX hY h0
  rw [← Function.iterate_succ_apply' G k g] at this
  exact size_bound_absorb_nested_growth hG hH (Nat.lt_succ_self k) this

lemma degree_compatible_derivation (hG : Good G) {P : F[X][X]} {t y : K} {g : ℕ} {H : ℝ} (hM : importedIsModel P t y)
    (hP : DegreeLe2 P g) (hPointMem2 : height2 P ≤ H) {D : Derivation F K K} (hD : D t = 1) {a : K}
    (ha : DegreeCompatible F t y g H a) : DegreeCompatible F t y (G^[12] g) (G^[12] g * (1 + H)) (D a) := by
  obtain ⟨A, B, hB, hAConditions, hBAux, hAH, hB8, he⟩ := ha
  have hH : 0 ≤ H := (height_nonneg_and_coeff_ht_le P 0 0).1.trans hPointMem2
  have hPs : DegreeHeightBound2 P g H := ⟨hP, fun i j => (height_nonneg_and_coeff_ht_le P i j).2.trans hPointMem2⟩
  have hAs : DegreeHeightBound2 A g H := ⟨hAConditions, hAH⟩
  have hBs : DegreeHeightBound2 (C B) g H := size_bound_C hBAux hB8 hH
  have hLogBound28 : 0 ≤ Real.log ((g : ℝ) + 1) :=
    Real.log_nonneg (by linarith [(g.cast_nonneg : (0 : ℝ) ≤ g)])
  have base : ∀ {X : F[X][X]}, DegreeHeightBound2 X g H → DegreeHeightBound2 X (G^[1] g) (G^[1] g * (1 + H)) :=
    fun hX => size_bound_absorb_log hG hH (hX.mono le_rfl (by linarith))
  have hDependsY : ∀ {X : F[X][X]}, DegreeHeightBound2 X g H →
      DegreeHeightBound2 (derivative X) (G^[1] g) (G^[1] g * (1 + H)) :=
    fun hX => size_bound_absorb_log hG hH (size_bound_derivative hX hH)
  have hTDep : ∀ {X : F[X][X]}, DegreeHeightBound2 X g H →
      DegreeHeightBound2 (coeffDerivative6 X) (G^[1] g) (G^[1] g * (1 + H)) :=
    fun hX => size_bound_absorb_log hG hH (size_bound_coeff_derivative hX hH)
  have hB' : DegreeHeightBound2 (C (derivative B)) (G^[1] g) (G^[1] g * (1 + H)) :=
    size_bound_absorb_log hG hH (size_bound_C_derivative hBAux hB8 hH)
  have boundConstant : DegreeHeightBound2 (derivative P * coeffDerivative6 A) (G^[3] g) (G^[3] g * (1 + H)) :=
    size_bound_mul_iterate hG hH (hDependsY hPs) (hTDep hAs)
  have hTwoLeX2 : DegreeHeightBound2 (derivative A * coeffDerivative6 P) (G^[3] g) (G^[3] g * (1 + H)) :=
    size_bound_mul_iterate hG hH (hDependsY hAs) (hTDep hPs)
  have hXLe2 : DegreeHeightBound2 (derivative P * coeffDerivative6 A + -(derivative A * coeffDerivative6 P))
      (G^[5] g) (G^[5] g * (1 + H)) := size_bound_add_iterate hG hH boundConstant (size_bound_neg hTwoLeX2)
  have LogarithmicDerivationFrames : DegreeHeightBound2 (C B * (derivative P * coeffDerivative6 A +
      -(derivative A * coeffDerivative6 P))) (G^[7] g) (G^[7] g * (1 + H)) :=
    size_bound_mul_iterate hG hH (size_bound_iterate_mono hG hH (by norm_num) (base hBs)) hXLe2
  have SpecializationNormBounds : DegreeHeightBound2 (derivative P * A) (G^[3] g) (G^[3] g * (1 + H)) :=
    size_bound_mul_iterate hG hH (hDependsY hPs) (base hAs)
  have pointAtSix : DegreeHeightBound2 (C (derivative B) * (derivative P * A)) (G^[5] g) (G^[5] g * (1 + H)) :=
    size_bound_mul_iterate hG hH (size_bound_iterate_mono hG hH (by norm_num) hB') SpecializationNormBounds
  have hN : DegreeHeightBound2 (C B * (derivative P * coeffDerivative6 A +
      -(derivative A * coeffDerivative6 P)) + -(C (derivative B) * (derivative P * A)))
      (G^[9] g) (G^[9] g * (1 + H)) :=
    size_bound_add_iterate hG hH LogarithmicDerivationFrames (size_bound_neg (size_bound_iterate_mono hG hH (by norm_num) pointAtSix))
  have M0 : DegreeHeightBound2 (C B * C B) (G^[1] g) (G^[1] g * (1 + H)) := by
    simpa using size_bound_mul hG hBs hBs hH
  have hMs : DegreeHeightBound2 (C B * C B * derivative P) (G^[3] g) (G^[3] g * (1 + H)) :=
    size_bound_mul_iterate hG hH M0 (hDependsY hPs)
  have hPowLe3 : DegreeHeightBound2 P (G^[3] g) (G^[3] g * (1 + H)) :=
    size_bound_iterate_mono hG hH (by norm_num) (base hPs)
  have hBezout3 : ∀ X Y : F[X][X], evalBivariate5 t y (X * Y) = evalBivariate5 t y X * evalBivariate5 t y Y :=
    fun X Y => eval₂_mul _ _
  have eA : ∀ X Y : F[X][X], evalBivariate5 t y (X + Y) = evalBivariate5 t y X + evalBivariate5 t y Y :=
    fun X Y => eval₂_add _ _
  have hCancel3 : ∀ X : F[X][X], evalBivariate5 t y (-X) = -evalBivariate5 t y X := fun X => by simp only [evalBivariate5, eval₂_neg]
  have hEvalAux7 : ∀ Z : F[X], evalBivariate5 t y (C Z) = aeval t Z := fun Z => eval₂_C _ _
  have hNonneg6 : aeval t B ≠ 0 := fun h => hM.transcendental ⟨B, hB, h⟩
  have hTerm6 : evalBivariate5 t y (derivative P) ≠ 0 := model_derivative_eval_ne_zero2 hM
  have hMBound : evalBivariate5 t y (C B * C B * derivative P) ≠ 0 := by
    rw [hBezout3, hBezout3, hEvalAux7]; exact mul_ne_zero (mul_ne_zero hNonneg6 hNonneg6) hTerm6
  obtain ⟨V, R, hR, hVs, hRs, hImage10⟩ := exists_bounded_multiplier_and_denominator hG hM hPowLe3 hMs (by positivity) hMBound
  rw [← Function.iterate_add_apply] at hVs hRs
  have hVSpec11 := size_bound_absorb_nested_growth hG hH (by norm_num : 3 < 3 + 3) hVs
  have hRSpec13 := size_bound_absorb_nested_growth hG hH (by norm_num : 3 < 3 + 3) hRs
  have hSizeBound41 : DegreeHeightBound2 V (G^[9] g) (G^[9] g * (1 + H)) := size_bound_iterate_mono hG hH (by norm_num) hVSpec11
  have hFinrank := size_bound_mul_iterate hG hH hSizeBound41 hN
  have hFinrankBound3 := size_bound_iterate_mono hG hH (by norm_num : 9 + 2 ≤ 12) hFinrank
  have hTwelfthBound : DegreeHeightBound2 (C R) (G^[12] g) (G^[12] g * (1 + H)) :=
    size_bound_iterate_mono hG hH (by norm_num) hRSpec13
  refine ⟨_, R, hR, hFinrankBound3.1, by simpa using hTwelfthBound.1.2 0, hFinrankBound3.2,
      fun j => by simpa using hTwelfthBound.2 0 j, ?_⟩
  change aeval t B * a = evalBivariate5 t y A at he
  have h2 := congrArg D he
  rw [Derivation.leibniz, Derivation.map_aeval, hD, derivation_chart_pair_eval hD] at h2
  have h3 := model_implicit_derivative_identity (D := D) hM hD
  change aeval t R * D a = evalBivariate5 t y _
  rw [← hImage10]
  simp only [hBezout3, eA, hCancel3, hEvalAux7, smul_eq_mul, mul_one] at h2 h3 ⊢
  linear_combination (evalBivariate5 t y V * aeval t B * evalBivariate5 t y (derivative P)) * h2
    - (evalBivariate5 t y V * aeval t (derivative B) * evalBivariate5 t y (derivative P)) * he
    + (evalBivariate5 t y V * aeval t B * evalBivariate5 t y (derivative A)) * h3

end ArithmeticResults.Curves2.CurveHeightComparison
