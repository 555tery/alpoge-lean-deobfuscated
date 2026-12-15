/- Reading edition
Selects a degree-bounded curve model within one unit of the least possible height and
bounds nested growth expressions by 99 iterations.
-/

module
public import P.Consequences.C.CurvesProofDependencyStatements

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2
open NumberField Module Polynomial StatementData ArithmeticCore.V.Vojta ArithmeticResults.RelativeHeightBounds

namespace ModelHeightBounds

private theorem ht_nonneg {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (by positivity)

private theorem height_nonneg17 {F : Type} [Field F] [NumberField F] (P : F[X][X]) :
    0 ≤ height2 P :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ht_nonneg _

private theorem exists_model_height_near_inf {F : Type} [Field F] [NumberField F] {K : Type} [Field K]
    [Algebra F K] (n : ℕ) (h : ∃ (P : F[X][X]) (t y : K), importedIsModel P t y ∧ DegreeLe2 P n) :
    ∃ (P : F[X][X]) (t y : K), importedIsModel P t y ∧ DegreeLe2 P n ∧
      ∀ (P' : F[X][X]) (t' y' : K), importedIsModel P' t' y' → DegreeLe2 P' n →
        height2 P ≤ max 0 (height2 P' + 1) := by
  classical
  have hP : ∃ k : ℕ, ∃ (P : F[X][X]) (t y : K), importedIsModel P t y ∧ DegreeLe2 P n ∧
      height2 P ≤ k := by
    obtain ⟨P, t, y, hm, hd⟩ := h
    obtain ⟨k, hk⟩ := exists_nat_ge (height2 P)
    exact ⟨k, P, t, y, hm, hd, hk⟩
  obtain ⟨P, t, y, hm, hd, hk⟩ := Nat.find_spec hP
  refine ⟨P, t, y, hm, hd, fun P' t' y' hm' hd' => ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find hP) with h0 | hpos
  · rw [h0, Nat.cast_zero] at hk
    exact le_max_of_le_left hk
  · have hlt := Nat.find_min hP (show Nat.find hP - 1 < Nat.find hP by omega)
    have hgt : ¬ height2 P' ≤ ((Nat.find hP - 1 : ℕ) : ℝ) := fun hle =>
      hlt ⟨P', t', y', hm', hd', hle⟩
    rw [Nat.cast_sub (show 1 ≤ Nat.find hP by omega), Nat.cast_one, not_le] at hgt
    exact le_max_of_le_right (by linarith)

private theorem log_abs_discr_nonneg19 (F : Type) [Field F] [NumberField F] :
    0 ≤ Real.log |(discr F : ℝ)| := by
  have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    have := Int.one_le_abs (discr_ne_zero F)
    rw [← Int.cast_abs]
    exact_mod_cast this
  exact Real.log_nonneg h1

private theorem lt_growth_function3 {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : b < G b :=
  calc b < b + 2 := by omega
    _ ≤ (b + 2) ^ (b + 2) := le_self_pow (by omega) (by omega)
    _ ≤ G b := hG.2 b

private theorem iterate_mono_of_le2 {G : ℕ → ℕ} (hG : Good G) {i j b : ℕ} (hij : i ≤ j) :
    G^[i] b ≤ G^[j] b :=
  Monotone.monotone_iterate_of_le_map hG.1 (lt_growth_function3 hG b).le hij

private theorem le_iterate_of_le_iterate2 {G : ℕ → ℕ} (hG : Good G) {x i j b : ℕ} (hx : x ≤ G^[i] b)
    (hij : i ≤ j) : x ≤ G^[j] b :=
  hx.trans (iterate_mono_of_le2 hG hij)

private theorem add_le_iterate_succ6 {G : ℕ → ℕ} (hG : Good G) {x y i b : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[i] b) : x + y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  have h2 : (G^[i] b + 2) ^ 2 ≤ G (G^[i] b) :=
    (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 _)
  nlinarith

private theorem mul_le_next_iterate {G : ℕ → ℕ} (hG : Good G) {x y i b : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[i] b) : x * y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  have h2 : (G^[i] b + 2) ^ 2 ≤ G (G^[i] b) :=
    (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 _)
  nlinarith [Nat.mul_le_mul hx hy]

private theorem growth_le_next_iterate {G : ℕ → ℕ} (hG : Good G) {x i b : ℕ} (hx : x ≤ G^[i] b) :
    G x ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact hG.1 hx

private theorem twelve_mul_cube_le_growth {G : ℕ → ℕ} (hG : Good G) {g : ℕ} (hg : 2 ≤ g) :
    modelDegreeBound g ≤ G g := by
  have h4 : (g + 2) ^ 4 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h : 12 * g ^ 3 ≤ (g + 2) ^ 4 := by
    nlinarith [Nat.mul_le_mul hg hg, sq_nonneg (g * g)]
  exact (h.trans h4).trans (hG.2 g)

private theorem nested_growth_sum_le_iterate {G : ℕ → ℕ} (hG : Good G) {n b : ℕ} (hn : n ≤ G b) :
    G (n + G (G n)) + G (n + 2 * G n + G (G (n + 2 * G n))) ≤ G^[99] b := by
  have h1 : n ≤ G^[1] b := hn
  have h2 : G n ≤ G^[2] b := growth_le_next_iterate hG h1
  have h3 : 2 * G n ≤ G^[3] b := by rw [two_mul]; exact add_le_iterate_succ6 hG h2 h2
  have h4 : n + 2 * G n ≤ G^[4] b := add_le_iterate_succ6 hG (le_iterate_of_le_iterate2 hG h1 (by norm_num)) h3
  have h5 : G (n + 2 * G n) ≤ G^[5] b := growth_le_next_iterate hG h4
  have h6 : G (G (n + 2 * G n)) ≤ G^[6] b := growth_le_next_iterate hG h5
  have h7 : n + 2 * G n + G (G (n + 2 * G n)) ≤ G^[7] b :=
    add_le_iterate_succ6 hG (le_iterate_of_le_iterate2 hG h4 (by norm_num)) h6
  have hAuxBound : G (n + 2 * G n + G (G (n + 2 * G n))) ≤ G^[8] b := growth_le_next_iterate hG h7
  have hTLe : G (G n) ≤ G^[3] b := growth_le_next_iterate hG h2
  have hFour2 : n + G (G n) ≤ G^[4] b := add_le_iterate_succ6 hG (le_iterate_of_le_iterate2 hG h1 (by norm_num)) hTLe
  have hFiveBound : G (n + G (G n)) ≤ G^[5] b := growth_le_next_iterate hG hFour2
  exact le_iterate_of_le_iterate2 hG (add_le_iterate_succ6 hG (le_iterate_of_le_iterate2 hG hFiveBound
      (by norm_num)) hAuxBound) (by norm_num)

private theorem nested_growth_bound_le_iterate {G : ℕ → ℕ} (hG : Good G) {n b d : ℕ} (hn : n ≤ G b) (hd : d ≤ b)
    (hb : 2 ≤ b) :
    2 + G (G n + d) + 2 * (G n * G (G (n + 2 * G n) + d)) + 2 * G (n + 2 * G n) ≤
      G^[99] b := by
  have h0 : d ≤ G^[0] b := hd
  have h1 : n ≤ G^[1] b := hn
  have h2 : G n ≤ G^[2] b := growth_le_next_iterate hG h1
  have h3 : 2 * G n ≤ G^[3] b := by rw [two_mul]; exact add_le_iterate_succ6 hG h2 h2
  have h4 : n + 2 * G n ≤ G^[4] b := add_le_iterate_succ6 hG (le_iterate_of_le_iterate2 hG h1 (by norm_num)) h3
  have h5 : G (n + 2 * G n) ≤ G^[5] b := growth_le_next_iterate hG h4
  have h6 : G (n + 2 * G n) + d ≤ G^[6] b :=
    add_le_iterate_succ6 hG h5 (le_iterate_of_le_iterate2 hG h0 (by norm_num))
  have h7 : G (G (n + 2 * G n) + d) ≤ G^[7] b := growth_le_next_iterate hG h6
  have hAuxBound : G n * G (G (n + 2 * G n) + d) ≤ G^[8] b :=
    mul_le_next_iterate hG (le_iterate_of_le_iterate2 hG h2 (by norm_num)) h7
  have hGrowth : 2 * (G n * G (G (n + 2 * G n) + d)) ≤ G^[9] b := by
    rw [two_mul]; exact add_le_iterate_succ6 hG hAuxBound hAuxBound
  have hTLe : G n + d ≤ G^[3] b := add_le_iterate_succ6 hG h2 (le_iterate_of_le_iterate2 hG h0 (by norm_num))
  have hFour2 : G (G n + d) ≤ G^[4] b := growth_le_next_iterate hG hTLe
  have hFiveBound : 2 + G (G n + d) ≤ G^[5] b :=
    add_le_iterate_succ6 hG (le_iterate_of_le_iterate2 hG (show 2 ≤ G^[0] b from hb) (by norm_num)) hFour2
  have hProduct2 : 2 * G (n + 2 * G n) ≤ G^[6] b := by rw [two_mul]; exact add_le_iterate_succ6 hG h5 h5
  have hAux2 := add_le_iterate_succ6 hG (le_iterate_of_le_iterate2 hG hFiveBound (by norm_num)) hGrowth
  exact le_iterate_of_le_iterate2 hG (add_le_iterate_succ6 hG hAux2 (le_iterate_of_le_iterate2 hG hProduct2 (by norm_num))) (by norm_num)

end ModelHeightBounds

open ModelHeightBounds in
theorem assemble_model_height_bounds : ModelHeightBounds := by
  intro hExtension3 G G' hLift2 hL hK hF F _ _ K _ _ hReduction hg2 hN
  obtain ⟨hG, hGG'⟩ := hLift2
  have hLBound := log_abs_discr_nonneg19 F
  obtain ⟨P₁, t₁, y₁, hm₁, hd₁⟩ := hExtension3 F K hReduction hg2
  obtain ⟨P, t, y, hm, hdP, hMin2⟩ := exists_model_height_near_inf (K := K) _ ⟨P₁, t₁, y₁, hm₁, hd₁⟩
  have hP0 := height_nonneg17 P
  set n := modelDegreeBound (genus2 F K) with hn
  set d := finrank ℚ F with hd
  set L := Real.log |(discr F : ℝ)| with hLDef
  set e₁ : ℝ := max 0 ((G (G n + d) : ℝ) * (1 + L)) with he₁
  have hBadCard := hL G (fun _ _ => True) (fun g d L => (G (g + d) : ℝ) * (1 + L)) hF F K P t y n
    (G n) hReduction hg2 hm hdP le_rfl trivial
  set AbsoluteProjectiveHeight : ℝ := (G n : ℝ) * (1 + height2 P + e₁) with hkPowLeTwoH
  set T : Set (points2 F K) := {O | ht (residueValue O t) ≤ AbsoluteProjectiveHeight} with hT
  have hCount2 : G (n + G (G n)) + G (n + 2 * G n + G (G (n + 2 * G n))) ≤ G' (genus2 F K) :=
    (nested_growth_sum_le_iterate hG (twelve_mul_cube_le_growth hG hg2)).trans (hGG' _)
  have hCount : ((G (n + 2 * G n + G (G (n + 2 * G n))) : ℕ) : ℕ∞) < T.encard := by
    by_contra hle
    rw [not_lt] at hle
    have hsub : (Set.univ : Set (points2 F K)) ⊆
        T ∪ {O | (G n : ℝ) * (1 + height2 P + e₁) < ht (residueValue O t) + ht (residueValue O y)} := by
      intro O _
      by_cases hO : ht (residueValue O t) ≤ AbsoluteProjectiveHeight
      · exact Or.inl hO
      · right
        have := ht_nonneg (residueValue O y)
        change (G n : ℝ) * (1 + height2 P + e₁) < ht (residueValue O t) + ht (residueValue O y)
        rw [not_le] at hO
        linarith
    have h1 := (Set.encard_le_encard hsub).trans (Set.encard_union_le _ _)
    have huniv : (Set.univ : Set (points2 F K)).encard = (points2 F K).encard := by
      rw [← Subtype.val_injective.encard_image]
      simp
    rw [huniv] at h1
    have hle' : (points2 F K).encard ≤ (G' (genus2 F K) : ℕ∞) := by
      calc (points2 F K).encard ≤ _ := h1
        _ ≤ ((G (n + 2 * G n + G (G (n + 2 * G n))) : ℕ) : ℕ∞) + ((G (n + G (G n)) : ℕ) : ℕ∞) :=
          add_le_add hle hBadCard
        _ ≤ (G' (genus2 F K) : ℕ∞) := by
          have hsum : G (n + 2 * G n + G (G (n + 2 * G n))) + G (n + G (G n)) ≤
              G' (genus2 F K) := by omega
          exact_mod_cast hsum
    exact absurd hN (not_lt.mpr hle')
  have hGStep : (1 : ℝ) ≤ G n := by
    have := lt_growth_function3 hG n
    exact_mod_cast (show 1 ≤ G n by omega)
  have hErrNonneg1 : 0 ≤ e₁ := le_max_left _ _
  have hHeightLe29 : height2 P ≤ AbsoluteProjectiveHeight := by rw [hkPowLeTwoH]; nlinarith
  obtain ⟨⟨P', t', y', hm', hd', hh'⟩, -⟩ := hK G (fun _ _ => True)
    (fun g d L => (G (g + d) : ℝ) * (1 + L)) hF F K P t y n (2 * G n) (G (n + 2 * G n)) AbsoluteProjectiveHeight _ T
    hReduction hg2 hm hdP hHeightLe29 (fun O hO => hO) le_rfl trivial hCount le_rfl
  have hPolyNeZero := height_nonneg17 P'
  have hmn : height2 P ≤ height2 P' + 1 :=
    (hMin2 P' t' y' hm' hd').trans (max_le (by linarith) le_rfl)
  have hnLeGrowth : n ≤ G' (genus2 F K) :=
    (twelve_mul_cube_le_growth hG hg2).trans ((iterate_mono_of_le2 hG (b := genus2 F K) (i := 1) (j := 99)
      (by norm_num)).trans (hGG' _))
  have hC := (nested_growth_bound_le_iterate hG ((twelve_mul_cube_le_growth hG hg2).trans (hG.1 (Nat.le_add_right _ d)))
    (Nat.le_add_left d (genus2 F K)) (by omega)).trans (hGG' _)
  have hCAux2 : (2 : ℝ) + G (G n + d) + 2 * ((G n : ℝ) * G (G (n + 2 * G n) + d)) +
      2 * (G (n + 2 * G n) : ℝ) ≤ G' (genus2 F K + d) := by exact_mod_cast hC
  obtain ⟨hdPrimeBound2, hCoeffBounds3⟩ := hd'
  refine ⟨P', t', y', hm', ⟨hdPrimeBound2.trans hnLeGrowth, fun i => (hCoeffBounds3 i).trans hnLeGrowth⟩, ?_⟩
  have hB : (0 : ℝ) ≤ G (G (n + 2 * G n) + d) := Nat.cast_nonneg _
  have hg₂ : (0 : ℝ) ≤ G (n + 2 * G n) := Nat.cast_nonneg _
  have heOneEq : e₁ = (G (G n + d) : ℝ) * (1 + L) := max_eq_right (by positivity)
  have he₂ : max 0 ((G (G (n + 2 * G n) + d) : ℝ) * (1 + L)) =
      (G (G (n + 2 * G n) + d) : ℝ) * (1 + L) := max_eq_right (by positivity)
  rw [he₂] at hh'
  have hDivEq2 : AbsoluteProjectiveHeight / (((2 * G n : ℕ) : ℝ) + 1) ≤ (1 + height2 P + e₁) / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num), hkPowLeTwoH]
    push_cast
    nlinarith
  have hAux : height2 P' ≤ 2 + (G (G n + d) : ℝ) * (1 + L) +
      2 * ((G n : ℝ) * ((G (G (n + 2 * G n) + d) : ℝ) * (1 + L))) +
      2 * (G (n + 2 * G n) : ℝ) := by
    rw [heOneEq] at hDivEq2
    linarith
  calc height2 P' ≤ ((2 : ℝ) + G (G n + d) + 2 * ((G n : ℝ) * G (G (n + 2 * G n) + d)) +
        2 * (G (n + 2 * G n) : ℝ)) * (1 + L) := by
        nlinarith [mul_nonneg hg₂ hLBound, mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ G n) hB) hLBound]
    _ ≤ G' (genus2 F K + d) * (1 + L) := mul_le_mul_of_nonneg_right hCAux2 (by linarith)

end ArithmeticResults.Curves2
