/- Reading edition
Defines nested growth constants and bounds sums, products and factorials of iterates, then
transfers averaged height inequalities through lifted growth functions.
-/

module
public import P.Arithmetic.P.PairToAtlasTransferStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.Complete2.AtlasInequalityTransfer
open StatementData NumberField Height Module ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Main7 ArithmeticCore.V.Main7.HeightTransfer2 ArithmeticCore.V.SchemeSetting2 Variety2

variable {G : ℕ → ℕ}

def thirdIterate (G : ℕ → ℕ) (g : ℕ) : ℕ := G^[3] (g + 1)

def scaledGrowth2 (G : ℕ → ℕ) (g : ℕ) : ℕ := (g + 1) * G (thirdIterate G g)

def combinedGrowth2 (G : ℕ → ℕ) (e : ℕ → ℕ → ℕ) (g d : ℕ) : ℕ := e (scaledGrowth2 G g) d + G (scaledGrowth2 G g)

private theorem add_two_le_growth2 (hG : Good G) (c : ℕ) : c + 2 ≤ G c :=
  (Nat.le_self_pow (by omega) (c + 2)).trans (hG.2 c)

private theorem add_two_sq_le_growth3 (hG : Good G) (c : ℕ) : (c + 2) * (c + 2) ≤ G c := by
  calc (c + 2) * (c + 2) = (c + 2) ^ 2 := (sq _).symm
    _ ≤ (c + 2) ^ (c + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G c := hG.2 c

private theorem iterate_mono_of_le5 (hG : Good G) (b : ℕ) {i j : ℕ} (hij : i ≤ j) :
    G^[i] b ≤ G^[j] b :=
  hG.1.monotone_iterate_of_le_map (by have := add_two_le_growth2 hG b; omega) hij

private theorem growth_le_iterate_succ4 (hG : Good G) {x b k : ℕ} (hx : x ≤ G^[k] b) :
    G x ≤ G^[k + 1] b := by
  rw [Function.iterate_succ_apply']
  exact hG.1 hx

private theorem add_le_iterate_succ9 (hG : Good G) {x y b k : ℕ} (hx : x ≤ G^[k] b)
    (hy : y ≤ G^[k] b) :
    x + y ≤ G^[k + 1] b := by
  rw [Function.iterate_succ_apply']
  have := add_two_sq_le_growth3 hG (G^[k] b)
  nlinarith

private theorem mul_le_iterate_succ9 (hG : Good G) {x y b k : ℕ} (hx : x ≤ G^[k] b)
    (hy : y ≤ G^[k] b) :
    x * y ≤ G^[k + 1] b := by
  rw [Function.iterate_succ_apply']
  have := add_two_sq_le_growth3 hG (G^[k] b)
  have := Nat.mul_le_mul hx hy
  nlinarith

private theorem factorial_le_growth2 (hG : Good G) (n : ℕ) : n.factorial ≤ G n :=
  calc n.factorial ≤ n ^ n := Nat.factorial_le_pow n
    _ ≤ (n + 2) ^ n := Nat.pow_le_pow_left (by omega) n
    _ ≤ (n + 2) ^ (n + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G n := hG.2 n

private theorem bounds_le_iterate (hG : Good G) {g b : ℕ} (hg : g ≤ b) :
    g + 1 ≤ G^[1] b ∧ G (thirdIterate G g) ≤ G^[5] b ∧ scaledGrowth2 G g ≤ G^[6] b := by
  have h1 : g + 1 ≤ G^[1] b := by
    have := add_two_le_growth2 hG g
    have := hG.1 hg
    simp only [Function.iterate_one]
    omega
  have h4 : thirdIterate G g ≤ G^[4] b := by
    unfold thirdIterate
    rw [show 4 = 3 + 1 from rfl, Function.iterate_add_apply]
    exact hG.1.iterate 3 h1
  have h5 : G (thirdIterate G g) ≤ G^[5] b := growth_le_iterate_succ4 hG h4
  refine ⟨h1, h5, ?_⟩
  exact mul_le_iterate_succ9 hG (h1.trans (iterate_mono_of_le5 hG b (by omega))) h5

private theorem combined_terms_le_ninth_iterate (hG : Good G) {g d b : ℕ} (hg : g ≤ b) (hd : d ≤ b) :
    G (scaledGrowth2 G g + d) + (d * G (thirdIterate G g) + 2 * d * (G (thirdIterate G g)).factorial) ≤
      G^[9] b := by
  obtain ⟨-, h5, h6⟩ := bounds_le_iterate hG hg
  have hdFive : d ≤ G^[5] b := hd.trans (iterate_mono_of_le5 hG b (Nat.zero_le 5))
  have hDLeIter : d ≤ G^[6] b := hd.trans (iterate_mono_of_le5 hG b (Nat.zero_le 6))
  have hf : (G (thirdIterate G g)).factorial ≤ G^[6] b :=
    (factorial_le_growth2 hG _).trans (growth_le_iterate_succ4 hG h5)
  have hTwoPow : 2 * d ≤ G^[6] b := by
    rw [two_mul]
    exact add_le_iterate_succ9 hG hdFive hdFive
  have hdn : d * G (thirdIterate G g) ≤ G^[7] b :=
    (mul_le_iterate_succ9 hG hdFive h5).trans (iterate_mono_of_le5 hG b (by omega))
  have hDf2 : 2 * d * (G (thirdIterate G g)).factorial ≤ G^[7] b := mul_le_iterate_succ9 hG hTwoPow hf
  have hsum : d * G (thirdIterate G g) + 2 * d * (G (thirdIterate G g)).factorial ≤ G^[8] b :=
    add_le_iterate_succ9 hG hdn hDf2
  have hs : G (scaledGrowth2 G g + d) ≤ G^[8] b :=
    growth_le_iterate_succ4 hG (add_le_iterate_succ9 hG h6 hDLeIter)
  exact add_le_iterate_succ9 hG hs hsum

private theorem log_factorial_term_le (d N : ℕ) :
    (d : ℝ) * N + 2 * d * Real.log (N.factorial : ℝ) ≤ (d : ℝ) * N + 2 * d * (N.factorial : ℝ) := by
  have hpos : (0 : ℝ) < N.factorial := by exact_mod_cast N.factorial_pos
  have hLogBound28 := Real.log_le_sub_one_of_pos hpos
  have hd : (0 : ℝ) ≤ 2 * d := by positivity
  nlinarith

theorem growth_aux_bounds (hG : Good G) (e : ℕ → ℕ → ℕ) (g d : ℕ) :
    g + 1 ≤ thirdIterate G g ∧ G (G (G g)) ≤ thirdIterate G g ∧ 0 < G (thirdIterate G g) ∧ G (thirdIterate G g) ≤ scaledGrowth2 G g ∧
      (g + 1) * G (thirdIterate G g) ≤ scaledGrowth2 G g + 1 ∧ e (scaledGrowth2 G g) d ≤ combinedGrowth2 G e g d ∧
      G (thirdIterate G g) ≤ combinedGrowth2 G e g d := by
  have hc : ∀ c, c + 2 ≤ G c := add_two_le_growth2 hG
  have hi : g + 1 ≤ thirdIterate G g := by
    have := iterate_mono_of_le5 hG (g + 1) (Nat.zero_le 3)
    simpa [thirdIterate] using this
  have h3 : G (G (G g)) ≤ thirdIterate G g := by
    have : G^[3] g ≤ G^[3] (g + 1) := hG.1.iterate 3 (Nat.le_succ g)
    simpa [thirdIterate] using this
  have hp : 0 < G (thirdIterate G g) := by have := hc (thirdIterate G g); omega
  have h12 : G (thirdIterate G g) ≤ scaledGrowth2 G g := by
    unfold scaledGrowth2
    exact Nat.le_mul_of_pos_left _ (Nat.succ_pos g)
  refine ⟨hi, h3, hp, h12, ?_, Nat.le_add_right _ _, ?_⟩
  · unfold scaledGrowth2; omega
  · unfold combinedGrowth2
    have : thirdIterate G g ≤ scaledGrowth2 G g := by have := hc (thirdIterate G g); omega
    have := hG.1 this
    omega

theorem averaged_height_bound_transfer {H X S E₀ : ℝ} {g a b d : ℕ} (hH : 0 ≤ H) (ha : 0 < a) (hab : (g + 1) * a ≤ b + 1)
    (hHX : H ≤ a * (X + d * a)) (hS : S ≤ 1 / (b + 1) * H + E₀) : S ≤ 1 / (g + 1) * X + (E₀ + d * a) := by
  have hb : (0 : ℝ) < (g + 1) * a := by positivity
  have hab' : ((g + 1 : ℕ) : ℝ) * a ≤ (b + 1 : ℕ) := by exact_mod_cast hab
  push_cast at hab'
  have hb1 : (0 : ℝ) < b + 1 := by linarith
  have hda : (0 : ℝ) ≤ d * a := by positivity
  have h1 : 1 / (b + 1) * H ≤ 1 / ((g + 1) * a) * H := by
    apply mul_le_mul_of_nonneg_right _ hH
    exact one_div_le_one_div_of_le hb hab'
  have h2 : 1 / ((g + 1) * a) * H ≤ 1 / (g + 1) * X + d * a / (g + 1) := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hb]
    have : (1 / (g + 1 : ℝ) * X + d * a / (g + 1)) * ((g + 1) * a) = a * (X + d * a) := by
      field_simp
    rw [this]; exact hHX
  have h3 : d * a / (g + 1 : ℝ) ≤ d * a := div_le_self hda (by linarith)
  linarith

theorem lift_degreeAdjustedGrowth_bounds {G' : ℕ → ℕ} (h : Lift G G') (g d : ℕ) :
    G (combinedGrowth2 G (growthValue G) g d) ≤ growthValue G' g d ∧ ∀ L : ℝ, 0 ≤ L →
      L + G (scaledGrowth2 G g + d) + (d * G (thirdIterate G g) + 2 * d * Real.log (G (thirdIterate G g)).factorial) ≤
        L + G' (g + d) := by
  have hG := h.1
  have hb : G^[9] (g + d) ≤ G' (g + d) := (iterate_mono_of_le5 hG _ (by omega)).trans (h.2 _)
  refine ⟨?_, fun L _ => ?_⟩
  · obtain ⟨-, -, h6⟩ := bounds_le_iterate hG (Nat.le_add_right g d)
    have hDLeIter : d ≤ G^[6] (g + d) :=
      (Nat.le_add_left d g).trans (iterate_mono_of_le5 hG _ (Nat.zero_le 6))
    have hAuxBound : G (scaledGrowth2 G g + d) ≤ G^[8] (g + d) :=
      growth_le_iterate_succ4 hG (add_le_iterate_succ9 hG h6 hDLeIter)
    have hInvPow8 : G (scaledGrowth2 G g) ≤ G^[8] (g + d) :=
      (growth_le_iterate_succ4 hG h6).trans (iterate_mono_of_le5 hG _ (by omega))
    have hAux2 := growth_le_iterate_succ4 hG (add_le_iterate_succ9 hG hAuxBound hInvPow8)
    unfold combinedGrowth2 growthValue
    exact hAux2.trans ((iterate_mono_of_le5 hG _ (by omega)).trans (h.2 _))
  · have hn := (combined_terms_le_ninth_iterate hG (Nat.le_add_right g d) (Nat.le_add_left d g)).trans hb
    have hn' := (Nat.cast_le (α := ℝ)).2 hn
    have hE := log_factorial_term_le d (G (thirdIterate G g))
    push_cast at hn'
    linarith

theorem growth_lift_bounds {G' : ℕ → ℕ} (h : Lift G G') (g d : ℕ) :
    G (combinedGrowth2 G (fun g _ => G g) g d) ≤ G' g ∧ ∀ L : ℝ, 0 ≤ L →
      G (scaledGrowth2 G g + d) * (1 + L) + (d * G (thirdIterate G g) + 2 * d * Real.log (G (thirdIterate G g)).factorial) ≤
        G' (g + d) * (1 + L) := by
  have hG := h.1
  refine ⟨?_, fun L hL => ?_⟩
  · obtain ⟨-, -, h6⟩ := bounds_le_iterate hG (le_refl g)
    have h7 : G (scaledGrowth2 G g) ≤ G^[7] g := growth_le_iterate_succ4 hG h6
    have hGrowth := growth_le_iterate_succ4 hG (add_le_iterate_succ9 hG h7 h7)
    unfold combinedGrowth2
    exact hGrowth.trans ((iterate_mono_of_le5 hG _ (by omega)).trans (h.2 _))
  · have hb : G^[9] (g + d) ≤ G' (g + d) := (iterate_mono_of_le5 hG _ (by omega)).trans (h.2 _)
    have hn := (combined_terms_le_ninth_iterate hG (Nat.le_add_right g d) (Nat.le_add_left d g)).trans hb
    have hn' := (Nat.cast_le (α := ℝ)).2 hn
    have hE := log_factorial_term_le d (G (thirdIterate G g))
    have hLogBound28 : 0 ≤ Real.log ((G (thirdIterate G g)).factorial : ℝ) := Real.log_natCast_nonneg _
    push_cast at hn'
    have hENonneg : (0 : ℝ) ≤
        d * G (thirdIterate G g) + 2 * d * Real.log ((G (thirdIterate G g)).factorial : ℝ) := by
      positivity
    nlinarith

end ArithmeticCore.Complete2.AtlasInequalityTransfer
