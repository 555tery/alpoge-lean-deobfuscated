/- Reading edition
Establishes size and sign estimates for linear forms in dyadic ranges and combines them
with a strip counting hypothesis to bound integer points near two distinct lines by C·y⁴¹.
-/

module
public import P.Arithmetic.L.LatticeCountsBetweenDistinctSlopes

@[expose] public section

noncomputable section
namespace ArithmeticCore.Deduction2.BinaryValues2
namespace QuadraticIrrationalStrip
open MvPolynomial

theorem linear_form_size_and_sign {a a' b' κ B u v d : ℝ} (hdDef : |a' - a| = d) (hd : 0 < d)
    (hKappaAux3 : κ ≤ d / 4) (hB0 : 0 < B) (hB : 4 * |b'| / d ≤ B) (hWitness : B ≤ v) (hVSpec3 : v ≤ 2 * B)
    (hu : |u - a * v| ≤ κ * v) :
    d * B / 2 ≤ |u - a' * v - b'| ∧ |u - a' * v - b'| ≤ 3 * d * B ∧
      0 < (u - a' * v - b') * (a - a') := by
  have hB' : 4 * |b'| ≤ B * d := (div_le_iff₀ hd).1 hB
  have hNz2 : 0 < v := hB0.trans_le hWitness
  have hValPos8 : κ * v ≤ d * v / 4 := by nlinarith
  have hbPrimeAux : |b'| ≤ d * v / 4 := by nlinarith
  have hr : |(u - a' * v - b') - (a - a') * v| ≤ d * v / 2 := by
    have h1 : (u - a' * v - b') - (a - a') * v = (u - a * v) - b' := by ring
    rw [h1]
    have := abs_sub (u - a * v) b'
    linarith
  have hx : |(a - a') * v| = d * v := by rw [abs_mul, abs_sub_comm, hdDef, abs_of_pos hNz2]
  have hLow4 : d * v / 2 ≤ |u - a' * v - b'| := by
    have h2 : (a - a') * v = (u - a' * v - b') - ((u - a' * v - b') - (a - a') * v) := by ring
    have := abs_sub (u - a' * v - b') ((u - a' * v - b') - (a - a') * v)
    rw [← h2, hx] at this
    linarith
  have hInd2 : |u - a' * v - b'| ≤ 3 * d * B := by
    have h2 : u - a' * v - b' = ((u - a' * v - b') - (a - a') * v) + (a - a') * v := by ring
    have := abs_add_le ((u - a' * v - b') - (a - a') * v) ((a - a') * v)
    rw [← h2, hx] at this
    nlinarith
  refine ⟨by nlinarith, hInd2, ?_⟩
  have hxr : -(d * |(u - a' * v - b') - (a - a') * v|) ≤
      (a - a') * ((u - a' * v - b') - (a - a') * v) := by
    have := neg_abs_le ((a - a') * ((u - a' * v - b') - (a - a') * v))
    rwa [abs_mul, abs_sub_comm a a', hdDef] at this
  have hsq : (a - a') * (a - a') = d * d := by
    rw [← hdDef, abs_mul_abs_self]
    ring
  have h3 : (u - a' * v - b') * (a - a') =
      (a - a') * (a - a') * v + (a - a') * ((u - a' * v - b') - (a - a') * v) := by ring
  rw [h3, hsq]
  nlinarith [mul_le_mul_of_nonneg_left hr hd.le, mul_pos (mul_pos hd hd) hNz2]

theorem abs_between_of_signed_dyadic {σ ς s : ℝ} (hσ : 0 < σ) (hSigmaLe : ς = 1 ∨ ς = -1) (h1 : σ ≤ ς * s)
    (h2 : ς * s ≤ 2 * σ) : σ ≤ |s| ∧ |s| ≤ 2 * σ := by
  rcases hSigmaLe with rfl | rfl
  · rw [one_mul] at h1 h2
    rw [abs_of_pos (by linarith)]
    exact ⟨h1, h2⟩
  · rw [neg_one_mul] at h1 h2
    rw [abs_of_neg (by linarith)]
    exact ⟨h1, h2⟩

theorem mul_pos_of_same_sign_dyadic {σ ς s s' : ℝ} (hσ : 0 < σ) (hSigmaLe : ς = 1 ∨ ς = -1) (h : σ ≤ ς * s)
    (h' : σ ≤ ς * s') : 0 < s * s' := by
  rcases hSigmaLe with rfl | rfl <;> nlinarith

theorem mul_pos_of_common_sign {x t t' : ℝ} (h : 0 < t * x) (h' : 0 < t' * x) : 0 < t * t' := by
  by_contra hc
  push Not at hc
  nlinarith [mul_pos h h', mul_self_nonneg x, mul_nonpos_iff.2 (Or.inr ⟨hc, mul_self_nonneg x⟩)]

theorem dyadic_count_constant_bound {y B σ K Γ Cb smallCols IsKeyConsistent d e l w : ℝ} (hy : 1 ≤ y) (hB : 0 < B) (hσ : 0 < σ)
    (hK : 1 ≤ K) (hΓ : 0 ≤ Γ) (hGammaLeMax : Γ ≤ K) (hC2 : 0 ≤ Cb) (hCs : 0 ≤ smallCols) (hEval6 : 0 ≤ IsKeyConsistent)
    (hd : 0 < d) (he : 0 < e) (hSigmaAction4 : K * y ^ 32 ≤ σ * B) (hSigmaBLe : σ * B ≤ smallCols * y ^ 49)
    (hSigmaLe5 : σ ≤ B) (hl : l = B / y ^ 25) (hw : w = Cb * (Γ * y ^ 49 / (σ * B ^ 2) + l * σ / B)) :
    (2 * B / e / l + 1) * (IsKeyConsistent * (1 + max 1 ((l + w) / d) * (w + w))) ≤
      (2 / e + 1) * (IsKeyConsistent * (1 + (2 * (Cb * (1 + smallCols)) +
        2 * (Cb * (1 + smallCols) + (Cb * (1 + smallCols)) ^ 2) / d))) * y ^ 41 := by
  have hy0 : 0 < y := by linarith
  have hyNeZero := hy0.ne'
  have hBNe2 := hB.ne'
  have hDetNe5 := hd.ne'
  have heNeZero := he.ne'
  obtain ⟨C₁, hC₁⟩ : ∃ c, c = Cb * (1 + smallCols) := ⟨_, rfl⟩
  rw [← hC₁]
  have hFirstConstantNonneg : 0 ≤ C₁ := hC₁ ▸ mul_nonneg hC2 (by linarith)
  have hLowerBound : 0 < l := hl ▸ div_pos hB (pow_pos hy0 25)
  have hMuAux2 : l * y ^ 25 = B := by rw [hl]; field_simp
  have hBAuxiliary : y ^ 16 ≤ B := by
    have h1 : (y ^ 16) ^ 2 ≤ B ^ 2 := by
      calc (y ^ 16) ^ 2 = 1 * y ^ 32 := by ring
        _ ≤ K * y ^ 32 := mul_le_mul_of_nonneg_right hK (pow_pos hy0 32).le
        _ ≤ σ * B := hSigmaAction4
        _ ≤ B * B := mul_le_mul_of_nonneg_right hSigmaLe5 hB.le
        _ = B ^ 2 := by ring
    exact (pow_le_pow_iff_left₀ (pow_pos hy0 16).le hB.le two_ne_zero).1 h1
  have hw0 : 0 ≤ w := by
    rw [hw]
    exact mul_nonneg hC2 (add_nonneg
      (div_nonneg (mul_nonneg hΓ (pow_pos hy0 49).le) (mul_pos hσ (pow_pos hB 2)).le)
      (div_nonneg (mul_nonneg hLowerBound.le hσ.le) hB.le))
  have a1 : Γ * y ^ 49 / (σ * B ^ 2) ≤ y ^ 24 / B := by
    rw [div_le_div_iff₀ (mul_pos hσ (pow_pos hB 2)) hB]
    calc Γ * y ^ 49 * B = (Γ * y ^ 32) * (y ^ 17 * B) := by ring
      _ ≤ (K * y ^ 32) * (y ^ 17 * B) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hGammaLeMax (pow_pos hy0 32).le)
            (mul_pos (pow_pos hy0 17) hB).le
      _ ≤ (σ * B) * (y ^ 24 * B) :=
          mul_le_mul hSigmaAction4 (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hy (by norm_num)) hB.le)
            (mul_pos (pow_pos hy0 17) hB).le (mul_pos hσ hB).le
      _ = y ^ 24 * (σ * B ^ 2) := by ring
  have a2 : l * σ / B ≤ smallCols * y ^ 24 / B := by
    apply div_le_div_of_nonneg_right _ hB.le
    have h1 : l * σ * y ^ 25 ≤ smallCols * y ^ 24 * y ^ 25 := by
      calc l * σ * y ^ 25 = σ * (l * y ^ 25) := by ring
        _ = σ * B := by rw [hMuAux2]
        _ ≤ smallCols * y ^ 49 := hSigmaBLe
        _ = smallCols * y ^ 24 * y ^ 25 := by ring
    exact le_of_mul_le_mul_right h1 (pow_pos hy0 25)
  obtain ⟨h, hh⟩ : ∃ c, c = y ^ 24 / B := ⟨_, rfl⟩
  have hHtBound : w ≤ C₁ * h := by
    rw [hw, hh, hC₁]
    calc Cb * (Γ * y ^ 49 / (σ * B ^ 2) + l * σ / B) ≤ Cb * (y ^ 24 / B + smallCols * y ^ 24 / B) :=
          mul_le_mul_of_nonneg_left (add_le_add a1 a2) hC2
      _ = Cb * (1 + smallCols) * (y ^ 24 / B) := by ring
  have hhBound3 : h ≤ y ^ 8 := by
    rw [hh, div_le_iff₀ hB]
    calc y ^ 24 = y ^ 8 * y ^ 16 := by ring
      _ ≤ y ^ 8 * B := mul_le_mul_of_nonneg_left hBAuxiliary (pow_pos hy0 8).le
  have hlh : l * h ≤ 1 := by
    have h1 : l * h * y = 1 := by rw [hl, hh]; field_simp
    nlinarith
  have hYOneLePow : 1 ≤ y ^ 16 := one_le_pow₀ hy
  have hyBound10 : y ^ 8 ≤ y ^ 16 := pow_le_pow_right₀ hy (by norm_num)
  have hEighthPower : w ≤ C₁ * y ^ 16 :=
    hHtBound.trans ((mul_le_mul_of_nonneg_left hhBound3 hFirstConstantNonneg).trans (mul_le_mul_of_nonneg_left
        hyBound10 hFirstConstantNonneg))
  have hLogAux : l * w ≤ C₁ * y ^ 16 := by
    calc l * w ≤ l * (C₁ * h) := mul_le_mul_of_nonneg_left hHtBound hLowerBound.le
      _ = C₁ * (l * h) := by ring
      _ ≤ C₁ * 1 := mul_le_mul_of_nonneg_left hlh hFirstConstantNonneg
      _ ≤ C₁ * y ^ 16 := mul_le_mul_of_nonneg_left hYOneLePow hFirstConstantNonneg
  have hww : w ^ 2 ≤ C₁ ^ 2 * y ^ 16 := by
    calc w ^ 2 ≤ (C₁ * y ^ 8) ^ 2 :=
          pow_le_pow_left₀ hw0 (hHtBound.trans (mul_le_mul_of_nonneg_left hhBound3 hFirstConstantNonneg)) 2
      _ = C₁ ^ 2 * y ^ 16 := by ring
  have hM : max 1 ((l + w) / d) * (w + w) ≤ (2 * C₁ + 2 * (C₁ + C₁ ^ 2) / d) * y ^ 16 := by
    have hq : 0 ≤ (l + w) / d := div_nonneg (by linarith) hd.le
    have hmax : max 1 ((l + w) / d) ≤ 1 + (l + w) / d := max_le (by linarith) (by linarith)
    have h2 : 2 * (l * w + w ^ 2) ≤ 2 * ((C₁ + C₁ ^ 2) * y ^ 16) := by nlinarith
    calc max 1 ((l + w) / d) * (w + w) ≤ (1 + (l + w) / d) * (w + w) :=
          mul_le_mul_of_nonneg_right hmax (by linarith)
      _ = 2 * w + 2 * (l * w + w ^ 2) / d := by field_simp; ring
      _ ≤ 2 * (C₁ * y ^ 16) + 2 * ((C₁ + C₁ ^ 2) * y ^ 16) / d :=
          add_le_add (by linarith) (div_le_div_of_nonneg_right h2 hd.le)
      _ = (2 * C₁ + 2 * (C₁ + C₁ ^ 2) / d) * y ^ 16 := by ring
  have hMBound : 0 ≤ max 1 ((l + w) / d) * (w + w) :=
    mul_nonneg (zero_le_one.trans (le_max_left _ _)) (by linarith)
  have hL : 2 * B / e / l + 1 ≤ (2 / e + 1) * y ^ 25 := by
    have h1 : 2 * B / e / l = 2 / e * y ^ 25 := by rw [← hMuAux2]; field_simp
    have h2 : 1 ≤ y ^ 25 := one_le_pow₀ hy
    rw [h1]
    calc 2 / e * y ^ 25 + 1 ≤ 2 / e * y ^ 25 + y ^ 25 := by linarith
      _ = (2 / e + 1) * y ^ 25 := by ring
  have hE : 0 ≤ (2 / e + 1) * y ^ 25 :=
    mul_nonneg (by have := div_pos two_pos he; linarith) (pow_pos hy0 25).le
  calc (2 * B / e / l + 1) * (IsKeyConsistent * (1 + max 1 ((l + w) / d) * (w + w)))
      ≤ ((2 / e + 1) * y ^ 25) * (IsKeyConsistent * ((1 + (2 * C₁ + 2 * (C₁ + C₁ ^ 2) / d)) * y ^ 16)) := by
        refine mul_le_mul hL (mul_le_mul_of_nonneg_left ?_ hEval6) (mul_nonneg hEval6 (by linarith)) hE
        nlinarith
    _ = (2 / e + 1) * (IsKeyConsistent * (1 + (2 * C₁ + 2 * (C₁ + C₁ ^ 2) / d))) * y ^ 41 := by ring

theorem dyadic_strip_count_bound (F : MvPolynomial (Fin 2) ℝ) (k : ℕ) (a b a' b' κ smallCols Γ IsKeyConsistent : ℝ) (hk : 2 ≤ k)
    (hDep2 : a' ≠ a) (hκ : 0 < κ) (hκ₁ : κ ≤ 1 / 4) (hKappaAux3 : κ ≤ |a' - a| / 4)
    (hsupp : ∀ m ∈ F.support, (m 0 + m 1 < 2 * k ∨ (m 0 = k ∧ m 1 = k)) ∧ ¬ (m 0 + 1 = k ∧ m 1 = k))
    (htop : ∃ m ∈ F.support, m 0 = k ∧ m 1 = k) (hProduct3 : EvenCaseSpacingBound)
    (hR : ∀ (s t w l : ℝ) (T : Finset (ℤ × ℤ)), 0 ≤ w → 1 ≤ l →
      (∀ z ∈ T, |(z.1 : ℝ) - a * z.2 - s| ≤ w ∧ |(z.2 : ℝ) - t| ≤ l) →
        (T.card : ℝ) ≤ IsKeyConsistent * (1 + l * (w + w))) :
    ∃ K B₀ C : ℝ, 0 < K ∧ ∀ (y B σ ς : ℝ) (T : Finset (ℤ × ℤ)), 1 ≤ y → B₀ ≤ B → 1 ≤ B →
      K * y ^ 32 / B ≤ σ → (ς = 1 ∨ ς = -1) →
      (∀ z ∈ T, B ≤ (z.2 : ℝ) ∧ (z.2 : ℝ) ≤ 2 * B ∧ |(z.1 : ℝ) - a * z.2| ≤ κ * z.2 ∧
        |(z.1 : ℝ) - a * z.2 - b| * z.2 ≤ smallCols * y ^ 49 ∧
        |eval ![(z.1 : ℝ) - a * z.2 - b, (z.1 : ℝ) - a' * z.2 - b'] ((pderiv 0)^[k - 2] F)| ≤
          Γ * B ^ (k - 2) * y ^ 49 ∧
        σ ≤ ς * ((z.1 : ℝ) - a * z.2 - b) ∧ ς * ((z.1 : ℝ) - a * z.2 - b) ≤ 2 * σ) →
      (T.card : ℝ) ≤ C * y ^ 41 := by
  obtain ⟨d, hdDef⟩ : ∃ c, |a' - a| = c := ⟨_, rfl⟩
  have hd : 0 < d := hdDef ▸ abs_pos.mpr (sub_ne_zero.mpr hDep2)
  rw [hdDef] at hKappaAux3
  obtain ⟨e, heDef2⟩ : ∃ c, c = min (d / 2) (1 / (3 * d)) := ⟨_, rfl⟩
  have he : 0 < e := heDef2 ▸ lt_min (by positivity) (by positivity)
  have he1 : e ≤ d / 2 := heDef2 ▸ min_le_left _ _
  have hESq : e * (3 * d) ≤ 1 := by
    have h1 : e ≤ 1 / (3 * d) := heDef2 ▸ min_le_right _ _
    rwa [le_div_iff₀ (by positivity)] at h1
  obtain ⟨Cb, hOneLeCb, hC2⟩ := hProduct3 F k e hk he hsupp htop
  have hCbNonneg : 0 ≤ Cb := by linarith
  have hEval6 : 0 ≤ IsKeyConsistent := by
    have h1 := hR 0 0 0 1 ∅ le_rfl le_rfl (by simp)
    simpa using h1
  have hCardPos : 0 ≤ max Γ 0 := le_max_right _ _
  have hCsNonneg : 0 ≤ max smallCols 0 := le_max_right _ _
  have hC₁ : 0 ≤ Cb * (1 + max smallCols 0) := mul_nonneg hCbNonneg (by linarith)
  have hC : 0 ≤ (2 / e + 1) * (IsKeyConsistent * (1 + (2 * (Cb * (1 + max smallCols 0)) +
      2 * (Cb * (1 + max smallCols 0) + (Cb * (1 + max smallCols 0)) ^ 2) / d))) := by
    refine mul_nonneg (by have := div_pos two_pos he; linarith) (mul_nonneg hEval6 ?_)
    have : 0 ≤ 2 * (Cb * (1 + max smallCols 0) + (Cb * (1 + max smallCols 0)) ^ 2) / d := by positivity
    linarith
  refine ⟨max 1 (max Cb Γ), max Cb (max (2 * |b|) (4 * |b'| / d)),
    (2 / e + 1) * (IsKeyConsistent * (1 + (2 * (Cb * (1 + max smallCols 0)) +
      2 * (Cb * (1 + max smallCols 0) + (Cb * (1 + max smallCols 0)) ^ 2) / d))),
    lt_of_lt_of_le one_pos (le_max_left _ _), ?_⟩
  intro y B σ ς T hy hB hB1 hσ hSigmaLe hT
  have hy0 : 0 < y := by linarith
  rcases T.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · simp only [Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg hC (pow_pos hy0 41).le
  have hB0 : 0 < B := by linarith
  have hK1 : 1 ≤ max 1 (max Cb Γ) := le_max_left _ _
  have hCbLeMax : Cb ≤ max 1 (max Cb Γ) := (le_max_left _ _).trans (le_max_right _ _)
  have hGammaLeMax : max Γ 0 ≤ max 1 (max Cb Γ) :=
    max_le ((le_max_right _ _).trans (le_max_right _ _)) (zero_le_one.trans hK1)
  have hSigmaAction4 : max 1 (max Cb Γ) * y ^ 32 ≤ σ * B := (div_le_iff₀ hB0).1 hσ
  have hSigma : 0 < σ := lt_of_lt_of_le (div_pos (mul_pos (by linarith) (pow_pos hy0 32)) hB0) hσ
  have hCbLeB : Cb ≤ B := (le_max_left _ _).trans hB
  have hbBound : 2 * |b| ≤ B := ((le_max_left _ _).trans (le_max_right _ _)).trans hB
  have hbPrimeB : 4 * |b'| / d ≤ B := ((le_max_right _ _).trans (le_max_right _ _)).trans hB
  have hCbLeSigmaB : Cb ≤ σ * B :=
    hCbLeMax.trans ((le_mul_of_one_le_right (by linarith) (one_le_pow₀ hy)).trans hSigmaAction4)
  obtain ⟨hv1, hVSpec3, hu, hSqrtPos, -, hs1, hSqrtLe4⟩ := hT z₀ hz₀
  obtain ⟨hsAux7, hsu⟩ := abs_between_of_signed_dyadic hSigma hSigmaLe hs1 hSqrtLe4
  have hSigmaLe5 : σ ≤ B := by
    have h1 := abs_sub ((z₀.1 : ℝ) - a * z₀.2) b
    rw [sub_sub] at h1
    have h2 : κ * z₀.2 ≤ B / 2 := by
      calc κ * z₀.2 ≤ 1 / 4 * z₀.2 := mul_le_mul_of_nonneg_right hκ₁ (by linarith)
        _ ≤ B / 2 := by linarith
    rw [sub_sub] at hsAux7
    linarith
  have hSigmaBLe : σ * B ≤ max smallCols 0 * y ^ 49 := by
    calc σ * B ≤ |(z₀.1 : ℝ) - a * z₀.2 - b| * z₀.2 :=
          mul_le_mul hsAux7 hv1 hB0.le (abs_nonneg _)
      _ ≤ smallCols * y ^ 49 := hSqrtPos
      _ ≤ max smallCols 0 * y ^ 49 := mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_pos hy0 49).le
  have hG : max Γ 0 * B ^ (k - 2) * y ^ 49 ≤ σ ^ 2 * B ^ k := by
    have hk' : B ^ k = B ^ (k - 2) * B ^ 2 := by rw [← pow_add, Nat.sub_add_cancel hk]
    have h1 : max Γ 0 * y ^ 49 ≤ (max 1 (max Cb Γ) * y ^ 32) ^ 2 := by
      calc max Γ 0 * y ^ 49 ≤ (max 1 (max Cb Γ) * max 1 (max Cb Γ)) * y ^ 64 :=
            mul_le_mul (hGammaLeMax.trans (le_mul_of_one_le_right (by linarith) hK1))
              (pow_le_pow_right₀ hy (by norm_num)) (pow_pos hy0 49).le
              (mul_self_nonneg _)
        _ = (max 1 (max Cb Γ) * y ^ 32) ^ 2 := by ring
    rw [hk']
    calc max Γ 0 * B ^ (k - 2) * y ^ 49 = (max Γ 0 * y ^ 49) * B ^ (k - 2) := by ring
      _ ≤ (max 1 (max Cb Γ) * y ^ 32) ^ 2 * B ^ (k - 2) :=
          mul_le_mul_of_nonneg_right h1 (pow_pos hB0 _).le
      _ ≤ (σ * B) ^ 2 * B ^ (k - 2) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hSigmaAction4 2) (pow_pos hB0 _).le
      _ = σ ^ 2 * (B ^ (k - 2) * B ^ 2) := by ring
  have hPoint4 : ∀ z ∈ T, (σ ≤ |(z.1 : ℝ) - a * z.2 - b| ∧ |(z.1 : ℝ) - a * z.2 - b| ≤ 2 * σ ∧
      e * B ≤ |(z.1 : ℝ) - a' * z.2 - b'| ∧ e * |(z.1 : ℝ) - a' * z.2 - b'| ≤ B ∧
      |eval ![(z.1 : ℝ) - a * z.2 - b, (z.1 : ℝ) - a' * z.2 - b'] ((pderiv 0)^[k - 2] F)| ≤
        max Γ 0 * B ^ (k - 2) * y ^ 49) ∧ 0 < ((z.1 : ℝ) - a' * z.2 - b') * (a - a') ∧
      σ ≤ ς * ((z.1 : ℝ) - a * z.2 - b) := by
    intro z hz
    obtain ⟨hv1, hVSpec3, hu, -, hDerivative, hs1, hSqrtLe4⟩ := hT z hz
    obtain ⟨hLe3, htu, htSpec⟩ := linear_form_size_and_sign hdDef hd hKappaAux3 hB0 hbPrimeB hv1 hVSpec3 hu
    refine ⟨⟨(abs_between_of_signed_dyadic hSigma hSigmaLe hs1 hSqrtLe4).1, (abs_between_of_signed_dyadic hSigma hSigmaLe hs1 hSqrtLe4).2,
      (mul_le_mul_of_nonneg_right he1 hB0.le).trans (by rw [div_mul_eq_mul_div]; exact hLe3),
      ?_, ?_⟩,
      htSpec, hs1⟩
    · calc e * |(z.1 : ℝ) - a' * z.2 - b'| ≤ e * (3 * d * B) := mul_le_mul_of_nonneg_left htu he.le
        _ = e * (3 * d) * B := by ring
        _ ≤ 1 * B := mul_le_mul_of_nonneg_right hESq hB0.le
        _ = B := one_mul B
    refine hDerivative.trans (mul_le_mul_of_nonneg_right ?_ (pow_pos hy0 49).le)
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_pos hB0 _).le
  have ht : ∀ z ∈ T, -(B / e) ≤ (z.1 : ℝ) - a' * z.2 - b' ∧
      (z.1 : ℝ) - a' * z.2 - b' ≤ -(B / e) + 2 * B / e := by
    intro z hz
    have h1 : |(z.1 : ℝ) - a' * z.2 - b'| ≤ B / e := by
      rw [le_div_iff₀ he, mul_comm]
      exact (hPoint4 z hz).1.2.2.2.1
    have h2 : -(B / e) + 2 * B / e = B / e := by ring
    rw [h2]
    exact abs_le.1 h1
  have hw0 : 0 ≤ Cb * (max Γ 0 * y ^ 49 / (σ * B ^ 2) + B / y ^ 25 * σ / B) :=
    mul_nonneg hCbNonneg (add_nonneg
      (div_nonneg (mul_nonneg hCardPos (pow_pos hy0 49).le) (mul_pos hSigma (pow_pos hB0 2)).le)
      (div_nonneg (mul_nonneg (div_pos hB0 (pow_pos hy0 25)).le hSigma.le) hB0.le))
  have hs : ∀ z ∈ T, ∀ z' ∈ T,
      |((z.1 : ℝ) - a' * z.2 - b') - ((z'.1 : ℝ) - a' * z'.2 - b')| ≤ B / y ^ 25 →
        |((z.1 : ℝ) - a * z.2 - b) - ((z'.1 : ℝ) - a * z'.2 - b)| ≤
          Cb * (max Γ 0 * y ^ 49 / (σ * B ^ 2) + B / y ^ 25 * σ / B) := by
    intro z hz z' hz' hzAux
    obtain ⟨hp, htp, homogeneous_eq_span_variable_pow⟩ := hPoint4 z hz
    obtain ⟨hp', hzPrimeAux2, hSpanEq3⟩ := hPoint4 z' hz'
    have key : |((z.1 : ℝ) - a * z.2 - b) - ((z'.1 : ℝ) - a * z'.2 - b)| ≤
        Cb * (max Γ 0 * B ^ (k - 2) * y ^ 49 / (σ * B ^ k) +
          |((z.1 : ℝ) - a' * z.2 - b') - ((z'.1 : ℝ) - a' * z'.2 - b')| * σ / B) :=
      hC2 B σ (max Γ 0 * B ^ (k - 2) * y ^ 49)
        ![(z.1 : ℝ) - a * z.2 - b, (z'.1 : ℝ) - a * z'.2 - b]
        ![(z.1 : ℝ) - a' * z.2 - b', (z'.1 : ℝ) - a' * z'.2 - b'] hCbLeB hCbLeSigmaB hSigmaLe5 hG
        (mul_pos_of_same_sign_dyadic hSigma hSigmaLe homogeneous_eq_span_variable_pow hSpanEq3) (mul_pos_of_common_sign htp hzPrimeAux2)
        (Fin.forall_fin_two.2 ⟨hp, hp'⟩)
    have hkMul : B ^ (k - 2) ≠ 0 := pow_ne_zero _ hB0.ne'
    have h1 : max Γ 0 * B ^ (k - 2) * y ^ 49 / (σ * B ^ k) = max Γ 0 * y ^ 49 / (σ * B ^ 2) := by
      rw [show B ^ k = B ^ (k - 2) * B ^ 2 by rw [← pow_add, Nat.sub_add_cancel hk],
        show max Γ 0 * B ^ (k - 2) * y ^ 49 = B ^ (k - 2) * (max Γ 0 * y ^ 49) by ring,
        show σ * (B ^ (k - 2) * B ^ 2) = B ^ (k - 2) * (σ * B ^ 2) by ring,
        mul_div_mul_left _ _ hkMul]
    rw [h1] at key
    refine key.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hCbNonneg)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hzAux hSigma.le) hB0.le
  have hJoin := card_le_of_local_slope_control a a' b b' IsKeyConsistent hDep2 hR T (-(B / e)) (2 * B / e) (B / y ^ 25)
    (Cb * (max Γ 0 * y ^ 49 / (σ * B ^ 2) + B / y ^ 25 * σ / B)) (div_pos hB0 (pow_pos hy0 25))
    hw0 (div_nonneg (by linarith) he.le) ht hs
  rw [hdDef] at hJoin
  exact hJoin.trans (dyadic_count_constant_bound hy hB0 hSigma hK1 hCardPos hGammaLeMax hCbNonneg hCsNonneg
      hEval6 hd he hSigmaAction4 hSigmaBLe hSigmaLe5
    rfl rfl)

end QuadraticIrrationalStrip
end ArithmeticCore.Deduction2.BinaryValues2
