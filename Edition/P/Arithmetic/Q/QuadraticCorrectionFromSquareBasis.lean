/- Reading edition
Constructs a quadratic correction from an approximate square basis and a path
approximation by bounding changes of representation and the errors under addition and
multiplication.
-/

import P.Arithmetic.F.FourPolynomialDegreeAndPlaceReductions

noncomputable section

namespace ArithmeticCore.DiophantineExamples

open ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth Polynomial Equiv
open Classical

namespace quadratic_correction_of_square_basis

theorem le_of_sq_le_sq5 {x y : Γ} (h : x ^ 2 ≤ y ^ 2) : x ≤ y :=
  le_of_pow_le_pow_left₀ two_ne_zero zero_le h

theorem mul_le_of_sq_le {x y M : Γ} (hx : x ^ 2 ≤ M) (hy : y ^ 2 ≤ M) : x * y ≤ M := by
  refine le_of_sq_le_sq5 ?_
  calc (x * y) ^ 2 = x ^ 2 * y ^ 2 := mul_pow x y 2
    _ ≤ M * M := mul_le_mul' hx hy
    _ = M ^ 2 := (sq M).symm

theorem weighted_mul_le_of_weighted_sq_le {c x y M : Γ} (hx : c * x ^ 2 ≤ M) (hy : c * y ^ 2 ≤ M) :
    c * x * y ≤ M := by
  refine le_of_sq_le_sq5 ?_
  calc (c * x * y) ^ 2 = (c * x ^ 2) * (c * y ^ 2) := by simp only [sq]; ac_rfl
    _ ≤ M * M := mul_le_mul' hx hy
    _ = M ^ 2 := (sq M).symm

theorem mul_le_of_left_le_one {c x M : Γ} (hc : c ≤ 1) (hx : x ≤ M) : c * x ≤ M :=
  (mul_le_of_le_one_left' hc).trans hx

variable {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}

theorem path_add_error_le (hδ : IsApproximateDerivation2 2 w δ) (g h : F) :
    w (δ (g + h) - δ g - δ h) ≤ w 2 * max (w g) (w h) := by
  simpa only [Nat.cast_ofNat] using hδ.add g h

theorem path_mul_error_le (hδ : IsApproximateDerivation2 2 w δ) (g h : F) :
    w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (w g * w h) := by
  simpa only [Nat.cast_ofNat] using hδ.mul g h

theorem path_sq_error_le (hδ : IsApproximateDerivation2 2 w δ) (g : F) :
    w (δ (g ^ 2) - g * δ g - g * δ g) ≤ w 2 * w g ^ 2 := by
  simpa only [sq] using path_mul_error_le hδ g g

theorem path_two_error_le (hδ : IsApproximateDerivation2 2 w δ) : w (δ 2 - 2) ≤ w 2 * w 2 := by
  simpa only [Nat.cast_ofNat] using hδ.prime

def quadraticCorrectionResidual (δ : F → F) (t g a b r : F) : F :=
  δ g - 2 * a * δ a - 2 * t * b * δ b - b ^ 2 * δ t - 2 * δ r - 2 * r

def val (δ : F → F) (t g a b r : F) : F := a ^ 2 * t * b ^ 2 + (quadraticCorrectionResidual δ t g a b r / 2) ^ 2

theorem square_decomposition_error_le (hδ : IsApproximateDerivation2 2 w δ) (h2 : w 2 < 1) {t g a b r : F} {M : Γ}
    (ha : w a ^ 2 ≤ M) (hb : w t * w b ^ 2 ≤ M) (hr : w r ≤ M)
    (hg : g = a ^ 2 + t * b ^ 2 + 2 * r) : w (quadraticCorrectionResidual δ t g a b r) ≤ w 2 * M := by
  subst hg
  have h21 : w 2 ≤ 1 := h2.le
  have ha' : w (a ^ 2) ≤ M := by rwa [map_pow]
  have hb' : w (t * b ^ 2) ≤ M := by rwa [map_mul, map_pow]
  have hs : w (a ^ 2 + t * b ^ 2) ≤ M := Valuation.map_add_le w ha' hb'
  have hTwoPos : w (2 * r) ≤ M := by rw [map_mul]; exact mul_le_of_left_le_one h21 hr
  have e : quadraticCorrectionResidual δ t (a ^ 2 + t * b ^ 2 + 2 * r) a b r =
      (δ (a ^ 2 + t * b ^ 2 + 2 * r) - δ (a ^ 2 + t * b ^ 2) - δ (2 * r)) +
      (δ (a ^ 2 + t * b ^ 2) - δ (a ^ 2) - δ (t * b ^ 2)) +
      (δ (a ^ 2) - a * δ a - a * δ a) + (δ (t * b ^ 2) - t * δ (b ^ 2) - b ^ 2 * δ t) +
      t * (δ (b ^ 2) - b * δ b - b * δ b) + (δ (2 * r) - 2 * δ r - r * δ 2) +
      r * (δ 2 - 2) := by
    unfold quadraticCorrectionResidual; ring
  rw [e]
  refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_) ?_)
    ?_) ?_
  · exact (path_add_error_le hδ _ _).trans (by gcongr; exact max_le hs hTwoPos)
  · exact (path_add_error_le hδ _ _).trans (by gcongr; exact max_le ha' hb')
  · exact (path_sq_error_le hδ a).trans (by gcongr)
  · exact (path_mul_error_le hδ t (b ^ 2)).trans (by rw [map_pow]; gcongr)
  · rw [map_mul]
    calc w t * w (δ (b ^ 2) - b * δ b - b * δ b) ≤ w t * (w 2 * w b ^ 2) := by
          gcongr; exact path_sq_error_le hδ b
      _ = w 2 * (w t * w b ^ 2) := mul_left_comm _ _ _
      _ ≤ w 2 * M := by gcongr
  · exact (path_mul_error_le hδ 2 r).trans (by gcongr; exact mul_le_of_left_le_one h21 hr)
  · rw [map_mul]
    calc w r * w (δ 2 - 2) ≤ M * (w 2 * w 2) := mul_le_mul' hr (path_two_error_le hδ)
      _ = w 2 * (w 2 * M) := by rw [mul_comm M, mul_assoc]
      _ ≤ w 2 * M := by gcongr; exact mul_le_of_left_le_one h21 le_rfl

theorem exists_bounded_square_decomposition (h2 : w 2 < 1) (hPow20 : (2 : F) ≠ 0) {t : F} (ht : IsApproximateSquareBasis w t) (g : F) :
    ∃ a b r : F, g = a ^ 2 + t * b ^ 2 + 2 * r ∧ w a ^ 2 ≤ w g ∧ w t * w b ^ 2 ≤ w g ∧
      w r ≤ w g := by
  obtain ⟨a, b, h⟩ := ht.2.2 g
  have hp : 0 < w 2 := (Valuation.pos_iff w).2 hPow20
  have hab : w (a ^ 2 + t * b ^ 2) ≤ w g := by
    have : a ^ 2 + t * b ^ 2 = g - (g - a ^ 2 - t * b ^ 2) := by ring
    rw [this]
    exact Valuation.map_sub_le w le_rfl (h.trans (mul_le_of_left_le_one h2.le le_rfl))
  rw [ht.2.1] at hab
  refine ⟨a, b, (g - a ^ 2 - t * b ^ 2) / 2, by field_simp; ring, le_of_max_le_left hab,
    le_of_max_le_right hab, ?_⟩
  rw [map_div₀, div_le_iff₀ hp, mul_comm (w g)]
  exact h

theorem max_sq_le_of_sq_le {x y M : Γ} (hx : x ^ 2 ≤ M) (hy : y ^ 2 ≤ M) : max x y ^ 2 ≤ M := by
  rcases le_total x y with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

theorem weighted_max_sq_le {c x y M : Γ} (hx : c * x ^ 2 ≤ M) (hy : c * y ^ 2 ≤ M) :
    c * max x y ^ 2 ≤ M := by
  rcases le_total x y with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

theorem valuation_mul_le_two_mul {c E : F} {X M : Γ} (h : w E ≤ w 2 * X) (hc : w c * X ≤ M) :
    w (c * E) ≤ w 2 * M := by
  rw [map_mul]
  calc w c * w E ≤ w c * (w 2 * X) := by gcongr
    _ = w 2 * (w c * X) := mul_left_comm _ _ _
    _ ≤ w 2 * M := by gcongr

theorem square_decomposition_change_bounds (h2 : w 2 < 1) (hPow20 : (2 : F) ≠ 0) {t : F} (ht :
    IsApproximateSquareBasis w t) {a' b' r x y s : F}
    {M : Γ} (ha' : w a' ^ 2 ≤ M) (hb' : w t * w b' ^ 2 ≤ M) (hr : w r ≤ M)
    (hr' : w (r + s + a' * x + t * b' * y) ≤ M) (hxy : x ^ 2 + t * y ^ 2 = 2 * s) :
    w x ^ 2 ≤ w 2 * M ∧ w t * w y ^ 2 ≤ w 2 * M ∧ w s ≤ M := by
  have hp : 0 < w 2 := (Valuation.pos_iff w).2 hPow20
  have hN2 : max (w x ^ 2) (w t * w y ^ 2) = w 2 * w s := by
    rw [← ht.2.1, hxy, map_mul]
  have hFourK : w s ≤ max M (max (w a' * w x) (w t * w b' * w y)) := by
    have : s = (r + s + a' * x + t * b' * y) - r - a' * x - t * b' * y := by ring
    rw [this]
    refine Valuation.map_sub_le w (Valuation.map_sub_le w (Valuation.map_sub_le w ?_ ?_) ?_) ?_
    · exact hr'.trans (le_max_left _ _)
    · exact hr.trans (le_max_left _ _)
    · rw [map_mul]; exact (le_max_left _ _).trans (le_max_right _ _)
    · rw [map_mul, map_mul]; exact (le_max_right _ _).trans (le_max_right _ _)
  have hcBound3 : max (w a' * w x) (w t * w b' * w y) ^ 2 ≤ M * (w 2 * w s) := by
    rw [← hN2]
    rcases le_total (w a' * w x) (w t * w b' * w y) with h | h
    · rw [max_eq_right h]
      calc (w t * w b' * w y) ^ 2 = (w t * w b' ^ 2) * (w t * w y ^ 2) := by
            simp only [sq]; ac_rfl
        _ ≤ M * _ := mul_le_mul' hb' (le_max_right _ _)
    · rw [max_eq_left h]
      calc (w a' * w x) ^ 2 = w a' ^ 2 * w x ^ 2 := mul_pow _ _ _
        _ ≤ M * _ := mul_le_mul' ha' (le_max_left _ _)
  have hNM : w 2 * w s ≤ w 2 * M := by
    set c := max (w a' * w x) (w t * w b' * w y)
    rcases le_total c M with h | h
    · gcongr; exact hFourK.trans (max_le le_rfl h)
    · have hs' : w s ≤ c := hFourK.trans (max_le h le_rfl)
      have key : c * c ≤ c * (w 2 * M) := by
        calc c * c = c ^ 2 := (sq c).symm
          _ ≤ M * (w 2 * w s) := hcBound3
          _ ≤ M * (w 2 * c) := by gcongr
          _ = c * (w 2 * M) := by ac_rfl
      rcases (zero_le (a := c)).eq_or_lt with h0 | h0
      · calc w 2 * w s ≤ w 2 * c := by gcongr
          _ = 0 := by rw [← h0, mul_zero]
          _ ≤ _ := zero_le
      · have hc : c ≤ w 2 * M := le_of_mul_le_mul_left key h0
        calc w 2 * w s ≤ w 2 * c := by gcongr
          _ ≤ w 2 * (w 2 * M) := by gcongr
          _ ≤ w 2 * M := by gcongr; exact mul_le_of_left_le_one h2.le le_rfl
  refine ⟨(le_max_left _ _).trans (hN2 ▸ hNM), (le_max_right _ _).trans (hN2 ▸ hNM),
    le_of_mul_le_mul_left hNM hp⟩

theorem decomposition_error_change_le (hδ : IsApproximateDerivation2 2 w δ) (h2 : w 2 < 1) {t g a' b' r x y s : F} {M : Γ}
    (ha' : w a' ^ 2 ≤ M) (hb' : w t * w b' ^ 2 ≤ M) (hr : w r ≤ M)
    (hx : w x ^ 2 ≤ w 2 * M) (hy : w t * w y ^ 2 ≤ w 2 * M) (hs : w s ≤ M)
    (hxy : x ^ 2 + t * y ^ 2 = 2 * s) :
    w (quadraticCorrectionResidual δ t g (a' + x) (b' + y) r - quadraticCorrectionResidual δ t g a' b' (r + s + a' * x + t * b' * y)
      - 2 * (a' * x + t * b' * y)) ≤ w 2 * (w 2 * M) := by
  have h21 : w 2 ≤ 1 := h2.le
  have hM : w 2 * M ≤ M := mul_le_of_left_le_one h21 le_rfl
  have hxM : w x ^ 2 ≤ M := hx.trans hM
  have hyAux4 : w t * w y ^ 2 ≤ M := hy.trans hM
  have hax : w a' * w x ≤ M := mul_le_of_sq_le ha' hxM
  have hby : w t * w b' * w y ≤ M := weighted_mul_le_of_weighted_sq_le hb' hyAux4
  have hm : max (w a') (w x) ^ 2 ≤ M := max_sq_le_of_sq_le ha' hxM
  have hm' : w t * max (w b') (w y) ^ 2 ≤ M := weighted_max_sq_le hb' hyAux4
  have hDeltaEq12 : δ (x ^ 2 + t * y ^ 2) = δ (2 * s) := congrArg δ hxy
  have e : quadraticCorrectionResidual δ t g (a' + x) (b' + y) r - quadraticCorrectionResidual δ t g a' b' (r + s + a' * x + t * b' * y)
      - 2 * (a' * x + t * b' * y) =
      (δ (x ^ 2) - x * δ x - x * δ x) + t * (δ (y ^ 2) - y * δ y - y * δ y) +
      (δ (t * y ^ 2) - t * δ (y ^ 2) - y ^ 2 * δ t) +
      (δ (x ^ 2 + t * y ^ 2) - δ (x ^ 2) - δ (t * y ^ 2)) + (-s) * (δ 2 - 2) +
      (-1) * (δ (2 * s) - 2 * δ s - s * δ 2) +
      (-(2 * (a' + x))) * (δ (a' + x) - δ a' - δ x) +
      (-(2 * t * (b' + y))) * (δ (b' + y) - δ b' - δ y) +
      2 * (δ (r + s + a' * x + t * b' * y) - δ (r + s + a' * x) - δ (t * b' * y)) +
      2 * (δ (r + s + a' * x) - δ (r + s) - δ (a' * x)) + 2 * (δ (r + s) - δ r - δ s) +
      2 * (δ (a' * x) - a' * δ x - x * δ a') +
      2 * (δ (t * b' * y) - t * b' * δ y - y * δ (t * b')) +
      (2 * y) * (δ (t * b') - t * δ b' - b' * δ t) := by
    unfold quadraticCorrectionResidual; linear_combination (-1 : F) * hDeltaEq12
  rw [e]
  have hrs : w (r + s) ≤ M := Valuation.map_add_le w hr hs
  have haxAux : w (a' * x) ≤ M := by rwa [map_mul]
  have hPartialSumBound : w (r + s + a' * x) ≤ M := Valuation.map_add_le w hrs haxAux
  have hbyAux : w (t * b' * y) ≤ M := by rwa [map_mul, map_mul]
  have hWeightAux4 : ∀ {X : Γ}, X ≤ M → w 2 * X ≤ w 2 * M := fun h => by gcongr
  refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · exact (path_sq_error_le hδ x).trans (by gcongr)
  · exact valuation_mul_le_two_mul (path_sq_error_le hδ y) hy
  · exact (path_mul_error_le hδ t (y ^ 2)).trans (by rw [map_pow]; gcongr)
  · exact (path_add_error_le hδ _ _).trans (by
      gcongr; exact max_le (by rwa [map_pow]) (by rwa [map_mul, map_pow]))
  · refine valuation_mul_le_two_mul (path_two_error_le hδ) ?_
    rw [Valuation.map_neg, mul_comm]; gcongr
  · refine valuation_mul_le_two_mul (path_mul_error_le hδ 2 s) ?_
    rw [Valuation.map_neg, Valuation.map_one, one_mul]; gcongr
  · refine valuation_mul_le_two_mul (path_add_error_le hδ _ _) ?_
    rw [Valuation.map_neg, map_mul, mul_assoc]; gcongr
    exact mul_le_of_sq_le ((pow_le_pow_left₀ zero_le (Valuation.map_add w _ _) 2).trans hm) hm
  · refine valuation_mul_le_two_mul (path_add_error_le hδ _ _) ?_
    rw [Valuation.map_neg, map_mul, map_mul, mul_assoc, mul_assoc]; gcongr
    rw [← mul_assoc]
    refine weighted_mul_le_of_weighted_sq_le ((mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le
      (Valuation.map_add w _ _) 2)).trans hm') hm'
  · exact valuation_mul_le_two_mul (path_add_error_le hδ _ _) (hWeightAux4 (max_le hPartialSumBound hbyAux))
  · exact valuation_mul_le_two_mul (path_add_error_le hδ _ _) (hWeightAux4 (max_le hrs haxAux))
  · exact valuation_mul_le_two_mul (path_add_error_le hδ _ _) (hWeightAux4 (max_le hr hs))
  · exact valuation_mul_le_two_mul (path_mul_error_le hδ _ _) (hWeightAux4 hax)
  · refine valuation_mul_le_two_mul (path_mul_error_le hδ _ _) (hWeightAux4 ?_)
    rwa [map_mul]
  · refine valuation_mul_le_two_mul (path_mul_error_le hδ _ _) ?_
    rw [map_mul, mul_assoc]; gcongr
    calc w y * (w t * w b') = w t * w b' * w y := mul_comm _ _
      _ ≤ M := hby

section sizes
variable {X Y M c : Γ}

theorem mul_mul_le_mul_sq (hX : X ≤ M) (hY : Y ≤ M) : c * X * Y ≤ c * M ^ 2 := by
  rw [sq, ← mul_assoc]; gcongr

theorem mul_le_mul_sq_of_right_scaled (hX : X ≤ M) (hY : Y ≤ c * M) : X * Y ≤ c * M ^ 2 :=
  (mul_le_mul' hX hY).trans_eq (by rw [sq]; ac_rfl)

theorem mul_le_mul_sq_of_left_scaled (hX : X ≤ c * M) (hY : Y ≤ M) : X * Y ≤ c * M ^ 2 := by
  rw [mul_comm]; exact mul_le_mul_sq_of_right_scaled hY hX

theorem hFirstTerm (hc : c ≤ 1) (hX : X ≤ M) (hY : Y ≤ c * M) : c * X * Y ≤ c * M ^ 2 :=
  mul_mul_le_mul_sq hX (hY.trans (mul_le_of_left_le_one hc le_rfl))

theorem mul_le_mul_sq_of_both_scaled (hc : c ≤ 1) (hX : X ≤ c * M) (hY : Y ≤ c * M) : X * Y ≤ c * M ^ 2 :=
  mul_le_mul_sq_of_right_scaled (hX.trans (mul_le_of_left_le_one hc le_rfl)) hY

end sizes

theorem valuation_div_two_le3 (hPow20 : (2 : F) ≠ 0) {z : F} {M : Γ} (h : w z ≤ w 2 * M) : w (z / 2) ≤ M := by
  rw [map_div₀, div_le_iff₀ ((Valuation.pos_iff w).2 hPow20), mul_comm]; exact h

theorem valuation_correction_sub_le (hδ : IsApproximateDerivation2 2 w δ) (h2 : w 2 < 1) (hPow20 : (2 :
    F) ≠ 0) {t : F} (ht : IsApproximateSquareBasis w t)
    {g a b r a' b' r' : F} {M : Γ}
    (ha' : w a' ^ 2 ≤ M) (hb' : w t * w b' ^ 2 ≤ M) (hr : w r ≤ M) (hr' : w r' ≤ M)
    (hg : g = a ^ 2 + t * b ^ 2 + 2 * r) (hg' : g = a' ^ 2 + t * b' ^ 2 + 2 * r') :
    w (val δ t g a b r - val δ t g a' b' r') ≤ w 2 * M ^ 2 := by
  have h21 : w 2 ≤ 1 := h2.le
  obtain ⟨x, rfl⟩ : ∃ x, a = a' + x := ⟨a - a', by ring⟩
  obtain ⟨y, rfl⟩ : ∃ y, b = b' + y := ⟨b - b', by ring⟩
  obtain ⟨s, rfl⟩ : ∃ s, r' = r + s + a' * x + t * b' * y := ⟨r' - r - a' * x - t * b' * y, by ring⟩
  have hxy : x ^ 2 + t * y ^ 2 = 2 * s := by linear_combination hg' - hg
  obtain ⟨hx, hy, hs⟩ := square_decomposition_change_bounds h2 hPow20 ht ha' hb' hr hr' hxy
  have hε0 := decomposition_error_change_le hδ h2 (g := g) ha' hb' hr hx hy hs hxy
  have hD0 := square_decomposition_error_le hδ h2 ha' hb' hr' hg'
  have hM : w 2 * M ≤ M := mul_le_of_left_le_one h21 le_rfl
  have hxM : w x ^ 2 ≤ M := hx.trans hM
  have hyAux4 : w t * w y ^ 2 ≤ M := hy.trans hM
  have hax : w a' * w x ≤ M := mul_le_of_sq_le ha' hxM
  have hby : w t * w b' * w y ≤ M := weighted_mul_le_of_weighted_sq_le hb' hyAux4
  have hu : w (a' * x + t * b' * y) ≤ M :=
    Valuation.map_add_le w (by rwa [map_mul]) (by rwa [map_mul, map_mul])
  unfold val
  obtain ⟨ε, heAux8⟩ : ∃ ε, quadraticCorrectionResidual δ t g (a' + x) (b' + y) r =
      quadraticCorrectionResidual δ t g a' b' (r + s + a' * x + t * b' * y) + 2 * (a' * x + t * b' * y) + ε :=
    ⟨_, (add_sub_cancel _ _).symm⟩
  have hε : w (ε / 2) ≤ w 2 * M := by
    refine valuation_div_two_le3 hPow20 ?_
    have : quadraticCorrectionResidual δ t g (a' + x) (b' + y) r - quadraticCorrectionResidual δ t g a' b' (r + s + a' * x + t * b' * y)
      - 2 * (a' * x + t * b' * y) = ε := by rw [heAux8]; ring
    rwa [this] at hε0
  rw [heAux8]
  generalize quadraticCorrectionResidual δ t g a' b' (r + s + a' * x + t * b' * y) = D at hD0 ⊢
  have hD : w (D / 2) ≤ M := valuation_div_two_le3 hPow20 hD0
  have key : w (2 * (D / 2) * (a' * x + t * b' * y) + 2 * (D / 2) * (ε / 2) + a' ^ 2 * x ^ 2 +
      2 * (a' * x) * (t * b' * y) + (t * b' ^ 2) * (t * y ^ 2) +
      2 * (a' * x + t * b' * y) * (ε / 2) + (ε / 2) ^ 2 +
      2 * a' ^ 2 * (t * b' * y) + 2 * (a' * x) * (t * b' ^ 2) + 2 * (a' * x) * (t * b' * y) +
      a' ^ 2 * (t * y ^ 2) + x ^ 2 * (t * b' ^ 2) + x ^ 2 * (t * y ^ 2) +
      2 * (a' * x) * (t * b' * y) + 2 * (a' * x) * (t * y ^ 2) + 2 * (t * b' * y) * x ^ 2)
      ≤ w 2 * M ^ 2 := by
    have hb2 : w t * w b' ^ 2 ≤ M := hb'
    refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_)
      ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
    · rw [map_mul, map_mul]; exact mul_mul_le_mul_sq hD hu
    · rw [map_mul, map_mul]; exact hFirstTerm h21 hD hε
    · simp only [map_mul, map_pow]; exact mul_le_mul_sq_of_right_scaled ha' hx
    · simp only [map_mul]; exact mul_mul_le_mul_sq hax hby
    · simp only [map_mul, map_pow]; exact mul_le_mul_sq_of_right_scaled hb2 hy
    · rw [map_mul, map_mul]; exact hFirstTerm h21 hu hε
    · rw [map_pow, sq]; exact mul_le_mul_sq_of_both_scaled h21 hε hε
    · simp only [map_mul, map_pow]; exact mul_mul_le_mul_sq ha' hby
    · simp only [map_mul, map_pow]; exact mul_mul_le_mul_sq hax hb2
    · simp only [map_mul]; exact mul_mul_le_mul_sq hax hby
    · simp only [map_mul, map_pow]; exact mul_le_mul_sq_of_right_scaled ha' hy
    · simp only [map_mul, map_pow]; exact mul_le_mul_sq_of_left_scaled hx hb2
    · simp only [map_mul, map_pow]; exact mul_le_mul_sq_of_both_scaled h21 (hx.trans le_rfl) hy
    · simp only [map_mul]; exact mul_mul_le_mul_sq hax hby
    · simp only [map_mul, map_pow]; exact hFirstTerm h21 hax hy
    · simp only [map_mul, map_pow]; exact hFirstTerm h21 hby hx
  convert key using 2
  field_simp
  ring

theorem path_neg_error_le (hδ : IsApproximateDerivation2 2 w δ) (x : F) : w (δ (-x) + δ x) ≤ w 2 * w x := by
  have h0 : δ 0 = 0 := by
    have := path_mul_error_le hδ 0 0
    simp only [map_zero, mul_zero, zero_mul, sub_zero] at this
    simpa using this
  have := path_add_error_le hδ x (-x)
  rw [add_neg_cancel, h0, Valuation.map_neg, max_self] at this
  rw [← Valuation.map_neg]; convert this using 2; ring

theorem ad (hδ : IsApproximateDerivation2 2 w δ) (h2 : w 2 < 1) {t g h a1 valuation_second_log_deriv_diff_eq_one r1 a2 b2 r2 : F} {M : Γ}
    (hA7 : w a1 ^ 2 ≤ M) (hb1 : w t * w valuation_second_log_deriv_diff_eq_one ^ 2 ≤ M) (hr1 : w r1 ≤ M)
    (haAux6 : w a2 ^ 2 ≤ M) (hb2 : w t * w b2 ^ 2 ≤ M) (hR5 : w r2 ≤ M) :
    w (quadraticCorrectionResidual δ t (g + h) (a1 + a2) (valuation_second_log_deriv_diff_eq_one + b2) (r1 +
        r2 + -(a1 * a2 + t * valuation_second_log_deriv_diff_eq_one * b2)) -
      (δ (g + h) - δ g - δ h) - quadraticCorrectionResidual δ t g a1 valuation_second_log_deriv_diff_eq_one r1 -
          quadraticCorrectionResidual δ t h a2 b2 r2 -
      2 * (a1 * a2 + t * valuation_second_log_deriv_diff_eq_one * b2)) ≤ w 2 * (w 2 * M) := by
  have h21 : w 2 ≤ 1 := h2.le
  have hm : max (w a1) (w a2) ^ 2 ≤ M := max_sq_le_of_sq_le hA7 haAux6
  have hm' : w t * max (w valuation_second_log_deriv_diff_eq_one) (w b2) ^ 2 ≤ M := weighted_max_sq_le hb1 hb2
  have haLe : w a1 * w a2 ≤ M := mul_le_of_sq_le hA7 haAux6
  have hbSq : w t * w valuation_second_log_deriv_diff_eq_one * w b2 ≤ M := weighted_mul_le_of_weighted_sq_le hb1 hb2
  have haLePrime : w (a1 * a2) ≤ M := by rwa [map_mul]
  have hbb' : w (t * valuation_second_log_deriv_diff_eq_one * b2) ≤ M := by rwa [map_mul, map_mul]
  have hp : w (a1 * a2 + t * valuation_second_log_deriv_diff_eq_one * b2) ≤ M := Valuation.map_add_le w haLePrime hbb'
  have hrSq : w (r1 + r2) ≤ M := Valuation.map_add_le w hr1 hR5
  have hWeightAux4 : ∀ {X : Γ}, X ≤ M → w 2 * X ≤ w 2 * M := fun h => by gcongr
  have e : quadraticCorrectionResidual δ t (g + h) (a1 + a2) (valuation_second_log_deriv_diff_eq_one + b2)
      (r1 + r2 + -(a1 * a2 + t * valuation_second_log_deriv_diff_eq_one * b2)) -
      (δ (g + h) - δ g - δ h) - quadraticCorrectionResidual δ t g a1 valuation_second_log_deriv_diff_eq_one r1 -
          quadraticCorrectionResidual δ t h a2 b2 r2 -
      2 * (a1 * a2 + t * valuation_second_log_deriv_diff_eq_one * b2) =
      (-(2 * (a1 + a2))) * (δ (a1 + a2) - δ a1 - δ a2) +
      (-(2 * t * (valuation_second_log_deriv_diff_eq_one + b2))) * (δ (valuation_second_log_deriv_diff_eq_one +
          b2) - δ valuation_second_log_deriv_diff_eq_one - δ b2) +
      (-2) * (δ (r1 + r2) - δ r1 - δ r2) + 2 * (δ (a1 * a2) - a1 * δ a2 - a2 * δ a1) +
      (2 * b2) * (δ (t * valuation_second_log_deriv_diff_eq_one) - t * δ valuation_second_log_deriv_diff_eq_one -
          valuation_second_log_deriv_diff_eq_one * δ t) +
      2 * (δ (t * valuation_second_log_deriv_diff_eq_one * b2) - t * valuation_second_log_deriv_diff_eq_one *
          δ b2 - b2 * δ (t * valuation_second_log_deriv_diff_eq_one)) +
      2 * (δ (a1 * a2 + t * valuation_second_log_deriv_diff_eq_one * b2) - δ (a1 * a2) - δ (t *
          valuation_second_log_deriv_diff_eq_one * b2)) +
      (-2) * (δ (-(a1 * a2 + t * valuation_second_log_deriv_diff_eq_one * b2)) + δ (a1 * a2 + t *
          valuation_second_log_deriv_diff_eq_one * b2)) +
      (-2) * (δ (r1 + r2 + -(a1 * a2 + t * valuation_second_log_deriv_diff_eq_one * b2)) - δ (r1 + r2) -
        δ (-(a1 * a2 + t * valuation_second_log_deriv_diff_eq_one * b2))) := by
    unfold quadraticCorrectionResidual; ring
  rw [e]
  refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · refine valuation_mul_le_two_mul (path_add_error_le hδ _ _) ?_
    rw [Valuation.map_neg, map_mul, mul_assoc]; gcongr
    exact mul_le_of_sq_le ((pow_le_pow_left₀ zero_le (Valuation.map_add w _ _) 2).trans hm) hm
  · refine valuation_mul_le_two_mul (path_add_error_le hδ _ _) ?_
    rw [Valuation.map_neg, map_mul, map_mul, mul_assoc, mul_assoc]; gcongr
    rw [← mul_assoc]
    refine weighted_mul_le_of_weighted_sq_le ((mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le
      (Valuation.map_add w _ _) 2)).trans hm') hm'
  · refine valuation_mul_le_two_mul (path_add_error_le hδ _ _) ?_
    rw [Valuation.map_neg]; exact hWeightAux4 (max_le hr1 hR5)
  · exact valuation_mul_le_two_mul (path_mul_error_le hδ _ _) (hWeightAux4 haLe)
  · refine valuation_mul_le_two_mul (path_mul_error_le hδ _ _) ?_
    rw [map_mul, mul_assoc]; gcongr
    calc w b2 * (w t * w valuation_second_log_deriv_diff_eq_one) = w t * w valuation_second_log_deriv_diff_eq_one * w b2 := mul_comm _ _
      _ ≤ M := hbSq
  · refine valuation_mul_le_two_mul (path_mul_error_le hδ _ _) (hWeightAux4 ?_)
    rwa [map_mul]
  · exact valuation_mul_le_two_mul (path_add_error_le hδ _ _) (hWeightAux4 (max_le haLePrime hbb'))
  · refine valuation_mul_le_two_mul (path_neg_error_le hδ _) ?_
    rw [Valuation.map_neg]; exact hWeightAux4 hp
  · refine valuation_mul_le_two_mul (path_add_error_le hδ _ _) ?_
    rw [Valuation.map_neg]; exact hWeightAux4 (max_le hrSq (by rwa [Valuation.map_neg]))

theorem quadratic_correction_add_error_le (hδ : IsApproximateDerivation2 2 w δ) (h2 : w 2 < 1) (hPow20 : (2 :
    F) ≠ 0) {t g h a1 valuation_second_log_deriv_diff_eq_one r1 a2 b2 r2 : F}
    {M : Γ} (hA7 : w a1 ^ 2 ≤ M) (hb1 : w t * w valuation_second_log_deriv_diff_eq_one ^ 2 ≤ M) (hr1 : w r1 ≤ M)
    (haAux6 : w a2 ^ 2 ≤ M) (hb2 : w t * w b2 ^ 2 ≤ M) (hR5 : w r2 ≤ M)
    (hg : g = a1 ^ 2 + t * valuation_second_log_deriv_diff_eq_one ^ 2 + 2 * r1) (hh : h = a2 ^ 2 + t * b2 ^ 2 + 2 * r2) :
    w (val δ t (g + h) (a1 + a2) (valuation_second_log_deriv_diff_eq_one + b2) (r1 + r2 + -(a1 * a2 + t *
        valuation_second_log_deriv_diff_eq_one * b2)) -
      val δ t g a1 valuation_second_log_deriv_diff_eq_one r1 - val δ t h a2 b2 r2 - g * h - ((δ (g + h) - δ g - δ h) / 2) ^ 2) ≤
      w 2 * M ^ 2 := by
  have h21 : w 2 ≤ 1 := h2.le
  have hE := ad (g := g) (h := h) hδ h2 hA7 hb1 hr1 haAux6 hb2 hR5
  have hD1 := square_decomposition_error_le hδ h2 hA7 hb1 hr1 hg
  have hBoundD := square_decomposition_error_le hδ h2 haAux6 hb2 hR5 hh
  have hDecomp : ∀ {a b r : F}, w a ^ 2 ≤ M → w t * w b ^ 2 ≤ M → w r ≤ M →
      w (a ^ 2 + t * b ^ 2 + 2 * r) ≤ M := fun ha hb hr =>
    Valuation.map_add_le w (Valuation.map_add_le w (by rwa [map_pow]) (by rwa [map_mul, map_pow]))
      (by rw [map_mul]; exact mul_le_of_left_le_one h21 hr)
  have hDataZ : w (δ (g + h) - δ g - δ h) ≤ w 2 * M := (path_add_error_le hδ g h).trans (by
    gcongr; exact max_le (hg ▸ hDecomp hA7 hb1 hr1) (hh ▸ hDecomp haAux6 hb2 hR5))
  have haLe : w a1 * w a2 ≤ M := mul_le_of_sq_le hA7 haAux6
  have hbSq : w t * w valuation_second_log_deriv_diff_eq_one * w b2 ≤ M := weighted_mul_le_of_weighted_sq_le hb1 hb2
  have hp : w (a1 * a2 + t * valuation_second_log_deriv_diff_eq_one * b2) ≤ M :=
    Valuation.map_add_le w (by rwa [map_mul]) (by rwa [map_mul, map_mul])
  unfold val
  obtain ⟨ε, heAux8⟩ : ∃ ε, quadraticCorrectionResidual δ t (g + h) (a1 + a2) (valuation_second_log_deriv_diff_eq_one +
      b2) (r1 + r2 + -(a1 * a2 + t * valuation_second_log_deriv_diff_eq_one * b2)) =
      (δ (g + h) - δ g - δ h) + quadraticCorrectionResidual δ t g a1 valuation_second_log_deriv_diff_eq_one r1 +
          quadraticCorrectionResidual δ t h a2 b2 r2 +
      2 * (a1 * a2 + t * valuation_second_log_deriv_diff_eq_one * b2) + ε := ⟨_, (add_sub_cancel _ _).symm⟩
  have hε : w (ε / 2) ≤ w 2 * M := by
    refine valuation_div_two_le3 hPow20 ?_
    have : quadraticCorrectionResidual δ t (g + h) (a1 + a2) (valuation_second_log_deriv_diff_eq_one + b2)
        (r1 + r2 + -(a1 * a2 + t * valuation_second_log_deriv_diff_eq_one * b2)) -
      (δ (g + h) - δ g - δ h) - quadraticCorrectionResidual δ t g a1 valuation_second_log_deriv_diff_eq_one r1 -
          quadraticCorrectionResidual δ t h a2 b2 r2 -
      2 * (a1 * a2 + t * valuation_second_log_deriv_diff_eq_one * b2) = ε := by rw [heAux8]; ring
    rwa [this] at hE
  rw [heAux8]
  generalize quadraticCorrectionResidual δ t g a1 valuation_second_log_deriv_diff_eq_one r1 = D1 at hD1 ⊢
  generalize quadraticCorrectionResidual δ t h a2 b2 r2 = D2 at hBoundD ⊢
  generalize δ (g + h) - δ g - δ h = Z at hDataZ ⊢
  subst hg hh
  have hα := valuation_div_two_le3 hPow20 hDataZ
  have he1 := valuation_div_two_le3 hPow20 hD1
  have hESq := valuation_div_two_le3 hPow20 hBoundD
  have key : w (2 * (Z / 2) * (D1 / 2) + 2 * (Z / 2) * (D2 / 2) +
      2 * (Z / 2) * (a1 * a2 + t * valuation_second_log_deriv_diff_eq_one * b2) + 2 * (Z / 2) * (ε / 2) + 2 * (D1 / 2) * (D2 / 2) +
      2 * (D1 / 2) * (a1 * a2 + t * valuation_second_log_deriv_diff_eq_one * b2) + 2 * (D1 / 2) * (ε / 2) +
      2 * (D2 / 2) * (a1 * a2 + t * valuation_second_log_deriv_diff_eq_one * b2) + 2 * (D2 / 2) * (ε / 2) +
      2 * (a1 * a2 + t * valuation_second_log_deriv_diff_eq_one * b2) * (ε / 2) + (ε / 2) ^ 2 +
      2 * a1 ^ 2 * (t * valuation_second_log_deriv_diff_eq_one * b2) + 2 * a2 ^ 2 * (t *
          valuation_second_log_deriv_diff_eq_one * b2) + 2 * (a1 * a2) * (t *
          valuation_second_log_deriv_diff_eq_one ^ 2) +
      2 * (a1 * a2) * (t * b2 ^ 2) + 2 * (a1 * a2) * (t * valuation_second_log_deriv_diff_eq_one * b2) +
      2 * (a1 * a2) * (t * valuation_second_log_deriv_diff_eq_one * b2) + 2 * (a1 * a2) * (t *
          valuation_second_log_deriv_diff_eq_one * b2) +
      2 * (-r2) * a1 ^ 2 + 2 * (-r2) * (t * valuation_second_log_deriv_diff_eq_one ^ 2) + 2 * (-r1) * a2 ^ 2 +
      2 * (-r1) * (t * b2 ^ 2) + 2 * (-(2 * r1)) * r2) ≤ w 2 * M ^ 2 := by
    refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_)
      ?_) ?_) ?_) ?_) ?_) ?_) ?_
    · rw [map_mul, map_mul]; exact mul_mul_le_mul_sq hα he1
    · rw [map_mul, map_mul]; exact mul_mul_le_mul_sq hα hESq
    · rw [map_mul, map_mul]; exact mul_mul_le_mul_sq hα hp
    · rw [map_mul, map_mul]; exact hFirstTerm h21 hα hε
    · rw [map_mul, map_mul]; exact mul_mul_le_mul_sq he1 hESq
    · rw [map_mul, map_mul]; exact mul_mul_le_mul_sq he1 hp
    · rw [map_mul, map_mul]; exact hFirstTerm h21 he1 hε
    · rw [map_mul, map_mul]; exact mul_mul_le_mul_sq hESq hp
    · rw [map_mul, map_mul]; exact hFirstTerm h21 hESq hε
    · rw [map_mul, map_mul]; exact hFirstTerm h21 hp hε
    · rw [map_pow, sq]; exact mul_le_mul_sq_of_both_scaled h21 hε hε
    · simp only [map_mul, map_pow]; exact mul_mul_le_mul_sq hA7 hbSq
    · simp only [map_mul, map_pow]; exact mul_mul_le_mul_sq haAux6 hbSq
    · simp only [map_mul, map_pow]; exact mul_mul_le_mul_sq haLe hb1
    · simp only [map_mul, map_pow]; exact mul_mul_le_mul_sq haLe hb2
    · simp only [map_mul]; exact mul_mul_le_mul_sq haLe hbSq
    · simp only [map_mul]; exact mul_mul_le_mul_sq haLe hbSq
    · simp only [map_mul]; exact mul_mul_le_mul_sq haLe hbSq
    · simp only [map_mul, map_pow, Valuation.map_neg]; exact mul_mul_le_mul_sq hR5 hA7
    · simp only [map_mul, map_pow, Valuation.map_neg]; exact mul_mul_le_mul_sq hR5 hb1
    · simp only [map_mul, map_pow, Valuation.map_neg]; exact mul_mul_le_mul_sq hr1 haAux6
    · simp only [map_mul, map_pow, Valuation.map_neg]; exact mul_mul_le_mul_sq hr1 hb2
    · simp only [map_mul, Valuation.map_neg]; exact mul_mul_le_mul_sq (mul_le_of_left_le_one h21 hr1) hR5
  convert key using 2
  field_simp
  ring

theorem product_decomposition_bounds {t a1 valuation_second_log_deriv_diff_eq_one r1 a2 b2 r2 : F} {hSqLeCube M2 : Γ}
    (hA7 : w a1 ^ 2 ≤ hSqLeCube) (hb1 : w t * w valuation_second_log_deriv_diff_eq_one ^ 2 ≤ hSqLeCube) (hr1 : w r1 ≤ hSqLeCube)
    (haAux6 : w a2 ^ 2 ≤ M2) (hb2 : w t * w b2 ^ 2 ≤ M2) (hR5 : w r2 ≤ M2) :
    w (a1 * a2) ^ 2 ≤ hSqLeCube * M2 ∧ w (t * valuation_second_log_deriv_diff_eq_one * b2) ^ 2 ≤ hSqLeCube * M2 ∧
    w (a1 * a2 + t * valuation_second_log_deriv_diff_eq_one * b2) ^ 2 ≤ hSqLeCube * M2 ∧ w t * w (a1 * b2) ^ 2 ≤ hSqLeCube * M2 ∧
    w t * w (a2 * valuation_second_log_deriv_diff_eq_one) ^ 2 ≤ hSqLeCube * M2 ∧ w t * w (a1 * b2 + a2 *
        valuation_second_log_deriv_diff_eq_one) ^ 2 ≤ hSqLeCube * M2 ∧
    w (a1 ^ 2 + t * valuation_second_log_deriv_diff_eq_one ^ 2) ≤ hSqLeCube ∧ w (a2 ^ 2 + t * b2 ^ 2) ≤ M2 ∧
    w (a1 * a2 * (t * valuation_second_log_deriv_diff_eq_one * b2)) ≤ hSqLeCube * M2 ∧
    w (r1 * (a2 ^ 2 + t * b2 ^ 2) + r2 * (a1 ^ 2 + t * valuation_second_log_deriv_diff_eq_one ^ 2) + (r1 * r2 + r1 * r2) +
      -(a1 * a2 * (t * valuation_second_log_deriv_diff_eq_one * b2) + a1 * a2 * (t *
          valuation_second_log_deriv_diff_eq_one * b2))) ≤ hSqLeCube * M2 := by
  have hu2 : w (a1 * a2) ^ 2 ≤ hSqLeCube * M2 := by rw [map_mul, mul_pow]; exact mul_le_mul' hA7 haAux6
  have hVSpec3 : w (t * valuation_second_log_deriv_diff_eq_one * b2) ^ 2 ≤ hSqLeCube * M2 := by
    rw [map_mul, map_mul]
    calc (w t * w valuation_second_log_deriv_diff_eq_one * w b2) ^ 2 =
        (w t * w valuation_second_log_deriv_diff_eq_one ^ 2) * (w t * w b2 ^ 2) := by
          simp only [sq]; ac_rfl
      _ ≤ hSqLeCube * M2 := mul_le_mul' hb1 hb2
  have hHalfBound : w t * w (a1 * b2) ^ 2 ≤ hSqLeCube * M2 := by
    rw [map_mul, mul_pow]
    calc w t * (w a1 ^ 2 * w b2 ^ 2) = w a1 ^ 2 * (w t * w b2 ^ 2) := mul_left_comm _ _ _
      _ ≤ hSqLeCube * M2 := mul_le_mul' hA7 hb2
  have hn2 : w t * w (a2 * valuation_second_log_deriv_diff_eq_one) ^ 2 ≤ hSqLeCube * M2 := by
    rw [map_mul, mul_pow, mul_comm hSqLeCube]
    calc w t * (w a2 ^ 2 * w valuation_second_log_deriv_diff_eq_one ^ 2) = w a2 ^ 2 * (w t *
        w valuation_second_log_deriv_diff_eq_one ^ 2) := mul_left_comm _ _ _
      _ ≤ M2 * hSqLeCube := mul_le_mul' haAux6 hb1
  have hS : ∀ {a b : F} {N : Γ}, w a ^ 2 ≤ N → w t * w b ^ 2 ≤ N → w (a ^ 2 + t * b ^ 2) ≤ N :=
    fun ha hb => Valuation.map_add_le w (by rwa [map_pow]) (by rwa [map_mul, map_pow])
  have hY : w (a1 * a2 * (t * valuation_second_log_deriv_diff_eq_one * b2)) ≤ hSqLeCube *
      M2 := by rw [map_mul]; exact mul_le_of_sq_le hu2 hVSpec3
  have hrSq : w (r1 * r2) ≤ hSqLeCube * M2 := by rw [map_mul]; exact mul_le_mul' hr1 hR5
  refine ⟨hu2, hVSpec3, (pow_le_pow_left₀ zero_le (Valuation.map_add w _ _) 2).trans
    (max_sq_le_of_sq_le hu2 hVSpec3), hHalfBound, hn2, (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le
    (Valuation.map_add w _ _) 2)).trans (weighted_max_sq_le hHalfBound hn2), hS hA7 hb1, hS haAux6 hb2, hY, ?_⟩
  refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_)
    (Valuation.map_add_le w hrSq hrSq)) ?_
  · rw [map_mul]; exact mul_le_mul' hr1 (hS haAux6 hb2)
  · rw [map_mul, mul_comm hSqLeCube]; exact mul_le_mul' hR5 (hS hA7 hb1)
  · rw [Valuation.map_neg]; exact Valuation.map_add_le w hY hY

theorem le_two_mul_of_eq_two_mul {A B M : Γ} (e : A = w 2 * B) (h : B ≤ M) : A ≤ w 2 * M := by
  rw [e]; gcongr

theorem quadratic_residual_mul_error_le (hδ : IsApproximateDerivation2 2 w δ) (h2 : w 2 < 1)
    {t g h a1 valuation_second_log_deriv_diff_eq_one r1 a2 b2 r2 : F} {hSqLeCube M2 : Γ}
    (hA7 : w a1 ^ 2 ≤ hSqLeCube) (hb1 : w t * w valuation_second_log_deriv_diff_eq_one ^ 2 ≤ hSqLeCube) (hr1 : w r1 ≤ hSqLeCube)
    (haAux6 : w a2 ^ 2 ≤ M2) (hb2 : w t * w b2 ^ 2 ≤ M2) (hR5 : w r2 ≤ M2)
    (hg : g = a1 ^ 2 + t * valuation_second_log_deriv_diff_eq_one ^ 2 + 2 * r1) (hh : h = a2 ^ 2 + t * b2 ^ 2 + 2 * r2) :
    w (quadraticCorrectionResidual δ t (g * h) (a1 * a2 + t * valuation_second_log_deriv_diff_eq_one * b2)
        (a1 * b2 + a2 * valuation_second_log_deriv_diff_eq_one)
      (r1 * (a2 ^ 2 + t * b2 ^ 2) + r2 * (a1 ^ 2 + t * valuation_second_log_deriv_diff_eq_one ^ 2) + (r1 * r2 + r1 * r2) +
        -(a1 * a2 * (t * valuation_second_log_deriv_diff_eq_one * b2) + a1 * a2 * (t * valuation_second_log_deriv_diff_eq_one * b2))) -
      (δ (g * h) - g * δ h - h * δ g) - g * quadraticCorrectionResidual δ t h a2 b2 r2 - h *
          quadraticCorrectionResidual δ t g a1 valuation_second_log_deriv_diff_eq_one r1) ≤
      w 2 * (w 2 * (hSqLeCube * M2)) := by
  have h21 : w 2 ≤ 1 := h2.le
  obtain ⟨hu2, hVSpec3, haLower2, hHalfBound, hn2, hBBound, hS1, hS2, hY, -⟩ := product_decomposition_bounds hA7 hb1 hr1 haAux6 hb2 hR5
  have huv : w (a1 * a2) * w (t * valuation_second_log_deriv_diff_eq_one * b2) ≤ hSqLeCube * M2 := mul_le_of_sq_le hu2 hVSpec3
  have hrSq : w (r1 * r2) ≤ hSqLeCube * M2 := by rw [map_mul]; exact mul_le_mul' hr1 hR5
  have hX1 : w (r1 * (a2 ^ 2 + t * b2 ^ 2)) ≤ hSqLeCube * M2 := by
    rw [map_mul]; exact mul_le_mul' hr1 hS2
  have hX2 : w (r2 * (a1 ^ 2 + t * valuation_second_log_deriv_diff_eq_one ^ 2)) ≤ hSqLeCube * M2 := by
    rw [map_mul, mul_comm hSqLeCube]; exact mul_le_mul' hR5 hS1
  have hCubeMono : w (r1 * r2 + r1 * r2) ≤ hSqLeCube * M2 := Valuation.map_add_le w hrSq hrSq
  have hBoxLeft : w (a1 * a2 * (t * valuation_second_log_deriv_diff_eq_one * b2) + a1 * a2 * (t *
      valuation_second_log_deriv_diff_eq_one * b2)) ≤ hSqLeCube * M2 :=
    Valuation.map_add_le w hY hY
  have hFirstSum := Valuation.map_add_le w hX1 hX2
  have hFullSum := Valuation.map_add_le w hFirstSum hCubeMono
  have hXFourth : w (-(a1 * a2 * (t * valuation_second_log_deriv_diff_eq_one * b2) + a1 * a2 * (t *
      valuation_second_log_deriv_diff_eq_one * b2))) ≤ hSqLeCube * M2 := by
    rwa [Valuation.map_neg]
  have hWeightAux4 : ∀ {X : Γ}, X ≤ hSqLeCube * M2 → w 2 * X ≤ w 2 * (hSqLeCube * M2) := fun h => by gcongr
  have hValMulRev : w (t * valuation_second_log_deriv_diff_eq_one) * w b2 =
      w (t * valuation_second_log_deriv_diff_eq_one * b2) := (map_mul w _ _).symm
  have e : quadraticCorrectionResidual δ t (g * h) (a1 * a2 + t * valuation_second_log_deriv_diff_eq_one * b2)
      (a1 * b2 + a2 * valuation_second_log_deriv_diff_eq_one)
      (r1 * (a2 ^ 2 + t * b2 ^ 2) + r2 * (a1 ^ 2 + t * valuation_second_log_deriv_diff_eq_one ^ 2) + (r1 * r2 + r1 * r2) +
        -(a1 * a2 * (t * valuation_second_log_deriv_diff_eq_one * b2) + a1 * a2 * (t * valuation_second_log_deriv_diff_eq_one * b2))) -
      (δ (g * h) - g * δ h - h * δ g) - g * quadraticCorrectionResidual δ t h a2 b2 r2 - h *
          quadraticCorrectionResidual δ t g a1 valuation_second_log_deriv_diff_eq_one r1 =
      2 * (2 * (r1 * r2)) + 2 * (2 * (a1 * a2 * (t * valuation_second_log_deriv_diff_eq_one * b2))) +
      (-(2 * (a1 * a2 + t * valuation_second_log_deriv_diff_eq_one * b2))) *
        (δ (a1 * a2 + t * valuation_second_log_deriv_diff_eq_one * b2) - δ (a1 * a2) - δ (t *
            valuation_second_log_deriv_diff_eq_one * b2)) +
      (-(2 * (a1 * a2 + t * valuation_second_log_deriv_diff_eq_one * b2))) * (δ (a1 * a2) - a1 * δ a2 - a2 * δ a1) +
      (-(2 * (a1 * a2 + t * valuation_second_log_deriv_diff_eq_one * b2))) * (δ (t *
          valuation_second_log_deriv_diff_eq_one * b2) - t * valuation_second_log_deriv_diff_eq_one * δ b2 -
          b2 * δ (t * valuation_second_log_deriv_diff_eq_one)) +
      (-(2 * (a1 * a2 + t * valuation_second_log_deriv_diff_eq_one * b2) * b2)) * (δ (t *
          valuation_second_log_deriv_diff_eq_one) - t * δ valuation_second_log_deriv_diff_eq_one -
          valuation_second_log_deriv_diff_eq_one * δ t) +
      (-(2 * t * (a1 * b2 + a2 * valuation_second_log_deriv_diff_eq_one))) * (δ (a1 * b2 + a2 *
          valuation_second_log_deriv_diff_eq_one) - δ (a1 * b2) - δ (a2 * valuation_second_log_deriv_diff_eq_one)) +
      (-(2 * t * (a1 * b2 + a2 * valuation_second_log_deriv_diff_eq_one))) * (δ (a1 * b2) - a1 * δ b2 - b2 * δ a1) +
      (-(2 * t * (a1 * b2 + a2 * valuation_second_log_deriv_diff_eq_one))) * (δ (a2 *
          valuation_second_log_deriv_diff_eq_one) - a2 * δ valuation_second_log_deriv_diff_eq_one -
          valuation_second_log_deriv_diff_eq_one * δ a2) +
      (-2) * (δ (r1 * (a2 ^ 2 + t * b2 ^ 2) + r2 * (a1 ^ 2 + t * valuation_second_log_deriv_diff_eq_one ^ 2) + (r1 * r2 + r1 * r2) +
        -(a1 * a2 * (t * valuation_second_log_deriv_diff_eq_one * b2) + a1 * a2 * (t * valuation_second_log_deriv_diff_eq_one * b2))) -
        δ (r1 * (a2 ^ 2 + t * b2 ^ 2) + r2 * (a1 ^ 2 + t * valuation_second_log_deriv_diff_eq_one ^ 2) + (r1 * r2 + r1 * r2)) -
        δ (-(a1 * a2 * (t * valuation_second_log_deriv_diff_eq_one * b2) + a1 * a2 * (t *
            valuation_second_log_deriv_diff_eq_one * b2)))) +
      (-2) * (δ (r1 * (a2 ^ 2 + t * b2 ^ 2) + r2 * (a1 ^ 2 + t * valuation_second_log_deriv_diff_eq_one ^ 2) + (r1 * r2 + r1 * r2)) -
        δ (r1 * (a2 ^ 2 + t * b2 ^ 2) + r2 * (a1 ^ 2 + t * valuation_second_log_deriv_diff_eq_one ^ 2)) - δ (r1 * r2 + r1 * r2)) +
      (-2) * (δ (r1 * (a2 ^ 2 + t * b2 ^ 2) + r2 * (a1 ^ 2 + t * valuation_second_log_deriv_diff_eq_one ^ 2)) -
        δ (r1 * (a2 ^ 2 + t * b2 ^ 2)) - δ (r2 * (a1 ^ 2 + t * valuation_second_log_deriv_diff_eq_one ^ 2))) +
      (-2) * (δ (r1 * (a2 ^ 2 + t * b2 ^ 2)) - r1 * δ (a2 ^ 2 + t * b2 ^ 2) -
        (a2 ^ 2 + t * b2 ^ 2) * δ r1) +
      (-(2 * r1)) * (δ (a2 ^ 2 + t * b2 ^ 2) - δ (a2 ^ 2) - δ (t * b2 ^ 2)) +
      (-(2 * r1)) * (δ (a2 ^ 2) - a2 * δ a2 - a2 * δ a2) +
      (-(2 * r1)) * (δ (t * b2 ^ 2) - t * δ (b2 ^ 2) - b2 ^ 2 * δ t) +
      (-(2 * r1 * t)) * (δ (b2 ^ 2) - b2 * δ b2 - b2 * δ b2) +
      (-2) * (δ (r2 * (a1 ^ 2 + t * valuation_second_log_deriv_diff_eq_one ^ 2)) - r2 * δ (a1 ^ 2 + t *
          valuation_second_log_deriv_diff_eq_one ^ 2) -
        (a1 ^ 2 + t * valuation_second_log_deriv_diff_eq_one ^ 2) * δ r2) +
      (-(2 * r2)) * (δ (a1 ^ 2 + t * valuation_second_log_deriv_diff_eq_one ^ 2) - δ (a1 ^ 2) - δ (t *
          valuation_second_log_deriv_diff_eq_one ^ 2)) +
      (-(2 * r2)) * (δ (a1 ^ 2) - a1 * δ a1 - a1 * δ a1) +
      (-(2 * r2)) * (δ (t * valuation_second_log_deriv_diff_eq_one ^ 2) - t *
          δ (valuation_second_log_deriv_diff_eq_one ^ 2) - valuation_second_log_deriv_diff_eq_one ^ 2 * δ t) +
      (-(2 * r2 * t)) * (δ (valuation_second_log_deriv_diff_eq_one ^ 2) - valuation_second_log_deriv_diff_eq_one *
          δ valuation_second_log_deriv_diff_eq_one - valuation_second_log_deriv_diff_eq_one *
          δ valuation_second_log_deriv_diff_eq_one) +
      (-2) * (δ (r1 * r2 + r1 * r2) - δ (r1 * r2) - δ (r1 * r2)) +
      (-(2 * 2)) * (δ (r1 * r2) - r1 * δ r2 - r2 * δ r1) +
      (-2) * (δ (-(a1 * a2 * (t * valuation_second_log_deriv_diff_eq_one * b2) + a1 * a2 * (t *
          valuation_second_log_deriv_diff_eq_one * b2))) +
        δ (a1 * a2 * (t * valuation_second_log_deriv_diff_eq_one * b2) + a1 * a2 * (t * valuation_second_log_deriv_diff_eq_one * b2))) +
      2 * (δ (a1 * a2 * (t * valuation_second_log_deriv_diff_eq_one * b2) + a1 * a2 * (t *
          valuation_second_log_deriv_diff_eq_one * b2)) - δ (a1 * a2 * (t *
          valuation_second_log_deriv_diff_eq_one * b2)) -
        δ (a1 * a2 * (t * valuation_second_log_deriv_diff_eq_one * b2))) +
      (2 * 2) * (δ (a1 * a2 * (t * valuation_second_log_deriv_diff_eq_one * b2)) - a1 * a2 * δ (t *
          valuation_second_log_deriv_diff_eq_one * b2) -
        t * valuation_second_log_deriv_diff_eq_one * b2 * δ (a1 * a2)) +
      (2 * 2 * (a1 * a2)) * (δ (t * valuation_second_log_deriv_diff_eq_one * b2) - t *
          valuation_second_log_deriv_diff_eq_one * δ b2 - b2 * δ (t * valuation_second_log_deriv_diff_eq_one)) +
      (2 * 2 * (a1 * a2) * b2) * (δ (t * valuation_second_log_deriv_diff_eq_one) - t *
          δ valuation_second_log_deriv_diff_eq_one - valuation_second_log_deriv_diff_eq_one * δ t) +
      (2 * 2 * (t * valuation_second_log_deriv_diff_eq_one * b2)) * (δ (a1 * a2) - a1 * δ a2 - a2 * δ a1) := by
    subst hg hh; unfold quadraticCorrectionResidual; ring
  rw [e]
  refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_)
    ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · rw [map_mul, map_mul]; gcongr
  · rw [map_mul, map_mul]; gcongr
  · exact valuation_mul_le_two_mul (path_add_error_le hδ _ _) (le_two_mul_of_eq_two_mul (by simp only [Valuation.map_neg,
      map_mul, map_pow] <;>
    ac_rfl) (mul_le_of_sq_le haLower2 (max_sq_le_of_sq_le hu2 hVSpec3)))
  · exact valuation_mul_le_two_mul (path_mul_error_le hδ _ _) (le_two_mul_of_eq_two_mul (by simp only [Valuation.map_neg,
      map_mul, map_pow] <;>
    ac_rfl) (mul_le_of_sq_le haLower2 hu2))
  · exact valuation_mul_le_two_mul (path_mul_error_le hδ _ _) (le_two_mul_of_eq_two_mul (by simp only [Valuation.map_neg,
      map_mul, map_pow] <;>
    ac_rfl) (mul_le_of_sq_le haLower2 hVSpec3))
  · exact valuation_mul_le_two_mul (path_mul_error_le hδ _ _) (le_two_mul_of_eq_two_mul (by simp only [Valuation.map_neg,
      map_mul, map_pow] <;>
    ac_rfl) (mul_le_of_sq_le haLower2 hVSpec3))
  · exact valuation_mul_le_two_mul (path_add_error_le hδ _ _) (le_two_mul_of_eq_two_mul (by simp only [Valuation.map_neg,
      map_mul, map_pow] <;>
    ac_rfl) (weighted_mul_le_of_weighted_sq_le hBBound (weighted_max_sq_le hHalfBound hn2)))
  · exact valuation_mul_le_two_mul (path_mul_error_le hδ _ _) (le_two_mul_of_eq_two_mul (by simp only [Valuation.map_neg,
      map_mul, map_pow] <;>
    ac_rfl) (weighted_mul_le_of_weighted_sq_le hBBound hHalfBound))
  · exact valuation_mul_le_two_mul (path_mul_error_le hδ _ _) (le_two_mul_of_eq_two_mul (by simp only [Valuation.map_neg,
      map_mul, map_pow] <;>
    ac_rfl) (weighted_mul_le_of_weighted_sq_le hBBound hn2))
  · exact valuation_mul_le_two_mul (path_add_error_le hδ _ _) (le_two_mul_of_eq_two_mul (by simp only [Valuation.map_neg,
      map_mul, map_pow] <;>
    ac_rfl) (max_le hFullSum hXFourth))
  · exact valuation_mul_le_two_mul (path_add_error_le hδ _ _) (le_two_mul_of_eq_two_mul (by simp only [Valuation.map_neg,
      map_mul, map_pow] <;>
    ac_rfl) (max_le hFirstSum hCubeMono))
  · exact valuation_mul_le_two_mul (path_add_error_le hδ _ _) (le_two_mul_of_eq_two_mul (by simp only [Valuation.map_neg,
      map_mul, map_pow] <;>
    ac_rfl) (max_le hX1 hX2))
  · exact valuation_mul_le_two_mul (path_mul_error_le hδ _ _) (le_two_mul_of_eq_two_mul (by simp only [Valuation.map_neg,
      map_mul, map_pow] <;>
    ac_rfl) (mul_le_mul' hr1 hS2))
  · exact valuation_mul_le_two_mul (path_add_error_le hδ _ _) (le_two_mul_of_eq_two_mul (by simp only [Valuation.map_neg,
      map_mul, map_pow] <;>
    ac_rfl) (mul_le_mul' hr1 (max_le (by rwa [map_pow] : w (a2 ^ 2) ≤ M2) (by rwa [map_mul,
    map_pow] : w (t * b2 ^ 2) ≤ M2))))
  · exact valuation_mul_le_two_mul (path_sq_error_le hδ _) (le_two_mul_of_eq_two_mul (by simp only [Valuation.map_neg,
      map_mul, map_pow] <;> ac_rfl)
    (mul_le_mul' hr1 haAux6))
  · exact valuation_mul_le_two_mul (path_mul_error_le hδ _ _) (le_two_mul_of_eq_two_mul (by simp only [Valuation.map_neg,
      map_mul, map_pow] <;>
    ac_rfl) (mul_le_mul' hr1 hb2))
  · exact valuation_mul_le_two_mul (path_sq_error_le hδ _) (le_two_mul_of_eq_two_mul (by simp only [Valuation.map_neg,
      map_mul, map_pow] <;> ac_rfl)
    (mul_le_mul' hr1 hb2))
  · exact valuation_mul_le_two_mul (path_mul_error_le hδ _ _) (le_two_mul_of_eq_two_mul (by simp only [Valuation.map_neg,
      map_mul, map_pow] <;>
    ac_rfl) ((mul_le_mul' hR5 hS1).trans_eq (mul_comm _ _)))
  · exact valuation_mul_le_two_mul (path_add_error_le hδ _ _) (le_two_mul_of_eq_two_mul (by simp only [Valuation.map_neg,
      map_mul, map_pow] <;>
    ac_rfl) ((mul_le_mul' hR5 (max_le (by rwa [map_pow] : w (a1 ^ 2) ≤ hSqLeCube) (by rwa [map_mul,
    map_pow] : w (t * valuation_second_log_deriv_diff_eq_one ^ 2) ≤ hSqLeCube))).trans_eq (mul_comm _ _)))
  · exact valuation_mul_le_two_mul (path_sq_error_le hδ _) (le_two_mul_of_eq_two_mul (by simp only [Valuation.map_neg,
      map_mul, map_pow] <;> ac_rfl)
    ((mul_le_mul' hR5 hA7).trans_eq (mul_comm _ _)))
  · exact valuation_mul_le_two_mul (path_mul_error_le hδ _ _) (le_two_mul_of_eq_two_mul (by simp only [Valuation.map_neg,
      map_mul, map_pow] <;>
    ac_rfl) ((mul_le_mul' hR5 hb1).trans_eq (mul_comm _ _)))
  · exact valuation_mul_le_two_mul (path_sq_error_le hδ _) (le_two_mul_of_eq_two_mul (by simp only [Valuation.map_neg,
      map_mul, map_pow] <;> ac_rfl)
    ((mul_le_mul' hR5 hb1).trans_eq (mul_comm _ _)))
  · exact valuation_mul_le_two_mul (path_add_error_le hδ _ _) (le_two_mul_of_eq_two_mul (by simp only [Valuation.map_neg,
      map_mul, map_pow] <;>
    ac_rfl) (max_le hrSq hrSq))
  · exact valuation_mul_le_two_mul (path_mul_error_le hδ _ _) (le_two_mul_of_eq_two_mul (by simp only [Valuation.map_neg,
      map_mul, map_pow] <;>
    ac_rfl) (mul_le_of_left_le_one h21 (mul_le_mul' hr1 hR5)))
  · exact valuation_mul_le_two_mul (path_neg_error_le hδ _) (le_two_mul_of_eq_two_mul (by simp only [Valuation.map_neg,
      map_mul, map_pow] <;>
    ac_rfl) hBoxLeft)
  · exact valuation_mul_le_two_mul (path_add_error_le hδ _ _) (le_two_mul_of_eq_two_mul (by simp only [Valuation.map_neg,
      map_mul, map_pow] <;>
    ac_rfl) (max_le hY hY))
  · exact valuation_mul_le_two_mul (path_mul_error_le hδ _ _) (le_two_mul_of_eq_two_mul (by simp only [Valuation.map_neg,
      map_mul, map_pow] <;>
    ac_rfl) (mul_le_of_left_le_one h21 huv))
  · exact valuation_mul_le_two_mul (path_mul_error_le hδ _ _) (le_two_mul_of_eq_two_mul (by simp only [Valuation.map_neg,
      map_mul, map_pow] <;>
    ac_rfl) (mul_le_of_left_le_one h21 huv))
  · exact valuation_mul_le_two_mul (path_mul_error_le hδ _ _) (le_two_mul_of_eq_two_mul (by simp only [Valuation.map_neg,
      map_mul, map_pow] <;>
    ac_rfl) (mul_le_of_left_le_one h21 huv))
  · exact valuation_mul_le_two_mul (path_mul_error_le hδ _ _) (le_two_mul_of_eq_two_mul (by simp only [Valuation.map_neg,
      map_mul, map_pow] <;>
    ac_rfl) (mul_le_of_left_le_one h21 huv))

theorem quadratic_correction_mul_error_le (hδ : IsApproximateDerivation2 2 w δ) (h2 : w 2 < 1) (hPow20 : (2 :
    F) ≠ 0) {t g h a1 valuation_second_log_deriv_diff_eq_one r1 a2 b2 r2 : F}
    {hSqLeCube M2 : Γ} (hA7 : w a1 ^ 2 ≤ hSqLeCube) (hb1 : w t * w valuation_second_log_deriv_diff_eq_one ^ 2 ≤
        hSqLeCube) (hr1 : w r1 ≤ hSqLeCube)
    (haAux6 : w a2 ^ 2 ≤ M2) (hb2 : w t * w b2 ^ 2 ≤ M2) (hR5 : w r2 ≤ M2)
    (hg : g = a1 ^ 2 + t * valuation_second_log_deriv_diff_eq_one ^ 2 + 2 * r1) (hh : h = a2 ^ 2 + t * b2 ^ 2 + 2 * r2) :
    w (val δ t (g * h) (a1 * a2 + t * valuation_second_log_deriv_diff_eq_one * b2) (a1 * b2 + a2 * valuation_second_log_deriv_diff_eq_one)
      (r1 * (a2 ^ 2 + t * b2 ^ 2) + r2 * (a1 ^ 2 + t * valuation_second_log_deriv_diff_eq_one ^ 2) + (r1 * r2 + r1 * r2) +
        -(a1 * a2 * (t * valuation_second_log_deriv_diff_eq_one * b2) + a1 * a2 * (t * valuation_second_log_deriv_diff_eq_one * b2))) -
      g ^ 2 * val δ t h a2 b2 r2 - h ^ 2 * val δ t g a1 valuation_second_log_deriv_diff_eq_one r1 -
      ((δ (g * h) - g * δ h - h * δ g) / 2) ^ 2) ≤ w 2 * (hSqLeCube * M2) ^ 2 := by
  have h21 : w 2 ≤ 1 := h2.le
  obtain ⟨hu2, hVSpec3, -, hHalfBound, hn2, -, hS1, hS2, hY, -⟩ := product_decomposition_bounds hA7 hb1 hr1 haAux6 hb2 hR5
  have hE := quadratic_residual_mul_error_le (g := g) (h := h) hδ h2 hA7 hb1 hr1 haAux6 hb2 hR5 hg hh
  have hD1 := square_decomposition_error_le hδ h2 hA7 hb1 hr1 hg
  have hBoundD := square_decomposition_error_le hδ h2 haAux6 hb2 hR5 hh
  have hDecomp : ∀ {a b r : F} {N : Γ}, w a ^ 2 ≤ N → w t * w b ^ 2 ≤ N → w r ≤ N →
      w (a ^ 2 + t * b ^ 2 + 2 * r) ≤ N := fun ha hb hr =>
    Valuation.map_add_le w (Valuation.map_add_le w (by rwa [map_pow]) (by rwa [map_mul, map_pow]))
      (by rw [map_mul]; exact mul_le_of_left_le_one h21 hr)
  have hGauge : w g ≤ hSqLeCube := hg ▸ hDecomp hA7 hb1 hr1
  have hHtBound : w h ≤ M2 := hh ▸ hDecomp haAux6 hb2 hR5
  have hDataZ : w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (hSqLeCube * M2) :=
    (path_mul_error_le hδ g h).trans (by gcongr)
  unfold val
  obtain ⟨ε, heAux8⟩ : ∃ ε, quadraticCorrectionResidual δ t (g * h) (a1 * a2 + t *
      valuation_second_log_deriv_diff_eq_one * b2) (a1 * b2 + a2 * valuation_second_log_deriv_diff_eq_one)
      (r1 * (a2 ^ 2 + t * b2 ^ 2) + r2 * (a1 ^ 2 + t * valuation_second_log_deriv_diff_eq_one ^ 2) + (r1 * r2 + r1 * r2) +
        -(a1 * a2 * (t * valuation_second_log_deriv_diff_eq_one * b2) + a1 * a2 * (t * valuation_second_log_deriv_diff_eq_one * b2))) =
      (δ (g * h) - g * δ h - h * δ g) + g * quadraticCorrectionResidual δ t h a2 b2 r2 + h *
          quadraticCorrectionResidual δ t g a1 valuation_second_log_deriv_diff_eq_one r1 + ε :=
    ⟨_, (add_sub_cancel _ _).symm⟩
  have hε : w (ε / 2) ≤ w 2 * (hSqLeCube * M2) := by
    refine valuation_div_two_le3 hPow20 ?_
    have : quadraticCorrectionResidual δ t (g * h) (a1 * a2 + t * valuation_second_log_deriv_diff_eq_one * b2)
        (a1 * b2 + a2 * valuation_second_log_deriv_diff_eq_one)
      (r1 * (a2 ^ 2 + t * b2 ^ 2) + r2 * (a1 ^ 2 + t * valuation_second_log_deriv_diff_eq_one ^ 2) + (r1 * r2 + r1 * r2) +
        -(a1 * a2 * (t * valuation_second_log_deriv_diff_eq_one * b2) + a1 * a2 * (t * valuation_second_log_deriv_diff_eq_one * b2))) -
      (δ (g * h) - g * δ h - h * δ g) - g * quadraticCorrectionResidual δ t h a2 b2 r2 - h *
          quadraticCorrectionResidual δ t g a1 valuation_second_log_deriv_diff_eq_one r1 = ε := by
      rw [heAux8]; ring
    rwa [this] at hE
  rw [heAux8]
  generalize quadraticCorrectionResidual δ t g a1 valuation_second_log_deriv_diff_eq_one r1 = D1 at hD1 ⊢
  generalize quadraticCorrectionResidual δ t h a2 b2 r2 = D2 at hBoundD ⊢
  generalize δ (g * h) - g * δ h - h * δ g = Z at hDataZ ⊢
  have hα := valuation_div_two_le3 hPow20 hDataZ
  have he1 := valuation_div_two_le3 hPow20 hD1
  have hESq := valuation_div_two_le3 hPow20 hBoundD
  have hg2 : w (g * (D2 / 2)) ≤ hSqLeCube * M2 := by rw [map_mul]; exact mul_le_mul' hGauge hESq
  have hLower : w (h * (D1 / 2)) ≤ hSqLeCube * M2 := by
    rw [map_mul, mul_comm hSqLeCube]; exact mul_le_mul' hHtBound he1
  have hQ2 : w (t * (a1 * b2) ^ 2) ≤ hSqLeCube * M2 := by rwa [map_mul, map_pow]
  have hQAux6 : w (t * (a2 * valuation_second_log_deriv_diff_eq_one) ^ 2) ≤ hSqLeCube * M2 := by rwa [map_mul, map_pow]
  have hmn : w (t * (a1 * b2) * (a2 * valuation_second_log_deriv_diff_eq_one)) ≤ hSqLeCube * M2 := by
    rw [map_mul, map_mul]; exact weighted_mul_le_of_weighted_sq_le hHalfBound hn2
  have hFirstProduct3 : w ((a1 * a2) ^ 2) ≤ hSqLeCube * M2 := by rwa [map_pow]
  have hSecondProduct2 : w ((t * valuation_second_log_deriv_diff_eq_one * b2) ^ 2) ≤ hSqLeCube * M2 := by rwa [map_pow]
  have key : w (2 * (a1 * a2 * (t * valuation_second_log_deriv_diff_eq_one * b2)) * (t * (a1 * b2) ^ 2) +
      2 * (a1 * a2 * (t * valuation_second_log_deriv_diff_eq_one * b2)) * (t * (a2 * valuation_second_log_deriv_diff_eq_one) ^ 2) +
      2 * (a1 * a2) ^ 2 * (t * (a1 * b2) * (a2 * valuation_second_log_deriv_diff_eq_one)) +
      2 * (t * valuation_second_log_deriv_diff_eq_one * b2) ^ 2 * (t * (a1 * b2) * (a2 * valuation_second_log_deriv_diff_eq_one)) +
      2 * (-(r1 * a2 ^ 2)) * (2 * (a1 ^ 2 + t * valuation_second_log_deriv_diff_eq_one ^ 2) * (t * b2 ^ 2)) +
      2 * (-(r1 * a2 ^ 2)) * (2 * r1 * (t * b2 ^ 2)) +
      2 * (-(r2 * a1 ^ 2)) * (2 * (a2 ^ 2 + t * b2 ^ 2) * (t * valuation_second_log_deriv_diff_eq_one ^ 2)) +
      2 * (-(r2 * a1 ^ 2)) * (2 * r2 * (t * valuation_second_log_deriv_diff_eq_one ^ 2)) +
      2 * (Z / 2) * (g * (D2 / 2)) + 2 * (Z / 2) * (h * (D1 / 2)) + 2 * (Z / 2) * (ε / 2) +
      2 * (g * (D2 / 2)) * (h * (D1 / 2)) + 2 * (g * (D2 / 2)) * (ε / 2) +
      2 * (h * (D1 / 2)) * (ε / 2) + (ε / 2) ^ 2) ≤ w 2 * (hSqLeCube * M2) ^ 2 := by
    refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_)
      ?_) ?_) ?_) ?_) ?_
    · rw [map_mul, map_mul]; exact mul_mul_le_mul_sq hY hQ2
    · rw [map_mul, map_mul]; exact mul_mul_le_mul_sq hY hQAux6
    · rw [map_mul, map_mul]; exact mul_mul_le_mul_sq hFirstProduct3 hmn
    · rw [map_mul, map_mul]; exact mul_mul_le_mul_sq hSecondProduct2 hmn
    · rw [map_mul, map_mul]
      refine hFirstTerm h21 (by rw [Valuation.map_neg, map_mul, map_pow]; exact mul_le_mul' hr1 haAux6) ?_
      rw [map_mul, map_mul, map_mul, map_pow, mul_assoc]; gcongr
    · rw [map_mul, map_mul]
      refine hFirstTerm h21 (by rw [Valuation.map_neg, map_mul, map_pow]; exact mul_le_mul' hr1 haAux6) ?_
      rw [map_mul, map_mul, map_mul, map_pow, mul_assoc]; gcongr
    · rw [map_mul, map_mul]
      refine hFirstTerm h21 (by
        rw [Valuation.map_neg, map_mul, map_pow, mul_comm hSqLeCube]; exact mul_le_mul' hR5 hA7) ?_
      rw [map_mul, map_mul, map_mul, map_pow, mul_assoc, mul_comm hSqLeCube]; gcongr
    · rw [map_mul, map_mul]
      refine hFirstTerm h21 (by
        rw [Valuation.map_neg, map_mul, map_pow, mul_comm hSqLeCube]; exact mul_le_mul' hR5 hA7) ?_
      rw [map_mul, map_mul, map_mul, map_pow, mul_assoc, mul_comm hSqLeCube]; gcongr
    · rw [map_mul, map_mul]; exact mul_mul_le_mul_sq hα hg2
    · rw [map_mul, map_mul]; exact mul_mul_le_mul_sq hα hLower
    · rw [map_mul, map_mul]; exact hFirstTerm h21 hα hε
    · rw [map_mul, map_mul]; exact mul_mul_le_mul_sq hg2 hLower
    · rw [map_mul, map_mul]; exact hFirstTerm h21 hg2 hε
    · rw [map_mul, map_mul]; exact hFirstTerm h21 hLower hε
    · rw [map_pow, sq]; exact mul_le_mul_sq_of_both_scaled h21 hε hε
  convert key using 2
  subst hg hh
  field_simp
  ring

theorem quadratic_correction_of_square_basis2 : QuadraticCorrectionExistence := by
  intro K F _ _ _ _ _ D u _ w δ t h2 hδ ht
  have hPow20 : (2 : F) ≠ 0 := by
    have := charZero_of_injective_algebraMap (algebraMap K F).injective
    exact two_ne_zero
  have h21 : w 2 ≤ 1 := h2.le
  choose A B R hDecomp hA hB hR using exists_bounded_square_decomposition h2 hPow20 ht
  refine ⟨fun g => val δ t g (A g) (B g) (R g), { bound := ?_, add := ?_, mul := ?_ }⟩
  · intro g
    refine Valuation.map_add_le w ?_ ?_
    · rw [map_mul, map_mul, map_pow, map_pow, mul_assoc, sq (w g)]
      exact mul_le_mul' (hA g) (hB g)
    · rw [map_pow]
      exact pow_le_pow_left₀ zero_le (valuation_div_two_le3 hPow20 (square_decomposition_error_le hδ h2 (hA g)
          (hB g) (hR g) (hDecomp g))) 2
  · intro g h
    set M := max (w g) (w h)
    have algebraic_coord := (hA g).trans (le_max_left (w g) (w h))
    have exists_model_with_given_periods := (hB g).trans (le_max_left (w g) (w h))
    have hFlatRep := (hR g).trans (le_max_left (w g) (w h))
    have artinHasseCoeff := (hA h).trans (le_max_right (w g) (w h))
    have bp2 := (hB h).trans (le_max_right (w g) (w h))
    have limitForm := (hR h).trans (le_max_right (w g) (w h))
    have hs : g + h = (A g + A h) ^ 2 + t * (B g + B h) ^ 2 +
        2 * (R g + R h + -(A g * A h + t * B g * B h)) := by
      linear_combination hDecomp g + hDecomp h
    have hCube : w (R g + R h + -(A g * A h + t * B g * B h)) ≤ M := by
      refine Valuation.map_add_le w (Valuation.map_add_le w hFlatRep limitForm) ?_
      rw [Valuation.map_neg]
      exact Valuation.map_add_le w (by rw [map_mul]; exact mul_le_of_sq_le algebraic_coord artinHasseCoeff)
        (by rw [map_mul, map_mul]; exact weighted_mul_le_of_weighted_sq_le exists_model_with_given_periods bp2)
    have hu := valuation_correction_sub_le hδ h2 hPow20 ht
      ((pow_le_pow_left₀ zero_le (Valuation.map_add w _ _) 2).trans (max_sq_le_of_sq_le algebraic_coord artinHasseCoeff))
      ((mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le (Valuation.map_add w _ _) 2)).trans
        (weighted_max_sq_le exists_model_with_given_periods bp2))
      ((hR (g + h)).trans (Valuation.map_add w g h)) hCube (hDecomp (g + h)) hs
    have hWitness := quadratic_correction_add_error_le hδ h2 hPow20 algebraic_coord exists_model_with_given_periods
        hFlatRep artinHasseCoeff bp2 limitForm (hDecomp g) (hDecomp h)
    have := Valuation.map_add_le w hu hWitness
    convert this using 2
    ring
  · intro g h
    obtain ⟨-, -, haLower2, -, -, hBBound, -, -, -, hCube⟩ := product_decomposition_bounds (hA g) (hB g) (hR g) (hA h) (hB h) (hR h)
    have hs : g * h = (A g * A h + t * B g * B h) ^ 2 + t * (A g * B h + A h * B g) ^ 2 +
        2 * (R g * (A h ^ 2 + t * B h ^ 2) + R h * (A g ^ 2 + t * B g ^ 2) +
          (R g * R h + R g * R h) +
          -(A g * A h * (t * B g * B h) + A g * A h * (t * B g * B h))) := by
      linear_combination h * hDecomp g + (A g ^ 2 + t * B g ^ 2 + 2 * R g) * hDecomp h
    have hu := valuation_correction_sub_le hδ h2 hPow20 ht haLower2 hBBound ((hR (g * h)).trans_eq (map_mul w g h)) hCube
      (hDecomp (g * h)) hs
    have hWitness := quadratic_correction_mul_error_le hδ h2 hPow20 (hA g) (hB g) (hR g) (hA h) (hB h) (hR h) (hDecomp g) (hDecomp h)
    have := Valuation.map_add_le w hu hWitness
    convert this using 2
    ring

end quadratic_correction_of_square_basis

theorem quadratic_correction_of_square_basis : QuadraticCorrectionExistence := by
  exact ArithmeticCore.DiophantineExamples.quadratic_correction_of_square_basis.quadratic_correction_of_square_basis2

end ArithmeticCore.DiophantineExamples
