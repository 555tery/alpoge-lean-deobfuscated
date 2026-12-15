/- Reading edition
Combines shifted coefficient estimates with absorption of small height powers to control
height and the product of height with an affine offset.
-/

module
public import P.Arithmetic.P.PolynomialValueSetsOnIntegerLattice
public import P.Arithmetic.D.DirectionalTaylorCoefficientBounds
public import P.Arithmetic.T.TranslatedSliceCoefficientBounds
public import P.Arithmetic.P.PolynomialGrowthAtInfinity

@[expose] public section

noncomputable section
namespace ArithmeticCore.Deduction2.BinaryValues2
namespace RayTaylorBounds
open MvPolynomial
open scoped Polynomial

theorem absorb_affine_offset_error (k : ℕ) (e₁ A G y w V s : ℝ) (he₁ : 0 < e₁) (hA : 0 ≤ A) (hG : 0 ≤ G)
    (hy : 1 ≤ y) (hYAlgOfSize : 2 * G / e₁ ≤ y) (hw : 1 ≤ w) (hV : 0 ≤ V)
    (h : e₁ * |s| * y ^ k ≤ A * y ^ (k - 1) * w ^ (k - 1) * V + G * y ^ (k - 1) * (1 + |s|))
    (hk : 1 ≤ k) :
    |s| * y ≤ 2 * (A + G) / e₁ * w ^ (k - 1) * (1 + V) := by
  have hyk : y ^ k = y ^ (k - 1) * y := by rw [← pow_succ]; congr 1; omega
  have hy0 : 0 < y ^ (k - 1) := by positivity
  have hyEq3 : G ≤ e₁ * y / 2 := by rw [div_le_iff₀ he₁] at hYAlgOfSize; linarith
  have hs := abs_nonneg s
  have hw1 : 1 ≤ w ^ (k - 1) := one_le_pow₀ hw
  have key : e₁ / 2 * (|s| * y) ≤ A * w ^ (k - 1) * V + G := by
    have h2 : y ^ (k - 1) * (e₁ / 2 * (|s| * y)) ≤ y ^ (k - 1) * (A * w ^ (k - 1) * V + G) := by
      rw [hyk] at h
      nlinarith [mul_le_mul_of_nonneg_left hyEq3 (mul_nonneg hy0.le hs)]
    exact le_of_mul_le_mul_left h2 hy0
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ he₁]
  nlinarith [mul_nonneg hA (mul_nonneg (sub_nonneg.2 hw1) hV), mul_nonneg hG (sub_nonneg.2 hw1),
    mul_nonneg hG hV, mul_nonneg (mul_nonneg hG (sub_nonneg.2 hw1)) hV, mul_nonneg hA hV]

theorem absorb_small_height_power (k L : ℕ) (ε₀ K y V : ℝ) (hL : ε₀ * L ≤ 1 / 2) (hK : 0 ≤ K)
    (hy : 1 ≤ y) (hV : 0 ≤ V) (h : y ≤ K * (y ^ ε₀) ^ L * (1 + V) ^ (2 * k + 1)) :
    y ≤ K ^ 2 * (1 + V) ^ (4 * k + 2) := by
  have hy0 : 0 < y := by linarith
  have hw : (y ^ ε₀) ^ L ≤ Real.sqrt y := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy0.le, Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hy hL
  have hX : 0 ≤ (1 + V) ^ (2 * k + 1) := by positivity
  have h1 : Real.sqrt y * Real.sqrt y ≤ K * Real.sqrt y * (1 + V) ^ (2 * k + 1) := by
    rw [Real.mul_self_sqrt hy0.le]
    calc y ≤ K * (y ^ ε₀) ^ L * (1 + V) ^ (2 * k + 1) := h
      _ ≤ K * Real.sqrt y * (1 + V) ^ (2 * k + 1) := by gcongr
  have hsq : 0 < Real.sqrt y := Real.sqrt_pos.2 hy0
  have h2 : Real.sqrt y ≤ K * (1 + V) ^ (2 * k + 1) := by
    have : Real.sqrt y * Real.sqrt y ≤ Real.sqrt y * (K * (1 + V) ^ (2 * k + 1)) := by linarith
    exact le_of_mul_le_mul_left this hsq
  have h3 := mul_self_le_mul_self hsq.le h2
  rw [Real.mul_self_sqrt hy0.le] at h3
  calc y ≤ K * (1 + V) ^ (2 * k + 1) * (K * (1 + V) ^ (2 * k + 1)) := h3
    _ = K ^ 2 * (1 + V) ^ (4 * k + 2) := by ring

theorem offset_bound_of_height_bound (k : ℕ) (ε ε₀ scaleOne scaleTwo y V s : ℝ) (hε₀ : 0 < ε₀)
    (hε : ε₀ * (k - 1 : ℕ) * (4 * k + 2) ≤ ε) (hScaleOne : 0 ≤ scaleOne) (hScaleTwo : 0 ≤ scaleTwo) (hy : 1 ≤ y)
    (hV : 0 ≤ V)
    (hyV : y ≤ scaleTwo * (1 + V) ^ (4 * k + 2)) (hs : |s| * y ≤ scaleOne * (y ^ ε₀) ^ (k - 1) * (1 + V)) :
    |s| * y ≤ scaleOne * scaleTwo ^ (ε₀ * (k - 1 : ℕ)) * (1 + V) ^ (1 + ε) := by
  have hy0 : 0 ≤ y := by linarith
  have hV1 : 1 ≤ 1 + V := by linarith
  have he : 0 ≤ ε₀ * (k - 1 : ℕ) := by positivity
  have h1 : (y ^ ε₀) ^ (k - 1) ≤ scaleTwo ^ (ε₀ * (k - 1 : ℕ)) * (1 + V) ^ ε := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy0]
    calc y ^ (ε₀ * (k - 1 : ℕ)) ≤ (scaleTwo * (1 + V) ^ (4 * k + 2)) ^ (ε₀ * (k - 1 : ℕ)) :=
          Real.rpow_le_rpow hy0 hyV he
      _ = scaleTwo ^ (ε₀ * (k - 1 : ℕ)) * (1 + V) ^ ((4 * k + 2 : ℕ) * (ε₀ * (k - 1 : ℕ))) := by
          rw [Real.mul_rpow hScaleTwo (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      _ ≤ scaleTwo ^ (ε₀ * (k - 1 : ℕ)) * (1 + V) ^ ε := by
          have h4 :
              ((4 * k + 2 : ℕ) : ℝ) * (ε₀ * (k - 1 : ℕ)) = ε₀ * (k - 1 : ℕ) * (4 * k + 2) := by
            push_cast; ring
          gcongr
          linarith
  calc |s| * y ≤ scaleOne * (y ^ ε₀) ^ (k - 1) * (1 + V) := hs
    _ ≤ scaleOne * (scaleTwo ^ (ε₀ * (k - 1 : ℕ)) * (1 + V) ^ ε) * (1 + V) := by gcongr
    _ = scaleOne * scaleTwo ^ (ε₀ * (k - 1 : ℕ)) * (1 + V) ^ (1 + ε) := by
      rw [Real.rpow_add (by linarith), Real.rpow_one]; ring

theorem shifted_binomial_sum_bound (D i : ℕ) (c : ℕ → ℝ) (T V s : ℝ) (hT : 0 ≤ T)
    (hc : ∀ n, |c n| ≤ T ^ n * V) :
    |∑ n ∈ Finset.range (D + 1), ((n + i).choose i : ℝ) * c (n + i) * (-s) ^ n| ≤
      (∑ n ∈ Finset.range (D + 1), ((n + i).choose i : ℝ)) * T ^ i * V * (1 + T * |s|) ^ D := by
  have hV : 0 ≤ V := le_trans (abs_nonneg _) ((hc 0).trans (by simp))
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun n hn => ?_
  have hNormComparison : n ≤ D := Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)
  have hTs : 0 ≤ T * |s| := by positivity
  have h1 : (T * |s|) ^ n ≤ (1 + T * |s|) ^ D :=
    (pow_le_pow_left₀ hTs (by linarith) n).trans (pow_le_pow_right₀ (by linarith) hNormComparison)
  rw [abs_mul, abs_mul, abs_pow, abs_neg, Nat.abs_cast]
  have h2 : |c (n + i)| * |s| ^ n ≤ T ^ i * V * (1 + T * |s|) ^ D := by
    calc |c (n + i)| * |s| ^ n ≤ T ^ (n + i) * V * |s| ^ n := by gcongr; exact hc _
      _ = T ^ i * V * (T * |s|) ^ n := by ring
      _ ≤ T ^ i * V * (1 + T * |s|) ^ D := by gcongr
  calc ((n + i).choose i : ℝ) * |c (n + i)| * |s| ^ n
      = ((n + i).choose i : ℝ) * (|c (n + i)| * |s| ^ n) := by ring
    _ ≤ ((n + i).choose i : ℝ) * (T ^ i * V * (1 + T * |s|) ^ D) := by gcongr
    _ = ((n + i).choose i : ℝ) * T ^ i * V * (1 + T * |s|) ^ D := by ring

theorem height_bound_of_shifted_coeff (i k : ℕ) (e₂ M auxConst scaleOne y w V s : ℝ) (he₂ : 0 < e₂) (hM :
    0 ≤ M) (hAuxConstNonneg2 : 0 ≤ auxConst)
    (hy : 1 ≤ y) (hw : 1 ≤ w) (hV : 0 ≤ V) (hk : 1 ≤ k)
    (hs : |s| * y ≤ scaleOne * w ^ (k - 1) * (1 + V))
    (h : e₂ * y ^ (i + 1) ≤ M * (auxConst * y * w) ^ i * V * (1 + auxConst * y * w * |s|) ^ (2 * k)) :
    y ≤ M * auxConst ^ i * (1 + auxConst * scaleOne) ^ (2 * k) / e₂ * w ^ (i + k * (2 * k)) *
      (1 + V) ^ (2 * k + 1) := by
  have hwk : w * w ^ (k - 1) = w ^ k := by rw [← pow_succ']; congr 1; omega
  have hOneLeWPow2 : 1 ≤ w ^ k := one_le_pow₀ hw
  have hDataZ : 1 + auxConst * y * w * |s| ≤ (1 + auxConst * scaleOne) * w ^ k * (1 + V) := by
    have : auxConst * y * w * |s| ≤ auxConst * scaleOne * w ^ k * (1 + V) := by
      calc auxConst * y * w * |s| = auxConst * w * (|s| * y) := by ring
        _ ≤ auxConst * w * (scaleOne * w ^ (k - 1) * (1 + V)) := by gcongr
        _ = auxConst * scaleOne * (w * w ^ (k - 1)) * (1 + V) := by ring
        _ = auxConst * scaleOne * w ^ k * (1 + V) := by rw [hwk]
    nlinarith [mul_le_mul hOneLeWPow2 (le_refl (1 + V)) (by linarith) (by linarith : (0:ℝ) ≤ w ^ k)]
  have hZPos : 0 ≤ 1 + auxConst * y * w * |s| := by positivity
  have hPowBound8 : (1 + auxConst * y * w * |s|) ^ (2 * k) ≤
      (1 + auxConst * scaleOne) ^ (2 * k) * w ^ (k * (2 * k)) * (1 + V) ^ (2 * k) := by
    calc (1 + auxConst * y * w * |s|) ^ (2 * k) ≤ ((1 + auxConst * scaleOne) * w ^ k * (1 + V)) ^ (2 * k) := by gcongr
      _ = _ := by rw [mul_pow, mul_pow, ← pow_mul]
  have hy0 : 0 < y ^ i := by positivity
  have h2 : y ^ i * (e₂ * y) ≤ y ^ i * (M * auxConst ^ i * (1 + auxConst * scaleOne) ^ (2 * k) *
      w ^ (i + k * (2 * k)) * (1 + V) ^ (2 * k + 1)) := by
    have hV1 : V ≤ 1 + V := by linarith
    calc y ^ i * (e₂ * y) = e₂ * y ^ (i + 1) := by ring
      _ ≤ M * (auxConst * y * w) ^ i * V * (1 + auxConst * y * w * |s|) ^ (2 * k) := h
      _ ≤ M * (auxConst * y * w) ^ i * (1 + V) *
          ((1 + auxConst * scaleOne) ^ (2 * k) * w ^ (k * (2 * k)) * (1 + V) ^ (2 * k)) := by gcongr
      _ = _ := by ring
  have h3 := le_of_mul_le_mul_left h2 hy0
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ he₂]
  linarith

end RayTaylorBounds

open MvPolynomial RayTaylorBounds in
theorem derive_affine_offset_estimates : DerivBoundsImplyHeight := by
  intro hChain7 f k a b ε hk hε hCover21
  obtain ⟨F, a', b', haLePrime, hFSpec, hsupp, ⟨mk, hMkMemSupport, hDerived3, hStabSpec⟩, ⟨m768693, hMiMemSupport, hmi⟩⟩ := hCover21
  have hkBound5 : 1 ≤ k := by omega
  have hpj : (firstVariableCoeff F (m768693 0)).coeff (m768693 1) = F.coeff m768693 := coeff_first_variable_coeff F m768693
  have hCoeffNeZero6 : F.coeff m768693 ≠ 0 := mem_support_iff.1 hMiMemSupport
  have hp0 : firstVariableCoeff F (m768693 0) ≠ 0 := fun h => hCoeffNeZero6 (by rw [← hpj, h, Polynomial.coeff_zero])
  have hpd : m768693 1 ≤ (firstVariableCoeff F (m768693 0)).natDegree :=
    Polynomial.le_natDegree_of_ne_zero (by rw [hpj]; exact hCoeffNeZero6)
  obtain ⟨e₀, R₀, he₀, hR₀, hLow4⟩ := poly_eval_lower_bound_at_infinity _ hp0
  have hD : ∀ m ∈ F.support, m 0 ≤ 2 * k := fun m hm => by
    rcases (hsupp m hm).1 with h | h <;> omega
  set i := m768693 0 with hi
  set L := i + k * (2 * k) with hL
  set ε₀ : ℝ := min (1 / (2 * ((L : ℝ) + 1))) (ε / ((4 * k + 2) * k)) with hEpsZeroDef
  have hCast : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hε₀ : 0 < ε₀ := lt_min (by positivity) (by positivity)
  have hEpsZeroLeOne : ε₀ ≤ 1 := (min_le_left _ _).trans (by
    rw [div_le_one (by positivity)]; have : (0 : ℝ) ≤ L := by positivity
    linarith)
  have hEpsZeroMulLeHalf : ε₀ * L ≤ 1 / 2 := by
    have h1 : ε₀ * (2 * ((L : ℝ) + 1)) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right (min_le_left (1 / (2 * ((L : ℝ) + 1)))
        (ε / ((4 * k + 2) * k))) (by positivity : (0 : ℝ) ≤ 2 * ((L : ℝ) + 1))
      rwa [div_mul_cancel₀ _ (by positivity)] at this
    nlinarith
  have hEpsZeroScaledLe : ε₀ * (k - 1 : ℕ) * (4 * k + 2) ≤ ε := by
    have h1 : ε₀ * ((4 * k + 2) * k) ≤ ε := by
      have := mul_le_mul_of_nonneg_right (min_le_right (1 / (2 * ((L : ℝ) + 1)))
        (ε / ((4 * k + 2) * k))) (by positivity : (0 : ℝ) ≤ (4 * k + 2) * k)
      rwa [div_mul_cancel₀ _ (by positivity)] at this
    have h2 : ((k - 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.sub_le k 1
    nlinarith
  obtain ⟨H, C₀, hH, hC₀, hCBound⟩ := hChain7 f ε₀ hε₀
  set δ := a' - a with hDeltaDef
  have hDeltaNonneg : 0 < |δ| := abs_pos.2 (sub_ne_zero.2 haLePrime)
  set α := a' / (a' - a) with hα
  set β := 1 / (a' - a) with hβ
  set κ := |δ| / 2 with hκ
  set K₁ := 2 + |a| + κ with hK₁
  set K₃ := 2 * |α| + |β| * K₁ with hK₃
  set auxConst := C₀ * K₁ * K₃ with hAuxConstNonneg2
  set boundConst := 1 + κ + |b| + |δ| + |b'| with hQuotientBound3
  set γ := F.coeff mk with hγ
  have hGamma : γ ≠ 0 := mem_support_iff.1 hMkMemSupport
  set e₁ := k * |γ| * (|δ| / 4) ^ k with he₁
  set SmoothHypersurfaces2 := ∑ m ∈ F.support, |F.coeff m| * ((m 0).choose (k - 1) : ℝ) with hSAux5
  set G := SmoothHypersurfaces2 * boundConst ^ (k - 1) with hG
  set scaleOne := 2 * (auxConst ^ (k - 1) + G) / e₁ with hScaleOne
  set M := ∑ n ∈ Finset.range (2 * k + 1), ((n + i).choose i : ℝ) with hM
  set e₂ := e₀ * (|δ| / 4) ^ (i + 1) with he₂
  set scaleTwo := M * auxConst ^ i * (1 + auxConst * scaleOne) ^ (2 * k) / e₂ with hScaleTwo
  set c := max (max 1 (4 * |b'| / |δ|)) (max (2 * G / e₁) (4 * R₀ / |δ|)) with hc
  have hKappaPos : 0 < κ := by positivity
  have hOneLeKOne : 1 ≤ K₁ := by have := abs_nonneg a; linarith
  have hc1 : 1 ≤ c := le_max_of_le_left (le_max_left _ _)
  have hcb : 4 * |b'| / |δ| ≤ c := (le_max_right _ _).trans (le_max_left _ _)
  have hMonoEq : 2 * G / e₁ ≤ c := (le_max_left _ _).trans (le_max_right _ _)
  have hcR : 4 * R₀ / |δ| ≤ c := (le_max_right _ _).trans (le_max_right _ _)
  have hErrNonneg1 : 0 < e₁ :=
    mul_pos (mul_pos (Nat.cast_pos.2 (by omega)) (abs_pos.2 hGamma)) (pow_pos (div_pos hDeltaNonneg four_pos) k)
  have hETwo2 : 0 < e₂ := mul_pos he₀ (pow_pos (div_pos hDeltaNonneg four_pos) _)
  have hCZeroNonneg3 : 0 ≤ C₀ := by linarith
  have hKThreeNonneg : 0 ≤ K₃ := by have := abs_nonneg α; have := abs_nonneg β; positivity
  have hAuxConstNonneg3 : 0 ≤ auxConst := mul_nonneg (mul_nonneg hCZeroNonneg3 (by linarith)) hKThreeNonneg
  have hOneLeKTwo : 1 ≤ boundConst := by
    have := abs_nonneg b; have := abs_nonneg b'; have := abs_nonneg δ; linarith
  have hCoeffSumNonneg3 : 0 ≤ SmoothHypersurfaces2 := Finset.sum_nonneg fun m _ => by positivity
  have hGNonneg : 0 ≤ G := mul_nonneg hCoeffSumNonneg3 (pow_nonneg (by linarith) _)
  have hScaleOneNonneg : 0 ≤ scaleOne := div_nonneg (by have := pow_nonneg hAuxConstNonneg3 (k - 1); linarith) hErrNonneg1.le
  have hMBound : 0 ≤ M := Finset.sum_nonneg fun n _ => by positivity
  have hScaleTwoNonneg : 0 ≤ scaleTwo := div_nonneg (mul_nonneg (mul_nonneg hMBound (pow_nonneg hAuxConstNonneg3 _))
    (pow_nonneg (by have := mul_nonneg hAuxConstNonneg3 hScaleOneNonneg; linarith) _)) hETwo2.le
  clear_value c scaleTwo e₂ M scaleOne G SmoothHypersurfaces2 e₁ γ boundConst auxConst K₃ K₁ κ β α δ ε₀ L
  refine ⟨H, max (scaleTwo ^ 2) (scaleOne * (scaleTwo ^ 2) ^ (ε₀ * (k - 1 : ℕ))), hH, κ, c, hKappaPos, by linarith, ?_⟩
  intro z hz hEstimate11
  obtain ⟨hLt, hz2⟩ := hz
  simp only [Rat.cast_intCast, Rat.cast_one, Real.rpow_one] at hLt hz2
  set x : ℝ := (z.1 : ℝ) with hx
  set y : ℝ := (z.2 : ℝ) with hy
  set V := |(val f z : ℝ)| with hV
  have hV0 : 0 ≤ V := abs_nonneg _
  have hy1 : 1 ≤ y := hc1.trans hz2.le
  have hyb : 4 * |b'| / |δ| ≤ y := hcb.trans hz2.le
  have hYAlgOfSize : 2 * G / e₁ ≤ y := hMonoEq.trans hz2.le
  have hyR : 4 * R₀ / |δ| ≤ y := hcR.trans hz2.le
  have hxa : |x - a * y| ≤ κ * y := hLt
  have hAbsXBound : |x| ≤ (|a| + κ) * y := by
    have h1 : |x| ≤ |x - a * y| + |a * y| := by
      have := abs_add_le (x - a * y) (a * y); rwa [sub_add_cancel] at this
    rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < y)] at h1
    linarith
  set s := x - a * y - b with hs
  set t := x - a' * y - b' with ht
  set w := y ^ ε₀ with hw
  have hw1 : 1 ≤ w := Real.one_le_rpow hy1 hε₀.le
  set φ := aeval (rayCoordinates x y α β) (map (algebraMap ℚ ℝ) f) with hPhiEq4
  clear_value w t s V y x
  have hφ : φ = aeval ![Polynomial.X + Polynomial.C s, Polynomial.C t] F := by
    rw [hPhiEq4, hFSpec, hα, hβ, hs, ht]; exact aeval_along_first_coordinate_line a a' b b' x y haLePrime F
  have hAtomCount2 : budget z ≤ K₁ * y := by
    have : budget z = 1 + |x| + |y| := by rw [hx, hy]; rfl
    rw [this, abs_of_pos (by linarith : (0 : ℝ) < y), hK₁]
    linarith
  have hBudgetNonneg4 : 0 ≤ budget z := by unfold budget; positivity
  have hBudgetPowLe2 : budget z ^ ε₀ ≤ K₁ * w := by
    calc budget z ^ ε₀ ≤ (K₁ * y) ^ ε₀ := Real.rpow_le_rpow hBudgetNonneg4 hAtomCount2 hε₀.le
      _ = K₁ ^ ε₀ * w := by rw [hw]; exact Real.mul_rpow (by linarith) (by linarith)
      _ ≤ K₁ * w := by
        gcongr
        calc K₁ ^ ε₀ ≤ K₁ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneLeKOne hEpsZeroLeOne
          _ = K₁ := Real.rpow_one K₁
  have hPQ : |α| * (1 + |y|) + |β| * (1 + |x|) ≤ K₃ * y := by
    rw [abs_of_pos (by linarith : (0 : ℝ) < y)]
    have h1 : 1 + |x| ≤ K₁ * y := by rw [hK₁]; linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg β)
    have h3 : |α| * (1 + y) ≤ |α| * (2 * y) :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg α)
    rw [hK₃]; linarith
  have hT0 : 0 ≤ C₀ * budget z ^ ε₀ * (|α| * (1 + |y|) + |β| * (1 + |x|)) := by positivity
  have hT : C₀ * budget z ^ ε₀ * (|α| * (1 + |y|) + |β| * (1 + |x|)) ≤ auxConst * y * w := by
    calc C₀ * budget z ^ ε₀ * (|α| * (1 + |y|) + |β| * (1 + |x|)) ≤ C₀ * (K₁ * w) * (K₃ * y) := by
          gcongr
      _ = auxConst * y * w := by rw [hAuxConstNonneg2]; ring
  have hCoeffBound : ∀ n, |φ.coeff n| ≤ (auxConst * y * w) ^ n * V := fun n => by
    refine (ray_coeff_bound x y α β (C₀ * budget z ^ ε₀) (1 + |y|) (1 + |x|) V _
      (fun i j => ?_) n).trans ?_
    · rw [hx, hy, eval_iter_pderiv_cast, hV]; exact hCBound z hEstimate11 i j
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hT0 hT n) hV0
  have equalizer_le : |s| ≤ boundConst * y := by
    have h1 : |s| ≤ |x - a * y| + |b| := by rw [hs]; exact abs_sub _ _
    have h2 := mul_le_mul_of_nonneg_left hy1 (abs_nonneg b)
    have h3 := mul_nonneg (abs_nonneg δ) (by linarith : (0 : ℝ) ≤ y)
    have h4 := mul_nonneg (abs_nonneg b') (by linarith : (0 : ℝ) ≤ y)
    rw [hQuotientBound3]; linarith
  have hErrorAux : x - a * y - δ * y - b' = t := by rw [hDeltaDef, ht]; ring
  have coordinate_height_of_no_free_vars : |t| ≤ boundConst * y := by
    rw [← hErrorAux]
    have h1 : |x - a * y - δ * y - b'| ≤ |x - a * y| + |δ * y| + |b'| := by
      have := abs_sub (x - a * y - δ * y) b'
      have := abs_sub (x - a * y) (δ * y)
      linarith
    rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < y)] at h1
    have h2 := mul_le_mul_of_nonneg_left hy1 (abs_nonneg b')
    have h3 := mul_nonneg (abs_nonneg b) (by linarith : (0 : ℝ) ≤ y)
    rw [hQuotientBound3]; linarith
  have card_le_height_ker : |δ| / 4 * y ≤ |t| := by
    have h1 : |δ * y| ≤ |x - a * y| + |t| + |b'| := by
      have : δ * y = (x - a * y) - t - b' := by rw [← hErrorAux]; ring
      rw [this]
      have := abs_sub ((x - a * y) - t) b'
      have := abs_sub (x - a * y) t
      linarith
    rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < y)] at h1
    rw [div_le_iff₀ hDeltaNonneg] at hyb
    rw [hκ] at hxa
    linarith
  have hR1 : 1 ≤ boundConst * y := one_le_mul_of_one_le_of_one_le hOneLeKTwo hy1
  have hlead := translated_coeff_error_bound F k hkBound5 hsupp mk hDerived3 hStabSpec s t (boundConst *
      y) hR1 equalizer_le coordinate_height_of_no_free_vars
  rw [← hφ, ← hγ, ← hSAux5] at hlead
  have hScaledSBound2 : e₁ * |s| * y ^ k ≤ auxConst ^ (k - 1) * y ^ (k - 1) * w ^ (k - 1) * V +
      G * y ^ (k - 1) * (1 + |s|) := by
    have h1 : e₁ * |s| * y ^ k ≤ |k * γ * s * t ^ k| := by
      rw [abs_mul, abs_mul, abs_mul, abs_pow, Nat.abs_cast]
      calc e₁ * |s| * y ^ k = k * |γ| * |s| * (|δ| / 4 * y) ^ k := by rw [he₁, mul_pow]; ring
        _ ≤ k * |γ| * |s| * |t| ^ k := by gcongr
    have h2 : |k * γ * s * t ^ k| ≤ |φ.coeff (k - 1)| + SmoothHypersurfaces2 * (boundConst * y) ^ (k - 1) * (1 + |s|) := by
      have := abs_sub_abs_le_abs_sub (k * γ * s * t ^ k) (φ.coeff (k - 1))
      rw [abs_sub_comm] at this
      linarith
    calc e₁ * |s| * y ^ k ≤ (auxConst * y * w) ^ (k - 1) * V + SmoothHypersurfaces2 * (boundConst * y) ^ (k - 1) * (1 + |s|) := by
          linarith [hCoeffBound (k - 1)]
      _ = _ := by rw [hG, mul_pow, mul_pow, mul_pow]; ring
  have hStepAux16 := absorb_affine_offset_error k e₁ (auxConst ^ (k - 1)) G y w V s hErrNonneg1 (pow_nonneg hAuxConstNonneg3 _) hGNonneg
    hy1 hYAlgOfSize hw1 hV0 hScaledSBound2 hkBound5
  rw [← hScaleOne] at hStepAux16
  have hPhiEstimate2 := eval_first_variable_coeff_of_shift F s t i (2 * k) hD
  rw [← hφ] at hPhiEstimate2
  have hsum := shifted_binomial_sum_bound (2 * k) i (fun n => φ.coeff n) (auxConst * y * w) V s
    (mul_nonneg (mul_nonneg hAuxConstNonneg3 (by linarith)) (by linarith)) hCoeffBound
  rw [← hPhiEstimate2, ← hM] at hsum
  have htReal : R₀ ≤ |t| := by
    rw [div_le_iff₀ hDeltaNonneg] at hyR
    linarith
  have htLower : 1 ≤ |t| := hR₀.trans htReal
  have hdeg : i + 1 ≤ (firstVariableCoeff F i).natDegree := by omega
  have h3 : e₂ * y ^ (i + 1) ≤ e₀ * |t| ^ (firstVariableCoeff F i).natDegree := by
    calc e₂ * y ^ (i + 1) = e₀ * (|δ| / 4 * y) ^ (i + 1) := by rw [he₂, mul_pow]; ring
      _ ≤ e₀ * |t| ^ (i + 1) := by gcongr
      _ ≤ e₀ * |t| ^ (firstVariableCoeff F i).natDegree := by gcongr
  have hWeightLe := height_bound_of_shifted_coeff i k e₂ M auxConst scaleOne y w V s hETwo2 hMBound hAuxConstNonneg3
      hy1 hw1 hV0 hkBound5 hStepAux16
    (h3.trans ((hLow4 t htReal).trans hsum))
  rw [← hScaleTwo, ← hL, hw] at hWeightLe
  rw [hw] at hStepAux16
  have hyV := absorb_small_height_power k L ε₀ scaleTwo y V hEpsZeroMulLeHalf hScaleTwoNonneg hy1 hV0 hWeightLe
  have hSetMem :=
    offset_bound_of_height_bound k ε ε₀ scaleOne (scaleTwo ^ 2) y V s hε₀ hEpsZeroScaledLe hScaleOneNonneg
        (by positivity) hy1 hV0 hyV hStepAux16
  have hOneLePow5 : 0 ≤ (1 + V) ^ (4 * k + 2) := by positivity
  have hpow2 : 0 ≤ (1 + V) ^ (1 + ε) := by positivity
  exact ⟨hyV.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hOneLePow5),
    hSetMem.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hpow2)⟩

end ArithmeticCore.Deduction2.BinaryValues2
