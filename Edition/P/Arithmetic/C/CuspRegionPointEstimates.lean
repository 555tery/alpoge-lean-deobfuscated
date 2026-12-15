/- Reading edition
Derives coordinate bounds, lower bounds on polynomial values, fiber counts via second
derivatives, and cofactor bounds for integer points near u = a·v^{2/3} with controlled
derivatives.
-/

module
public import P.Arithmetic.P.PolynomialSlicesAndIntegerFiberCounts

@[expose] public section

noncomputable section
namespace ArithmeticCore.Deduction2.BinaryValues2.CuspRegionCount
open MvPolynomial
open scoped Polynomial

theorem budget_le_of_cusp_neighborhood {a κ : ℝ} (hκ : 0 < κ) (hKappaAtA : κ < a / 2) (z : ℤ × ℤ)
    (hz : |(z.1 : ℝ) - a * (z.2 : ℝ) ^ (2 / 3 : ℝ)| ≤ κ * (z.2 : ℝ) ^ (2 / 3 : ℝ))
    (hWitness : 1 ≤ (z.2 : ℝ)) :
    budget z ≤ (2 + a + κ) * z.2 := by
  have ha : 0 < a := by linarith
  have hl : (z.2 : ℝ) ^ (2 / 3 : ℝ) ≤ z.2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le hWitness (show (2 / 3 : ℝ) ≤ 1 by norm_num)
  have hLowerBound : 0 ≤ (z.2 : ℝ) ^ (2 / 3 : ℝ) := by positivity
  have h1 := abs_sub_abs_le_abs_sub (z.1 : ℝ) (a * (z.2 : ℝ) ^ (2 / 3 : ℝ))
  rw [abs_of_nonneg (by positivity : 0 ≤ a * (z.2 : ℝ) ^ (2 / 3 : ℝ))] at h1
  unfold budget; rw [abs_of_pos (by linarith : (0 : ℝ) < z.2)]; nlinarith

theorem cusp_region_coordinate_bounds {a κ Y u v : ℝ} (hκ : 0 < κ) (hKappaAtA : κ < a / 2) (hY : 1 ≤ Y)
    (h : |u - a * v ^ (2 / 3 : ℝ)| ≤ κ * v ^ (2 / 3 : ℝ)) (hv1 : Y ^ (3 / 2 : ℝ) ≤ v)
    (hVSpec3 : v ≤ 2 * Y ^ (3 / 2 : ℝ)) : a / 2 * Y ≤ u ∧ u ≤ 2 * (a + κ) * Y := by
  have hYNonneg : 0 ≤ Y := by linarith
  have hp : (Y ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) = Y := by rw [← Real.rpow_mul hYNonneg]; norm_num
  have hB0 : 0 ≤ Y ^ (3 / 2 : ℝ) := by positivity
  have p1 : Y ≤ v ^ (2 / 3 : ℝ) := hp ▸ Real.rpow_le_rpow hB0 hv1 (by norm_num)
  have p2 : v ^ (2 / 3 : ℝ) ≤ 2 * Y := by
    calc v ^ (2 / 3 : ℝ) ≤ (2 * Y ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) :=
          Real.rpow_le_rpow (hB0.trans hv1) hVSpec3 (by norm_num)
      _ = (2 : ℝ) ^ (2 / 3 : ℝ) * Y := by rw [Real.mul_rpow (by norm_num) hB0, hp]
      _ ≤ 2 * Y := by
          gcongr
          simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
            (by norm_num : (2 / 3 : ℝ) ≤ 1)
  have hA := abs_sub_le_iff.1 h
  have m1 := mul_le_mul_of_nonneg_left p1 (by linarith : 0 ≤ a - κ)
  have rho_inv_mul_rho := mul_le_mul_of_nonneg_left p2 (by linarith : 0 ≤ a + κ)
  have hBound2_2 := mul_nonneg (by linarith : 0 ≤ a / 2 - κ) hYNonneg
  constructor <;> nlinarith

theorem val_lower_bound_in_cusp_region {f H : BinaryPolynomial2} {C0 a κ c1 e1 : ℝ} (hκ : 0 < κ) (hKappaAtA : κ < a / 2) (hc1 : 1 ≤ c1)
    (hCBound : ∀ z, val H z ≠ 0 → ∀ i j : ℕ, |(val ((pderiv 0)^[i] ((pderiv 1)^[j] f)) z : ℝ)| ≤
      (C0 * budget z ^ (1 / 60 : ℝ)) ^ (i + j) * (1 + |(z.2 : ℝ)|) ^ i * (1 + |(z.1 : ℝ)|) ^ j *
        |(val f z : ℝ)|)
    (hT : ∀ u v : ℝ, |u - a * v ^ (2 / 3 : ℝ)| ≤ κ * v ^ (2 / 3 : ℝ) → c1 < v →
      e1 * v ^ (8 / 3 : ℝ) ≤ |aeval ![u, v] ((pderiv 0)^[2] f)|)
    (z : ℤ × ℤ) (hz : |(z.1 : ℝ) - a * (z.2 : ℝ) ^ (2 / 3 : ℝ)| ≤ κ * (z.2 : ℝ) ^ (2 / 3 : ℝ))
    (hInput5 : c1 < z.2) (hH : val H z ≠ 0) :
    e1 * (z.2 : ℝ) ^ (19 / 30 : ℝ) ≤ 4 * C0 ^ 2 * (2 + a + κ) ^ (1 / 30 : ℝ) * |(val f z : ℝ)| := by
  have hv1 : (1 : ℝ) < z.2 := by linarith
  have hNz2 : (0 : ℝ) < z.2 := by linarith
  have hC : |aeval ![(z.1 : ℝ), (z.2 : ℝ)] ((pderiv 0)^[2] f)| ≤
      (C0 * budget z ^ (1 / 60 : ℝ)) ^ 2 * (1 + |(z.2 : ℝ)|) ^ 2 * |(val f z : ℝ)| := by
    have := hCBound z hH 2 0
    rw [cast_val_eq_aeval ((pderiv 0)^[2] ((pderiv 1)^[0] f))] at this
    simpa using this
  have ha : 0 < a := by linarith
  have hBudgetNonneg4 : 0 ≤ budget z := by unfold budget; positivity
  have hAtomCount2 := budget_le_of_cusp_neighborhood hκ hKappaAtA z hz hv1.le
  have hPowBound8 : (C0 * budget z ^ (1 / 60 : ℝ)) ^ 2 = C0 ^ 2 * budget z ^ (1 / 30 : ℝ) := by
    rw [mul_pow, ← Real.rpow_natCast (budget z ^ _), ← Real.rpow_mul hBudgetNonneg4]; norm_num
  have hsz' : budget z ^ (1 / 30 : ℝ) ≤ (2 + a + κ) ^ (1 / 30 : ℝ) * (z.2 : ℝ) ^ (1 / 30 : ℝ) := by
    rw [← Real.mul_rpow (by positivity) hNz2.le]
    exact Real.rpow_le_rpow hBudgetNonneg4 hAtomCount2 (by norm_num)
  have hsplit : (z.2 : ℝ) ^ (8 / 3 : ℝ) =
      (z.2 : ℝ) ^ (19 / 30 : ℝ) * ((z.2 : ℝ) ^ (1 / 30 : ℝ) * (z.2 : ℝ) ^ (2 : ℕ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hNz2, ← Real.rpow_add hNz2]; norm_num
  have hMulInv7 : (1 + |(z.2 : ℝ)|) ^ 2 ≤ 4 * (z.2 : ℝ) ^ 2 := by rw [abs_of_pos hNz2]; nlinarith
  have key : e1 * (z.2 : ℝ) ^ (19 / 30 : ℝ) * ((z.2 : ℝ) ^ (1 / 30 : ℝ) * (z.2 : ℝ) ^ (2 : ℕ)) ≤
      (4 * C0 ^ 2 * (2 + a + κ) ^ (1 / 30 : ℝ) * |(val f z : ℝ)|) *
        ((z.2 : ℝ) ^ (1 / 30 : ℝ) * (z.2 : ℝ) ^ (2 : ℕ)) := by
    calc _ = e1 * (z.2 : ℝ) ^ (8 / 3 : ℝ) := by rw [hsplit]; ring
      _ ≤ _ := hT _ _ hz hInput5
      _ ≤ _ := hC
      _ = C0 ^ 2 * budget z ^ (1 / 30 : ℝ) * (1 + |(z.2 : ℝ)|) ^ 2 * |(val f z : ℝ)| := by rw [hPowBound8]
      _ ≤ C0 ^ 2 * ((2 + a + κ) ^ (1 / 30 : ℝ) * (z.2 : ℝ) ^ (1 / 30 : ℝ)) * (4 * (z.2 : ℝ) ^ 2) *
          |(val f z : ℝ)| := by gcongr
      _ = _ := by ring
  exact le_of_mul_le_mul_right key (by positivity)

theorem fiber_card_le_of_second_derivative {f : BinaryPolynomial2} {hTwoLeC a κ c1 e1 N B : ℝ} (hκ : 0 < κ)
    (hKappaAtA : κ < a / 2) (he1 : 0 < e1)
    (hB : 1 ≤ B) (hN : 0 ≤ N)
    (hCTwoLe : ∀ (g : ℝ[X]) (a b L N : ℝ) (T : Finset ℤ), 0 < L → 0 ≤ N →
      (∀ t ∈ Set.Icc a b, L ≤ |(Polynomial.derivative^[2] g).eval t|) →
      (∀ n ∈ T, (n : ℝ) ∈ Set.Icc a b ∧ |g.eval (n : ℝ)| ≤ N) →
      (T.card : ℝ) ≤ hTwoLeC * (1 + (N / L) ^ (1 / 2 : ℝ)))
    (hUpperBound : ∀ u v : ℝ, |u - a * v ^ (2 / 3 : ℝ)| ≤ κ * v ^ (2 / 3 : ℝ) → c1 < v →
      e1 * v ^ (2 : ℝ) ≤ |aeval ![u, v] ((pderiv 1)^[2] f)|)
    (T : Finset (ℤ × ℤ))
    (hT : ∀ z ∈ T, |(z.1 : ℝ) - a * (z.2 : ℝ) ^ (2 / 3 : ℝ)| ≤ κ * (z.2 : ℝ) ^ (2 / 3 : ℝ) ∧
      c1 < z.2 ∧ |(val f z : ℝ)| ≤ N ∧ B ≤ z.2) (u₀ : ℤ) :
    ((T.filter (fun z => z.1 = u₀)).card : ℝ) ≤ hTwoLeC * (1 + (N / (e1 * B ^ 2)) ^ (1 / 2 : ℝ)) := by
  classical
  set F := T.filter (fun z => z.1 = u₀)
  set V := F.image Prod.snd
  have hcard : F.card = V.card := (Finset.card_image_of_injOn fun x hx y hy h =>
    Prod.ext ((Finset.mem_filter.1 hx).2.trans (Finset.mem_filter.1 hy).2.symm) h).symm
  have hV : ∀ n ∈ V, (u₀, n) ∈ T := by
    intro n hn
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hn
    have h := Finset.mem_filter.1 hz
    have hz' : z = (u₀, z.2) := Prod.ext h.2 rfl
    exact hz' ▸ h.1
  have hL : 0 < e1 * B ^ 2 := by positivity
  rw [hcard]
  rcases V.eq_empty_or_nonempty with hImage10 | hVNontrivial
  · have h0 := hCTwoLe (slice f u₀) 1 0 (e1 * B ^ 2) N ∅ hL hN
      (fun t ht => absurd (ht.1.trans ht.2) (by norm_num)) (by simp)
    rw [hImage10]; simpa using h0
  · have hlo := hT _ (hV _ (V.min'_mem hVNontrivial))
    have hhi := hT _ (hV _ (V.max'_mem hVNontrivial))
    simp only at hlo hhi
    apply hCTwoLe (slice f u₀) (V.min' hVNontrivial) (V.max' hVNontrivial) (e1 * B ^ 2) N V hL hN
    · intro t ht
      rw [iterate_derivative_slice, eval_slice]
      have hLoNonneg : (0 : ℝ) ≤ (V.min' hVNontrivial : ℤ) := by linarith [hlo.2.2.2]
      have hPos12 : (0 : ℝ) ≤ t := hLoNonneg.trans ht.1
      have hp1 : ((V.min' hVNontrivial : ℤ) : ℝ) ^ (2 / 3 : ℝ) ≤ t ^ (2 / 3 : ℝ) :=
        Real.rpow_le_rpow hLoNonneg ht.1 (by norm_num)
      have hp2 : t ^ (2 / 3 : ℝ) ≤ ((V.max' hVNontrivial : ℤ) : ℝ) ^ (2 / 3 : ℝ) :=
        Real.rpow_le_rpow hPos12 ht.2 (by norm_num)
      have hA := abs_sub_le_iff.1 hlo.1
      have hB' := abs_sub_le_iff.1 hhi.1
      have hKappaPos : 0 ≤ a - κ := by linarith
      have hUApprox : |(u₀ : ℝ) - a * t ^ (2 / 3 : ℝ)| ≤ κ * t ^ (2 / 3 : ℝ) := by
        have m1 := mul_le_mul_of_nonneg_left hp1 (by linarith : (0 : ℝ) ≤ a + κ)
        have rho_inv_mul_rho := mul_le_mul_of_nonneg_left hp2 hKappaPos
        rw [abs_sub_le_iff]; constructor <;> linarith [hA.1, hB'.2]
      have hBt : B ≤ t := hlo.2.2.2.trans ht.1
      calc e1 * B ^ 2 ≤ e1 * t ^ (2 : ℝ) := by
            rw [Real.rpow_two]; gcongr
        _ ≤ _ := hUpperBound _ _ hUApprox (hlo.2.1.trans_le ht.1)
    · intro n hn
      refine ⟨⟨Int.cast_le.2 (V.min'_le n hn), Int.cast_le.2 (V.le_max' n hn)⟩, ?_⟩
      rw [eval_slice]
      have := (hT _ (hV n hn)).2.2.1
      rwa [cast_val_eq_aeval] at this

theorem scaled_abs_val_le_of_partial_y {f H G : BinaryPolynomial2} {cs : ℚ} {C0 : ℝ} (hfv : pderiv 1 f = C cs * G)
    (hCBound : ∀ z, val H z ≠ 0 → ∀ i j : ℕ, |(val ((pderiv 0)^[i] ((pderiv 1)^[j] f)) z : ℝ)| ≤
      (C0 * budget z ^ (1 / 60 : ℝ)) ^ (i + j) * (1 + |(z.2 : ℝ)|) ^ i * (1 + |(z.1 : ℝ)|) ^ j *
        |(val f z : ℝ)|)
    (z : ℤ × ℤ) (hH : val H z ≠ 0) :
    |(cs : ℝ)| * |(val G z : ℝ)| ≤
      C0 * budget z ^ (1 / 60 : ℝ) * (1 + |(z.1 : ℝ)|) * |(val f z : ℝ)| := by
  have h := hCBound z hH 0 1
  simp only [Function.iterate_zero, id, Function.iterate_one, zero_add, pow_zero, pow_one,
    mul_one] at h
  rw [hfv] at h
  have e : (val (C cs * G) z : ℝ) = cs * val G z := by simp [val, ev]
  rwa [e, abs_mul] at h

theorem cofactor_val_le_rpow {f H G : BinaryPolynomial2} {cs : ℚ} {C0 a κ N Y : ℝ} (hcs : cs ≠ 0) (hCNonneg : 1 ≤ C0) (hκ : 0 < κ)
    (hKappaAtA : κ < a / 2) (hY : 1 ≤ Y) (hfv : pderiv 1 f = C cs * G)
    (hCBound : ∀ z, val H z ≠ 0 → ∀ i j : ℕ, |(val ((pderiv 0)^[i] ((pderiv 1)^[j] f)) z : ℝ)| ≤
      (C0 * budget z ^ (1 / 60 : ℝ)) ^ (i + j) * (1 + |(z.2 : ℝ)|) ^ i * (1 + |(z.1 : ℝ)|) ^ j *
        |(val f z : ℝ)|)
    (z : ℤ × ℤ) (hz : |(z.1 : ℝ) - a * (z.2 : ℝ) ^ (2 / 3 : ℝ)| ≤ κ * (z.2 : ℝ) ^ (2 / 3 : ℝ))
    (hH : val H z ≠ 0) (hfz : |(val f z : ℝ)| ≤ N) (hv1 : Y ^ (3 / 2 : ℝ) ≤ z.2)
    (hVSpec3 : (z.2 : ℝ) ≤ 2 * Y ^ (3 / 2 : ℝ)) (hNY : N ≤ Y ^ (11 / 10 : ℝ))
    (hPowLe : (C0 * (2 * (2 + a + κ)) ^ (1 / 60 : ℝ) * (1 + 2 * (a + κ)) / |(cs : ℝ)|) ^ 8 ≤ Y) :
    |(val G z : ℝ)| ≤ Y ^ (9 / 4 : ℝ) := by
  set GenericFilterBasicFacts := C0 * (2 * (2 + a + κ)) ^ (1 / 60 : ℝ) * (1 + 2 * (a + κ)) / |(cs : ℝ)| with hKG
  have ha : 0 < a := by linarith
  have hYNonneg : 0 < Y := by linarith
  have hcs' : 0 < |(cs : ℝ)| := abs_pos.2 (by exact_mod_cast hcs)
  have hFactorNonneg8 : 0 ≤ GenericFilterBasicFacts := by positivity
  have hLeYEighth : GenericFilterBasicFacts ≤ Y ^ (1 / 8 : ℝ) := by
    calc GenericFilterBasicFacts = (GenericFilterBasicFacts ^ 8) ^ (1 / 8 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hFactorNonneg8]; norm_num
      _ ≤ Y ^ (1 / 8 : ℝ) := Real.rpow_le_rpow (by positivity) hPowLe (by norm_num)
  have hB1 : 1 ≤ Y ^ (3 / 2 : ℝ) := Real.one_le_rpow hY (by norm_num)
  have hAtomCount2 := budget_le_of_cusp_neighborhood hκ hKappaAtA z hz (by linarith)
  have hBudgetNonneg4 : 0 ≤ budget z := by unfold budget; positivity
  have hu := cusp_region_coordinate_bounds hκ hKappaAtA hY hz hv1 hVSpec3
  have hPowerAux7 : budget z ^ (1 / 60 : ℝ) ≤ (2 * (2 + a + κ)) ^ (1 / 60 : ℝ) * Y ^ (1 / 40 : ℝ) := by
    calc budget z ^ (1 / 60 : ℝ) ≤ (2 * (2 + a + κ) * Y ^ (3 / 2 : ℝ)) ^ (1 / 60 : ℝ) :=
          Real.rpow_le_rpow hBudgetNonneg4 (by nlinarith) (by norm_num)
      _ = _ := by
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hYNonneg.le]; norm_num
  have hExpLog3 : 1 + |(z.1 : ℝ)| ≤ (1 + 2 * (a + κ)) * Y := by
    rw [abs_of_pos (by nlinarith)]; nlinarith
  have hAbsCsMul : |(cs : ℝ)| * GenericFilterBasicFacts = C0 * (2 * (2 + a + κ)) ^ (1 / 60 : ℝ) * (1 + 2 * (a + κ)) := by
    rw [hKG]; field_simp
  have hExp : Y ^ (1 / 8 : ℝ) * (Y ^ (1 / 40 : ℝ) * Y * Y ^ (11 / 10 : ℝ)) = Y ^ (9 / 4 : ℝ) := by
    rw [show (9 / 4 : ℝ) = 1 / 8 + (1 / 40 + 1 + 11 / 10) by norm_num, Real.rpow_add hYNonneg,
      Real.rpow_add hYNonneg, Real.rpow_add hYNonneg, Real.rpow_one]
  have key : |(cs : ℝ)| * |(val G z : ℝ)| ≤ |(cs : ℝ)| * Y ^ (9 / 4 : ℝ) := by
    calc |(cs : ℝ)| * |(val G z : ℝ)|
        ≤ C0 * budget z ^ (1 / 60 : ℝ) * (1 + |(z.1 : ℝ)|) * |(val f z : ℝ)| :=
          scaled_abs_val_le_of_partial_y hfv hCBound z hH
      _ ≤ C0 * ((2 * (2 + a + κ)) ^ (1 / 60 : ℝ) * Y ^ (1 / 40 : ℝ)) * ((1 + 2 * (a + κ)) * Y) *
          Y ^ (11 / 10 : ℝ) := by gcongr; exact hfz.trans hNY
      _ = (|(cs : ℝ)| * GenericFilterBasicFacts) * (Y ^ (1 / 40 : ℝ) * Y * Y ^ (11 / 10 : ℝ)) := by rw [hAbsCsMul]; ring
      _ ≤ |(cs : ℝ)| * Y ^ (1 / 8 : ℝ) * (Y ^ (1 / 40 : ℝ) * Y * Y ^ (11 / 10 : ℝ)) := by gcongr
      _ = |(cs : ℝ)| * Y ^ (9 / 4 : ℝ) := by rw [mul_assoc, hExp]
  exact le_of_mul_le_mul_left key hcs'

theorem card_first_coords_le_of_triple_rule (T : Finset (ℤ × ℤ)) (P Q : ℤ × ℤ → Prop) (M W : ℝ) (hW : 0 < W)
    (hM : 0 ≤ M) (hU : ∀ z ∈ T, 0 ≤ (z.1 : ℝ) ∧ (z.1 : ℝ) ≤ M) (hPQ : ∀ z ∈ T, P z ∧ ¬ Q z)
    (h3 : ∀ z : Fin 3 → ℤ × ℤ, (Function.Injective fun i => (z i).1) →
      (∀ i j, ((z i).1 : ℝ) - (z j).1 ≤ W) → (∀ i, P (z i)) → ∃ i, Q (z i)) :
    ((T.image Prod.fst).card : ℝ) ≤ 2 * (M / W + 1) := by
  classical
  apply card_le_of_no_close_triple _ M W hW hM
  · intro u hu
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hu
    exact hU z hz
  · intro x hx y hy w hw hxy hxw hyw h1 h2 h4
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hw
    have a1 := abs_sub_lt_iff.1 h1
    have a2 := abs_sub_lt_iff.1 h2
    have hMulLeftLe := abs_sub_lt_iff.1 h4
    obtain ⟨i, hi⟩ := h3 ![p, q, s]
      (by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all)
      (by intro i j; fin_cases i <;> fin_cases j <;> simp <;> linarith)
      (by intro i; fin_cases i <;> simp [(hPQ p hp).1, (hPQ q hq).1, (hPQ s hs).1])
    fin_cases i
    · exact (hPQ p hp).2 (by simpa using hi)
    · exact (hPQ q hq).2 (by simpa using hi)
    · exact (hPQ s hs).2 (by simpa using hi)

end ArithmeticCore.Deduction2.BinaryValues2.CuspRegionCount
