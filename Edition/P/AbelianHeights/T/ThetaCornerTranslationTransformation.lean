/- Reading edition
Computes how theta constants and their derivatives change under τ ↦ τ + k·E00, via a
permutation of characteristics and an explicit root-of-unity factor, and realizes this
translation by a level group element.
-/

module
public import P.AbelianHeights.T.ThetaChartAlgebraAndReductionActions
public import P.AbelianHeights.R.ReducedChartPartialInversion
public import P.AbelianHeights.D.DerivedThetaCharacteristicShifts

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex

variable {g : ℕ}

private def intModFin3 {N : ℕ} (hN : 0 < N) (x : ℤ) : Fin N :=
  ⟨(x % N).toNat, by
    have h1 := Int.emod_nonneg x (by omega : (N : ℤ) ≠ 0)
    have h2 := Int.emod_lt_of_pos x (by omega : (0 : ℤ) < N)
    generalize x % (N : ℤ) = r at h1 h2 ⊢
    omega⟩

private lemma int_mod_fin_coe {N : ℕ} (hN : 0 < N) (x : ℤ) :
    ((intModFin3 hN x : ℕ) : ℤ) = x % N :=
  Int.toNat_of_nonneg (Int.emod_nonneg x (by omega))

private lemma int_mod_fin_coe_add {N : ℕ} (hN : 0 < N) (x t : ℤ) :
    intModFin3 hN (((intModFin3 hN x : ℕ) : ℤ) + t) = intModFin3 hN (x + t) := by
  refine Fin.ext (Nat.cast_injective (R := ℤ) ?_)
  rw [int_mod_fin_coe, int_mod_fin_coe, int_mod_fin_coe, Int.emod_add_emod]

private lemma int_mod_fin_coe_sub {N : ℕ} (hN : 0 < N) (x t : ℤ) :
    intModFin3 hN (((intModFin3 hN x : ℕ) : ℤ) - t) = intModFin3 hN (x - t) := by
  rw [sub_eq_add_neg, int_mod_fin_coe_add, ← sub_eq_add_neg]

private lemma int_mod_fin_nat_cast {N : ℕ} (hN : 0 < N) (x : Fin N) :
    intModFin3 hN ((x : ℕ) : ℤ) = x := by
  refine Fin.ext (Nat.cast_injective (R := ℤ) ?_)
  rw [int_mod_fin_coe]
  exact Int.emod_eq_of_lt (by positivity) (by exact_mod_cast x.isLt)

private def shiftFirstCharPerm {N : ℕ} (hN : 0 < N) (σ : Fin N → ℤ) : Equiv.Perm (ThetaCharacteristic (g + 1) N) where
  toFun c := (c.1, Function.update c.2 0 (intModFin3 hN (((c.2 0 : ℕ) : ℤ) - σ (c.1 0))))
  invFun c := (c.1, Function.update c.2 0 (intModFin3 hN (((c.2 0 : ℕ) : ℤ) + σ (c.1 0))))
  left_inv c := by
    simp only [Function.update_self, Function.update_idem]
    rw [int_mod_fin_coe_add, sub_add_cancel, int_mod_fin_nat_cast, Function.update_eq_self]
  right_inv c := by
    simp only [Function.update_self, Function.update_idem]
    rw [int_mod_fin_coe_sub, add_sub_cancel_right, int_mod_fin_nat_cast, Function.update_eq_self]

private lemma shift_first_char_perm_fst {N : ℕ} (hN : 0 < N) (σ : Fin N → ℤ) (c : ThetaCharacteristic (g + 1) N) :
    (shiftFirstCharPerm hN σ c).1 = c.1 := rfl

private lemma shift_first_char_perm_snd {N : ℕ} (hN : 0 < N) (σ : Fin N → ℤ) (c : ThetaCharacteristic (g + 1) N) :
    (shiftFirstCharPerm hN σ c).2 =
      Function.update c.2 0 (intModFin3 hN (((c.2 0 : ℕ) : ℤ) - σ (c.1 0))) := rfl

private lemma dot_single_corner_mulVec (v : Fin (g + 1) → ℂ) (c : ℂ) :
    v ⬝ᵥ (Matrix.single 0 0 c *ᵥ v) = c * v 0 ^ 2 := by
  simp [dotProduct, mulVec, Matrix.single_apply, ite_and, Finset.sum_ite_eq]
  ring

private lemma theta_term_translate_corner (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) (z : Fin (g + 1) → ℂ) (k : ℤ)
    (α : Fin (g + 1) → ℝ) (n : Fin (g + 1) → ℤ) :
    thetaExpTerm (τ + Matrix.single 0 0 (k : ℂ)) z (fun j => n j + α j) =
      exp (-(Real.pi * I * k * α 0 * (1 + α 0))) *
        thetaExpTerm τ (fun j => z j + (Pi.single 0 ((k : ℂ) / 2 + k * α 0) : Fin (g + 1) → ℂ) j) (fun j => n j + α j) := by
  obtain ⟨t, ht⟩ := Int.even_mul_pred_self (n 0)
  have ht' : ((n 0 : ℤ) : ℂ) * ((n 0 : ℂ) - 1) = t + t := by exact_mod_cast ht
  unfold thetaExpTerm
  rw [← Complex.exp_add, add_mulVec, dotProduct_add, dot_single_corner_mulVec]
  have hz : (fun j => (((n j : ℝ) + α j : ℝ) : ℂ)) ⬝ᵥ (fun j => z j + (Pi.single 0 ((k : ℂ) / 2 + k * α 0) : Fin (g + 1) → ℂ) j) =
      (fun j => (((n j : ℝ) + α j : ℝ) : ℂ)) ⬝ᵥ z + ((n 0 : ℂ) + α 0) * ((k : ℂ) / 2 + k * α 0) := by
    have h : (fun j => z j + (Pi.single 0 ((k : ℂ) / 2 + k * α 0) : Fin (g + 1) → ℂ) j) = z + (Pi.single 0 ((k : ℂ) / 2 + k * α 0) : Fin (g + 1) → ℂ) :=
      rfl
    rw [h, dotProduct_add, dotProduct_single]
    push_cast
    rfl
  rw [hz]
  have key : Real.pi * I * ((fun j => (((n j : ℝ) + α j : ℝ) : ℂ)) ⬝ᵥ τ *ᵥ fun j => (((n j : ℝ) + α j : ℝ) : ℂ)) +
      Real.pi * I * ((k : ℂ) * (((n 0 : ℝ) + α 0 : ℝ) : ℂ) ^ 2) +
      2 * Real.pi * I * ((fun j => (((n j : ℝ) + α j : ℝ) : ℂ)) ⬝ᵥ z) =
      (-(Real.pi * I * k * α 0 * (1 + α 0)) +
        (Real.pi * I * ((fun j => (((n j : ℝ) + α j : ℝ) : ℂ)) ⬝ᵥ τ *ᵥ fun j => (((n j : ℝ) + α j : ℝ) : ℂ)) +
          2 * Real.pi * I * ((fun j => (((n j : ℝ) + α j : ℝ) : ℂ)) ⬝ᵥ z +
            ((n 0 : ℂ) + α 0) * ((k : ℂ) / 2 + k * α 0)))) + ((k * t : ℤ) : ℂ) * (2 * Real.pi * I) := by
    push_cast
    linear_combination (Real.pi * I * k) * ht'
  rw [mul_add, key, Complex.exp_add _ (((k * t : ℤ) : ℂ) * _), Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma theta_derivative_translate_corner (s : Multiset (Fin (g + 1))) (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ)
    (k : ℤ) (α : Fin (g + 1) → ℝ) (z : Fin (g + 1) → ℂ) :
    weightedShiftedThetaSum s (τ + Matrix.single 0 0 (k : ℂ)) α z =
      exp (-(Real.pi * I * k * α 0 * (1 + α 0))) *
        weightedShiftedThetaSum s τ α (fun j => z j + (Pi.single 0 ((k : ℂ) / 2 + k * α 0) : Fin (g + 1) → ℂ) j) := by
  unfold weightedShiftedThetaSum
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [theta_term_translate_corner]
  ring

private lemma discriminant_root_pow_eq_exp {M : ℕ} (hM : 0 < M) (E : ℤ) :
    thetaRootOfUnity M ^ (E % (8 * M ^ 2 : ℕ)).toNat = exp (2 * Real.pi * I / (8 * M ^ 2) * E) := by
  have hD : ((8 * M ^ 2 : ℕ) : ℤ) ≠ 0 := by positivity
  have hk : (((E % (8 * M ^ 2 : ℕ)).toNat : ℕ) : ℤ) = E % (8 * M ^ 2 : ℕ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hD)
  have hMNe6 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  generalize hn : (E % (8 * M ^ 2 : ℕ)).toNat = n at hk ⊢
  have hE : (E : ℂ) = (n : ℂ) + ((8 * M ^ 2 : ℕ) : ℂ) * ((E / (8 * M ^ 2 : ℕ) : ℤ) : ℂ) := by
    have h := Int.emod_add_mul_ediv E (8 * M ^ 2 : ℕ)
    rw [← hk] at h
    exact_mod_cast h.symm
  rw [thetaRootOfUnity, ← Complex.exp_nat_mul, hE]
  have h : 2 * (Real.pi : ℂ) * I / (8 * M ^ 2) * ((n : ℂ) + ((8 * M ^ 2 : ℕ) : ℂ) * ((E / (8 * M ^ 2 : ℕ) : ℤ) : ℂ)) =
      n * (2 * Real.pi * I / (8 * M ^ 2)) + ((E / (8 * M ^ 2 : ℕ) : ℤ) : ℂ) * (2 * Real.pi * I) := by
    push_cast
    field_simp
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private def cornerTranslationExponent (M h : ℕ) (k : ℤ) (c : ThetaCharacteristic (g + 1) M) : ℕ :=
  ((4 * k * ((c.1 0 : ℕ) : ℤ) * (M + ((c.1 0 : ℕ) : ℤ)) +
    8 * M * ((c.1 0 : ℕ) : ℤ) * ((((c.2 0 : ℕ) : ℤ) - (k * ((c.1 0 : ℕ) : ℤ) + k * h)) / M)) %
      (8 * M ^ 2 : ℕ)).toNat

private lemma theta_constant_corner_translation {M h : ℕ} (hM : 0 < M) (hh : M = 2 * h) (k : ℤ)
    (s : Multiset (Fin (g + 1))) (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) (c : ThetaCharacteristic (g + 1) M) :
    weightedThetaSeries2 s M τ 0 c = thetaRootOfUnity M ^ cornerTranslationExponent M h k c *
      weightedThetaSeries2 s M (τ + Matrix.single 0 0 (k : ℂ)) 0
        (shiftFirstCharPerm hM (fun a => k * ((a : ℕ) : ℤ) + k * (h : ℤ)) c) := by
  set a₀ : ℤ := ((c.1 0 : ℕ) : ℤ) with ha₀
  set b₀ : ℤ := ((c.2 0 : ℕ) : ℤ) with hb₀
  set q₀ : ℤ := (b₀ - (k * a₀ + k * h)) / M with hq₀
  have hMNe6 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hMEqTwoH : (M : ℂ) = 2 * h := by exact_mod_cast hh
  have hHNeZero : (h : ℂ) ≠ 0 := by
    have : h ≠ 0 := by omega
    exact_mod_cast this
  have hCastA : ((c.1 0 : ℕ) : ℂ) = (a₀ : ℂ) := by simp [ha₀]
  have hCastB : ((c.2 0 : ℕ) : ℂ) = (b₀ : ℂ) := by simp [hb₀]
  have hr : ((intModFin3 hM (b₀ - (k * a₀ + k * h)) : ℕ) : ℂ) = b₀ - (k * a₀ + k * h) - M * q₀ := by
    have h1 := int_mod_fin_coe hM (b₀ - (k * a₀ + k * h))
    have h2 := Int.emod_add_mul_ediv (b₀ - (k * a₀ + k * h)) M
    have h3 : ((intModFin3 hM (b₀ - (k * a₀ + k * h)) : ℕ) : ℤ) = b₀ - (k * a₀ + k * h) - M * q₀ := by
      rw [h1, hq₀]
      linarith
    exact_mod_cast h3
  have hz : (fun j => ((0 : Fin (g + 1) → ℂ) j +
      (((shiftFirstCharPerm hM (fun a => k * ((a : ℕ) : ℤ) + k * (h : ℤ)) c).2 j : ℕ) : ℂ) / M) +
        (Pi.single 0 ((k : ℂ) / 2 + k * ((((c.1 0 : ℕ) : ℝ) / M : ℝ) : ℂ)) : Fin (g + 1) → ℂ) j) =
      fun j => ((0 : Fin (g + 1) → ℂ) j + ((c.2 j : ℕ) : ℂ) / M) + ((Pi.single 0 (-q₀) : Fin (g + 1) → ℤ) j : ℂ) := by
    funext j
    by_cases hj : j = 0
    · subst hj
      rw [shift_first_char_perm_snd, Function.update_self, hr]
      simp only [Pi.zero_apply, Pi.single_eq_same, zero_add]
      push_cast
      simp only [hCastA, hCastB]
      rw [hMEqTwoH]
      field_simp
      ring
    · rw [shift_first_char_perm_snd, Function.update_of_ne hj]
      simp [Pi.single_eq_of_ne hj]
  have hShifted : weightedThetaSeries2 s M (τ + Matrix.single 0 0 (k : ℂ)) 0
      (shiftFirstCharPerm hM (fun a => k * ((a : ℕ) : ℤ) + k * (h : ℤ)) c) =
      exp (-(Real.pi * I * k * ((((c.1 0 : ℕ) : ℝ) / M : ℝ) : ℂ) * (1 + ((((c.1 0 : ℕ) : ℝ) / M : ℝ) : ℂ)))) *
        (exp (2 * Real.pi * I * ∑ j, ((((c.1 j : ℕ) : ℝ) / M : ℝ) : ℂ) * ((Pi.single 0 (-q₀) : Fin (g + 1) → ℤ) j : ℂ)) *
          weightedThetaSeries2 s M τ 0 c) := by
    rw [weightedThetaSeries2, shift_first_char_perm_fst, theta_derivative_translate_corner, hz, derivedTheta_arg_add_int]
    rfl
  rw [hShifted, cornerTranslationExponent, discriminant_root_pow_eq_exp hM, ← mul_assoc, ← mul_assoc, ← Complex.exp_add,
    ← Complex.exp_add]
  convert (one_mul (weightedThetaSeries2 s M τ 0 c)).symm using 2
  convert Complex.exp_zero using 2
  rw [Finset.sum_eq_single (0 : Fin (g + 1)) (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp)]
  simp only [Pi.single_eq_same]
  push_cast
  simp only [hCastA]
  field_simp
  ring

private lemma evaluation_matrix_add_single (x : ExtendedSymmetricIndex g → ℂ) (t : ℂ) (p : SymmetricIndex g) :
    symmetricMatrixOfCoordinates (x + Pi.single (some p) t) = symmetricMatrixOfCoordinates x + t • symmetricDirection p := by
  simp only [symmetricMatrixOfCoordinates, symmetricMatrixOfCoords, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single p]
  · simp
  · intro q _ hq
    simp [hq]
  · simp

private def cornerIndex : SymmetricIndex (g + 1) := ⟨(0, 0), le_rfl⟩

private lemma half_smul_corner_direction (k : ℤ) :
    ((k : ℂ) / 2) • symmetricDirection (cornerIndex (g := g)) = Matrix.single 0 0 (k : ℂ) := by
  ext i j
  simp only [symmetricDirection, cornerIndex, Matrix.smul_apply, Matrix.add_apply, Matrix.single_apply,
    smul_eq_mul]
  split_ifs <;> ring

private lemma siegel_add_integer_corner {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (hτ : sourceSiegel τ) (k : ℤ) :
    sourceSiegel (τ + Matrix.single 0 0 (k : ℂ)) := by
  refine ⟨?_, ?_⟩
  · refine Matrix.IsSymm.ext fun i j => ?_
    rw [Matrix.add_apply, Matrix.add_apply, hτ.1.apply i j, Matrix.single_apply, Matrix.single_apply]
    exact congrArg _ (if_congr and_comm rfl rfl)
  · have h : (τ + Matrix.single 0 0 (k : ℂ)).map Complex.im = τ.map Complex.im := by
      ext i j
      simp only [Matrix.map_apply, Matrix.add_apply, Matrix.single_apply, Complex.add_im]
      split_ifs <;> simp
    rw [h]
    exact hτ.2

theorem exists_level_corner_translation {M : ℕ} (hM : 0 < M) (h4 : 4 ∣ M) (k : ℤ) :
    ∃ Γ : ThetaChartTransformation (g + 1) M, ∀ τ, Γ.act τ = τ + Matrix.single 0 0 (k : ℂ) := by
  obtain ⟨q, hq⟩ := h4
  have hh : M = 2 * (2 * q) := by omega
  have hQPos : 0 < q := by omega
  have hM2 : M / 2 = 2 * q := by omega
  have hMQuarter : M / 4 = q := by omega
  refine ⟨{
    map := fun x => x + Pi.single (some cornerIndex) ((k : ℂ) / 2)
    contDiffOn := (contDiff_id.add contDiff_const).contDiffOn
    mapsTo := fun x hx => by
      change sourceSiegel (symmetricMatrixOfCoordinates x) at hx
      change sourceSiegel (symmetricMatrixOfCoordinates (x + Pi.single (some cornerIndex) ((k : ℂ) / 2)))
      rw [evaluation_matrix_add_single, half_smul_corner_direction]
      exact siegel_add_integer_corner hx k
    surjOn := fun y hy => by
      change sourceSiegel (symmetricMatrixOfCoordinates y) at hy
      refine ⟨y + Pi.single (some cornerIndex) (((-k : ℤ) : ℂ) / 2), ?_, ?_⟩
      · change sourceSiegel (symmetricMatrixOfCoordinates (y + Pi.single (some cornerIndex) (((-k : ℤ) : ℂ) / 2)))
        rw [evaluation_matrix_add_single, half_smul_corner_direction]
        exact siegel_add_integer_corner hy (-k)
      · change y + Pi.single (some cornerIndex) (((-k : ℤ) : ℂ) / 2) +
          Pi.single (some cornerIndex) ((k : ℂ) / 2) = y
        rw [add_assoc, ← Pi.single_add]
        push_cast
        rw [neg_div, neg_add_cancel, Pi.single_zero, add_zero]
    act := fun τ => τ + Matrix.single 0 0 (k : ℂ)
    factor := fun _ => 1
    map_eq2 := fun x => by
      rw [evaluation_matrix_add_single, half_smul_corner_direction]
    map_none := fun x => by simp
    hNeZero40 := fun _ _ => one_ne_zero
    perm := shiftFirstCharPerm hM (fun a => k * ((a : ℕ) : ℤ) + k * ((2 * q : ℕ) : ℤ))
    perm3 := shiftFirstCharPerm two_pos (fun s => k * ((s : ℕ) : ℤ))
    exponent := cornerTranslationExponent M (2 * q) k
    slope2 := 0
    offset3 := 0
    preservesMembership := fun a s ha j => by
      refine ⟨(ha j).1, ?_⟩
      rw [shift_first_char_perm_snd, shift_first_char_perm_snd]
      by_cases hj : j = 0
      · subst hj
        rw [Function.update_self, Function.update_self, hM2, hMQuarter]
        have ha0 := (ha 0).1
        have hA0 := (ha 0).2
        rw [hM2, hMQuarter] at ha0 hA0
        have hModA1 : ((a.1 0 : ℕ) : ℤ) % (2 * q) = ((s.1 0 : ℕ) : ℤ) * q := by exact_mod_cast ha0
        have hModA2 : ((a.2 0 : ℕ) : ℤ) % (2 * q) = ((s.2 0 : ℕ) : ℤ) * q := by exact_mod_cast hA0
        apply Nat.cast_injective (R := ℤ)
        push_cast
        rw [int_mod_fin_coe, int_mod_fin_coe]
        have hdvd : (2 * (q : ℤ)) ∣ (M : ℤ) := ⟨2, by rw [hq]; push_cast; ring⟩
        rw [Int.emod_emod_of_dvd _ hdvd]
        have hA := Int.emod_add_mul_ediv ((a.1 0 : ℕ) : ℤ) (2 * q)
        have hB := Int.emod_add_mul_ediv ((a.2 0 : ℕ) : ℤ) (2 * q)
        rw [hModA1] at hA
        rw [hModA2] at hB
        have e : ((a.2 0 : ℕ) : ℤ) - (k * ((a.1 0 : ℕ) : ℤ) + k * (2 * q)) =
            q * (((s.2 0 : ℕ) : ℤ) - k * ((s.1 0 : ℕ) : ℤ)) +
              2 * q * (((a.2 0 : ℕ) : ℤ) / (2 * q) - k * (((a.1 0 : ℕ) : ℤ) / (2 * q)) - k) := by
          linear_combination -hB + k * hA
        rw [e, Int.add_mul_emod_self_left, show (2 * (q : ℤ)) = q * 2 by ring,
          Int.mul_emod_mul_of_pos _ _ (by exact_mod_cast hQPos), mul_comm]
        norm_num
      · rw [Function.update_of_ne hj, Function.update_of_ne hj]
        exact (ha j).2
    preservesRelation := fun a b hab j => by
      refine ⟨(hab j).1, ?_⟩
      rw [shift_first_char_perm_snd, shift_first_char_perm_snd]
      by_cases hj : j = 0
      · subst hj
        rw [Function.update_self, Function.update_self]
        have h1 : ((a.1 0 : ℕ) : ℤ) ≡ ((b.1 0 : ℕ) : ℤ) [ZMOD 2] := by
          unfold Int.ModEq
          exact_mod_cast (hab 0).1
        have h2 : ((a.2 0 : ℕ) : ℤ) ≡ ((b.2 0 : ℕ) : ℤ) [ZMOD 2] := by
          unfold Int.ModEq
          exact_mod_cast (hab 0).2
        have h3 := h2.sub ((h1.mul_left k).add_right (k * ((2 * q : ℕ) : ℤ)))
        unfold Int.ModEq at h3
        have hdvd : (2 : ℤ) ∣ (M : ℤ) := ⟨2 * q, by rw [hq]; push_cast; ring⟩
        apply Nat.cast_injective (R := ℤ)
        push_cast at h3 ⊢
        rw [int_mod_fin_coe, int_mod_fin_coe, Int.emod_emod_of_dvd _ hdvd,
          Int.emod_emod_of_dvd _ hdvd]
        exact h3
      · rw [Function.update_of_ne hj, Function.update_of_ne hj]
        exact (hab j).2
    hPerm3 := fun τ _ a => by
      rw [thetaConstant, thetaConstant, theta_eq_weightedTheta_zero, theta_eq_weightedTheta_zero,
        theta_constant_corner_translation hM hh k 0 τ a, mul_one]
    gradientDet_eq_det_mul := fun τ _ E => by
      have hA : (Matrix.of fun i j => weightedThetaSeries2 {j} M τ 0 (E i)) = Matrix.of fun i j =>
          thetaRootOfUnity M ^ cornerTranslationExponent M (2 * q) k (E i) *
            weightedThetaSeries2 {j} M (τ + Matrix.single 0 0 (k : ℂ)) 0
              (shiftFirstCharPerm hM (fun a => k * ((a : ℕ) : ℤ) + k * ((2 * q : ℕ) : ℤ)) (E i)) := by
        ext i j
        exact theta_constant_corner_translation hM hh k {j} τ (E i)
      simp only [gradientThetaDet]
      rw [hA]
      refine (Matrix.det_mul_column (fun i => thetaRootOfUnity M ^ cornerTranslationExponent M (2 * q) k (E i))
        (Matrix.of fun i j => weightedThetaSeries2 {j} M (τ + Matrix.single 0 0 (k : ℂ)) 0
          (shiftFirstCharPerm hM (fun a => k * ((a : ℕ) : ℤ) + k * ((2 * q : ℕ) : ℤ)) (E i)))).trans ?_
      rw [Finset.prod_pow_eq_pow_sum, zero_add, one_pow, mul_one]
      rfl
    fderiv_eq2 := fun x => by
      rw [fderiv_add_const, fderiv_fun_id]
      simp }, fun _ => rfl⟩

end ArithmeticCore.AbelianHeights2
