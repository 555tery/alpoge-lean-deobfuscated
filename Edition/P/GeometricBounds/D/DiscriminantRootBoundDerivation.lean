/- Reading edition
Proves basic growth function lower bounds and explicit inequalities for size constants,
then combines them to derive the discriminant and root bound for integer polynomials.
-/

import P.GeometricBounds.R.RadicalSizeMahlerEstimates
import P.GeometricBounds.B.BinaryFormRootDistanceProduct
import P.GeometricBounds.B.BinaryFormShiftNormalization
import P.GeometricBounds.G.GaloisDifferenceHeightBound
import P.GeometricBounds.I.IntegerPointEstimateReduction
import P.GeometricBounds.C.ComplexRootDistanceBound
import P.GeometricBounds.R.RootSeparationViaNonarchPlaces
import P.GeometricBounds.M.MonicSeparationReduction
import P.GeometricBounds.R.RationalApproximationLowerBound
import P.GeometricBounds.B.BinaryFormRadicalReduction
import P.GeometricBounds.U.UniformAbcToThueBound
import P.GeometricBounds.H.HomogenizedRootTransform
import P.GeometricBounds.N.NonarchimedeanRootBounds
import P.GeometricBounds.D.DiscriminantRootFormula
import P.GeometricBounds.F.FinitePlaceFactsForNumberFields
import P.GeometricBounds.H.HeightBaseChangeInvariance
import P.GeometricBounds.D.DifferentIdealDiscriminantBound
import P.GeometricBounds.G.GoodReductionFromMonicIntegrality
import P.GeometricBounds.U.UnramifiedFromSeparatedIntegralRoots
import P.GeometricBounds.R.RootHeightBoundFromValuations
import P.GeometricBounds.T.ThueToSuperellipticHeightBound
import P.AbelianHeights.R.RootDiscriminantBoundAssembly
import P.GeometricBounds.U.UniformArithmeticBoundReductions

noncomputable section

namespace ArithmeticCore.MilnorWood2.CombinedExplicitBoundsForm

open NumberField Height Module Polynomial ArithmeticCore.V.Vojta
open ArithmeticModel

namespace derive_discriminant_root_bound

theorem le_growth26 {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : b ≤ G b :=
  calc b ≤ b + 2 := by omega
    _ ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
    _ ≤ G b := hG.2 b

theorem mul_self_le_growth {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : b * b ≤ G b :=
  calc b * b ≤ (b + 2) ^ 2 := by nlinarith
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G b := hG.2 b

theorem two_pow_le_growth3 {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : 2 ^ b ≤ G b :=
  calc 2 ^ b ≤ (b + 2) ^ b := Nat.pow_le_pow_left (by omega) b
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G b := hG.2 b

theorem iterate_growth_mono8 {G : ℕ → ℕ} (hG : Good G) {i j : ℕ} (h : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b :=
  Monotone.monotone_iterate_of_le_map hG.1 (le_growth26 hG b) h

theorem discr_const_pow_le (d : ℕ) :
    2 * ((2 ^ (d + 2) ^ 3) ^ 2 * (3 * 2 ^ (d + 2) ^ 3) ^ d) ≤ 2 ^ (1 + 2 * d + (d + 2) ^ 4) := by
  have e1 : 2 * ((2 ^ (d + 2) ^ 3) ^ 2 * (3 * 2 ^ (d + 2) ^ 3) ^ d) =
      2 * 3 ^ d * 2 ^ ((d + 2) ^ 3 * (d + 2)) := by
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_add, pow_add]
    ring
  have e2 : 2 ^ (1 + 2 * d + (d + 2) ^ 4) = 2 * 4 ^ d * 2 ^ ((d + 2) ^ 3 * (d + 2)) := by
    rw [show 1 + 2 * d + (d + 2) ^ 4 = 1 + 2 * d + (d + 2) ^ 3 * (d + 2) by ring, pow_add,
      pow_add, pow_mul 2 2 d]
    norm_num
  rw [e1, e2]
  gcongr
  norm_num

theorem scaled_growth_product_le_iterate_bound {G G' : ℕ → ℕ} (hG : Good G) (hL : ∀ b, G^[99] b ≤ G' b) (d g : ℕ)
    (hdLe5 : d ≤ g) :
    2 * G ((3 * d + 1) * (g + 1)) * ((2 ^ (d + 2) ^ 3) ^ 2 * (3 * 2 ^ (d + 2) ^ 3) ^ d) ≤
      G' g := by
  have h1 : (g + 2) ^ 2 ≤ G g :=
    (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 g)
  have h2 : (g + 2) ^ 4 ≤ G^[2] g := by
    calc (g + 2) ^ 4 = (g + 2) ^ 2 * (g + 2) ^ 2 := by ring
      _ ≤ G g * G g := Nat.mul_le_mul h1 h1
      _ ≤ G (G g) := mul_self_le_growth hG _
  have h3 : (g + 2) ^ 8 ≤ G^[3] g := by
    calc (g + 2) ^ 8 = (g + 2) ^ 4 * (g + 2) ^ 4 := by ring
      _ ≤ G^[2] g * G^[2] g := Nat.mul_le_mul h2 h2
      _ ≤ G (G^[2] g) := mul_self_le_growth hG _
      _ = G^[3] g := (Function.iterate_succ_apply' G 2 g).symm
  have hg' : (3 * d + 1) * (g + 1) ≤ G^[2] g := by
    refine le_trans ?_ h2
    have b1 : (3 * d + 1) * (g + 1) ≤ (3 * g + 1) * (g + 1) := by gcongr
    have b2 : 4 ≤ (g + 2) ^ 2 := by nlinarith
    calc (3 * d + 1) * (g + 1) ≤ 4 * (g + 2) ^ 2 := by nlinarith
      _ ≤ (g + 2) ^ 2 * (g + 2) ^ 2 := Nat.mul_le_mul_right _ b2
      _ = (g + 2) ^ 4 := by ring
  have hgGrowth : G ((3 * d + 1) * (g + 1)) ≤ G^[4] g := by
    calc G ((3 * d + 1) * (g + 1)) ≤ G (G^[2] g) := hG.1 hg'
      _ = G^[3] g := (Function.iterate_succ_apply' G 2 g).symm
      _ ≤ G^[4] g := iterate_growth_mono8 hG (by norm_num) g
  have hE : 1 + 2 * d + (d + 2) ^ 4 ≤ (g + 2) ^ 8 := by
    have a1 : (d + 2) ^ 4 ≤ (g + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    have a2 : 16 ≤ (g + 2) ^ 4 := by
      calc 16 = 2 ^ 4 := by norm_num
        _ ≤ (g + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    have a3 : g + 2 ≤ (g + 2) ^ 4 := Nat.le_self_pow (by omega) _
    have hMulLeftLe : (g + 2) ^ 8 = (g + 2) ^ 4 * (g + 2) ^ 4 := by ring
    rw [hMulLeftLe]
    nlinarith
  have hK : 2 * ((2 ^ (d + 2) ^ 3) ^ 2 * (3 * 2 ^ (d + 2) ^ 3) ^ d) ≤ G^[4] g := by
    calc _ ≤ 2 ^ (1 + 2 * d + (d + 2) ^ 4) := discr_const_pow_le d
      _ ≤ 2 ^ (G^[3] g) := Nat.pow_le_pow_right (by omega) (hE.trans h3)
      _ ≤ G (G^[3] g) := two_pow_le_growth3 hG _
      _ = G^[4] g := (Function.iterate_succ_apply' G 3 g).symm
  calc 2 * G ((3 * d + 1) * (g + 1)) * ((2 ^ (d + 2) ^ 3) ^ 2 * (3 * 2 ^ (d + 2) ^ 3) ^ d)
        = G ((3 * d + 1) * (g + 1)) *
            (2 * ((2 ^ (d + 2) ^ 3) ^ 2 * (3 * 2 ^ (d + 2) ^ 3) ^ d)) := by
          ring
    _ ≤ G^[4] g * G^[4] g := Nat.mul_le_mul hgGrowth hK
    _ ≤ G (G^[4] g) := mul_self_le_growth hG _
    _ = G^[5] g := (Function.iterate_succ_apply' G 4 g).symm
    _ ≤ G^[99] g := iterate_growth_mono8 hG (by norm_num) g
    _ ≤ G' g := hL g

theorem discr_bound_le_lift_real {G G' : ℕ → ℕ} (hG : Good G) (hL : ∀ b, G^[99] b ≤ G' b) (d g : ℕ)
    (hdLe5 : d ≤ g) :
    2 * (G ((3 * d + 1) * (g + 1)) : ℝ) * (ResidueVector d ^ 2 * (3 * ResidueVector d) ^ d) ≤ (G' g : ℝ) := by
  have h := scaled_growth_product_le_iterate_bound hG hL d g hdLe5
  have e : 2 * (G ((3 * d + 1) * (g + 1)) : ℝ) * (ResidueVector d ^ 2 * (3 * ResidueVector d) ^ d) =
      ((2 * G ((3 * d + 1) * (g + 1)) * ((2 ^ (d + 2) ^ 3) ^ 2 * (3 * 2 ^ (d + 2) ^ 3) ^ d) : ℕ) :
        ℝ) := by
    unfold ResidueVector
    push_cast
    ring
  rw [e]
  exact_mod_cast h

end derive_discriminant_root_bound

theorem derive_discriminant_root_bound : RootSeparationToRationalApproximation := by
  intro hS G G' hL hD g d hdLe5 f hf hdisc α hα β hβ q hq hqAux15
  subst hf
  set n := f.natDegree with hn
  set c0 : ℝ := ResidueVector n with hcZeroDef
  have hc0 : 1 ≤ c0 := by rw [hcZeroDef]; unfold ResidueVector; exact one_le_pow₀ (by norm_num)
  set g' : ℕ := (3 * n + 1) * (g + 1) with hgDef5
  have hLeBound : n ≤ g' := by rw [hgDef5]; nlinarith
  have hB : UniformRootSeparation n (1 / ((g' : ℝ) + 1)) (G g' : ℝ) := hD g' n hLeBound
  set e : ℝ := 1 / ((g' : ℝ) + 1) with heDef2
  have he : 0 < e := by positivity
  have he1 : e ≤ 1 := by
    rw [heDef2, div_le_one (by positivity)]
    have : (0 : ℝ) ≤ g' := Nat.cast_nonneg _
    linarith
  have hExp : ((3 * n + 1 : ℕ) : ℝ) * e ≤ 1 / ((g : ℝ) + 1) := by
    rw [heDef2, hgDef5, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    nlinarith
  set importedConstantZero : ℝ := (G g' : ℝ) with hConstantEq
  have hB0 : 1 ≤ importedConstantZero := by
    rw [hConstantEq]
    exact_mod_cast (Nat.one_le_pow _ _ (by omega)).trans (hL.1.2 g')
  have hConstantPos4 : 0 < importedConstantZero := by linarith
  set K : ℝ := c0 ^ 2 * (3 * c0) ^ n with hK
  have hK1 : 1 ≤ K := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hc0) (one_le_pow₀ (by linarith))
  have hKPos : 0 < K := by linarith
  have hfne : f ≠ 0 := (mem_rootSet.mp hα).1
  obtain ⟨hPolySpec6, hRoot5, -, hRootAux8⟩ := hS n f hfne rfl
  have hS1 : 1 ≤ size f := one_le_size2 f hfne
  have hqNeRoot : ∀ z ∈ f.rootSet ℂ, (q : ℂ) ≠ z := by
    intro z hz hqz
    apply hq
    have h0 := (mem_rootSet.mp hz).2
    rw [← hqz] at h0
    have h1 : aeval ((algebraMap ℚ ℂ) q) f = algebraMap ℚ ℂ (aeval q f) :=
      aeval_algebraMap_apply ℂ q f
    rw [eq_ratCast, h0] at h1
    exact (map_eq_zero_iff (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective).mp h1.symm
  have hqa := hqNeRoot α hα
  have hqb := hqNeRoot β hβ
  have hm : 0 < ‖α - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hqa.symm)
  set x : ℤ := q.num with hxDef
  set y : ℤ := (q.den : ℤ) with hyDen
  have hyR : ((y : ℤ) : ℝ) = (q.den : ℝ) := by simp [hyDen]
  have hy0 : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  have hy1 : (1 : ℝ) ≤ q.den := by exact_mod_cast q.den_pos
  have hxC : ((x : ℤ) : ℂ) = (q : ℂ) * ((y : ℤ) : ℂ) := by
    have := q.den_nz
    rw [hxDef, hyDen, Rat.cast_def]
    push_cast
    field_simp
  have hyCast : ((y : ℤ) : ℂ) = ((q.den : ℝ) : ℂ) := by simp [hyDen]
  have hcop : IsCoprime x y := Rat.isCoprime_num_den q
  set V : ℤ := MvPolynomial.eval ![x, y] (f.homogenize n) with hVDef
  have hCastVEq : ((V : ℤ) : ℚ) = aeval q f * (q.den : ℚ) ^ n := by
    have h1 := MvPolynomial.map_eval (Int.castRingHom ℚ) ![x, y] (f.homogenize n)
    have hx1 : ((Int.castRingHom ℚ) ∘ ![x, y]) 1 ≠ 0 := by simp [hyDen, q.den_nz]
    rw [← homogenize_map, eval_homogenize natDegree_map_le _ hx1] at h1
    have hx0 : ((Int.castRingHom ℚ) ∘ ![x, y]) 0 / ((Int.castRingHom ℚ) ∘ ![x, y]) 1 = q := by
      simp [hxDef, hyDen, Rat.num_div_den]
    have heBound2 : eval q (f.map (Int.castRingHom ℚ)) = aeval q f := by
      rw [eval_map, aeval_def]; rfl
    rw [hx0, heBound2] at h1
    rw [← hVDef] at h1
    simpa [hyDen] using h1
  have hV0 : V ≠ 0 := by
    intro h0
    have h2 : aeval q f * (q.den : ℚ) ^ n = 0 := by rw [← hCastVEq, h0]; simp
    rcases mul_eq_zero.mp h2 with h | h
    · exact hq h
    · exact pow_ne_zero _ (by exact_mod_cast q.den_nz) h
  obtain ⟨αs, hAlphaSome, hmem⟩ := roth_type_lower_bound.exists_complex_root_factorization2 f
  obtain ⟨a, ha⟩ := hmem α hα
  obtain ⟨b, hb⟩ := hmem β hβ
  obtain ⟨-, p, β', hpdeg, hpAux4, hEventuallyMem2, hBetaPrime2, hBetaPrimeAux2⟩ :=
    transform_reduction discr_root_formula f n x y V αs rfl hAlphaSome hcop hVDef hV0
  have hLow4 := roth_type_lower_bound.model_integral_pos α β q (x : ℂ) (y : ℂ) (q.den : ℝ) hy0 hyCast hxC hqAux15 hqa hqb
  have hdiff := hBetaPrimeAux2 a b
  rw [ha, hb] at hdiff
  rw [← hdiff] at hLow4
  have hInd2 := (hB p hpdeg (by rw [hEventuallyMem2]; exact hdisc) (β' a) (hBetaPrime2 a) (β' b)
    (hBetaPrime2 b)).1
  have hHeightSum : reducedDiscriminantSize p = reducedDiscriminantSize f := by simp only [reducedDiscriminantSize, hEventuallyMem2, hpdeg, hn]
  rw [hHeightSum, hpAux4, hEventuallyMem2] at hInd2
  have hDiscrProdNe : V * f.discr ≠ 0 := mul_ne_zero hV0 hdisc
  have hDiscrProdAux := radical_le_abs (V * f.discr) hDiscrProdNe
  have hDiscrProdBound := one_le_radical (V * f.discr)
  have hBranchBound : ‖(q : ℂ)‖ ≤ 3 * c0 * size f := by
    have h1 := hRoot5 α hα
    have h2 := hRoot5 β hβ
    have h3 : ‖(q : ℂ)‖ ≤ ‖α‖ + ‖α - q‖ := by
      calc ‖(q : ℂ)‖ = ‖α - (α - q)‖ := by ring_nf
        _ ≤ ‖α‖ + ‖α - q‖ := norm_sub_le _ _
    have h4 : ‖α - β‖ ≤ ‖α‖ + ‖β‖ := norm_sub_le _ _
    linarith
  have hxR : |((x : ℤ) : ℝ)| ≤ 3 * c0 * (size f * q.den) := by
    have h := congrArg norm hxC
    rw [norm_mul, Complex.norm_intCast, hyCast, Complex.norm_real, Real.norm_of_nonneg hy0.le] at h
    rw [h]
    nlinarith [mul_le_mul_of_nonneg_right hBranchBound hy0.le]
  have hXYEstimate := hRootAux8 x y
  rw [← hVDef, hyR] at hXYEstimate
  have hVBound := roth_type_lower_bound.abs_mul_abs_le_of_power_bounds c0 (size f) (q.den : ℝ) (x : ℝ) (V : ℝ) (f.discr : ℝ) n
    hc0 hS1 hy1 hxR hXYEstimate hPolySpec6
  have hRadiusBound9 : radical3 (V * f.discr) ≤ K * (size f * q.den) ^ (3 * n + 1) := by
    calc radical3 (V * f.discr) ≤ |((V * f.discr : ℤ) : ℝ)| := hDiscrProdAux
      _ = |(V : ℝ)| * |(f.discr : ℝ)| := by push_cast; exact abs_mul _ _
      _ ≤ _ := hVBound
  set T := size f * (q.den : ℝ) with hTDef
  have hT1 : 1 ≤ T := by nlinarith
  have hPowBound8 : radical3 (V * f.discr) ^ e ≤ K * T ^ (1 / ((g : ℝ) + 1)) := by
    calc radical3 (V * f.discr) ^ e ≤ (K * T ^ (3 * n + 1)) ^ e :=
          Real.rpow_le_rpow (by linarith) hRadiusBound9 he.le
      _ = K ^ e * T ^ (((3 * n + 1 : ℕ) : ℝ) * e) := by
          rw [Real.mul_rpow hKPos.le (by positivity), ← Real.rpow_natCast,
            ← Real.rpow_mul (by linarith)]
      _ ≤ K * T ^ (1 / ((g : ℝ) + 1)) :=
          mul_le_mul (Real.rpow_le_self_of_one_le hK1 he1)
            (Real.rpow_le_rpow_of_exponent_le hT1 hExp) (by positivity) hKPos.le
  have hRightPos : 0 < reducedDiscriminantSize f := by
    unfold reducedDiscriminantSize
    have hD0 : (0 : ℝ) < |(f.discr : ℝ)| := abs_pos.mpr (by exact_mod_cast hdisc)
    exact lt_min hD0 (mul_pos (lt_of_lt_of_le one_pos (one_le_radical f.discr))
      (Real.rpow_pos_of_pos hD0 _))
  have hETBound : 0 < T ^ (1 / ((g : ℝ) + 1)) := Real.rpow_pos_of_pos (by linarith) _
  have hP : ‖β' a - β' b‖ ≤ importedConstantZero * reducedDiscriminantSize f * (K * T ^ (1 / ((g : ℝ) + 1))) := by
    calc ‖β' a - β' b‖ ≤ importedConstantZero * reducedDiscriminantSize f * radical3 (V * f.discr) ^ e := hInd2
      _ ≤ importedConstantZero * reducedDiscriminantSize f * (K * T ^ (1 / ((g : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left hPowBound8 (mul_pos hConstantPos4 hRightPos).le
  have h2 := hLow4.trans hP
  rw [div_le_iff₀ (mul_pos (mul_pos two_pos (pow_pos hy0 2)) hm)] at h2
  have hC : 2 * importedConstantZero * K ≤ (G' g : ℝ) := derive_discriminant_root_bound.discr_bound_le_lift_real hL.1 hL.2 n g hdLe5
  have hConstPos2 : 0 < 2 * importedConstantZero * K := by positivity
  rw [div_le_iff₀ (mul_pos (mul_pos hRightPos (pow_pos hy0 2)) hETBound)]
  calc (G' g : ℝ)⁻¹ ≤ (2 * importedConstantZero * K)⁻¹ := inv_anti₀ hConstPos2 hC
    _ ≤ ‖α - q‖ * (reducedDiscriminantSize f * (q.den : ℝ) ^ 2 * T ^ (1 / ((g : ℝ) + 1))) := by
      rw [inv_eq_one_div, div_le_iff₀ hConstPos2]
      exact h2.trans_eq (by ring)

end ArithmeticCore.MilnorWood2.CombinedExplicitBoundsForm
