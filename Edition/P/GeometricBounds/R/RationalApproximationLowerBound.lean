/- Reading edition
Combines size bounds, a binary form transform, and root separation estimates to prove a
lower bound for approximating a polynomial root by rationals.
-/

import P.GeometricBounds.A.AbcConsequenceAssembly

noncomputable section

namespace ArithmeticCore.MilnorWood2.ArithmeticModel

open NumberField Height Module Polynomial

namespace roth_type_lower_bound

theorem exists_complex_root_factorization2 (f : ℤ[X]) :
    ∃ α : Fin f.natDegree → ℂ, IsRootFactorization f α ∧ ∀ z ∈ f.rootSet ℂ, ∃ i, α i = z := by
  set p := f.map (algebraMap ℤ ℂ) with hp
  have hdeg : p.natDegree = f.natDegree :=
    natDegree_map_eq_of_injective (RingHom.injective_int _) f
  have hcard : p.roots.card = p.natDegree := splits_iff_card_roots.mp (IsAlgClosed.splits p)
  set l := p.roots.toList with hl
  have hlen : l.length = f.natDegree := by rw [Multiset.length_toList, hcard, hdeg]
  rw [← hlen]
  refine ⟨fun i => l[(i : ℕ)], ?_, ?_⟩
  · unfold IsRootFactorization
    rw [Fin.prod_univ_fun_getElem l (fun a => X - C a)]
    have h := C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
    rw [← Multiset.coe_toList p.roots, Multiset.map_coe, Multiset.prod_coe] at h
    rw [← leadingCoeff_map_of_injective (RingHom.injective_int (algebraMap ℤ ℂ)) f]
    exact h.symm
  · intro z hz
    rw [mem_rootSet'] at hz
    have hz4 : z ∈ l := by
      rw [hl, Multiset.mem_toList, mem_roots']
      refine ⟨hz.1, ?_⟩
      rw [IsRoot, hp, eval_map, ← aeval_def]
      exact hz.2
    obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp hz4
    exact ⟨⟨i, hi⟩, e⟩

theorem model_integral_pos (α β q x hInvLogMulLe : ℂ) (y : ℝ) (hy : 0 < y) (hyc : hInvLogMulLe = y) (hx : x = q * hInvLogMulLe)
    (hq : ‖α - q‖ ≤ ‖α - β‖) (hqa : q ≠ α) (hqb : q ≠ β) :
    1 / (2 * y ^ 2 * ‖α - q‖) ≤ ‖(α - β) / ((x - α * hInvLogMulLe) * (x - β * hInvLogMulLe))‖ := by
  subst hyc hx
  have h1 : 0 < ‖α - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hqa.symm)
  have h2 : 0 < ‖q - β‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hqb)
  have hBetaAux18 : ‖q - β‖ ≤ 2 * ‖α - β‖ := by
    calc ‖q - β‖ = ‖(q - α) + (α - β)‖ := by ring_nf
      _ ≤ ‖q - α‖ + ‖α - β‖ := norm_add_le _ _
      _ ≤ 2 * ‖α - β‖ := by rw [norm_sub_rev]; linarith
  have e1 : ‖q * (y : ℂ) - α * y‖ = y * ‖α - q‖ := by
    rw [← sub_mul, norm_mul, norm_sub_rev, Complex.norm_real, Real.norm_of_nonneg hy.le, mul_comm]
  have e2 : ‖q * (y : ℂ) - β * y‖ = y * ‖q - β‖ := by
    rw [← sub_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hy.le, mul_comm]
  rw [norm_div, norm_mul, e1, e2, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hBetaAux18 (by positivity : 0 ≤ y ^ 2 * ‖α - q‖)]

theorem abs_mul_abs_le_of_power_bounds (c S Y X V D : ℝ) (d : ℕ) (hc : 1 ≤ c) (hS : 1 ≤ S) (hY : 1 ≤ Y)
    (hX : |X| ≤ 3 * c * (S * Y)) (hV : |V| ≤ c * S * max |X| |Y| ^ d)
    (hD : |D| ≤ c * S ^ (2 * d - 2)) :
    |V| * |D| ≤ c ^ 2 * (3 * c) ^ d * (S * Y) ^ (3 * d + 1) := by
  have hT : 1 ≤ S * Y := by nlinarith
  have hm : max |X| |Y| ≤ 3 * c * (S * Y) := by
    refine max_le hX ?_
    rw [abs_of_nonneg (by linarith)]
    nlinarith
  have hV' : |V| ≤ c * (3 * c) ^ d * (S * Y) ^ (d + 1) := by
    calc |V| ≤ c * S * max |X| |Y| ^ d := hV
      _ ≤ c * (S * Y) * (3 * c * (S * Y)) ^ d := by
          gcongr
          exact le_mul_of_one_le_right (by linarith) hY
      _ = c * (3 * c) ^ d * (S * Y) ^ (d + 1) := by ring
  have hD' : |D| ≤ c * (S * Y) ^ (2 * d) := by
    calc |D| ≤ c * S ^ (2 * d - 2) := hD
      _ ≤ c * (S * Y) ^ (2 * d - 2) := by
          gcongr
          exact le_mul_of_one_le_right (by linarith) hY
      _ ≤ c * (S * Y) ^ (2 * d) := by
          gcongr
          omega
  calc |V| * |D| ≤ (c * (3 * c) ^ d * (S * Y) ^ (d + 1)) * (c * (S * Y) ^ (2 * d)) :=
        mul_le_mul hV' hD' (abs_nonneg _) (by positivity)
    _ = c ^ 2 * (3 * c) ^ d * (S * Y) ^ (3 * d + 1) := by ring

end roth_type_lower_bound

theorem roth_type_lower_bound : RothTypeReduction := by
  intro hS hT hD d ε hε
  obtain ⟨hMemRadical, hAtomCount2⟩ := hS
  obtain ⟨c0, hc0, hc⟩ := hAtomCount2 d
  set e : ℝ := ε / (3 * d + 1) with heDef2
  have he : 0 < e := by positivity
  obtain ⟨B, hB⟩ := hD d e he
  set hBOne := max B 1 with hB1
  set K : ℝ := c0 ^ 2 * (3 * c0) ^ d with hK
  have hKPos : 0 < K := by positivity
  have hMaxPos : 0 < hBOne := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨1 / (2 * hBOne * K ^ e),
    div_pos one_pos (mul_pos (mul_pos two_pos hMaxPos) (Real.rpow_pos_of_pos hKPos e)), ?_⟩
  intro f hf hdisc α hα β hβ q hq hqAux15
  subst hf
  have hfne : f ≠ 0 := (mem_rootSet.mp hα).1
  obtain ⟨hS1, -, hPolySpec6, hRoot5, -, hRootAux8⟩ := hc f hfne rfl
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
  set V : ℤ := MvPolynomial.eval ![x, y] (f.homogenize f.natDegree) with hVDef
  have hCastVEq : ((V : ℤ) : ℚ) = aeval q f * (q.den : ℚ) ^ f.natDegree := by
    have h1 := MvPolynomial.map_eval (Int.castRingHom ℚ) ![x, y] (f.homogenize f.natDegree)
    have hx1 : ((Int.castRingHom ℚ) ∘ ![x, y]) 1 ≠ 0 := by simp [hyDen, q.den_nz]
    rw [← homogenize_map, eval_homogenize natDegree_map_le _ hx1] at h1
    have hx0 : ((Int.castRingHom ℚ) ∘ ![x, y]) 0 / ((Int.castRingHom ℚ) ∘ ![x, y]) 1 = q := by
      simp [hxDef, hyDen, Rat.num_div_den]
    have he : eval q (f.map (Int.castRingHom ℚ)) = aeval q f := by
      rw [eval_map, aeval_def]; rfl
    rw [hx0, he] at h1
    rw [← hVDef] at h1
    simpa [hyDen] using h1
  have hV0 : V ≠ 0 := by
    intro h0
    have h2 : aeval q f * (q.den : ℚ) ^ f.natDegree = 0 := by rw [← hCastVEq, h0]; simp
    rcases mul_eq_zero.mp h2 with h | h
    · exact hq h
    · exact pow_ne_zero _ (by exact_mod_cast q.den_nz) h
  obtain ⟨αs, hAlphaSome, hmem⟩ := roth_type_lower_bound.exists_complex_root_factorization2 f
  obtain ⟨a, ha⟩ := hmem α hα
  obtain ⟨b, hb⟩ := hmem β hβ
  obtain ⟨-, g, β', hgDegree, hgAux12, hProductBound14, hBetaPrime2, hBetaPrimeAux2⟩ :=
    hT f f.natDegree x y V αs rfl hAlphaSome hcop hVDef hV0
  have hLow4 := roth_type_lower_bound.model_integral_pos α β q (x : ℂ) (y : ℂ) (q.den : ℝ) hy0 hyCast hxC hqAux15 hqa hqb
  have hdiff := hBetaPrimeAux2 a b
  rw [ha, hb] at hdiff
  rw [← hdiff] at hLow4
  have hInd2 := (hB g hgDegree (by rw [hProductBound14]; exact hdisc) (β' a) (hBetaPrime2 a) (β' b) (hBetaPrime2 b)).1
  have hHeightSum : reducedDiscriminantSize g = reducedDiscriminantSize f := by simp only [reducedDiscriminantSize, hProductBound14, hgDegree]
  rw [hHeightSum, hgAux12, hProductBound14] at hInd2
  have hDiscrProdNe : V * f.discr ≠ 0 := mul_ne_zero hV0 hdisc
  obtain ⟨hr1, hR5, -⟩ := hMemRadical (V * f.discr)
  have hDiscrProdAux := hR5 hDiscrProdNe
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
  have hVBound := roth_type_lower_bound.abs_mul_abs_le_of_power_bounds c0 (size f) (q.den : ℝ) (x : ℝ) (V : ℝ) (f.discr : ℝ) f.natDegree
    hc0 hS1 hy1 hxR hXYEstimate hPolySpec6
  have hRadiusBound9 : radical3 (V * f.discr) ≤ K * (size f * q.den) ^ (3 * f.natDegree + 1) := by
    calc radical3 (V * f.discr) ≤ |((V * f.discr : ℤ) : ℝ)| := hDiscrProdAux
      _ = |(V : ℝ)| * |(f.discr : ℝ)| := by push_cast; exact abs_mul _ _
      _ ≤ _ := hVBound
  set T := size f * (q.den : ℝ) with hTDef
  have hT1 : 1 ≤ T := by nlinarith
  have hPowBound8 : radical3 (V * f.discr) ^ e ≤ K ^ e * T ^ ε := by
    calc radical3 (V * f.discr) ^ e ≤ (K * T ^ (3 * f.natDegree + 1)) ^ e :=
          Real.rpow_le_rpow (by linarith) hRadiusBound9 he.le
      _ = K ^ e * T ^ ε := by
          rw [Real.mul_rpow hKPos.le (by positivity), ← Real.rpow_natCast,
            ← Real.rpow_mul (by linarith)]
          congr 2
          have h3 : (3 * (f.natDegree : ℝ) + 1) ≠ 0 := by positivity
          rw [heDef2]
          push_cast
          field_simp
  have hRightPos : 0 < reducedDiscriminantSize f := by
    unfold reducedDiscriminantSize
    have hD0 : (0 : ℝ) < |(f.discr : ℝ)| := abs_pos.mpr (by exact_mod_cast hdisc)
    exact lt_min hD0 (mul_pos (lt_of_lt_of_le one_pos (hMemRadical f.discr).1)
      (Real.rpow_pos_of_pos hD0 _))
  have hHeightPos3 : 0 < K ^ e := Real.rpow_pos_of_pos hKPos e
  have hETBound : 0 < T ^ ε := Real.rpow_pos_of_pos (by linarith) ε
  have hP : ‖β' a - β' b‖ ≤ hBOne * reducedDiscriminantSize f * (K ^ e * T ^ ε) := by
    calc ‖β' a - β' b‖ ≤ B * reducedDiscriminantSize f * radical3 (V * f.discr) ^ e := hInd2
      _ ≤ hBOne * reducedDiscriminantSize f * radical3 (V * f.discr) ^ e :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hRightPos.le)
            (Real.rpow_nonneg (by linarith) _)
      _ ≤ hBOne * reducedDiscriminantSize f * (K ^ e * T ^ ε) :=
          mul_le_mul_of_nonneg_left hPowBound8 (mul_pos hMaxPos hRightPos).le
  have h2 := hLow4.trans hP
  rw [div_le_iff₀ (mul_pos (mul_pos two_pos (pow_pos hy0 2)) hm)] at h2
  rw [div_div, div_le_iff₀ (mul_pos (mul_pos (mul_pos two_pos hMaxPos) hHeightPos3)
    (mul_pos (mul_pos hRightPos (pow_pos hy0 2)) hETBound))]
  convert h2 using 1
  ring


end ArithmeticCore.MilnorWood2.ArithmeticModel
