/- Reading edition
Records monotonicity and closure of growth function iterates under addition,
multiplication and powers, together with real inequalities of the form c(1+X), used to
assemble a main implication.
-/

module
public import P.Consequences.E.EffectiveIntegralBasisReductions

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2
open NumberField Module Polynomial IntermediateField ArithmeticCore.V ArithmeticCore.V.Vojta StatementData
    ArithmeticResults.RelativeHeightBounds

section Bounds
variable {G : ℕ → ℕ}

private theorem iterate_le_iterate (hB : GrowthClosureProperties) (hG : Good G) {i j b b' : ℕ} (hij : i ≤ j)
    (hb : b ≤ b') : G^[i] b ≤ G^[j] b' :=
  (hB G hG).2.2.2.1 i j b b' hij hb

private theorem le_iterate_mono (hB : GrowthClosureProperties) (hG : Good G) {x i j b : ℕ} (hx : x ≤ G^[i] b)
    (hij : i ≤ j) : x ≤ G^[j] b :=
  hx.trans (iterate_le_iterate hB hG hij le_rfl)

private theorem le_iterate_self (hB : GrowthClosureProperties) (hG : Good G) (i b : ℕ) : b ≤ G^[i] b :=
  iterate_le_iterate hB hG (Nat.zero_le i) le_rfl

private theorem const_le_iterate_three (hB : GrowthClosureProperties) (hG : Good G) {c i : ℕ} (b : ℕ) (hc : c ≤ 10 ^ 9)
    (hi : 3 ≤ i) : c ≤ G^[i] b :=
  le_iterate_mono hB hG (hc.trans ((hB G hG).2.2.2.2.2.1 b)) hi

private theorem add_le_iterate_succ3 (hB : GrowthClosureProperties) (hG : Good G) {x y i b : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[i] b) : x + y ≤ G^[i + 1] b :=
  ((hB G hG).2.2.2.2.1 i b x y hx hy).1

private theorem mul_le_iterate_succ3 (hB : GrowthClosureProperties) (hG : Good G) {x y i b : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[i] b) : x * y ≤ G^[i + 1] b :=
  ((hB G hG).2.2.2.2.1 i b x y hx hy).2.1

private theorem pow_le_iterate_succ4 (hB : GrowthClosureProperties) (hG : Good G) {x y i b : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[i] b) : x ^ y ≤ G^[i + 1] b :=
  ((hB G hG).2.2.2.2.1 i b x y hx hy).2.2.1

private theorem iterate_comp_le (hB : GrowthClosureProperties) (hG : Good G) {x i b : ℕ} (k : ℕ)
    (hx : x ≤ G^[i] b) : G^[k] x ≤ G^[k + i] b := by
  rw [Function.iterate_add_apply]
  exact iterate_le_iterate hB hG le_rfl hx

private theorem one_add_le_iterate_succ (hB : GrowthClosureProperties) (hG : Good G) {x i b : ℕ} (hx : x ≤ G^[i] b)
    (hi : 3 ≤ i) : 1 + x ≤ G^[i + 1] b :=
  add_le_iterate_succ3 hB hG (const_le_iterate_three hB hG b (by norm_num) hi) hx

private theorem one_le_iterate_pos (hB : GrowthClosureProperties) (hG : Good G) {i : ℕ} (b : ℕ) (hi : 0 < i) :
    1 ≤ G^[i] b := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  rw [Function.iterate_succ_apply']
  exact (Nat.zero_le _).trans_lt ((hB G hG).1 _)

end Bounds

private theorem nat_mul_one_add_nonneg {c : ℕ} {X : ℝ} (hX : 0 ≤ X) : 0 ≤ (c : ℝ) * (1 + X) :=
  mul_nonneg (Nat.cast_nonneg _) (by linarith)

private theorem le_mul_one_add {c : ℕ} {X : ℝ} (hc : 1 ≤ c) (hX : 0 ≤ X) : X ≤ (c : ℝ) * (1 + X) := by
  have : (1 : ℝ) ≤ c := by exact_mod_cast hc
  nlinarith

private theorem mul_one_add_le_cast_mul {c c' : ℕ} {X H : ℝ} (hH : 0 ≤ H) (hX : X ≤ (c' : ℝ) * (1 + H)) :
    (c : ℝ) * (1 + X) ≤ ((c * (1 + c') : ℕ) : ℝ) * (1 + H) := by
  have h1 : 1 + X ≤ (1 + (c' : ℝ)) * (1 + H) := by nlinarith
  push_cast
  calc (c : ℝ) * (1 + X) ≤ c * ((1 + c') * (1 + H)) :=
        mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    _ = c * (1 + c') * (1 + H) := by ring

private theorem nat_mul_one_add_mono {c c' : ℕ} {X X' : ℝ} (hc : c ≤ c') (hX : X ≤ X') (hXZero : 0 ≤ X) :
    (c : ℝ) * (1 + X) ≤ (c' : ℝ) * (1 + X') :=
  mul_le_mul (by exact_mod_cast hc) (by linarith) (by linarith) (Nat.cast_nonneg _)

section TranscendenceBasisAlgSize
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private theorem degree_compatible_mono {t y f : K} {g g' : ℕ} {H H' : ℝ} (h : DegreeCompatible F t y g H f) (hg : g ≤ g')
    (hH : H ≤ H') : DegreeCompatible F t y g' H' f := by
  obtain ⟨A, B, hB0, hA, hBAux, hCeilBound3, hBc, heq⟩ := h
  exact ⟨A, B, hB0, ⟨hA.1.trans hg, fun i => (hA.2 i).trans hg⟩, hBAux.trans hg,
    fun i j => (hCeilBound3 i j).trans hH, fun j => (hBc j).trans hH, heq⟩

private theorem degreeCompatible_one {t y : K} {g : ℕ} {H : ℝ} (hH : 0 ≤ H) : DegreeCompatible F t y g H 1 := by
  refine ⟨1, 1, one_ne_zero, ⟨by simp, fun i => ?_⟩, by simp, fun i j => ?_, fun j => ?_, by simp⟩
  · rw [Polynomial.coeff_one]
    split_ifs <;> simp
  · rw [Polynomial.coeff_one]
    split_ifs
    · rw [Polynomial.coeff_one]
      split_ifs <;> simp [StatementData.ht, hH]
    · simp [StatementData.ht, hH]
  · rw [Polynomial.coeff_one]
    split_ifs <;> simp [StatementData.ht, hH]

end TranscendenceBasisAlgSize

private theorem degreeLe_of_le6 {k : Type} [Field k] {P : k[X][X]} {g g' : ℕ} (h : DegreeLe2 P g)
    (hg : g ≤ g') : DegreeLe2 P g' :=
  ⟨h.1.trans hg, fun i => (h.2 i).trans hg⟩

theorem main_bound_assembly : EffectiveBasisBoundsAssembly := by
  intro hDiscr3 hLoc hLocalImp hMain18 hApproximation11 hSpan4 hReduced hRS hB hRE hPowLe8 G hG hSizeAux F K _ _ _ _ t y P e g H
    hK hM hMon hIndexWeightEq hHeight he hH hinf hrep
  have hlift : Lift G G^[99] := ⟨hG, fun _ => le_rfl⟩
  have hStepError : Transcendental F t := hM.transcendental
  have hPos12 : t ≠ 0 := fun h => hStepError (h ▸ isAlgebraic_zero)
  have hH₁ : (0 : ℝ) ≤ (G^[3] g : ℕ) * (1 + H) := nat_mul_one_add_nonneg hH
  obtain ⟨hΔ, hTotalDeg, hDegAux4, r, hrSpec5, hParamAux, hCardTargetPos, hTargetBound3⟩ :=
    hDiscr3 G G^[99] hlift F K P t y (G^[3] g) _ hM hMon hIndexWeightEq hHeight
  have hDiscNe : aeval t P.discr ≠ 0 := fun h0 => hStepError ⟨P.discr, hΔ, h0⟩
  obtain ⟨basisData4, hBasisT, -, -⟩ := hRE F K hK t hStepError
  have hDNe : basisData4.D t = 1 := hBasisT ▸ basisData4.hTrans4
  have hLocalAux2 := hLoc hPowLe8
  have hInt := hLocalImp hLocalAux2 F K P t y r basisData4.D P.discr.natDegree (P.natDegree * P.discr.natDegree)
    hK hM hMon hDNe hrSpec5 hCardTargetPos le_rfl
  have hKeyIneq := hMain18 hLocalAux2 F K P t y r basisData4.D P.discr.natDegree (P.natDegree * P.discr.natDegree)
    hK hM hMon hDNe hrSpec5 hCardTargetPos le_rfl
  have hn : P.natDegree ≤ G^[3] g := hIndexWeightEq.1
  have hδ : P.discr.natDegree ≤ G^[5] g := hTotalDeg.trans
    (mul_le_iterate_succ3 hB hG (const_le_iterate_three hB hG g (by norm_num) (by norm_num))
      (pow_le_iterate_succ4 hB hG le_rfl (const_le_iterate_three hB hG g (by norm_num) le_rfl)))
  have hProductEstimate6 : P.natDegree * P.discr.natDegree ≤ G^[6] g :=
    mul_le_iterate_succ3 hB hG (le_iterate_mono hB hG hn (by norm_num)) hδ
  have hr : r.natDegree ≤ P.discr.natDegree := natDegree_le_of_dvd hParamAux hΔ
  have hPowMono3 : G^[3] g ≤ G^[6] g := iterate_le_iterate hB hG (by norm_num) le_rfl
  have hFiveLeSix : G^[5] g ≤ G^[6] g := iterate_le_iterate hB hG (by norm_num) le_rfl
  obtain ⟨H₂, hH₂⟩ : ∃ X : ℝ, X = (G^[99] (G^[3] g) : ℕ) * (1 + (G^[3] g : ℕ) * (1 + H)) :=
    ⟨_, rfl⟩
  rw [← hH₂] at hDegAux4 hTargetBound3
  have hHTwoNonneg : 0 ≤ H₂ := hH₂ ▸ nat_mul_one_add_nonneg hH₁
  have hHeightPTwo : height2 P ≤ H₂ := hH₂ ▸ hHeight.trans (le_mul_one_add (one_le_iterate_pos hB hG _ (by norm_num)) hH₁)
  have hSplitData := hApproximation11 G hG hSizeAux F K P t y r basisData4.D (G^[6] g) (P.natDegree * P.discr.natDegree) H₂ hM
    hDNe (degreeLe_of_le6 hIndexWeightEq hPowMono3) hHeightPTwo hHTwoNonneg hΔ (hδ.trans hFiveLeSix)
        (hr.trans (hδ.trans hFiveLeSix)) hProductEstimate6 hDegAux4 hTargetBound3
  obtain ⟨a, ha⟩ : ∃ a, a = (G^[6] g + 2) ^ 9 + 6 := ⟨_, rfl⟩
  obtain ⟨g₃, hg₃⟩ : ∃ x, x = G^[(G^[6] g + 2) ^ 9] (G^[6] g) := ⟨_, rfl⟩
  rw [← hg₃] at hSplitData
  have hgThreeIterate : g₃ = G^[a] g := by rw [hg₃, ha, Function.iterate_add_apply]
  have haIterateLe : a ≤ G^[9] g := ha ▸ add_le_iterate_succ3 hB hG
    (pow_le_iterate_succ4 hB hG
      (add_le_iterate_succ3 hB hG le_rfl (const_le_iterate_three hB hG g (by norm_num) (by norm_num)))
      (const_le_iterate_three hB hG g (by norm_num) (by norm_num)))
    (const_le_iterate_three hB hG g (by norm_num) (by norm_num))
  have hPowSeven2 : 7 ≤ a := by
    have : 1 ≤ (G^[6] g + 2) ^ 9 := Nat.one_le_pow _ _ (by omega)
    omega
  have hIterateBound5 : G^[7] g ≤ g₃ := hgThreeIterate ▸ iterate_le_iterate hB hG hPowSeven2 le_rfl
  obtain ⟨H₃, hHMono⟩ : ∃ X : ℝ, X = (g₃ : ℝ) * (1 + H₂) := ⟨_, rfl⟩
  rw [← hHMono] at hSplitData
  have hHThreeNonneg : 0 ≤ H₃ := hHMono ▸ nat_mul_one_add_nonneg hHTwoNonneg
  have hgThreeOneLe : 1 ≤ g₃ := (one_le_iterate_pos hB hG g (by norm_num : 0 < 7)).trans hIterateBound5
  have hHeightPThree : height2 P ≤ H₃ := hHMono ▸ hHeightPTwo.trans (le_mul_one_add hgThreeOneLe hHTwoNonneg)
  have hIterThreeLeGThree : G^[3] g ≤ g₃ := (iterate_le_iterate hB hG (by norm_num) le_rfl).trans hIterateBound5
  have hSp := hSpan4 G G^[99] hlift F K P t y e g₃ H₃ (Fin P.natDegree × Fin (2 * P.discr.natDegree))
    (fun p => poleClearingOperator basisData4.D t r P.natDegree (P.natDegree * P.discr.natDegree)
      (t ^ (p.2 : ℕ) * y ^ (p.1 : ℕ) / aeval t P.discr)) hK hM hMon (degreeLe_of_le6 hIndexWeightEq hIterThreeLeGThree) hHeightPThree
    (he.trans hIterThreeLeGThree) (by
      simp only [Fintype.card_prod, Fintype.card_fin]
      exact (mul_le_iterate_succ3 hB hG (le_iterate_mono hB hG hn (by norm_num))
        (mul_le_iterate_succ3 hB hG (const_le_iterate_three hB hG g (by norm_num) (by norm_num)) hδ)).trans hIterateBound5)
    hinf hrep (fun p => ⟨hInt _ (C (X ^ (p.2 : ℕ)) * X ^ (p.1 : ℕ)) (by
        rw [mul_div_cancel₀ _ hDiscNe, eval₂_mul, eval₂_C, eval₂_X_pow]
        simp), hSplitData _ _ p.2.2 p.1.2⟩)
    (fun x hx => by
      obtain ⟨A, c, hx⟩ := hKeyIneq x hx
      refine ⟨A, fun p => c p.1 p.2, ?_⟩
      rw [hx, Fintype.sum_prod_type]
      congr 1
      rw [Finset.sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_range])
  choose s hs using hSp
  have hPowBound8 : ∀ j < P.natDegree,
      IsIntegral (Algebra.adjoin F {t⁻¹}) (y ^ j / t ^ (e * P.natDegree)) := by
    intro j hj
    obtain ⟨k, hk⟩ : ∃ k, e * P.natDegree = e * j + k :=
      ⟨_, (Nat.add_sub_cancel' (Nat.mul_le_mul_left e hj.le)).symm⟩
    have hinv : IsIntegral (Algebra.adjoin F {t⁻¹}) t⁻¹ :=
      isIntegral_algebraMap (R := Algebra.adjoin F {t⁻¹}) (A := K)
        (x := ⟨t⁻¹, Algebra.self_mem_adjoin_singleton F _⟩)
    have heq : y ^ j / t ^ (e * P.natDegree) = (y / t ^ e) ^ j * t⁻¹ ^ k := by
      rw [hk, pow_add, pow_mul, div_pow, inv_pow]
      field_simp
    rw [heq]
    exact (hinf.pow j).mul (hinv.pow k)
  obtain ⟨𝓑, hBasis10, hint, hBasisAux3, hdl, hOmega2, hOmegaMem10⟩ :=
    hReduced hRE F K P t y (e * P.natDegree) s hK hM hMon hPowBound8
      (fun d _ => ⟨fun b hb => ((hs d).2.1 b hb).1, (hs d).2.2⟩)
  subst hBasis10
  have hDStep : e * P.natDegree ≤ G^[4] g :=
    mul_le_iterate_succ3 hB hG he hn
  obtain ⟨g₄, hg₄⟩ : ∃ x, x = G^[99] (g₃ + e * P.natDegree) := ⟨_, rfl⟩
  have hgFourLower : g₃ + e * P.natDegree ≤ g₄ := hg₄ ▸ le_iterate_self hB hG _ _
  obtain ⟨H₄, hH34⟩ : ∃ X : ℝ, X = (g₄ : ℝ) * (1 + H₃) := ⟨_, rfl⟩
  have hHFourNonneg : 0 ≤ H₄ := hH34 ▸ nat_mul_one_add_nonneg hHThreeNonneg
  have hgFourOneLe : 1 ≤ g₄ := hgThreeOneLe.trans (le_of_add_le_left hgFourLower)
  have hHeightPFour : height2 P ≤ H₄ := hH34 ▸ hHeightPThree.trans (le_mul_one_add hgFourOneLe hHThreeNonneg)
  have hIterThreeLeGFour : G^[3] g ≤ g₄ := hIterThreeLeGThree.trans (le_of_add_le_left hgFourLower)
  have hRSFour := (hRS G G^[99] hlift F K 𝓑 P y g₄ H₄ hK hM hMon (degreeLe_of_le6 hIndexWeightEq hIterThreeLeGFour) hHeightPFour
    (fun l => (hdl l).trans (le_of_add_le_right hgFourLower))).1
  obtain ⟨gFive, hIterateAux⟩ : ∃ x, x = G^[99] g₄ := ⟨_, rfl⟩
  obtain ⟨heightFive, hHFiveDef⟩ : ∃ X : ℝ, X = (gFive : ℝ) * (1 + H₄) := ⟨_, rfl⟩
  rw [← hIterateAux, ← hHFiveDef] at hRSFour
  have hgFourLeFive : g₄ ≤ gFive := hIterateAux ▸ le_iterate_self hB hG _ _
  have hHFiveNonneg : 0 ≤ heightFive := hHFiveDef ▸ nat_mul_one_add_nonneg hHFourNonneg
  have hgFiveOneLe : 1 ≤ gFive := hgFourOneLe.trans hgFourLeFive
  have hHeightPFive : height2 P ≤ heightFive := hHFiveDef ▸ hHeightPFour.trans (le_mul_one_add hgFiveOneLe hHFourNonneg)
  have hOmegaCompatible : ∀ l, DegreeCompatible F 𝓑.t y gFive heightFive (𝓑.ω l) := by
    intro l
    by_cases hl : l = 0
    · rw [hl, hOmega2]
      exact degreeCompatible_one hHFiveNonneg
    · obtain ⟨b, hb, heq⟩ := hOmegaMem10 l hl
      rw [heq]
      have hPointwiseLe : G^[99] (g₃ + 𝓑.d l) ≤ g₄ :=
        hg₄ ▸ iterate_le_iterate hB hG le_rfl (Nat.add_le_add_left (hdl l) _)
      exact hRSFour b (degree_compatible_mono ((hs _).2.1 b hb).2 hPointwiseLe (hH34 ▸ nat_mul_one_add_mono
          hPointwiseLe le_rfl hHThreeNonneg))
  have hRSFive := (hRS G G^[99] hlift F K 𝓑 P y gFive heightFive hK hM hMon
    (degreeLe_of_le6 hIndexWeightEq (hIterThreeLeGFour.trans hgFourLeFive)) hHeightPFive
    (fun l => ((hdl l).trans (le_of_add_le_right hgFourLower)).trans hgFourLeFive)).2 hOmegaCompatible
  obtain ⟨hSixth, hgIterate⟩ : ∃ x, x = G^[99] gFive := ⟨_, rfl⟩
  obtain ⟨heightSix, hHSixDef⟩ : ∃ X : ℝ, X = (hSixth : ℝ) * (1 + heightFive) := ⟨_, rfl⟩
  rw [← hgIterate, ← hHSixDef] at hRSFive
  have hgFiveLeSix : gFive ≤ hSixth := hgIterate ▸ le_iterate_self hB hG _ _
  have hHFiveLeSix : heightFive ≤ heightSix := hHSixDef ▸ le_mul_one_add (hgFiveOneLe.trans hgFiveLeSix) hHFiveNonneg
  have hIndexJ : ∀ x k, x ≤ G^[a + k] g → k ≤ 307 → x ≤ jump2 G g := by
    intro x k hx hk
    have hk' : k ≤ G^[9] g := const_le_iterate_three hB hG g (hk.trans (by norm_num)) (by norm_num)
    have hak : a + k ≤ G^[99] g :=
      le_iterate_mono hB hG (add_le_iterate_succ3 hB hG haIterateLe hk') (by norm_num)
    exact hx.trans (iterate_le_iterate hB hG hak le_rfl)
  have hc₁ : G^[3] g ≤ G^[a] g := iterate_le_iterate hB hG (by omega) le_rfl
  have hc₂ : G^[99] (G^[3] g) * (1 + G^[3] g) ≤ G^[a + 103] g :=
    mul_le_iterate_succ3 hB hG (le_iterate_mono hB hG (iterate_comp_le hB hG 99 (le_refl (G^[3] g)))
      (by omega)) (le_iterate_mono hB hG (one_add_le_iterate_succ hB hG hc₁ (by omega)) (by omega))
  have hc₃ : g₃ * (1 + G^[99] (G^[3] g) * (1 + G^[3] g)) ≤ G^[a + 105] g :=
    mul_le_iterate_succ3 hB hG (le_iterate_mono hB hG hgThreeIterate.le (by omega))
      (one_add_le_iterate_succ hB hG hc₂ (by omega))
  have hgFourIterateLe : g₄ ≤ G^[a + 106] g := by
    rw [hg₄]
    refine le_iterate_mono hB hG (iterate_comp_le hB hG 99 (add_le_iterate_succ3 hB hG hgThreeIterate.le
      (le_iterate_mono hB hG hDStep (by omega)))) (by omega)
  have hc₄ : g₄ * (1 + g₃ * (1 + G^[99] (G^[3] g) * (1 + G^[3] g))) ≤ G^[a + 107] g :=
    mul_le_iterate_succ3 hB hG hgFourIterateLe (le_iterate_mono hB hG (one_add_le_iterate_succ hB hG hc₃ (by omega)) (by omega))
  have hgFiveIterateLe : gFive ≤ G^[a + 206] g := by
    rw [hIterateAux]
    exact le_iterate_mono hB hG (iterate_comp_le hB hG 99 hgFourIterateLe) (by omega)
  have hBadCard4 : gFive * (1 + g₄ * (1 + g₃ * (1 + G^[99] (G^[3] g) * (1 + G^[3] g)))) ≤ G^[a + 207] g :=
    mul_le_iterate_succ3 hB hG hgFiveIterateLe (le_iterate_mono hB hG (one_add_le_iterate_succ hB hG hc₄ (by omega)) (by omega))
  have hgSixIterateLe : hSixth ≤ G^[a + 306] g := by
    rw [hgIterate]
    exact le_iterate_mono hB hG (iterate_comp_le hB hG 99 hgFiveIterateLe) (by omega)
  have hC6 : hSixth * (1 + gFive * (1 + g₄ * (1 + g₃ * (1 + G^[99] (G^[3] g) * (1 + G^[3] g))))) ≤
      G^[a + 307] g :=
    mul_le_iterate_succ3 hB hG hgSixIterateLe (le_iterate_mono hB hG (one_add_le_iterate_succ hB hG hBadCard4 (by omega)) (by omega))
  have hHEstimate : heightSix ≤ ((hSixth * (1 + gFive * (1 + g₄ * (1 + g₃ * (1 + G^[99] (G^[3] g) * (1 + G^[3] g))))) :
      ℕ) : ℝ) * (1 + H) := by
    rw [hHSixDef]; refine mul_one_add_le_cast_mul hH ?_
    rw [hHFiveDef]; refine mul_one_add_le_cast_mul hH ?_
    rw [hH34]; refine mul_one_add_le_cast_mul hH ?_
    rw [hHMono]; refine mul_one_add_le_cast_mul hH ?_
    rw [hH₂]; exact mul_one_add_le_cast_mul hH le_rfl
  have hHAux5 : heightSix ≤ (jump2 G g : ℝ) * (1 + H) :=
    hHEstimate.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hIndexJ _ _ hC6 le_rfl) (by linarith))
  have hgStep : hSixth ≤ jump2 G g := hIndexJ _ _ hgSixIterateLe (by norm_num)
  have hcard : Fintype.card 𝓑.Index2 ≤ P.natDegree * (e * P.natDegree) := by
    have hm : 𝓑.m + 1 = P.natDegree := by
      rw [hM.natDegree_eq, Module.finrank_eq_card_basis 𝓑.ω, Fintype.card_fin]
    rw [Fintype.card_sigma]
    calc ∑ l, Fintype.card (Fin (𝓑.d l - 1)) ≤ ∑ _l : Fin (𝓑.m + 1), e * P.natDegree :=
          Finset.sum_le_sum fun l _ => by
            rw [Fintype.card_fin]
            exact (Nat.sub_le _ _).trans (hdl l)
      _ = (𝓑.m + 1) * (e * P.natDegree) := by simp
      _ = P.natDegree * (e * P.natDegree) := by rw [hm]
  refine ⟨𝓑, rfl, hint, hBasisAux3, hcard.trans (hIndexJ _ 0 ?_ (by norm_num)),
    fun l => (hdl l).trans (hIndexJ _ 0 (le_iterate_mono hB hG hDStep (by omega)) (by norm_num)),
    fun l => ⟨degree_compatible_mono (hOmegaCompatible l) ((hgFiveLeSix.trans hgStep)) (hHFiveLeSix.trans hHAux5),
      degree_compatible_mono (hRSFive.1 l) hgStep hHAux5⟩, fun l l' b j => (hRSFive.2 l l' b j).trans hHAux5⟩
  exact le_iterate_mono hB hG
    (mul_le_iterate_succ3 hB hG (le_iterate_mono hB hG hn (by norm_num)) hDStep) (by omega)

end ArithmeticResults.Curves2
