/- Reading edition
Constructs coefficient slices commuting with translation in one Witt coordinate and
combines weight estimates with interpolation hypotheses to establish a univariate grid
criterion.
-/

import P.Elimination.W.WittEliminationReductionFramework

section

open MvPolynomial Finsupp
noncomputable section
namespace ArithmeticCore.PolynomialElimination
open AuxiliaryTheory.CoordinateModels.WittPolynomials

section
variable {d n : ℕ}

private theorem retarget_coord_injective (l : Fin d) : Function.Injective (embedWittCoord (n := n) l) := by
  rintro ⟨⟨i, j⟩, hu⟩ ⟨⟨i', j'⟩, hWitness⟩ h
  have hj : j = j' := congrArg (fun v : CoordIndex (constantDepth d n) => v.1.2) h
  have hi : i = i' := Subsingleton.elim _ _
  subst hi hj
  rfl

private theorem add_retarget_index_injective (l : Fin d) (b : WittMultiIndex (constantDepth d n)) :
    Function.Injective fun I : WittMultiIndex (constantDepth 1 n) => b + mapDomain (embedWittCoord l) I :=
  (add_right_injective b).comp (mapDomain_injective (retarget_coord_injective l))

private theorem retarget_index_eq_zero_off_slot {l : Fin d} (I : WittMultiIndex (constantDepth 1 n)) {v : CoordIndex (constantDepth d n)}
    (hWitness : v.1.1 ≠ l) :
    mapDomain (embedWittCoord l) I v = 0 :=
  mapDomain_of_notMem_range _ _ fun ⟨_, hu⟩ => hWitness (hu ▸ rfl)

private theorem add_retarget_eq_iff {l : Fin d} {e b : WittMultiIndex (constantDepth d n)}
    (he : ∀ v ∈ e.support, v.1.1 ≠ l)
    (hb : ∀ v ∈ b.support, v.1.1 ≠ l) {I J : WittMultiIndex (constantDepth 1 n)} :
    e + mapDomain (embedWittCoord l) J = b + mapDomain (embedWittCoord l) I ↔ e = b ∧ J = I := by
  refine ⟨fun h => ?_, fun ⟨h₁, h₂⟩ => h₁ ▸ h₂ ▸ rfl⟩
  have off : ∀ {a : WittMultiIndex (constantDepth d n)}, (∀ v ∈ a.support, v.1.1 ≠ l) → ∀ u, a (embedWittCoord l u) = 0 :=
    fun {a} ha u => notMem_support_iff.1 fun hu => ha _ hu rfl
  have hJEqI : J = I := by
    ext u
    have := DFunLike.congr_fun h (embedWittCoord l u)
    simpa [off he u, off hb u, mapDomain_apply_of_injective (retarget_coord_injective l)] using this
  subst hJEqI
  exact ⟨add_right_cancel h, rfl⟩

end

section
variable {d n : ℕ}

private theorem coeff_monomial_mul_retarget {K : Type} [Field K] {l : Fin d} {e b : WittMultiIndex (constantDepth d n)}
    (he : ∀ v ∈ e.support, v.1.1 ≠ l) (hb : ∀ v ∈ b.support, v.1.1 ≠ l) (r : K) (R : CoordPolynomial K (constantDepth 1 n))
    (I : WittMultiIndex (constantDepth 1 n)) :
    (monomial e r * rename (embedWittCoord l) R).coeff (b + mapDomain (embedWittCoord l) I) =
      if e = b then r * R.coeff I else 0 := by
  conv_lhs => rw [R.as_sum]
  simp only [map_sum, rename_monomial, Finset.mul_sum, monomial_mul_monomial, coeff_sum,
      coeff_monomial,
    add_retarget_eq_iff he hb]
  by_cases hEqB : e = b
  · simp only [hEqB, true_and, ite_true]
    rw [Finset.sum_ite_eq']
    split_ifs with hI
    · rfl
    · rw [MvPolynomial.notMem_support_iff.1 hI, mul_zero]
  · simp [hEqB]

private theorem index_eq_off_slot_add_retarget (l : Fin d) (a : WittMultiIndex (constantDepth d n)) :
    a = a.filter (fun v => v.1.1 ≠ l) +
      mapDomain (embedWittCoord l) (comapDomain (embedWittCoord l) a (retarget_coord_injective l).injOn) := by
  ext v
  rw [Finsupp.add_apply, filter_apply]
  by_cases hWitness : v.1.1 = l
  · let u : CoordIndex (constantDepth 1 n) := ⟨(0, v.1.2), v.2⟩
    have hvu : embedWittCoord l u = v := by
      obtain ⟨⟨i, j⟩, h⟩ := v
      dsimp only at hWitness
      subst hWitness
      rfl
    simp only [hWitness, ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
    rw [← hvu, mapDomain_apply_of_injective (retarget_coord_injective l), comapDomain_apply]
  · simp only [hWitness, ne_eq, not_false_eq_true, ↓reduceIte]
    rw [retarget_index_eq_zero_off_slot _ hWitness, add_zero]

end

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {d n : ℕ}

private theorem translate_single_X_off_slot {l : Fin d} (z : ℤ) {v : CoordIndex (constantDepth d n)} (hWitness : v.1.1 ≠ l) :
    translateWitt _ K (integerWittPoint p K (Pi.single l z)) (X v) = X v := by
  rw [translateWitt, ev_X, Pi.add_apply, CoordinateFamily.map_integer_family, integerWittPoint, Pi.single_eq_of_ne hWitness, Int.cast_zero, zero_add, wittVariables,
    WittVector.coeff_mk]
  split_ifs with h
  · rfl
  · exact absurd v.2 h

private theorem translate_single_monomial_off_slot {l : Fin d} (z : ℤ) {e : WittMultiIndex (constantDepth d n)}
    (he : ∀ v ∈ e.support, v.1.1 ≠ l)
    (r : K) : translateWitt _ K (integerWittPoint p K (Pi.single l z)) (monomial e r) = monomial e r := by
  rw [monomial_eq, map_mul, ← algebraMap_eq, AlgHom.commutes, map_finsuppProd]
  congr 1
  exact Finsupp.prod_congr fun v hWitness => by rw [map_pow, translate_single_X_off_slot z (he v hWitness)]

private theorem translate_single_rename_retarget (l : Fin d) (z : ℤ) (R : CoordPolynomial K (constantDepth 1 n)) :
    translateWitt _ K (integerWittPoint p K (Pi.single l z)) (rename (embedWittCoord l) R) =
      rename (embedWittCoord l) (translateWitt _ K (integerWittPoint p K fun _ => z) R) := by
  have key : (translateWitt (constantDepth d n) K (integerWittPoint p K (Pi.single l z))).comp (rename (embedWittCoord (n := n) l)) =
      (rename (embedWittCoord (n := n) l)).comp (translateWitt (constantDepth 1 n) K (integerWittPoint p K fun _ => z)) := by
    refine algHom_ext fun u => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, translateWitt, translateWitt, ev_X, ev_X]
    have hw : WittVector.map (rename (embedWittCoord (n := n) l) :
        CoordPolynomial K (constantDepth 1 n) →ₐ[K] CoordPolynomial K (constantDepth d n)).toRingHom
        ((CoordinateFamily.map (C : K →+* CoordPolynomial K (constantDepth 1 n)) (integerWittPoint p K fun _ => z) + wittVariables p (constantDepth 1 n) K :
            CoordinateFamily p (Fin 1) _) u.1.1) =
        (CoordinateFamily.map (C : K →+* CoordPolynomial K (constantDepth d n)) (integerWittPoint p K (Pi.single l z)) + wittVariables p (constantDepth d n) K :
            CoordinateFamily p (Fin d) _) l := by
      rw [Pi.add_apply, Pi.add_apply, map_add, CoordinateFamily.map_integer_family, CoordinateFamily.map_integer_family, integerWittPoint, integerWittPoint, map_intCast,
          Pi.single_eq_same]
      congr 1
      refine WittVector.ext fun j => ?_
      rw [WittVector.map_coeff, wittVariables, wittVariables, WittVector.coeff_mk, WittVector.coeff_mk]
      split_ifs with h
      · exact rename_X (embedWittCoord l) _
      · exact map_zero (rename (embedWittCoord (n := n) l))
    exact (congrArg (fun w => WittVector.coeff w u.1.2) hw).symm.trans (WittVector.map_coeff _ _ _)
  exact DFunLike.congr_fun key R

end

theorem sliceCommutesWithTranslation : TranslationCompatibleCoeffSlice := by
  intro p _ K _ d n l b hb
  let c : CoordPolynomial K (constantDepth d n) →ₗ[K] CoordPolynomial K (constantDepth 1 n) :=
    (AddMonoidAlgebra.coeffLinearEquiv K).symm.toLinearMap ∘ₗ
      Finsupp.lcomapDomain (fun I : WittMultiIndex (constantDepth 1 n) => b + mapDomain (embedWittCoord l) I)
          (add_retarget_index_injective l b) ∘ₗ
        (AddMonoidAlgebra.coeffLinearEquiv K).toLinearMap
  refine ⟨c, fun Q I => rfl, fun Q z => ?_⟩
  have hc : ∀ (e : WittMultiIndex (constantDepth d n)), (∀ v ∈ e.support, v.1.1 ≠ l) → ∀ (r : K) (R : CoordPolynomial K (constantDepth 1 n)),
      c (monomial e r * rename (embedWittCoord l) R) =
        if e = b then r • R else 0 := by
    intro e he r R
    refine MvPolynomial.ext _ _ fun I => ?_
    change (monomial e r * rename (embedWittCoord l) R).coeff (b + mapDomain (embedWittCoord l) I) = _
    rw [coeff_monomial_mul_retarget he hb]
    split_ifs
    · rw [coeff_smul, smul_eq_mul]
    · rfl
  induction Q using MvPolynomial.induction_on' with
  | monomial a r =>
    have ha := index_eq_off_slot_add_retarget l a
    have hoff : ∀ v ∈ (a.filter fun v => v.1.1 ≠ l).support, v.1.1 ≠ l := by
      intro v hWitness
      rw [support_filter, Finset.mem_filter] at hWitness
      exact hWitness.2
    have hMonomialSplit : monomial a r = monomial (a.filter fun v => v.1.1 ≠ l) r *
        rename (embedWittCoord l) (monomial (comapDomain (embedWittCoord l) a (retarget_coord_injective l).injOn)
            1) := by
      rw [rename_monomial, monomial_mul_monomial, mul_one, ← ha]
    rw [hMonomialSplit, map_mul, translate_single_monomial_off_slot z hoff, translate_single_rename_retarget, hc _ hoff, hc _ hoff]
    split_ifs
    · rw [map_smul]
    · rw [map_zero]
  | add Q R hQ hR => rw [map_add, map_add, hQ, hR, map_add, map_add]

end ArithmeticCore.PolynomialElimination

end

end

section

open MvPolynomial Finsupp
noncomputable section
namespace ArithmeticCore.PolynomialElimination
open AuxiliaryTheory.CoordinateModels.WittPolynomials

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}

private theorem eq_zero_of_weight_zero_translate {Q : CoordPolynomial K (constantDepth 1 n)} {y : CoordinateFamily p (Fin 1) K} {θ : ℝ}
    (hθ : 0 < θ)
    (hQ : Q ∈ weightAtMost p _ K 1 0) (hy : Q ∈ translatedWeightAbove _ K y 1 θ) : Q = 0 := by
  have hC : Q = C (Q.coeff 0) := by
    refine totalDegree_eq_zero_iff_eq_C.1 ((totalDegree_eq_zero_iff _ _).2 fun a ha v => ?_)
    by_contra hWitness
    have h1 := mem_weightAtMost_iff.1 hQ a ha
    have h2 : (a v : ℝ) * coordWeight p v ≤ indexWeight p 1 a := by
      rw [indexWeight, Finsupp.weight_apply, Finsupp.sum]
      have hmem : v ∈ a.support := Finsupp.mem_support_iff.2 hWitness
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum
        (f := fun i => a i • ((1 : Fin 1 → ℝ) i.1.1 * coordWeight p i)) (fun i _ => ?_) hmem)
      · simp [nsmul_eq_mul]
      · exact nsmul_nonneg (by simpa using (coord_weight_pos (p := p) i).le) _
    have h3 : 0 < (a v : ℝ) * coordWeight p v :=
      mul_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hWitness)) (coord_weight_pos v)
    linarith
  have h0 := (mem_vanishing_iff_ev_diff_eq_zero.1 hy) 0 (by simpa [indexWeight] using hθ.le)
  rw [D_zero, Module.End.one_apply, hC, ev, aeval_C, Algebra.algebraMap_self,
      RingHom.id_apply] at h0
  rw [hC, h0, C_0]

private theorem pow_mem_weight_at_most {ι : Type} {dep : ι → ℕ} {Q : CoordPolynomial K dep} {γ : ℝ}
    (h : Q ∈ weightAtMost p dep K 1 γ) {k : ℕ}
    (hk : 1 ≤ k) : Q ^ k ∈ weightAtMost p dep K 1 (k * γ) := by
  induction k, hk using Nat.le_induction with
  | base => simpa using h
  | succ k _ ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact mul_mem_weightAtMost ih h

private theorem pow_mem_weight_above {ι : Type} {dep : ι → ℕ} {Q : CoordPolynomial K dep} {θ : ℝ}
    (h : Q ∈ weightAbove p dep K 1 θ) {k : ℕ}
    (hk : 1 ≤ k) : Q ^ k ∈ weightAbove p dep K 1 (k * θ) := by
  induction k, hk using Nat.le_induction with
  | base => simpa using h
  | succ k _ ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact mul_mem_weight_gt_of_gt_ge ih (mem_weightedDegGeOne.2 fun a ha => (mem_weight_gt_iff.1 h a ha).le)

theorem oneSlotZeroCriterion : UnivariateGridOfBasePower := by
  intro fibreInterpInt hI hL n M p _ hB K _ _ _ θ Q hθ hQ hQAux
  have hg0 : ∀ i, (0 : ℤ) ≤ (0 : Fin 1 → ℤ) i ∧ (0 : Fin 1 → ℤ) i ≤ gridBound 1 n M := fun _ =>
    ⟨le_rfl, Nat.cast_nonneg _⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : IsEmpty (CoordIndex (constantDepth 1 0)) := ⟨fun v => Nat.not_lt_zero _ v.2⟩
    refine eq_zero_of_weight_zero_translate hθ (mem_weightAtMost_iff.2 fun a _ => ?_) (hQAux 0 hg0)
    rw [Subsingleton.elim a 0]
    simp [indexWeight]
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · exact eq_zero_of_weight_zero_translate hθ (by simpa using hQ) (hQAux 0 hg0)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  by_contra hQNonneg
  set N : ℝ := 2 * ((m : ℝ) + 1) with hN
  have hNPos : 0 < N := by positivity
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  obtain ⟨i, hi⟩ : ∃ i : ℕ, N * M + 3 ≤ i * θ / N := by
    refine ⟨⌈(N * M + 3) * N / θ⌉₊, ?_⟩
    rw [le_div_iff₀ hNPos, ← div_le_iff₀ hθ]
    exact Nat.le_ceil _
  set x : ℝ := i * θ / N with hx
  have hNxEq : N * x = i * θ := by rw [hx]; field_simp
  have hx0 : 0 ≤ x := by linarith [show (0 : ℝ) ≤ N * M by positivity]
  have hi1 : 1 ≤ i := by
    by_contra h
    have : i = 0 := by omega
    rw [hx, this] at hi
    simp at hi
    linarith [show (0 : ℝ) ≤ N * M by positivity]
  set δ := ⌊x⌋₊ with hδ
  set γ := ⌈(M : ℝ) * (i * θ)⌉₊ with hγ
  obtain ⟨e, he⟩ : ∃ e, e = 2 * (m + 1) * M + 1 := ⟨_, rfl⟩
  have heR : (e : ℝ) = N * M + 1 := by rw [he, hN]; push_cast; ring
  have hDeltaLeX : (δ : ℝ) ≤ x := Nat.floor_le hx0
  have hSubOneLtDelta : x - 1 < δ := Nat.sub_one_lt_floor x
  have hMulLeGamma : (M : ℝ) * (i * θ) ≤ γ := Nat.le_ceil _
  have hGammaLtAddOne : (γ : ℝ) < M * (i * θ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hδ1 : 0 < δ := Nat.le_floor (by push_cast; linarith [show (0 : ℝ) ≤ N * M by positivity])
  have hUpper8 : δ ≤ γ := by
    have h1 : x ≤ N * x := le_mul_of_one_le_left hx0
        (by rw [hN]; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
    have h2 : i * θ ≤ (M : ℝ) * (i * θ) := le_mul_of_one_le_left (by positivity) hM1
    exact_mod_cast hDeltaLeX.trans (h1.trans (hNxEq.le.trans (h2.trans hMulLeGamma)))
  have hGammaSuccLeEDelta : γ + 1 ≤ e * δ := by
    have h1 : (e : ℝ) * (x - 1) < e * δ := mul_lt_mul_of_pos_left hSubOneLtDelta (by rw [heR]; positivity)
    have h2 : (e : ℝ) * (x - 1) = M * (i * θ) + x - (N * M + 1) := by rw [heR, ← hNxEq]; ring
    have : ((γ + 1 : ℕ) : ℝ) < (e * δ : ℕ) := by push_cast; linarith
    exact_mod_cast this.le
  have hBe : gridBound 1 (m + 1) M = m.factorial * e ^ (m + 1) := by simp [gridBound, he]
  have hp : (1 * m).factorial * e ^ (1 * m) ≤ p := by
    rw [one_mul]
    refine le_trans ?_ (hBe ▸ hB).le
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
  have hQi : Q ^ i ∈ weightAtMost p _ K 1 (γ : ℝ) := by
    refine mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 (pow_mem_weight_at_most hQ hi1) a ha).trans ?_
    calc (i : ℝ) * (M * θ) = M * (i * θ) := by ring
      _ ≤ γ := hMulLeGamma
  obtain ⟨ρ, R, hρ, hRBound, hRs, hMemR, hDegR⟩ :=
    fibreInterpInt p K 1 m (Q ^ i) γ δ e (pow_ne_zero _ hQNonneg) hQi hδ1 hUpper8 hGammaSuccLeEDelta hp
  refine hRBound (hL p K m (gridBound 1 (m + 1) M) (ρ * δ) R hB (by positivity) hRs ?_ fun ω hω => ?_)
  · refine mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 hDegR a ha).trans ?_
    have hGammaLeEDelta : γ ≤ e * δ := by omega
    have : γ * (1 * m).factorial * e ^ (1 * m) * ρ ≤ gridBound 1 (m + 1) M * (ρ * δ) := by
      rw [hBe, one_mul]
      calc γ * m.factorial * e ^ m * ρ ≤ e * δ * m.factorial * e ^ m * ρ := by gcongr
        _ = m.factorial * e ^ (m + 1) * (ρ * δ) := by ring
    exact_mod_cast this
  ·
    set q := RingHom.ker (ev K (constantDepth 1 (m + 1)) (integerWittPoint p K ω)) with hq
    have hQPowMem : Q ^ i ∈ translatedWeightAbove _ K (integerWittPoint p K ω) 1 (i * θ) := by
      refine Submodule.mem_comap.2 ?_
      rw [AlgHom.toLinearMap_apply, map_pow]
      exact pow_mem_weight_above (Submodule.mem_comap.1 (hQAux ω hω)) hi1
    have hQPowBound : ∀ c : ℝ, c ≤ i * θ → derivativeIdeal p c (Q ^ i) ≤ q := by
      intro c hc
      refine Ideal.span_le.2 ?_
      rintro _ ⟨I, hI, rfl⟩
      exact RingHom.mem_ker.2 ((mem_vanishing_iff_ev_diff_eq_zero.1 hQPowMem) I (hI.trans hc))
    have hc : ((2 * (((1 : ℕ) : ℝ) * m) + 1) * δ : ℝ) + δ ≤ i * θ := by
      have h1 := mul_le_mul_of_nonneg_left hDeltaLeX hNPos.le
      calc _ = N * δ := by rw [hN]; push_cast; ring
        _ ≤ N * x := h1
        _ = i * θ := hNxEq
    have hix := hI p K 1 (m + 1) q (Q ^ i) R _ δ ρ hρ (hQPowBound _ hc) hMemR
    exact mem_vanishing_iff_ev_diff_eq_zero.2 fun I hI' => RingHom.mem_ker.1 (hix I hI')

end ArithmeticCore.PolynomialElimination

end

end
