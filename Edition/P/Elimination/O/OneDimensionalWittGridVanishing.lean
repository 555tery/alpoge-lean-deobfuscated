/- Reading edition
Combines lowest-layer elimination, derivative bounds for ideal powers, and lowest-layer
grid vanishing to prove the one-dimensional Witt grid theorem.
-/

import P.Elimination.W.WittEliminationAndGridExtensionAssembly

open MvPolynomial Finsupp
noncomputable section
namespace ArithmeticCore.PolynomialElimination
open AuxiliaryTheory.CoordinateModels.WittPolynomials

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}

private theorem eq_zero_of_weight_zero_translate {Q : CoordPolynomial K (constantDepth 1 n)} {y :
    CoordinateFamily p (Fin 1) K} {θ : ℝ} (hθ : 0 < θ)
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
  rw [D_zero, Module.End.one_apply, hC, ev, aeval_C, Algebra.algebraMap_self, RingHom.id_apply] at h0
  rw [hC, h0, C_0]

private theorem pow_mem_weight_at_most {ι : Type} {dep : ι → ℕ} {Q : CoordPolynomial K dep} {γ : ℝ} (h :
    Q ∈ weightAtMost p dep K 1 γ) {k : ℕ}
    (hk : 1 ≤ k) : Q ^ k ∈ weightAtMost p dep K 1 (k * γ) := by
  induction k, hk using Nat.le_induction with
  | base => simpa using h
  | succ k _ ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact mul_mem_weightAtMost ih h

private theorem pow_mem_weight_above {ι : Type} {dep : ι → ℕ} {Q : CoordPolynomial K dep} {θ : ℝ} (h :
    Q ∈ weightAbove p dep K 1 θ) {k : ℕ}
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
  have hDeltaLeGamma : δ ≤ γ := by
    have h1 : x ≤ N * x := le_mul_of_one_le_left hx0 (by rw [hN]; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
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
    fibreInterpInt p K 1 m (Q ^ i) γ δ e (pow_ne_zero _ hQNonneg) hQi hδ1 hDeltaLeGamma hGammaSuccLeEDelta hp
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
