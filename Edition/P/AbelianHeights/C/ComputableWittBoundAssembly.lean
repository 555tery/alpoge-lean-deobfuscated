/- Reading edition
Combines weight and boundedness monotonicity lemmas with explicitly constructed computable
parameter bounds to assemble an effective computability theorem from intermediate
Witt-coordinate and polynomial estimates.
-/

module
public import P.AbelianHeights.C.ComputableAuxiliaryPolynomialHeightGap

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore

private theorem weight_at_most_mono27 {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type}
    [CommRing K] {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') : weightAtMost p dep K ω γ ≤ weightAtMost p dep K ω γ' :=
  fun _ hQ => mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 hQ a ha).trans h

private theorem null_mono_of_le3 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι κ φ : Type} (n : ℕ)
    {k k' : ℕ} (hk : k ≤ k') (r : CoordinateFamily p κ (CoordPolynomial K fun _ : ι => n)) (τ : ι → ℝ) {γ γ' : ℕ → ℝ}
    (hγ : ∀ j, γ j ≤ γ' j) (U : ℕ → φ → CoordPolynomial K fun _ : ι => n) :
    ∀ j, null p K n k r τ γ U j ≤ null p K n k' r τ γ' U j
  | 0 => le_rfl
  | j + 1 => by
    have hk' : weightAtMost p (fun _ : ι => n) K 1 k ≤ weightAtMost p (fun _ : ι => n) K 1 k' :=
      weight_at_most_mono27 (by exact_mod_cast hk)
    have h0 : relationSpace p K n k r ≤ relationSpace p K n k' r := by
      unfold relationSpace
      exact Submodule.map_mono (inf_le_inf_left _ (weight_at_most_mono27 (by exact_mod_cast hk)))
    have ih := null_mono_of_le3 p K n hk r τ hγ U j
    simp only [null]
    exact sup_le_sup ih (inf_le_inf (inf_le_inf hk' (weight_at_most_mono27 (hγ j)))
      (iInf_mono fun f => mul_le_mul' (sup_le_sup (sup_le_sup le_rfl h0) ih) hk'))

private theorem frobenius_lift_x_mem_weight_at_most_one2 (p : ℕ) [Fact p.Prime] {ι : Type} [Finite ι] (u : ι) :
    wittFrobeniusSubstitution p (fun _ : ι => 2) (PrimeCoordinates.PrimeFieldClosure p) (X u) ∈
      weightAtMost p (fun _ : ι => 2) (PrimeCoordinates.PrimeFieldClosure p) 1 1 := by
  classical
  have := Fintype.ofFinite ι
  have h := homogeneous_lift_exactWeight (p := p) (dep := fun _ : ι => 2) (K := PrimeCoordinates.PrimeFieldClosure p)
    (fun _ => by norm_num) (isHomogeneous_X (PrimeCoordinates.PrimeFieldClosure p) u)
  exact mem_weightAtMost_iff.2 fun a ha => by rw [mem_exactWeight_iff.1 h a ha]; norm_num

private theorem polynomialBound_X {ι : Type} (K Q : ℕ) (hK : 1 ≤ K) {J : ℝ} (hIndexJ : 0 ≤ J) (u : ι) :
    SmallHeight K Q J (X u : MvPolynomial ι ℤ) := by
  classical
  refine ⟨(totalDegree_X u).le.trans hK, fun m => ?_⟩
  rw [coeff_X]
  split_ifs <;> simpa [integerLogHeight] using hIndexJ

private theorem integer_log_height_le_of_abs_le {x : ℤ} {N : ℕ} (h : |x| ≤ N) : integerLogHeight x ≤ N := by
  have h1 : |(x : ℝ)| ≤ N := by rw [← Int.cast_abs]; exact_mod_cast h
  unfold integerLogHeight
  calc Real.log (max 1 |(x : ℝ)|) ≤ max 1 |(x : ℝ)| - 1 :=
        Real.log_le_sub_one_of_pos (lt_of_lt_of_le one_pos (le_max_left _ _))
    _ ≤ N := by
      rcases le_total 1 |(x : ℝ)| with h2 | h2
      · rw [max_eq_right h2]; linarith
      · rw [max_eq_left h2]; simp

private theorem isBounded_mono {ι : Type} [Fintype ι] [DecidableEq ι] {V : JacobianPresentation ι}
    {N N' : ℕ} (h : V.HasComplexityAtMost N) (hN : N ≤ N') : V.HasComplexityAtMost N' :=
  ⟨h.1.trans hN, fun i => ⟨(h.2.1 i).1.trans hN,
      fun a => ((h.2.1 i).2 a).trans (by exact_mod_cast hN)⟩,
    h.2.2.1.trans hN, fun a => (h.2.2.2 a).trans (by exact_mod_cast hN)⟩

private def effectiveSizeParam (T k₁ : ℕ → ℕ → ℕ) (N : ℕ) : ℕ := N + 1 + T N (N + 1) + k₁ N (N + 1)

private def effectiveStepBound (C₀ : ℕ → ℕ) (T k₁ : ℕ → ℕ → ℕ) (N n : ℕ) : ℕ :=
  (C₀ (effectiveSizeParam T k₁ N) + 1) * (n + 1) + 1

private def combinedParameterBound2 (T k₁ p₀ : ℕ → ℕ → ℕ) (C₀ p₁ : ℕ → ℕ) (k' : ℕ → ℕ → ℕ) (N n : ℕ) : ℕ :=
  N + k' (effectiveSizeParam T k₁ N) (effectiveStepBound C₀ T k₁ N n) + effectiveStepBound C₀ T k₁ N n + p₀ N (N + 1) +
    p₁ (effectiveSizeParam T k₁ N) + 2 * N + 2

private def effectiveHeightBound (B : ℕ → ℕ) (T k₁ p₀ : ℕ → ℕ → ℕ) (C₀ p₁ : ℕ → ℕ)
    (k' : ℕ → ℕ → ℕ) (N n : ℕ) : ℕ :=
  B (combinedParameterBound2 T k₁ p₀ C₀ p₁ k' N n) * (N + 1) + 1

private theorem effectiveHeightBound_computable {B : ℕ → ℕ} {T k₁ p₀ k' : ℕ → ℕ → ℕ}
    {C₀ p₁ : ℕ → ℕ} (modelInst : Computable B) (hTComputable : Computable₂ T) (hKBound14 : Computable₂ k₁)
    (hPrimeBound6 : Computable₂ p₀) (hConstantSpec : Computable C₀) (hPrimeSpec5 : Computable p₁) (hKPrimeComputable : Computable₂ k') :
    Computable₂ (effectiveHeightBound B T k₁ p₀ C₀ p₁ k') := by
  have hN : Computable fun q : ℕ × ℕ => q.1 := Computable.fst
  have hn : Computable fun q : ℕ × ℕ => q.2 := Computable.snd
  have hN1 : Computable fun q : ℕ × ℕ => q.1 + 1 := computable_nat_add hN (computable_nat_const 1)
  have hS : Computable fun q : ℕ × ℕ => effectiveSizeParam T k₁ q.1 :=
    computable_nat_add (computable_nat_add hN1 (hTComputable.comp hN hN1)) (hKBound14.comp hN hN1)
  have ha : Computable fun q : ℕ × ℕ => effectiveStepBound C₀ T k₁ q.1 q.2 :=
    computable_nat_add (computable_nat_mul (computable_nat_add (hConstantSpec.comp hS) (computable_nat_const 1)) (computable_nat_add hn (computable_nat_const 1))) (computable_nat_const 1)
  have hK : Computable fun q : ℕ × ℕ => combinedParameterBound2 T k₁ p₀ C₀ p₁ k' q.1 q.2 :=
    computable_nat_add (computable_nat_add (computable_nat_add (computable_nat_add (computable_nat_add (computable_nat_add hN (hKPrimeComputable.comp hS ha)) ha) (hPrimeBound6.comp hN hN1))
      (hPrimeSpec5.comp hS)) (computable_nat_mul (computable_nat_const 2) hN)) (computable_nat_const 2)
  exact computable_nat_add (computable_nat_mul (modelInst.comp hK) hN1) (computable_nat_const 1)

theorem computable_witt_bound : heightGapOfAuxiliary := by
  intro B modelInst hCApplied hGroupEstimate2 hDerivLemma
  obtain ⟨T, k₁, p₀, hTComputable, hKBound14, hPrimeBound6, hIndexJ⟩ := hGroupEstimate2
  obtain ⟨C₀, p₁, k', hConstantSpec, hPrimeSpec5, hKPrimeComputable, hT⟩ := hDerivLemma
  refine ⟨effectiveHeightBound B T k₁ p₀ C₀ p₁ k',
    effectiveHeightBound_computable modelInst hTComputable hKBound14 hPrimeBound6 hConstantSpec hPrimeSpec5 hKPrimeComputable, ?_⟩
  intro ι _ _ V N k n hprim hV hk hkLe J z τ u γ M hJ₀ hτ hz hzu hγ hM hDeltaM hLeJ hP
  set N' := effectiveSizeParam T k₁ N with hN'
  set a := effectiveStepBound C₀ T k₁ N n with ha
  set K := combinedParameterBound2 T k₁ p₀ C₀ p₁ k' N n with hK
  have hNPrimeDef2 : N' = N + 1 + T N (N + 1) + k₁ N (N + 1) := rfl
  have hA6 : a = (C₀ N' + 1) * (n + 1) + 1 := rfl
  have hKDef : K = N + k' N' a + a + p₀ N (N + 1) + p₁ N' + 2 * N + 2 := rfl
  have hPhiAux2 : ((effectiveHeightBound B T k₁ p₀ C₀ p₁ k' N n : ℕ) : ℝ) = (B K : ℝ) * (N + 1) + 1 := by
    simp only [effectiveHeightBound, hK]; push_cast; ring
  rw [hPhiAux2] at hJ₀
  have ha0 : 0 < a := by omega
  have hcard : Fintype.card ι ≤ N := hV.1
  have hDependentCardLe : Fintype.card V.dependent ≤ N := by
    rw [Fintype.card_coe]; exact (Finset.card_le_univ _).trans hcard
  set C : ℝ := (C₀ N' : ℝ) with hC
  have hEtaBound15 : C + 1 ≤ a * (1 / (n + 1 : ℝ)) := by
    rw [hA6, mul_one_div, le_div_iff₀ (by positivity)]
    push_cast
    nlinarith
  have hNBound : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hB0 : (0 : ℝ) ≤ B K := Nat.cast_nonneg _
  have hJPrime3 : (B K : ℝ) ≤ J := by nlinarith
  have hBNLeJ : (B K : ℝ) * N ≤ J := by nlinarith
  have hJ1 : 1 ≤ J := by nlinarith
  have hJNonneg : 0 < J := by linarith
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
  have hQ := hCApplied ι V.dependent Unit 2 1 K (by omega) (by omega) (by simp; omega) (by norm_num)
    (by omega) (by omega)
  by_contra hlt
  push Not at hlt
  have hPolyBound : ∀ i, SmallHeight K (B K) J (V.eqn i) ∧ eval z (V.eqn i) = 0 := by
    intro i
    refine ⟨⟨(hV.2.1 i).1.trans (by omega), fun m => ?_⟩, hz i⟩
    calc (B K : ℝ) * integerLogHeight ((V.eqn i).coeff m) ≤ B K * N :=
          mul_le_mul_of_nonneg_left (integer_log_height_le_of_abs_le ((hV.2.1 i).2 m)) hB0
      _ ≤ J := hBNLeJ
  have hHeightQuarter : integerLogHeight (z u) ≤ J / 4 := by
    have := (hτ u).1
    have := (hτ u).2.2
    nlinarith
  have hDivBound : a * γ + C + 1 / (K : ℝ) ≤ a * (integerLogHeight (z u) / J) := by
    have h1 : γ + 1 / (n + 1 : ℝ) < integerLogHeight (z u) / J := by rw [lt_div_iff₀ hJNonneg]; exact hlt
    have h2 : 1 / (K : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hK1
    have h3 : (a : ℝ) * (γ + 1 / (n + 1 : ℝ)) ≤ a * (integerLogHeight (z u) / J) :=
      mul_le_mul_of_nonneg_left h1.le (Nat.cast_nonneg _)
    nlinarith
  obtain ⟨p, hp, hpM, hIndexLeZ, hMeasureZero⟩ := hQ J z V.eqn (fun _ _ => X u) (fun _ _ => a) τ
    (fun _ => a * γ + C) M hJPrime3 (fun l => ⟨(hτ l).1, (hτ l).2.2⟩) hPolyBound
    (fun j _ => ⟨fun _ => ⟨polynomialBound_X K (B K) (by omega) hJNonneg.le u, show a ≤ K by omega,
        by simpa using hzu, by simpa using hHeightQuarter⟩, fun x y h => (h (Subsingleton.elim x y)).elim,
      by positivity, by simpa using hDivBound⟩)
    hM (hLeJ.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (show k ≤ K by omega)) hJNonneg.le))
  have hKLeN2 : (k : ℝ) ≤ N := by exact_mod_cast hkLe
  obtain ⟨P, R, hPBound4, hRBound2, hGammaAux6, hPz, hPR⟩ := hP p (by omega) hpM
  have hA : P - wittFrobeniusSubstitution p _ _ (X u) * R ∈
      weightAtMost p (fun _ : ι => 2) (PrimeCoordinates.PrimeFieldClosure p) 1 ((N + 1 : ℕ) : ℝ) := by
    refine Submodule.sub_mem _ (weight_at_most_mono27 (by push_cast; linarith) hPBound4) ?_
    exact weight_at_most_mono27 (by push_cast; linarith) (mul_mem_weightAtMost (frobenius_lift_x_mem_weight_at_most_one2 p u) hRBound2)
  obtain ⟨B', hB', hFactor10⟩ := hIndexJ ι V N (N + 1) hprim hV p (by omega) _ hA fun S _ _ x hx => by
    rw [map_sub, hPR S x hx, sub_self]
  have hΔ : ¬ (p : ℤ) ∣ eval z V.Δ := fun h => hpM (h.trans hDeltaM)
  obtain ⟨P', hP', hPPrimeAux3⟩ := hT ι V N' N (T N (N + 1)) (k₁ N (N + 1))
    (isBounded_mono hV (by omega)) (by omega) (by omega) (by omega) a ha0 p
    (max_lt (by omega) (by omega)) τ (fun l => ⟨(hτ l).2.1, by linarith [(hτ l).2.2]⟩)
    u γ P R B' (weight_at_most_mono27 (by exact_mod_cast hkLe) hPBound4) (weight_at_most_mono27 (by exact_mod_cast hkLe) hRBound2)
    hGammaAux6 hB' hFactor10 z hz hΔ hPz
  apply hPPrimeAux3
  apply hMeasureZero
  have hmono := null_mono_of_le3 p (PrimeCoordinates.PrimeFieldClosure p) 2 (show k' N' a ≤ K by omega) (V.differenceChartEquations p) τ
    (γ := fun _ => a * γ + (C₀ N' : ℝ)) (γ' := fun _ => a * γ + C) (fun _ => le_rfl)
    (fun _ (_ : Unit) => wittFrobeniusSubstitution p (fun _ : ι => 2) (PrimeCoordinates.PrimeFieldClosure p) (X u) ^ a) 1 hP'
  simp only [map_X]
  exact hmono

end ArithmeticCore.AbelianHeights2
