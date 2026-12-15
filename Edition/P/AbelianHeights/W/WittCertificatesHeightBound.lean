/- Reading edition
Combines monotonicity of Witt weight bounds and nullity filtrations with Frobenius and
polynomial estimates to prove that Witt certificates imply the target height bound.
-/

module
public import P.AbelianHeights.W.WittChartCertificatesAndHeightBounds

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore

private theorem integer_log_height_nonneg6 (x : ℤ) : 0 ≤ integerLogHeight x := Real.log_nonneg (le_max_left _ _)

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
  have := Fintype.ofFinite ι
  classical
  have h := homogeneous_lift_exactWeight (p := p) (dep := fun _ : ι => 2) (K := PrimeCoordinates.PrimeFieldClosure p)
    (fun _ => by norm_num) (isHomogeneous_X (PrimeCoordinates.PrimeFieldClosure p) u)
  exact mem_weightAtMost_iff.2 fun a ha => by rw [mem_exactWeight_iff.1 h a ha]; norm_num

private theorem polynomialBound_X {ι : Type} (K Q : ℕ) (hK : 1 ≤ K) {J : ℝ} (hIndexJ : 0 ≤ J) (u : ι) :
    SmallHeight K Q J (X u : MvPolynomial ι ℤ) := by
  classical
  refine ⟨(totalDegree_X u).le.trans hK, fun m => ?_⟩
  rw [coeff_X]
  split_ifs <;> simpa [integerLogHeight] using hIndexJ

theorem witt_certificates_imply_height_bound : WittCertificatesImplyHeightBound := by
  intro hCApplied hGroupEstimate2 hDerivLemma ι _ _ V k hk η hη
  obtain ⟨T, k₁, p₀, hIndexJ⟩ := hGroupEstimate2 ι V (k + 1)
  obtain ⟨C₀, p₁, hT⟩ := hDerivLemma ι V (k + 1) T k₁
  set C : ℝ := max C₀ 0 with hC
  set a : ℕ := ⌈(C + 1) / η⌉₊ + 1 with ha
  have ha0 : 0 < a := Nat.succ_pos _
  have hEtaBound15 : C + 1 ≤ a * η := by
    have h1 : (C + 1) / η ≤ a := by
      rw [ha]; push_cast; exact (Nat.le_ceil _).trans (by linarith)
    rwa [div_le_iff₀ hη] at h1
  obtain ⟨k', hk'⟩ := hT a ha0
  set D : ℕ := ∑ i, (V.eqn i).totalDegree with hD
  set K : ℕ := k + k' + a + p₀ + p₁ + Fintype.card ι + Fintype.card V.dependent + D + 2 with hKEq
  obtain ⟨J₀', Q, hQ⟩ := hCApplied ι V.dependent Unit 2 1 K (by omega) (by omega)
    (by simp; omega) (by norm_num) (by omega) (by omega)
  set L : ℝ := ∑ i, ∑ m ∈ (V.eqn i).support, integerLogHeight ((V.eqn i).coeff m) with hL
  have hLBound : 0 ≤ L := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun m _ => integer_log_height_nonneg6 _
  refine ⟨max (max (J₀' : ℝ) (Q * L)) 1, ?_⟩
  intro J z τ u γ M hJ₀ hτ hz hzu hγ hM hDeltaM hLeJ hP
  have hJ1 : 1 ≤ J := (le_max_right _ _).trans hJ₀
  have hJNonneg : 0 < J := by linarith
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
  by_contra hlt
  push Not at hlt
  have hPolyBound : ∀ i, SmallHeight K Q J (V.eqn i) ∧ eval z (V.eqn i) = 0 := by
    intro i
    refine ⟨⟨?_, fun m => ?_⟩, hz i⟩
    · have : (V.eqn i).totalDegree ≤ D :=
        Finset.single_le_sum (f := fun i => (V.eqn i).totalDegree) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)
      omega
    · have hm : integerLogHeight ((V.eqn i).coeff m) ≤ L := by
        by_cases hm : m ∈ (V.eqn i).support
        · calc integerLogHeight ((V.eqn i).coeff m) ≤ ∑ m ∈ (V.eqn i).support, integerLogHeight ((V.eqn i).coeff m) :=
                Finset.single_le_sum (f := fun m => integerLogHeight ((V.eqn i).coeff m))
                  (fun _ _ => integer_log_height_nonneg6 _) hm
            _ ≤ L := Finset.single_le_sum
                (f := fun i => ∑ m ∈ (V.eqn i).support, integerLogHeight ((V.eqn i).coeff m))
                (fun _ _ => Finset.sum_nonneg fun _ _ => integer_log_height_nonneg6 _) (Finset.mem_univ i)
        · rw [notMem_support_iff.1 hm]; simpa [integerLogHeight] using hLBound
      calc (Q : ℝ) * integerLogHeight ((V.eqn i).coeff m) ≤ Q * L :=
            mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)
        _ ≤ J := (le_max_right _ _).trans ((le_max_left _ _).trans hJ₀)
  have hHeightQuarter : integerLogHeight (z u) ≤ J / 4 := by
    have := (hτ u).1
    have := (hτ u).2.2
    nlinarith
  have hDivBound : a * γ + C + 1 / (K : ℝ) ≤ a * (integerLogHeight (z u) / J) := by
    have h1 : γ + η < integerLogHeight (z u) / J := by rw [lt_div_iff₀ hJNonneg]; exact hlt
    have h2 : 1 / (K : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hK1
    have h3 : (a : ℝ) * (γ + η) ≤ a * (integerLogHeight (z u) / J) :=
      mul_le_mul_of_nonneg_left h1.le (Nat.cast_nonneg _)
    nlinarith
  obtain ⟨p, hp, hpM, hIndexLeZ, hMeasureZero⟩ := hQ J z V.eqn (fun _ _ => X u) (fun _ _ => a) τ
    (fun _ => a * γ + C) M ((le_max_left _ _).trans ((le_max_left _ _).trans hJ₀))
    (fun l => ⟨(hτ l).1, (hτ l).2.2⟩) hPolyBound
    (fun j _ => ⟨fun _ => ⟨polynomialBound_X K Q (by omega) hJNonneg.le u, show a ≤ K by omega, by simpa using hzu,
        by simpa using hHeightQuarter⟩, fun x y h => (h (Subsingleton.elim x y)).elim,
      by positivity, by simpa using hDivBound⟩)
    hM (hLeJ.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (show k ≤ K by omega)) hJNonneg.le))
  obtain ⟨P, R, hPBound4, hRBound2, hGammaAux6, hPz, hPR⟩ := hP p (by omega) hpM
  have hA : P - wittFrobeniusSubstitution p _ _ (X u) * R ∈ weightAtMost p (fun _ : ι =>
      2) (PrimeCoordinates.PrimeFieldClosure p) 1 (k + 1 : ℕ) := by
    refine Submodule.sub_mem _ (weight_at_most_mono27 (by push_cast; linarith) hPBound4) ?_
    exact weight_at_most_mono27 (by push_cast; linarith) (mul_mem_weightAtMost (frobenius_lift_x_mem_weight_at_most_one2 p u) hRBound2)
  obtain ⟨B, hB, hBEq⟩ := hIndexJ p (by omega) _ hA fun S _ _ x hx => by
    rw [map_sub, hPR S x hx, sub_self]
  have hΔ : ¬ (p : ℤ) ∣ eval z V.Δ := fun h => hpM (h.trans hDeltaM)
  obtain ⟨P', hP', hPPrimeAux3⟩ := hk' p (by omega) τ (fun l => ⟨(hτ l).2.1, by linarith [(hτ l).2.2]⟩)
    u γ P R B (weight_at_most_mono27 (by push_cast; linarith) hPBound4)
    (weight_at_most_mono27 (by push_cast; linarith) hRBound2) hGammaAux6 hB hBEq z hz hΔ hPz
  apply hPPrimeAux3
  apply hMeasureZero
  have hmono := null_mono_of_le3 p (PrimeCoordinates.PrimeFieldClosure p) 2 (show k' ≤ K by omega) (V.differenceChartEquations p) τ
    (γ := fun _ => a * γ + C₀) (γ' := fun _ => a * γ + C)
    (fun _ => by linarith [le_max_left C₀ 0])
    (fun _ (_ : Unit) => wittFrobeniusSubstitution p (fun _ : ι => 2) (PrimeCoordinates.PrimeFieldClosure p) (X u) ^ a) 1 hP'
  simp only [map_X]
  exact hmono

end ArithmeticCore.AbelianHeights2
