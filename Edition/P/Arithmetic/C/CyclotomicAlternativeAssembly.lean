/- Reading edition
Picks a residue n in {1,7,13,19} with 8 dividing n+p and combines many theta, height and
Galois inputs to derive the cyclotomic alternative for theta data.
-/

module
public import P.Arithmetic.A.AveragedThetaValueStatements

@[expose] public section

namespace ArithmeticCore.ExtendedVars.RationalPlaces

open StatementData ArithmeticResults NumberField Real Module UpperHalfPlane
open scoped MatrixGroups ModularForm Classical

namespace CyclotomicAlternativeAssembly

private def twoPow3 (m : ℕ) : ℕ := 2 ^ m

private lemma twenty_le_two_pow_of_five_le (m : ℕ) (h : 5 ≤ m) : 20 ≤ twoPow3 m :=
  (by norm_num : 20 ≤ 2 ^ 5).trans (Nat.pow_le_pow_right (by norm_num) h)

private lemma twenty_le_huge_prime_threshold : 20 ≤ hugePrimeThreshold := twenty_le_two_pow_of_five_le (2 ^ 160) (by norm_num)

private lemma exists_residue_class_n {p : ℕ} (hp : p % 2 = 1) :
    ∃ n : ℕ, (n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) ∧ 8 ∣ n + p := by
  rcases (by omega : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7) with h | h | h | h
  · exact ⟨7, by omega, by omega⟩
  · exact ⟨13, by omega, by omega⟩
  · exact ⟨19, by omega, by omega⟩
  · exact ⟨1, by omega, by omega⟩

private lemma average_mul_const {p : ℕ} [Fact p.Prime] (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (φ : (Fin 3 → ZMod p) → ℂ) (c : ℂ) (x : Fin 3 → ZMod p) :
    averageOverNormalizer ρ J (fun y => φ y * c) x = averageOverNormalizer ρ J φ x * c := by
  simp only [averageOverNormalizer, tensorAction, Finset.sum_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun y _ => ?_
  ring

end CyclotomicAlternativeAssembly

open CyclotomicAlternativeAssembly in
theorem cyclotomic_alternative_assembly : CyclotomicAlternativeAssembly := by
  intro hMain20 hWeightStep hTruncatedSupport hSupportLimit hModControl hModAux hFiber hFiberBound4 hFiberEstimate5 hDiscr3 hThreshold6 hWeil hMod hInt hGaloisCompat hUniformization5
    hGalois hWeight13 hSum2 hSumEstimate7 F _ _ W p hΔ hp hPhiAux2 hdeg hN
  have : Fact p.Prime := ⟨hp⟩
  have hPow20 : 20 ≤ p := twenty_le_huge_prime_threshold.trans hPhiAux2
  have hodd : p % 2 = 1 := by
    rcases Nat.even_or_odd p with he | ho
    · rcases hp.eq_one_or_self_of_dvd 2 (even_iff_two_dvd.mp he) with h' | h' <;> omega
    · exact Nat.odd_iff.mp ho
  have h3 : p % 3 ≠ 0 := by
    intro h
    rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h) with h' | h' <;> omega
  obtain ⟨n, hn, hEightLe3⟩ := exists_residue_class_n hodd
  set k : ℕ := if p % 3 = 2 then 2 else 10 with hk
  set s : ℕ := if p % 3 = 2 then 1 else 17 with hs
  have hType : admissibleParams p n s k := by
    refine ⟨hn, hEightLe3, ?_⟩
    by_cases h : p % 3 = 2
    · exact Or.inl ⟨h, by simp [hs, h], by simp [hk, h]⟩
    · exact Or.inr ⟨by omega, by simp [hs, h], by simp [hk, h]⟩
  obtain ⟨κ, hκ⟩ := hThreshold6 n hn
  obtain ⟨ρ, hρ⟩ := hWeil p (by omega)
  rcases hMain20 hWeight13 hSum2 hSumEstimate7 hUniformization5 hMod F W p n s k κ ρ hΔ hPhiAux2 hdeg hN hType hκ hρ with
    hUpper | ⟨ι, τ, μ, -, hμ, hNonzero⟩
  · exact Or.inl hUpper
  right
  obtain ⟨J, L, _, _, _, inclL, z, hcyc, hIndexJ, hMapCompat, hz⟩ :=
    hWeightStep hGalois F W p n s k κ ρ ι τ μ hΔ hPow20 hType hκ hρ hμ hN
  have hCoord : IsAveragedThetaRealization W p s k κ ρ J z := by
    refine ⟨inclL, τ, μ, ?_, hz⟩
    rw [hMapCompat, hMapCompat]
    exact hμ
  obtain ⟨x, hx⟩ : ∃ x, averageOverNormalizer ρ J (thetaComponent κ τ) x ≠ 0 := by
    by_contra h
    push Not at h
    exact hNonzero J hIndexJ (funext h)
  have hzx : z x ≠ 0 := by
    intro h0
    have h1 := hz x
    rw [h0, map_zero] at h1
    have h2 : averageOverNormalizer ρ J (etaTwist κ s τ) x = averageOverNormalizer ρ J (thetaComponent κ τ) x * ModularForm.eta τ ^ s :=
      average_mul_const ρ J _ _ x
    rw [h2] at h1
    exact mul_ne_zero (pow_ne_zero _ hμ.1) (mul_ne_zero hx (pow_ne_zero _ (ModularForm.eta_ne_zero τ.2)))
      h1.symm
  have truncatedSupportFiber := hTruncatedSupport hInt (hModControl hMod (hModAux hMod))
  have supportFiberLimit := hSupportLimit hMod hGaloisCompat hUniformization5 (hModAux hMod) hFiber hFiberBound4 hFiberEstimate5 hDiscr3
  exact ⟨L, inferInstance, inferInstance, inferInstance, z x, hcyc, hzx,
    fun w => truncatedSupportFiber F W p n s k κ ρ J L z hΔ hPow20 hType hκ hρ hcyc hCoord w x,
    fun σ => supportFiberLimit F W p n s k κ ρ J L z hΔ hPhiAux2 hType hκ hρ hCoord σ x⟩

end ArithmeticCore.ExtendedVars.RationalPlaces
