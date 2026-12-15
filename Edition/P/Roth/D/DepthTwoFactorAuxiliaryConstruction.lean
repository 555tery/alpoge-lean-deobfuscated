/- Reading edition
Combines arithmetic factorization, interpolation, and bounded relation estimates to
establish the auxiliary polynomial condition at Witt depth two under explicit numerical
assumptions.
-/

module
public import P.Roth.D.DepthTwoFactorAuxiliaryComponents
public import P.Roth.F.FrobeniusYFactorRelationMembership
public import P.CoordinateModels.R.ReindexingAndWeightFiltrations
import P.CoordinateModels.D.DepthReductionViaFrobeniusEmbedding

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

private theorem relation_space_mono_of_le {ι κ : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n k k' : ℕ}
    (r : CoordinateFamily p κ (CoordPolynomial K fun _ : ι => n)) (h : k ≤ k') : relationSpace p K n k r ≤ relationSpace p K n k' r := by
  unfold relationSpace
  refine Submodule.map_mono (inf_le_inf_left _ fun Q hQ => mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 hQ a ha).trans ?_)
  exact_mod_cast h

private theorem weightAtMost_mono7 {ι : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {dep : ι → ℕ} {ω : ι → ℝ}
    {γ γ' : ℝ} (h : γ ≤ γ') : weightAtMost p dep K ω γ ≤ weightAtMost p dep K ω γ' :=
  fun _ hQ => mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 hQ a ha).trans h

private theorem mem_submodule_mul_of_le3 {A : Type} [CommSemiring A] {R : Type} [Semiring R] [Algebra A R]
    {M M' N N' : Submodule A R} (hM : M ≤ M') (hN : N ≤ N') {x : R} (hx : x ∈ M * N) : x ∈ M' * N' :=
  have h : M * N ≤ M' * N' := mul_le_mul' hM hN
  h hx

private theorem eval_factorRelations_eq_zero (hMin : commonPrimePowerDividesLeading) (hSplit4 :
    factorSplittingProperties) (hEnergy : groupedExponentBounds) (hComp9 : primePowerGroupProperties)
    {d r : ℕ} {F : MvPolynomial (Fin 2) ℤ} {x y : ℤ} (hF : F.IsHomogeneous d) (hr : 2 ≤ r) (hy : 0 < y)
    (hxy : IsCoprime x y) (hm : evalBinary F x y ≠ 0) (ha₀ : evalBinary F 1 0 ≠ 0) (j : FactorRelationIdx (r ^ 2 + 1)) :
    eval (factorSystemPoint r F x y) (factorRelations F (r ^ 2 + 1) j) = 0 := by
  rcases j with j | j
  · fin_cases j
    · show eval (factorSystemPoint r F x y) (X (Sum.inl 2) - rename (binaryVarEmbedding (r ^ 2 + 1)) F) = 0
      rw [map_sub, eval_X, eval_rename]
      have hz : factorSystemPoint r F x y ∘ binaryVarEmbedding (r ^ 2 + 1) = ![x, y] := by
        funext i
        fin_cases i <;> rfl
      rw [hz]
      exact sub_self (evalBinary F x y)
    · show eval (factorSystemPoint r F x y) (X (Sum.inl 1) - X (Sum.inl 3) * X (Sum.inl 4)) = 0
      rw [map_sub, map_mul, eval_X, eval_X, eval_X]
      have hs := (hSplit4 (evalBinary F 1 0) y (evalBinary F x y) ha₀ hy.ne' hm
        fun l k hl h1 h2 => hMin d F x y l k hF hxy hl h1 h2).1
      show y - (leadingCofactorOfY (evalBinary F 1 0) y (evalBinary F x y) : ℤ) * (leadingDivisorOfY
          (evalBinary F 1 0) y (evalBinary F x y) : ℤ) = 0
      rw [← Nat.cast_mul, hs, Int.natAbs_of_nonneg hy.le, sub_self]
  · show eval (factorSystemPoint r F x y) (X (Sum.inl 2) - X (Sum.inr (j, 0)) ^ (j : ℕ) * X (Sum.inr (j, 1))) = 0
    rw [map_sub, map_mul, map_pow, eval_X, eval_X, eval_X]
    have hd := (hComp9 hEnergy r (evalBinary F 1 0) y (evalBinary F x y) hr hm).1 j
    have hd' : ((primePowerGroup r j (evalBinary F 1 0) y (evalBinary F x y) : ℤ) ^ (j : ℕ)) ∣ evalBinary F x y := by
      rw [← Nat.cast_pow]
      exact Int.natCast_dvd.2 hd
    show evalBinary F x y - (primePowerGroup r j (evalBinary F 1 0) y (evalBinary F x y) : ℤ) ^ (j : ℕ) *
      (evalBinary F x y / (primePowerGroup r j (evalBinary F 1 0) y (evalBinary F x y) : ℤ) ^ (j : ℕ)) = 0
    rw [Int.mul_ediv_cancel' hd', sub_self]

private theorem one_le_binaryPolyCoeffL1Norm_of_ne_zero {F : MvPolynomial (Fin 2) ℤ} (hF : F ≠ 0) : 1 ≤ binaryCoeffNorm F := by
  obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.1 hF
  have h1 : (1 : ℝ) ≤ |(F.coeff m : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hm
  exact h1.trans (Finset.single_le_sum (f := fun m => |(F.coeff m : ℝ)|) (fun _ _ => abs_nonneg _)
    (mem_support_iff.2 hm))

theorem depth_two_factor_aux_of_estimates : DepthTwoAuxConstruction := by
  intro hCountable hBAux4 hS hY hE hDataZ hValuationData hEnergy hSplit4 hComp9 hMin d k r ν e h hd hν h5
      hAuxBound hr hRBound2 he F hF ha₀
  have hW : Roth2.wt 1 1 = 1 := by
    funext i
    fin_cases i <;> rfl
  have hData6 : Data2 1 1 d F := ⟨one_pos, le_rfl, Nat.coprime_one_left 1, by omega, hW ▸ hF.1, hF.2, Or.inl ⟨rfl, rfl⟩⟩
  obtain ⟨D, hD0, hDEstimate2, hKey⟩ := hCountable 1 1 d F hData6
  refine ⟨D, hD0, ?_, ?_⟩
  · have hF0 : F ≠ 0 := by
      rintro rfl
      exact ha₀ (by simp [evalBinary])
    have hLBound2 := one_le_binaryPolyCoeffL1Norm_of_ne_zero hF0
    have hLogTensorNonneg : 0 ≤ Real.log (binaryCoeffNorm F) := Real.log_nonneg hLBound2
    rw [max_eq_right hLBound2] at hDEstimate2
    have hPowEight : ((8 * d * (d + 1) : ℕ) : ℝ) ≤ k := by exact_mod_cast hAuxBound
    push_cast at hPowEight
    have hdNonneg : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    refine hDEstimate2.trans ?_
    nlinarith [mul_le_mul_of_nonneg_right hPowEight (by linarith : (0 : ℝ) ≤ 1 + Real.log (binaryCoeffNorm F)),
        mul_nonneg hdNonneg hLogTensorNonneg,
      mul_nonneg (mul_nonneg hdNonneg hdNonneg) hLogTensorNonneg]
  intro x y hx hy hxy hm p hpf hkp hpd lam s M τ hLamBound hs hM hMAux4 hτ hTauNonneg hτ1 hτ2
  have hHeightPos3 : (d + ν + 2) ^ 3 + e ≤ k := le_trans (Nat.le_mul_of_pos_left _ (by positivity)) hRBound2
  have hKLarge : (d + ν + 2) ^ 3 ≤ k := by omega
  have hCastBound : (((d + ν + 2) ^ 3 + e : ℕ) : ℝ) ≤ k := by exact_mod_cast hHeightPos3
  have hFifth : (d + ν + 2) ^ 5 < p := lt_of_le_of_lt h5 hkp
  have hDeg5 : d < p := by nlinarith
  have hpAux : ¬ (p : ℤ) ∣ D := fun h' => hpd (dvd_mul_of_dvd_right h' _)
  have hpPow : ¬ (p : ℤ) ∣ x * y * evalBinary F x y := fun h' => hpd (dvd_mul_of_dvd_left h' _)
  obtain ⟨E, B, hENonneg, hB, hAEq, hPowActMem, hEvalA⟩ :=
    hBAux4 p d ν F x y hF (by omega) (by omega) hFifth (hKey p hpf hpAux hDeg5) hpPow
  have hERestrict : E ≤ (((d + ν + 2) ^ 3 : ℕ) : ℝ) + e := by
    push_cast
    linarith
  have hExpPow2 : E ≤ (((d + ν + 2) ^ 3 + e : ℕ) : ℝ) := by
    push_cast at hERestrict ⊢
    linarith
  obtain ⟨P, hP, hR⟩ := hS p 2 d ((d + ν + 2) ^ 3 + e) ν (r ^ 2 + 1) F _ E lam s M τ (by norm_num) (by omega) hF.1 hAEq
    hExpPow2 hPowActMem hLamBound hs hM hMAux4 hτ hTauNonneg hτ1 hτ2
  obtain ⟨hP', hPm⟩ := Submodule.mem_inf.1 hP
  obtain ⟨hP1, hPSecond2⟩ := Submodule.mem_inf.1 hP'
  have hPBound4 : P ∈ weightAtMost p (fun _ : FactorSystemVar (r ^ 2 + 1) =>
      2) (PrimeCoordinates.PrimeFieldClosure p) 1 (k : ℝ) := weightAtMost_mono7 hCastBound hP1
  have hPWeight : P ∈ weightAtMost p (fun _ : FactorSystemVar (r ^ 2 + 1) => 2) (PrimeCoordinates.PrimeFieldClosure p) τ
      (lam * ((1 + s) * ((((d + ν + 2) ^ 3 : ℕ) : ℝ) + e) - ((ν : ℝ) - 1) * ((1 + s) * d - M))) :=
    weightAtMost_mono7 (mul_le_mul_of_nonneg_left
      (sub_le_sub_right (mul_le_mul_of_nonneg_left hERestrict (by linarith)) _) hLamBound) hPSecond2
  have hrSqAddOne : renameBinaryToFactorSystem p 2 (r ^ 2 + 1) (wittFrobeniusSubstitution p (binaryDepth 2)
      (PrimeCoordinates.PrimeFieldClosure p) (X 1) ^ ((d + ν + 2) ^ 3) * B) - P ∈
      relationSpace p (PrimeCoordinates.PrimeFieldClosure p) 2 k (wittFactorRelations p 2 (r ^ 2 + 1) F) *
        weightAtMost p (fun _ : FactorSystemVar (r ^ 2 + 1) => 2) (PrimeCoordinates.PrimeFieldClosure p) 1 k :=
    mem_submodule_mul_of_le3 (relation_space_mono_of_le _ hHeightPos3) (weightAtMost_mono7 hCastBound) hR
  have hkMul : renameBinaryToFactorSystem p 2 (r ^ 2 + 1) B ∈
      weightAtMost p (fun _ : FactorSystemVar (r ^ 2 + 1) => 2) (PrimeCoordinates.PrimeFieldClosure p) 1 ((k -
          (d + ν + 2) ^ 3 : ℕ) : ℝ) := by
    have hle : E - (((d + ν + 2) ^ 3 : ℕ) : ℝ) ≤ ((k - (d + ν + 2) ^ 3 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hKLarge]
      push_cast at hERestrict hCastBound ⊢
      linarith
    exact SevenSlotEmbedding.rename_mem_weightedSubmodule (φ := binaryVarEmbedding (r ^ 2 + 1)) (fun _ => rfl) (weightAtMost_mono7 hle hB)
  have hAux4 : P ∈ (Submodule.span (PrimeCoordinates.PrimeFieldClosure p)
      {wittFrobeniusSubstitution p _ _ (MvPolynomial.map (Int.castRingHom _)
        (X (Sum.inl 3) : MvPolynomial (FactorSystemVar (r ^ 2 + 1)) ℤ)) ^ ((d + ν + 2) ^ 3)} ⊔
        relationSpace p (PrimeCoordinates.PrimeFieldClosure p) 2 k (wittFactorRelations p 2 (r ^ 2 + 1) F)) *
          weightAtMost p (fun _ : FactorSystemVar (r ^ 2 + 1) => 2) (PrimeCoordinates.PrimeFieldClosure p) 1 k := by
    have h1 := hY p 2 k (r ^ 2 + 1) ((d + ν + 2) ^ 3) F _ (by norm_num) hKLarge hkMul
    rw [← rename_frobenius_pow_mul (by norm_num : 1 ≤ 2)] at h1
    have h2 := sub_mem h1 (mem_submodule_mul_of_le3 le_sup_right le_rfl hrSqAddOne)
    rwa [sub_sub_cancel] at h2
  have hg : ((ν - 2 : ℕ) : ℝ) + 1 = (ν : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hgPower : P ∈ weightAtMost p (fun _ : FactorSystemVar (r ^ 2 + 1) => 2) (PrimeCoordinates.PrimeFieldClosure p) 1
        (((d + ν + 2) ^ 3 + e : ℕ) : ℝ) ⊓
      weightAtLeast p (fun _ : FactorSystemVar (r ^ 2 + 1) => 2) (PrimeCoordinates.PrimeFieldClosure p)
          (valueSlotWeight (r ^ 2 + 1)) (((ν - 2 : ℕ) : ℝ) + 1) := by
    rw [hg]
    exact Submodule.mem_inf.2 ⟨hP1, hPm⟩
  have huAux2 : ∀ j : Fin (r ^ 2 + 1), ((j : ℕ) + 1 : ℝ) * (((d + ν + 2) ^ 3 + e : ℕ) : ℝ) ≤ k := by
    intro j
    have : ((j : ℕ) + 1) * ((d + ν + 2) ^ 3 + e) ≤ k := le_trans (Nat.mul_le_mul_right _ j.isLt) hRBound2
    exact_mod_cast this
  have hrel := eval_factorRelations_eq_zero hMin hSplit4 hEnergy hComp9 hF.1 hr hy hxy hm ha₀
  have hz := hDataZ p 2 k (r ^ 2 + 1) F (factorSystemPoint r F x y) _ (by norm_num) hrel hrSqAddOne
  rw [map_sub, hValuationData p 2 r F x y, sub_eq_zero] at hz
  refine ⟨P, Submodule.mem_sup_left ?_, hz ▸ hEvalA⟩
  refine Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨hPBound4, hPWeight⟩,
    (Submodule.mem_iInf _).2 (Sum.forall.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, fun j => ?_⟩)⟩)
  · exact mem_submodule_mul_of_le3 le_sup_left le_rfl hAux4
  · have hU : wittFrobeniusSubstitution p (fun _ : FactorSystemVar (r ^ 2 + 1) => 2) (PrimeCoordinates.PrimeFieldClosure p)
        (MvPolynomial.map (Int.castRingHom _) (factorConstraintPolynomials (r ^ 2 + 1) 0 (Sum.inl 1))) ^
          factorConstraintExponents (r ^ 2 + 1) (2 - 1) ((d + ν + 2) ^ 3) (3 * h) ν 0 (Sum.inl 1) = 1 := pow_zero _
    have h1 := Submodule.mul_mem_mul (Submodule.mem_span_singleton_self
      (1 : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : FactorSystemVar (r ^ 2 + 1) => 2)) hPBound4
    rw [one_mul] at h1
    simp only [hU]
    exact mem_submodule_mul_of_le3 (le_sup_left.trans le_sup_left) le_rfl h1
  · exact mem_submodule_mul_of_le3 le_sup_left le_rfl (hE p 2 k (r ^ 2 + 1) F (ν - 2) j _ P (by norm_num) (huAux2 j) hgPower)

end ArithmeticCore.Roth2
