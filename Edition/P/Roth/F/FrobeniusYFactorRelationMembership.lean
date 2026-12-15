/- Reading edition
Shows renaming to the factor system commutes with multiplying by a Frobenius power of the
second variable, and combines several reductions to place an auxiliary difference inside
the relation ideal times a weight-bounded space.
-/

module
public import P.Roth.F.FactorAuxiliaryAndCountingReductions
public import P.Roth.W.WeightFiltrationRenamingLemmas
import P.CoordinateModels.D.DepthReductionViaFrobeniusEmbedding

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

private theorem witt_submodule_mul_le_mul {ι : Type} {K : Type} [Field K] {dep : ι → ℕ} {M N M' N' : Submodule K (CoordPolynomial K dep)}
    (hM : M ≤ M') (hN : N ≤ N') : M * N ≤ M' * N' :=
  Submodule.mul_le.2 fun m hm x hx => Submodule.mul_mem_mul (hM hm) (hN hx)

theorem rename_frobenius_pow_mul {p : ℕ} [Fact p.Prime] {n R : ℕ} (hn : 1 ≤ n) (K : ℕ)
    (B : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (binaryDepth n)) :
    renameBinaryToFactorSystem p n R (wittFrobeniusSubstitution p (binaryDepth n) (PrimeCoordinates.PrimeFieldClosure p) (X 1) ^ K * B) =
      wittFrobeniusSubstitution p _ _ (MvPolynomial.map (Int.castRingHom _) (X (Sum.inl 1) : MvPolynomial (FactorSystemVar R) ℤ)) ^ K *
        renameBinaryToFactorSystem p n R B := by
  have hnNonneg : 0 < n := hn
  have hu : renameBinaryToFactorSystem p n R (wittFrobeniusSubstitution p (binaryDepth n) (PrimeCoordinates.PrimeFieldClosure p) (X 1)) =
      wittFrobeniusSubstitution p (fun _ : FactorSystemVar R => n) (PrimeCoordinates.PrimeFieldClosure p) (X (Sum.inl 1)) := by
    rw [wittFrobeniusSubstitution, wittFrobeniusSubstitution, aeval_X, aeval_X,
        PolynomialElimination.witt_variable_coeff_of_lt (p := p) (dep := binaryDepth n) ⟨((1 : Fin 2), 0), hnNonneg⟩,
      PolynomialElimination.witt_variable_coeff_of_lt (p := p) (dep := fun _ : FactorSystemVar R =>
          n) ⟨((Sum.inl 1 : FactorSystemVar R), 0), hnNonneg⟩]
    simp only [map_pow, renameBinaryToFactorSystem]
    exact congrArg (· ^ p ^ (n - 1)) (rename_X _ _)
  rw [map_mul, map_pow, hu, map_X]

theorem frobenius_power_aux_mem_relation_ideal (hS : boundedGraphApproximation) (hY : frobeniusYFactorReduction)
    (hE : frobeniusGroupPowerReduction) (h6 : LinearIdealProductTransfer) (h5 : LinearIdealDerivativeBound)
    {p : ℕ} [Fact p.Prime] {n d k R K g e t₀ ν : ℕ} {lam s M γ₁ : ℝ} {F : MvPolynomial (Fin 2) ℤ}
    {α β : Fin d → WittVector p (PrimeCoordinates.PrimeFieldClosure p)} {Q : CoordPolynomial
        (PrimeCoordinates.PrimeFieldClosure p) (binaryDepth n)} {τ : FactorSystemVar R → ℝ}
    (hn : 1 ≤ n) (hd : 1 ≤ d) (hF : F.IsHomogeneous d)
    (hFAux5 : ∀ j < n, (binaryFormWittEval p n F).coeff j = (∏ i, wittLinearForm p n (α i) (β i)).coeff j)
    (hprim : ∀ i, (α i).coeff 0 ≠ 0 ∨ (β i).coeff 0 ≠ 0)
    (hind : ∀ i j, i ≠ j → (α i * β j - α j * β i).coeff 0 ≠ 0)
    (hQ : Q ∈ exactWeight p (binaryDepth n) (PrimeCoordinates.PrimeFieldClosure p) 1 e)
    (hQMem8 : ∀ i, Q ∈ weightIdeal2 p (PrimeCoordinates.PrimeFieldClosure p) (binaryDepth n) n (wittLinearForm p n (α i) (β i)) ν)
    (hK : (d - 1) * (n + 2) * (t₀ + 1) ≤ K) (hk : K + e ≤ k) (hRBound2 : R * (K + e) ≤ k) (ht₀ : 3 ≤ t₀)
        (hLamLowerBound : 0 ≤ lam) (hs : 0 ≤ s)
    (hM : 0 ≤ M) (hMAux4 : M ≤ d * (1 + s)) (hτ : ∀ l, 0 ≤ τ l) (hTauNonneg : τ (Sum.inl 0) ≤ (1 + s) * lam)
    (hτ1 : τ (Sum.inl 1) ≤ (1 + s) * lam) (hτ2 : τ (Sum.inl 2) ≤ M * lam)
    (I : WittMultiIndex (binaryDepth n)) (hI : (t₀ : ℝ) + indexWeight p 1 I ≤ ν) :
    ∃ P ∈ null p (PrimeCoordinates.PrimeFieldClosure p) n k (wittFactorRelations p n R F) τ
        (rothVanishingThresholds (lam * ((1 + s) * (K + e) - ((t₀ : ℝ) - 1) * ((1 + s) * d - M))) γ₁)
        (fun j f => wittFrobeniusSubstitution p _ _ (MvPolynomial.map (Int.castRingHom _) (factorConstraintPolynomials R j f)) ^
          factorConstraintExponents R (n - 1) K g t₀ j f) 1,
      renameBinaryToFactorSystem p n R (wittFrobeniusSubstitution p (binaryDepth n) (PrimeCoordinates.PrimeFieldClosure p)
          (X 1) ^ K * D p (PrimeCoordinates.PrimeFieldClosure p) I Q) - P ∈
        relationSpace p (PrimeCoordinates.PrimeFieldClosure p) n (K + e) (wittFactorRelations p n R F) *
          weightAtMost p (fun _ : FactorSystemVar R => n) (PrimeCoordinates.PrimeFieldClosure p) 1 (K + e) := by
  have h0 : ∀ l, 1 ≤ binaryDepth n l := fun _ => hn
  have hIndexWeightNonneg : 0 ≤ indexWeight p 1 I := indexWeight_nonneg (fun _ => zero_le_one) I
  have hk' : (K : ℝ) + e ≤ k := by exact_mod_cast hk
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hDMemAtPoints : ∀ i, D p (PrimeCoordinates.PrimeFieldClosure p) I Q ∈
      weightIdeal2 p (PrimeCoordinates.PrimeFieldClosure p) (binaryDepth n) n (wittLinearForm p n (α i) (β i)) (t₀ : ℝ) := by
    intro i
    have := h5 p n (α i) (β i) Q ν ((ν : ℝ) - t₀) I (hQMem8 i) (by linarith)
    rwa [sub_sub_cancel] at this
  have hDWeight : D p (PrimeCoordinates.PrimeFieldClosure p) I Q ∈ exactWeight p (binaryDepth n)
      (PrimeCoordinates.PrimeFieldClosure p) 1 ((e : ℝ) - indexWeight p 1 I) :=
    diff_mem_weight_eq I hQ
  have hA : wittFrobeniusSubstitution p (binaryDepth n) (PrimeCoordinates.PrimeFieldClosure p) (X 1) ^ K *
      D p (PrimeCoordinates.PrimeFieldClosure p) I Q ∈
      weightIdeal2 p (PrimeCoordinates.PrimeFieldClosure p) (binaryDepth n) n (binaryFormWittEval p n F) (t₀ : ℝ) := by
    rw [truncIdeal_congr_of_coeff_eq hFAux5]
    have hProduct2 := h6 p n d t₀ α β (D p (PrimeCoordinates.PrimeFieldClosure p) I Q) ((e :
        ℝ) - indexWeight p 1 I) hn hd hprim hind hDWeight hDMemAtPoints
    rw [← Nat.sub_add_cancel hK, pow_add, mul_assoc]
    exact Ideal.mul_mem_left _ _ hProduct2
  have hyAux : wittFrobeniusSubstitution p (binaryDepth n) (PrimeCoordinates.PrimeFieldClosure p) (X 1) ^ K ∈
      exactWeight p (binaryDepth n) (PrimeCoordinates.PrimeFieldClosure p) 1 (K : ℝ) := by
    rw [← map_pow]
    exact homogeneous_lift_exactWeight h0 (isHomogeneous_X_pow _ _)
  have hProdLe := weightedHomog_mul_mem hyAux hDWeight
  obtain ⟨P, hP, hR⟩ := hS p n d (K + e) t₀ R F _ _ lam s M τ hn hd hF hProdLe (by push_cast; linarith) hA hLamLowerBound hs hM
    hMAux4 hτ hTauNonneg hτ1 hτ2
  rw [Nat.cast_add] at hP hR
  obtain ⟨hP', hPm⟩ := Submodule.mem_inf.1 hP
  obtain ⟨hP1, hPSecond2⟩ := Submodule.mem_inf.1 hP'
  refine ⟨P, ?_, hR⟩
  have hPBound4 : P ∈ weightAtMost p (fun _ : FactorSystemVar R => n) (PrimeCoordinates.PrimeFieldClosure p) 1 (k : ℝ) :=
    mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 hP1 a ha).trans hk'
  have hAddSubWeightLe : (K : ℝ) + ((e : ℝ) - indexWeight p 1 I) ≤ (K : ℝ) + e := by linarith
  have hPWeight : P ∈ weightAtMost p (fun _ : FactorSystemVar R => n) (PrimeCoordinates.PrimeFieldClosure p) τ
      (lam * ((1 + s) * ((K : ℝ) + e) - ((t₀ : ℝ) - 1) * ((1 + s) * d - M))) :=
    mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 hPSecond2 a ha).trans (mul_le_mul_of_nonneg_left
      (sub_le_sub_right (mul_le_mul_of_nonneg_left hAddSubWeightLe (by linarith)) _) hLamLowerBound)
  have hErrBound : renameBinaryToFactorSystem p n R (wittFrobeniusSubstitution p (binaryDepth n)
      (PrimeCoordinates.PrimeFieldClosure p) (X 1) ^ K * D p (PrimeCoordinates.PrimeFieldClosure p) I Q) - P ∈
      relationSpace p (PrimeCoordinates.PrimeFieldClosure p) n k (wittFactorRelations p n R F) * weightAtMost p (fun _ :
          FactorSystemVar R => n) (PrimeCoordinates.PrimeFieldClosure p) 1 k :=
    witt_submodule_mul_le_mul (relation_space_mono2 _ hk) (fun x hx => mem_weightAtMost_iff.2 fun a ha =>
        (mem_weightAtMost_iff.1 hx a ha).trans hk') hR
  have hB : renameBinaryToFactorSystem p n R (D p (PrimeCoordinates.PrimeFieldClosure p) I Q) ∈
      weightAtMost p (fun _ : FactorSystemVar R => n) (PrimeCoordinates.PrimeFieldClosure p) 1 ((k - K : ℕ) : ℝ) := by
    have hle : (e : ℝ) - indexWeight p 1 I ≤ ((k - K : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]
      linarith
    exact SevenSlotEmbedding.rename_mem_weightedSubmodule (φ := binaryVarEmbedding R) (fun _ => rfl)
      (mem_weightAtMost_iff.2 fun a ha => (mem_exactWeight_iff.1 hDWeight a ha).le.trans hle)
  have hAux4 : P ∈ (Submodule.span (PrimeCoordinates.PrimeFieldClosure p)
      {wittFrobeniusSubstitution p _ _ (MvPolynomial.map (Int.castRingHom _) (X (Sum.inl 3) : MvPolynomial (FactorSystemVar R) ℤ)) ^ K} ⊔
        relationSpace p (PrimeCoordinates.PrimeFieldClosure p) n k (wittFactorRelations p n R F)) *
            weightAtMost p (fun _ : FactorSystemVar R => n) (PrimeCoordinates.PrimeFieldClosure p) 1 k := by
    have h1 := hY p n k R K F _ hn (by omega) hB
    rw [← rename_frobenius_pow_mul hn] at h1
    have h2 := sub_mem h1 (witt_submodule_mul_le_mul le_sup_right le_rfl hErrBound)
    rwa [sub_sub_cancel] at h2
  have hg : ((t₀ - 2 : ℕ) : ℝ) + 1 = (t₀ : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hgPower : P ∈ weightAtMost p (fun _ : FactorSystemVar R => n) (PrimeCoordinates.PrimeFieldClosure p) 1 ((K : ℝ) + e) ⊓
      weightAtLeast p (fun _ : FactorSystemVar R => n) (PrimeCoordinates.PrimeFieldClosure p) (valueSlotWeight R)
          (((t₀ - 2 : ℕ) : ℝ) + 1) := by
    rw [hg]
    exact Submodule.mem_inf.2 ⟨hP1, hPm⟩
  have hExpPow2 : ∀ e' : Fin R, ((e' : ℕ) + 1 : ℝ) * ((K : ℝ) + e) ≤ k := fun e' => by
    have h1 : ((e' : ℕ) + 1) * (K + e) ≤ k := (Nat.mul_le_mul_right _ e'.isLt).trans hRBound2
    exact_mod_cast h1
  refine Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨hPBound4, hPWeight⟩,
    (Submodule.mem_iInf _).2 (Sum.forall.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, fun e' => ?_⟩)⟩)
  · exact witt_submodule_mul_le_mul le_sup_left le_rfl hAux4
  · have hU : wittFrobeniusSubstitution p (fun _ : FactorSystemVar R => n) (PrimeCoordinates.PrimeFieldClosure p)
        (MvPolynomial.map (Int.castRingHom _) (factorConstraintPolynomials R 0 (Sum.inl 1))) ^
          factorConstraintExponents R (n - 1) K g t₀ 0 (Sum.inl 1) = 1 := pow_zero _
    have h1 := Submodule.mul_mem_mul (Submodule.mem_span_singleton_self
      (1 : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : FactorSystemVar R => n)) hPBound4
    rw [one_mul] at h1
    simp only [hU]
    exact witt_submodule_mul_le_mul (le_sup_left.trans le_sup_left) le_rfl h1
  · exact witt_submodule_mul_le_mul le_sup_left le_rfl (hE p n k R F (t₀ - 2) e' _ P hn (hExpPow2 e') hgPower)

end ArithmeticCore.Roth2
