/- Reading edition
Combines product vanishing, derivative loss and graph reduction statements to show a
Frobenius-twisted derivative of the auxiliary polynomial reduces modulo the relation space
up to bounded weight.
-/

import P.ExplicitBounds.R.RothMethodComponentStatements
import P.CoordinateModels.W.WittWeightFiltrationsAndAnnihilators
import P.CoordinateModels.F.FrobeniusDescentForWittPolynomials
import P.CoordinateModels.R.ReindexingAndWeightFiltrations

section

noncomputable section
namespace ArithBounds.RothTheorem2
open ArithmeticCore ArithmeticCore.WeightedFormValues
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

private theorem approximationIdeal_congr {ι : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
    {dep : ι → ℕ}
    {n : ℕ} {f g : WittVector p (CoordPolynomial K dep)} (h : ∀ j < n, f.coeff j = g.coeff j) (t : ℝ) :
    approximationIdeal p K dep n f t = approximationIdeal p K dep n g t := by
  have he : ev K (fun _ : Unit => n) (fun _ => f) = ev K (fun _ : Unit => n) (fun _ => g) :=
    MvPolynomial.algHom_ext fun v => by
      simp only [ev, aeval_X]
      exact h v.1.2 v.2
  rw [approximationIdeal, approximationIdeal, he]

private theorem mem_weight_at_most_of_le6 {ι : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {dep : ι → ℕ}
    {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') {Q : CoordPolynomial K dep}
        (hQ : Q ∈ weightAtMost p dep K ω γ) : Q ∈ weightAtMost p dep K ω γ' :=
  mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 hQ a ha).trans h

private theorem relationSpace_mono {ι κ : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n k k' : ℕ}
    (r : CoordinateFamily p κ (CoordPolynomial K fun _ : ι => n)) (h : k ≤ k') : relationSpace p K n k r ≤ relationSpace p K n k' r := by
  have hk : (k : ℝ) ≤ k' := by exact_mod_cast h
  exact Submodule.map_mono (inf_le_inf_left _ fun x hx => mem_weight_at_most_of_le6 hk hx)

private theorem submodule_mul_le_mul {ι : Type} {K : Type} [Field K] {dep : ι → ℕ}
    {M N M' N' : Submodule K (CoordPolynomial K dep)}
    (hM : M ≤ M') (hN : N ≤ N') : M * N ≤ M' * N' :=
  Submodule.mul_le.2 fun m hm x hx => Submodule.mul_mem_mul (hM hm) (hN hx)

private theorem embed_frobeniusLift_pow {p : ℕ} [Fact p.Prime] {n : ℕ} (K : ℕ) :
    embedTwoIntoThree p n (wittFrobeniusSubstitution p (constDepth n) (PrimeCoordinates.PrimeFieldClosure p) (X 1) ^ K) =
      wittFrobeniusSubstitution p (fun _ : Fin 3 => n) (PrimeCoordinates.PrimeFieldClosure p) (X 1) ^ K := by
  have hu : embedTwoIntoThree p n ((wittVariables p (constDepth n) (PrimeCoordinates.PrimeFieldClosure p) 1).coeff 0) =
      (wittVariables p (fun _ : Fin 3 => n) (PrimeCoordinates.PrimeFieldClosure p) 1).coeff 0 := by
    have := congrArg (fun w => WittVector.coeff w 0)
      (SevenSlotEmbedding.wittMap_rename_genericWitt (p := p) (K := PrimeCoordinates.PrimeFieldClosure p) (φ := Fin.castSucc)
        (dep := fun _ : Fin 3 => n) (depPrime := constDepth n) (fun _ => rfl) 1)
    simp only [WittVector.map_coeff] at this
    exact this
  rw [map_pow, wittFrobeniusSubstitution, wittFrobeniusSubstitution, aeval_X, aeval_X, map_pow, hu]

theorem derived_aux_reduction_step (hS : graphReductionStatement) (hIsolation : productVanishingStatement)
    (h5 : derivativeLossStatement) {p : ℕ} [Fact p.Prime]
    {n d k K g e t₀ ν : ℕ} {κ lam s γ₁ : ℝ} {F : MvPolynomial (Fin 2) ℤ}
    {α β : Fin d → WittVector p (PrimeCoordinates.PrimeFieldClosure p)} {Q : CoordPolynomial
        (PrimeCoordinates.PrimeFieldClosure p) (constDepth n)} {τ : Fin 3 → ℝ}
    (hn : 1 ≤ n) (hd : 1 ≤ d) (hF : F.IsHomogeneous d)
    (hCoeffEq22 : ∀ j < n, (wittEvalForm p n F).coeff j = (∏ i, linearWittForm p n (α i) (β i)).coeff j)
    (hprim : ∀ i, (α i).coeff 0 ≠ 0 ∨ (β i).coeff 0 ≠ 0)
    (hind : ∀ i j, i ≠ j → (α i * β j - α j * β i).coeff 0 ≠ 0)
    (hQ : Q ∈ exactWeight p (constDepth n) (PrimeCoordinates.PrimeFieldClosure p) 1 e)
    (hQMem8 : ∀ i, Q ∈ approximationIdeal p (PrimeCoordinates.PrimeFieldClosure p) (constDepth n) n (linearWittForm p n (α i) (β i)) ν)
    (hK : (d - 1) * (n + 2) * (t₀ + 1) ≤ K) (hk : K + e ≤ k) (hκ : 0 ≤ κ) (hLamLowerBound : 0 ≤ lam)
        (hs : 0 ≤ s)
    (hTauZeroNonneg2 : 0 ≤ τ 0) (hTauZeroLe : τ 0 ≤ (1 + s) * lam) (hτ1 : 0 ≤ τ 1) (hTauOneLe : τ 1 ≤ (1 + s) * lam)
    (hτ2 : 0 ≤ τ 2) (hTauTwoLe : τ 2 ≤ (d * (1 + s) - κ) * lam)
    (I : WittMultiIndex (constDepth n)) (hI : (t₀ : ℝ) + indexWeight p 1 I ≤ ν) :
    ∃ P ∈ null p (PrimeCoordinates.PrimeFieldClosure p) n k (graphWittFamily p n F) τ
        (rothVanishingThresholds (lam * ((1 + s) * (K + e) - κ * ((t₀ : ℝ) - 1))) γ₁)
            (fun j f => wittFrobeniusSubstitution p _ _ (MvPolynomial.map (Int.castRingHom _)
                (rothCoordinateMonomials j f)) ^ rothMonomialExponents K
            g j f) 1,
      embedTwoIntoThree p n
          (wittFrobeniusSubstitution p (constDepth n) (PrimeCoordinates.PrimeFieldClosure p) (X 1) ^ K *
              D p (PrimeCoordinates.PrimeFieldClosure p) I Q) - P ∈
        relationSpace p (PrimeCoordinates.PrimeFieldClosure p) n (K + e) (graphWittFamily p n F) * weightAtMost p (fun _ : Fin 3 => n)
            (PrimeCoordinates.PrimeFieldClosure p) 1 (K + e) := by
  have h0 : ∀ l, 1 ≤ constDepth n l := fun _ => hn
  have hIndexWeightNonneg : 0 ≤ indexWeight p 1 I := indexWeight_nonneg (fun _ => zero_le_one) I
  have hk' : (K : ℝ) + e ≤ k := by exact_mod_cast hk
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hDMemAtPoints : ∀ i, D p (PrimeCoordinates.PrimeFieldClosure p) I Q ∈
      approximationIdeal p (PrimeCoordinates.PrimeFieldClosure p) (constDepth n) n (linearWittForm p n (α i) (β i)) (t₀ : ℝ) := by
    intro i
    have := h5 p n (α i) (β i) Q ν ((ν : ℝ) - t₀) I (hQMem8 i) (by linarith)
    rwa [sub_sub_cancel] at this
  have hDWeight : D p (PrimeCoordinates.PrimeFieldClosure p) I Q ∈ exactWeight p (constDepth n)
      (PrimeCoordinates.PrimeFieldClosure p) 1 ((e : ℝ) - indexWeight p 1 I) :=
    diff_mem_weight_eq I hQ
  have hA : wittFrobeniusSubstitution p (constDepth n) (PrimeCoordinates.PrimeFieldClosure p) (X 1) ^ K *
      D p (PrimeCoordinates.PrimeFieldClosure p) I Q ∈
      approximationIdeal p (PrimeCoordinates.PrimeFieldClosure p) (constDepth n) n (wittEvalForm p n F) (t₀ : ℝ) := by
    rw [approximationIdeal_congr hCoeffEq22]
    have hDPointAux := hIsolation p n d t₀ α β (D p (PrimeCoordinates.PrimeFieldClosure p) I Q)
        ((e : ℝ) - indexWeight p 1 I) hn hd hprim hind hDWeight hDMemAtPoints
    rw [← Nat.sub_add_cancel hK, pow_add, mul_assoc]
    exact Ideal.mul_mem_left _ _ hDPointAux
  have hFrobeniusPowWeight : wittFrobeniusSubstitution p (constDepth n) (PrimeCoordinates.PrimeFieldClosure p)
      (X 1) ^ K ∈ exactWeight p (constDepth n) (PrimeCoordinates.PrimeFieldClosure p) 1
      (K : ℝ) := by
    rw [← map_pow]
    exact homogeneous_lift_exactWeight h0 (isHomogeneous_X_pow _ _)
  have hProductMem := weightedHomog_mul_mem hFrobeniusPowWeight hDWeight
  obtain ⟨P, hP, hR⟩ := hS p n d (K + e) t₀ F _ _ κ lam s τ hn hF hProductMem
      (by push_cast; linarith) hA hκ hLamLowerBound hs
    hTauZeroNonneg2 hTauZeroLe hτ1 hTauOneLe hτ2 hTauTwoLe
  rw [Nat.cast_add] at hP
  have hAddSubWeightLe : (K : ℝ) + ((e : ℝ) - indexWeight p 1 I) ≤ (K : ℝ) + e := by linarith
  refine ⟨P, ?_, submodule_mul_le_mul le_rfl (fun x hx => mem_weight_at_most_of_le6 hAddSubWeightLe hx) hR⟩
  have hPUnitWeight : P ∈ weightAtMost p (fun _ : Fin 3 => n) (PrimeCoordinates.PrimeFieldClosure p) 1 (k : ℝ) :=
    mem_weight_at_most_of_le6 hk' (Submodule.mem_inf.1 hP).1
  have hE : (1 + s) * ((K : ℝ) + ((e : ℝ) - indexWeight p 1 I)) ≤ (1 + s) * ((K : ℝ) + e) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hPTauWeight : P ∈ weightAtMost p (fun _ : Fin 3 => n) (PrimeCoordinates.PrimeFieldClosure p) τ
      (lam * ((1 + s) * ((K : ℝ) + e) - κ * ((t₀ : ℝ) - 1))) :=
    mem_weight_at_most_of_le6 (mul_le_mul_of_nonneg_left (by linarith) hLamLowerBound) (Submodule.mem_inf.1 hP).2
  have hMappedDWeight : embedTwoIntoThree p n (D p (PrimeCoordinates.PrimeFieldClosure p) I Q) ∈ weightAtMost p (fun _ : Fin 3 => n)
      (PrimeCoordinates.PrimeFieldClosure p) 1 (k : ℝ) :=
    SevenSlotEmbedding.rename_mem_weightedSubmodule (φ := Fin.castSucc) (fun _ => rfl)
      (mem_weight_at_most_of_le6 (by linarith) (mem_weightAtMost_iff.2 fun a ha => (mem_exactWeight_iff.1 hDWeight a ha).le))
  have hcases : ∀ (M : Submodule (PrimeCoordinates.PrimeFieldClosure p) (CoordPolynomial
      (PrimeCoordinates.PrimeFieldClosure p) fun _ : Fin 3 => n))
      (u : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : Fin 3 => n),
      (u = wittFrobeniusSubstitution p (fun _ : Fin 3 => n) (PrimeCoordinates.PrimeFieldClosure p) (X 1) ^ K ∨ u = 1) →
      P ∈ (Submodule.span (PrimeCoordinates.PrimeFieldClosure p) {u} ⊔ relationSpace p (PrimeCoordinates.PrimeFieldClosure p) n k
          (graphWittFamily p n F) ⊔ M) *
        weightAtMost p (fun _ : Fin 3 => n) (PrimeCoordinates.PrimeFieldClosure p) 1 (k : ℝ) := by
    intro M u hu
    rcases hu with rfl | rfl
    · have h1 : embedTwoIntoThree p n
        (wittFrobeniusSubstitution p (constDepth n) (PrimeCoordinates.PrimeFieldClosure p) (X 1) ^ K *
            D p (PrimeCoordinates.PrimeFieldClosure p) I Q) ∈
          (Submodule.span (PrimeCoordinates.PrimeFieldClosure p) {wittFrobeniusSubstitution p (fun _ : Fin 3 =>
              n) (PrimeCoordinates.PrimeFieldClosure p) (X 1) ^ K} ⊔
            relationSpace p (PrimeCoordinates.PrimeFieldClosure p) n k (graphWittFamily p n F) ⊔ M) * weightAtMost p (fun _ : Fin 3 => n)
                (PrimeCoordinates.PrimeFieldClosure p) 1 (k : ℝ) := by
        rw [map_mul, embed_frobeniusLift_pow]
        exact submodule_mul_le_mul (le_sup_left.trans le_sup_left) le_rfl
          (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) hMappedDWeight)
      have h2 : embedTwoIntoThree p n
          (wittFrobeniusSubstitution p (constDepth n) (PrimeCoordinates.PrimeFieldClosure p) (X 1) ^ K *
              D p (PrimeCoordinates.PrimeFieldClosure p) I Q) - P ∈
          (Submodule.span (PrimeCoordinates.PrimeFieldClosure p) {wittFrobeniusSubstitution p (fun _ : Fin 3 =>
              n) (PrimeCoordinates.PrimeFieldClosure p) (X 1) ^ K} ⊔
            relationSpace p (PrimeCoordinates.PrimeFieldClosure p) n k (graphWittFamily p n F) ⊔ M) * weightAtMost p (fun _ : Fin 3 => n)
                (PrimeCoordinates.PrimeFieldClosure p) 1 (k : ℝ) :=
        submodule_mul_le_mul
            ((relationSpace_mono (graphWittFamily p n F) hk).trans (le_sup_right.trans le_sup_left))
          (fun x hx => mem_weight_at_most_of_le6 (hAddSubWeightLe.trans hk') hx) hR
      have h3 := sub_mem h1 h2
      rwa [sub_sub_cancel] at h3
    · have := Submodule.mul_mem_mul
        (Submodule.mem_span_singleton_self (1 : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : Fin 3 => n)) hPUnitWeight
      rw [one_mul] at this
      exact submodule_mul_le_mul (le_sup_left.trans le_sup_left) le_rfl this
  first | simp only [null] | skip
  refine Submodule.mem_sup_right
      (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨hPUnitWeight, hPTauWeight⟩, (Submodule.mem_iInf _).2 fun f => ?_⟩)
  refine hcases _ _ ?_
  fin_cases f <;> simp [rothCoordinateMonomials, rothMonomialExponents]

end ArithBounds.RothTheorem2
