/- Reading edition
Collects monotonicity facts for weight filtrations and relation spaces and a renaming
identity for Frobenius lifts, then assembles hypotheses to place a derivative-twisted
auxiliary polynomial in a product submodule.
-/

module
public import P.Roth.B.BinaryWittAuxiliaryConstructionCriteria
public import P.CoordinateModels.W.WittWeightFiltrationsAndAnnihilators
public import P.CoordinateModels.F.FrobeniusDescentForWittPolynomials
public import P.CoordinateModels.R.ReindexingAndWeightFiltrations

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

private theorem weight_ideal_eq_of_coeff_eq {ι : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {dep : ι → ℕ}
    {n : ℕ} {f g : WittVector p (CoordPolynomial K dep)} (h : ∀ j < n, f.coeff j = g.coeff j) (t : ℝ) :
    weightIdeal2 p K dep n f t = weightIdeal2 p K dep n g t := by
  have he : ev K (fun _ : Unit => n) (fun _ => f) = ev K (fun _ : Unit => n) (fun _ => g) :=
    MvPolynomial.algHom_ext fun v => by
      simp only [ev, aeval_X]
      exact h v.1.2 v.2
  rw [weightIdeal2, weightIdeal2, he]

private theorem weight_at_most_mono18 {ι : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {dep : ι → ℕ}
    {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') {Q : CoordPolynomial K dep} (hQ : Q ∈ weightAtMost p dep K ω γ) : Q ∈ weightAtMost p dep K ω γ' :=
  mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 hQ a ha).trans h

private theorem relation_space_mono_of_le {ι κ : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n k k' : ℕ}
    (r : CoordinateFamily p κ (CoordPolynomial K fun _ : ι => n)) (h : k ≤ k') : relationSpace p K n k r ≤ relationSpace p K n k' r := by
  have hk : (k : ℝ) ≤ k' := by exact_mod_cast h
  exact Submodule.map_mono (inf_le_inf_left _ fun x hx => weight_at_most_mono18 hk hx)

private theorem witt_submodule_mul_le_mul {ι : Type} {K : Type} [Field K] {dep : ι → ℕ} {M N M' N' : Submodule K (CoordPolynomial K dep)}
    (hM : M ≤ M') (hN : N ≤ N') : M * N ≤ M' * N' :=
  Submodule.mul_le.2 fun m hm x hx => Submodule.mul_mem_mul (hM hm) (hN hx)

private theorem rename_frobeniusLift_X_one_pow {p : ℕ} [Fact p.Prime] {n : ℕ} (K : ℕ) :
    binaryToTernaryCoords p n (wittFrobeniusSubstitution p (binaryDepth n) (PrimeCoordinates.PrimeFieldClosure p) (X 1) ^ K) =
      wittFrobeniusSubstitution p (fun _ : Fin 3 => n) (PrimeCoordinates.PrimeFieldClosure p) (X 1) ^ K := by
  have hu : binaryToTernaryCoords p n ((wittVariables p (binaryDepth n) (PrimeCoordinates.PrimeFieldClosure p) 1).coeff 0) =
      (wittVariables p (fun _ : Fin 3 => n) (PrimeCoordinates.PrimeFieldClosure p) 1).coeff 0 := by
    have := congrArg (fun w => WittVector.coeff w 0)
      (SevenSlotEmbedding.wittMap_rename_genericWitt (p := p) (K := PrimeCoordinates.PrimeFieldClosure p) (φ := Fin.castSucc)
        (dep := fun _ : Fin 3 => n) (depPrime := binaryDepth n) (fun _ => rfl) 1)
    simp only [WittVector.map_coeff] at this
    exact this
  rw [map_pow, wittFrobeniusSubstitution, wittFrobeniusSubstitution, aeval_X, aeval_X, map_pow, hu]

theorem exists_binary_relation_space_reduction (hS : BinaryWeightedRelationReduction) (h6 : LinearIdealProductTransfer)
    (h5 : LinearIdealDerivativeBound) {p : ℕ} [Fact p.Prime]
    {n d k K g e t₀ ν : ℕ} {κ lam s γ₁ : ℝ} {F : MvPolynomial (Fin 2) ℤ}
    {α β : Fin d → WittVector p (PrimeCoordinates.PrimeFieldClosure p)} {Q : CoordPolynomial
        (PrimeCoordinates.PrimeFieldClosure p) (binaryDepth n)} {τ : Fin 3 → ℝ}
    (hn : 1 ≤ n) (hd : 1 ≤ d) (hF : F.IsHomogeneous d)
    (hFAux5 : ∀ j < n, (binaryFormWittEval p n F).coeff j = (∏ i, wittLinearForm p n (α i) (β i)).coeff j)
    (hprim : ∀ i, (α i).coeff 0 ≠ 0 ∨ (β i).coeff 0 ≠ 0)
    (hind : ∀ i j, i ≠ j → (α i * β j - α j * β i).coeff 0 ≠ 0)
    (hQ : Q ∈ exactWeight p (binaryDepth n) (PrimeCoordinates.PrimeFieldClosure p) 1 e)
    (hQMem8 : ∀ i, Q ∈ weightIdeal2 p (PrimeCoordinates.PrimeFieldClosure p) (binaryDepth n) n (wittLinearForm p n (α i) (β i)) ν)
    (hK : (d - 1) * (n + 2) * (t₀ + 1) ≤ K) (hk : K + e ≤ k) (hκ : 0 ≤ κ) (hLamLowerBound : 0 ≤ lam) (hs : 0 ≤ s)
    (hTauZeroNonneg2 : 0 ≤ τ 0) (hTauZeroLe : τ 0 ≤ (1 + s) * lam) (hτ1 : 0 ≤ τ 1) (hTauOneLe : τ 1 ≤ (1 + s) * lam)
    (hτ2 : 0 ≤ τ 2) (hTauTwoLe : τ 2 ≤ (d * (1 + s) - κ) * lam)
    (I : WittMultiIndex (binaryDepth n)) (hI : (t₀ : ℝ) + indexWeight p 1 I ≤ ν) :
    ∃ P ∈ null p (PrimeCoordinates.PrimeFieldClosure p) n k (binaryFormRelationFamily p n F) τ
        (rothVanishingThresholds (lam * ((1 + s) * (K + e) - κ * ((t₀ : ℝ) - 1))) γ₁) (fun j f =>
            wittFrobeniusSubstitution p _ _ (MvPolynomial.map (Int.castRingHom _)
            (rothCoordinateMonomials j f)) ^ rothMonomialExponents K g j f) 1,
      binaryToTernaryCoords p n (wittFrobeniusSubstitution p (binaryDepth n) (PrimeCoordinates.PrimeFieldClosure p)
          (X 1) ^ K * D p (PrimeCoordinates.PrimeFieldClosure p) I Q) - P ∈
        relationSpace p (PrimeCoordinates.PrimeFieldClosure p) n (K + e) (binaryFormRelationFamily p n F) *
            weightAtMost p (fun _ : Fin 3 => n) (PrimeCoordinates.PrimeFieldClosure p) 1 (K + e) := by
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
    rw [weight_ideal_eq_of_coeff_eq hFAux5]
    have hProduct2 := h6 p n d t₀ α β (D p (PrimeCoordinates.PrimeFieldClosure p) I Q) ((e :
        ℝ) - indexWeight p 1 I) hn hd hprim hind hDWeight hDMemAtPoints
    rw [← Nat.sub_add_cancel hK, pow_add, mul_assoc]
    exact Ideal.mul_mem_left _ _ hProduct2
  have hyAux : wittFrobeniusSubstitution p (binaryDepth n) (PrimeCoordinates.PrimeFieldClosure p) (X 1) ^ K ∈
      exactWeight p (binaryDepth n) (PrimeCoordinates.PrimeFieldClosure p) 1 (K : ℝ) := by
    rw [← map_pow]
    exact homogeneous_lift_exactWeight h0 (isHomogeneous_X_pow _ _)
  have hProdLe := weightedHomog_mul_mem hyAux hDWeight
  obtain ⟨P, hP, hR⟩ := hS p n d (K + e) t₀ F _ _ κ lam s τ hn hF hProdLe (by push_cast; linarith) hA hκ hLamLowerBound hs
    hTauZeroNonneg2 hTauZeroLe hτ1 hTauOneLe hτ2 hTauTwoLe
  rw [Nat.cast_add] at hP
  have hAddSubWeightLe : (K : ℝ) + ((e : ℝ) - indexWeight p 1 I) ≤ (K : ℝ) + e := by linarith
  refine ⟨P, ?_, witt_submodule_mul_le_mul le_rfl (fun x hx => weight_at_most_mono18 hAddSubWeightLe hx) hR⟩
  have hPUnitWeight : P ∈ weightAtMost p (fun _ : Fin 3 => n) (PrimeCoordinates.PrimeFieldClosure p) 1 (k : ℝ) :=
    weight_at_most_mono18 hk' (Submodule.mem_inf.1 hP).1
  have hE : (1 + s) * ((K : ℝ) + ((e : ℝ) - indexWeight p 1 I)) ≤ (1 + s) * ((K : ℝ) + e) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hPTauWeight : P ∈ weightAtMost p (fun _ : Fin 3 => n) (PrimeCoordinates.PrimeFieldClosure p) τ
      (lam * ((1 + s) * ((K : ℝ) + e) - κ * ((t₀ : ℝ) - 1))) :=
    weight_at_most_mono18 (mul_le_mul_of_nonneg_left (by linarith) hLamLowerBound) (Submodule.mem_inf.1 hP).2
  have hDLower : binaryToTernaryCoords p n (D p (PrimeCoordinates.PrimeFieldClosure p) I Q) ∈ weightAtMost p (fun _ :
      Fin 3 => n) (PrimeCoordinates.PrimeFieldClosure p) 1 (k : ℝ) :=
    SevenSlotEmbedding.rename_mem_weightedSubmodule (φ := Fin.castSucc) (fun _ => rfl)
      (weight_at_most_mono18 (by linarith) (mem_weightAtMost_iff.2 fun a ha => (mem_exactWeight_iff.1 hDWeight a ha).le))
  have hcases : ∀ (M : Submodule (PrimeCoordinates.PrimeFieldClosure p) (CoordPolynomial
      (PrimeCoordinates.PrimeFieldClosure p) fun _ : Fin 3 =>
      n)) (u : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : Fin 3 => n),
      (u = wittFrobeniusSubstitution p (fun _ : Fin 3 => n) (PrimeCoordinates.PrimeFieldClosure p) (X 1) ^ K ∨ u = 1) →
      P ∈ (Submodule.span (PrimeCoordinates.PrimeFieldClosure p) {u} ⊔ relationSpace p
          (PrimeCoordinates.PrimeFieldClosure p) n k (binaryFormRelationFamily p n F) ⊔ M) *
        weightAtMost p (fun _ : Fin 3 => n) (PrimeCoordinates.PrimeFieldClosure p) 1 (k : ℝ) := by
    intro M u hu
    rcases hu with rfl | rfl
    · have h1 : binaryToTernaryCoords p n (wittFrobeniusSubstitution p (binaryDepth n)
        (PrimeCoordinates.PrimeFieldClosure p) (X 1) ^ K * D p (PrimeCoordinates.PrimeFieldClosure p) I Q) ∈
          (Submodule.span (PrimeCoordinates.PrimeFieldClosure p) {wittFrobeniusSubstitution p (fun _ : Fin 3 =>
              n) (PrimeCoordinates.PrimeFieldClosure p) (X 1) ^ K} ⊔
            relationSpace p (PrimeCoordinates.PrimeFieldClosure p) n k (binaryFormRelationFamily p n F) ⊔ M) *
                weightAtMost p (fun _ : Fin 3 => n) (PrimeCoordinates.PrimeFieldClosure p) 1 (k : ℝ) := by
        rw [map_mul, rename_frobeniusLift_X_one_pow]
        exact witt_submodule_mul_le_mul (le_sup_left.trans le_sup_left) le_rfl
          (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) hDLower)
      have h2 : binaryToTernaryCoords p n (wittFrobeniusSubstitution p (binaryDepth n)
          (PrimeCoordinates.PrimeFieldClosure p) (X 1) ^ K * D p (PrimeCoordinates.PrimeFieldClosure p) I Q) - P ∈
          (Submodule.span (PrimeCoordinates.PrimeFieldClosure p) {wittFrobeniusSubstitution p (fun _ : Fin 3 =>
              n) (PrimeCoordinates.PrimeFieldClosure p) (X 1) ^ K} ⊔
            relationSpace p (PrimeCoordinates.PrimeFieldClosure p) n k (binaryFormRelationFamily p n F) ⊔ M) *
                weightAtMost p (fun _ : Fin 3 => n) (PrimeCoordinates.PrimeFieldClosure p) 1 (k : ℝ) :=
        witt_submodule_mul_le_mul ((relation_space_mono_of_le (binaryFormRelationFamily p n F) hk).trans (le_sup_right.trans le_sup_left))
          (fun x hx => weight_at_most_mono18 (hAddSubWeightLe.trans hk') hx) hR
      have h3 := sub_mem h1 h2
      rwa [sub_sub_cancel] at h3
    · have := Submodule.mul_mem_mul (Submodule.mem_span_singleton_self (1 : CoordPolynomial
        (PrimeCoordinates.PrimeFieldClosure p) fun _ : Fin 3 => n)) hPUnitWeight
      rw [one_mul] at this
      exact witt_submodule_mul_le_mul (le_sup_left.trans le_sup_left) le_rfl this
  first | simp only [null] | skip
  refine Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨hPUnitWeight, hPTauWeight⟩,
      (Submodule.mem_iInf _).2 fun f => ?_⟩)
  refine hcases _ _ ?_
  fin_cases f <;> simp [rothCoordinateMonomials, rothMonomialExponents]

end ArithmeticCore.Roth2
