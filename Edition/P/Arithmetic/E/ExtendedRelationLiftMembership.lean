/- Reading edition
Defines the extended relation polynomials and integer Frobenius lift, proves monotonicity
and homogeneous expansion lemmas, and combines them to place lifted relation slots inside
the required relation ideal products.
-/

module
public import P.Arithmetic.D.DegreeOneWittLiftPolynomial

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.UniformSelection.HasSmallRelation3.ExtendedRelationSystem
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.UniformSelection.Core ArithmeticCore.UniformSelection.SplitGadget DegreeOneLift

variable {α β σ φ : Type} {κ : ℕ}

def to_combined_input (β σ : Type) (κ : ℕ) (a : α) : ExtendedVariable2 α β σ κ := .inl (.inl a)
def constVar (j : Fin 3) : ExtendedVariable2 α β σ κ := .inr (.inl j)
def tVar (b : DegreeExponent2 σ κ) : ExtendedVariable2 α β σ κ := .inr (.inr (.inl b))
def slotDegree (b i : DegreeExponent2 σ κ) : ExtendedVariable2 α β σ κ := .inr (.inr (.inr (.inl (b, i))))
def pairVar2 (b i : DegreeExponent2 σ κ) : ExtendedVariable2 α β σ κ := .inr (.inr (.inr (.inr (b, i))))

def extendedRelation (κ : ℕ) (den : MvPolynomial α ℤ) (num : β → MvPolynomial α ℤ) (e : σ → α) (E : ℕ) :
    RelationIndex5 β σ κ → MvPolynomial (ExtendedVariable2 α β σ κ) ℤ
  | .inl w => rename (to_combined_input β σ κ) den * X (.inl (.inr w)) - rename (to_combined_input β σ κ) (num w)
  | .inr (.inl j) => if j = 0 then X (constVar 0) - rename (to_combined_input β σ κ) den else X (constVar 2) - (1 + X (constVar 1) * X (constVar 0) ^ E)
  | .inr (.inr (b, i)) => X (pairVar2 b i) - (X (tVar b) * rename (to_combined_input β σ κ ∘ e) (monomial i.1 1) + X (constVar 2) * X (slotDegree b i))

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def frobeniusLiftInt (p : ℕ) [Fact p.Prime] (n : ℕ) (ι : Type) : MvPolynomial ι ℤ →+* JetCoeffIndex (PrimeCoordinates.PrimeFieldClosure p) n ι :=
  (wittFrobeniusSubstitution p (fun _ : ι => n) (PrimeCoordinates.PrimeFieldClosure p)).toRingHom.comp (MvPolynomial.map (Int.castRingHom _))

theorem intFrobeniusLift_apply {ι : Type} (F : MvPolynomial ι ℤ) :
    frobeniusLiftInt p n ι F = wittFrobeniusSubstitution p (fun _ : ι => n) (PrimeCoordinates.PrimeFieldClosure p) (MvPolynomial.map (Int.castRingHom _) F) := rfl

theorem intFrobeniusLift_X {ι : Type} (l : ι) : frobeniusLiftInt p n ι (X l) = frobeniusCoord p (PrimeCoordinates.PrimeFieldClosure p) n l := by
  rw [intFrobeniusLift_apply, map_X, wittFrobeniusSubstitution, aeval_X, frobeniusCoord]

theorem frobeniusLiftInt_eq_aeval {ι : Type} (F : MvPolynomial ι ℤ) : frobeniusLiftInt p n ι F = aeval (frobeniusCoord p (PrimeCoordinates.PrimeFieldClosure p) n) F := by
  have : frobeniusLiftInt p n ι = (aeval (frobeniusCoord p (PrimeCoordinates.PrimeFieldClosure p) n) : MvPolynomial ι ℤ →ₐ[ℤ] _).toRingHom :=
    ringHom_ext (fun r => by simp) fun l => by simp [intFrobeniusLift_X]
  exact DFunLike.congr_fun this F

theorem weightAtMost_mono2 {ι : Type} {K : Type} [Field K] {ω : ι → ℝ} {x y : ℝ} (h : x ≤ y) :
    weightAtMost p (fun _ : ι => n) K ω x ≤ weightAtMost p (fun _ : ι => n) K ω y := fun _ hA => mem_weightAtMost_of_le8 hA h

theorem relationSpace_mono4 {ι κ' : Type} {K : Type} [Field K] {k k' : ℕ} (h : k ≤ k') (r : CoordinateFamily p κ' (JetCoeffIndex K n ι)) :
    relationSpace p K n k r ≤ relationSpace p K n k' r := Submodule.map_mono (inf_le_inf_left _ (weightAtMost_mono2 (Nat.cast_le.2 h)))

theorem weightAtMost_scale_of_le {ι : Type} {K : Type} [Field K] {τ : ι → ℝ} {t₀ c : ℝ} {A : JetCoeffIndex K n ι} (h₀ : 0 ≤ t₀) (hτ : ∀ l, τ l ≤ t₀)
    (h : A ∈ weightAtMost p _ K 1 c) : A ∈ weightAtMost p _ K τ (t₀ * c) := by
  refine mem_weightAtMost_iff.2 fun a ha => (indexWeight_mono hτ a).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (mem_weightAtMost_iff.1 h a ha) h₀)
  simp only [indexWeight, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, nsmul_eq_mul, Pi.one_apply]
  exact Finset.sum_congr rfl fun v _ => by ring

theorem homogeneous_eq_sum_exactDegree [Fintype (DegreeExponent2 σ κ)] {K : Type} [CommRing K] {h : MvPolynomial σ K} (hh : h.IsHomogeneous κ) :
    h = ∑ i : DegreeExponent2 σ κ, h.coeff i.1 • monomial i.1 (1 : K) := by
  classical
  ext a
  simp only [coeff_sum, coeff_smul, coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases ha : a.degree = κ
  · rw [Finset.sum_eq_single ⟨a, ha⟩ (fun i _ hi => if_neg fun e => hi (Subtype.ext e)) (by simp), if_pos rfl]
  · rw [hh.coeff_eq_zero ha]
    exact (Finset.sum_eq_zero fun i _ => if_neg fun e : i.1 = a => ha (e ▸ i.2)).symm

theorem truncEq_of_truncate_eq {S : Type} [CommRing S] {x y : WittVector p S}
    (h : WittVector.truncate n x = WittVector.truncate n y) : WittCoeffAgreement n x y := fun j hj => by
  simpa only [WittVector.coeff_truncate] using congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) h

theorem denominatorPower_eq_lift (hB : FrobeniusLiftProperties) [Fintype α] [Fintype β] (hn : 0 < n) (den : MvPolynomial α ℤ) :
    denominatorFrobeniusPower p (PrimeCoordinates.PrimeFieldClosure p) n (β := β) (up p den) = frobeniusLiftInt p n _ (rename .inl den) := by
  rw [intFrobeniusLift_apply, (hB p _ _ n hn).1, denominatorFrobeniusPower, evalWitt_up_eq_aeval, aeval_rename]
  rfl

theorem extended_relation_membership (hT : QuantitativeInputs) (h3 : WittFamilyDegreeEstimate) (hB : FrobeniusLiftProperties) [Fintype α] [Fintype β] [Fintype (DegreeExponent2 σ κ)]
    (hn : 0 < n) {k a t E k' tolerance3 : ℕ} (hk : 0 < k) {den : MvPolynomial α ℤ} {num : β → MvPolynomial α ℤ} {e : σ → α}
    {u : φ → α} (hden : den.totalDegree ≤ k) {P : JetCoeffIndex (PrimeCoordinates.PrimeFieldClosure p) n (α ⊕ β)}
    {𝒳 : Submodule (PrimeCoordinates.PrimeFieldClosure p) (JetCoeffIndex (PrimeCoordinates.PrimeFieldClosure p) n (α ⊕ β))}
    (out : WittSubspaceConditions p (PrimeCoordinates.PrimeFieldClosure p) n (up p den) (fun l => up p (num l)) e u a t κ E k' P 𝒳)
    {τ : ExtendedVariable2 α β σ κ → ℝ} {γ₀ : ℝ} {γ : ℕ → ℝ} (hτ : ∀ l, 0 ≤ τ (.inl l) ∧ τ (.inl l) ≤ k) (hGammaNonneg2 : 0 ≤ γ₀)
    (hP : P ∈ weightAtMost p _ _ (τ ∘ .inl) γ₀) (hStepAux5 : γ 0 = k * k') (g1 : γ 1 = a * γ₀ + k * t) (g2 : 0 ≤ γ 2)
    (hy : ∀ b i, τ (pairVar2 b i) ≤ γ 2) (hKAux3 : 2 * (k' + k * E + κ + 1) + 2 ≤ tolerance3) :
    ∃ h : MvPolynomial σ (PrimeCoordinates.PrimeFieldClosure p), h ≠ 0 ∧ h.IsHomogeneous κ ∧ ∀ b,
      ∑ i : DegreeExponent2 σ κ, h.coeff i.1 • frobeniusLiftInt p n _ (X (pairVar2 b i)) ∈
        null p (PrimeCoordinates.PrimeFieldClosure p) n tolerance3 (fun i => aeval (wittVariables p (fun _ => n) (PrimeCoordinates.PrimeFieldClosure p)) (extendedRelation κ den num e E i)) τ γ
          (slot_optional_label_card_le (frobeniusLiftInt p n _ (X (constVar 2))) fun f => frobeniusLiftInt p n _ (X (to_combined_input β σ κ (u f))) ^ a) 3 := by
  obtain ⟨-, -, -, hIterRegular, -⟩ := hT p (PrimeCoordinates.PrimeFieldClosure p) n
  obtain ⟨pd, -, -, pb, dominanceTransferBound⟩ := hIterRegular (Sum.inl : α ⊕ β → ExtendedVariable2 α β σ κ) Sum.inl_injective
  obtain ⟨b1, b2, first_index_card_le_two_pow_T, -⟩ := hB p (PrimeCoordinates.PrimeFieldClosure p) (ExtendedVariable2 α β σ κ) n hn
  obtain ⟨h, h0, hh, htop⟩ := out.top
  set π := pull p (PrimeCoordinates.PrimeFieldClosure p) n (Sum.inl : α ⊕ β → ExtendedVariable2 α β σ κ) with hπ
  set r : CoordinateFamily p (RelationIndex5 β σ κ) (JetCoeffIndex (PrimeCoordinates.PrimeFieldClosure p) n (ExtendedVariable2 α β σ κ)) :=
    fun i => aeval (wittVariables p (fun _ => n) (PrimeCoordinates.PrimeFieldClosure p)) (extendedRelation κ den num e E i) with hr
  set transpose_killing_mul := k' + k * E + κ + 1 with hkLeT
  have levelStepCount : (k' : ℝ) ≤ transpose_killing_mul := Nat.cast_le.2 (by omega)
  have hRelationsMem : ∀ i, frobeniusLiftInt p n _ (extendedRelation κ den num e E i) ∈ relationSpace p _ n transpose_killing_mul r := fun i => by
    rw [intFrobeniusLift_apply, b1]
    exact b2 _ r transpose_killing_mul i (by omega)
  have hPiRename : ∀ F, π (frobeniusLiftInt p n _ F) = frobeniusLiftInt p n _ (rename .inl F) := fun F => by
    rw [intFrobeniusLift_apply, pb, intFrobeniusLift_apply, map_rename]
  have hPiDen : π (denominatorFrobeniusPower p _ n (up p den)) = frobeniusLiftInt p n _ (rename (to_combined_input β σ κ) den) := by
    rw [denominatorPower_eq_lift hB hn, hPiRename, rename_rename]
    rfl
  have hPiCompat : ∀ l, π (leftVariableFrobeniusPower p _ n l) = frobeniusLiftInt p n _ (X (to_combined_input β σ κ l)) := fun l => by
    have : leftVariableFrobeniusPower p (PrimeCoordinates.PrimeFieldClosure p) n (β := β) l = frobeniusLiftInt p n _ (X (.inl l)) := (intFrobeniusLift_X _).symm
    rw [this, hPiRename, rename_X]
    rfl
  have hPiWeight2 : ∀ {A}, A ∈ weightAtMost p _ _ 1 k' → π A ∈ weightAtMost p _ _ 1 transpose_killing_mul := fun hA => mem_weightAtMost_of_le8 (pd 1 _ _ hA) levelStepCount
  have hMapRelations : (relationSpace p _ n k' (rel p _ n (up p den) fun l => up p (num l))).map π.toLinearMap ≤ relationSpace p _ n transpose_killing_mul r := by
    refine (dominanceTransferBound Sum.inl _ r k' Sum.inl_injective fun w => ?_).trans (relationSpace_mono4 (by omega) r)
    refine truncEq_of_truncate_eq ?_
    have tr : ∀ l, WittVector.truncate n (WittVector.map π.toRingHom (wittVariables p (fun _ => n) (PrimeCoordinates.PrimeFieldClosure p) l)) =
        WittVector.truncate n (wittVariables p (fun _ => n) (PrimeCoordinates.PrimeFieldClosure p) (.inl l : ExtendedVariable2 α β σ κ)) := fun l =>
      truncate_map_ev_genericWitt (dep := fun _ => n) (fun s => wittVariables p (fun _ => n) (PrimeCoordinates.PrimeFieldClosure p) (.inl s : ExtendedVariable2 α β σ κ)) l
    simp only [hr, rel, extendedRelation, evalWitt_up_eq_aeval, map_sub, map_mul, aeval_X, aeval_rename, ringHom_aeval2, tr]
    rfl
  have hPiMulWeight : ∀ {N : Submodule (PrimeCoordinates.PrimeFieldClosure p) _} {N' : Submodule (PrimeCoordinates.PrimeFieldClosure p) _} {A}, A ∈ N * weightAtMost p _ _ 1 k' → N.map π.toLinearMap ≤ N' → π A ∈ N' * weightAtMost p _ _ 1 transpose_killing_mul := by
    intro N N' A hA hN
    have := Submodule.mem_map_of_mem (f := π.toLinearMap) hA
    rw [Submodule.map_mul] at this
    refine mul_le_mul' hN ?_ this
    rintro _ ⟨x, hx, rfl⟩
    exact hPiWeight2 hx
  have hVarWeightOne : ∀ l, frobeniusLiftInt p n (ExtendedVariable2 α β σ κ) (X l) ∈ weightAtMost p _ _ 1 1 := fun l => intFrobeniusLift_X (p := p) (n := n) l ▸ frobeniusCoord_mem_weightAtMost hn l
  have k1_2 : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have hDenWeight : frobeniusLiftInt p n _ (rename (to_combined_input β σ κ) den) ∈ weightAtMost p _ _ 1 k := by
    rw [frobeniusLiftInt_eq_aeval]
    exact aeval_frobeniusCoord_mem_weightAtMost hn ((totalDegree_rename_le _ _).trans hden)
  have hFrob : π (wittFrobeniusSubstitution p _ _ (rename (fun s => Sum.inl (e s)) h)) =
      ∑ i : DegreeExponent2 σ κ, h.coeff i.1 • frobeniusLiftInt p n _ (rename (to_combined_input β σ κ ∘ e) (monomial i.1 1)) := by
    rw [pb, rename_rename]
    conv_lhs => rw [homogeneous_eq_sum_exactDegree hh]
    simp only [map_sum, map_smul, intFrobeniusLift_apply, map_rename, map_monomial, map_one]
    rfl
  refine ⟨h, h0, hh, fun b => h3 p _ _ _ φ n transpose_killing_mul tolerance3 r τ γ _ (frobeniusLiftInt p n _ (X (constVar 1)))
    (frobeniusLiftInt p n _ (rename (to_combined_input β σ κ) den) ^ E) (π (wittFrobeniusSubstitution p _ _ (rename (fun s => Sum.inl (e s)) h)))
    (frobeniusLiftInt p n _ (X (tVar b))) (∑ i : DegreeExponent2 σ κ, h.coeff i.1 • frobeniusLiftInt p n _ (X (slotDegree b i))) _ _ (𝒳.map π.toLinearMap) hKAux3
    (by omega) ?_ (hVarWeightOne _) ?_ (hVarWeightOne _) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · have hrZeroCond := hRelationsMem (.inr (.inl 0))
    have r1 := hRelationsMem (.inr (.inl 1))
    simp only [extendedRelation, if_true, one_ne_zero, if_false, map_sub, map_add, map_one, map_mul, map_pow] at hrZeroCond r1
    have interp := (Commute.all (frobeniusLiftInt p n (ExtendedVariable2 α β σ κ) (X (constVar 0))) (frobeniusLiftInt p n _ (rename (to_combined_input β σ κ) den))).geom_sum₂_mul E
    have hS : frobeniusLiftInt p n (ExtendedVariable2 α β σ κ) (X (constVar 1)) * ∑ i ∈ Finset.range E, frobeniusLiftInt p n _ (X (constVar 0)) ^ i *
        frobeniusLiftInt p n _ (rename (to_combined_input β σ κ) den) ^ (E - 1 - i) ∈ weightAtMost p _ _ 1 transpose_killing_mul := by
      refine mem_weightAtMost_of_le8 (mul_mem_weightAtMost (hVarWeightOne _) (Submodule.sum_mem _ fun i hi => mem_weightAtMost_of_le8 (y := (k * E : ℕ))
        (mul_mem_weightAtMost (pow_mem_weight_le (mem_weightAtMost_of_le8 (hVarWeightOne _) k1_2) i) (pow_mem_weight_le hDenWeight _)) ?_)) (by exact_mod_cast (by omega : 1 + k * E ≤ transpose_killing_mul))
      have : i * k + (E - 1 - i) * k ≤ k * E := by
        rw [← add_mul, mul_comm]
        exact Nat.mul_le_mul_left k (by have := Finset.mem_range.1 hi; omega)
      exact_mod_cast this
    have one : (1 : JetCoeffIndex (PrimeCoordinates.PrimeFieldClosure p) n (ExtendedVariable2 α β σ κ)) ∈ weightAtMost p _ _ 1 transpose_killing_mul :=
      mem_weightAtMost_of_le8 (by simpa using pow_mem_weight_le (hVarWeightOne (constVar 0)) 0) (Nat.cast_nonneg _)
    convert add_mem (Submodule.mul_mem_mul r1 one) (Submodule.mul_mem_mul hrZeroCond hS) using 1
    linear_combination (-frobeniusLiftInt p n (ExtendedVariable2 α β σ κ) (X (constVar 1))) * interp
  · exact mem_weightAtMost_of_le8 (pow_mem_weight_le hDenWeight E) (by exact_mod_cast (by rw [mul_comm]; omega : E * k ≤ transpose_killing_mul))
  · exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hVarWeightOne _)
  · rw [hFrob]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    rw [frobeniusLiftInt_eq_aeval]
    refine aeval_frobeniusCoord_mem_weightAtMost hn ((totalDegree_rename_le _ _).trans ((totalDegree_monomial_le _ _).trans ?_))
    have : i.1.sum (fun _ => id) = κ := i.2
    omega
  · exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hVarWeightOne _)
  · refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    have := first_index_card_le_two_pow_T (X (pairVar2 b i)) τ (γ 2) g2 fun l hl => by
      rw [vars_X, Finset.mem_singleton] at hl
      exact hl ▸ hy b i
    rw [intFrobeniusLift_apply, map_X]
    simpa using this
  · exact Submodule.map_le_iff_le_comap.2 fun _ hx => hPiWeight2 (out.deg hx)
  · exact Submodule.map_le_iff_le_comap.2 fun _ hx => g1 ▸ pd τ _ _ (out.tau _ k γ₀ (Nat.cast_nonneg _) hτ hGammaNonneg2 hP hx)
  · rintro f _ ⟨x, hx, rfl⟩
    obtain ⟨B, hB1, hTwoLe, hProbBound⟩ := out.loc f x hx
    have e1 : π.toLinearMap x - frobeniusLiftInt p n _ (X (to_combined_input β σ κ (u f))) ^ a * π B = π (x - leftVariableFrobeniusPower p _ n (u f) ^ a * B) := by
      rw [map_sub, map_mul, map_pow, hPiCompat]
      rfl
    have d1 := sub_mem (out.deg hx) hTwoLe
    refine ⟨π B, hPiWeight2 hB1, e1 ▸ hPiWeight2 d1, e1 ▸ hStepAux5 ▸ pd τ _ _ (weightAtMost_scale_of_le (Nat.cast_nonneg _) (fun l => (hτ l).2) d1), ?_⟩
    rw [e1, ← hPiDen, ← map_pow, ← map_mul]
    exact hPiMulWeight hProbBound hMapRelations
  · rw [← hPiDen, ← map_pow, ← map_mul]
    exact hPiMulWeight htop ((Submodule.map_sup _ _ _).trans_le (sup_le_sup_left hMapRelations _))
  · rw [hFrob, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun i _ => ?_
    have := Submodule.smul_mem _ (h.coeff i.1) (hRelationsMem (.inr (.inr (b, i))))
    simpa only [extendedRelation, map_sub, map_add, map_mul, smul_sub, smul_add, mul_smul_comm] using this

end ArithmeticCore.UniformSelection.HasSmallRelation3.ExtendedRelationSystem
