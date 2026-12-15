/- Reading edition
Establishes height scale properties and Frobenius lifting identities for Witt vector
polynomial evaluation, then combines them to deduce determinant vanishing for the
auxiliary relation system.
-/

import P.NumberFields.P.PeriodBoundStatementInterfaces
import P.NumberFields.A.ArchimedeanPlacementAndUnitAdjustment
import P.Vojta.F.FrobeniusRelationsAndHouseBounds

namespace ArithmeticCore.NumberFields.Constants2
open NumberField Module

private theorem log_root_discriminant_nonneg (F : Type) [Field F] [NumberField F] : 0 ≤ logRootDiscriminant F := by
  unfold logRootDiscriminant
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply Real.log_nonneg
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)

private theorem one_le_one_add_log_finrank (F : Type) [Field F] [NumberField F] :
    1 ≤ 1 + Real.log (finrank ℚ F) := by
  have : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg (by exact_mod_cast Module.finrank_pos)
  linarith

theorem heightScale_properties_hold : heightScaleProperties := by
  intro F _ _
  have hd := one_le_one_add_log_finrank F
  have hD : 1 ≤ 1 + logRootDiscriminant F := by linarith [log_root_discriminant_nonneg F]
  refine ⟨by simp [logDegreeDiscScale, fieldConstant2], fun B => ⟨?_, ?_, fun B' hB => ?_⟩⟩
  · unfold logDegreeDiscScale
    linarith [one_le_pow₀ (n := B) hd]
  · unfold degreeDiscriminantBound2 logDegreeDiscScale
    ring
  · unfold logDegreeDiscScale
    exact add_le_add (pow_le_pow_right₀ hd hB) le_rfl

end ArithmeticCore.NumberFields.Constants2

noncomputable section
namespace ArithmeticCore.ExtendedVars.ArithmeticHeightEstimates
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.UniformSelection.WittPolynomialInputs ArithmeticCore.UniformSelection.IntegralCoefficientBound ArithmeticCore.NumberFields
  ArithmeticCore.NumberFields.Constants2 ArithmeticCore.V.QuotientAndDeterminantSizeBounds.FrobeniusLiftRelations
open ArithmeticCore.V.QuotientAndDeterminantSizeBounds (IsLiftData)

namespace wittVanishingOfInputs

section degrees
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem weight_mem_of_uniform_bound {ω : ι → ℝ} {t c : ℝ} (ht : ∀ l, ω l ≤ t) (hScalarCondition : 0 ≤ t) {Q : CoordPolynomial K dep}
    (hQ : Q ∈ weightAtMost p dep K 1 c) : Q ∈ weightAtMost p dep K ω (t * c) := by
  rw [mem_weightAtMost_iff] at hQ ⊢
  intro a ha
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hQ a ha) hScalarCondition)
  simp only [indexWeight, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, Pi.one_apply, one_mul,
      nsmul_eq_mul]
  refine Finset.sum_le_sum fun v _ => ?_
  have hNonneg : 0 ≤ coordWeight p v := by unfold coordWeight; positivity
  have := mul_le_mul_of_nonneg_right (ht v.1.1) hNonneg
  have ha0 : (0 : ℝ) ≤ a v := Nat.cast_nonneg _
  nlinarith
end degrees

section values
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]

omit [CharP K p] in
theorem ev_frobeniusLift_eq (m : ℕ) {ι : Type} (x : CoordinateFamily p ι K) (P : MvPolynomial ι K) :
    ev K (fun _ : ι => m + 1) x (wittFrobeniusSubstitution p (fun _ : ι => m + 1) K P) =
        eval (fun l => (x l).coeff 0 ^ p ^ m) P := by
  have h : (ev K (fun _ : ι => m + 1) x).comp (wittFrobeniusSubstitution p (fun _ : ι => m + 1) K) =
      aeval fun l => (x l).coeff 0 ^ p ^ m := by
    refine MvPolynomial.algHom_ext fun l => ?_
    rw [AlgHom.comp_apply, frobenius_lift_X3, map_pow, aeval_X]
    exact congrArg (· ^ p ^ m) (ev_X _ _)
  rw [← coe_aeval_eq_eval, ← h]
  rfl

theorem coeff_zero_eval_pow (m : ℕ) {γ : Type} (z : γ → WittVector p K)
    (P : MvPolynomial γ (WittVector p K)) :
    (eval z P).coeff 0 ^ p ^ m = eval (fun l => (z l).coeff 0 ^ p ^ m) (map (iteratedFrobeniusCoeff K m) P) := by
  have h : eval z P = eval₂ (RingHom.id _) z P := rfl
  rw [← iteratedFrobeniusCoeff_apply, h, eval₂_comp_left, eval_map]
  rfl

theorem homogeneous_eq_sum_monomials {σ μ : Type} [Fintype μ] {h : MvPolynomial σ K} {κ : ℕ}
    (mon : μ → σ →₀ ℕ)
    (hMon : Function.Injective mon) (hsurj : ∀ b, Finsupp.degree b = κ → b ∈ Set.range mon)
    (hh : h.IsHomogeneous κ) : h = ∑ j, h.coeff (mon j) • monomial (mon j) (1 : K) := by
  classical
  refine MvPolynomial.ext _ _ fun s => ?_
  rw [coeff_sum]
  simp only [coeff_smul, coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hs : s ∈ Set.range mon
  · obtain ⟨j₀, rfl⟩ := hs
    rw [Finset.sum_eq_single j₀ (fun j _ hj => ite_eq_right fun h' => hj (hMon h'))
      (fun h' => absurd (Finset.mem_univ j₀) h'), ite_eq_left rfl]
  · rw [Finset.sum_eq_zero fun j _ => ite_eq_right fun h' => hs ⟨j, h'⟩]
    by_contra h0
    exact hs (hsurj s (by rw [Finsupp.degree_eq_weight_one]; exact hh h0))
end values

section relations
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {α β σ μ : Type}
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))
  (e : σ → α) (E : ℕ)
  (mon : μ → σ →₀ ℕ)

theorem frobenius_aux_relation_mem (m k : ℕ) (hk : 1 ≤ k) (q : β ⊕ Unit ⊕ μ × μ) :
    wittFrobeniusSubstitution p (fun _ : AuxiliaryRelationVar α β μ => m + 1) K (map (iteratedFrobeniusCoeff K m) (clearedSubstitution den num e E mon q)) ∈
      relationSpace p K (m + 1) k (fun i => eval₂ (WittVector.map C)
          (wittVariables p (fun _ : AuxiliaryRelationVar α β μ => m + 1) K)
        (clearedSubstitution den num e E mon i)) := by
  have h := frobeniusLift_rel_mem_relationSpace (p := p) (K := K) m k hk (clearedSubstitution den num e E mon) (fun _ => id) q
  rwa [rename_id] at h

omit [CharP K p] in
theorem map_pull_rel_eq (n : ℕ) (l : β) :
    WittVector.map (pull p K n (Sum.inl : α ⊕ β → AuxiliaryRelationVar α β μ)).toRingHom (rel p K n den num l) =
      eval₂ (WittVector.map C) (wittVariables p (fun _ : AuxiliaryRelationVar α β μ => n) K)
          (clearedSubstitution den num e E mon (.inl l)) := by
  simp only [rel, evalWittPolynomial, MvPolynomial.algebraMap_eq, coe_eval₂Hom, map_sub, map_mul,
      map_pull_eval_wittVariables,
    map_pull_wittVariables, clearedSubstitution, eval₂_sub, eval₂_mul, eval₂_rename, eval₂_X, Function.comp_def]
end relations

end wittVanishingOfInputs

open wittVanishingOfInputs in
set_option maxHeartbeats 1000000 in
theorem witt_vanishing_holds : wittVanishingOfInputs := by
  intro jump_iterate_property N n k a a' κ E hn G k' hk' p _ α β σ μ _ _ _ _ den num e u mon τ γ' t s γ hden hMon
      hsurj hTauNonneg hTauAux14 hOff2
    hVanish2 hGamma hGamma2 hGammaBound2 x hx
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨-, -, -, hSpec, -⟩ := jump_iterate_property p (PrimeCoordinates.PrimeFieldClosure p) (m + 1)
  set S := a + a' + κ + E + k + N + G + 4 with hS
  have hSSqLeKPrime : S * S ≤ k' := by
    have h1 : S * S ≤ S ^ 3 := by nlinarith
    omega
  have hENLeSSq : E * N ≤ S * S := Nat.mul_le_mul (by omega) (by omega)
  have hAGKappaLeSSq : (a' + G) * (κ + 2) ≤ S * S := Nat.mul_le_mul (by omega) (by omega)
  have hKSuccLeS : k + 1 ≤ S := by omega
  have hS1 : 4 ≤ S := by omega
  have hSumLeKPrime : k + E * N + 2 * ((a' + G) * (κ + 2)) ≤ k' := by nlinarith
  have hOneLeKPrime : 1 ≤ k' := by nlinarith
  have hKLeKPrime : k ≤ k' := by nlinarith
  have hak : a + k + 1 ≤ k' := by nlinarith
  set c₀ := (E + 1) * (N + 1) * (κ + 1) * (a' + 1) + a + k with hc₀
  have hAKLeCZero : a + k ≤ c₀ := by omega
  have hENLeCZero : E * N ≤ c₀ := by
    have h1 : E * N ≤ (E + 1) * (N + 1) * (κ + 1) * (a' + 1) := by
      calc E * N ≤ (E + 1) * (N + 1) := Nat.mul_le_mul (by omega) (by omega)
        _ ≤ (E + 1) * (N + 1) * ((κ + 1) * (a' + 1)) := Nat.le_mul_of_pos_right _ (by positivity)
        _ = _ := by ring
    omega
  have hScalarCondition : 0 ≤ t := (hTauNonneg (.inl (.inl u))).trans (hTauAux14 (.inl u))
  have hSumLeKPrimeReal : ((k + E * N + 2 * ((a' + G) * (κ + 2)) : ℕ) : ℝ) ≤ k' := by exact_mod_cast hSumLeKPrime
  push_cast at hSumLeKPrimeReal
  have hAKSuccLeKPrimeReal : (a : ℝ) + k + 1 ≤ k' := by exact_mod_cast hak
  have hKLeKPrimeReal : (k : ℝ) ≤ k' := by exact_mod_cast hKLeKPrime
  have hAKLeCZeroReal : ((a : ℝ) + k) ≤ c₀ := by exact_mod_cast hAKLeCZero
  have hENLeCZeroReal : ((E : ℝ) * N) ≤ c₀ := by exact_mod_cast hENLeCZero
  have hENonneg : (0 : ℝ) ≤ E := Nat.cast_nonneg E
  have hNNonneg : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hKNonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hKappaNonneg : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
  have hGNonneg : (0 : ℝ) ≤ G := Nat.cast_nonneg G
  have hAPrimeNonneg : (0 : ℝ) ≤ a' := Nat.cast_nonneg a'
  unfold IsLiftData at hVanish2
  obtain ⟨𝒳, hXProp, hXSpec, hloc, h, hhSpec, hhom, htop⟩ := hVanish2
  set r : CoordinateFamily p (β ⊕ Unit ⊕ μ × μ) (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : AuxiliaryRelationVar α β μ => m + 1) := fun i =>
    eval₂ (WittVector.map C) (wittVariables p (fun _ : AuxiliaryRelationVar α β μ => m + 1) (PrimeCoordinates.PrimeFieldClosure p))
      (clearedSubstitution den num e E mon i) with hr
  set U : ℕ → Unit → CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : AuxiliaryRelationVar α β μ => m + 1) := fun j _ =>
    wittFrobeniusSubstitution p (fun _ : AuxiliaryRelationVar α β μ => m + 1) (PrimeCoordinates.PrimeFieldClosure p)
            (X (auxSlotVar (β := β) (μ := μ) u j)) ^
      auxSlotWeight a G j with hU
  set relSpace := relationSpace p (PrimeCoordinates.PrimeFieldClosure p) (m + 1) k' r with hNLeReal
  set Z := fun j => null p (PrimeCoordinates.PrimeFieldClosure p) (m + 1) k' r τ γ U j with hDataZ
  have hx' : ∀ Q ∈ Z 3, ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : AuxiliaryRelationVar α β μ => m + 1) x Q = 0 := hx
  set bounded_X7 := fun l : AuxiliaryRelationVar α β μ => wittFrobeniusSubstitution p (fun _ : AuxiliaryRelationVar α β μ => m + 1) (PrimeCoordinates.PrimeFieldClosure p)
      (X l) with hBetaAux
  set frobLift := wittFrobeniusSubstitution p (fun _ : AuxiliaryRelationVar α β μ => m + 1) (PrimeCoordinates.PrimeFieldClosure p)
    (rename (Sum.inl ∘ Sum.inl) (map (iteratedFrobeniusCoeff (PrimeCoordinates.PrimeFieldClosure p) m) den)) with hDBound6
  set frobLift2 := wittFrobeniusSubstitution p (fun _ : AuxiliaryRelationVar α β μ => m + 1) (PrimeCoordinates.PrimeFieldClosure p)
    (rename (fun s => (Sum.inl (Sum.inl (e s)) : AuxiliaryRelationVar α β μ)) h) with hErrorBound
  set P := pull p (PrimeCoordinates.PrimeFieldClosure p) (m + 1) (Sum.inl : α ⊕ β → AuxiliaryRelationVar α β μ) with hP
  have hInlSpec := hSpec (Sum.inl : α ⊕ β → AuxiliaryRelationVar α β μ) Sum.inl_injective
  have hR1 : bounded_X7 (.inr (.inl 1)) - (1 + bounded_X7 (.inr (.inl 0)) * frobLift ^ E) ∈ relSpace := by
    have h1 := frobenius_aux_relation_mem den num e E mon m k' hOneLeKPrime (.inr (.inl ()))
    simp only [clearedSubstitution, map_sub, map_add, map_one, map_mul, map_pow, map_X, map_rename] at h1
    exact h1
  have hVarRel : ∀ b j, bounded_X7 (.inr (.inr (.inr (b, j, true)))) - (bounded_X7 (.inr (.inr (.inl b))) *
      wittFrobeniusSubstitution p (fun _ : AuxiliaryRelationVar α β μ => m + 1) (PrimeCoordinates.PrimeFieldClosure p)
        (rename (fun s => (Sum.inl (Sum.inl (e s)) : AuxiliaryRelationVar α β μ))
            (monomial (mon j) (1 : PrimeCoordinates.PrimeFieldClosure p))) +
      bounded_X7 (.inr (.inl 2)) * bounded_X7 (.inr (.inr (.inr (b, j, false))))) ∈ relSpace := by
    intro b j
    have h1 := frobenius_aux_relation_mem den num e E mon m k' hOneLeKPrime (.inr (.inr (b, j)))
    simp only [clearedSubstitution, map_sub, map_add, map_mul, map_X, map_rename, map_monomial, map_one,
      Function.comp_def] at h1
    exact h1
  have hWeightInl : ∀ (ω : AuxiliaryRelationVar α β μ → ℝ) c A,
      A ∈ weightAtMost p (fun _ : α ⊕ β => m + 1) (PrimeCoordinates.PrimeFieldClosure p) (ω ∘ Sum.inl) c →
      P A ∈ weightAtMost p (fun _ : AuxiliaryRelationVar α β μ => m + 1) (PrimeCoordinates.PrimeFieldClosure p) ω c :=
          fun ω c A hA => hInlSpec.1 ω c A hA
  have hP1 : ∀ c A, A ∈ weightAtMost p (fun _ : α ⊕ β => m + 1) (PrimeCoordinates.PrimeFieldClosure p) 1 c →
      P A ∈ weightAtMost p (fun _ : AuxiliaryRelationVar α β μ => m + 1) (PrimeCoordinates.PrimeFieldClosure p) 1 c :=
          fun c A hA => hInlSpec.1 1 c A hA
  have hPolySpec : ∀ f : MvPolynomial (α ⊕ β) (PrimeCoordinates.PrimeFieldClosure p),
      P (wittFrobeniusSubstitution p _ (PrimeCoordinates.PrimeFieldClosure p) f) = wittFrobeniusSubstitution p _ (PrimeCoordinates.PrimeFieldClosure p) (rename Sum.inl f) := hInlSpec.2.2.2.1
  have hRelationMapLe : (relationSpace p (PrimeCoordinates.PrimeFieldClosure p) (m + 1) k (rel p (PrimeCoordinates.PrimeFieldClosure p) (m + 1) den num)).map
      P.toLinearMap ≤ relSpace :=
    (Submodule.map_mono (relationSpace_mono9 hKLeKPrime _)).trans
        (hInlSpec.2.2.2.2 (Sum.inl : β → β ⊕ Unit ⊕ μ × μ) _ r k'
      Sum.inl_injective fun l j _ => by rw [map_pull_rel_eq den num e E mon (m + 1) l])
  have hPMem : ∀ (M : Submodule (PrimeCoordinates.PrimeFieldClosure p) (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : α ⊕ β => m + 1))
      (c : ℝ) A,
      A ∈ M * weightAtMost p (fun _ : α ⊕ β => m + 1) (PrimeCoordinates.PrimeFieldClosure p) 1 c →
        P A ∈ M.map P.toLinearMap * weightAtMost p (fun _ : AuxiliaryRelationVar α β μ => m + 1)
            (PrimeCoordinates.PrimeFieldClosure p) 1 c := by
    intro M c A hA
    have h1 := Submodule.mem_map_of_mem (f := P.toLinearMap) hA
    rw [Submodule.map_mul] at h1
    exact mul_le_mul' le_rfl ((Submodule.map_le_iff_le_comap (f := P.toLinearMap)
      (q := weightAtMost p (fun _ : AuxiliaryRelationVar α β μ => m + 1) (PrimeCoordinates.PrimeFieldClosure p) 1 c)).2 fun B hB =>
          hP1 c B hB) h1
  have hPDenEq : P (denominatorFrobeniusPower p (PrimeCoordinates.PrimeFieldClosure p) (m + 1) (β := β) den) = frobLift := by
    rw [lift_succ_eq, hPolySpec, rename_rename]
  have hPUEq : P (leftVariableFrobeniusPower p (PrimeCoordinates.PrimeFieldClosure p) (m + 1) (β := β) u) = bounded_X7 (.inl (.inl u)) := by
    rw [left_variable_eq_lift_X, hPolySpec, rename_X]
  have hPLiftHEq : P (wittFrobeniusSubstitution p _ (PrimeCoordinates.PrimeFieldClosure p) (rename (fun s => Sum.inl (e s)) h)) = frobLift2 := by
    rw [hPolySpec, rename_rename]
    rfl
  have hX1 : ∀ l, bounded_X7 l ∈ weightAtMost p (fun _ : AuxiliaryRelationVar α β μ => m + 1) (PrimeCoordinates.PrimeFieldClosure p) 1 1 := fun l => by
    simpa using frobenius_lift_X_mem_weight_at_most7 (p := p) (K := PrimeCoordinates.PrimeFieldClosure p) m (1 : AuxiliaryRelationVar α β μ → ℝ) l
        (by norm_num)
  have hVarWeight : ∀ l, bounded_X7 l ∈ weightAtMost p (fun _ : AuxiliaryRelationVar α β μ => m + 1) (PrimeCoordinates.PrimeFieldClosure p) τ (τ l) :=
    fun l => frobenius_lift_X_mem_weight_at_most7 m τ l (hTauNonneg l)
  have hNatDegree4 : (rename (Sum.inl ∘ Sum.inl : α → AuxiliaryRelationVar α β μ)
      (map (iteratedFrobeniusCoeff (PrimeCoordinates.PrimeFieldClosure p) m) den)).totalDegree ≤ N :=
    (totalDegree_rename_le _ _).trans ((total_degree_map_le8 _ den).trans hden)
  have hDenWeightOne : frobLift ∈ weightAtMost p (fun _ : AuxiliaryRelationVar α β μ => m + 1) (PrimeCoordinates.PrimeFieldClosure p) 1 N := by
    refine weight_at_most_mono9 ?_ (frobenius_lift_weight_bound m _ 1 1 zero_le_one fun _ _ => le_rfl)
    rw [one_mul]
    exact_mod_cast hNatDegree4
  have hDenWeightTau : frobLift ∈ weightAtMost p (fun _ : AuxiliaryRelationVar α β μ => m + 1) (PrimeCoordinates.PrimeFieldClosure p) τ (t * N) := by
    refine weight_at_most_mono9 ?_ (frobenius_lift_weight_bound m _ τ t hScalarCondition fun l hl => ?_)
    · exact mul_le_mul_of_nonneg_left (by exact_mod_cast hNatDegree4) hScalarCondition
    · classical
      obtain ⟨l₀, -, rfl⟩ := Finset.mem_image.1 (vars_rename _ _ hl)
      exact hTauAux14 _
  have hLiftHWeight : frobLift2 ∈ weightAtMost p (fun _ : AuxiliaryRelationVar α β μ => m + 1) (PrimeCoordinates.PrimeFieldClosure p) 1 κ := by
    refine weight_at_most_mono9 ?_ (frobenius_lift_weight_bound m _ 1 1 zero_le_one fun _ _ => le_rfl)
    rw [one_mul]
    exact_mod_cast (totalDegree_rename_le _ _).trans hhom.totalDegree_le
  have hLeftFrobeniusWeight : leftVariableFrobeniusPower p (PrimeCoordinates.PrimeFieldClosure p) (m + 1) (β := β) u ∈ weightAtMost p (fun _ : α ⊕ β => m + 1)
      (PrimeCoordinates.PrimeFieldClosure p) 1 1 := by
    rw [left_variable_eq_lift_X]
    simpa using frobenius_lift_X_mem_weight_at_most7 (p := p) (K := PrimeCoordinates.PrimeFieldClosure p) m (1 : α ⊕ β → ℝ) (.inl u)
        (by norm_num)
  have hUZeroEq : ∀ f, U 0 f = bounded_X7 (.inr (.inl 1)) := fun _ => pow_one _
  have hUOneEq : ∀ f, U 1 f = bounded_X7 (.inl (.inl u)) ^ a := fun _ => rfl
  have hUTwoEq : ∀ f, U 2 f = bounded_X7 (.inr (.inl 2)) ^ G := fun _ => rfl
  have hPQMemZTwo : ∀ Q ∈ 𝒳, P Q ∈ Z 2 := by
    intro Q hQ
    obtain ⟨B, hB, hBSpec⟩ := hloc Q hQ
    have hQSubMem : Q - leftVariableFrobeniusPower p (PrimeCoordinates.PrimeFieldClosure p) (m + 1) (β := β) u ^ a * B ∈
        weightAtMost p (fun _ : α ⊕ β => m + 1) (PrimeCoordinates.PrimeFieldClosure p) 1 (a + k) :=
      sub_mem (weight_at_most_mono9 (by linarith) (hXProp hQ))
        (weight_at_most_mono9 (le_of_eq (by ring)) (mul_mem_weightAtMost (pow_mem_weight_le hLeftFrobeniusWeight a) hB))
    have hPLeY : P (Q - leftVariableFrobeniusPower p (PrimeCoordinates.PrimeFieldClosure p) (m + 1) (β := β) u ^ a * B) =
        P Q - bounded_X7 (.inl (.inl u)) ^ a * P B := by
      rw [map_sub, map_mul, map_pow, hPUEq]
    have hDenPowPQSubMem : frobLift ^ E * P (Q - leftVariableFrobeniusPower p (PrimeCoordinates.PrimeFieldClosure p) (m + 1) (β := β) u ^ a * B) ∈
        relSpace * weightAtMost p (fun _ : AuxiliaryRelationVar α β μ => m + 1) (PrimeCoordinates.PrimeFieldClosure p) 1 k := by
      have h1 := hPMem _ k _ hBSpec
      rw [map_mul, map_pow, hPDenEq] at h1
      exact mul_le_mul' hRelationMapLe le_rfl h1
    have hPQSubMemZOne : P (Q - leftVariableFrobeniusPower p (PrimeCoordinates.PrimeFieldClosure p) (m + 1) (β := β) u ^ a * B) ∈ Z 1 := by
      refine mem_null_succ5 (j := 0) (weight_at_most_mono9 (by linarith) (hP1 _ _ hQSubMem)) ?_ fun f => ?_
      · have h1 := hWeightInl τ _ _ (weight_mem_of_uniform_bound (ω := τ ∘ Sum.inl) (fun l => hTauAux14 l) hScalarCondition hQSubMem)
        refine weight_at_most_mono9 ?_ h1
        nlinarith
      · rw [hUZeroEq f]
        exact mem_mul_of_le le_sup_left le_rfl
            (mem_span_sup_mul_of_product_bound (N := relSpace) le_rfl (k := 0)
          (mem_mul_weightAtMost_of_mem3 le_rfl hR1) (hX1 _) (hP1 _ _ hQSubMem) hDenPowPQSubMem (by linarith) (by linarith)
              (by linarith))
    refine mem_null_succ5 (j := 1) (weight_at_most_mono9 hKLeKPrimeReal (hP1 _ _ (hXProp hQ)))
      (weight_at_most_mono9 hGamma2 (hWeightInl τ _ _ (hXSpec hQ))) fun f => ?_
    rw [hUOneEq f, show P Q = bounded_X7 (.inl (.inl u)) ^ a * P B + P
        (Q - leftVariableFrobeniusPower p (PrimeCoordinates.PrimeFieldClosure p) (m + 1) (β := β) u ^ a * B)
      by rw [hPLeY]; ring]
    refine add_mem ?_ (mem_mul_weightAtMost_of_mem3 (by linarith) (Submodule.mem_sup_right hPQSubMemZOne))
    exact mem_mul_of_le (le_sup_left.trans le_sup_left) (weight_at_most_mono9 hKLeKPrimeReal)
      (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) (hP1 _ _ hB))
  have hV : 𝒳.map P.toLinearMap ≤ Z 2 := Submodule.map_le_iff_le_comap.2 fun Q hQ => hPQMemZTwo Q hQ
  have hWeightSpan : frobLift ^ E * frobLift2 ^ a' ∈ (Z 2 ⊔ relSpace) * weightAtMost p (fun _ : AuxiliaryRelationVar α β μ => m + 1)
      (PrimeCoordinates.PrimeFieldClosure p) 1 k := by
    have h1 := hPMem _ k _ htop
    rw [map_mul, map_pow, map_pow, hPDenEq, hPLiftHEq, Submodule.map_sup] at h1
    exact mul_le_mul' (sup_le_sup hV hRelationMapLe) le_rfl h1
  set α' := fun j : μ => h.coeff (mon j) with hα'
  have hLiftHEqSum : frobLift2 = ∑ j, α' j • wittFrobeniusSubstitution p (fun _ : AuxiliaryRelationVar α β μ => m + 1) (PrimeCoordinates.PrimeFieldClosure p)
      (rename (fun s => (Sum.inl (Sum.inl (e s)) : AuxiliaryRelationVar α β μ))
          (monomial (mon j) (1 : PrimeCoordinates.PrimeFieldClosure p))) := by
    have h1 := congrArg (fun F => wittFrobeniusSubstitution p (fun _ : AuxiliaryRelationVar α β μ => m + 1) (PrimeCoordinates.PrimeFieldClosure p)
      (rename (fun s => (Sum.inl (Sum.inl (e s)) : AuxiliaryRelationVar α β μ)) F))
          (homogeneous_eq_sum_monomials mon hMon hsurj hhom)
    simp only [map_sum, map_smul] at h1
    exact h1
  have hSumFlagMem : ∀ (b : μ) (flag : Bool), ∑ j, α' j • bounded_X7 (.inr (.inr (.inr (b, j, flag)))) ∈
      weightAtMost p (fun _ : AuxiliaryRelationVar α β μ => m + 1) (PrimeCoordinates.PrimeFieldClosure p) 1 1 :=
    fun b flag => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hX1 _)
  have hCeilBound : (1 : ℝ) ≤ κ + 2 := by linarith
  have hlast : ∀ b : μ, frobLift ^ E * (∑ j, α' j • bounded_X7 (.inr (.inr (.inr (b, j, true))))) ^ (a' + G) ∈
      Z 3 := by
    intro b
    have hrel : ∑ j, α' j • bounded_X7 (.inr (.inr (.inr (b, j, true)))) - (bounded_X7 (.inr (.inr (.inl b))) * frobLift2 +
        bounded_X7 (.inr (.inl 2)) * ∑ j, α' j • bounded_X7 (.inr (.inr (.inr (b, j, false))))) ∈ relSpace := by
      rw [hLiftHEqSum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Submodule.sum_mem _ fun j _ => ?_
      rw [mul_smul_comm, mul_smul_comm, ← smul_add, ← smul_sub]
      exact Submodule.smul_mem _ _ (hVarRel b j)
    have hx2 : bounded_X7 (.inr (.inr (.inl b))) * frobLift2 ∈ weightAtMost p (fun _ : AuxiliaryRelationVar α β μ => m + 1)
        (PrimeCoordinates.PrimeFieldClosure p) 1 (κ + 2) :=
      weight_at_most_mono9 (by linarith) (mul_mem_weightAtMost (hX1 _) hLiftHWeight)
    have hz2 : bounded_X7 (.inr (.inl 2)) * ∑ j, α' j • bounded_X7 (.inr (.inr (.inr (b, j, false)))) ∈
        weightAtMost p (fun _ : AuxiliaryRelationVar α β μ => m + 1) (PrimeCoordinates.PrimeFieldClosure p) 1 (κ + 2) :=
      weight_at_most_mono9 (by linarith) (mul_mem_weightAtMost (hX1 _) (hSumFlagMem b false))
    have hdiff := pow_sub_pow_mem_mul_weight_at_most4 (M := relSpace) (by linarith)
        (weight_at_most_mono9 (by linarith) (hSumFlagMem b true))
      (add_mem hx2 hz2) hrel (a' + G)
    refine mem_null_succ5 (j := 2) ?_ ?_ fun f => ?_
    · refine weight_at_most_mono9 ?_ (mul_mem_weightAtMost (pow_mem_weight_le hDenWeightOne E) (pow_mem_weight_le (hSumFlagMem b true) (a' + G)))
      push_cast
      nlinarith
    · refine weight_at_most_mono9 ?_ (mul_mem_weightAtMost (pow_mem_weight_le hDenWeightTau E) (pow_mem_weight_le (Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (weight_at_most_mono9 (hOff2 b j) (hVarWeight _))) (a' + G)))
      push_cast
      nlinarith
    rw [hUTwoEq f, show frobLift ^ E * (∑ j, α' j • bounded_X7 (.inr (.inr (.inr (b, j, true))))) ^ (a' + G) =
      ((∑ j, α' j • bounded_X7 (.inr (.inr (.inr (b, j, true))))) ^ (a' + G) - (bounded_X7
          (.inr (.inr (.inl b))) * frobLift2 +
        bounded_X7 (.inr (.inl 2)) * ∑ j, α' j • bounded_X7
                 (.inr (.inr (.inr (b, j, false))))) ^ (a' + G)) * frobLift ^ E +
      frobLift ^ E * (bounded_X7 (.inr (.inr (.inl b))) * frobLift2 +
        bounded_X7 (.inr (.inl 2)) * ∑ j, α' j • bounded_X7 (.inr (.inr (.inr (b, j, false))))) ^ (a' + G) by ring]
    refine add_mem (mem_mul_weightAtMost_mono (le_sup_right.trans le_sup_left) ?_
        (mul_mem_submodule_mul_weight_at_most6 hdiff (pow_mem_weight_le hDenWeightOne E)))
      ?_
    · push_cast
      nlinarith
    rw [add_pow, Finset.mul_sum]
    refine Submodule.sum_mem _ fun i hi => ?_
    have hiLeAPrimeAddG : i ≤ a' + G := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [show ∀ y z : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : AuxiliaryRelationVar α β μ => m + 1),
        frobLift ^ E * (y ^ i * z ^ (a' + G - i) *
      ((a' + G).choose i : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : AuxiliaryRelationVar α β μ => m + 1))) =
        (a' + G).choose i • (frobLift ^ E * (y ^ i * z ^ (a' + G - i))) from fun y z => by
          rw [nsmul_eq_mul]; ring]
    refine nsmul_mem ?_ _
    by_cases hi' : a' ≤ i
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi'
      rw [show ∀ y z : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : AuxiliaryRelationVar α β μ => m + 1),
          frobLift ^ E * ((y * frobLift2) ^ (a' + j) * z ^ (a' + G - (a' + j))) =
        (frobLift ^ E * frobLift2 ^ a') * (y ^ (a' + j) * frobLift2 ^ j * z ^ (a' + G - (a' + j))) from fun y
                 z => by ring]
      refine mem_mul_weightAtMost_mono (sup_le le_sup_right (le_sup_right.trans le_sup_left)) ?_
        (mul_mem_submodule_mul_weight_at_most6 hWeightSpan (mul_mem_weightAtMost (mul_mem_weightAtMost (pow_mem_weight_le (hX1 _) _) (pow_mem_weight_le hLiftHWeight j))
            (pow_mem_weight_le hz2 _)))
      have hc : ((a' + G - (a' + j) : ℕ) : ℝ) = G - j := by
        rw [Nat.cast_sub hiLeAPrimeAddG]
        push_cast
        ring
      rw [hc]
      push_cast
      have hjLeGReal : (j : ℝ) ≤ G := by exact_mod_cast (show j ≤ G by omega)
      nlinarith
    · push Not at hi'
      obtain ⟨q, hq⟩ : ∃ q, a' + G - i = G + q := ⟨a' + G - i - G, by omega⟩
      rw [hq, show ∀ y z : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : AuxiliaryRelationVar α β μ => m + 1),
        frobLift ^ E * (y ^ i * (bounded_X7 (.inr (.inl 2)) * z) ^ (G + q)) =
          bounded_X7 (.inr (.inl 2)) ^ G * (frobLift ^ E * y ^ i * z ^ G * (bounded_X7 (.inr (.inl 2)) * z) ^ q) from
                   fun y z => by ring]
      refine mem_mul_of_le (le_sup_left.trans le_sup_left) (weight_at_most_mono9 ?_)
        (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _)
          (mul_mem_weightAtMost (mul_mem_weightAtMost (mul_mem_weightAtMost (pow_mem_weight_le hDenWeightOne E) (pow_mem_weight_le hx2 i)) (pow_mem_weight_le (hSumFlagMem b false) G))
              (pow_mem_weight_le hz2 q)))
      have hIGQEqReal : (i : ℝ) + G + q = a' + G := by exact_mod_cast (show i + G + q = a' + G by omega)
      nlinarith
  have hEvalFix : ∀ l, ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : AuxiliaryRelationVar α β μ => m + 1) x (bounded_X7 l) =
      (x l).coeff 0 ^ p ^ m :=
    fun l => by rw [hBetaAux, ev_frobeniusLift_eq, eval_X]
  have hp0 : p ^ m ≠ 0 := pow_ne_zero m (Fact.out : p.Prime).ne_zero
  by_contra hcon
  rw [WittVector.mul_coeff_zero] at hcon
  have hDenCoeffNeZero : (eval (fun l => x (.inl (.inl l))) den).coeff 0 ≠ 0 := left_ne_zero_of_mul hcon
  have hDetNeZero : (Matrix.of fun b j => (x (.inr (.inr (.inr (b, j, true))))).coeff 0).det ≠ 0 := by
    have hDetEq : (Matrix.of fun b j => (x (.inr (.inr (.inr (b, j, true))))).coeff 0).det =
        (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))))).det.coeff 0 :=
      (RingHom.map_det (WittVector.constantCoeff (p := p) (R := PrimeCoordinates.PrimeFieldClosure p))
        (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true)))))).symm
    rw [hDetEq]
    exact right_ne_zero_of_mul hcon
  have hα0 : α' ≠ 0 := by
    intro h0
    apply hhSpec
    rw [homogeneous_eq_sum_monomials mon hMon hsurj hhom]
    exact Finset.sum_eq_zero fun j _ => by
      rw [show h.coeff (mon j) = 0 from congrFun h0 j, zero_smul]
  have hExistsSumNeZero : ∃ b, ∑ j, α' j * (x (.inr (.inr (.inr (b, j, true))))).coeff 0 ^ p ^ m ≠ 0 := by
    by_contra imported_bound_spec
    push Not at imported_bound_spec
    have hDet4 : (Matrix.of fun b j => (x (.inr (.inr (.inr (b, j, true))))).coeff
        0 ^ p ^ m).det = 0 := by
      refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨α', hα0, funext fun b => ?_⟩
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
      rw [← imported_bound_spec b]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    have hMapDetFrob := RingHom.map_det (iterateFrobenius (PrimeCoordinates.PrimeFieldClosure p) p m)
      (Matrix.of fun b j => (x (.inr (.inr (.inr (b, j, true))))).coeff 0)
    have h1 : (Matrix.of fun b j => (x (.inr (.inr (.inr (b, j, true))))).coeff
        0).det ^ p ^ m = 0 := by
      rw [← iterateFrobenius_def, hMapDetFrob]
      exact hDet4
    exact hDetNeZero ((pow_eq_zero_iff hp0).1 h1)
  obtain ⟨b, hb⟩ := hExistsSumNeZero
  have hxLast := hx' _ (hlast b)
  rw [map_mul, map_pow, map_pow] at hxLast
  refine mul_ne_zero (pow_ne_zero _ ?_) (pow_ne_zero _ ?_) hxLast
  · rw [hDBound6, ev_frobeniusLift_eq, eval_rename]
    have h2 := pow_ne_zero (p ^ m) hDenCoeffNeZero
    rw [coeff_zero_eval_pow] at h2
    exact h2
  · rw [map_sum]
    simp only [map_smul, smul_eq_mul, hEvalFix]
    exact hb

end ArithmeticCore.ExtendedVars.ArithmeticHeightEstimates

end
