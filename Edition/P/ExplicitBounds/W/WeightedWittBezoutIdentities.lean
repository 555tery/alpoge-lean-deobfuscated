/- Reading edition
Uses bounded binomial expansions and Frobenius powers of zeroth Witt coordinates to
express one as a combination of two powers and an auxiliary relation.
-/

import P.ExplicitBounds.W.WeightedWittHomogenizationData

noncomputable section
namespace ArithBounds.WeightedHomogenization
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

section ForGenericSequence

variable {σ : Type} {p : ℕ} [Fact p.Prime] {dep : σ → ℕ} {K : Type} [CommRing K]

private theorem mem_weightAtMost_of_le {Q : CoordPolynomial K dep} {γ γ' : ℝ} (h : Q ∈ weightAtMost p dep K 1 γ) (hγ : γ ≤ γ') :
    Q ∈ weightAtMost p dep K 1 γ' :=
  (mem_weightAtMost_iff (p := p)).2 fun a ha => ((mem_weightAtMost_iff (p := p)).1 h a ha).trans hγ

private theorem one_mem_weightAtMost_zero : (1 : CoordPolynomial K dep) ∈ weightAtMost p dep K 1 0 := by
  simpa using pow_mem_weight_le (p := p) (ω := 1) (γ := 0) (Q := (0 : CoordPolynomial K dep)) (zero_mem _) 0

private theorem exists_weighted_pow_split {S T C V : CoordPolynomial K dep} (hS : S ∈ weightAtMost p dep K 1 1)
    (hT : T ∈ weightAtMost p dep K 1 1) (hC : C ∈ weightAtMost p dep K 1 1) (hV : V ∈ weightAtMost p dep K 1 1) (a G : ℕ) :
    ∃ α β : CoordPolynomial K dep, α ∈ weightAtMost p dep K 1 (2 * ((a : ℝ) + G)) ∧
      β ∈ weightAtMost p dep K 1 (2 * ((a : ℝ) + G)) ∧
      (S * T + C * V) ^ (a + G) = T ^ a * α + V ^ G * β := by
  have hST : S * T ∈ weightAtMost p dep K 1 2 := mem_weightAtMost_of_le (mul_mem_weightAtMost hS hT) (by norm_num)
  have hCVMem : C * V ∈ weightAtMost p dep K 1 2 := mem_weightAtMost_of_le (mul_mem_weightAtMost hC hV) (by norm_num)
  have hx := Submodule.add_mem _ hST hCVMem
  induction a generalizing G with
  | zero =>
    exact ⟨_, 0, mem_weightAtMost_of_le (pow_mem_weight_le hx G) (by push_cast; linarith), zero_mem _, by simp⟩
  | succ a iha =>
    induction G with
    | zero =>
      exact ⟨0, _, zero_mem _, mem_weightAtMost_of_le (pow_mem_weight_le hx (a + 1)) (by push_cast; linarith),
        by simp⟩
    | succ G hInd =>
      obtain ⟨α₁, β₁, hα₁, hβ₁, e₁⟩ := iha (G + 1)
      obtain ⟨α₂, β₂, hα₂, hBetaTwo, e₂⟩ := hInd
      refine ⟨S * α₁ + C * V * α₂, S * T * β₁ + C * β₂,
        Submodule.add_mem _ (mem_weightAtMost_of_le (mul_mem_weightAtMost hS hα₁) ?_)
          (mem_weightAtMost_of_le (mul_mem_weightAtMost hCVMem hα₂) ?_),
        Submodule.add_mem _ (mem_weightAtMost_of_le (mul_mem_weightAtMost hST hβ₁) ?_)
          (mem_weightAtMost_of_le (mul_mem_weightAtMost hC hBetaTwo) ?_),
        ?_⟩
      iterate 4 (push_cast; linarith)
      rw [show a + (G + 1) = a + G + 1 by omega] at e₁
      rw [show a + 1 + G = a + G + 1 by omega] at e₂
      rw [show a + 1 + (G + 1) = a + G + 1 + 1 by omega]
      linear_combination (S * T) * e₁ + (C * V) * e₂

private theorem exists_weighted_one_add_pow {B : CoordPolynomial K dep} (hB : B ∈ weightAtMost p dep K 1 2) (N : ℕ) :
    ∃ γ : CoordPolynomial K dep, γ ∈ weightAtMost p dep K 1 (2 * (N : ℝ)) ∧ (1 + B) ^ N = 1 + B * γ := by
  have h1B : 1 + B ∈ weightAtMost p dep K 1 2 :=
    Submodule.add_mem _ (mem_weightAtMost_of_le one_mem_weightAtMost_zero (by norm_num)) hB
  induction N with
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | succ N ih =>
    obtain ⟨γ, hγ, e⟩ := ih
    refine ⟨γ + (1 + B) ^ N, Submodule.add_mem _ (mem_weightAtMost_of_le hγ (by push_cast; linarith))
      (mem_weightAtMost_of_le (pow_mem_weight_le h1B N) (by push_cast; linarith)), ?_⟩
    linear_combination e

private theorem exists_weighted_bezout_identity {S T C V : CoordPolynomial K dep} (hS : S ∈ weightAtMost p dep K 1 1)
    (hT : T ∈ weightAtMost p dep K 1 1) (hC : C ∈ weightAtMost p dep K 1 1) (hV : V ∈ weightAtMost p dep K 1 1) (a G : ℕ) :
    ∃ α β γ : CoordPolynomial K dep, α ∈ weightAtMost p dep K 1 (2 * ((a : ℝ) + G)) ∧
      β ∈ weightAtMost p dep K 1 (2 * ((a : ℝ) + G)) ∧ γ ∈ weightAtMost p dep K 1 (2 * ((a : ℝ) + G)) ∧
      1 = T ^ a * α + V ^ G * β + (S * T + C * V - 1) * γ := by
  have hB : S * T + C * V - 1 ∈ weightAtMost p dep K 1 2 :=
    Submodule.sub_mem _ (Submodule.add_mem _ (mem_weightAtMost_of_le (mul_mem_weightAtMost hS hT) (by norm_num))
      (mem_weightAtMost_of_le (mul_mem_weightAtMost hC hV) (by norm_num)))
          (mem_weightAtMost_of_le one_mem_weightAtMost_zero (by norm_num))
  obtain ⟨α, β, hα, hβ, e₁⟩ := exists_weighted_pow_split hS hT hC hV a G
  obtain ⟨γ, hγ, e₂⟩ := exists_weighted_one_add_pow hB (a + G)
  refine ⟨α, β, -γ, hα, hβ, Submodule.neg_mem _ (mem_weightAtMost_of_le hγ (by push_cast; linarith)), ?_⟩
  rw [add_sub_cancel] at e₂
  linear_combination e₁ - e₂

private theorem coeff_zero_pow_eq_frobeniusLift (K : Type) [Field K] [CharP K p] (n : ℕ)
    (P : MvPolynomial σ ℤ) :
    ((aeval (wittVariables p (fun _ : σ => n) K) P).coeff 0) ^ p ^ (n - 1) =
      wittFrobeniusSubstitution p (fun _ : σ => n) K (map (Int.castRingHom K) P) := by
  have : CharP (CoordPolynomial K fun _ : σ => n) p :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective _ K) p
  have : ExpChar (CoordPolynomial K fun _ : σ => n) p := ExpChar.prime Fact.out
  have h : (wittFrobeniusSubstitution p (fun _ : σ => n) K).toRingHom.comp (map (Int.castRingHom K)) =
      (iterateFrobenius (CoordPolynomial K fun _ : σ => n) p (n - 1)).comp
        ((WittVector.constantCoeff (p := p)).comp (aeval (wittVariables p (fun _ : σ => n) K)).toRingHom) :=
    MvPolynomial.ringHom_ext (fun _ => by simp) fun _ => by
      simp only [RingHom.coe_comp, Function.comp_apply, map_X, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, aeval_X, iterateFrobenius_def, wittFrobeniusSubstitution]
      rfl
  exact (RingHom.congr_fun h P).symm

private theorem zeroCoord_pow_indexWeight {n : ℕ} (hn : 0 < n) (v : CoordIndex fun _ : σ => n)
    (hWitness : v.1.2 = 0) : indexWeight p 1 (Finsupp.single v (p ^ (n - 1))) = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [indexWeight, Finsupp.weight_single, Pi.one_apply, one_mul, coordWeight, hWitness, nsmul_eq_mul]
  push_cast
  field_simp
  ring

omit [Fact p.Prime] in
private theorem support_X_frobenius_pow [Nontrivial K] {n : ℕ} (v : CoordIndex fun _ : σ => n) :
    (X v ^ p ^ (n - 1) : CoordPolynomial K fun _ : σ => n).support = {Finsupp.single v (p ^ (n - 1))} := by
  classical
  simp [X_pow_eq_monomial, support_monomial]

private theorem zeroCoord_pow_weight_le_one [Nontrivial K] {n : ℕ} (hn : 0 < n)
    (v : CoordIndex fun _ : σ => n) (hWitness : v.1.2 = 0) :
    (X v ^ p ^ (n - 1) : CoordPolynomial K fun _ : σ => n) ∈ weightAtMost p (fun _ : σ => n) K 1 1 :=
  (mem_weightAtMost_iff (p := p)).2 fun b hb => by
    rw [support_X_frobenius_pow, Finset.mem_singleton] at hb
    rw [hb, zeroCoord_pow_indexWeight hn v hWitness]

end ForGenericSequence

variable {ι κ φ : Type} {n s k : ℕ}

theorem extended_relation_coeff_zero_power (hn : 0 < n) (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ)
    (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (i : LiftedEqIdx κ φ s) :
    ((extendedRelationFamily (s := s) p n k τ ρ u i).coeff 0) ^ p ^ (n - 1) =
      wittFrobeniusSubstitution p _ (PrimeCoordinates.PrimeFieldClosure p) (MvPolynomial.map (Int.castRingHom _)
        (loweredSystem n k τ ρ u i)) :=
  coeff_zero_pow_eq_frobeniusLift _ n _

theorem extended_relation_coeff_power_bound (hn : 0 < n) (hk : 1 ≤ k) (τ : ι → ℝ)
    (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime]
    (i : LiftedEqIdx κ φ s) :
    ((extendedRelationFamily (s := s) p n k τ ρ u i).coeff 0) ^ p ^ (n - 1) ∈
      ArithmeticCore.relationSpace p (PrimeCoordinates.PrimeFieldClosure p) n (sizeBound k) (extendedRelationFamily (s :=
          s) p n k τ ρ u) :=
          by
  let v : CoordIndex fun _ : LiftedEqIdx κ φ s => n := ⟨(i, 0), hn⟩
  have hVSpec := zeroCoord_pow_indexWeight (p := p) hn v rfl
  have hsupp := support_X_frobenius_pow (p := p) (K := PrimeCoordinates.PrimeFieldClosure p) v
  have hk' : (1 : ℝ) ≤ sizeBound k := by
    unfold sizeBound
    exact_mod_cast Nat.mul_pos (by norm_num) (pow_pos hk 8)
  refine Submodule.mem_map.2 ⟨X v ^ p ^ (n - 1), Submodule.mem_inf.2 ⟨(mem_weightedDegGeOne (p := p)).2 ?_,
    (mem_weightAtMost_iff (p := p)).2 ?_⟩, ?_⟩
  · simp [hsupp, hVSpec]
  · simpa [hsupp, hVSpec] using hk'
  · simp only [AlgHom.toLinearMap_apply, map_pow, ev_X]
    rfl

theorem exists_auxiliary_bezout_identity (hn : 0 < n) (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ)
    (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (j : Fin s) (f : φ) (a G : ℕ) :
    ∃ α β γ : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : LiftedVar ι φ s => n),
      α ∈ weightAtMost p _ _ 1 (2 * (a + G)) ∧ β ∈ weightAtMost p _ _ 1 (2 * (a + G)) ∧
      γ ∈ weightAtMost p _ _ 1 (2 * (a + G)) ∧
      1 = homogenizingPower p _ n hn ^ a * α + wittFrobeniusSubstitution p _ _ (X (auxVar j f 0)) ^ G * β +
        ((extendedRelationFamily (s := s) p n k τ ρ u (Sum.inr ((j, f), 1))).coeff 0) ^ p ^ (n - 1)
          * γ := by
  have : CharP (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : LiftedVar ι φ s => n) p :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective _ (PrimeCoordinates.PrimeFieldClosure p)) p
  have : ExpChar (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : LiftedVar ι φ s => n) p := ExpChar.prime Fact.out
  have hc : ∀ l, (wittVariables p (fun _ : LiftedVar ι φ s => n) (PrimeCoordinates.PrimeFieldClosure p) l).coeff 0 =
      X (σ := CoordIndex fun _ : LiftedVar ι φ s => n) ⟨(l, 0), hn⟩ := fun _ => by
    simp [wittVariables, hn]
  let x : LiftedVar ι φ s → CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : LiftedVar ι φ s => n :=
    fun l => (wittVariables p _ (PrimeCoordinates.PrimeFieldClosure p) l).coeff 0 ^ p ^ (n - 1)
  have hx : ∀ l, x l ∈ weightAtMost p (fun _ : LiftedVar ι φ s => n) (PrimeCoordinates.PrimeFieldClosure p) 1 1 := fun l => by
    simp only [x, hc]
    exact zeroCoord_pow_weight_le_one hn _ rfl
  have hB : ((extendedRelationFamily (s := s) p n k τ ρ u (Sum.inr ((j, f), 1))).coeff 0) ^ p ^ (n - 1) =
      x (auxVar j f 2) * x homogVar + x (auxVar j f 3) * x (auxVar j f 0) - 1 := by
    change (WittVector.constantCoeff (aeval (wittVariables p _ (PrimeCoordinates.PrimeFieldClosure p))
      (X (auxVar j f 2) * X homogVar + X (auxVar j f 3) * X (auxVar j f 0) - 1 :
        MvPolynomial (LiftedVar ι φ s) ℤ))) ^ p ^ (n - 1) = _
    simp only [map_sub, map_add, map_mul, map_one, aeval_X, sub_pow_char_pow, add_pow_char_pow,
      mul_pow, one_pow]
    rfl
  have hT : homogenizingPower p _ n hn = x homogVar := by
    rw [show x homogVar = _ from congrArg (· ^ p ^ (n - 1)) (hc homogVar)]
    rfl
  have hV : wittFrobeniusSubstitution p _ (PrimeCoordinates.PrimeFieldClosure p) (X (auxVar j f 0)) = x (auxVar j f 0) := by
    simp only [wittFrobeniusSubstitution, aeval_X, x]
  rw [hV, hB, hT]
  exact exists_weighted_bezout_identity (hx _) (hx _) (hx _) (hx _) a G

end ArithBounds.WeightedHomogenization
