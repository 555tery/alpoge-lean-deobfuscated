/- Reading edition
Combines Witt matrix substitution, norm polynomial factorization and integral coordinate
reconstruction to transfer integer null vanishing to number field points.
-/

import P.ExplicitBounds.I.IntegralCoordinateTransferDefinitions
import P.ExplicitBounds.W.WittNullSpaceTransferCriteria
import P.ExplicitBounds.W.WittCoordinateSubstitution
import P.ExplicitBounds.W.WittIntegerUnitsAndCharacteristic

section

noncomputable section

namespace ArithBounds.IntegralCoordinateTransfer

open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField

private theorem weight_at_most_mono2 {p : ℕ} [Fact p.Prime] {K ν : Type} [Field K] {n : ℕ} {ω : ν → ℝ}
    {γ γ' : ℝ} (h : γ ≤ γ') : weightAtMost p (fun _ : ν => n) K ω γ ≤ weightAtMost p (fun _ : ν => n) K ω γ' :=
  restrictSupport_mono K fun _ ha => (show _ ≤ γ from ha).trans h

private theorem relation_space_mono2 (p : ℕ) [Fact p.Prime] {K ν κ : Type} [Field K] (n : ℕ) {k k' : ℕ}
    (hk : k ≤ k') (r : CoordinateFamily p κ (CoordPolynomial K
        fun _ : ν => n)) : ArithmeticCore.relationSpace p K n k r ≤ ArithmeticCore.relationSpace p K n k' r :=
  Submodule.map_mono (inf_le_inf_left _ (weight_at_most_mono2 (by exact_mod_cast hk)))

private theorem le_transfer_bound (k : ℕ) : k ≤ transferBound k :=
  (Nat.le_self_pow two_ne_zero k).trans (sq_le_transfer_bound k)

private theorem map_weight_le_witt_matrix_subst (p : ℕ) [Fact p.Prime] {K ι : Type} [Field K] {d n : ℕ}
    (c : Fin d → Fin d → WittVector p K) (ω : ι → ℝ) (γ : ℝ) :
    (weightAtMost p (fun _ : ι × Fin d => n) K (fun q => ω q.1) γ).map
      (wittMatrixSubst p K ι d n c).toLinearMap ≤
        weightAtMost p (fun _ : ι × Fin d => n) K (fun q => ω q.1) γ := by
  conv_lhs => rw [weightAtMost, restrictSupport_eq_span]
  rw [Submodule.map_span_le]
  rintro _ ⟨a, ha, rfl⟩
  exact restrictSupport_mono K (fun b hb => (show indexWeight p _ b = _ from hb).trans_le ha)
    (witt_matrix_subst_monomial_weight p K ι d n c ω a)

private theorem subst_prod_lifts_eq_smul_norm_lift (p : ℕ) [Fact p.Prime] {K ι : Type} [Field K]
    [CharP K p] {d n : ℕ} (δ : WittVector p K) (w : Fin d → Fin d → WittVector p K)
    (Nf : MvPolynomial (Fin d) ℤ)
    (hN : ∏ i : Fin d, ∑ a : Fin d, C (w i a) * X a = map (Int.castRingHom _) Nf)
    (l : ι) (ε : ℤ) (hε : ε * ε = 1) :
    ∃ t : K, wittMatrixSubst p K ι d n (fun q a => δ * w q a)
        (∏ i, wittFrobeniusSubstitution p (fun _ : ι × Fin d => n) K (X (l, i))) =
      t • wittFrobeniusSubstitution p (fun _ : ι × Fin d => n) K
        (map (Int.castRingHom K) (C ε * rename (fun a => (l, a)) Nf)) := by
  set φ : WittVector p K →+* K := (iterateFrobenius K p (n - 1)).comp WittVector.constantCoeff
  have hφ : ∀ x : WittVector p K, x.coeff 0 ^ p ^ (n - 1) = φ x := fun _ => rfl
  have key : (∏ i : Fin d, ∑ a : Fin d, C (φ (w i a)) * X (l, a) : MvPolynomial (ι × Fin d) K) =
      rename (fun a => (l, a)) (map (Int.castRingHom K) Nf) := by
    rw [← RingHom.ext_int (φ.comp (Int.castRingHom _)) (Int.castRingHom K), ← map_map, ← hN]
    simp [map_prod, map_sum]
  have hProdLinearForms : (∏ i : Fin d, ∑ a : Fin d, C (φ (δ * w i a)) * X (l, a) :
      MvPolynomial (ι × Fin d) K) =
      (φ δ ^ d * ε : K) • map (Int.castRingHom K) (C ε * rename (fun a => (l, a)) Nf) := by
    simp only [map_mul φ, C_mul, mul_assoc, ← Finset.mul_sum]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, key,
      map_mul, map_C, map_rename, smul_eq_C_mul, eq_intCast, ← mul_assoc, ← C_pow, ← C_mul,
      mul_assoc, ← Int.cast_mul, hε, Int.cast_one, mul_one]
  refine ⟨φ δ ^ d * ε, ?_⟩
  rw [map_prod]
  simp only [witt_matrix_subst_frobenius_X, hφ]
  rw [← map_prod, hProdLinearForms, map_smul]

private theorem witt_sum_coords_eq_embedding {F : Type} [Field F] [NumberField F] {d : ℕ} {θ : 𝓞 F}
    {Δ : ℤ} {co : 𝓞 F →+ (Fin d → ℤ)} {p : ℕ} [Fact p.Prime] (hp : ¬ (p : ℤ) ∣ Δ)
    (hPowerExpansion : ∀ x : 𝓞 F, (Δ : 𝓞 F) * x = ∑ a : Fin d, co x a • θ ^ (a : ℕ))
    (σ : 𝓞 F →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p)) (x : 𝓞 F) :
    ∑ a : Fin d, Ring.inverse (Δ : WittVector p (PrimeCoordinates.PrimeFieldClosure p)) * σ (θ ^ (a : ℕ)) *
      (co x a : WittVector p (PrimeCoordinates.PrimeFieldClosure p)) = σ x := by
  have hu := ArithBounds.WittRootLifting.isUnit_intCast_of_not_dvd p (PrimeCoordinates.PrimeFieldClosure p) Δ hp
  simp_rw [mul_assoc, ← Finset.mul_sum, mul_comm (σ _), ← zsmul_eq_mul, ← map_zsmul, ← map_sum,
    ← hPowerExpansion, map_mul, map_intCast]
  exact Ring.inverse_mul_cancel_left _ _ hu

theorem number_field_null_of_integer_null {F : Type} [Field F] [NumberField F] {d : ℕ}
    {ι κ : Type} [Fintype ι] [DecidableEq ι] {n s k : ℕ} {θ : 𝓞 F}
    {f : Polynomial ℤ} {Δ : ℤ} {co : 𝓞 F →+ (Fin d → ℤ)} {Nf : MvPolynomial (Fin d) ℤ}
    {ρ' : κ × Fin d → MvPolynomial (ι × Fin d) ℤ} {z : ι → 𝓞 F} {ρ : κ → MvPolynomial ι (𝓞 F)}
    {u : ℕ → ι} {g : ℕ → ℕ} {τ : ι → ℝ} {γ : ℕ → ℝ} {p : ℕ} [Fact p.Prime]
    {σ : Fin d → (𝓞 F →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p))} (hT : IntegralCoordinateData F d θ f Δ co)
    (hEvalNorm3 : ∀ m : Fin d → ℤ, eval m Nf = Algebra.norm ℤ (∑ a : Fin d, m a • θ ^ (a : ℕ)))
    (hIndexWeightEq : ∀ i, (ρ i).totalDegree ≤ k)
    (hrel : ∀ i, ∑ b : Fin d, C (θ ^ (b : ℕ)) * map (Int.castRingHom (𝓞 F)) (ρ' (i, b)) =
      aeval (fun l : ι => ∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a))
        (homogenizeAt (Δ : 𝓞 F) (k + 1) (ρ i)))
    (hp : ¬ (p : ℤ) ∣ Δ)
    (hσ : ∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (PrimeCoordinates.PrimeFieldClosure p)))
    (hShiftedBound : IntegerNullVanishing p n s (transferBound k) ρ'
      (fun q => τ q.1 + weightIncrement k) (fun j => γ j + weightIncrement k * k)
      (signedNormPolynomial co Nf z u) g (fun q => co (z q.1) q.2)) :
    NumberFieldNullVanishing p n s k σ z ρ u g τ γ := by
  intro G hG
  set c : Fin d → Fin d → WittVector p (PrimeCoordinates.PrimeFieldClosure p) := fun q a =>
    Ring.inverse (Δ : WittVector p (PrimeCoordinates.PrimeFieldClosure p)) * σ q (θ ^ (a : ℕ))
  have hk : (k : ℝ) ≤ transferBound k := by exact_mod_cast le_transfer_bound k
  have hδ : 0 ≤ weightIncrement k := by unfold weightIncrement; positivity
  have hResidueClosureAux := map_weight_le_witt_matrix_subst p (K := PrimeCoordinates.PrimeFieldClosure p) (ι := ι) (n := n) c
  have hD : (weightAtMost p (fun _ : ι × Fin d => n) (PrimeCoordinates.PrimeFieldClosure p) 1 k).map
      (wittMatrixSubst p _ ι d n c).toLinearMap ≤
      weightAtMost p (fun _ : ι × Fin d => n) (PrimeCoordinates.PrimeFieldClosure p) 1 (transferBound k) :=
    (hResidueClosureAux (fun _ => 1) k).trans (weight_at_most_mono2 hk)
  have hB : ∀ j < s, (weightAtMost p (fun _ : ι × Fin d => n) (PrimeCoordinates.PrimeFieldClosure p) 1 k ⊓
      weightAtMost p (fun _ : ι × Fin d => n) (PrimeCoordinates.PrimeFieldClosure p) (fun q => τ q.1) (γ j)).map
        (wittMatrixSubst p _ ι d n c).toLinearMap ≤
      weightAtMost p (fun _ : ι × Fin d => n) (PrimeCoordinates.PrimeFieldClosure p) 1 (transferBound k) ⊓
        weightAtMost p (fun _ : ι × Fin d => n) (PrimeCoordinates.PrimeFieldClosure p) (fun q => τ q.1 + weightIncrement k)
          (γ j + weightIncrement k * k) := by
    intro j _
    have e := weight_bound_add_const p (PrimeCoordinates.PrimeFieldClosure p) (ι × Fin d) n k (fun q => τ q.1) (γ j) hδ
    refine (Submodule.map_inf_le _).trans (le_inf (inf_le_left.trans hD) ?_)
    exact (inf_le_inf (hResidueClosureAux (fun _ => 1) k) (hResidueClosureAux τ (γ j))).trans e
  have h0 := (map_relation_space_le_of_coeff_eq p k (wittMatrixSubst p _ ι d n c)
    (fun q b => Ring.inverse (Δ : WittVector p (PrimeCoordinates.PrimeFieldClosure p)) ^ (k + 1) * σ q (θ ^ (b : ℕ)))
    (fun q => eval₂ ((WittVector.map C).comp (σ q.2))
      (fun l => wittVariables p (fun _ : ι × Fin d => n) (PrimeCoordinates.PrimeFieldClosure p) (l, q.2)) (ρ q.1))
    (fun i => aeval (wittVariables p (fun _ : ι × Fin d => n) (PrimeCoordinates.PrimeFieldClosure p)) (ρ' i))
    (witt_coeff_eq_coordinate_sum n k θ Δ ρ' ρ p σ hp hIndexWeightEq hrel)).trans
      (relation_space_mono2 p n (le_transfer_bound k) _)
  have hN := prod_linear_forms_eq_norm_polynomial θ Nf p σ hEvalNorm3 hσ
  have hU : ∀ j < s, ∀ _ : Unit, wittMatrixSubst p _ ι d n c
      ((∏ i, wittFrobeniusSubstitution p (fun _ : ι × Fin d => n) (PrimeCoordinates.PrimeFieldClosure p) (X (u j, i))) ^ g j) ∈
      Submodule.span (PrimeCoordinates.PrimeFieldClosure p) {wittFrobeniusSubstitution p (fun _ : ι × Fin d =>
          n) (PrimeCoordinates.PrimeFieldClosure p)
        (map (Int.castRingHom _) (signedNormPolynomial co Nf z u j)) ^ g j} := by
    intro j _ _
    obtain ⟨t, ht⟩ := subst_prod_lifts_eq_smul_norm_lift p (n := n) _ (fun q a => σ q (θ ^ (a : ℕ)))
      Nf hN (u j) (if 0 ≤ eval (co (z (u j))) Nf then 1 else -1) (by split_ifs <;> norm_num)
    rw [map_pow, ht, smul_pow]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  have hMapMemAux := hShiftedBound _ (map_null_le_of_compatible p hD hB h0 hU (Submodule.mem_map_of_mem hG))
  have hWittMapSum : (fun q : ι × Fin d => ∑ a : Fin d,
      WittVector.map (algebraMap (PrimeCoordinates.PrimeFieldClosure p) (PrimeCoordinates.PrimeFieldClosure p)) (c q.2 a) *
        integerWittPoint p (PrimeCoordinates.PrimeFieldClosure p) (fun q : ι × Fin d => co (z q.1) q.2) (q.1, a)) =
      fun q => σ q.2 (z q.1) := by
    funext q
    simp only [Algebra.algebraMap_self, WittVector.map_id, integerWittPoint]
    exact witt_sum_coords_eq_embedding hp hT.mul_eq_sum_proj_mul (σ q.2) (z q.1)
  rw [← hWittMapSum, ← eval_comp_witt_matrix_subst]
  exact hMapMemAux

end ArithBounds.IntegralCoordinateTransfer
