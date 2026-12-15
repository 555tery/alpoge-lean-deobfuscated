/- Reading edition
Combines weight bounds, relation space inclusions and norm form identities to transfer
vanishing from integer coordinates to number field Witt points.
-/

module

public import P.Arithmetic.W.WittSubstitutionAndScalarRestriction

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore
namespace WittVanishingTransfer
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField

section Gen
variable {K : Type} [Field K]

theorem map_le_of_support_monomials {σ₀ : Type} (ψ : MvPolynomial σ₀ K →ₐ[K] MvPolynomial σ₀ K)
    (M N : Submodule K (MvPolynomial σ₀ K))
    (h : ∀ P ∈ M, ∀ a ∈ P.support, ψ (monomial a 1) ∈ N) : M.map ψ.toLinearMap ≤ N := by
  rintro _ ⟨P, hP, rfl⟩
  rw [AlgHom.toLinearMap_apply, P.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have e : monomial a (P.coeff a) = P.coeff a • monomial a (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [e, map_smul]
  exact N.smul_mem _ (h P hP a ha)

theorem mem_weight_at_most_of_exact {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ} {γ γ' : ℝ} {Q : CoordPolynomial K dep}
    (h : Q ∈ exactWeight p dep K ω γ) (hγ : γ ≤ γ') : Q ∈ weightAtMost p dep K ω γ' :=
  mem_weightAtMost_iff.2 fun b hb => (mem_exactWeight_iff.1 h b hb).le.trans hγ

theorem mem_weight_at_most_mono2 {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ} {γ γ' : ℝ} {Q : CoordPolynomial K dep}
    (h : Q ∈ weightAtMost p dep K ω γ) (hγ : γ ≤ γ') : Q ∈ weightAtMost p dep K ω γ' :=
  mem_weightAtMost_iff.2 fun b hb => (mem_weightAtMost_iff.1 h b hb).trans hγ

theorem relationSpace_mono8 (p : ℕ) [Fact p.Prime] {ν κ : Type} (n : ℕ) {k k' : ℕ} (hk : k ≤ k')
    (r : CoordinateFamily p κ (CoordPolynomial K fun _ : ν => n)) : relationSpace p K n k r ≤ relationSpace p K n k' r := by
  unfold relationSpace
  refine Submodule.map_mono (inf_le_inf_left _ fun Q hQ => mem_weight_at_most_mono2 hQ ?_)
  exact_mod_cast hk

end Gen

theorem le_number_field_reduction_bound (k : ℕ) : k ≤ importedBlockSize k := (Nat.le_self_pow two_ne_zero k).trans (sq_le_number_field_reduction_bound k)

section WittLift2
variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] [CharP K p]

theorem prod_frobenius_forms_eq_scaled_norm {d : ℕ} {ι : Type} (l : ι) (m : ℕ) (δ : WittVector p K)
    (w : Fin d → Fin d → WittVector p K) (Nf : MvPolynomial (Fin d) ℤ)
    (hN : ∏ i : Fin d, ∑ a : Fin d, C (w i a) * X a = map (Int.castRingHom _) Nf) :
    (∏ i : Fin d, ∑ a : Fin d, C (((δ * w i a).coeff 0) ^ p ^ m) * X (l, a) : MvPolynomial (ι × Fin d) K) =
      C ((δ.coeff 0 ^ p ^ m) ^ d) * rename (fun a => (l, a)) (map (Int.castRingHom K) Nf) := by
  have hφ : ((iterateFrobenius K p m).comp (WittVector.constantCoeff (p := p) (R := K))).comp
      (Int.castRingHom (WittVector p K)) = Int.castRingHom K := RingHom.ext_int _ _
  have h2 : map (Int.castRingHom K) Nf =
      map ((iterateFrobenius K p m).comp (WittVector.constantCoeff (p := p) (R := K)))
        (∏ i : Fin d, ∑ a : Fin d, C (w i a) * X a) := by
    rw [hN, map_map, hφ]
  have hcc : ∀ x : WittVector p K, WittVector.constantCoeff (p := p) (R := K) x = x.coeff 0 := fun _ => rfl
  rw [h2]
  simp only [map_prod, map_sum, map_mul, map_C, map_X, rename_C, rename_X, RingHom.coe_comp,
    Function.comp_apply, iterateFrobenius_def, hcc, WittVector.mul_coeff_zero, mul_pow]
  simp only [mul_assoc, ← Finset.mul_sum, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, map_pow]

end WittLift2

theorem witt_subst_mem_signed_norm_span (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [NumberField F] {d : ℕ} {ι : Type} [Fintype ι]
    [DecidableEq ι] (n : ℕ) (θ : 𝓞 F) (Δ : ℤ) (co : 𝓞 F →+ (Fin d → ℤ)) (Nf : MvPolynomial (Fin d) ℤ)
    (z : ι → 𝓞 F) (u : ℕ → ι) (σ : Fin d → (𝓞 F →+* (WittVector p (PrimeCoordinates.PrimeFieldClosure p)))) (hWittEval : SubstFrobeniusLift)
    (hN : ∏ i : Fin d, ∑ a : Fin d, C (σ i (θ ^ (a : ℕ))) * X a = map (Int.castRingHom _) Nf) (j e : ℕ) :
    (wittLinearSubstitution p (PrimeCoordinates.PrimeFieldClosure p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (PrimeCoordinates.PrimeFieldClosure p))) * σ q (θ ^ (a : ℕ)))) ((∏ i, wittFrobeniusSubstitution p (fun _ : ι × Fin d => n) (PrimeCoordinates.PrimeFieldClosure p) (X (u j, i))) ^ e) ∈
      Submodule.span (PrimeCoordinates.PrimeFieldClosure p) {wittFrobeniusSubstitution p (fun _ : ι × Fin d => n) (PrimeCoordinates.PrimeFieldClosure p) (MvPolynomial.map (Int.castRingHom _) (signedNormForm co Nf z u j)) ^ e} := by
  have hB' : ∀ i : Fin d, (wittLinearSubstitution p (PrimeCoordinates.PrimeFieldClosure p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (PrimeCoordinates.PrimeFieldClosure p))) * σ q (θ ^ (a : ℕ)))) (wittFrobeniusSubstitution p (fun _ : ι × Fin d => n) (PrimeCoordinates.PrimeFieldClosure p) (X (u j, i))) =
      wittFrobeniusSubstitution p (fun _ : ι × Fin d => n) (PrimeCoordinates.PrimeFieldClosure p) (∑ a : Fin d, C (((Ring.inverse (Δ : (WittVector p (PrimeCoordinates.PrimeFieldClosure p))) * σ i (θ ^ (a : ℕ))).coeff 0) ^ p ^ (n - 1)) *
        X (u j, a)) := fun i => hWittEval p (PrimeCoordinates.PrimeFieldClosure p) ι d n _ (u j, i)
  have hA : (wittLinearSubstitution p (PrimeCoordinates.PrimeFieldClosure p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (PrimeCoordinates.PrimeFieldClosure p))) * σ q (θ ^ (a : ℕ)))) (∏ i, wittFrobeniusSubstitution p (fun _ : ι × Fin d => n) (PrimeCoordinates.PrimeFieldClosure p) (X (u j, i))) =
      (((Ring.inverse (Δ : (WittVector p (PrimeCoordinates.PrimeFieldClosure p)))).coeff 0 ^ p ^ (n - 1)) ^ d) •
        wittFrobeniusSubstitution p (fun _ : ι × Fin d => n) (PrimeCoordinates.PrimeFieldClosure p) (rename (fun a => (u j, a)) (map (Int.castRingHom (PrimeCoordinates.PrimeFieldClosure p)) Nf)) := by
    rw [map_prod, Finset.prod_congr rfl fun i _ => hB' i, ← map_prod (wittFrobeniusSubstitution p (fun _ : ι × Fin d => n) (PrimeCoordinates.PrimeFieldClosure p)),
      prod_frobenius_forms_eq_scaled_norm p (u j) (n - 1) _ (fun i a => σ i (θ ^ (a : ℕ))) Nf hN, ← smul_eq_C_mul, map_smul]
  obtain ⟨E, hE, hESqOne⟩ : ∃ E : ℤ, signedNormForm co Nf z u j = C E * rename (fun a => (u j, a)) Nf ∧ E * E = 1 :=
    ⟨_, rfl, by split_ifs <;> norm_num⟩
  have hU : wittFrobeniusSubstitution p (fun _ : ι × Fin d => n) (PrimeCoordinates.PrimeFieldClosure p) (MvPolynomial.map (Int.castRingHom _) (signedNormForm co Nf z u j)) =
      (E : (PrimeCoordinates.PrimeFieldClosure p)) • wittFrobeniusSubstitution p (fun _ : ι × Fin d => n) (PrimeCoordinates.PrimeFieldClosure p) (rename (fun a => (u j, a)) (map (Int.castRingHom (PrimeCoordinates.PrimeFieldClosure p)) Nf)) := by
    rw [hE, map_mul, map_C, map_rename, Int.coe_castRingHom, ← smul_eq_C_mul, map_smul]
  have hCastESqOne : (E : (PrimeCoordinates.PrimeFieldClosure p)) * (E : (PrimeCoordinates.PrimeFieldClosure p)) = 1 := by rw [← Int.cast_mul, hESqOne, Int.cast_one]
  rw [map_pow, hA, hU, smul_pow, smul_pow]
  refine Submodule.mem_span_singleton.2 ⟨(((Ring.inverse (Δ : (WittVector p (PrimeCoordinates.PrimeFieldClosure p)))).coeff 0 ^ p ^ (n - 1)) ^ d) ^ e * (E : (PrimeCoordinates.PrimeFieldClosure p)) ^ e, ?_⟩
  rw [smul_smul, mul_assoc, ← mul_pow, hCastESqOne, one_pow, mul_one]

theorem witt_image_eq_power_basis_sum (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [NumberField F] {d : ℕ} (θ : 𝓞 F) (Δ : ℤ)
    (co : 𝓞 F →+ (Fin d → ℤ)) (σ : 𝓞 F →+* (WittVector p (PrimeCoordinates.PrimeFieldClosure p))) (hPNotDvd2 : ¬ (p : ℤ) ∣ Δ)
    (hRouting3 : ∀ x : 𝓞 F, (Δ : 𝓞 F) * x = ∑ a : Fin d, co x a • θ ^ (a : ℕ)) (x : 𝓞 F) :
    ∑ a : Fin d, WittVector.map (algebraMap (PrimeCoordinates.PrimeFieldClosure p) (PrimeCoordinates.PrimeFieldClosure p)) (Ring.inverse (Δ : (WittVector p (PrimeCoordinates.PrimeFieldClosure p))) * σ (θ ^ (a : ℕ))) *
      ((co x a : ℤ) : (WittVector p (PrimeCoordinates.PrimeFieldClosure p))) = σ x := by
  have hWittMapId : ∀ w : (WittVector p (PrimeCoordinates.PrimeFieldClosure p)), WittVector.map (algebraMap (PrimeCoordinates.PrimeFieldClosure p) (PrimeCoordinates.PrimeFieldClosure p)) w = w := fun w =>
    WittVector.ext fun i => by rw [WittVector.map_coeff]; rfl
  have hu : IsUnit (Δ : (WittVector p (PrimeCoordinates.PrimeFieldClosure p))) := by
    apply WittVector.isUnit_of_coeff_zero_ne_zero
    have h0 : (Δ : (WittVector p (PrimeCoordinates.PrimeFieldClosure p))).coeff 0 = (Δ : (PrimeCoordinates.PrimeFieldClosure p)) :=
      map_intCast (WittVector.constantCoeff (p := p) (R := (PrimeCoordinates.PrimeFieldClosure p))) Δ
    rw [h0]
    intro h
    exact hPNotDvd2 ((CharP.intCast_eq_zero_iff (PrimeCoordinates.PrimeFieldClosure p) p Δ).1 h)
  simp only [hWittMapId]
  calc ∑ a : Fin d, Ring.inverse (Δ : (WittVector p (PrimeCoordinates.PrimeFieldClosure p))) * σ (θ ^ (a : ℕ)) * ((co x a : ℤ) : (WittVector p (PrimeCoordinates.PrimeFieldClosure p))) =
        Ring.inverse (Δ : (WittVector p (PrimeCoordinates.PrimeFieldClosure p))) * σ ((Δ : 𝓞 F) * x) := by
        rw [hRouting3 x, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [map_zsmul, zsmul_eq_mul]
        ring
    _ = σ x := by rw [map_mul, map_intCast, ← mul_assoc, Ring.inverse_mul_cancel _ hu, one_mul]

end WittVanishingTransfer

open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField

theorem number_field_vanishing_of_integer : WittLemmasImplyTransfer := by
  intro hScoreBound hEAux hWittEval hNull hResidueInput hNBound hFieldBound3 hNormInput F _ _ d ι κ _ _ _ n s k θ f Δ co Nf ρ' z ρ u g τ γ p _ σ hθ hCoPos _hn hEqvScaled hρ hrel hPNotDvd2 hσ hEvalZero G hG
  have hN := hNormInput F d θ f Δ co Nf p σ hθ hEqvScaled hσ
  have hResidueEval : ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι × Fin d => n) (integerWittPoint p (PrimeCoordinates.PrimeFieldClosure p) (fun q : ι × Fin d => co (z q.1) q.2)) ((wittLinearSubstitution p (PrimeCoordinates.PrimeFieldClosure p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (PrimeCoordinates.PrimeFieldClosure p))) * σ q (θ ^ (a : ℕ)))) G) = 0 := by
    refine hEvalZero _ (hNull p (PrimeCoordinates.PrimeFieldClosure p) (ι × Fin d) (κ × Fin d) (κ × Fin d) Unit n k (importedBlockSize k) s (wittLinearSubstitution p (PrimeCoordinates.PrimeFieldClosure p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (PrimeCoordinates.PrimeFieldClosure p))) * σ q (θ ^ (a : ℕ)))) (fun q : κ × Fin d => eval₂ ((WittVector.map C).comp (σ q.2)) (fun l => wittVariables p (fun _ : ι × Fin d => n) (PrimeCoordinates.PrimeFieldClosure p) (l, q.2)) (ρ q.1)) (fun i : κ × Fin d => aeval (wittVariables p (fun _ : ι × Fin d => n) (PrimeCoordinates.PrimeFieldClosure p)) (ρ' i))
      (fun q => τ q.1) (fun q => τ q.1 + inverseQuadraticExponent k) γ (fun j => γ j + inverseQuadraticExponent k * k)
      (fun j _ => (∏ i, wittFrobeniusSubstitution p (fun _ : ι × Fin d => n) (PrimeCoordinates.PrimeFieldClosure p) (X (u j, i))) ^ g j)
      (fun j _ => wittFrobeniusSubstitution p (fun _ : ι × Fin d => n) (PrimeCoordinates.PrimeFieldClosure p) (MvPolynomial.map (Int.castRingHom _) (signedNormForm co Nf z u j)) ^ g j)
      ?_ ?_ ?_ ?_ (Submodule.mem_map_of_mem hG))
    · refine WittVanishingTransfer.map_le_of_support_monomials _ _ _ fun P hP a ha => ?_
      have hd := hScoreBound p (PrimeCoordinates.PrimeFieldClosure p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (PrimeCoordinates.PrimeFieldClosure p))) * σ q (θ ^ (a : ℕ))) (fun _ => 1) a
      refine WittVanishingTransfer.mem_weight_at_most_of_exact hd ?_
      have h1 : indexWeight p (fun q : ι × Fin d => (fun _ : ι => (1 : ℝ)) q.1) a ≤ k := mem_weightAtMost_iff.1 hP a ha
      exact h1.trans (by exact_mod_cast WittVanishingTransfer.le_number_field_reduction_bound k)
    · intro j _
      refine WittVanishingTransfer.map_le_of_support_monomials _ _ _ fun P hP a ha => ?_
      have hP1 : indexWeight p (fun q : ι × Fin d => (fun _ : ι => (1 : ℝ)) q.1) a ≤ k :=
        mem_weightAtMost_iff.1 (Submodule.mem_inf.1 hP).1 a ha
      have hP2 : indexWeight p (fun q : ι × Fin d => τ q.1) a ≤ γ j := mem_weightAtMost_iff.1 (Submodule.mem_inf.1 hP).2 a ha
      have hUnitScoreBound := WittVanishingTransfer.mem_weight_at_most_of_exact (hScoreBound p (PrimeCoordinates.PrimeFieldClosure p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (PrimeCoordinates.PrimeFieldClosure p))) * σ q (θ ^ (a : ℕ))) (fun _ => 1) a) hP1
      have hTauScoreBound := WittVanishingTransfer.mem_weight_at_most_of_exact (hScoreBound p (PrimeCoordinates.PrimeFieldClosure p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (PrimeCoordinates.PrimeFieldClosure p))) * σ q (θ ^ (a : ℕ))) τ a) hP2
      have hδ : (0 : ℝ) ≤ inverseQuadraticExponent k := by unfold inverseQuadraticExponent; positivity
      have h3 := hResidueInput p (PrimeCoordinates.PrimeFieldClosure p) (ι × Fin d) n k (fun q => τ q.1) (inverseQuadraticExponent k) (γ j) hδ (Submodule.mem_inf.2 ⟨hUnitScoreBound, hTauScoreBound⟩)
      exact Submodule.mem_inf.2 ⟨WittVanishingTransfer.mem_weight_at_most_mono2 hUnitScoreBound (by exact_mod_cast WittVanishingTransfer.le_number_field_reduction_bound k), h3⟩
    · exact (hNBound p (PrimeCoordinates.PrimeFieldClosure p) (ι × Fin d) κ d n k (wittLinearSubstitution p (PrimeCoordinates.PrimeFieldClosure p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (PrimeCoordinates.PrimeFieldClosure p))) * σ q (θ ^ (a : ℕ)))) (fun q b => Ring.inverse (Δ : (WittVector p (PrimeCoordinates.PrimeFieldClosure p))) ^ (k + 1) * σ q (θ ^ (b : ℕ))) (fun q : κ × Fin d => eval₂ ((WittVector.map C).comp (σ q.2)) (fun l => wittVariables p (fun _ : ι × Fin d => n) (PrimeCoordinates.PrimeFieldClosure p) (l, q.2)) (ρ q.1)) (fun i : κ × Fin d => aeval (wittVariables p (fun _ : ι × Fin d => n) (PrimeCoordinates.PrimeFieldClosure p)) (ρ' i))
        (hFieldBound3 F d ι κ n k θ f Δ co ρ' ρ p σ hθ hPNotDvd2 hρ hrel)).trans
        (WittVanishingTransfer.relationSpace_mono8 p n (WittVanishingTransfer.le_number_field_reduction_bound k) _)
    · intro j _ _
      exact WittVanishingTransfer.witt_subst_mem_signed_norm_span p n θ Δ co Nf z u σ hWittEval hN j (g j)
  have hE := hEAux p (PrimeCoordinates.PrimeFieldClosure p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (PrimeCoordinates.PrimeFieldClosure p))) * σ q (θ ^ (a : ℕ))) (PrimeCoordinates.PrimeFieldClosure p) (integerWittPoint p (PrimeCoordinates.PrimeFieldClosure p) (fun q : ι × Fin d => co (z q.1) q.2))
  have hMappedSumEq : (fun q : ι × Fin d => ∑ a : Fin d, WittVector.map (algebraMap (PrimeCoordinates.PrimeFieldClosure p) (PrimeCoordinates.PrimeFieldClosure p)) ((fun q a => Ring.inverse (Δ : (WittVector p (PrimeCoordinates.PrimeFieldClosure p))) * σ q (θ ^ (a : ℕ))) q.2 a) *
      integerWittPoint p (PrimeCoordinates.PrimeFieldClosure p) (fun q : ι × Fin d => co (z q.1) q.2) (q.1, a)) = fun q => σ q.2 (z q.1) :=
    funext fun q => WittVanishingTransfer.witt_image_eq_power_basis_sum p θ Δ co (σ q.2) hPNotDvd2 hθ.coord (z q.1)
  have key : ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι × Fin d => n) (fun q : ι × Fin d => σ q.2 (z q.1)) =
      (ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι × Fin d => n) (integerWittPoint p (PrimeCoordinates.PrimeFieldClosure p) (fun q : ι × Fin d => co (z q.1) q.2))).comp (wittLinearSubstitution p (PrimeCoordinates.PrimeFieldClosure p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (PrimeCoordinates.PrimeFieldClosure p))) * σ q (θ ^ (a : ℕ)))) :=
    (congrArg (ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι × Fin d => n)) hMappedSumEq.symm).trans hE.symm
  exact (DFunLike.congr_fun key G).trans (by rw [AlgHom.comp_apply]; exact hResidueEval)

end ArithmeticCore
