/- Reading edition
Constructs a derivation into the quotient by relation gradients and uses it to obtain
polynomial relations with prescribed scaled linear Taylor terms.
-/

import P.NumberFields.P.PresentationAndTaylorLiftingImplications

noncomputable section
namespace ArithmeticCore.NumberFields
open NumberField MvPolynomial

section Linear
variable {R : Type} [CommRing R] {σ : Type} [DecidableEq σ]

private theorem coeff_single_one_mul (f g : MvPolynomial σ R) (j : σ) :
    (f * g).coeff (Finsupp.single j 1) =
      f.coeff 0 * g.coeff (Finsupp.single j 1) + f.coeff (Finsupp.single j 1) * g.coeff 0 := by
  rw [coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map]
  rw [show Finset.HasAntidiagonal.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} by decide]
  simp

private theorem exists_single_of_degree_one {μ : σ →₀ ℕ} (h : μ.degree = 1) :
    ∃ j, μ = Finsupp.single j 1 := by
  by_cases h0 : μ = 0
  · subst h0
    simp at h
  obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 h0
  refine ⟨j, ?_⟩
  have hle : Finsupp.single j 1 ≤ μ := by
    rw [Finsupp.single_le_iff]
    simp only [Finsupp.coe_zero, Pi.zero_apply] at hj
    omega
  have e : μ = Finsupp.single j 1 + (μ - Finsupp.single j 1) := (add_tsub_cancel_of_le hle).symm
  have hd := congrArg Finsupp.degree e
  rw [map_add, Finsupp.degree_single, h] at hd
  have h2 : (μ - Finsupp.single j 1).degree = 0 := by omega
  rw [Finsupp.degree_eq_zero_iff] at h2
  rw [e, h2, add_zero]

end Linear

section Gradient
variable {F : Type} [Field F] [NumberField F] {r : ℕ}

private theorem taylor_coeff_zero2 (s : Fin r → 𝓞 F) (P : MvPolynomial (Fin r) ℤ) :
    (taylorExpansion s P).coeff 0 = aeval s P := by
  have h : (constantCoeff : MvPolynomial (Fin r) (𝓞 F) →+* 𝓞 F).toIntAlgHom.comp
      (aeval fun i => C (s i) + X i) = aeval s :=
    MvPolynomial.algHom_ext fun i => by simp
  exact DFunLike.congr_fun h P

private def taylorLinearCoeff (s : Fin r → 𝓞 F) (P : MvPolynomial (Fin r) ℤ) : Fin r → 𝓞 F :=
  fun j => (taylorExpansion s P).coeff (Finsupp.single j 1)

private theorem gradientAt_zero (s : Fin r → 𝓞 F) : taylorLinearCoeff s 0 = 0 := by
  funext j
  simp [taylorLinearCoeff, taylorExpansion]

private theorem taylor_linear_coeff_add (s : Fin r → 𝓞 F) (P Q : MvPolynomial (Fin r) ℤ) :
    taylorLinearCoeff s (P + Q) = taylorLinearCoeff s P + taylorLinearCoeff s Q := by
  funext j
  simp [taylorLinearCoeff, taylorExpansion]

private theorem taylor_linear_coeff_sub (s : Fin r → 𝓞 F) (P Q : MvPolynomial (Fin r) ℤ) :
    taylorLinearCoeff s (P - Q) = taylorLinearCoeff s P - taylorLinearCoeff s Q := by
  funext j
  simp [taylorLinearCoeff, taylorExpansion]

private theorem taylor_linear_coeff_mul (s : Fin r → 𝓞 F) (P Q : MvPolynomial (Fin r) ℤ) :
    taylorLinearCoeff s (P * Q) = aeval s P • taylorLinearCoeff s Q + aeval s Q • taylorLinearCoeff s P := by
  funext j
  have hP := taylor_coeff_zero2 s P
  have hQ := taylor_coeff_zero2 s Q
  simp only [taylorExpansion] at hP hQ
  simp only [taylorLinearCoeff, taylorExpansion, map_mul, coeff_single_one_mul, hP, hQ, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  ring

private theorem taylor_linear_coeff_X (s : Fin r → 𝓞 F) (i : Fin r) : taylorLinearCoeff s (X i) = Pi.single i 1 := by
  funext j
  simp [taylorLinearCoeff, taylorExpansion, coeff_X', coeff_C, Pi.single_apply, Finsupp.single_left_inj, eq_comm]

private def relationGradientSpan2 (s : Fin r → 𝓞 F) : Submodule (𝓞 F) (Fin r → 𝓞 F) :=
  Submodule.span (𝓞 F) (taylorLinearCoeff s '' (evaluationIdeal s : Set (MvPolynomial (Fin r) ℤ)))

private theorem gradient_mk_eq_of_aeval_eq (s : Fin r → 𝓞 F) {P Q : MvPolynomial (Fin r) ℤ} (h : aeval s P = aeval s Q) :
    (Submodule.Quotient.mk (taylorLinearCoeff s P) : (Fin r → 𝓞 F) ⧸ relationGradientSpan2 s) =
        Submodule.Quotient.mk (taylorLinearCoeff s Q) := by
  rw [Submodule.Quotient.eq, ← taylor_linear_coeff_sub]
  refine Submodule.subset_span ⟨P - Q, ?_, rfl⟩
  change P - Q ∈ RingHom.ker _
  rw [RingHom.mem_ker]
  simp [h]

private def quotientGradientDerivation (s : Fin r → 𝓞 F)
    (hs : Function.Surjective (fun P : MvPolynomial (Fin r) ℤ => aeval s P)) :
    Derivation ℤ (𝓞 F) ((Fin r → 𝓞 F) ⧸ relationGradientSpan2 s) :=
  Derivation.mk' (AddMonoidHom.toIntLinearMap
    { toFun := fun a => Submodule.Quotient.mk (taylorLinearCoeff s (Function.surjInv hs a))
      map_zero' := by
        rw [gradient_mk_eq_of_aeval_eq s ((Function.surjInv_eq hs 0).trans (map_zero (aeval s)).symm), gradientAt_zero]
        rfl
      map_add' := fun a b => by
        rw [← Submodule.Quotient.mk_add, ← taylor_linear_coeff_add]
        refine gradient_mk_eq_of_aeval_eq s ?_
        rw [map_add]
        exact (Function.surjInv_eq hs _).trans
          (congrArg₂ (· + ·) (Function.surjInv_eq hs a) (Function.surjInv_eq hs b)).symm })
    fun a b => by
      simp only [AddMonoidHom.coe_toIntLinearMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_add]
      have ha : aeval s (Function.surjInv hs a) = a := Function.surjInv_eq hs a
      have hb : aeval s (Function.surjInv hs b) = b := Function.surjInv_eq hs b
      rw [gradient_mk_eq_of_aeval_eq s (Q := Function.surjInv hs a * Function.surjInv hs b)
        (by rw [map_mul, ha, hb]; exact Function.surjInv_eq hs _), taylor_linear_coeff_mul, ha, hb]

private theorem quotientGradientDerivation_apply_gen (s : Fin r → 𝓞 F)
    (hs : Function.Surjective (fun P : MvPolynomial (Fin r) ℤ => aeval s P)) (i : Fin r) :
    quotientGradientDerivation s hs (s i) = Submodule.Quotient.mk (Pi.single i 1) := by
  rw [← taylor_linear_coeff_X]
  exact gradient_mk_eq_of_aeval_eq s ((Function.surjInv_eq hs (s i)).trans (aeval_X s i).symm)

private theorem exists_relation_of_mem_gradientSpan2 (s : Fin r → 𝓞 F)
    (hs : Function.Surjective (fun P : MvPolynomial (Fin r) ℤ => aeval s P)) {v : Fin r → 𝓞 F}
    (hWitness : v ∈ relationGradientSpan2 s) : ∃ P ∈ evaluationIdeal s, taylorLinearCoeff s P = v := by
  induction hWitness using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨P, hP, rfl⟩ := hx
    exact ⟨P, hP, rfl⟩
  | zero => exact ⟨0, Submodule.zero_mem _, gradientAt_zero s⟩
  | add x y _ _ hx hy =>
    obtain ⟨P, hP, rfl⟩ := hx
    obtain ⟨Q, hQ, rfl⟩ := hy
    exact ⟨P + Q, Ideal.add_mem _ hP hQ, taylor_linear_coeff_add s P Q⟩
  | smul c x _ hx =>
    obtain ⟨P, hP, rfl⟩ := hx
    obtain ⟨Q, hQ'⟩ := hs c
    have hQ : aeval s Q = c := hQ'
    refine ⟨Q * P, Ideal.mul_mem_left _ _ hP, ?_⟩
    have hP0 : aeval s P = 0 := RingHom.mem_ker.1 hP
    rw [taylor_linear_coeff_mul, hQ, hP0, zero_smul, add_zero]

private theorem agree_two_of_scaled_gradient (s : Fin r → 𝓞 F) {P : MvPolynomial (Fin r) ℤ} (hP : P ∈ evaluationIdeal s)
    (δ : 𝓞 F) (i : Fin r) (h : taylorLinearCoeff s P = δ • Pi.single i 1) :
    congrBelowDegree 2 (taylorExpansion s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F))) := by
  intro μ hμ
  rcases Nat.lt_or_ge μ.degree 1 with h0 | h1
  · obtain rfl : μ = 0 := (Finsupp.degree_eq_zero_iff μ).1 (by omega)
    rw [taylor_coeff_zero2, RingHom.mem_ker.1 hP]
    simp
  · obtain ⟨j, rfl⟩ := exists_single_of_degree_one (show μ.degree = 1 by omega)
    have hj := congrFun h j
    simp only [taylorLinearCoeff, Pi.smul_apply, smul_eq_mul] at hj
    rw [hj, coeff_C_mul, coeff_X']
    simp [Pi.single_apply, Finsupp.single_left_inj, eq_comm]

end Gradient

theorem reduction_with_scaled_taylor_lifting : reductionWithScaledTaylorLifting := by
  intro hK hIndexJ F _ _ m δ x hδ r s hs
  have hInitial : ∀ i, ∃ P, congrBelowDegree 2 (taylorExpansion s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F))) := by
    intro i
    have hVanish2 : Submodule.Quotient.mk (δ • Pi.single i 1) = (0 : (Fin r → 𝓞 F) ⧸ relationGradientSpan2 s) := by
      rw [Submodule.Quotient.mk_smul, ← quotientGradientDerivation_apply_gen s hs i,
        ← Derivation.liftKaehlerDifferential_comp_D, ← LinearMap.map_smul, hK F δ (s i) hδ, map_zero]
    obtain ⟨P, hP, hg⟩ := exists_relation_of_mem_gradientSpan2 s hs ((Submodule.Quotient.mk_eq_zero _).1 hVanish2)
    exact ⟨P, agree_two_of_scaled_gradient s hP δ i hg⟩
  obtain ⟨P, hP⟩ := hIndexJ F r m s δ hs hInitial (C x)
  refine ⟨P, fun μ hμ => ?_⟩
  have h := hP μ hμ
  rw [← map_mul] at h
  exact h

end ArithmeticCore.NumberFields
