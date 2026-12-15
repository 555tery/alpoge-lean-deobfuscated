/- Reading edition
Establishes linearity and compatibility of logarithmic derivatives with field maps and
uses dual derivations to construct spanning directions from algebraically independent
coordinates.
-/

module
public import P.Arithmetic.D.DerivationAndIntegralRelationStatements
public import P.Arithmetic.I.ImplicitDifferentiationAtSimpleRoots

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.FourPointHypotheses

namespace DerivationSpanning

variable {γ σ S S' : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field S] [Field S'] {s r : ℕ}
  (𝒮 : ScaledEmbedding γ s (σ ⊕ Fin r))

omit [Fintype γ] in
theorem apply_eval_params_vars (φ : S →+* S') {ι : Type} (c : γ → S) (x : ι → S) (f : MvPolynomial (γ ⊕ ι) ℤ) :
    φ (evaluationHom2 c x f) = evaluationHom2 (φ ∘ c) (φ ∘ x) f := by
  unfold evaluationHom2
  rw [MvPolynomial.map_eval₂Hom, show φ.comp (Int.castRingHom S) = Int.castRingHom S' from RingHom.ext_int _ _]
  exact congrArg (fun y => eval₂Hom (Int.castRingHom S') y f) (funext fun i => by cases i <;> rfl)

omit [Fintype γ] in
theorem apply_eval_coeff_poly (φ : S →+* S') {ι : Type} (c : γ → S) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : φ (evalCoeffPoly c x Θ a) = evalCoeffPoly (φ ∘ c) (φ ∘ x) (φ Θ) a := by
  unfold evalCoeffPoly
  rw [Polynomial.hom_eval₂]
  congr 1
  exact RingHom.ext (apply_eval_params_vars φ c x)

omit [Fintype σ] [DecidableEq σ] in
theorem map_log_deriv_direction (φ : S →+* S') (c : γ → S) (t : Fin s → S) (ϑ : S) (z : γ ⊕ Fin s → S) (l : σ ⊕ Fin r) :
    φ (𝒮.logDeriv4 c t ϑ z l) = 𝒮.logDeriv4 (φ ∘ c) (φ ∘ t) (φ ϑ) (φ ∘ z) l := by
  simp only [ScaledEmbedding.logDeriv4, ScaledEmbedding.residueRatio, map_sub, map_div₀, map_mul, map_sum,
      apply_eval_coeff_poly, Function.comp_apply]

def implicitPartialDeriv (c : γ → S) (t : Fin s → S) (ϑ : S) (k : γ ⊕ Fin s) (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) : S :=
  evalCoeffPoly c t ϑ (f.sum fun n b => Polynomial.monomial n (pderiv k b)) - evalCoeffPoly c t ϑ (Polynomial.derivative f) *
    evalCoeffPoly c t ϑ (𝒮.W.sum fun n b => Polynomial.monomial n (pderiv k b)) / evalCoeffPoly c t ϑ (Polynomial.derivative 𝒮.W)

omit [Fintype σ] [DecidableEq σ] in
theorem directional_deriv_eq_sum_implicit_partials (c : γ → S) (t : Fin s → S) (ϑ : S) (z : γ ⊕ Fin s → S)
    (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    𝒮.residueRatio c t ϑ z f = ∑ k, z k * implicitPartialDeriv 𝒮 c t ϑ k f := by
  simp only [ScaledEmbedding.residueRatio, implicitPartialDeriv, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_div]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by ring

omit [Fintype σ] [DecidableEq σ] in
theorem log_deriv_direction_eq_sum_partials (c : γ → S) (t : Fin s → S) (ϑ : S) (z : γ ⊕ Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.logDeriv4 c t ϑ z l = ∑ k, z k * (implicitPartialDeriv 𝒮 c t ϑ k (𝒮.A l) / evalCoeffPoly c t ϑ (𝒮.A l) -
      implicitPartialDeriv 𝒮 c t ϑ k 𝒮.B / evalCoeffPoly c t ϑ 𝒮.B) := by
  simp only [ScaledEmbedding.logDeriv4, directional_deriv_eq_sum_implicit_partials, Finset.sum_div, mul_sub,
      Finset.sum_sub_distrib, mul_div_assoc]

omit [Fintype σ] [DecidableEq σ] in
theorem log_deriv_direction_sum_smul2 {β : Type} [Fintype β] (c : γ → S) (t : Fin s → S) (ϑ : S) (a : β → S)
    (w : β → γ ⊕ Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.logDeriv4 c t ϑ (∑ b, a b • w b) l = ∑ b, a b * 𝒮.logDeriv4 c t ϑ (w b) l := by
  simp only [log_deriv_direction_eq_sum_partials, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun k _ => by ring

theorem logDeriv_coord_eq_logDerivDirection (D : Derivation ℤ S S) (c : γ → S) (t : Fin s → S) (ϑ : S) (h : 𝒮.Regular2 c t ϑ)
    (l : σ ⊕ Fin r) :
    D (𝒮.coord2 c t ϑ l) / 𝒮.coord2 c t ϑ l = 𝒮.logDeriv4 c t ϑ (Sum.elim (D ∘ c) (D ∘ t)) l := by
  obtain ⟨hW, hW', hx⟩ := h
  have hB : evalCoeffPoly c t ϑ 𝒮.B ≠ 0 := fun h0 => hx l (by simp [ScaledEmbedding.coord2, h0])
  have hA : evalCoeffPoly c t ϑ (𝒮.A l) ≠ 0 := fun h0 => hx l (by simp [ScaledEmbedding.coord2, h0])
  have hxl := hx l
  have key : 𝒮.coord2 c t ϑ l * evalCoeffPoly c t ϑ 𝒮.B = evalCoeffPoly c t ϑ (𝒮.A l) := by
    simp [ScaledEmbedding.coord2, div_mul_cancel₀ _ hB]
  have hD := congrArg D key
  rw [D.leibniz, smul_eq_mul, smul_eq_mul] at hD
  simp only [ScaledEmbedding.logDeriv4, ← derivation_eval_eq_residue_ratio γ σ S s r 𝒮 D c t ϑ _ hW hW']
  field_simp
  rw [← hD, ← key]
  ring

end DerivationSpanning

theorem spanning_of_dual_derivations : DerivationSpanningAssembly := by
  intro dual _ γ σ Ω _ _ _ _ _ _ s r 𝒮 c t ϑ hreg hind
  classical
  set κ := IntermediateField.adjoin ℚ (Set.range c ∪ Set.range t ∪ {ϑ})
  have hc : ∀ k, c k ∈ κ := fun k => IntermediateField.subset_adjoin _ _ (Or.inl (Or.inl ⟨k, rfl⟩))
  have ht : ∀ j, t j ∈ κ := fun j => IntermediateField.subset_adjoin _ _ (Or.inl (Or.inr ⟨j, rfl⟩))
  have hThetaMem : ϑ ∈ κ := IntermediateField.subset_adjoin _ _ (Or.inr rfl)
  have hfg : κ.FG := IntermediateField.fg_adjoin_of_finite
    (((Set.finite_range c).union (Set.finite_range t)).union (Set.finite_singleton ϑ))
  let c' : γ → κ := fun k => ⟨c k, hc k⟩
  let t' : Fin s → κ := fun j => ⟨t j, ht j⟩
  let thetaInField : κ := ⟨ϑ, hThetaMem⟩
  let φ : κ →+* Ω := algebraMap κ Ω
  have hφc : φ ∘ c' = c := rfl
  have hφt : φ ∘ t' = t := rfl
  have hEvalMap4 : φ thetaInField = ϑ := rfl
  have hMapEvalCoeff : ∀ f, φ (evalCoeffPoly c' t' thetaInField f) = evalCoeffPoly c t ϑ f := fun f => by
    rw [DerivationSpanning.apply_eval_coeff_poly]; rfl
  have hMapCoord : ∀ l, φ (𝒮.coord2 c' t' thetaInField l) = 𝒮.coord2 c t ϑ l := fun l => by
    simp only [ScaledEmbedding.coord2, map_div₀, hMapEvalCoeff]
  obtain ⟨h1, h2, h3⟩ := hreg
  have hLiftedConditions : 𝒮.Regular2 c' t' thetaInField := by
    refine ⟨φ.injective ?_, fun h => h2 ?_, fun l h => h3 l ?_⟩
    · rw [hMapEvalCoeff, h1, map_zero]
    · rw [← hMapEvalCoeff, h, map_zero]
    · rw [← hMapCoord, h, map_zero]
  let x : σ → κ := fun i => 𝒮.coord2 c' t' thetaInField (.inl i)
  have hxAlgIndependent : AlgebraicIndependent ℚ x :=
    AlgebraicIndependent.of_comp κ.val (by convert hind using 1; funext i; exact hMapCoord (.inl i))
  have hAlgIndepBot : AlgebraicIndependent (⊥ : IntermediateField ℚ κ) x := hxAlgIndependent.extendScalars _
  obtain ⟨u, hu, hbasis⟩ := exists_isTranscendenceBasis_superset hAlgIndepBot.to_subtype_range
  obtain ⟨δ, -, hδ⟩ := dual κ ⊥ u Subtype.val hbasis
  have hxu : ∀ i, x i ∈ u := fun i => hu ⟨i, rfl⟩
  have hx0 : ∀ i, x i ≠ 0 := fun i h => hLiftedConditions.2.2 (.inl i) h
  let e := Fintype.equivFin σ
  let D : Fin (Fintype.card σ) → Derivation ℚ κ κ := fun b => x (e.symm b) • δ ⟨x (e.symm b), hxu _⟩
  have hD : ∀ b i, D b (x i) = if e.symm b = i then x i else 0 := by
    intro b i
    have := hδ ⟨x (e.symm b), hxu _⟩ ⟨x i, hxu i⟩
    simp only [D, Derivation.smul_apply, smul_eq_mul]
    rw [this]
    by_cases hb : e.symm b = i
    · subst hb; simp
    · have : (⟨x (e.symm b), hxu _⟩ : u) ≠ ⟨x i, hxu i⟩ := fun h => hb (hxAlgIndependent.injective (congrArg Subtype.val h))
      simp [this, hb]
  refine ⟨κ, hc, D, hfg, fun v => ⟨fun j => ∑ b, v (e.symm b) * φ (D b (t' j)), fun b => v (e.symm b),
    fun i => ?_⟩⟩
  have hw : Sum.elim (∑ b, v (e.symm b) • fun k => (D b ⟨c k, hc k⟩ : Ω))
      (fun j => ∑ b, v (e.symm b) * φ (D b (t' j))) =
      ∑ b, v (e.symm b) • (φ ∘ Sum.elim (D b ∘ c') (D b ∘ t')) := by
    funext k
    cases k <;> simp [Finset.sum_apply, φ, c']
  rw [hw, DerivationSpanning.log_deriv_direction_sum_smul2]
  have hDerivLeftCoord : ∀ b, 𝒮.logDeriv4 c t ϑ (φ ∘ Sum.elim (D b ∘ c') (D b ∘ t')) (.inl i) =
      if e.symm b = i then 1 else 0 := by
    intro b
    rw [← hφc, ← hφt, ← hEvalMap4, ← DerivationSpanning.map_log_deriv_direction]
    have h := DerivationSpanning.logDeriv_coord_eq_logDerivDirection 𝒮 ((D b).restrictScalars ℤ) c' t'
        thetaInField hLiftedConditions (.inl i)
    change (D b) (x i) / x i = 𝒮.logDeriv4 c' t' thetaInField (Sum.elim (D b ∘ c') (D b ∘ t')) (.inl i) at h
    rw [← h, hD]
    split_ifs <;> simp [hx0 i]
  simp only [hDerivLeftCoord, mul_ite, mul_one, mul_zero]
  rw [Fintype.sum_equiv e.symm _ (fun i' => if i' = i then v i' else 0) (fun b => by simp)]
  simp

end ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated
