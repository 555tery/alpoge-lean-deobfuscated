/- Reading edition
Extends bounded vanishing transfer to named quotient symbols with invertible denominators
and combines the resulting equation, tangent and ratio transfers.
-/

module
public import P.Arithmetic.E.EvaluationTupleTransferAssembly

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.PrimeDefects.TransferCertificate
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.FourPointHypotheses ArithmeticCore.One
open Fintype (card)

namespace ModelTransferReduction

private theorem eval_params_vars_eq_aeval4 {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : evaluationHom2 c x P = aeval (Sum.elim c x) P := by
  rw [aeval_def]
  rfl

private def includeQuotientVariables {κ γ' ι Ψ : Type} : κ ⊕ (ι ⊕ Ψ) → ((κ ⊕ γ') ⊕ ι) ⊕ Ψ :=
  Sum.elim (fun k => .inl (.inl (.inl k))) (Sum.elim (fun l => .inl (.inr l)) .inr)

private theorem vanishing_transfer_with_quotient_symbols (hB : PolynomialBoundProperties) (hIQ : BoundedVanishingExtension) {κ γ' ι Ψ Φ S : Type} [Fintype Ψ]
    [CommRing S] (F e : ℕ) (coeffs19 : κ → ℚ) (c' : γ' → ℚ) (x : ι → ℚ) (cS : κ ⊕ γ' → S) (q : Φ → ℚ) (v : Φ → S)
    (co : ι → Φ) (sym : Ψ → Φ) (num den : Ψ → MvPolynomial ((κ ⊕ γ') ⊕ ι) ℤ) (hCompCoEq : q ∘ co = x)
    (hsym : ∀ f, Bounded2 e (num f) ∧ Bounded2 e (den f) ∧ evaluationHom2 (Sum.elim coeffs19 c') x (den f) ≠ 0 ∧
      evaluationHom2 (Sum.elim coeffs19 c') x (den f) * q (sym f) = evaluationHom2 (Sum.elim coeffs19 c') x (num f))
    (hunit : ∀ f, IsUnit (evaluationHom2 cS (v ∘ co) (den f)) ∧
      v (sym f) * evaluationHom2 cS (v ∘ co) (den f) = evaluationHom2 cS (v ∘ co) (num f))
    (hVanishing19 : ∀ h, Bounded2 (2 * (F + 1) * (card Ψ * e + 1)) h → evaluationHom2 (Sum.elim coeffs19 c') x h = 0 →
      evaluationHom2 cS (v ∘ co) h = 0) :
    BoundedVanishingTransfer F (Sum.elim coeffs19 (q ∘ Sum.elim co sym)) (Sum.elim (cS ∘ Sum.inl) (v ∘ Sum.elim co sym)) := by
  have key := hIQ hB F e ((κ ⊕ γ') ⊕ ι) Ψ ℚ S (Sum.elim (Sum.elim coeffs19 c') x) (Sum.elim cS (v ∘ co)) num den
    (q ∘ sym) (v ∘ sym) (fun f => ⟨(hsym f).1, (hsym f).2.1⟩)
    (fun f => by
      rw [← eval_params_vars_eq_aeval4, ← eval_params_vars_eq_aeval4]
      exact ⟨(hsym f).2.2.1, (hsym f).2.2.2⟩)
    (fun f => by
      rw [← eval_params_vars_eq_aeval4, ← eval_params_vars_eq_aeval4, mul_comm]
      exact hunit f)
    (fun h hb h0 => by
      rw [← eval_params_vars_eq_aeval4] at h0 ⊢
      exact hVanishing19 h hb h0)
  have hy : Sum.elim (Sum.elim (Sum.elim coeffs19 c') x) (q ∘ sym) ∘ includeQuotientVariables = Sum.elim coeffs19 (q ∘ Sum.elim co sym) := by
    funext u
    rcases u with k | l | f
    · rfl
    · exact (congrFun hCompCoEq l).symm
    · rfl
  have hw : Sum.elim (Sum.elim cS (v ∘ co)) (v ∘ sym) ∘ includeQuotientVariables =
      Sum.elim (cS ∘ Sum.inl) (v ∘ Sum.elim co sym) := by
    funext u
    rcases u with k | l | f <;> rfl
  intro h hb h0
  have hb' : Bounded2 F (rename (includeQuotientVariables (γ' := γ')) h) :=
    (hB (κ ⊕ (ι ⊕ Ψ)) (((κ ⊕ γ') ⊕ ι) ⊕ Ψ) F F h 0).2.2.2.2.2.2.2.2.2.1 hb _
  have := key _ hb' (by rw [aeval_rename, hy]; exact h0)
  rwa [aeval_rename, hw] at this

private theorem eval_named_point_eq_coord (hB : PolynomialBoundProperties) {σ Φ ψ Ψ S : Type} [Fintype σ] [DecidableEq σ] [CommRing S]
    {s r r' δ g W D l' : ℕ} {𝓛 : RationalPolynomialData σ r} {𝒩 : EncodesPermutation σ s 𝓛.s r r' Φ ψ} {x : σ ⊕ Fin r → ℚ}
    {V : Matrix σ (σ ⊕ Fin r) ℚ} {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ} {ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ}
    {q : Φ → ℚ} {co : σ ⊕ Fin r → Φ} {sym : Ψ → Φ} {c : 𝓛.γ → S} {v : Φ → S}
    (hNameCompatibility : CoordinateTransferData 𝓛 𝒩 δ g W D l' x V A ν q (Sum.elim co sym)) (hCompCoEq : q ∘ co = x)
    (hVanishing19 : BoundedVanishingTransfer (transferPolynomialSizeBound (card σ + r) g W D l') (Sum.elim 𝓛.c (q ∘ Sum.elim co sym))
      (Sum.elim c (v ∘ Sum.elim co sym))) (l : σ ⊕ Fin r) : (𝒩.name.x l).elim 0 v = v (co l) := by
  let F := transferPolynomialSizeBound (card σ + r) g W D l'
  have hF : 2 ≤ F := by simp only [F, transferPolynomialSizeBound]; omega
  have mono : ∀ (P : MvPolynomial (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) ℤ) (a b : ℕ), a ≤ b → Bounded2 a P → Bounded2 b P :=
    fun P a b => (hB _ Empty a b P 0).1
  have hX : ∀ i : 𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ), Bounded2 1 (X i : MvPolynomial _ ℤ) := (hB _ Empty 0 0 0 0).2.2.1
  have hx : (𝒩.name.x l).elim 0 q = x l := congrFun (congrArg GaussianRayData.x hNameCompatibility.names) l
  have hQCoEqX : q (co l) = x l := congrFun hCompCoEq l
  cases hn : 𝒩.name.x l with
  | none =>
    rw [hn] at hx
    have h0 : aeval (Sum.elim 𝓛.c (q ∘ Sum.elim co sym)) (X (.inr (.inl l)) : MvPolynomial (𝓛.γ ⊕ _) ℤ) = 0 := by
      rw [aeval_X]
      exact hQCoEqX.trans hx.symm
    have := hVanishing19 _ (mono _ 1 F (by omega) (hX _)) h0
    rw [aeval_X] at this
    exact this.symm
  | some φ =>
    rw [hn] at hx
    obtain ⟨p, hp⟩ := hNameCompatibility.named (.inl l) φ hn
    subst hp
    let P : MvPolynomial (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) ℤ := X (.inr p) - X (.inr (.inl l))
    have hb : Bounded2 F P := by
      let Y : MvPolynomial (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) ℤ := X (.inr (.inl l))
      let Z : MvPolynomial (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) ℤ := X (.inr p)
      have hneg : Bounded2 1 (-Y) := (hB (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) Empty 1 1 Y 0).2.2.2.2.1 (hX _)
      have hZSubYBound : Bounded2 2 (Z + -Y) :=
        (hB (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) Empty 1 1 Z (-Y)).2.2.2.2.2.1 (hX _) hneg
      have hP : P = Z + -Y := sub_eq_add_neg _ _
      rw [hP]
      exact mono _ 2 F hF hZSubYBound
    have h0 : aeval (Sum.elim 𝓛.c (q ∘ Sum.elim co sym)) P = 0 := by
      simp only [P, map_sub, aeval_X]
      exact sub_eq_zero.mpr (hx.trans hQCoEqX.symm)
    have := hVanishing19 P hb h0
    simp only [P, map_sub, aeval_X] at this
    exact sub_eq_zero.mp this

end ModelTransferReduction

open ModelTransferReduction in
theorem quotient_symbol_transfer : ModelTransferReduction := by
  intro hB hIQ hE hC hAux hN σ γ' γ Φ ψ Ψ _ _ _ s r r' δ g e W D l' 𝓛 𝒩 𝓜 I c' embedIndex x V A ν q num den co sym hM
    hCompCoEq hNameCompatibility hsym S _ c T Θ v hI hP hT hunit hVanishing19
  have hMain := vanishing_transfer_with_quotient_symbols hB hIQ (transferPolynomialSizeBound (card σ + r) g W D l') e 𝓛.c c' x (c ∘ embedIndex) q v co sym num den
    hCompCoEq hsym hunit hVanishing19
  have hu : ∀ φ, IsUnit (v φ) := fun φ =>
    IsUnit.of_mul_eq_one _ ((hM S c T Θ v hI hP.1 hP.2.1 hP.2.2).2.1 φ)
  have hT' : ∀ i, (𝒩.name.map fun o => o.elim 0 v).x (.inl (𝓛.e i)) = T i := fun i =>
    (eval_named_point_eq_coord hB hNameCompatibility hCompCoEq hMain (.inl (𝓛.e i))).trans (hT i)
  exact ⟨hE hB σ Φ ψ _ S s r r' δ g W D l' 𝓛 𝒩 x V A ν q _ (c ∘ embedIndex ∘ Sum.inl) T v hNameCompatibility hMain hu hT',
    hC hB σ Φ ψ _ S s r r' δ g W D l' 𝓛 𝒩 x V A ν q _ (c ∘ embedIndex ∘ Sum.inl) v hNameCompatibility hMain hu,
    hAux hB hN σ Φ ψ _ S s r r' δ g W D l' 𝓛 𝒩 x V A ν q _ (c ∘ embedIndex ∘ Sum.inl) v hNameCompatibility hMain hu⟩

end ArithmeticCore.ExtendedVars.PrimeDefects.TransferCertificate
