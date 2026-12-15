/- Reading edition
Combines vanishing transfer for quotient symbols with specialized equation, normalized
tangent and box ratio transfers to establish the required specialization conditions.
-/

import P.Arithmetic.N.NamedPointAndTransferSpecifications

noncomputable section
namespace ArithmeticCore.UniformExplicitBoundsForm.ImportedModel
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.FourPointHypotheses ArithmeticCore.One
open Fintype (card)
open ArithmeticCore.ExtendedVars.PrimeDefects.TransferCertificate
variable {F : Type} [Field F]

namespace ModelTransferReduction

private theorem evalParamsVars_eq_aeval6 {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : evaluationHom2 c x P = aeval (Sum.elim c x) P := by
  rw [aeval_def]
  rfl

private def reassocSumEmbed {κ γ' ι Ψ : Type} : κ ⊕ (ι ⊕ Ψ) → ((κ ⊕ γ') ⊕ ι) ⊕ Ψ :=
  Sum.elim (fun k => .inl (.inl (.inl k))) (Sum.elim (fun l => .inl (.inr l)) .inr)

private theorem boundedAgreement_of_vanishing_transfer (hB : PolynomialBoundProperties) (hIQ : BoundedVanishingExtension) {κ γ' ι Ψ Φ S : Type} [Fintype Ψ]
    [CommRing S] (m e : ℕ) (encode3 : κ → F) (c' : γ' → F) (x : ι → F) (cS : κ ⊕ γ' → S) (q : Φ → F) (v : Φ → S)
    (co : ι → Φ) (sym : Ψ → Φ) (num den : Ψ → MvPolynomial ((κ ⊕ γ') ⊕ ι) ℤ) (hCompEq17 : q ∘ co = x)
    (hsym : ∀ f, Bounded2 e (num f) ∧ Bounded2 e (den f) ∧ evaluationHom2 (Sum.elim encode3 c') x (den f) ≠ 0 ∧
      evaluationHom2 (Sum.elim encode3 c') x (den f) * q (sym f) = evaluationHom2 (Sum.elim encode3 c') x (num f))
    (hunit : ∀ f, IsUnit (evaluationHom2 cS (v ∘ co) (den f)) ∧
      v (sym f) * evaluationHom2 cS (v ∘ co) (den f) = evaluationHom2 cS (v ∘ co) (num f))
    (hRelVanish : ∀ h, Bounded2 (2 * (m + 1) * (card Ψ * e + 1)) h → evaluationHom2 (Sum.elim encode3 c') x h = 0 →
      evaluationHom2 cS (v ∘ co) h = 0) :
    BoundedVanishingTransfer m (Sum.elim encode3 (q ∘ Sum.elim co sym)) (Sum.elim (cS ∘ Sum.inl) (v ∘ Sum.elim co sym)) := by
  have key := hIQ hB m e ((κ ⊕ γ') ⊕ ι) Ψ F S (Sum.elim (Sum.elim encode3 c') x) (Sum.elim cS (v ∘ co)) num den
    (q ∘ sym) (v ∘ sym) (fun f => ⟨(hsym f).1, (hsym f).2.1⟩)
    (fun f => by
      rw [← evalParamsVars_eq_aeval6, ← evalParamsVars_eq_aeval6]
      exact ⟨(hsym f).2.2.1, (hsym f).2.2.2⟩)
    (fun f => by
      rw [← evalParamsVars_eq_aeval6, ← evalParamsVars_eq_aeval6, mul_comm]
      exact hunit f)
    (fun h hb h0 => by
      rw [← evalParamsVars_eq_aeval6] at h0 ⊢
      exact hRelVanish h hb h0)
  have hy : Sum.elim (Sum.elim (Sum.elim encode3 c') x) (q ∘ sym) ∘ reassocSumEmbed = Sum.elim encode3 (q ∘ Sum.elim co sym) := by
    funext u
    rcases u with k | l | f
    · rfl
    · exact (congrFun hCompEq17 l).symm
    · rfl
  have hw : Sum.elim (Sum.elim cS (v ∘ co)) (v ∘ sym) ∘ reassocSumEmbed =
      Sum.elim (cS ∘ Sum.inl) (v ∘ Sum.elim co sym) := by
    funext u
    rcases u with k | l | f <;> rfl
  intro h hb h0
  have hb' : Bounded2 m (rename (reassocSumEmbed (γ' := γ')) h) :=
    (hB (κ ⊕ (ι ⊕ Ψ)) (((κ ⊕ γ') ⊕ ι) ⊕ Ψ) m m h 0).2.2.2.2.2.2.2.2.2.1 hb _
  have := key _ hb' (by rw [aeval_rename, hy]; exact h0)
  rwa [aeval_rename, hw] at this

private theorem nameCoord_elim_eq (hB : PolynomialBoundProperties) {σ Φ ψ Ψ S : Type} [Fintype σ] [DecidableEq σ] [CommRing S]
    {s r r' δ g W D l' : ℕ} {𝓛 : RationalPolynomialData σ r} {c₀ : 𝓛.γ → F} {𝒩 : EncodesPermutation σ s 𝓛.s r r' Φ ψ} {x : σ ⊕ Fin r → F}
    {V : Matrix σ (σ ⊕ Fin r) F} {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F} {ν : Matrix (Fin r') (σ ⊕ Fin r) F}
    {q : Φ → F} {co : σ ⊕ Fin r → Φ} {sym : Ψ → Φ} {c : 𝓛.γ → S} {v : Φ → S}
    (hConstantCase2 : CoordinateTransferData 𝓛 c₀ 𝒩 δ g W D l' x V A ν q (Sum.elim co sym)) (hCompEq17 : q ∘ co = x)
    (hRelVanish : BoundedVanishingTransfer (transferPolynomialSizeBound (card σ + r) g W D l') (Sum.elim c₀ (q ∘ Sum.elim co sym))
      (Sum.elim c (v ∘ Sum.elim co sym))) (l : σ ⊕ Fin r) : (𝒩.name.x l).elim 0 v = v (co l) := by
  let m := transferPolynomialSizeBound (card σ + r) g W D l'
  have hF : 2 ≤ m := by simp only [m, transferPolynomialSizeBound]; omega
  have mono : ∀ (P : MvPolynomial (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) ℤ) (a b : ℕ), a ≤ b → Bounded2 a P → Bounded2 b P :=
    fun P a b => (hB _ Empty a b P 0).1
  have hX : ∀ i : 𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ), Bounded2 1 (X i : MvPolynomial _ ℤ) := (hB _ Empty 0 0 0 0).2.2.1
  have hx : (𝒩.name.x l).elim 0 q = x l := congrFun (congrArg GaussianRayData.x hConstantCase2.names) l
  have hQCoEqX : q (co l) = x l := congrFun hCompEq17 l
  cases hn : 𝒩.name.x l with
  | none =>
    rw [hn] at hx
    have h0 : aeval (Sum.elim c₀ (q ∘ Sum.elim co sym)) (X (.inr (.inl l)) : MvPolynomial (𝓛.γ ⊕ _) ℤ) = 0 := by
      rw [aeval_X]
      exact hQCoEqX.trans hx.symm
    have := hRelVanish _ (mono _ 1 m (by omega) (hX _)) h0
    rw [aeval_X] at this
    exact this.symm
  | some φ =>
    rw [hn] at hx
    obtain ⟨p, hp⟩ := hConstantCase2.named (.inl l) φ hn
    subst hp
    let P : MvPolynomial (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) ℤ := X (.inr p) - X (.inr (.inl l))
    have hb : Bounded2 m P := by
      let Y : MvPolynomial (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) ℤ := X (.inr (.inl l))
      let Z : MvPolynomial (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) ℤ := X (.inr p)
      have hneg : Bounded2 1 (-Y) := (hB (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) Empty 1 1 Y 0).2.2.2.2.1 (hX _)
      have hZSubYBound : Bounded2 2 (Z + -Y) :=
        (hB (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) Empty 1 1 Z (-Y)).2.2.2.2.2.1 (hX _) hneg
      have hP : P = Z + -Y := sub_eq_add_neg _ _
      rw [hP]
      exact mono _ 2 m hF hZSubYBound
    have h0 : aeval (Sum.elim c₀ (q ∘ Sum.elim co sym)) P = 0 := by
      simp only [P, map_sub, aeval_X]
      exact sub_eq_zero.mpr (hx.trans hQCoEqX.symm)
    have := hRelVanish P hb h0
    simp only [P, map_sub, aeval_X] at this
    exact sub_eq_zero.mp this

end ModelTransferReduction

open ModelTransferReduction in
theorem model_transfer_of_quotient_vanishing : ModelTransferReduction := by
  intro hB hIQ hE hC hAuxEstimate hN σ γ' γ Φ ψ Ψ _ _ _ s r r' δ g e W D l' 𝓛 F _ c₀
    𝒩 𝓜 I c' varEmbed x V A ν q num den co sym hM
    hCompEq17 hConstantCase2 hsym S _ c T Θ v hI hP hT hunit hRelVanish
  have hComparison := boundedAgreement_of_vanishing_transfer hB hIQ (transferPolynomialSizeBound (card σ + r) g W D l') e c₀ c' x (c ∘ varEmbed) q v co sym num den
    hCompEq17 hsym hunit hRelVanish
  have hu : ∀ φ, IsUnit (v φ) := fun φ =>
    IsUnit.of_mul_eq_one _ ((hM S c T Θ v hI hP.1 hP.2.1 hP.2.2).2.1 φ)
  have hT' : ∀ i, (𝒩.name.map fun o => o.elim 0 v).x (.inl (𝓛.e i)) = T i := fun i =>
    (nameCoord_elim_eq hB hConstantCase2 hCompEq17 hComparison (.inl (𝓛.e i))).trans (hT i)
  exact ⟨hE hB σ Φ ψ _ S s r r' δ g W D l' 𝓛 𝒩 x V A ν q _ (c ∘ varEmbed ∘ Sum.inl) T v hConstantCase2 hComparison hu hT',
    hC hB σ Φ ψ _ S s r r' δ g W D l' 𝓛 𝒩 x V A ν q _ (c ∘ varEmbed ∘ Sum.inl) v hConstantCase2 hComparison hu,
    hAuxEstimate hB hN σ Φ ψ _ S s r r' δ g W D l' 𝓛 𝒩 x V A ν q _ (c ∘ varEmbed ∘ Sum.inl) v hConstantCase2 hComparison hu⟩

end ArithmeticCore.UniformExplicitBoundsForm.ImportedModel
