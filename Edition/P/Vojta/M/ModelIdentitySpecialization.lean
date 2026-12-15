/- Reading edition
Proves that preservation of integer polynomial relations transfers the model identities by
transporting them through ring homomorphisms and reflecting them through injections.
-/

module

public import P.Vojta.D.DifferentialModelAssembly

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Derivations2
open MvPolynomial
open ArithmeticCore.UniformSelection.Core (ImportedModel)

variable {A R : Type} [CommRing A] [CommRing R]

private theorem map_eval_pair2 (g : A →+* R) {γ ι : Type} (c : γ → A) (x : ι → A) (f : MvPolynomial (γ ⊕ ι) ℤ) :
    g (evaluationHom2 c x f) = evaluationHom2 (g ∘ c) (g ∘ x) f := by
  unfold evaluationHom2
  rw [MvPolynomial.map_eval₂Hom, show g.comp (Int.castRingHom A) = Int.castRingHom R from RingHom.ext_int _ _]
  exact congrArg (fun y => eval₂Hom (Int.castRingHom R) y f) (funext fun i => by cases i <;> rfl)

private theorem map_eval_coeff_poly4 (g : A →+* R) {γ ι : Type} (c : γ → A) (x : ι → A) (Θ : A)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : g (evalCoeffPoly c x Θ a) = evalCoeffPoly (g ∘ c) (g ∘ x) (g Θ) a := by
  unfold evalCoeffPoly
  rw [Polynomial.hom_eval₂]
  congr 1
  exact RingHom.ext (map_eval_pair2 g c x)

private theorem arg_comp {γ Φ B : Type} {s : ℕ} (𝓜 : ImportedModel γ s Φ B) (g : A → R) (v : Φ → A) (β : B) :
    𝓜.arg (g ∘ v) β = g ∘ 𝓜.arg v β := by
  funext o
  cases o <;> rfl

private theorem map_model_identities {γ Φ B : Type} {s : ℕ} (𝓜 : ImportedModel γ s Φ B) (e : Φ) (g : A →+* R) {c : γ → A}
    {T : Fin s → A} {Θ : A} {v : Φ → A} (h : SatisfiesFrameIdentities 𝓜 e c T Θ v) :
    SatisfiesFrameIdentities 𝓜 e (g ∘ c) (g ∘ T) (g Θ) (g ∘ v) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
  refine ⟨?_, fun f => ?_, fun i => ?_, ?_, fun β hβ => ?_⟩
  · simpa [map_eval_coeff_poly4] using congrArg g h₁
  · simpa using congrArg g (h₂ f)
  · simpa using congrArg g (h₃ i)
  · simpa using congrArg g h₄
  · obtain ⟨k₁, k₂, k₃, k₄⟩ := h₅ β hβ
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [arg_comp, map_eval_pair2] using congrArg g k₁
    · simpa [arg_comp, map_eval_pair2] using congrArg g k₂
    · simpa [arg_comp, map_eval_pair2] using congrArg g k₃
    · simpa using congrArg g k₄

private theorem model_identities_of_injective_map {γ Φ B : Type} {s : ℕ} (𝓜 : ImportedModel γ s Φ B) (e : Φ) (g : A →+* R)
    (hg : Function.Injective g) {c : γ → A} {T : Fin s → A} {Θ : A} {v : Φ → A}
    (h : SatisfiesFrameIdentities 𝓜 e (g ∘ c) (g ∘ T) (g Θ) (g ∘ v)) : SatisfiesFrameIdentities 𝓜 e c T Θ v := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
  refine ⟨hg ?_, fun f => hg ?_, fun i => hg ?_, hg ?_, fun β hβ => ?_⟩
  · simpa [map_eval_coeff_poly4] using h₁
  · simpa using h₂ f
  · simpa using h₃ i
  · simpa [map_prod] using h₄
  · obtain ⟨k₁, k₂, k₃, k₄⟩ := h₅ β hβ
    refine ⟨hg ?_, hg ?_, hg ?_, hg ?_⟩
    · simpa [arg_comp, map_eval_pair2] using k₁
    · simpa [arg_comp, map_eval_pair2] using k₂
    · simpa [arg_comp, map_eval_pair2] using k₃
    · simpa using k₄

theorem model_identities_of_relations : FrameIdentitiesSpecialize := by
  intro K S γ Φ B _ _ s 𝓜 e c T ϑ v c' T' Θ v' hPreserved auxiliaryBlockCompatibility
  let φ : MvPolynomial ((γ ⊕ Fin s) ⊕ Option Φ) ℤ →+* K := (aeval (frameValues c T ϑ v)).toRingHom
  let ψ : MvPolynomial ((γ ⊕ Fin s) ⊕ Option Φ) ℤ →+* S := (aeval (frameValues c' T' Θ v')).toRingHom
  let φ' := RingHom.kerLift φ
  let ψ' := Ideal.Quotient.lift (RingHom.ker φ) ψ fun p hp => hPreserved p hp
  let q := Ideal.Quotient.mk (RingHom.ker φ)
  let cutBoxAtSix : γ → _ := fun g => q (X (.inl (.inl g)))
  let heightsStatementFromUniform : Fin s → _ := fun i => q (X (.inl (.inr i)))
  let baseVar := q (X (.inr none))
  let varMap : Φ → _ := fun f => q (X (.inr (some f)))
  have hPhiComp : ∀ p, φ' (q p) = φ p := fun p => RingHom.kerLift_mk φ p
  have hPsiLift2 : ∀ p, ψ' (q p) = ψ p := fun p => Ideal.Quotient.lift_mk _ _ _
  have hQ : SatisfiesFrameIdentities 𝓜 e cutBoxAtSix heightsStatementFromUniform baseVar varMap := by
    refine model_identities_of_injective_map 𝓜 e φ' (RingHom.kerLift_injective φ) ?_
    have hc : φ' ∘ cutBoxAtSix = c := funext fun g => by
      show φ' (q (X (.inl (.inl g)))) = c g
      rw [hPhiComp]
      exact aeval_X _ _
    have hT : φ' ∘ heightsStatementFromUniform = T := funext fun i => by
      show φ' (q (X (.inl (.inr i)))) = T i
      rw [hPhiComp]
      exact aeval_X _ _
    have hΘ : φ' baseVar = ϑ := by
      show φ' (q (X (.inr none))) = ϑ
      rw [hPhiComp]
      exact aeval_X _ _
    have hWitness : φ' ∘ varMap = v := funext fun f => by
      show φ' (q (X (.inr (some f)))) = v f
      rw [hPhiComp]
      exact aeval_X _ _
    rw [hc, hT, hΘ, hWitness]
    exact auxiliaryBlockCompatibility
  have hc : ψ' ∘ cutBoxAtSix = c' := funext fun g => by
    show ψ' (q (X (.inl (.inl g)))) = c' g
    rw [hPsiLift2]
    exact aeval_X _ _
  have hT : ψ' ∘ heightsStatementFromUniform = T' := funext fun i => by
    show ψ' (q (X (.inl (.inr i)))) = T' i
    rw [hPsiLift2]
    exact aeval_X _ _
  have hΘ : ψ' baseVar = Θ := by
    show ψ' (q (X (.inr none))) = Θ
    rw [hPsiLift2]
    exact aeval_X _ _
  have hWitness : ψ' ∘ varMap = v' := funext fun f => by
    show ψ' (q (X (.inr (some f)))) = v' f
    rw [hPsiLift2]
    exact aeval_X _ _
  have := map_model_identities 𝓜 e ψ' hQ
  rwa [hc, hT, hΘ, hWitness] at this

end ArithmeticCore.V.Derivations2
