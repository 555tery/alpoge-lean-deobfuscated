/- Reading edition
Defines analytic, rational and integral models of theta frame data as weighted-homogeneous
prime ideals with integrality conditions, and chains two reduction statements to obtain
integral models from analytic data.
-/

module
public import P.AbelianHeights.T.ThetaFramesAndRelativeHeights
public import P.AbelianHeights.W.WeightedNormalizationStatements

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.Growth4

open MvPolynomial

variable {g M : ℕ} {ε : Type}

def siegelRelationIdeal {σ : Type} (F : σ → Matrix (Fin g) (Fin g) ℂ → ℂ) :
    Ideal (MvPolynomial σ ℚ) :=
  RingHom.ker (aeval (R := ℚ) fun s (τ : {τ : Matrix (Fin g) (Fin g) ℂ // sourceSiegel τ}) => F s τ.1)

def extendedThetaFunctions (M : ℕ) (E : ε → Matrix (Fin g) (Fin g) ℂ → ℂ) :
    ThetaCharacteristic g M ⊕ (Frame g M ⊕ ε) → Matrix (Fin g) (Fin g) ℂ → ℂ :=
  Sum.elim (fun c τ => thetaConstant M τ c) (Sum.elim (fun f τ => thetaFrameDeterminant M τ f) E)

def extendedVariableWeight (g M : ℕ) (extraWeight2 : ε → ℕ) : ThetaCharacteristic g M ⊕ (Frame g M ⊕ ε) → ℕ :=
  Sum.elim (fun _ => 1) (Sum.elim (fun _ => thetaFrameExponent g) extraWeight2)

abbrev extendedThetaRelationIdeal (M : ℕ) (E : ε → Matrix (Fin g) (Fin g) ℂ → ℂ) :
    Ideal (MvPolynomial (ThetaCharacteristic g M ⊕ (Frame g M ⊕ ε)) ℚ) :=
  siegelRelationIdeal (extendedThetaFunctions M E)

abbrev ExtendedThetaRing (M : ℕ) (E : ε → Matrix (Fin g) (Fin g) ℂ → ℂ) : Type :=
  MvPolynomial (ThetaCharacteristic g M ⊕ (Frame g M ⊕ ε)) ℚ ⧸ extendedThetaRelationIdeal M E

def IsGradedIntegralThetaExtension (g M : ℕ) (E : ε → Matrix (Fin g) (Fin g) ℂ → ℂ) (extraWeight2 : ε → ℕ) : Prop :=
  ∃ _ : (extendedThetaRelationIdeal M E).IsPrime,
    (∀ P ∈ extendedThetaRelationIdeal M E, ∀ m,
      weightedHomogeneousComponent (extendedVariableWeight g M extraWeight2) m P ∈ extendedThetaRelationIdeal M E) ∧
    (∀ y, ∃ q : Polynomial (MvPolynomial (ThetaCharacteristic g M) ℚ), q.Monic ∧
      q.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y)) ∈ extendedThetaRelationIdeal M E) ∧
    (∀ s, ContinuousOn (extendedThetaFunctions M E s) {τ | sourceSiegel τ}) ∧
    (∀ Q ∉ extendedThetaRelationIdeal M E, ∀ τ, sourceSiegel τ →
      τ ∈ closure {τ' | sourceSiegel τ' ∧ aeval (fun s => extendedThetaFunctions M E s τ') Q ≠ 0}) ∧
    ∀ P Q : MvPolynomial (ThetaCharacteristic g M ⊕ (Frame g M ⊕ ε)) ℚ,
      Q ∉ extendedThetaRelationIdeal M E →
      IsIntegral (ExtendedThetaRing M E)
        (algebraMap (ExtendedThetaRing M E) (FractionRing (ExtendedThetaRing M E))
            (Ideal.Quotient.mk _ P) /
          algebraMap (ExtendedThetaRing M E) (FractionRing (ExtendedThetaRing M E))
            (Ideal.Quotient.mk _ Q)) →
      ∃ v : Matrix (Fin g) (Fin g) ℂ → ℂ, ContinuousOn v {τ | sourceSiegel τ} ∧ ∀ τ, sourceSiegel τ →
        aeval (fun s => extendedThetaFunctions M E s τ) Q * v τ =
          aeval (fun s => extendedThetaFunctions M E s τ) P

def IntegralFrameModel (g M : ℕ) : Prop :=
  ∃ (η : Type) (_ : Fintype η) (_ : DecidableEq η) (wt : η → ℕ)
    (I : Ideal (MvPolynomial (ThetaCharacteristic g M ⊕ η) ℤ))
    (W : Frame g M → MvPolynomial (ThetaCharacteristic g M ⊕ η) ℤ)
    (value : η → Matrix (Fin g) (Fin g) ℂ → ℂ) (c : ℂ), c ≠ 0 ∧ I.IsPrime ∧
    (∀ G ∈ I, ∀ m, weightedHomogeneousComponent (Sum.elim (fun _ => 1) wt) m G ∈ I) ∧
    (∀ y, ∃ q : Polynomial (MvPolynomial (ThetaCharacteristic g M) ℤ), q.Monic ∧
      q.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y)) ∈ I) ∧
    (∀ f, (W f).IsWeightedHomogeneous (Sum.elim (fun _ => 1) wt) (thetaFrameExponent g)) ∧
    (∀ G, G ∈ I ↔ ∀ τ, sourceSiegel τ →
      aeval (Sum.elim (fun a => thetaConstant M τ a) fun y => value y τ) G = 0) ∧
    (∀ τ, sourceSiegel τ → ∀ f,
      aeval (Sum.elim (fun a => thetaConstant M τ a) fun y => value y τ) (W f) =
        c * thetaFrameDeterminant M τ f) ∧
    IsIntegrallyClosed
      (MvPolynomial (ThetaCharacteristic g M ⊕ η) ℚ ⧸ Ideal.map (map (Int.castRingHom ℚ)) I)

def RationalFrameModel (g M : ℕ) : Prop :=
  ∃ (η : Type) (_ : Fintype η) (_ : DecidableEq η) (wt : η → ℕ)
    (J : Ideal (MvPolynomial (ThetaCharacteristic g M ⊕ η) ℚ)) (frameVar : Frame g M → η)
    (value : η → Matrix (Fin g) (Fin g) ℂ → ℂ), J.IsPrime ∧
    (∀ G ∈ J, ∀ m, weightedHomogeneousComponent (Sum.elim (fun _ => 1) wt) m G ∈ J) ∧
    (∀ y, ∃ q : Polynomial (MvPolynomial (ThetaCharacteristic g M) ℚ), q.Monic ∧
      q.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y)) ∈ J) ∧
    (∀ f, wt (frameVar f) = thetaFrameExponent g) ∧
    (∀ G, G ∈ J ↔ ∀ τ, sourceSiegel τ →
      aeval (Sum.elim (fun a => thetaConstant M τ a) fun y => value y τ) G = 0) ∧
    (∀ τ, sourceSiegel τ → ∀ f, value (frameVar f) τ = thetaFrameDeterminant M τ f) ∧
    IsIntegrallyClosed (MvPolynomial (ThetaCharacteristic g M ⊕ η) ℚ ⧸ J)

def RationalModelOfAnalyticData : Prop :=
  WeightedNormalizationPresentation → ∀ (g M : ℕ) (ε : Type) [Finite ε]
    (E : ε → Matrix (Fin g) (Fin g) ℂ → ℂ) (extraWeight2 : ε → ℕ), IsGradedIntegralThetaExtension g M E extraWeight2 →
    RationalFrameModel g M

def IntegralModelOfRational : Prop :=
  ∀ g M : ℕ, RationalFrameModel g M → IntegralFrameModel g M

theorem integralFrameModel_of_analytic (h₁ : RationalModelOfAnalyticData) (h₂ : IntegralModelOfRational)
    (hN : WeightedNormalizationPresentation) (g M : ℕ) (ε : Type) [Finite ε]
    (E : ε → Matrix (Fin g) (Fin g) ℂ → ℂ) (extraWeight2 : ε → ℕ) (hA : IsGradedIntegralThetaExtension g M E extraWeight2) :
    IntegralFrameModel g M :=
  h₂ g M (h₁ hN g M ε E extraWeight2 hA)

end ArithmeticCore.AbelianHeights2.Growth4
