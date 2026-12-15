/- Reading edition
Defines elimination trees of small polynomial relations, frame values, indexed slot values
and their quotient smallness, and states the propositions linking smallness, model
construction and good specialization in the overall argument.
-/

module
public import P.Arithmetic.A.AlgebraicModelAndDescentReductions

@[expose] public section

noncomputable section
namespace ArithmeticCore.UniformSelection.PolyNorms
open ArithmeticCore.UniformSelection.Core MvPolynomial IntermediateField

def IsFunctionalGraph {K S : Type} [CommRing K] [CommRing S] (Γ : Subring (K × S)) : Prop := ∀ c, ((0 : K), c) ∈ Γ → c = 0

abbrev ThetaField {s : ℕ} (Θ : IntegralFunctionRing s) : IntermediateFunctionField s := (RationalFunctionField4 s)⟮(Θ : FunctionFieldAlgebraicClosure s)⟯
open Classical in
def nonzeroOrOne {K : Type} [Field K] (a : K) : K := if a = 0 then 1 else a
section
variable {s : ℕ} {K : IntermediateFunctionField s}
def extendedCellEval {CellAssignment : Type} (v : CellAssignment → K) (β : Fin s → Option CellAssignment) (j : Fin s) : Option (Fin s) → K := fun o => o.elim (coordinateVariable2 K j) (cellEvaluation v β)
structure EliminationTree {CellAssignment : Type} [DecidableEq CellAssignment] (𝒟 : CoordinateDerivations K) (v : CellAssignment → K) (X b : ℕ) (S : Finset (Fin s → Option CellAssignment)) where
  root : S
  par : S → S
  pos : S → Fin s
  P : S → MvPolynomial (Option (Fin s)) ℤ
  eval_specialized_root_eq_zero : root.1 = fun _ => none
  det_ne_zero2 : ∀ β : S, 𝒟.det (cellEvaluation v β) ≠ 0 ∧ Small2 X b (P β)
  edge : ∀ β ≠ root, β.1 (pos β) ≠ none ∧ (par β).1 = Function.update β.1 (pos β) none ∧ aeval (extendedCellEval v β (pos β)) (P β) = 0 ∧
    aeval (extendedCellEval v β (pos β)) (pderiv none (P β)) ≠ 0 ∧ aeval (extendedCellEval v β (pos β)) (pderiv (some (pos β)) (P β)) ≠ 0 ∧
    𝒟.det (cellEvaluation v (par β)) * aeval (extendedCellEval v β (pos β)) (pderiv none (P β)) =
      -(aeval (extendedCellEval v β (pos β)) (pderiv (some (pos β)) (P β)) * 𝒟.det (cellEvaluation v β))
  full : ∀ H : Fin s → CellAssignment, 𝒟.det (fun a => v (H a)) ≠ 0 → ∃ π : Equiv.Perm (Fin s), (fun a => some (H (π a))) ∈ S
variable {d : ℕ} {S : Finset (Frame d s)}
def frameValue (ζ : K) (x : Fin d → K) (b : OrbitIndex d) : K := nonzeroOrOne (b.val ζ x)
def frameCoordinateIndex (β : S) (i : Fin s) : FrameLabel d s S := (false, (β.1 i).elim (.inl i) fun b => .inr (.inl b))
def conjIndex (i : Fin d) : FrameLabel d s S := (false, .inr (.inr (.inr (.inl (i, false)))))
def rootOfUnityIndex : FrameLabel d s S := (false, .inr (.inr (.inr (.inr (.inr (.inl ()))))))
def treeAuxIndex (β : S) (k : Fin 3) : FrameLabel d s S := (false, .inr (.inr (.inr (.inr (.inr (.inr (β, k)))))))
def EliminationTree.frameLabelValue {𝒟 : CoordinateDerivations K} {ζ : K} {x : Fin d → K} {X b : ℕ} (𝒯 : EliminationTree 𝒟 (frameValue ζ x) X b S) (φ : FrameLabel d s S) : K :=
  let a : K := φ.2.elim (coordinateVariable2 K) <| Sum.elim (frameValue ζ x) <| Sum.elim (fun c => nonzeroOrOne (c.base_proof ζ x)) <|
    Sum.elim (fun p => if p.2 then 1 - x p.1 else x p.1) <| Sum.elim (fun p => nonzeroOrOne (𝒟.D p.2 (x p.1))) <| Sum.elim (fun _ => ζ) fun p =>
      ![nonzeroOrOne (aeval (extendedCellEval (frameValue ζ x) p.1 (𝒯.pos p.1)) (pderiv none (𝒯.P p.1)))⁻¹,
        nonzeroOrOne (aeval (extendedCellEval (frameValue ζ x) p.1 (𝒯.pos p.1)) (pderiv (some (𝒯.pos p.1)) (𝒯.P p.1)))⁻¹,
        (∏ i, cellEvaluation (frameValue ζ x) p.1 i) / 𝒟.det (cellEvaluation (frameValue ζ x) p.1)] p.2
  if φ.1 then a⁻¹ else a
end
def IntegralSpecializationData.conj {X b s d t c} (𝔽 : IntegralSpecializationData X b s d t c) (i : Fin d) : ThetaField 𝔽.Θ := ⟨𝔽.y i, (𝔽.hy i).1⟩ / (𝔽.g₀ : ThetaField 𝔽.Θ)
def IntegralSpecializationData.rootOfUnity2 {X b s d t c} (𝔽 : IntegralSpecializationData X b s d t c) : ThetaField 𝔽.Θ := ⟨𝔽.ζ, 𝔽.hζ.1⟩
def FrameValuesSmall (G : ℕ → ℕ) : Prop := ∀ (X b₀ b s d : ℕ) (t : Fin s → ℚ) (c : Fin d → ℂ) (𝔽 : IntegralSpecializationData X b₀ s d t c), 2 ≤ X → b₀ ≤ b → s ≤ b → d ≤ b →
  ∀ a : OrbitIndex d, HasBoundedFractionRepresentation X (G b) (frameValue 𝔽.rootOfUnity2 𝔽.conj a) ∧ HasBoundedFractionRepresentation X (G b) (nonzeroOrOne (a.base_proof 𝔽.rootOfUnity2 𝔽.conj))
def StageSlotsSmall (G : ℕ → ℕ) : Prop := ∀ (X b₀ b₁ b s d : ℕ) (t : Fin s → ℚ) (c : Fin d → ℂ) (𝔽 : IntegralSpecializationData X b₀ s d t c) (𝒟 : CoordinateDerivations (ThetaField 𝔽.Θ))
  (S : Finset (Frame d s)) (𝒯 : EliminationTree 𝒟 (frameValue 𝔽.rootOfUnity2 𝔽.conj) X b₁ S), 2 ≤ X → b₀ ≤ b → b₁ ≤ b → s ≤ b → d ≤ b →
  (∀ i, c i ≠ 0 ∧ c i ≠ 1) → ∀ φ, 𝒯.frameLabelValue φ ≠ 0 ∧ HasBoundedFractionRepresentation X (G b) (𝒯.frameLabelValue φ)
structure IsModelOfPresentation {X b s d : ℕ} {S : Finset (Frame d s)} {Θ : IntegralFunctionRing s} {f : FrameLabel d s S → ThetaField Θ} (R : BoundedFieldPresentation X b Θ f)
    (𝓜 : ImportedModel Empty s (FrameLabel d s S) S) : Prop where
  dl : 𝓜.dl = rename .inr R.dl
  W : 𝓜.W = (minpoly (IntegerPolynomialRing s) Θ).map (rename .inr).toRingHom
  el : ∀ φ, 𝓜.el φ = (R.el φ).map (rename .inr).toRingHom
  mp : ∀ φ, 𝓜.mp φ = (minpoly (IntegerPolynomialRing s) (Polynomial.aeval Θ (R.el φ))).map (rename .inr).toRingHom
  index : 𝓜.fr = frameCoordinateIndex ∧ 𝓜.twistedBlock = fun β => treeAuxIndex β 2
def ModelConstructionExists : Prop := ∀ (X b₁ b₂ n s d : ℕ) (Θ : IntegralFunctionRing s) (𝒟 : CoordinateDerivations (ThetaField Θ)) (ζ : ThetaField Θ) (x : Fin d → ThetaField Θ) (S : Finset (Frame d s))
  (𝒯 : EliminationTree 𝒟 (frameValue ζ x) X b₁ S) (R : BoundedFieldPresentation X b₂ Θ 𝒯.frameLabelValue), 2 ≤ X → b₁ ≤ n → b₂ ≤ n → (∀ φ, 𝒯.frameLabelValue φ ≠ 0) →
  ∃ 𝓜 : ImportedModel Empty s (FrameLabel d s S) S, SmallModel3 X n 𝓜 ∧ 𝓜.IsGradeExposed Empty.elim ∧ IsModelOfPresentation R 𝓜
def ModelLiftExists : Prop := ∀ (X b₀ b n s d : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F) (σ : Fin d ≃ (F →ₐ[ℚ] ℂ)) (t : Fin s → ℚ)
  (𝔽 : IntegralSpecializationData X b₀ s d t fun i => σ i x₀) (S : Finset (Frame d s)) (f : FrameLabel d s S → ThetaField 𝔽.Θ) (R : BoundedFieldPresentation X b 𝔽.Θ f)
  (𝓜 : ImportedModel Empty s (FrameLabel d s S) S), Module.finrank ℚ F = d → (b₀ + d).factorial ≤ n → IsModelOfPresentation R 𝓜 → 𝓜.IsGradeExposed Empty.elim →
  aeval t R.δ ≠ 0 → (∀ i, f (conjIndex i) = 𝔽.conj i) → f rootOfUnityIndex = 𝔽.rootOfUnity2 →
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L) (σ' : Fin d ≃ (F →ₐ[ℚ] L)) (ϑ : L) (Γ : Subring (ThetaField 𝔽.Θ × L)),
    ModelSpecialization 𝓜 n t L ϑ ∧ IsFunctionalGraph Γ ∧ (∀ φ, (f φ, 𝓜.val Empty.elim t ϑ φ) ∈ Γ) ∧
    (∀ i, 𝓜.val Empty.elim t ϑ (conjIndex i) = σ' i x₀) ∧ IsPrimitiveRoot (𝓜.val Empty.elim t ϑ rootOfUnityIndex) d.factorial
def GoodSpecializationExists : Prop := ∀ (X b s d : ℕ) (K : IntermediateFunctionField s) (𝒟 : CoordinateDerivations K) (ζ : K) (x : Fin d → K) (S : Finset (Frame d s))
  (𝒯 : EliminationTree 𝒟 (frameValue ζ x) X b S) (L : Type) [Field L] (Γ : Subring (K × L)) (w : FrameLabel d s S → L),
  IsFunctionalGraph Γ → (∀ φ, 𝒯.frameLabelValue φ ≠ 0 ∧ (𝒯.frameLabelValue φ, w φ) ∈ Γ) → ζ ^ d.factorial = 1 → IsPrimitiveRoot (w rootOfUnityIndex) d.factorial →
  (∀ j, ∃ P : MvPolynomial (Fin d) ℤ, aeval x P = coordinateVariable2 K j) →
  ∃ (g : Fin d → Fin s → L) (A : Fin s → Fin d), ForGenericSequence (w rootOfUnityIndex) (fun i => w (conjIndex i)) g ∧ (Matrix.of fun a => g (A a)).det ≠ 0 ∧
    ∀ H : Fin s → OrbitIndex d, jacobian5 (w rootOfUnityIndex) (fun i => w (conjIndex i)) g H ≠ 0 → ∃ (β : S) (π : Equiv.Perm (Fin s)),
      (∀ a, w (frameCoordinateIndex β a) = (H (π a)).val (w rootOfUnityIndex) fun i => w (conjIndex i)) ∧
      (w (treeAuxIndex β 2) * jacobian5 (w rootOfUnityIndex) (fun i => w (conjIndex i)) g H) ^ 2 = 1
def SmallRelationOrModelOfInputs : Prop := ∀ G : ℕ → ℕ, Monotone G → ComplexGrowthBoundProperties → SmallPolynomialProperties → IntegralTupleConstruction G → CoordinateDerivationsExist → BoundedMinorRelations G → BoundedPresentationExists G →
  FrameValuesSmall G → StageSlotsSmall G → ModelConstructionExists → ModelLiftExists → GoodSpecializationExists → HoldsEventually SmallRelationOrModel

def FrameSmallnessReduction : Prop :=
  ComplexGrowthBoundProperties → CoordinateDerivationsExist → HoldsEventually BoundedFractionOperations → HoldsEventually BoundedBlockPolynomials → HoldsEventually FrameValuesSmall

def SlotSmallnessReduction : Prop :=
  SmallPolynomialProperties → ComplexGrowthBoundProperties → HoldsEventually BoundedFractionOperations → HoldsEventually FrameValuesSmall → HoldsEventually StageSlotsSmall

def ModelLiftOfBoundedGaloisField : Prop := BoundedGaloisFieldExists → ModelLiftExists

def SpecializationReduction2 : Prop := DerivationChainRule → BlockOperationsPreserveSubring → BlockDerivativeAndJacobian → NonzeroMinorOfSpanningRows → GoodSpecializationExists

end ArithmeticCore.UniformSelection.PolyNorms
