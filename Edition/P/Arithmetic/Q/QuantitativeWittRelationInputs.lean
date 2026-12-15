/- Reading edition
Defines weighted Witt relation spaces, derivative and pullback estimates, and conditions
for constructing bounded subspaces that yield homogeneous integer polynomials vanishing at
selected coordinates.
-/

module
public import P.Arithmetic.W.WittCertificateAuxiliaryPolynomialCriteria
public import P.Arithmetic.L.LatticeApproximationAndBasisStatements
public import P.Arithmetic.P.PrimeSelectionByParameterRescaling

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.UniformSelection.SplitGadget
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.UniformSelection.Core
section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) {α β : Type}

abbrev JetCoeffIndex (ι : Type) : Type := CoordPolynomial K fun _ : ι => n
def evalWittPolynomial {S : Type} [CommRing S] [Algebra K S] (x : α → WittVector p S) :
    MvPolynomial α (WittVector p K) →+* WittVector p S := eval₂Hom (WittVector.map (algebraMap K S)) x
def pull {σ ι : Type} (e : σ → ι) : JetCoeffIndex K n σ →ₐ[K] JetCoeffIndex K n ι := ev K _ fun s => wittVariables p _ K (e s)
variable (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))
def rel : CoordinateFamily p β (JetCoeffIndex K n (α ⊕ β)) := fun l =>
  evalWittPolynomial p K (fun a => wittVariables p _ K (.inl a)) den * wittVariables p _ K (.inr l) - evalWittPolynomial p K (fun a => wittVariables p _ K (.inl a)) (num l)
def denominatorFrobeniusPower : JetCoeffIndex K n (α ⊕ β) := (evalWittPolynomial p K (fun a => wittVariables p _ K (.inl a)) den).coeff 0 ^ p ^ (n - 1)
def VanishesOnGraph (A : JetCoeffIndex K n (α ⊕ β)) : Prop := ∀ (S : Type) [Field S] [Algebra K S] (x : CoordinateFamily p (α ⊕ β) S),
  (evalWittPolynomial p K (x ∘ .inl) den).coeff 0 ≠ 0 →
  (∀ l, evalWittPolynomial p K (x ∘ .inl) den * x (.inr l) = evalWittPolynomial p K (x ∘ .inl) (num l)) → ev K _ x A = 0
def squareThickening {ι κ : Type} (t : ℝ) (k : ℕ) (r : CoordinateFamily p κ (JetCoeffIndex K n ι)) : Submodule K (JetCoeffIndex K n ι) :=
  (weightAtLeast p (fun _ : κ => n) K 1 t ⊓ weightAtMost p (fun _ : κ => n) K 1 k).map (ev K (fun _ : κ => n) r).toLinearMap

def HasClearedWittInverseWeightBound : Prop := ∀ {ι : Type} (c : ℕ) (IsUniformizingCoord : WittVector p (JetCoeffIndex K n ι)), 0 < n → IsUniformizingCoord.coeff 0 ≠ 0 →
  (∀ j < n, IsUniformizingCoord.coeff j ∈ weightAtMost p _ K 1 (c * (p : ℝ) ^ (j + 1) / p ^ n)) →
  ∀ E : WittVector p (FractionRing (JetCoeffIndex K n ι)), WittVector.map (algebraMap _ _) IsUniformizingCoord * E = 1 → ∀ j < n,
    ∃ B ∈ weightAtMost p (fun _ : ι => n) K 1 (n * c * (p : ℝ) ^ (j + 1) / p ^ n),
      algebraMap _ _ (IsUniformizingCoord.coeff 0 ^ (n * p ^ j)) * E.coeff j = algebraMap _ _ B
def DenominatorClearingOperator [Fintype α] [Fintype β] : Prop := ∀ c t : ℕ, 0 < n → 0 < t → den.totalDegree ≤ c → (∀ l, (num l).totalDegree ≤ c) →
  denominatorFrobeniusPower p K n (β := β) den ≠ 0 → ∃ T : JetCoeffIndex K n (α ⊕ β) →ₗ[K] JetCoeffIndex K n (α ⊕ β),
    (∀ N A, T (pull p K n .inl N * A) = pull p K n .inl N * T A) ∧ T 1 = denominatorFrobeniusPower p K n den ^ (n * t) ∧
    (∀ (τ : α ⊕ β → ℝ) (t₀ γ : ℝ) A, 0 ≤ t₀ → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) → A ∈ weightAtMost p _ K τ γ →
      T A ∈ weightAtMost p _ K τ (γ + t₀ * ((n * c + c + 1) * t : ℕ))) ∧
    ∀ (b : ℕ) A, t ≤ b → A ∈ weightAtMost p _ K 1 b → VanishesOnGraph p K n den num A →
      denominatorFrobeniusPower p K n den ^ (n * (b - t)) * T A ∈ squareThickening p K n t b (rel p K n den num) * weightAtMost p _ K 1 (b + n * c * b : ℕ)
def HasRelationDerivativeBound : Prop := ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (F : κ → MvPolynomial ι (WittVector p K)) (c k : ℕ) (t b : ℝ)
  (I : WittMultiIndex fun _ : ι => n) (A : JetCoeffIndex K n ι), (∀ i, (F i).totalDegree ≤ c) →
  A ∈ squareThickening p K n t k (fun i => evalWittPolynomial p K (wittVariables p _ K) (F i)) * weightAtMost p _ K 1 b →
  D p K I A ∈ squareThickening p K n (t - indexWeight p 1 I) k (fun i => evalWittPolynomial p K (wittVariables p _ K) (F i)) * weightAtMost p _ K 1 (b + c * k)
def HasPowerDerivativeBounds : Prop := ∀ {ι : Type} [Fintype ι] (F : MvPolynomial ι (WittVector p K)) (c e : ℕ) (A : JetCoeffIndex K n ι)
  (I : WittMultiIndex fun _ : ι => n), 0 < n → F.totalDegree ≤ c → indexWeight p 1 I < e →
  let g := (evalWittPolynomial p K (wittVariables p _ K) F).coeff 0 ^ p ^ (n - 1)
  g ^ e * D p K I A ∈ Submodule.span K {x | ∃ I', indexWeight p 1 I' ≤ indexWeight p 1 I ∧ x = D p K I' (g * A)} * weightAtMost p _ K 1 (c * e : ℕ) ∧
  ∀ (a : ℕ) (b : ℝ), A ∈ weightAtMost p _ K 1 b → D p K I (g ^ (a + e) * A) ∈ Submodule.span K {g ^ a} * weightAtMost p _ K 1 (b + c * e)
def HasInjectivePullbackProperties : Prop := ∀ {σ ι : Type} [Fintype σ] [Fintype ι] (e : σ → ι), Function.Injective e →
  (∀ (τ : ι → ℝ) γ A, A ∈ weightAtMost p _ K (τ ∘ e) γ → pull p K n e A ∈ weightAtMost p _ K τ γ) ∧
  (∀ I, ∃ I', indexWeight p 1 I' = indexWeight p 1 I ∧ ∀ A, pull p K n e (D p K I A) = D p K I' (pull p K n e A)) ∧
  (∀ (S : Type) [CommRing S] [Algebra K S] (x : CoordinateFamily p ι S) A, ev K _ x (pull p K n e A) = ev K _ (x ∘ e) A) ∧
  (∀ h, pull p K n e (wittFrobeniusSubstitution p _ K h) = wittFrobeniusSubstitution p _ K (rename e h)) ∧
  ∀ {κ κ' : Type} (e' : κ → κ') (r : CoordinateFamily p κ (JetCoeffIndex K n σ)) (r' : CoordinateFamily p κ' (JetCoeffIndex K n ι)) (k : ℕ), Function.Injective e' →
    (∀ i, WittCoeffAgreement n (WittVector.map (pull p K n e).toRingHom (r i)) (r' (e' i))) →
    (relationSpace p K n k r).map (pull p K n e).toLinearMap ≤ relationSpace p K n k r'
def HomogenizationProperty : Prop := ∀ {ζ : Type} [Fintype ζ] (k : ℕ) (R : JetCoeffIndex K n ζ), 0 < n → R ∈ weightAtMost p _ K 1 k →
  ∃ R' : JetCoeffIndex K n (Option ζ), R' ∈ exactWeight p _ K 1 (n * k : ℕ) ∧ (R ≠ 0 → R' ≠ 0) ∧
    ∀ (S : Type) [Field S] [Algebra K S] (x : CoordinateFamily p (Option ζ) S) (y : CoordinateFamily p ζ S), (x none).coeff 0 ≠ 0 →
      (∀ w, x (some w) = x none * y w) → ev K _ x R' = ((x none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ y R
def leftVariableFrobeniusPower (a : α) : JetCoeffIndex K n (α ⊕ β) := (wittVariables p (fun _ : α ⊕ β => n) K (.inl a)).coeff 0 ^ p ^ (n - 1)
structure WittPolynomialConditions {σ φ : Type} (e : σ → α) (u : φ → α) (k : ℕ) (P : JetCoeffIndex K n (α ⊕ β)) : Prop where
  deg : P ∈ weightAtMost p _ K 1 k
  loc : ∀ f, ∃ R ∈ weightAtMost p _ K 1 k, VanishesOnGraph p K n den num (P - leftVariableFrobeniusPower p K n (u f) * R)
  top : ∃ (Q : JetCoeffIndex K n σ) (γ : ℝ) (A : JetCoeffIndex K n α) (j : ℕ), j ≤ k ∧ Q ≠ 0 ∧ Q ∈ exactWeight p _ K 1 γ ∧ γ ≤ k ∧ A ∈ weightAtMost p _ K 1 k ∧
    VanishesOnGraph p K n den num (denominatorFrobeniusPower p K n den ^ j * pull p K n (fun s => .inl (e s)) Q - pull p K n .inl A * P)
structure WittSubspaceConditions {σ φ : Type} (e : σ → α) (u : φ → α) (a t κ E k' : ℕ) (P : JetCoeffIndex K n (α ⊕ β))
    (𝒳 : Submodule K (JetCoeffIndex K n (α ⊕ β))) : Prop where
  deg : 𝒳 ≤ weightAtMost p _ K 1 k'
  tau : ∀ (τ : α ⊕ β → ℝ) (t₀ γ : ℝ), 0 ≤ t₀ → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) → 0 ≤ γ → P ∈ weightAtMost p _ K τ γ → 𝒳 ≤ weightAtMost p _ K τ (a * γ + t₀ * t)
  loc : ∀ f, ∀ X ∈ 𝒳, ∃ B ∈ weightAtMost p _ K 1 k', leftVariableFrobeniusPower p K n (u f) ^ a * B ∈ weightAtMost p _ K 1 k' ∧
    denominatorFrobeniusPower p K n den ^ E * (X - leftVariableFrobeniusPower p K n (u f) ^ a * B) ∈ relationSpace p K n k' (rel p K n den num) * weightAtMost p _ K 1 k'
  top : ∃ h : MvPolynomial σ K, h ≠ 0 ∧ h.IsHomogeneous κ ∧
    denominatorFrobeniusPower p K n den ^ E * wittFrobeniusSubstitution p _ K (rename (fun s => Sum.inl (e s)) h) ∈
      (𝒳 ⊔ relationSpace p K n k' (rel p K n den num)) * weightAtMost p _ K 1 k'
end

def wittSubspaceExistence : Prop := ∀ s n k : ℕ, 0 < n → ∃ t : ℕ, ∀ a : ℕ, ∃ κ E k' : ℕ, ∀ (p : ℕ) [Fact p.Prime], κ < p →
  ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (α β σ φ : Type) [Fintype α] [Fintype β] [Fintype σ] [Nonempty σ]
    (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : φ → α)
    (P : JetCoeffIndex K n (α ⊕ β)), Fintype.card σ ≤ s → Function.Injective e → den.totalDegree ≤ k → (∀ l, (num l).totalDegree ≤ k) →
    denominatorFrobeniusPower p K n (β := β) den ≠ 0 → WittPolynomialConditions p K n den num e u k P → ∃ 𝒳, WittSubspaceConditions p K n den num e u a t κ E k' P 𝒳

abbrev up (p : ℕ) [Fact p.Prime] {α : Type} (F : MvPolynomial α ℤ) : MvPolynomial α (WittVector p (PrimeCoordinates.PrimeFieldClosure p)) :=
  MvPolynomial.map (Int.castRingHom _) F
def HasSmallRelation3 : Prop :=
  ∀ (α β σ φ : Type) [Fintype α] [Fintype β] [Fintype σ] [Fintype φ] [Nonempty σ] (n k : ℕ), 0 < n → 0 < k →
    ∃ κ, ∀ m, ∃ J₀ Q : ℕ, ∀ (J : ℝ) (z : α ⊕ β → ℤ) (den : MvPolynomial α ℤ) (num : β → MvPolynomial α ℤ) (e : σ → α)
      (u : φ → α) (τ : α ⊕ β → ℝ) (γ : ℝ) (M : ℤ), J₀ ≤ J → Function.Injective e →
      (∀ l, integerLogHeight (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ k) → SmallHeight k Q J den → (∀ l, SmallHeight k Q J (num l)) →
      eval (z ∘ .inl) den ≠ 0 → (∀ l, eval (z ∘ .inl) den * z (.inr l) = eval (z ∘ .inl) (num l)) →
      (∀ f, 0 < z (.inl (u f))) → Pairwise (fun f f' => IsCoprime (z (.inl (u f))) (z (.inl (u f')))) →
      0 ≤ γ → γ + 1 / k ≤ ∑ f, integerLogHeight (z (.inl (u f))) / J → M ≠ 0 → integerLogHeight M ≤ k * J →
      (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∃ P ∈ weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) τ γ,
        WittPolynomialConditions p (PrimeCoordinates.PrimeFieldClosure p) n (up p den) (fun l => up p (num l)) e u k P) →
      ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ H.IsHomogeneous κ ∧ SmallHeight κ m J H ∧ eval (fun s => z (.inl (e s))) H = 0

def QuantitativeInputs : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ),
  (∀ (α β : Type) [Fintype α] [Fintype β] (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)),
    DenominatorClearingOperator p K n den num) ∧ HasRelationDerivativeBound p K n ∧ HasPowerDerivativeBounds p K n ∧ HasInjectivePullbackProperties p K n ∧ HomogenizationProperty p K n
def wittSubspaceFromQuantitativeInputs : Prop := QuantitativeInputs → wittSubspaceExistence
def integerVanishingFromWittInputs : Prop := ExistsSelectionBound → IntegerBoxStatement → QuantitativeInputs → wittSubspaceExistence → HasSmallRelation3
def rationalBoundFromIntegerVanishing : Prop := QuantitativeInputs → HasSmallRelation3 → ValuationLowerBound2

end ArithmeticCore.UniformSelection.SplitGadget
