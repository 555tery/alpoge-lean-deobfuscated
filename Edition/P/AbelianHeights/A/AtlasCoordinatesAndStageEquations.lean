/- Reading edition
Defines the coordinate index type, generic minimal polynomials, homogenization and
polynomial equation systems for a two-copy Witt-vector construction, and states the
Prop-level ingredients assembled into a final height gap.
-/

module
public import P.AbelianHeights.Q.QuotientNormAndWittFormulas
public import P.AbelianHeights.N.NumberFieldGeneratorHeightHypotheses

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials

section PrimeDefects

variable (𝒞 : Cone) (d₀ d' : ℕ)

abbrev CopyCoord := Unit ⊕ Fin d₀ ⊕ Fin d' ⊕ Fin d' ⊕ (𝒞.θ × Fin d₀) ⊕ (𝒞.η × Fin d') ⊕ Fin d' ⊕
  (𝒞.Φ × Fin d')

abbrev SharedCoord := Unit ⊕ Fin d' ⊕ Fin d' ⊕ Fin d₀

abbrev AtlasAssembly := (Bool × CopyCoord 𝒞 d₀ d') ⊕ SharedCoord d₀ d' ⊕ Fin 6

end PrimeDefects

namespace AtlasAssembly

variable {𝒞 : Cone} {d₀ d' : ℕ}

def den (c : Bool) : AtlasAssembly 𝒞 d₀ d' := Sum.inl (c, Sum.inl ())
def baseIndex6 (c : Bool) (k : Fin d₀) : AtlasAssembly 𝒞 d₀ d' := Sum.inl (c, Sum.inr (Sum.inl k))
def extMinpolyCoeffCoord (c : Bool) (k : Fin d') : AtlasAssembly 𝒞 d₀ d' :=
  Sum.inl (c, Sum.inr (Sum.inr (Sum.inl k)))
def embeddingCoord (c : Bool) (k : Fin d') : AtlasAssembly 𝒞 d₀ d' :=
  Sum.inl (c, Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
def baseVarCoord (c : Bool) (a : 𝒞.θ) (k : Fin d₀) : AtlasAssembly 𝒞 d₀ d' :=
  Sum.inl (c, Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (a, k))))))
def extVarCoord (c : Bool) (j : 𝒞.η) (k : Fin d') : AtlasAssembly 𝒞 d₀ d' :=
  Sum.inl (c, Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (j, k)))))))
def auxiliaryIndex (c : Bool) (k : Fin d') : AtlasAssembly 𝒞 d₀ d' :=
  Sum.inl (c, Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))))))
def formCoeffCoord (c : Bool) (f : 𝒞.Φ) (k : Fin d') : AtlasAssembly 𝒞 d₀ d' :=
  Sum.inl (c, Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (f, k))))))))
def sharedDen : AtlasAssembly 𝒞 d₀ d' := Sum.inr (Sum.inl (Sum.inl ()))
def transitionCoord (k : Fin d') : AtlasAssembly 𝒞 d₀ d' := Sum.inr (Sum.inl (Sum.inr (Sum.inl k)))
def inverseTransitionCoord (k : Fin d') : AtlasAssembly 𝒞 d₀ d' :=
  Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl k))))
def scaleCoord2 (k : Fin d₀) : AtlasAssembly 𝒞 d₀ d' :=
  Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr k))))
def stageFactor (i : Fin 6) : AtlasAssembly 𝒞 d₀ d' := Sum.inr (Sum.inr i)

def isCopyCoord (c : Bool) : AtlasAssembly 𝒞 d₀ d' → Prop
  | Sum.inl (c', Sum.inr _) => c' = c
  | _ => False

def InComponent (c : Bool) : AtlasAssembly 𝒞 d₀ d' → Prop
  | Sum.inl (c', _) => c' = c
  | _ => False

def isTransitionCoord : AtlasAssembly 𝒞 d₀ d' → Prop
  | Sum.inr (Sum.inl (Sum.inr _)) => True
  | _ => False

instance (c : Bool) : DecidablePred (isCopyCoord (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c) := by
  intro t; rcases t with ⟨c', _ | _⟩ | _ <;> simp [isCopyCoord] <;> infer_instance
instance (c : Bool) : DecidablePred (InComponent (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c) := by
  intro t; rcases t with ⟨c', _⟩ | _ <;> simp [InComponent] <;> infer_instance
instance : DecidablePred (isTransitionCoord (𝒞 := 𝒞) (d₀ := d₀) (d' := d')) := by
  intro t; rcases t with _ | (_ | _) | _ <;> simp [isTransitionCoord] <;> infer_instance

end AtlasAssembly

section Lemmas7

variable {ι : Type} (T : ι → Prop) [DecidablePred T]

def markedDegree (m : ι →₀ ℕ) : ℕ := m.sum fun i k => if T i then k else 0

def homogenize14 (n : ι) (E : MvPolynomial ι ℤ) : MvPolynomial ι ℤ :=
  ∑ m ∈ E.support, monomial (m + Finsupp.single n (E.support.sup (markedDegree T) -
    markedDegree T m)) (E.coeff m)

def homogenizeTo (n : ι) (D : ℕ) (E : MvPolynomial ι ℤ) : MvPolynomial ι ℤ :=
  ∑ m ∈ E.support, monomial (m + Finsupp.single n (D - markedDegree T m)) (E.coeff m)

end Lemmas7

section System

variable (𝒞 : Cone) (d₀ d' : ℕ)

open AtlasAssembly

abbrev CoordPoly := MvPolynomial (AtlasAssembly 𝒞 d₀ d') ℤ

def Cone.idealGenerators : Finset (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :=
  Classical.choose (IsNoetherian.noetherian 𝒞.I)

variable {𝒞 d₀ d'}

def baseMinpoly (c : Bool) : Polynomial (CoordPoly 𝒞 d₀ d') :=
  Polynomial.X ^ d₀ + ∑ k : Fin d₀, Polynomial.C (X (baseIndex6 c k)) * Polynomial.X ^ (k : ℕ)

def extMinpoly (c : Bool) : Polynomial (CoordPoly 𝒞 d₀ d') :=
  Polynomial.X ^ d' + ∑ k : Fin d', Polynomial.C (X (extMinpolyCoeffCoord c k)) * Polynomial.X ^ (k : ℕ)

def polyOfCoeffs12 (v : Fin d' → CoordPoly 𝒞 d₀ d') : Polynomial (CoordPoly 𝒞 d₀ d') :=
  ∑ k : Fin d', Polynomial.C (v k) * Polynomial.X ^ (k : ℕ)

def embeddingPoly (c : Bool) : Polynomial (CoordPoly 𝒞 d₀ d') :=
  polyOfCoeffs12 fun k => X (embeddingCoord c k)

def baseElementPoly (c : Bool) (v : Fin d₀ → CoordPoly 𝒞 d₀ d') : Polynomial (CoordPoly 𝒞 d₀ d') :=
  ∑ k : Fin d₀, Polynomial.C (v k) * embeddingPoly c ^ (k : ℕ)

def coordinatePolynomial2 (c : Bool) : 𝒞.θ ⊕ 𝒞.η → Polynomial (CoordPoly 𝒞 d₀ d') :=
  Sum.elim (fun a => baseElementPoly c fun k => X (baseVarCoord c a k))
    fun j => polyOfCoeffs12 fun k => X (extVarCoord c j k)

def homogenizerPoly (c : Bool) : Polynomial (CoordPoly 𝒞 d₀ d') :=
  polyOfCoeffs12 fun k => X (auxiliaryIndex c k)

def formCoeffPoly (c : Bool) (f : 𝒞.Φ) : Polynomial (CoordPoly 𝒞 d₀ d') :=
  polyOfCoeffs12 fun k => X (formCoeffCoord c f k)

def transitionPoly : Polynomial (CoordPoly 𝒞 d₀ d') := polyOfCoeffs12 fun k => X (transitionCoord k)

def inverseTransitionPoly : Polynomial (CoordPoly 𝒞 d₀ d') := polyOfCoeffs12 fun k => X (inverseTransitionCoord k)

def scalePoly : Polynomial (CoordPoly 𝒞 d₀ d') := baseElementPoly true fun k => X (scaleCoord2 k)

def reducedCoords2 (c : Bool) (h : Polynomial (CoordPoly 𝒞 d₀ d')) : Fin d' → CoordPoly 𝒞 d₀ d' :=
  remCoeffs (extMinpoly c) d' h

def homogenizeAll (E : CoordPoly 𝒞 d₀ d') : CoordPoly 𝒞 d₀ d' :=
  homogenize14 (isCopyCoord true) (den true)
    (homogenize14 (isCopyCoord false) (den false) (homogenize14 isTransitionCoord sharedDen E))

variable (𝒞 d₀ d')

abbrev CopyEquationIndex := Fin d' ⊕ ({G // G ∈ 𝒞.idealGenerators} × Fin d') ⊕ Fin d'

abbrev SharedEquationIndex := Fin d' ⊕ Fin d' ⊕ ((𝒞.θ ⊕ 𝒞.η) × Fin d')

abbrev EquationIndex := (Bool × CopyEquationIndex 𝒞 d') ⊕ SharedEquationIndex 𝒞 d' ⊕ Fin 3

variable {𝒞 d₀ d'}

def copyEquation (g : ℕ) (c : Bool) : CopyEquationIndex 𝒞 d' → CoordPoly 𝒞 d₀ d'
  | Sum.inl k => reducedCoords2 c ((baseMinpoly c).comp (embeddingPoly c)) k
  | Sum.inr (Sum.inl (G, k)) => reducedCoords2 c (aeval (coordinatePolynomial2 c) G.1) k
  | Sum.inr (Sum.inr k) => reducedCoords2 c
      (∑ f, formCoeffPoly c f * aeval (coordinatePolynomial2 c) (𝒞.W f) ^ g - homogenizerPoly c ^ g) k

def sharedEquation : SharedEquationIndex 𝒞 d' → CoordPoly 𝒞 d₀ d'
  | Sum.inl k => reducedCoords2 true ((extMinpoly false).comp transitionPoly) k
  | Sum.inr (Sum.inl k) => reducedCoords2 true (inverseTransitionPoly.comp transitionPoly - Polynomial.X) k
  | Sum.inr (Sum.inr (v, k)) => reducedCoords2 true
      ((coordinatePolynomial2 false v).comp transitionPoly - scalePoly ^ 𝒞.lossWeight v * coordinatePolynomial2 true v) k

def derivNormPower (g a : ℕ) (c : Bool) : CoordPoly 𝒞 d₀ d' :=
  resultantDet (extMinpoly c) d'
    (((Polynomial.derivative (baseMinpoly c)).comp (embeddingPoly c) * homogenizerPoly c) ^ (g * a))

def scaleNorm : CoordPoly 𝒞 d₀ d' := resultantDet (extMinpoly true) d' scalePoly

def normExponent2 (g e a : ℕ) : ℤ := a * ((e : ℤ) - g * 𝒞.k₁) + 1

def maxMarkedDegree {ι : Type} (T : ι → Prop) [DecidablePred T] (E : MvPolynomial ι ℤ) : ℕ :=
  E.support.sup (markedDegree T)

def homogenizeJointly (E E' : CoordPoly 𝒞 d₀ d') : CoordPoly 𝒞 d₀ d' :=
  homogenizeTo isTransitionCoord sharedDen
    (max (maxMarkedDegree isTransitionCoord E) (maxMarkedDegree isTransitionCoord E'))
    (homogenizeTo (isCopyCoord false) (den false)
      (max (maxMarkedDegree (isCopyCoord false) E) (maxMarkedDegree (isCopyCoord false) E'))
      (homogenizeTo (isCopyCoord true) (den true)
        (max (maxMarkedDegree (isCopyCoord true) E) (maxMarkedDegree (isCopyCoord true) E'))
        E))

def trueSideTerm (g e a a' : ℕ) : CoordPoly 𝒞 d₀ d' :=
  X (den true) ^ a' * derivNormPower g a true * scaleNorm ^ (-(normExponent2 (𝒞 := 𝒞) g e a)).toNat

def falseSideTerm (g e a a' : ℕ) : CoordPoly 𝒞 d₀ d' :=
  X (den false) ^ a' * derivNormPower g a false * scaleNorm ^ (normExponent2 (𝒞 := 𝒞) g e a).toNat

def stageEquation (g e a a' : ℕ) : Fin 3 → CoordPoly 𝒞 d₀ d'
  | 0 => X (stageFactor 0) * homogenizeJointly (falseSideTerm g e a a') (trueSideTerm g e a a') -
      X (stageFactor 1) * homogenizeJointly (trueSideTerm g e a a') (falseSideTerm g e a a')
  | 1 => X (stageFactor 0) - X (stageFactor 2) * X (stageFactor 3)
  | 2 => X (stageFactor 4) * X (stageFactor 1) + X (stageFactor 5) * X (stageFactor 2) - 1

def allEquations (g e a a' : ℕ) : EquationIndex 𝒞 d' → CoordPoly 𝒞 d₀ d'
  | Sum.inl (c, i) => homogenizeAll (copyEquation g c i)
  | Sum.inr (Sum.inl i) => homogenizeAll (sharedEquation i)
  | Sum.inr (Sum.inr i) => stageEquation g e a a' i

def nondegeneracyPoly (a₀ : 𝒞.θ) (α : 𝒞.A) : CoordPoly 𝒞 d₀ d' :=
  X (den true) * X (den false) * X sharedDen *
    (∏ c : Bool, homogenizeAll (resultantDet (extMinpoly c) d' (Polynomial.derivative (extMinpoly c))) *
      homogenizeAll (resultantDet (extMinpoly c) d' ((Polynomial.derivative (baseMinpoly c)).comp
        (embeddingPoly c))) *
      homogenizeAll (resultantDet (extMinpoly c) d' (homogenizerPoly c))) *
    homogenizeAll (resultantDet (extMinpoly true) d' (coordinatePolynomial2 true (Sum.inl a₀))) *
    homogenizeAll (resultantDet (extMinpoly true) d' (aeval (coordinatePolynomial2 true) (𝒞.Δ α))) *
    homogenizeAll scaleNorm

end System

section Specialisation

variable {𝒞 : Cone} {d₀ d' : ℕ} {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

open AtlasAssembly

def dehomogenizedPoint (x : CoordinateFamily p (AtlasAssembly 𝒞 d₀ d') S) (t : AtlasAssembly 𝒞 d₀ d') : WittVector p S :=
  if isCopyCoord true t then x t * Ring.inverse (x (den true))
  else if isCopyCoord false t then x t * Ring.inverse (x (den false))
  else if isTransitionCoord t then x t * Ring.inverse (x sharedDen) else x t

def evalAtPoint3 (x : CoordinateFamily p (AtlasAssembly 𝒞 d₀ d') S) : CoordPoly 𝒞 d₀ d' →+* WittVector p S :=
  eval₂Hom (Int.castRingHom _) (dehomogenizedPoint x)

def copyPointAt (c : Bool) (x : CoordinateFamily p (AtlasAssembly 𝒞 d₀ d') S) (ρ : WittVector p S) :
    CoordinateFamily p (𝒞.θ ⊕ 𝒞.η) S :=
  fun v => ((coordinatePolynomial2 c v).map (evalAtPoint3 x)).eval ρ

variable [Algebra (PrimeCoordinates.PrimeFieldClosure p) S]

def rootContribution (g a b : ℕ) (a₀ : 𝒞.θ) (c : Bool) (P : 𝒞.Φ → CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) 𝒞.depth)
    (x : CoordinateFamily p (AtlasAssembly 𝒞 d₀ d') S) (ρ : WittVector p S) : S :=
  (((Polynomial.derivative (baseMinpoly c)).map (evalAtPoint3 x)).eval
      (((embeddingPoly c).map (evalAtPoint3 x)).eval ρ)).coeff 0 ^ (p * g * a) *
    (∑ f, ((((formCoeffPoly c f).map (evalAtPoint3 x)).eval ρ).coeff 0) ^ p *
      ev (PrimeCoordinates.PrimeFieldClosure p) 𝒞.depth (copyPointAt c x ρ) (P f)) ^ a *
    ((copyPointAt c x ρ (Sum.inl a₀)).coeff 0) ^ (p - a * b)

end Specialisation

section AuxiliaryParameterEstimates

variable {𝒞 : Cone} {d₀ d' : ℕ}

open AtlasAssembly

abbrev constantDepthTwo (𝒞 : Cone) (d₀ d' : ℕ) : AtlasAssembly 𝒞 d₀ d' → ℕ := fun _ => 2

def Cone.IsAdmissibleForms (𝒞 : Cone) (p : ℕ) [Fact p.Prime] (g e b : ℕ)
    (P : 𝒞.Φ → CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) 𝒞.depth) : Prop :=
  (∀ f, (P f).IsWeightedHomogeneous (fun v => 𝒞.lossWeight v.1.1 * p ^ v.1.2) (p * e + b) ∧
    (P f).totalDegree ≤ p * (e + 1) ∧ weightedTotalDegree (fun v => v.1.2) (P f) ≤ g) ∧
  ∀ (S : Type) [CommRing S] [Algebra (PrimeCoordinates.PrimeFieldClosure p) S] (y : CoordinateFamily p (𝒞.θ ⊕ 𝒞.η) S),
    𝒞.IsPoint2 y →
    (∀ f f', (aeval y (𝒞.W f')).coeff 0 ^ (p * g) * ev (PrimeCoordinates.PrimeFieldClosure p) _ y (P f) =
      (aeval y (𝒞.W f)).coeff 0 ^ (p * g) * ev (PrimeCoordinates.PrimeFieldClosure p) _ y (P f')) ∧
    ∀ f (t : WittVector p S), t.coeff 0 = 1 →
      ev (PrimeCoordinates.PrimeFieldClosure p) _ (fun l => t ^ 𝒞.lossWeight l * y l) (P f) = ev (PrimeCoordinates.PrimeFieldClosure p) _ y (P f)

def IsNormLiftPoly (p : ℕ) [Fact p.Prime] (g a b a' : ℕ) (a₀ : 𝒞.θ) (c : Bool)
    (P : 𝒞.Φ → CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) 𝒞.depth) (R : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (constantDepthTwo 𝒞 d₀ d')) :
    Prop :=
  R ∈ weightAtMost p _ _ 1 a' ∧ (∀ v ∈ R.vars, InComponent c v.1.1) ∧
  ∀ (S : Type) [Field S] [Algebra (PrimeCoordinates.PrimeFieldClosure p) S] (x : CoordinateFamily p (AtlasAssembly 𝒞 d₀ d') S)
    (ρ : Fin d' → WittVector p S),
    (∀ i, aeval x (homogenizeAll (copyEquation (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g c i)) = 0) →
    IsUnit ((x (den c)).coeff 0) →
    (extMinpoly c).map (evalAtPoint3 x) = ∏ σ, (Polynomial.X - Polynomial.C (ρ σ)) →
    ev (PrimeCoordinates.PrimeFieldClosure p) _ x R =
      ((x (den c)).coeff 0) ^ (p * a') * ∏ σ, rootContribution g a b a₀ c P x (ρ σ)

def normLiftExists : Prop :=
  ∀ (𝒞 : Cone) (d₀ d' g e b a : ℕ) (a₀ : 𝒞.θ), ∃ a' p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ < p →
    a * b ≤ p → ∀ P : 𝒞.Φ → CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) 𝒞.depth, 𝒞.IsAdmissibleForms p g e b P →
      ∀ c : Bool, ∃ R, IsNormLiftPoly (d₀ := d₀) (d' := d') p g a b a' a₀ c P R

def liftsAgreeOnStage : Prop :=
  ∀ (𝒞 : Cone) (d₀ d' g e b a a' : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A), ∃ p₀ : ℕ,
    ∀ (p : ℕ) [Fact p.Prime], p₀ < p → a * b ≤ p →
    ∀ (P : 𝒞.Φ → CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) 𝒞.depth), 𝒞.IsAdmissibleForms p g e b P →
    ∀ R R' : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (constantDepthTwo 𝒞 d₀ d'),
      IsNormLiftPoly p g a b a' a₀ true P R → IsNormLiftPoly p g a b a' a₀ false P R' →
      ∀ (S : Type) [Field S] [Algebra (PrimeCoordinates.PrimeFieldClosure p) S] (x : CoordinateFamily p (AtlasAssembly 𝒞 d₀ d') S),
        (∀ i, aeval x (allEquations (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) = 0) →
        IsUnit ((aeval x (nondegeneracyPoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)).coeff 0) →
        ev (PrimeCoordinates.PrimeFieldClosure p) _ x (wittFrobeniusSubstitution p _ _ (X (stageFactor 1)) * R) =
          ev (PrimeCoordinates.PrimeFieldClosure p) _ x (wittFrobeniusSubstitution p _ _ (X (stageFactor 0)) * R')

def normLiftNonvanishing : Prop :=
  ∀ (𝒞 : Cone) (d₀ d' g e b a a' : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A), ∃ p₀ : ℕ,
    ∀ (p : ℕ) [Fact p.Prime], p₀ < p → a * b ≤ p →
    ∀ (P : 𝒞.Φ → CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) 𝒞.depth), 𝒞.IsAdmissibleForms p g e b P →
    ∀ R : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (constantDepthTwo 𝒞 d₀ d'), IsNormLiftPoly p g a b a' a₀ true P R →
    ∀ (x : CoordinateFamily p (AtlasAssembly 𝒞 d₀ d') (PrimeCoordinates.PrimeFieldClosure p)) (ρ : Fin d' → WittVector p (PrimeCoordinates.PrimeFieldClosure p)),
      (∀ i, aeval x (allEquations (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) = 0) →
      IsUnit ((aeval x (nondegeneracyPoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)).coeff 0) →
      (extMinpoly true).map (evalAtPoint3 x) = ∏ σ, (Polynomial.X - Polynomial.C (ρ σ)) →
      (∀ σ, ∃ f, ev (PrimeCoordinates.PrimeFieldClosure p) _ (copyPointAt true x (ρ σ)) (P f) ≠ 0) →
      ev (PrimeCoordinates.PrimeFieldClosure p) _ x R ≠ 0

end AuxiliaryParameterEstimates

section Splitting

open AtlasAssembly

def splittingRootsExist : Prop :=
  ∀ (𝒞 : Cone) (d₀ d' : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A) (c : Bool) (p : ℕ) [Fact p.Prime] (S : Type)
    [Field S] [IsAlgClosed S] [Algebra (PrimeCoordinates.PrimeFieldClosure p) S] (x : CoordinateFamily p (AtlasAssembly 𝒞 d₀ d') S),
    IsUnit ((aeval x (nondegeneracyPoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)).coeff 0) →
    ∃ ρ : Fin d' → WittVector p S,
      (extMinpoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (evalAtPoint3 x) =
        ∏ σ, (Polynomial.X - Polynomial.C (ρ σ)) ∧
      Function.Injective (fun σ => (ρ σ).coeff 0) ∧
      ∀ h : Polynomial (WittVector p S),
        resultantDet ((extMinpoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (evalAtPoint3 x)) d' h =
          ∏ σ, h.eval (ρ σ)

def splittingRootsReduction : Prop := WittHenselSplittingNorm → splittingRootsExist

end Splitting

section AlgebraicRelations2

open AtlasAssembly NumberField Height Module

def PrimitiveElementHeightBounds : Prop :=
  ∀ d : ℕ, ∃ C : ℝ, ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L ≤ d →
    ∀ θ : L, IntermediateField.adjoin ℚ {θ} = ⊤ →
      (∀ k, logHeight ![(1 : ℚ), (minpoly ℚ θ).coeff k] ≤ C * (logHeight ![(1 : L), θ] + 1)) ∧
      ∀ α : L, ∃ c : Fin (finrank ℚ L) → ℚ, α = ∑ k, (c k : L) * θ ^ (k : ℕ) ∧
        ∀ k, logHeight ![(1 : ℚ), c k] ≤
          C * (logHeight ![(1 : L), θ] + logHeight ![(1 : L), α] + 1)

def rootGivesConePoint : Prop :=
  ∀ (𝒞 : Cone) (d₀ d' g : ℕ) (α : 𝒞.A) (p : ℕ) [Fact p.Prime] (S : Type) [CommRing S]
    [Algebra (PrimeCoordinates.PrimeFieldClosure p) S] (x : CoordinateFamily p (AtlasAssembly 𝒞 d₀ d') S) (ρ : WittVector p S),
    (∀ i, aeval x (homogenizeAll (copyEquation (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g true i)) = 0) →
    IsUnit ((x (den true)).coeff 0) →
    IsUnit ((aeval x (homogenizeAll (resultantDet (extMinpoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true) d'
      (aeval (coordinatePolynomial2 true) (𝒞.Δ α))))).coeff 0) →
    ((extMinpoly true).map (evalAtPoint3 x)).eval ρ = 0 → 𝒞.IsPoint2 (copyPointAt true x ρ)

def stageHeightBound : Prop :=
  ∀ (𝒞 : Cone) (g e d : ℕ) (ε : ℝ), 0 < g → 0 < ε → ∃ a₁ : ℕ, ∀ a : ℕ, a₁ ≤ a →
    ∀ (d₀ d' a' : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A), ∃ C : ℝ,
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L'],
      finrank ℚ L = d₀ → finrank ℚ L' = d' → d' ≤ d →
      ∀ (t : 𝒞.θ → L) (y : 𝒞.η → L'), IntermediateField.adjoin L (Set.range y) = ⊤ →
      (∀ G ∈ 𝒞.I, aeval (𝒞.combineConeCoordinates t y) G = 0) → aeval (𝒞.combineConeCoordinates t y) (𝒞.Δ α) ≠ 0 →
      t a₀ ≠ 0 →
      (e + ε) * (logHeight t / d₀) + g * (Real.log |(discr L : ℝ)| / d₀) + C <
        g * (logHeight (fun f => aeval (𝒞.combineConeCoordinates t y) (𝒞.W f)) / d') →
      ∃ ζ : AtlasAssembly 𝒞 d₀ d' → ℤ,
        (∀ i, eval ζ (allEquations (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) = 0) ∧
        eval ζ (nondegeneracyPoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α) ≠ 0 ∧ 0 < ζ (stageFactor 2) ∧
        (∀ l, ArithmeticCore.integerLogHeight (ζ l) ≤ C * (logHeight t / d₀ + 1)) ∧
        (∀ l, InComponent true l → ArithmeticCore.integerLogHeight (ζ l) ≤ ArithmeticCore.integerLogHeight (ζ (den true)) + C) ∧
        a' * ArithmeticCore.integerLogHeight (ζ (den true)) + ε * a * (logHeight t / d₀) / 2 ≤
          Real.log ((ζ (stageFactor 2) : ℤ) : ℝ)

def mainAssembly : Prop :=
  WittChartCoordinateHeightBound → HasTriangularDecomposition → splittingRootsExist → normLiftExists → liftsAgreeOnStage →
    normLiftNonvanishing → rootGivesConePoint → stageHeightBound → heightBoundOfDiscrInequality →
    weightedHeightBound → ConeHeightBoundWithDiscriminant

end AlgebraicRelations2

section PolynomialBounds6

open AtlasAssembly

def rootContributionWellDefined : Prop :=
  ∀ (𝒞 : Cone) (d₀ d' g e a b : ℕ) (a₀ : 𝒞.θ) (c : Bool) (p : ℕ) [Fact p.Prime]
    (P : 𝒞.Φ → CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) 𝒞.depth), 𝒞.IsAdmissibleForms p g e b P →
    ∀ (S : Type) [Field S] [Algebra (PrimeCoordinates.PrimeFieldClosure p) S] (x : CoordinateFamily p (AtlasAssembly 𝒞 d₀ d') S)
      (ρ ρ' : WittVector p S),
      (∀ i, aeval x (homogenizeAll (copyEquation (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g c i)) = 0) →
      IsUnit ((x (den c)).coeff 0) →
      ((extMinpoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (evalAtPoint3 x)).eval ρ = 0 →
      ((extMinpoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (evalAtPoint3 x)).eval ρ' = 0 →
      ρ.coeff 0 = ρ'.coeff 0 →
      rootContribution g a b a₀ c P x ρ = rootContribution g a b a₀ c P x ρ'

def liftsAgreeFromInputs : Prop := rootContributionWellDefined → splittingRootsExist → liftsAgreeOnStage

def normLiftFromWellDefined : Prop := rootContributionWellDefined → normLiftExists

end PolynomialBounds6

end ArithmeticCore.AbelianHeights2
