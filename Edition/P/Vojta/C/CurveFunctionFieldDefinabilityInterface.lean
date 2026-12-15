/- Reading edition
Defines the interface statements for function fields of curves over a field k, covering
degree axioms, differential frames, plane models, and uniform definability of elements,
places and curve families, plus implications among them.
-/

import P.Vojta.D.DefinableCurveFunctionFamilies

noncomputable section

namespace ArithmeticCore.Vojta

open MvPolynomial ValuedFunctionFields Module IntermediateField
open scoped Classical

def forAllCurveFunctionFields (p : ∀ (k K : Type) [Field k] [Field K] [Algebra k K], Prop) : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] [IsCurveFunctionField k K], p k K

structure DegreeAxioms2 (k K : Type) [Field k] [Field K] [Algebra k K] : Prop where
  const (c : k) : functionDegree k (algebraMap k K c) = 0
  add (f g : K) : functionDegree k (f + g) ≤ functionDegree k f + functionDegree k g
  mul (f g : K) : functionDegree k (f * g) ≤ functionDegree k f + functionDegree k g
  inv (f : K) : functionDegree k f⁻¹ = functionDegree k f
  rank (f : K) : (∀ c, f ≠ algebraMap k K c) → functionDegree k f = finrank k⟮f⟯ K ∧ 0 < functionDegree k f
  zeros (f : K) : f ≠ 0 → {P : Place5 k K | P.OrderAtLeast3 1 f}.Finite ∧ {P : Place5 k K | P.OrderAtLeast3 1 f}.ncard ≤ functionDegree k f ∧
    {P : Place5 k K | ¬P.OrderAtLeast3 0 f}.Finite ∧ {P : Place5 k K | ¬P.OrderAtLeast3 0 f}.ncard ≤ functionDegree k f
  ord (f : K) (P : Place5 k K) : (P.order3 f).natAbs ≤ functionDegree k f
  le (f : K) (e : ℕ) : functionDegree k f ≤ e ↔ ∃ E : Divisor2 k K, 0 ≤ E ∧ E.indexWeight ≤ e ∧ f ∈ riemannRochSpace2 k E
  list (f : K) (e : ℕ) : functionDegree k f ≤ e ↔ ∃ Q : Fin e → Place5 k K, ∀ P, ∃ A : Finset (Fin e), (∀ i ∈ A, Q i = P) ∧
    P.OrderAtLeast3 (-A.card) f

def degreeAxiomsHold : Prop := forAllCurveFunctionFields DegreeAxioms2

structure FrameDifferentialAxioms (k K : Type) [Field k] [Field K] [Algebra k K] : Prop where
  ramificationIndex (X : Frame k K) : {P | X.K P ≠ 0}.ncard ≤ 2 * genus2 k K + 4 * functionDegree k X.x
  form (X : Frame k K) (w : ℕ) : ∀ φ ∈ X.R w 0, functionDegree k φ ≤ w * (2 * genus2 k K + 2 * functionDegree k X.x)
  exists_dualising_nodal_derivation2 (X : Frame k K) (f : K) : functionDegree k (X.D f) ≤ 2 * functionDegree k f + 2 * genus2 k K + 2 * functionDegree k X.x
  single (P : Place5 k K) : ∃ f : K, functionDegree k f ≤ genus2 k K + 1 ∧ ∀ Q : Place5 k K, Q.OrderAtLeast3 1 f ↔ Q = P
  param (P : Place5 k K) : ∃ u : K, functionDegree k u ≤ 2 * genus2 k K + 1 ∧ P.order3 u = 1
  mem (X : Frame k K) (w : ℕ) (φ : K) : φ ∈ X.R w 0 ↔ ∀ P : Place5 k K, ∃ u : K, P.order3 u = 1 ∧ P.OrderAtLeast3 0 (φ / X.D u ^ w)
  rank (X : Frame k K) : finrank k (X.R 1 0) = genus2 k K
  ext (X Y : Frame k K) : X.x = Y.x → X = Y

def frameDifferentialAxiomsHold : Prop := forAllCurveFunctionFields FrameDifferentialAxioms

def planeModelDegreeBounds : Prop := forAllCurveFunctionFields fun k K _ _ _ => ∀ (z : Fin 2 → K) (G : MvPolynomial (Fin 2) k) (n : ℕ),
  adjoin k (Set.range z) = ⊤ → G ≠ 0 → G.totalDegree ≤ n → aeval z G = 0 →
    (∀ j, functionDegree k (z j) ≤ n) ∧ genus2 k K ≤ n ^ 2 ∧ ∃ j, ∀ c, z j ≠ algebraMap k K c

structure PlaneCurveCoordinateFacts : Prop where
  jet_block_map_eq_top (p : MvPolynomial (Fin 2) ℂ) (D : ℕ) : (∀ j, p.degreeOf j ≤ D) → coordinateForm D (fun m => p.coeff
    (Finsupp.equivFunOnFinite.symm ![m.1, m.2])) = p
  deg (D : ℕ) (y) : (coordinateForm D y).totalDegree ≤ 2 * D
  null (C : PlaneCurveField) (p : MvPolynomial (Fin 2) ℂ) : aeval C.z p = 0 ↔ ∀ a, C.IsCompatible5 a → eval a p = 0
  irreducible_factor2 (C : PlaneCurveField) (G : MvPolynomial (Fin 2) ℂ) : G ≠ 0 → aeval C.z G = 0 →
    ∃ G', Irreducible G' ∧ G' ∣ G ∧ aeval C.z G' = 0
  on (C : PlaneCurveField) (G : MvPolynomial (Fin 2) ℂ) : Irreducible G → aeval C.z G = 0 → ∀ a, C.IsCompatible5 a ↔ eval a G = 0
  saturated_of_lift_base (G : MvPolynomial (Fin 2) ℂ) : Irreducible G → ∃ C : PlaneCurveField, aeval C.z G = 0
  liftData5 {Γ : GaussianRayAgreement} {D : Γ.P → ℕ} {y a} : ShiftChainCondition D → IsDefinableFamily Γ (fun _ => ℕ × ℕ) y → IsDefinableFamily Γ (fun _ => Fin 2) a →
    IsDefinableValue Γ fun π x => eval (a π x) (coordinateForm (D π) (y π x))
  subst2 {Γ : GaussianRayAgreement} {D : Γ.P → ℕ} {y} : ShiftChainCondition D → IsDefinableFamily Γ (fun _ => ℕ × ℕ) y →
    UniformlyDefinable Γ fun π x => Irreducible (coordinateForm (D π) (y π x)) ∧ (coordinateForm (D π) (y π x)).totalDegree ≤ D π

def FiltrationDegreeBounds : Prop := ∀ (C : PlaneCurveField) (n : ℕ), C.HasBoundedRelation3 n → (∀ D y, functionDegree ℂ (C.rationalEval D y) ≤ 4 * D * n) ∧
  ∀ (f : C.K) (D : ℕ), functionDegree ℂ f + (n + 1) ^ 2 ≤ D → ∃ y, f = C.rationalEval D y

def CommonZeroAndDerivativeCriterion : Prop := ∀ (K : Type) [Field K] [Algebra ℂ K] [IsCurveFunctionField ℂ K] (u v : K) (D : ℕ), functionDegree ℂ u < D →
  functionDegree ℂ v < D → ((∃ P : Place5 ℂ K, P.OrderAtLeast3 1 u ∧ P.OrderAtLeast3 1 v) ↔ ∀ y, aeval ![u, v] (coordinateForm D y) = 0 → y (0, 0) = 0) ∧
    ∀ (X : Frame ℂ K) (ψ : K), X.x = u → (ψ = X.D v ↔ ∀ y, aeval ![u, v] (coordinateForm D y) = 0 →
      aeval ![u, v] (coordinateForm D fun m => if m.1 < D then (m.1 + 1) * y (m.1 + 1, m.2) else 0) +
        aeval ![u, v] (coordinateForm D fun m => if m.2 < D then (m.2 + 1) * y (m.1, m.2 + 1) else 0) * ψ = 0)

structure DefinableFieldElements : Prop where
  el {Γ : GaussianRayAgreement} {C} {D : Γ.P → ℕ} {y} : UniformlyFilteredDefinable Γ C → ShiftChainCondition D → IsDefinableFamily Γ (fun _ => Bool × ℕ × ℕ) y →
    definableFunctionFamily Γ C fun π x => (C π x).rationalEval (D π) (y π x)
  eq {Γ C φ ψ} : UniformlyFilteredDefinable Γ C → definableFunctionFamily Γ C φ → definableFunctionFamily Γ C ψ → UniformlyDefinable Γ fun π x => φ π x = ψ π x
  const {Γ C a} : UniformlyFilteredDefinable Γ C → IsDefinableValue Γ a → definableFunctionFamily Γ C fun π x => algebraMap ℂ _ (a π x)
  gen {Γ : GaussianRayAgreement} {C} (j : Γ.P → Fin 2) : UniformlyFilteredDefinable Γ C → definableFunctionFamily Γ C fun π x => (C π x).z (j π)
  add {Γ C φ ψ} : UniformlyFilteredDefinable Γ C → definableFunctionFamily Γ C φ → definableFunctionFamily Γ C ψ → definableFunctionFamily Γ C fun π x => φ π x + ψ π x
  mul {Γ C φ ψ} : UniformlyFilteredDefinable Γ C → definableFunctionFamily Γ C φ → definableFunctionFamily Γ C ψ → definableFunctionFamily Γ C fun π x => φ π x * ψ π x
  inv {Γ C φ} : UniformlyFilteredDefinable Γ C → definableFunctionFamily Γ C φ → definableFunctionFamily Γ C fun π x => (φ π x)⁻¹
  graph {Γ : GaussianRayAgreement} {C} {φ : ∀ π x, (C π x).K} {e : Γ.P → ℕ} : UniformlyFilteredDefinable Γ C → ShiftChainCondition e → (∀ π x, functionDegree ℂ (φ π x) ≤ e π) →
    (∀ (Γ' : GaussianRayAgreement) (ρ : Hom Γ' Γ) ψ, definableFunctionFamily Γ' (ρ.pullback5 C) ψ → UniformlyDefinable Γ' fun π x => ψ π x = φ (ρ.par π) (ρ.pt x)) →
      definableFunctionFamily Γ C φ
  ex {Γ : GaussianRayAgreement} {C} {W : Γ.P → Type} {R : ∀ π x, (W π → (C π x).K) → Prop} (e : Γ.P → ℕ) : UniformlyFilteredDefinable Γ C → ShiftChainCondition e →
    (∀ π x f, R π x f → ∃ f', (∀ w, functionDegree ℂ (f' w) ≤ e π) ∧ R π x f') → (∀ (Γ' : GaussianRayAgreement) (ρ : Hom Γ' Γ) f,
      uniformlyDefinableFunctions Γ' (ρ.pullback5 C) (fun π => W (ρ.par π)) f → UniformlyDefinable Γ' fun π x => R (ρ.par π) (ρ.pt x) (f π x)) →
        UniformlyDefinable Γ fun π x => ∃ f, R π x f

structure DefinableFieldArithmetic : Prop extends DefinableFieldElements where
  inverse4 {Γ C} : UniformlyFilteredDefinable Γ C → ∃ g : Γ.P → ℕ, ShiftChainCondition g ∧ ∀ π x, genus2 ℂ (C π x).K ≤ g π
  zero {Γ C} : UniformlyFilteredDefinable Γ C → definableFunctionFamily Γ C fun _ _ => 0
  one {Γ C} : UniformlyFilteredDefinable Γ C → definableFunctionFamily Γ C fun _ _ => 1
  nat {Γ : GaussianRayAgreement} {C} {n : Γ.P → ℕ} : UniformlyFilteredDefinable Γ C → ShiftChainCondition n → definableFunctionFamily Γ C fun π _ => n π
  sub {Γ C φ ψ} : UniformlyFilteredDefinable Γ C → definableFunctionFamily Γ C φ → definableFunctionFamily Γ C ψ → definableFunctionFamily Γ C fun π x => φ π x - ψ π x
  div {Γ C φ ψ} : UniformlyFilteredDefinable Γ C → definableFunctionFamily Γ C φ → definableFunctionFamily Γ C ψ → definableFunctionFamily Γ C fun π x => φ π x / ψ π x
  smul {Γ C a φ} : UniformlyFilteredDefinable Γ C → IsDefinableValue Γ a → definableFunctionFamily Γ C φ → definableFunctionFamily Γ C fun π x => a π x • φ π x
  pow {Γ : GaussianRayAgreement} {C φ} {n : Γ.P → ℕ} : UniformlyFilteredDefinable Γ C → definableFunctionFamily Γ C φ → ShiftChainCondition n → definableFunctionFamily Γ C fun π x => φ π x ^ n π
  zpow {Γ : GaussianRayAgreement} {C φ} {n : Γ.P → ℤ} : UniformlyFilteredDefinable Γ C → definableFunctionFamily Γ C φ → ShiftChainCondition n → definableFunctionFamily Γ C fun π x => φ π x ^ n π
  sum {Γ : GaussianRayAgreement} {C} {J : Γ.P → Type} [∀ π, Fintype (J π)] {φ} : UniformlyFilteredDefinable Γ C → IsAdmissible8 J → uniformlyDefinableFunctions Γ C J φ →
    definableFunctionFamily Γ C fun π x => ∑ j, φ π x j
  prod {Γ : GaussianRayAgreement} {C} {J : Γ.P → Type} [∀ π, Fintype (J π)] {φ} : UniformlyFilteredDefinable Γ C → IsAdmissible8 J → uniformlyDefinableFunctions Γ C J φ →
    definableFunctionFamily Γ C fun π x => ∏ j, φ π x j
  coordinateForm {Γ : GaussianRayAgreement} {C φ ψ y} {D : Γ.P → ℕ} : UniformlyFilteredDefinable Γ C → ShiftChainCondition D → definableFunctionFamily Γ C φ → definableFunctionFamily Γ C ψ → IsDefinableFamily Γ (fun _ => ℕ × ℕ) y →
    definableFunctionFamily Γ C fun π x => aeval ![φ π x, ψ π x] (coordinateForm (D π) (y π x))
  forallScalar {Γ : GaussianRayAgreement} {C} {R : ∀ π x, (C π x).K → Prop} (e : Γ.P → ℕ) : UniformlyFilteredDefinable Γ C → ShiftChainCondition e →
    (∀ π x f, R π x f → ∃ f', functionDegree ℂ f' ≤ e π ∧ R π x f') → (∀ (Γ' : GaussianRayAgreement) (ρ : Hom Γ' Γ) f,
      definableFunctionFamily Γ' (ρ.pullback5 C) f → UniformlyDefinable Γ' fun π x => R (ρ.par π) (ρ.pt x) (f π x)) → UniformlyDefinable Γ fun π x => ∃ f, R π x f
  existsScalar {Γ : GaussianRayAgreement} {C} {R : ∀ π x, (C π x).K → Prop} (e : Γ.P → ℕ) : UniformlyFilteredDefinable Γ C → ShiftChainCondition e →
    (∀ π x, (∀ f, functionDegree ℂ f ≤ e π → R π x f) → ∀ f, R π x f) → (∀ (Γ' : GaussianRayAgreement) (ρ : Hom Γ' Γ) f,
      definableFunctionFamily Γ' (ρ.pullback5 C) f → UniformlyDefinable Γ' fun π x => R (ρ.par π) (ρ.pt x) (f π x)) → UniformlyDefinable Γ fun π x => ∀ f, R π x f
  exists_dualising_nodal_derivation2 {Γ : GaussianRayAgreement} {C φ} {X : ∀ π x, Frame ℂ (C π x).K} : UniformlyFilteredDefinable Γ C → (definableFunctionFamily Γ C fun π x => (X π x).x) → definableFunctionFamily Γ C φ →
    definableFunctionFamily Γ C fun π x => (X π x).D (φ π x)
  shiftChain {Γ : GaussianRayAgreement} {C} {R : ∀ π x, Frame ℂ (C π x).K → Prop} (e : Γ.P → ℕ) : UniformlyFilteredDefinable Γ C → ShiftChainCondition e →
    (∀ π x X, R π x X → ∃ X', functionDegree ℂ X'.x ≤ e π ∧ R π x X') → (∀ (Γ' : GaussianRayAgreement) (ρ : Hom Γ' Γ)
      (X : ∀ π x, Frame ℂ (ρ.pullback5 C π x).K), (definableFunctionFamily Γ' (ρ.pullback5 C) fun π x => (X π x).x) →
        UniformlyDefinable Γ' fun π x => R (ρ.par π) (ρ.pt x) (X π x)) → UniformlyDefinable Γ fun π x => ∃ X, R π x X
  indep {Γ : GaussianRayAgreement} {C} {J : Γ.P → Type} {φ} : UniformlyFilteredDefinable Γ C → IsAdmissible8 J → uniformlyDefinableFunctions Γ C J φ →
    UniformlyDefinable Γ fun π x => LinearIndependent ℂ (φ π x)
  span {Γ : GaussianRayAgreement} {C} {J : Γ.P → Type} {φ ψ} : UniformlyFilteredDefinable Γ C → IsAdmissible8 J → uniformlyDefinableFunctions Γ C J φ → definableFunctionFamily Γ C ψ →
    UniformlyDefinable Γ fun π x => ψ π x ∈ Submodule.span ℂ (Set.range (φ π x))

structure DefinablePlaces : Prop where
  zero {Γ C Q φ} : UniformlyFilteredDefinable Γ C → definablePlaceFamily Γ C Q → definableFunctionFamily Γ C φ → UniformlyDefinable Γ fun π x => (Q π x).OrderAtLeast3 1 (φ π x)
  ex {Γ : GaussianRayAgreement} {C} {W : Γ.P → Type} {R : ∀ π x, (W π → Place5 ℂ (C π x).K) → Prop} : UniformlyFilteredDefinable Γ C → IsAdmissible8 W →
    (∀ (Γ' : GaussianRayAgreement) (ρ : Hom Γ' Γ) Q, uniformlyDefinablePlaces Γ' (ρ.pullback5 C) (fun π => W (ρ.par π)) Q →
      UniformlyDefinable Γ' fun π x => R (ρ.par π) (ρ.pt x) (Q π x)) → UniformlyDefinable Γ fun π x => ∃ Q, R π x Q

structure DefinablePlaceQuantifiers : Prop extends DefinablePlaces where
  forallScalar {Γ : GaussianRayAgreement} {C} {R : ∀ π x, Place5 ℂ (C π x).K → Prop} : UniformlyFilteredDefinable Γ C → (∀ (Γ' : GaussianRayAgreement) (ρ : Hom Γ' Γ) Q,
    definablePlaceFamily Γ' (ρ.pullback5 C) Q → UniformlyDefinable Γ' fun π x => R (ρ.par π) (ρ.pt x) (Q π x)) → UniformlyDefinable Γ fun π x => ∃ Q, R π x Q
  existsScalar {Γ : GaussianRayAgreement} {C} {R : ∀ π x, Place5 ℂ (C π x).K → Prop} : UniformlyFilteredDefinable Γ C → (∀ (Γ' : GaussianRayAgreement) (ρ : Hom Γ' Γ) Q,
    definablePlaceFamily Γ' (ρ.pullback5 C) Q → UniformlyDefinable Γ' fun π x => R (ρ.par π) (ρ.pt x) (Q π x)) → UniformlyDefinable Γ fun π x => ∀ Q, R π x Q
  eq {Γ C Q Q'} : UniformlyFilteredDefinable Γ C → definablePlaceFamily Γ C Q → definablePlaceFamily Γ C Q' → UniformlyDefinable Γ fun π x => Q π x = Q' π x
  val {Γ C Q φ} : UniformlyFilteredDefinable Γ C → definablePlaceFamily Γ C Q → definableFunctionFamily Γ C φ → IsDefinableValue Γ fun π x => (Q π x).val (φ π x)
  param {Γ C Q φ} : UniformlyFilteredDefinable Γ C → definablePlaceFamily Γ C Q → definableFunctionFamily Γ C φ → UniformlyDefinable Γ fun π x => (Q π x).order3 (φ π x) = 1
  ge {Γ : GaussianRayAgreement} {C Q φ} {n : Γ.P → ℤ} : UniformlyFilteredDefinable Γ C → ShiftChainCondition n → definablePlaceFamily Γ C Q → definableFunctionFamily Γ C φ →
    UniformlyDefinable Γ fun π x => (Q π x).OrderAtLeast3 (n π) (φ π x)
  pull_le {Γ : GaussianRayAgreement} {C φ} {e : Γ.P → ℕ} : UniformlyFilteredDefinable Γ C → ShiftChainCondition e → definableFunctionFamily Γ C φ → UniformlyDefinable Γ fun π x => functionDegree ℂ (φ π x) ≤ e π
  hRootBound2 {Γ : GaussianRayAgreement} {C Q} {X : ∀ π x, Frame ℂ (C π x).K} : UniformlyFilteredDefinable Γ C → (definableFunctionFamily Γ C fun π x => (X π x).x) → definablePlaceFamily Γ C Q →
    UniformlyDefinable Γ fun π x => (X π x).K (Q π x) = 0
  form {Γ : GaussianRayAgreement} {C φ} {X : ∀ π x, Frame ℂ (C π x).K} {w : Γ.P → ℕ} : UniformlyFilteredDefinable Γ C → (definableFunctionFamily Γ C fun π x => (X π x).x) →
    ShiftChainCondition w → definableFunctionFamily Γ C φ → UniformlyDefinable Γ fun π x => φ π x ∈ (X π x).R (w π) 0
  forms2 {Γ : GaussianRayAgreement} {C} {J : Γ.P → Type} {φ} {X : ∀ π x, Frame ℂ (C π x).K} {w : Γ.P → ℕ} : UniformlyFilteredDefinable Γ C →
    (definableFunctionFamily Γ C fun π x => (X π x).x) → ShiftChainCondition w → IsAdmissible8 J → uniformlyDefinableFunctions Γ C J φ →
      UniformlyDefinable Γ fun π x => Submodule.span ℂ (Set.range (φ π x)) = (X π x).R (w π) 0
  genus2 {Γ : GaussianRayAgreement} {C} {g : Γ.P → ℕ} : UniformlyFilteredDefinable Γ C → ShiftChainCondition g → UniformlyDefinable Γ fun π x => genus2 ℂ (C π x).K = g π
  fiberSum {Γ : GaussianRayAgreement} {C φ} {ψ : ∀ π x, Place5 ℂ (C π x).K → ℂ} : UniformlyFilteredDefinable Γ C → definableFunctionFamily Γ C φ → (∀ π x, φ π x ≠ 0) →
    (∀ (Γ' : GaussianRayAgreement) (ρ : Hom Γ' Γ) Q, definablePlaceFamily Γ' (ρ.pullback5 C) Q → IsDefinableValue Γ' fun π x => ψ (ρ.par π) (ρ.pt x) (Q π x)) →
      IsDefinableValue Γ fun π x => ∑ᶠ (y : Place5 ℂ (C π x).K) (_ : y.OrderAtLeast3 1 (φ π x)), ψ π x y

def IsUniformCurveRelation (Γ : GaussianRayAgreement) (R : ∀ π, Γ.X π → PlaneCurveField → Prop) : Prop := ∀ (Γ' : GaussianRayAgreement) (ρ : Hom Γ' Γ) C, UniformlyFilteredDefinable Γ' C →
  UniformlyDefinable Γ' fun π x => R (ρ.par π) (ρ.pt x) (C π x)

structure DefinableCurveFamilies : Prop where
  ex {Γ : GaussianRayAgreement} {R} {n : Γ.P → ℕ} : ShiftChainCondition n → IsUniformCurveRelation Γ R → UniformlyDefinable Γ fun π x => ∃ C : PlaneCurveField, C.HasBoundedRelation3 (n π) ∧ R π x C
  list (G : MvPolynomial (Fin 2) ℂ) : G ≠ 0 → ∃ (m : ℕ) (T : Fin m → PlaneCurveField), ∀ C : PlaneCurveField, aeval C.z G = 0 →
    ∃ i, ∀ Γ R, IsUniformCurveRelation Γ R → ∀ π x, R π x C ↔ R π x (T i)
  all {P : Type} [HasSize P] {n : P → ℕ} : ShiftChainCondition n → ∃ (Γ : GaussianRayAgreement) (ρ : Hom Γ (.base_proof P)) (C : _), UniformlyFilteredDefinable Γ C ∧
    ∃ s : P → Γ.P, ShiftChainCondition s ∧ (∀ π, ρ.par (s π) = π) ∧ ∀ π (C₀ : PlaneCurveField), C₀.HasBoundedRelation3 (n π) → ∃ x : Γ.X (s π), C _ x = C₀

def DegreeAxiomsStatement : Prop := FunctionFieldInputs → degreeAxiomsHold
def FrameAxiomsStatement : Prop := FunctionFieldInputs → degreeAxiomsHold → frameDifferentialAxiomsHold
def PlaneModelBoundsStatement : Prop := FunctionFieldInputs → degreeAxiomsHold → planeModelDegreeBounds
def PlaneCurveFactsStatement : Prop := FunctionFieldInputs → DefinableLogic → DefinableComplexFunctions → PlaneCurveCoordinateFacts
def DegreeCompatibleStatement : Prop := FunctionFieldInputs → degreeAxiomsHold → planeModelDegreeBounds → PlaneCurveCoordinateFacts → FiltrationDegreeBounds
def minimalVectorStep : Prop := FunctionFieldInputs → degreeAxiomsHold → PlaneCurveCoordinateFacts → CommonZeroAndDerivativeCriterion
def DefinableElementsStatement : Prop := DefinableLogic → DefinableComplexFunctions → degreeAxiomsHold → planeModelDegreeBounds → PlaneCurveCoordinateFacts → FiltrationDegreeBounds → DefinableFieldElements
def DefinableArithmeticStatement : Prop := FunctionFieldInputs → DefinableLogic → DefinableComplexFunctions → degreeAxiomsHold → frameDifferentialAxiomsHold → planeModelDegreeBounds → CommonZeroAndDerivativeCriterion → DefinableFieldElements → DefinableFieldArithmetic
def DefinablePlacesStatement : Prop := FunctionFieldInputs → DefinableLogic → DefinableComplexFunctions → degreeAxiomsHold → frameDifferentialAxiomsHold → FiltrationDegreeBounds → CommonZeroAndDerivativeCriterion → DefinableFieldArithmetic → DefinablePlaces
def PlaceQuantifiersStatement : Prop := FunctionFieldInputs → DefinableLogic → DefinableComplexFunctions → degreeAxiomsHold → frameDifferentialAxiomsHold → planeModelDegreeBounds → DefinableFieldArithmetic → DefinablePlaces → DefinablePlaceQuantifiers
def CurveFamiliesStatement : Prop := DefinableLogic → DefinableComplexFunctions → PlaneCurveCoordinateFacts → DefinableCurveFamilies

end ArithmeticCore.Vojta
