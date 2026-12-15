/- Reading edition
Defines graded tensor families, their restriction and contraction operations, and
valuations with compatibility conditions and logarithmic bounds for auxiliary labels.
-/

module

public import P.Auxiliary.T.TensorDegenerationAndColorConstraints

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation
variable {B Z W V Z' W' V' A M P : Type} {X X' : V → Type}

@[reducible] def sumFamily (X : V → Type) (Y : A → Type) : V ⊕ A → Type
  | .inl v => X v
  | .inr a => Y a

instance (X : V → Type) (Y : A → Type) [∀ v, Fintype (X v)] [∀ a, Fintype (Y a)] : ∀ p, Fintype (sumFamily X Y p)
  | .inl v => inferInstanceAs (Fintype (X v))
  | .inr a => inferInstanceAs (Fintype (Y a))

abbrev StructuralData (B Z W V : Type) (X : V → Type) : Type := (B → Z) → (B → W) → (∀ v, X v) → ℚ

namespace StructuralData

def trivialGrading (B : Type) (T : (∀ v, X v) → ℚ) : StructuralData B Unit Unit V X := fun _ _ => T

def tensor2 (S : StructuralData B Z W V X) (T : StructuralData B Z' W' V X') : StructuralData B (Z × Z')
    (W × W') V fun v => X v × X' v := fun z w =>
  AuxiliaryTheory.tensor2 (S (fun b => (z b).1) fun b => (w b).1) (T (fun b => (z b).2) fun b => (w b).2)

def scale2 (n : ℕ) (T : StructuralData B Z W V X) : StructuralData B (Fin n → Z) (Fin n → W) V fun v => Fin n → X v :=
  fun z w x =>
  ∏ i, T (fun b => z b i) (fun b => w b i) fun v => x v i

def push (h : V → V') (T : StructuralData B Z W V X) : StructuralData B Z W V' fun _ => ∀ v, X v :=
  fun z w => AuxiliaryTheory.push h (T z w)

def RatRestricts [Fintype V] [DecidableEq V] [∀ v, Fintype (X' v)] (S : StructuralData B Z W V X) (T :
    StructuralData B Z W V X') : Prop :=
  ∃ L : ∀ v, X v → X' v → ℚ, ∀ z w x, S z w x = localApply L (T z w) x

def ForwardStep [Fintype B] [DecidableEq B] [Fintype Z] (S : StructuralData B Z' W' V X) (T : StructuralData B Z W V X) : Prop :=
  ∃ (f : B → Z → Z') (κ : B → Z → W' → W) (c : B → Z → W' → ℚ), ∀ z' w' x, S z' w' x = open Classical in
    ∑ z : B → Z, if ∀ b, f b (z b) = z' b then
      (∏ b, c b (z b) (w' b)) * T z (fun b => κ b (z b) (w' b)) x else 0

def weightedContraction [Fintype B] [DecidableEq B] [Fintype Z] (T : StructuralData B Z W V X) (u : B → Z → W) (θ : B → Z → ℚ)
    (x : ∀ v, X v) : ℚ :=
  ∑ z : B → Z, (∏ b, θ b (z b)) * T z (fun b => u b (z b)) x

def exposeGrades [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] (T : StructuralData B Z W V X) (node : A → B)
    (x : ∀ p, sumFamily X (fun _ : A => Z × W) p) : ℚ :=
  open Classical in
  ∑ z : B → Z, ∑ w : B → W,
    if ∀ a, x (.inr a) = (z (node a), w (node a)) then T z w fun v => x (.inl v) else 0

def binaryCopy (b : B) (A : Type) : StructuralData B Bool Unit A fun _ => Bool := fun z _ x =>
  open Classical in if (∀ b', b' ≠ b → z b' = false) ∧ ∀ a, x a = z b then 1 else 0

def attachLabels (T : StructuralData B Z W V X) (node : A → B) (choices : B → Finset M) :
    StructuralData B (Z × M) W (V ⊕ A) (sumFamily X fun _ => M) :=
  fun z w x => open Classical in
    if (∀ b, (z b).2 ∈ choices b) ∧ ∀ a, x (.inr a) = (z (node a)).2 then
      T (fun b => (z b).1) w fun v => x (.inl v) else 0

end StructuralData

def contractFibers {P₀ J : Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype J] (y : V → P₀ ⊕ J)
    (φ : J → (∀ v, X v) → ℚ) (S : (∀ v, X v) → ℚ) (x : ∀ v, X v) : ℚ :=
  open Classical in
  ∑ x' : ∀ v, X v, if ∀ v, (y v).isLeft → x' v = x v then (∏ j, φ j x') * S x' else 0

def DependsOnFibers {P₀ J : Type} (y : V → P₀ ⊕ J) (φ : J → (∀ v, X v) → ℚ) : Prop :=
  ∀ j x x', (∀ v, y v = .inr j → x v = x' v) → φ j x = φ j x'

structure GradedValuation (P B : Type) [Fintype B] [DecidableEq B] (G : ℝ) where
  val : ∀ {Z W V : Type} {X : V → Type} [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
    [∀ v, Fintype (X v)],
    StructuralData B Z W V X → (V → P) → ℝ
  zero : ∀ {Z W V : Type} {X : V → Type} [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
    [∀ v, Fintype (X v)] (y : V → P),
    val (0 : StructuralData B Z W V X) y = 0
  res : ∀ {Z W V : Type} {X X' : V → Type} [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
    [∀ v, Fintype (X v)] [∀ v, Fintype (X' v)]
    {S : StructuralData B Z W V X} {T : StructuralData B Z W V X'} (y : V → P), S.RatRestricts T → S ≠ 0 → val S y ≤ val T y
  step : ∀ {Z W Z' W' V : Type} {X : V → Type} [Fintype Z] [Fintype W] [Fintype Z'] [Fintype W'] [Fintype V]
    [DecidableEq V] [∀ v, Fintype (X v)]
    {S : StructuralData B Z' W' V X} {T : StructuralData B Z W V X} (y : V → P), S.ForwardStep T → S ≠ 0 → val S y ≤ val T y
  mul : ∀ {Z W Z' W' V : Type} {X X' : V → Type} [Fintype Z] [Fintype W] [Fintype Z'] [Fintype W'] [Fintype V]
    [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X' v)]
    {S : StructuralData B Z W V X} {T : StructuralData B Z' W' V X'} (y : V → P), S ≠ 0 → T ≠ 0 →
    val (S.tensor2 T) y = val S y + val T y
  push : ∀ {Z W V V' : Type} {X : V → Type} [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V] [Fintype V']
    [DecidableEq V'] [∀ v, Fintype (X v)]
    (h : V → V') {T : StructuralData B Z W V X} (y : V' → P), T ≠ 0 → val (T.push h) y = val T (y ∘ h)
  preservesRelation2 : ∀ {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ)
    (y : V → P), (∀ u v, y u = y v) → val (StructuralData.trivialGrading B T) y = 0
  add : ∀ {Z W V : Type} {X : V → Type} [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
    [∀ v, Fintype (X v)]
    {S T : StructuralData B Z W V X} (y : V → P), S ≠ 0 → T ≠ 0 → S + T ≠ 0 →
    Real.exp (val (S + T) y / G) ≤ Real.exp (val S y / G) + Real.exp (val T y / G)

variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [Fintype A] [DecidableEq A] [Fintype M] {G : ℝ}

namespace GradedValuation
variable (ψ : GradedValuation P B G)

def I (b : B) (pos : A → P) : ℝ := ψ.val (StructuralData.binaryCopy b A) pos / Real.log 2

def ExtendsTensorValuation {P₀ Q : Type} (F : TensorValuation Q) (ι : P₀ → Q) (e : P₀ → P) : Prop :=
  ∀ {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ)
    (y : V → P₀),
    ψ.val (StructuralData.trivialGrading B T) (e ∘ y) = F.val (mkLabeled T (ι ∘ y))

def comap2 {P' : Type} (f : P' → P) : GradedValuation P' B G where
  val T y := ψ.val T (f ∘ y)
  zero _ := ψ.zero _
  res _ := ψ.res _
  step _ := ψ.step _
  mul _ := ψ.mul _
  push h _ _ := ψ.push h _
  preservesRelation2 T _ h := ψ.preservesRelation2 T _ fun u v => congrArg f (h u v)
  add _ := ψ.add _

end GradedValuation

def HasLabelCostBound {Q : Type} (F : TensorValuation Q) (T : StructuralData B Z W V X) (y : V → Q) (node : A → B) (pos : A → Q) (s : ℝ)
    (r : B → ℝ) : Prop :=
  ∀ (M : Type) [Fintype M] (choices : B → Finset M) (u : B → Z × M → W) (θ : B → Z × M → ℚ),
    (T.attachLabels node choices).weightedContraction u θ ≠ 0 →
    F.val (mkLabeled ((T.attachLabels node choices).weightedContraction u θ) (Sum.elim y pos)) ≤ s + ∑ b, r b * Real.log (choices b).card

end AuxiliaryTheory.PlanarValuation
