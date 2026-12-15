import RationalAbc.LocalEstimate.CoefficientPolynomial
import RationalAbc.LocalEstimate.Parameters

/-!
# The pairing vanishes along a constraint tree

The lifted subspaces follow the lattice operations in the tree. The
polynomial constraints reverse them. At a join the vector can be split
into two summands, and at a meet the polynomial can be split instead.

We keep the two lift bounds as hypotheses. The action on a point and the
space associated to a weight cutoff enter in different ways.
-/

open MvPolynomial
open RationalAbcReading.Auxiliary RationalAbcReading.WeightedPoint
open RationalAbcReading.Certificates renaming PrimeFieldClosure → ResidueField
open RationalAbcReading.WeightedCount.Support
open scoped NNReal

noncomputable section

namespace RationalAbcReading.LocalEstimate

namespace LatticeExpression
variable {α : Type}

-- Project 11 · P.M41727 · lines 22–25
def eval {L : Type*} [Lattice L] (f : α → L) : LatticeExpression α → L
  | atom a => f a
  | sup x y => x.eval f ⊔ y.eval f
  | inf x y => x.eval f ⊓ y.eval f

-- Project 11 · P.M41727 · lines 31–34
def everyAtom (q : α → Prop) : LatticeExpression α → Prop
  | atom a => q a
  | sup x y => x.everyAtom q ∧ y.everyAtom q
  | inf x y => x.everyAtom q ∧ y.everyAtom q

end LatticeExpression

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
  {W : Type} [AddCommGroup W] [Module (ResidueField p) W]
  {A : Subalgebra (ResidueField p) (Module.End (ResidueField p) W)}
  {Z : ProjectionData p dep A} {h : ℕ}

-- Project 11 · P.M31216 · lines 111–113
def admissible : Constraint ι (ι → ℤ) → Prop
  | .atPoint _ T _ => T.Nonempty
  | .weightCut ω _ => ∀ l, ω l ≤ 1

-- Project 11 · P.M31216 · lines 106–110 · adapted
-- O is the lifted error space and Cspace supplies the weight-cut subspaces.
def ProjectionData.liftConstraint (Z : ProjectionData p dep A) (P : BoxParameters)
    (E : (ι → ℤ) → WittCoordinatePolynomial (ResidueField p) dep)
    (O : Submodule (ResidueField p) (Unit → W))
    (Cspace : (ι → ℝ≥0) → ℝ → Submodule (ResidueField p) (Unit → W)) :
    Constraint ι (ι → ℤ) → Submodule (ResidueField p) (Unit → W)
  | .atPoint z T θ =>
      (Z.gridSpace {t | ∑ β ∈ coordinatesOver dep T,
        (gridCoordinateWeight p t β - P.Δ + 6) ≤ θ * P.N}).map
          (LinearMap.compLeft (Z.action (E z)).1 Unit) ⊔ O
  | .weightCut ω γ => Cspace ω γ

variable {π : ∀ N : ℝ, WittCoordinatePolynomial (ResidueField p) dep →ₗ[ResidueField p]
    TruncatedDual p dep (ResidueField p) N}
  {E : (ι → ℤ) → WittCoordinatePolynomial (ResidueField p) dep}

-- Project 11 · P.M79791 · lines 234–308 · adapted
theorem pair_constraints_eq_zero {P : BoxParameters}
    {O : Submodule (ResidueField p) (Unit → W)}
    {Cspace : (ι → ℝ≥0) → ℝ → Submodule (ResidueField p) (Unit → W)}
    (hd : Duality p dep (ResidueField p) π E) (ρ : Z.Projections h)
    (f : Module.Dual (ResidueField p) W) {e : ℝ} (hNh : (1 - e) * P.N ≤ h) (hNp : (1 - e) * P.N ≤ p)
    (hO : O ≤ Z.gridSpace {t | (1 - e) * P.N ≤ gridWeight p 1 t})
    (hc : ∀ (ω : ι → ℝ≥0) (γ : ℝ), (∀ l, ω l ≤ 1) → Cspace ω γ ≤
      Z.gridSpace {t | (γ - e) * P.N ≤ gridWeight p (fun l => ω l) t ∨
        (1 - e) * P.N ≤ gridWeight p 1 t})
    (hT : ∀ T : Finset ι, ((coordinatesOver dep T).card : ℝ) * (P.Δ - 6) ≤ e * P.N)
    (K : LatticeExpression (Constraint ι (ι → ℤ))) :
    K.everyAtom admissible → ∀ x ∈ K.eval (Z.liftConstraint P E O Cspace),
    ∀ F (hF : F ∈ truncatedSpace p dep (ResidueField p) ((1 - e) * P.N)),
      F ∈ cutoffConstraints p dep P.N ((1 - e) * P.N) (K.map (adjustThreshold e)) →
        π _ (coefficientPolynomial ρ f (x ())) ⟨F, hF⟩ = 0 := by
  induction K with
  | atom l =>
    intro hK x hx F hF hConstraints
    cases l with
    | atPoint z T θ =>
      -- A lifted point vector splits into a translated grid vector and a high-weight error.
      have hx' : x ∈ ((Z.gridSpace {t | ∑ β ∈ coordinatesOver dep T, (gridCoordinateWeight p t β - P.Δ + 6) ≤
        θ * P.N}).map (LinearMap.compLeft (Z.action (E z)).1 Unit)) ⊔ O := hx
      obtain ⟨y, hy, o, ho, rfl⟩ := Submodule.mem_sup.1 hx'
      obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.1 hy
      have hLeaf : F ∈ translatedWeightAbove dep (ResidueField p)
          (integerWittPoint p (ResidueField p) z) (indicatorWeight T) ((θ + e) * P.N) ⊓
        weightBelow p dep (ResidueField p) 1 ((1 - e) * P.N) := hConstraints
      have hvanish := (Submodule.mem_inf.1 hLeaf).1
      change π _ (coefficientPolynomial ρ f ((Z.action (E z)).1 (w ()) + o ())) ⟨F, hF⟩ = 0
      rw [coefficientPolynomial_add, map_add, LinearMap.add_apply, pair_grid_eq_zero hd ρ f hNp (hO ho),
        LinearMap.zero_apply, add_zero, pair_action hd ρ f hNh hNp]
      refine point_pairing_eq_zero hd hNp z T _ ?_ hF hvanish
      refine coefficientPolynomial_support ρ f hw fun a t ht hat => ?_
      change dualWeight p (indicatorWeight T) a ≤ (θ + e) * P.N
      have ht' : ∑ β ∈ coordinatesOver dep T, (gridCoordinateWeight p t β - P.Δ + 6) ≤ θ * P.N := ht
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
        nsmul_eq_mul, nsmul_eq_mul] at ht'
      rw [hat, gridWeight_indicator]
      have hcardT := hT T
      rw [mul_sub] at hcardT
      rw [add_mul]
      linarith
    | weightCut ω γ =>
      -- The two grid bounds give the weight annihilator and the kernel, respectively.
      have hLeaf : F ∈ weightBelow p dep (ResidueField p) (fun l => (ω l : ℝ)) ((γ - e) * P.N) ⊓
        weightBelow p dep (ResidueField p) 1 ((1 - e) * P.N) := hConstraints
      have hCut := (Submodule.mem_inf.1 hLeaf).1
      have hg := coefficientPolynomial_support ρ f (hc ω γ hK hx) (Q := {a | (γ - e) * P.N ≤
        dualWeight p (fun l => (ω l : ℝ)) a} ∪ {a | (1 - e) * P.N ≤ dualWeight p 1 a}) fun a t ht hat => by
          rcases ht with ht | ht
          · exact Or.inl (show (γ - e) * P.N ≤ dualWeight p (fun l => (ω l : ℝ)) a by rw [hat]; exact ht)
          · exact Or.inr (show (1 - e) * P.N ≤ dualWeight p 1 a by rw [hat]; exact ht)
      rw [restrictSupport_eq_span, Set.image_union, Submodule.span_union, ← restrictSupport_eq_span,
        ← restrictSupport_eq_span] at hg
      obtain ⟨g, hg, g', hg', hgg⟩ := Submodule.mem_sup.1 hg
      have hKernel : π ((1 - e) * P.N) g' = 0 := by
        rw [← LinearMap.mem_ker, hd.ker _ hNp]
        exact hg'
      rw [← hgg, map_add, hKernel, add_zero]
      exact weight_pairing_eq_zero hd hNp _ (fun l => (ω l).2) _ hg hF hCut
  | sup x y ihx ihy =>
    -- Split the vector for a sum of lifted spaces.
    intro hK v hv F hF hConstraints
    have hv' : v ∈ (x.eval (Z.liftConstraint P E O Cspace)) ⊔ (y.eval (Z.liftConstraint P E O Cspace)) := hv
    have hLeaf : F ∈ cutoffConstraints p dep P.N ((1 - e) * P.N) (x.map (adjustThreshold e)) ⊓
      cutoffConstraints p dep P.N ((1 - e) * P.N) (y.map (adjustThreshold e)) := hConstraints
    obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := Submodule.mem_sup.1 hv'
    change π _ (coefficientPolynomial ρ f (v₁ () + v₂ ())) ⟨F, hF⟩ = 0
    rw [coefficientPolynomial_add, map_add, LinearMap.add_apply,
      ihx hK.1 v₁ hv₁ F hF (Submodule.mem_inf.1 hLeaf).1,
      ihy hK.2 v₂ hv₂ F hF (Submodule.mem_inf.1 hLeaf).2, add_zero]
  | inf x y ihx ihy =>
    -- In the opposite direction it is the polynomial that splits.
    intro hK v hv F hF hConstraints
    have hv' : v ∈ (x.eval (Z.liftConstraint P E O Cspace)) ⊓ (y.eval (Z.liftConstraint P E O Cspace)) := hv
    have hLeaf : F ∈ cutoffConstraints p dep P.N ((1 - e) * P.N) (x.map (adjustThreshold e)) ⊔
      cutoffConstraints p dep P.N ((1 - e) * P.N) (y.map (adjustThreshold e)) := hConstraints
    obtain ⟨F₁, hF₁, F₂, hF₂, rfl⟩ := Submodule.mem_sup.1 hLeaf
    have h₁ := cutoffConstraints_le _ _ _ hF₁
    have h₂ := cutoffConstraints_le _ _ _ hF₂
    rw [show (⟨F₁ + F₂, hF⟩ : truncatedSpace p dep (ResidueField p) ((1 - e) * P.N)) = ⟨F₁, h₁⟩ + ⟨F₂, h₂⟩ from rfl,
      map_add, ihx hK.1 v (Submodule.mem_inf.1 hv').1 F₁ h₁ hF₁,
      ihy hK.2 v (Submodule.mem_inf.1 hv').2 F₂ h₂ hF₂, add_zero]


end RationalAbcReading.LocalEstimate
