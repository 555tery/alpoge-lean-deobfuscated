/- Reading edition
Proves monotonicity of arithmetic and geometric corollaries under enlarged bounds and
establishes computability of several sums involving selected tuple coordinates.
-/

module
public import P.Consequences.F.FourPointHeightEstimateAssembly

@[expose] public section

namespace ArithmeticResults.HomogeneousMap

open NumberField ArithmeticCore.V.Vojta

variable {B B' : ℕ → ℕ} {b b' : ℕ}

theorem EventualConsecutiveSquares.mono (h : EventualConsecutiveSquares b) (hb : b ≤ b') : EventualConsecutiveSquares b' :=
  fun M hM => h M (hb.trans hM)

theorem MonicPowerfulValueObstruction.mono (h : MonicPowerfulValueObstruction B) (hB : ∀ g, B g ≤ B' g) :
    MonicPowerfulValueObstruction B' :=
  fun r hr f h₁ h₂ h₃ h₄ => h r hr f h₁ h₂ h₃ fun i hi => h₄ i (hi.trans_le (hB r))

theorem MonicPowerValueRigidity.mono (h : MonicPowerValueRigidity B) (hB : ∀ g, B g ≤ B' g) :
    MonicPowerValueRigidity B' :=
  fun r hr f h₁ h₂ h₃ => h r hr f h₁ h₂ fun i hi => h₃ i (hi.trans_le (hB r))

theorem SeparableSquareValueObstruction.mono (h : SeparableSquareValueObstruction B) (hB : ∀ g, B g ≤ B' g) :
    SeparableSquareValueObstruction B' :=
  fun r hr f h₁ h₂ h₃ => h r hr f h₁ h₂ fun i hi => h₃ i (hi.trans_le (hB r))

theorem NonsquareValueObstruction.mono (h : NonsquareValueObstruction B) (hB : ∀ g, B g ≤ B' g) :
    NonsquareValueObstruction B' :=
  fun r f h₁ h₂ h₃ => h r f h₁ h₂ fun i hi => h₃ i (hi.trans_le (hB r))

theorem CubicSquareProgressionObstruction.mono (h : CubicSquareProgressionObstruction b) (hb : b ≤ b') :
    CubicSquareProgressionObstruction b' :=
  fun g h₁ h₂ a c hc h₃ => h g h₁ h₂ a c hc fun i hi => h₃ i (hi.trans_le hb)

section Field

variable {F : Type} [Field F] [NumberField F] {g : ℕ}

theorem EventualPrimitivePrimeBound.mono (h : EventualPrimitivePrimeBound F g b) (hb : b ≤ b') : EventualPrimitivePrimeBound F g b' :=
  fun d f α β h₁ h₂ h₃ h₄ h₅ h₆ n hn => h d f α β h₁ h₂ h₃ h₄ h₅ h₆ n (hb.trans hn)

theorem EventualSimplePrimitivePrimeBound.mono (h : EventualSimplePrimitivePrimeBound F g b) (hb : b ≤ b') :
    EventualSimplePrimitivePrimeBound F g b' :=
  fun d f α β h₁ h₂ h₃ h₄ h₅ h₆ n hn => h d f α β h₁ h₂ h₃ h₄ h₅ h₆ n (hb.trans hn)

theorem FixedFieldPrimitivePrimeBound.mono (h : FixedFieldPrimitivePrimeBound F B) (hB : ∀ g, B g ≤ B' g) :
    FixedFieldPrimitivePrimeBound F B' := fun g hg => (h g hg).mono (hB g)

theorem FixedFieldSimplePrimitiveBound.mono (h : FixedFieldSimplePrimitiveBound F B)
    (hB : ∀ g, B g ≤ B' g) : FixedFieldSimplePrimitiveBound F B' := fun g hg => (h g hg).mono (hB g)

end Field

theorem UniformOrbitPrimeBounds.mono (h : UniformOrbitPrimeBounds B)
    (hB : ∀ g, B g ≤ B' g) : UniformOrbitPrimeBounds B' :=
  fun g F _ _ hF => ⟨(h g F hF).1.mono (hB g), (h g F hF).2.mono (hB g)⟩

theorem IntegerOrbitPrimitivePrimeBound.mono (h : IntegerOrbitPrimitivePrimeBound B)
    (hB : ∀ g, B g ≤ B' g) : IntegerOrbitPrimitivePrimeBound B' :=
  fun g f α h₁ h₂ h₃ h₄ n hn => h g f α h₁ h₂ h₃ h₄ n ((hB g).trans hn)

theorem BoundedDistancesTo.mono {α : Type} [PseudoMetricSpace α] {n : ℕ} {T : Set α} {p : Fin n → α}
    (h : BoundedDistancesTo b T p) (hb : b ≤ b') : BoundedDistancesTo b' T p :=
  fun z hz i => (h z hz i).mono hb

theorem LineDistancePropagation.mono (h : LineDistancePropagation B) (hB : ∀ g, B g ≤ B' g) : LineDistancePropagation B' :=
  fun g S hS a b c hab u w h₁ h₂ h₃ h₄ => (h g S hS a b c hab u w h₁ h₂ h₃ h₄).mono (hB g)

theorem CircleDistancePropagation.mono (h : CircleDistancePropagation B) (hB : ∀ g, B g ≤ B' g) :
    CircleDistancePropagation B' :=
  fun g S hS c r hr u w h₁ h₂ h₃ h₄ => (h g S hS c r hr u w h₁ h₂ h₃ h₄).mono (hB g)

theorem DistancesBoundedOffLineOrCircle.mono (h : DistancesBoundedOffLineOrCircle B) (hB : ∀ g, B g ≤ B' g) :
    DistancesBoundedOffLineOrCircle B' :=
  fun g S p hp => (h g S p hp).imp (·.mono (hB g))
    fun ⟨Γ, h₁, h₂, h₃⟩ => ⟨Γ, h₁, h₂, h₃.mono (hB g)⟩

theorem FewOutliersOrBoundedDistances.mono (h : FewOutliersOrBoundedDistances B) (hB : ∀ g, B g ≤ B' g) :
    FewOutliersOrBoundedDistances B' := fun g S p hp => (h g S p hp).imp_right (·.mono (hB g))

theorem BoundedOutliersOrBoundedDistances.mono (h : BoundedOutliersOrBoundedDistances B) (hB : ∀ g, B g ≤ B' g) :
    BoundedOutliersOrBoundedDistances B' :=
  fun g S p hp => (h g S p hp).imp (fun ⟨Γ, h₁, h₂, h₃⟩ => ⟨Γ, h₁, h₂, h₃.mono (hB g)⟩)
    (·.mono (hB g))

theorem FewOutliersOrBoundedCardinality.mono (h : FewOutliersOrBoundedCardinality B) (hB : ∀ g, B g ≤ B' g) :
    FewOutliersOrBoundedCardinality B' :=
  fun g S p hp => (h g S p hp).imp_right (·.trans (by exact_mod_cast hB g))

theorem BoundedDegreeVanishingPolynomial.mono (h : BoundedDegreeVanishingPolynomial B) (hB : ∀ g, B g ≤ B' g) :
    BoundedDegreeVanishingPolynomial B' :=
  fun g S p hp => (h g S p hp).imp fun _ hP => ⟨hP.1, hP.2.1.trans (hB g), hP.2.2⟩

theorem UniformPorosityBound.mono (h : UniformPorosityBound B) (hB : ∀ g, B g ≤ B' g) :
    UniformPorosityBound B' := by
  intro g S p hp x ρ hρ
  obtain ⟨y, hy⟩ := h g S p hp x ρ hρ
  refine ⟨y, (Metric.ball_subset_ball ?_).trans hy⟩
  gcongr
  exact hB g

theorem RationalFourPointExceptionalBound.mono (h : RationalFourPointExceptionalBound B) (hB : ∀ g, B g ≤ B' g) :
    RationalFourPointExceptionalBound B' :=
  fun g P h₁ h₂ x y h₃ => exceptional_mono (h g P h₁ h₂ x y h₃) (hB g)

theorem RealFourPointExceptionalBound.mono (h : RealFourPointExceptionalBound B) (hB : ∀ g, B g ≤ B' g) :
    RealFourPointExceptionalBound B' :=
  fun g P h₁ h₂ h₃ x y h₄ => exceptional_mono (h g P h₁ h₂ h₃ x y h₄) (hB g)

theorem UnitSquareExceptionalBound.mono (h : UnitSquareExceptionalBound b) (hb : b ≤ b') :
    UnitSquareExceptionalBound b' :=
  fun x y h₁ h₂ h₃ h₄ => exceptional_mono (h x y h₁ h₂ h₃ h₄) hb

theorem computable_skip_third {K : ℕ → ℕ → ℕ → ℕ}
    (hK : Computable fun p : ℕ × ℕ × ℕ => K p.1 p.2.1 p.2.2) :
    Computable fun p : ℕ × ℕ × ℕ × ℕ => K p.1 p.2.1 p.2.2.2 :=
  (hK.comp (Computable.fst.pair ((Computable.fst.comp Computable.snd).pair
    (Computable.snd.comp (Computable.snd.comp Computable.snd))))).of_eq fun _ => rfl

theorem computable_add_skip_third {A : ℕ → ℕ → ℕ → ℕ → ℕ} {K : ℕ → ℕ → ℕ → ℕ}
    (hA : Computable fun p : ℕ × ℕ × ℕ × ℕ => A p.1 p.2.1 p.2.2.1 p.2.2.2)
    (hK : Computable fun p : ℕ × ℕ × ℕ => K p.1 p.2.1 p.2.2) :
    Computable fun p : ℕ × ℕ × ℕ × ℕ => A p.1 p.2.1 p.2.2.1 p.2.2.2 + K p.1 p.2.1 p.2.2.2 :=
  Primrec.nat_add.to_comp.comp hA (computable_skip_third hK)

theorem computable_add_first_first_third {C : ℕ → ℕ → ℕ} (hB : Computable B) (hC : Computable₂ C) :
    Computable fun p : ℕ × ℕ × ℕ × ℕ => B p.1 + C p.1 p.2.2.1 :=
  Primrec.nat_add.to_comp.comp (hB.comp Computable.fst)
    (hC.comp Computable.fst (Computable.fst.comp (Computable.snd.comp Computable.snd)))

end ArithmeticResults.HomogeneousMap
