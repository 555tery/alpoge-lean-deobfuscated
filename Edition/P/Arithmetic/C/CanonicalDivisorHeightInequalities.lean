/- Reading edition
States height inequalities outside proper closed subsets for canonical, big and normal
crossings divisors, varying the degree restriction, local contributions and discriminant
error.
-/

module
public import P.Arithmetic.S.SmoothProperVarietiesAndHeights

@[expose] public section

namespace ArithmeticCore.Complete2
open NumberField Module TopologicalSpace

def boundedDegreeLocalHeightBound : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : Variety2 k) (K A : V.Divisor2) (p : ℕ) (D : Fin p → V.Divisor2),
    K.IsCanonical2 → A.IsBig2 → (∀ i, (D i).IsNormalCrossings2) → ∀ (r : ℕ) (ε : ℝ), 0 < ε →
  ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ ∀ (lK2 hLocPair8 : V.LocalHeight2) (onePlusLogAbsDiscriminant : Fin p → V.LocalHeight2),
    K.IsWeilFunction2 lK2 → A.IsWeilFunction2 hLocPair8 → (∀ i, (D i).IsWeilFunction2 (onePlusLogAbsDiscriminant i)) →
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank k F ≤ r → ∀ P : V.RationalPoint2 F, P.pt ∉ Z →
    ∀ (T : Finset (IndexSet F)) (j : T → Fin p),
      lK2.height2 P + (∑ w : T, (onePlusLogAbsDiscriminant (j w) F P w - w.1.logNorm2)) / finrank k F ≤ relLogDiscriminant k F + ε * hLocPair8.height2 P + C

def uniformExceptionalLocalHeightBound : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : Variety2 k) (K A : V.Divisor2) (p : ℕ) (D : Fin p → V.Divisor2),
    K.IsCanonical2 → A.IsBig2 → (∀ i, (D i).IsNormalCrossings2) → ∀ ε : ℝ, 0 < ε →
  ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ ∀ (lK2 hLocPair8 : V.LocalHeight2) (onePlusLogAbsDiscriminant : Fin p → V.LocalHeight2),
    K.IsWeilFunction2 lK2 → A.IsWeilFunction2 hLocPair8 → (∀ i, (D i).IsWeilFunction2 (onePlusLogAbsDiscriminant i)) → ∀ r : ℕ,
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank k F ≤ r → ∀ P : V.RationalPoint2 F, P.pt ∉ Z →
    ∀ (T : Finset (IndexSet F)) (j : T → Fin p),
      lK2.height2 P + (∑ w : T, (onePlusLogAbsDiscriminant (j w) F P w - w.1.logNorm2)) / finrank k F ≤
        ε * hLocPair8.height2 P + C * (1 + Real.log |(discr F : ℝ)|)

def boundedDegreeProximityBound : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : Variety2 k) (K D A : V.Divisor2),
    K.IsCanonical2 → D.IsNormalCrossings2 → A.IsBig2 → ∀ (r : ℕ) (ε : ℝ), 0 < ε →
  ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ ∀ (S : Finset (IndexSet k)) (lK2 onePlusLogAbsDiscriminant hLocPair8 : V.LocalHeight2),
    K.IsWeilFunction2 lK2 → D.IsWeilFunction2 onePlusLogAbsDiscriminant → A.IsWeilFunction2 hLocPair8 →
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank k F ≤ r → ∀ P : V.RationalPoint2 F, P.pt ∉ Z →
    lK2.height2 P + onePlusLogAbsDiscriminant.proximity P S ≤ relLogDiscriminant k F + ε * hLocPair8.height2 P + C

def boundedDegreeTruncatedCountBound : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : Variety2 k) (K D A : V.Divisor2),
    K.IsCanonical2 → D.IsNormalCrossings2 → A.IsBig2 → ∀ (r : ℕ) (ε : ℝ), 0 < ε →
  ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ ∀ (S : Finset (IndexSet k)) (lK2 onePlusLogAbsDiscriminant hLocPair8 : V.LocalHeight2),
    K.IsWeilFunction2 lK2 → D.IsWeilFunction2 onePlusLogAbsDiscriminant → A.IsWeilFunction2 hLocPair8 →
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank k F ≤ r → ∀ P : V.RationalPoint2 F, P.pt ∉ Z →
    lK2.height2 P + onePlusLogAbsDiscriminant.height2 P ≤ onePlusLogAbsDiscriminant.truncatedCount2 P S + relLogDiscriminant k F + ε * hLocPair8.height2 P + C

def fixedFieldProximityBound : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : Variety2 k) (K D A : V.Divisor2),
    K.IsCanonical2 → D.IsNormalCrossings2 → A.IsBig2 → ∀ ε : ℝ, 0 < ε →
  ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (S : Finset (IndexSet F))
    (lK2 onePlusLogAbsDiscriminant hLocPair8 : V.LocalHeight2), K.IsWeilFunction2 lK2 → D.IsWeilFunction2 onePlusLogAbsDiscriminant → A.IsWeilFunction2 hLocPair8 →
  ∃ C : ℝ, ∀ P : V.RationalPoint2 F, P.pt ∉ Z →
    lK2.height2 P + (∑ w ∈ S, onePlusLogAbsDiscriminant F P w) / finrank k F ≤ ε * hLocPair8.height2 P + C

end ArithmeticCore.Complete2
