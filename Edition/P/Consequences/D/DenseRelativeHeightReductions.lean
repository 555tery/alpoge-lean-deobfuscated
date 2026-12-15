/- Reading edition
Defines relative height bounds for polynomial systems with nonsingular Jacobian blocks and
formulates reductions using nonexceptional point selection and products of logarithmic
determinants.
-/

module
public import P.Vojta.A.ArithmeticHeightConjectureForms
public import P.Vojta.T.ThreeExceptionalHeightInequalities

@[expose] public section

noncomputable section
namespace ArithmeticResults.RelativeHeightBounds
open NumberField Height MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Main7

section Defs
variable {Z σ ν F : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field F]

def IsRegularPointWithTangentBasis (ρ : ν → MvPolynomial (Z ⊕ σ ⊕ ν) ℤ) (z : Z → F) (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) : Prop :=
  (∀ i, aeval (Sum.elim z x) (ρ i) = 0) ∧
    (Matrix.of fun i j => aeval (Sum.elim z x) (pderiv (.inr (.inr j)) (ρ i))).det ≠ 0 ∧
    (∀ s t, v s (.inl t) = if s = t then 1 else 0) ∧
    ∀ s i, ∑ l, v s l * aeval (Sum.elim z x) (pderiv (.inr l) (ρ i)) = 0

def HasDenseRange (N : ℕ) (T : Set ((σ ⊕ ν → F) × (σ → σ ⊕ ν → F))) : Prop :=
  ∀ H : MvPolynomial σ F, H ≠ 0 → H.totalDegree ≤ N → ∃ p ∈ T, eval (p.1 ∘ .inl) H ≠ 0

open Classical in
def CorrectedPlaceLogSumBound [NumberField F] (z : Z → F) (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (E : ℝ) : Prop :=
  ∀ (a : InfinitePlace F → σ → σ ⊕ ν) (b : FinitePlace F → σ → σ ⊕ ν),
    (∀ w, tangentLogMinor x v (a w) ≠ 0) → (∀ w, tangentLogMinor x v (b w) ≠ 0) →
      ∑ w : InfinitePlace F, w.mult * Real.log (w (tangentLogMinor x v (a w))) +
        ∑ᶠ w : FinitePlace F, (Real.log (w (tangentLogMinor x v (b w))) -
          if (∀ j, z j ≠ 0 → w (z j) = 1) ∧ ∃ s, w (x (b w s)) ≠ 1 then importedCharts.logNorm2 w else 0) ≤ E
end Defs

def DenseRelativeHeightBound (N : ℕ → ℕ) (Q : ℕ → ℕ → Prop) (err : ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (g : ℕ) (Z σ ν : Type) [Fintype Z] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
    (ρ : ν → MvPolynomial (Z ⊕ σ ⊕ ν) ℤ), Fintype.card (Z ⊕ σ ⊕ ν) ≤ g → (∀ i, Bounded2 g (ρ i)) →
    ∀ (F : Type) [Field F] [NumberField F], Q g (finrank ℚ F) →
      ∀ (z : Z → F) (T : Set ((σ ⊕ ν → F) × (σ → σ ⊕ ν → F))), (∀ p ∈ T, IsRegularPointWithTangentBasis ρ z p.1 p.2) → HasDenseRange (N g) T →
        ∃ p ∈ T, CorrectedPlaceLogSumBound z p.1 p.2 ((1 / (g + 1) : ℝ) * (∑ j, logHeight₁ (z j) + ∑ l, logHeight₁ (p.1 l)) +
          err g (finrank ℚ F) (Real.log |(discr F : ℝ)|))

def UnrestrictedDenseHeightBound (G : ℕ → ℕ) : Prop := DenseRelativeHeightBound G (fun _ _ => True) fun g d L => G (g + d) * (1 + L)

def BoundedDegreeDenseHeightBound (G : ℕ → ℕ) : Prop := DenseRelativeHeightBound G (fun g d => d ≤ g) fun g _ L => L / (g + 1) + G g

def RegularSystemStep : Prop := ∀ (g : ℕ) (Z F : Type) [Fintype Z] [DecidableEq Z] [Field F] [CharZero F] (U : Finset Z)
  (H : Z → MvPolynomial Z ℤ) (z : Z → F), (∀ j, Bounded2 g (H j)) → IsRegularSystemAt U H z → Exceptional2 g (fun j : U => z j) →
    ∃ j ∈ U, ∃ H' : Z → MvPolynomial Z ℤ, (∀ i, Bounded2 (2 ^ g * g) (H' i)) ∧ IsRegularSystemAt (U.erase j) H' z

def NonexceptionalTupleSelection : Prop := ∀ (e r : ℕ) (U σ ν F : Type) [Fintype U] [Fintype σ] [Field F] (z : U → F)
  (T : Set ((σ ⊕ ν → F) × (σ → σ ⊕ ν → F))), ¬ Exceptional2 e z →
    HasDenseRange (e * (2 ^ (e + 1) + 1) ^ (e + 1) ^ (Fintype.card U + r * Fintype.card σ)) T →
      ∃ p : Fin r → (σ ⊕ ν → F) × (σ → σ ⊕ ν → F), (∀ i, p i ∈ T) ∧
        ¬ Exceptional2 e (Sum.elim z fun q : Fin r × σ => (p q.1).1 (.inl q.2))

def RegularSystemProductConstruction : Prop := ∀ (g r : ℕ) (Z σ ν F : Type) [Fintype Z] [DecidableEq Z] [Fintype σ] [DecidableEq σ]
  [Fintype ν] [DecidableEq ν] [Field F] (ρ : ν → MvPolynomial (Z ⊕ σ ⊕ ν) ℤ) (U : Finset Z) (H : Z → MvPolynomial Z ℤ)
  (z : Z → F) (x : Fin r → σ ⊕ ν → F) (v : Fin r → σ → σ ⊕ ν → F), (∀ i, Bounded2 g (ρ i)) → (∀ j, Bounded2 g (H j)) →
    IsRegularSystemAt U H z → (∀ i, IsRegularPointWithTangentBasis ρ z (x i) (v i)) →
      ∃ (R : {j // j ∉ U} ⊕ Fin r × ν → MvPolynomial ((U ⊕ Fin r × σ) ⊕ {j // j ∉ U} ⊕ Fin r × ν) ℤ)
        (V : U ⊕ Fin r × σ → (U ⊕ Fin r × σ) ⊕ {j // j ∉ U} ⊕ Fin r × ν → F), (∀ i, Bounded2 g (R i)) ∧
        let X : (U ⊕ Fin r × σ) ⊕ {j // j ∉ U} ⊕ Fin r × ν → F :=
          Sum.elim (Sum.elim (fun j => z j) fun q => x q.1 (.inl q.2)) (Sum.elim (fun j => z j) fun q => x q.1 (.inr q.2))
        IsTangentData R X V ∧ ∀ I : Fin r → σ → σ ⊕ ν, tangentLogMinor X V (Sum.elim (fun j => .inl (.inl j)) fun q =>
          (I q.1 q.2).elim (fun s => .inl (.inr (q.1, s))) fun n => .inr (.inr (q.1, n))) =
            (∏ j : U, (z j)⁻¹) * ∏ i, tangentLogMinor (x i) (v i) (I i)

def DenseHeightBoundReduction : Prop := GrowthClosureProperties → RegularSystemStep → NonexceptionalTupleSelection → RegularSystemProductConstruction → ∀ G G' : ℕ → ℕ, IteratedLift 1 G G' →
  ((TangentMinorHeightBound G fun g d => G (g + d)) → UnrestrictedDenseHeightBound G') ∧ (DegreeBoundStatement G G → BoundedDegreeDenseHeightBound G')

end ArithmeticResults.RelativeHeightBounds
