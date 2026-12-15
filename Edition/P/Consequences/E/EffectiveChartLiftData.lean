/- Reading edition
Defines normalized chart points and bounded lifts, derives the lifted coordinate
identities, and bounds the number of free parameters by the ambient projective dimension.
-/

module
public import P.Consequences.A.AuxiliaryChartVariablesAndEquations
public import P.Consequences.R.RationalTangentChartFields

@[expose] public section

noncomputable section
namespace ArithmeticResults.GeneratedCotangent2
open NumberField Height Module MvPolynomial

namespace Vojta
open ArithmeticCore.V.Vojta

variable {r : ℕ} {B : Finset (Fin (r + 1))}

def chartPoint {k : Type} [Field k] (θ : k) (qs : MvPolynomial (Option (Fin (r + 1))) ℤ) (e : ℕ)
    {F : Type} [Field F] [Algebra k F] (z : Fin (r + 1) → F) (o : Fin (r + 1)) :
    ChartVariable r B → F :=
  augmentedCoordinates2 (algebraMap k F θ) (fun l => z l / z o) e
    (aeval (fun l => z l / z o) (specialise2 θ qs))

structure ChartLift (G : ℕ → ℕ) {k : Type} [Field k] [NumberField k] (θ : k) {ι : Type}
    (ρ : ι → MvPolynomial (Fin (r + 1)) k) (μ : MvPolynomial Unit ℤ)
    (qs : MvPolynomial (Option (Fin (r + 1))) ℤ) (e : ℕ) {F : Type} [Field F] [Algebra k F]
    (z : Fin (r + 1) → F) (o : Fin (r + 1)) (B : Finset (Fin (r + 1))) (m₀ : ℕ) : Type 1 where
  Z : NormalizedFunctionField k r
  order_eq : Z.o = o
  T : Finset (ChartVariable r B)
  residueMap : ChartVariable r B → MvPolynomial (ChartVariable r B) ℤ
  m : ℕ
  m_bound : m ≤ (eliminationStep (chartGrowthBound G))^[Fintype.card (ChartVariable r B)] m₀
  params_bounds : m₀ ≤ m
  supportSub : T ⊆ freeCoordinateVariables o
  keep : ∀ i ∉ freeCoordinateVariables o, residueMap i = augmentedEquations μ qs e o i
  etale : IsRegularSystemAt T residueMap (chartPoint θ qs e z o)
  bounded : ∀ i ∉ T, Bounded2 m (residueMap i)
  notExceptional : ¬ Exceptional2 (chartGrowthBound G m) fun t : T => chartPoint (B := B) θ qs e z o t.1
  w : ChartVariable r B → Z.K
  coordEq : ∀ l, w (ChartVariable.coord2 l) = Z.ξ l
  thresholdEq : w ChartVariable.doubleLowerThreshold = algebraMap k Z.K θ
  spec : Specialises2 w (chartPoint θ qs e z o)
  rel : ∀ i ∉ T, aeval w (residueMap i) = 0
  indep : AlgebraicIndependent ℚ fun t : T => w t
  free : Fin Z.n ≃ T
  dual : ∀ s t, Z.D s (w (free t)) = if s = t then 1 else 0
  size : ∀ i, AlgOfSize2 (G m) (fun t : T => w t) (w i)
  eqns : ∀ i, aeval Z.ξ (ρ i) = 0
  points : ∀ 𝒢 : Finset Z.K, Field.IsAdmissible8 (G^[12] m) (fun t : T => w t) 𝒢 →
    ∃ φ : ArithmeticCore.V.RationalPoint2 Z.K F,
      Z.IsSpecialization 𝒢 z φ ∧ ∀ i, w i ∈ φ.A ∧ φ.val (w i) = chartPoint θ qs e z o i

section Relations
variable {G : ℕ → ℕ} {k : Type} [Field k] [NumberField k] {θ : k} {ι : Type}
  {ρ : ι → MvPolynomial (Fin (r + 1)) k} {μ : MvPolynomial Unit ℤ}
  {qs : MvPolynomial (Option (Fin (r + 1))) ℤ} {e : ℕ} {F : Type} [Field F] [Algebra k F]
  {z : Fin (r + 1) → F} {o : Fin (r + 1)} {m₀ : ℕ} (uniformThetaSelfBound : ChartLift G θ ρ μ qs e z o B m₀)

theorem ChartLift.aeval_chart_equation_eq_zero {i : ChartVariable r B} (hi : i ∉ freeCoordinateVariables o) :
    aeval uniformThetaSelfBound.w (augmentedEquations μ qs e o i) = 0 := by
  rw [← uniformThetaSelfBound.keep i hi]
  exact uniformThetaSelfBound.rel i fun h => hi (uniformThetaSelfBound.supportSub h)

theorem ChartLift.quotient_mul_coord_eq (l : Fin (r + 1)) (b : B) :
    uniformThetaSelfBound.w (ChartVariable.differenceQuotient l b) * uniformThetaSelfBound.Z.ξ b = uniformThetaSelfBound.Z.ξ l := by
  have h := uniformThetaSelfBound.aeval_chart_equation_eq_zero (i := ChartVariable.differenceQuotient l b)
    (by simp [freeCoordinateVariables, ChartVariable.differenceQuotient, ChartVariable.coord2])
  simp only [augmentedEquations, ChartVariable.differenceQuotient, map_sub, map_mul, aeval_X] at h
  rw [← uniformThetaSelfBound.coordEq, ← uniformThetaSelfBound.coordEq]
  exact sub_eq_zero.mp h

theorem ChartLift.shift_eq_one_add_quotient (l : Fin (r + 1)) (b : B) :
    uniformThetaSelfBound.w (ChartVariable.shift l b) = 1 + uniformThetaSelfBound.w (ChartVariable.differenceQuotient l b) := by
  have h := uniformThetaSelfBound.aeval_chart_equation_eq_zero (i := ChartVariable.shift l b)
    (by simp [freeCoordinateVariables, ChartVariable.shift, ChartVariable.coord2])
  simp only [augmentedEquations, ChartVariable.shift, map_sub, map_one, aeval_X] at h
  rw [sub_sub, sub_eq_zero] at h
  exact h

theorem ChartLift.section_mul_coord_pow_eq (b : B) :
    uniformThetaSelfBound.w (ChartVariable.sectionRatio b) * uniformThetaSelfBound.Z.ξ b ^ e =
        aeval uniformThetaSelfBound.Z.ξ (specialise2 θ qs) := by
  have h := uniformThetaSelfBound.aeval_chart_equation_eq_zero (i := ChartVariable.sectionRatio b)
    (by simp [freeCoordinateVariables, ChartVariable.sectionRatio, ChartVariable.coord2])
  simp only [augmentedEquations, ChartVariable.sectionRatio, map_sub, map_mul, map_pow, aeval_X] at h
  rw [sub_eq_zero, aeval_rename_to_chart_variables, uniformThetaSelfBound.thresholdEq] at h
  simp only [uniformThetaSelfBound.coordEq] at h
  rw [aeval_specialise_option]
  exact h

theorem ChartLift.xi_origin_eq_one : uniformThetaSelfBound.Z.ξ o = 1 :=
  (congrArg uniformThetaSelfBound.Z.ξ uniformThetaSelfBound.order_eq).symm.trans uniformThetaSelfBound.Z.one

theorem ChartLift.xi_ne_zero (b : B) : uniformThetaSelfBound.Z.ξ b ≠ 0 := by
  have h := uniformThetaSelfBound.quotient_mul_coord_eq o b
  rw [uniformThetaSelfBound.xi_origin_eq_one] at h
  exact right_ne_zero_of_mul_eq_one h

theorem ChartLift.card_free_le_r : Fintype.card uniformThetaSelfBound.T ≤ r := by
  rw [Fintype.card_coe]
  refine (Finset.card_le_card uniformThetaSelfBound.supportSub).trans (Finset.card_image_le.trans ?_)
  simp

theorem ChartLift.derivation_rank_le : uniformThetaSelfBound.Z.n ≤ r := by
  have h := Fintype.card_congr uniformThetaSelfBound.free
  rw [Fintype.card_fin] at h
  exact h ▸ uniformThetaSelfBound.card_free_le_r

end Relations

end Vojta

end ArithmeticResults.GeneratedCotangent2
