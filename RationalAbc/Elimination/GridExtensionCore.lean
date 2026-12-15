import RationalAbc.LocalEstimate.TranslationWeights
import RationalAbc.Membership.Evaluation

/-!
# From grid vanishing to vanishing at every integer point

Original mathematics: Alpöge–Anonymous–Claude, project 11, P.M78561.
The final grid argument is checked independently of the proofs of its
original grid-zero and substitution premises. These premises are
explicit theorem arguments, not axioms.
-/

open MvPolynomial Finsupp
open RationalAbcReading.WeightedCount.Support RationalAbcReading.Auxiliary
open RationalAbcReading.WeightedPoint RationalAbcReading.Certificates
open RationalAbcReading.Membership

open RationalAbcReading.LocalEstimate (weightAbove translateWitt translatedWeightAbove
  mem_weightAbove_iff mul_mem_weightAbove mem_translatedWeightAbove_iff_vanish
  translate_zero translate_add support_translate eval_translate)

noncomputable section
namespace RationalAbcReading.Elimination

-- Project 11 · P.M18430 · line 7
def gridBound (d n M : ℕ) : ℕ := (n - 1).factorial * (2 * n * d * M + 1) ^ n

-- Project 11 · P.M18430 · lines 20–23
def GridZeroCriterion (d : ℕ) : Prop :=
  ∀ (n M p : ℕ) [Fact p.Prime], gridBound d n M < p → ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (θ : ℝ)
    (Q : WittCoordinatePolynomial K (constantDepth d n)), 0 < θ → Q ∈ weightAtMost p _ K 1 (M * θ) →
    (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ gridBound d n M) → Q ∈ translatedWeightAbove _ K (integerWittPoint p K ω) 1 θ) → Q = 0

-- Project 11 · P.M04901 · definition w596062
def gridSubstitution (p n : ℕ) [Fact p.Prime] {d : ℕ} (K : Type) [CommRing K]
    {ι : Type} (dep : ι → ℕ) (Ξ : ι → MvPolynomial (Fin d) ℤ) :
    WittFamily p ι (WittCoordinatePolynomial K (constantDepth d n)) :=
  fun l => (⇑(WittVector.frobenius (p := p) (R := WittCoordinatePolynomial K (constantDepth d n))))^[n - dep l]
    (aeval (wittVariables p (constantDepth d n) K) (Ξ l))

-- Exact three transport conclusions needed from P.M04901:
-- w079847 (evaluation), w288347 (degree), w314584 (vanishing).
def GridSubstitutionLaws : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (d n : ℕ) (K : Type) [Field K] [CharP K p]
    (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
    (Ξ : ι → MvPolynomial (Fin d) ℤ), (∀ l, dep l ≤ n) →
    let S := evalWitt K dep (gridSubstitution p n K dep Ξ)
    (∀ (z : Fin d → ℤ) (R : WittCoordinatePolynomial K dep),
      evalWitt K _ (integerWittPoint p K z) (S R) =
        evalWitt K dep (integerWittPoint p K fun l => eval z (Ξ l)) R) ∧
    (∀ (e₀ : ℕ) (N : ℝ) (R : WittCoordinatePolynomial K dep),
      (∀ l, (Ξ l).totalDegree ≤ e₀) → R ∈ weightAtMost p dep K 1 N →
        S R ∈ weightAtMost p _ K 1 (e₀ * N)) ∧
    (∀ (z : Fin d → ℤ) (θ : ℝ) (R : WittCoordinatePolynomial K dep),
      R ∈ translatedWeightAbove dep K (integerWittPoint p K fun l => eval z (Ξ l)) 1 θ →
        S R ∈ translatedWeightAbove _ K (integerWittPoint p K z) 1 θ)

-- Project 11 · P.M18430 · lines 25–32
def GridExtension (B : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (d n M : ℕ) (p : ℕ) [Fact p.Prime], B d n M < p →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
      (Ξ : ι → MvPolynomial (Fin d) ℤ) (e₀ : ℕ) (T : Finset ι) (N θ θ' : ℝ) (Q : WittCoordinatePolynomial K dep),
      (∀ l, dep l ≤ n) → (∀ l, (Ξ l).totalDegree ≤ e₀) → 0 < θ → e₀ * N ≤ M * θ → Q ∈ weightAtMost p dep K 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B d n M) →
        Q ∈ translatedWeightAbove dep K (integerWittPoint p K fun l => eval ω (Ξ l)) (indicatorWeight T) (θ' + θ)) →
      ∀ z : Fin d → ℤ, Q ∈ translatedWeightAbove dep K (integerWittPoint p K fun l => eval z (Ξ l)) (indicatorWeight T) θ'

section Derivatives
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type}
    [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {ω : ι → ℝ}

-- Project 11 · P.M28137 · w080979 · adapted using the existing
-- coefficient-derivative composition formula rather than translation commutation.
theorem derivative_vanishingAt {Q : WittCoordinatePolynomial K dep}
    {y : WittFamily p ι K} {γ : ℝ} (I : WittMultiIndex dep)
    (h : Q ∈ translatedWeightAbove dep K y ω γ) :
    wittDerivative p K I Q ∈ translatedWeightAbove dep K y ω (γ - indexWeight p ω I) := by
  refine mem_translatedWeightAbove_iff_vanish.2 fun J hJ => ?_
  rw [← Module.End.mul_apply, derivative_comp, LinearMap.sum_apply, map_sum]
  refine Finset.sum_eq_zero fun L hL => ?_
  rw [LinearMap.smul_apply, map_smul]
  have hMem : L ∈ {a : WittMultiIndex dep | slotDegree p a = slotDegree p J + slotDegree p I} :=
    (Set.Finite.mem_toFinset (finite_slotDegree (p := p) (dep := dep)
      (slotDegree p J + slotDegree p I))).1 hL
  have hDegrees : slotDegree p L = slotDegree p J + slotDegree p I := hMem
  have hWeight : indexWeight p ω L = indexWeight p ω J + indexWeight p ω I := by
    rw [indexWeight_eq_sum, indexWeight_eq_sum, indexWeight_eq_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hDegrees, Pi.add_apply]
    push_cast
    ring
  rw [mem_translatedWeightAbove_iff_vanish.1 h L (by linarith), smul_zero]

end Derivatives

-- Project 11 · P.M78561 · lines 9–23 · conditional adaptation.
-- Unlike the original theorem w932055, the three transport lemmas
-- are explicitly supplied by the caller until they have been translated.
theorem grid_extension_of_substitution (laws : GridSubstitutionLaws)
    (grid : ∀ d, GridZeroCriterion d) : GridExtension gridBound := by
  intro d n M p _ hp K _ _ _ ι _ _ dep Ξ e₀ T N θ θ' Q hn hΞ hθ hN hQ hω z
  obtain ⟨hEval, hDegree, hVanish⟩ := laws p d n K ι dep Ξ hn
  refine mem_translatedWeightAbove_iff_vanish.2 fun I hI => ?_
  have hUpper : wittDerivative p K I Q ∈ weightAtMost p dep K 1 N :=
    mem_weightAtMost_iff.2 fun a ha =>
      (mem_weightAtMost_iff.1 (derivative_weightAtMost I hQ) a ha).trans
        (sub_le_self _ (indexWeight_nonneg (fun _ => zero_le_one) I))
  have hInd : ∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ gridBound d n M) →
      wittDerivative p K I Q ∈ translatedWeightAbove dep K (integerWittPoint p K fun l => eval ω (Ξ l)) 1 θ := by
    intro ω h
    change translateWitt dep K (integerWittPoint p K fun l => eval ω (Ξ l))
      (wittDerivative p K I Q) ∈ weightAbove p dep K 1 θ
    refine mem_weightAbove_iff.2 fun a ha => ?_
    have h1 := mem_weightAbove_iff.1
      (show translateWitt dep K (integerWittPoint p K fun l => eval ω (Ξ l))
        (wittDerivative p K I Q) ∈ weightAbove p dep K (indicatorWeight T)
          (θ' + θ - indexWeight p (indicatorWeight T) I) from
        derivative_vanishingAt I (hω ω h)) a ha
    have h2 : indexWeight p (indicatorWeight T) a ≤ indexWeight p 1 a :=
      by
        rw [indexWeight_eq_sum, indexWeight_eq_sum]
        refine Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_right ?_ (by positivity)
        unfold indicatorWeight
        split_ifs <;> simp
    linarith
  have hSub : evalWitt K dep (gridSubstitution p n K dep Ξ) (wittDerivative p K I Q) ∈
      weightAtMost p (constantDepth d n) K 1 (M * θ) :=
    mem_weightAtMost_iff.2 fun a ha =>
      (mem_weightAtMost_iff.1 (hDegree e₀ N _ hΞ hUpper) a ha).trans hN
  have h0 := grid d n M p hp K θ _ hθ hSub fun ω h => hVanish ω θ _ (hInd ω h)
  rw [← hEval z, h0, map_zero]

end RationalAbcReading.Elimination
