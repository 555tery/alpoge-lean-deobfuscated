import RationalAbc.Elimination.ConjugatedCoordinateOperator
import Mathlib.Algebra.CharP.Algebra

/-!
# Original determinant elimination of a highest Witt coordinate

Project 11, P.M28689. Original mathematics: Alpöge–Anonymous–Claude.
The original derivative ideal w652669 (line 13) is already translated
as Certificates.derivativeIdeal. Reuse it. The theorem below preserves
the original choice of the preceding coordinate, univariate derivative
iteration, nonzero determinant, homogeneous weight calculation, and
ideal membership through the adjugate witness.
-/

open MvPolynomial
open RationalAbcReading.WeightedCount RationalAbcReading.WeightedCount.Support
open RationalAbcReading.Auxiliary RationalAbcReading.Certificates

noncomputable section
namespace RationalAbcReading.Elimination

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
  {dep : ι → ℕ} {K : Type} [Field K]

-- Project 11 · P.M28689 · line 16 · w542307
theorem eliminate_top_coordinate_by_determinant [CharP K p] [Infinite K] {y : WittCoordIdx dep} (hy : y.1.2 + 1 = dep y.1.1) (hy0 : y.1.2 ≠ 0)
    {Q : WittCoordinatePolynomial K dep} {γ : ℝ} (hQ : Q ≠ 0) (hγ : Q ∈ exactWeight p dep K 1 γ) (hp : γ < p) :
    ∃ Q₁ γ₁, Q₁ ≠ 0 ∧ Q₁ ∈ exactWeight p dep K 1 γ₁ ∧ γ₁ ≤ (γ + 1) * γ ∧ Q₁ ∈ derivativeIdeal p 1 Q ∧
      Q₁ ∈ MvPolynomial.supported K {u : WittCoordIdx dep | u ≠ y} := by
  obtain ⟨x, hx, hxp⟩ := exists_preceding_derivative_power (p := p) (K := K) hy hy0
  set E := wittDerivative p K (Finsupp.single x 1) with hE
  set f := isolateCoordinate K y Q with hf
  have hf_ne_zero : f ≠ 0 := fun h => hQ (by rw [← restore_isolateCoordinate (y := y) Q, ← hf, h, map_zero])
  have hdy : (1 : ι → ℝ) y.1.1 * coordWeight p y = 1 := by rw [top_coordWeight_eq_one hy, Pi.one_apply, one_mul]
  have hdx : indexWeight p 1 (Finsupp.single x 1) = coordWeight p x := by
    rw [indexWeight_single_weighted, Pi.one_apply, Nat.cast_one, one_mul, one_mul]
  have hd : (f.natDegree : ℝ) ≤ γ := by
    have h0 : (f.coeff f.natDegree : WittCoordinatePolynomial K dep) ≠ 0 := fun h =>
      hf_ne_zero (Polynomial.leadingCoeff_eq_zero.1 (Subtype.ext h))
    obtain ⟨a, ha⟩ := support_nonempty.2 h0
    have h1 := mem_exactWeight_iff.1 (isolateCoordinate_coeff_exactWeight hγ f.natDegree) a ha
    have h2 := indexWeight_nonneg (p := p) (ω := 1) (fun _ => zero_le_one) a
    rw [h1, hdy] at h2
    linarith
  have hdegree_lt : f.natDegree < p := by exact_mod_cast hd.trans_lt hp
  have : CharP (coordinateComplement K y) p := charP_of_injective_algebraMap (algebraMap K (coordinateComplement K y)).injective p
  have hoperator : PolynomialDerivationPreservesDegree (conjugateCoordinateOperator K y E) := conjugate_first_derivative hy x
  have hoperator_power (g : Polynomial (coordinateComplement K y)) : (conjugateCoordinateOperator K y E)^[p] g = Polynomial.derivative g := by
    rw [← isolate_restoreCoordinate g, conjugateCoordinateOperator_iterate, hxp, isolateCoordinate_pderiv]
  set M := Matrix.of fun i k : Fin (f.natDegree + 1) => ((conjugateCoordinateOperator K y E)^[i] f).coeff k with hM
  refine ⟨(M.det : coordinateComplement K y), ∑ i : Fin (f.natDegree + 1), (γ - i * coordWeight p x - i), ?_, ?_, ?_, ?_, M.det.2⟩
  · exact fun h => hoperator.det_ne_zero hoperator_power hf_ne_zero hdegree_lt (Subtype.ext h)
  · have hdet_map : ((M.det : coordinateComplement K y) : WittCoordinatePolynomial K dep) = ((coordinateComplement K y).val.mapMatrix M).det :=
      AlgHom.map_det (coordinateComplement K y).val M
    rw [hdet_map]
    refine det_mem_exactWeight (c := fun k => (k : ℝ)) fun i k => ?_
    have := isolateCoordinate_coeff_exactWeight (y := y) (derivative_pow_exactWeight_general hγ (Finsupp.single x 1) i) k
    rwa [hdy, hdx, mul_one, ← conjugateCoordinateOperator_iterate] at this
  · have hgamma_nonneg : 0 ≤ γ := (Nat.cast_nonneg _).trans hd
    calc ∑ i : Fin (f.natDegree + 1), (γ - i * coordWeight p x - i) ≤ ∑ _i : Fin (f.natDegree + 1), γ :=
          Finset.sum_le_sum fun i _ => by
            have h1 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
            have h2 := mul_nonneg h1 (coordWeight_pos (p := p) x).le
            linarith
      _ = (f.natDegree + 1) * γ := by simp
      _ ≤ (γ + 1) * γ := by gcongr
  · obtain ⟨g, hg⟩ := det_mem_iterate_span fun i : Fin (f.natDegree + 1) => hoperator.iterate_natDegree_le f i
    rw [← restoreCoordinate_C, hM, hg, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul, conjugateCoordinateOperator_iterate, restore_isolateCoordinate]
    refine Ideal.mul_mem_left _ _ (derivative_pow_mem_ideal_of_slot_span _ _ ?_ Q)
    have hi : ((i : ℕ) : ℝ) ≤ p := Nat.cast_le.2 (Nat.lt_succ_iff.1 i.2 |>.trans hdegree_lt.le)
    rw [hdx, ← hx, mul_comm]
    exact mul_le_mul_of_nonneg_left hi (coordWeight_pos x).le

end RationalAbcReading.Elimination
