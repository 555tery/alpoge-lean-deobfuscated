/- Reading edition
Defines bounded derivative ideals and eliminates a noninitial top coordinate from a
nonzero homogeneous polynomial of weight γ below p, bounding the resulting weight by γ(γ +
1).
-/

module
public import P.CoordinateModels.W.WittExponentialCoefficientIdentities
import P.CoordinateModels.D.DerivativeOperatorsOnLastSlot

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.CoordinateModels.WittPolynomials
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type} [Field K]

variable (p) in
def derivativeIdeal (c : ℝ) (Q : CoordPolynomial K dep) : Ideal (CoordPolynomial K dep) := Ideal.span {x | ∃ I :
    WittMultiIndex dep, indexWeight p 1 I ≤ c ∧ x = D p K I Q}

theorem exists_eliminant_top_coord [CharP K p] [Infinite K] {y : CoordIndex dep} (hy : y.1.2 + 1 = dep y.1.1) (hy0 : y.1.2 ≠ 0)
    {Q : CoordPolynomial K dep} {γ : ℝ} (hQ : Q ≠ 0) (hγ : Q ∈ exactWeight p dep K 1 γ) (hp : γ < p) :
    ∃ Q₁ γ₁, Q₁ ≠ 0 ∧ Q₁ ∈ exactWeight p dep K 1 γ₁ ∧ γ₁ ≤ (γ + 1) * γ ∧ Q₁ ∈ derivativeIdeal p 1 Q ∧
      Q₁ ∈ supported K {u : CoordIndex dep | u ≠ y} := by
  obtain ⟨x, hx, hxp⟩ := OneVariableSplitting.exists_deriv_pow_eq_pderiv (p := p) (K := K) hy hy0
  set E := D p K (Finsupp.single x 1) with hE
  set f := OneVariableSplitting.θ K y Q with hf
  have hfNeZero : f ≠ 0 := fun h => hQ (by rw [← OneVariableSplitting.fromPoly_toPoly (y := y) Q, ← hf, h, map_zero])
  have hdy : (1 : ι → ℝ) y.1.1 * coordWeight p y = 1 := by rw [OneVariableSplitting.coordWeight_last_slot hy, Pi.one_apply, one_mul]
  have hdx : indexWeight p 1 (Finsupp.single x 1) = coordWeight p x := by
    rw [OneVariableSplitting.multiIndexWeight_single, Pi.one_apply, Nat.cast_one, one_mul, one_mul]
  have hd : (f.natDegree : ℝ) ≤ γ := by
    have h0 : (f.coeff f.natDegree : CoordPolynomial K dep) ≠ 0 := fun h =>
      hfNeZero (Polynomial.leadingCoeff_eq_zero.1 (Subtype.ext h))
    obtain ⟨a, ha⟩ := support_nonempty.2 h0
    have h1 := mem_exactWeight_iff.1 (OneVariableSplitting.toPoly_coeff_mem_exactWeight hγ f.natDegree) a ha
    have h2 := indexWeight_nonneg (p := p) (ω := 1) (fun _ => zero_le_one) a
    rw [h1, hdy] at h2
    linarith
  have hfDegLtP : f.natDegree < p := by exact_mod_cast hd.trans_lt hp
  have : CharP (OneVariableSplitting.IsAdapted K y) p := charP_of_injective_algebraMap (algebraMap K
      (OneVariableSplitting.IsAdapted K y)).injective p
  have hConjProp : OneVariableSplitting.IsSplitGadget (OneVariableSplitting.conj K y E) := OneVariableSplitting.conj_isSplitGadget hy x
  have hIterDeriv (g : Polynomial (OneVariableSplitting.IsAdapted K y)) : (OneVariableSplitting.conj K y E)^[p] g =
      Polynomial.derivative g := by
    rw [← OneVariableSplitting.toPoly_fromPoly g, OneVariableSplitting.conj_iterate, hxp, OneVariableSplitting.toPoly_pderiv]
  set M := Matrix.of fun i k : Fin (f.natDegree + 1) => ((OneVariableSplitting.conj K y E)^[i] f).coeff k with hM
  refine ⟨(M.det : OneVariableSplitting.IsAdapted K y), ∑ i : Fin (f.natDegree + 1), (γ - i * coordWeight p x - i),
      ?_, ?_, ?_, ?_, M.det.2⟩
  · exact fun h => hConjProp.chartMatrix_det_ne_zero hIterDeriv hfNeZero hfDegLtP (Subtype.ext h)
  · have hDetMap : ((M.det : OneVariableSplitting.IsAdapted K y) : CoordPolynomial K dep) =
      ((OneVariableSplitting.IsAdapted K y).val.mapMatrix M).det :=
      AlgHom.map_det (OneVariableSplitting.IsAdapted K y).val M
    rw [hDetMap]
    refine OneVariableSplitting.det_mem_exactWeight (c := fun k => (k : ℝ)) fun i k => ?_
    have := OneVariableSplitting.toPoly_coeff_mem_exactWeight (y := y) (OneVariableSplitting.deriv_pow_mem_exactWeight hγ
        (Finsupp.single x 1) i) k
    rwa [hdy, hdx, mul_one, ← OneVariableSplitting.conj_iterate] at this
  · have hGammaNonneg : 0 ≤ γ := (Nat.cast_nonneg _).trans hd
    calc ∑ i : Fin (f.natDegree + 1), (γ - i * coordWeight p x - i) ≤ ∑ _i : Fin (f.natDegree + 1), γ :=
          Finset.sum_le_sum fun i _ => by
            have h1 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
            have h2 := mul_nonneg h1 (coord_weight_pos (p := p) x).le
            linarith
      _ = (f.natDegree + 1) * γ := by simp
      _ ≤ (γ + 1) * γ := by gcongr
  · obtain ⟨g, hg⟩ := OneVariableSplitting.exists_det_eq_combination fun i : Fin (f.natDegree + 1) => hConjProp.natDegree_iterate_le f i
    rw [← OneVariableSplitting.fromPoly_C, hM, hg, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul, OneVariableSplitting.conj_iterate, OneVariableSplitting.fromPoly_toPoly]
    refine Ideal.mul_mem_left _ _ (OneVariableSplitting.deriv_pow_mem_ideal_span _ _ ?_ Q)
    have hi : ((i : ℕ) : ℝ) ≤ p := Nat.cast_le.2 (Nat.lt_succ_iff.1 i.2 |>.trans hfDegLtP.le)
    rw [hdx, ← hx, mul_comm]
    exact mul_le_mul_of_nonneg_left hi (coord_weight_pos x).le

end AuxiliaryTheory.CoordinateModels.WittPolynomials
