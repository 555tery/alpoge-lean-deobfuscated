/- Reading edition
Establishes regularity of formal cotangent entries, their determinants and ratios whose
denominator has nonzero constant coefficient.
-/

module
public import P.Consequences.R.RegularityOfFormalPartialDerivatives

@[expose] public section

noncomputable section
namespace ArithmeticResults.GeneratedCotangent2
open NumberField Height Module MvPolynomial

variable {k : Type} [Field k] {r : ℕ} {Index3 : Type} {ρ : Index3 → MvPolynomial (Fin (r + 1)) k}
  (ω : CotangentGenerators ρ) (o : Fin (r + 1)) {ι F : Type} [Fintype ι] [Field F]
  [Algebra k F] {T : Finset ι} {polys5 : ι → MvPolynomial ι ℤ} {x : ι → F}
  (hx : ArithmeticCore.V.Vojta.IsRegularSystemAt T polys5 x)
  {w : ι → MvPowerSeries T F} (hw0 : ∀ i, MvPowerSeries.constantCoeff (w i) = x i)
  (hShiftX3 : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
  (hw : ∀ i ∉ T, aeval w (polys5 i) = 0) (indexedWittVariables : Fin (r + 1) → ι)
include hx hw0 hShiftX3 hw

omit [Fintype ι] hx hw0 hShiftX3 hw in
private theorem isRegularAt_aeval_coordinates (p : MvPolynomial (Fin (r + 1)) k) :
    IsRegularFraction x w (aeval (fun l => w (indexedWittVariables l)) p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.aeval_C, IsScalarTower.algebraMap_apply k F (MvPowerSeries T F)]
    exact regular_fraction_algebra_map _
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p l hp =>
    simpa only [map_mul, MvPolynomial.aeval_X] using hp.mul (isRegularAt_coordinate (indexedWittVariables l))

theorem isRegularAt_formalCotangentEntry (a : Fin ω.g) (t : T) :
    IsRegularFraction x w (formalCotangentEntry ω o w indexedWittVariables a t) := by
  rw [← mem_regular_subalgebra_iff]
  refine Subalgebra.sum_mem _ fun l _ => Subalgebra.mul_mem _ ?_ ?_
  · exact isRegularAt_aeval_coordinates (x := x) (w := w) indexedWittVariables _
  · exact IsRegularFraction.pderiv2 hx hw0 hShiftX3 hw (isRegularAt_coordinate (indexedWittVariables l)) t

theorem isRegularAt_formalCotangentMinor {n : ℕ} (ν : Fin n ≃ T) (I : Fin n → Fin ω.g) :
    IsRegularFraction x w (formalCotangentMinor ω o w indexedWittVariables ν I) := by
  let M : Matrix (Fin n) (Fin n) (regularSubalgebra x w) := Matrix.of fun i j =>
    ⟨formalCotangentEntry ω o w indexedWittVariables (I i) (ν j), isRegularAt_formalCotangentEntry ω o hx hw0 hShiftX3 hw indexedWittVariables (I i) (ν j)⟩
  have h : formalCotangentMinor ω o w indexedWittVariables ν I = (regularSubalgebra x w).val M.det := by
    rw [AlgHom.map_det]
    rfl
  rw [h, ← mem_regular_subalgebra_iff]
  exact SetLike.coe_mem _

theorem isRegularAt_formalMinorRatio {n : ℕ} (ν : Fin n ≃ T) (I₀ I : Fin n → Fin ω.g)
    (h₀ : MvPowerSeries.constantCoeff (formalCotangentMinor ω o w indexedWittVariables ν I₀) ≠ 0) :
    IsRegularFraction x w (formalMinorRatio ω o w indexedWittVariables ν I₀ I) :=
  (isRegularAt_formalCotangentMinor ω o hx hw0 hShiftX3 hw indexedWittVariables ν I).mul
    ((isRegularAt_formalCotangentMinor ω o hx hw0 hShiftX3 hw indexedWittVariables ν I₀).inv2 hw0 h₀)

end ArithmeticResults.GeneratedCotangent2
