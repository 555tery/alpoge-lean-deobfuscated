/- Reading edition
Constructs derivations compatible with weighted formal partial derivatives that annihilate
all minor ratios and pair with selected cotangent forms as the identity matrix.
-/

module
public import P.Consequences.R.RegularFormalCotangentMinors
public import P.Consequences.B.BlockKernelAndMatrixSpecialization
public import P.Consequences.R.RegularityOfPowerSeriesMatrixInverses
public import P.Consequences.F.FormalRealizationOfTangentCombinations

@[expose] public section

noncomputable section
namespace ArithmeticResults.GeneratedCotangent2
open NumberField Height Module MvPolynomial

theorem exists_dual_cotangent_derivations {k : Type} [Field k] [NumberField k] {r : ℕ} {Index3 : Type}
    {ρ : Index3 → MvPolynomial (Fin (r + 1)) k} (ω : CotangentGenerators ρ) (o : Fin (r + 1)) (Z : NormalizedFunctionField k r)
    {F : Type} [Field F] [Algebra k F] {ι : Type} [Fintype ι] (T : Finset ι)
    (polys5 : ι → MvPolynomial ι ℤ) (x : ι → F) (hx : ArithmeticCore.V.Vojta.IsRegularSystemAt T polys5 x)
    (w : ι → MvPowerSeries T F) (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l)
    (hShiftX3 : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (polys5 i) = 0) (indexedWittVariables : Fin (r + 1) → ι)
    (e : Z.K →ₐ[k] FractionRing (MvPowerSeries T F)) (I₀ : Fin Z.n → Fin ω.g) {d : ℕ}
    (V' : Fin d → Derivation ℚ Z.K Z.K) (intCast_mulVec_eq : Fin d → T → MvPowerSeries T F)
    (hcSpec : ∀ j t, IsRegularFraction x w (intCast_mulVec_eq j t))
    (hV' : ∀ j (y : Z.K) (Y : MvPowerSeries T F), e y = algebraMap _ _ Y →
      e (V' j y) = algebraMap _ _ (∑ t, intCast_mulVec_eq j t * MvPowerSeries.pderiv t Y))
    (hEntrySpec2 : ∀ j a,
      e (Z.tripleForm ω a (V' j)) = algebraMap _ _ (∑ t, intCast_mulVec_eq j t * formalCotangentEntry ω o w indexedWittVariables a t))
    (hRatioZero : ∀ j I, V' j (Z.ratio_const_of_sq_eq ω I₀ I) = 0) (P : Fin d → Fin ω.g)
    (hP : MvPowerSeries.constantCoeff
      (Matrix.of fun i j => ∑ t, intCast_mulVec_eq j t * formalCotangentEntry ω o w indexedWittVariables (P i) t).det ≠ 0) :
    ∃ (V : Fin d → Derivation ℚ Z.K Z.K) (cLift : Fin d → T → MvPowerSeries T F),
      (∀ j t, IsRegularFraction x w (cLift j t)) ∧
      (∀ j (y : Z.K) (Y : MvPowerSeries T F), e y = algebraMap _ _ Y →
        e (V j y) = algebraMap _ _ (∑ t, cLift j t * MvPowerSeries.pderiv t Y)) ∧
      (∀ j I, V j (Z.ratio_const_of_sq_eq ω I₀ I) = 0) ∧ ∀ i j, Z.tripleForm ω (P i) (V j) = if i = j then 1 else 0 := by
  classical
  set N : Matrix (Fin d) (Fin d) Z.K := Matrix.of fun i j => Z.tripleForm ω (P i) (V' j)
  set M : Matrix (Fin d) (Fin d) (MvPowerSeries T F) :=
    Matrix.of fun i j => ∑ t, intCast_mulVec_eq j t * formalCotangentEntry ω o w indexedWittVariables (P i) t
  have hNM : ∀ i j,
      (e : Z.K →+* FractionRing (MvPowerSeries T F)) (N i j) = algebraMap _ _ (M i j) :=
    fun i j => hEntrySpec2 j (P i)
  have hEntries : ∀ i j, IsRegularFraction x w (M i j) := fun i j =>
    IsRegularFraction.sum2 _ fun t _ => (hcSpec j t).mul (isRegularAt_formalCotangentEntry ω o hx hw0 hShiftX3 hw indexedWittVariables (P i) t)
  have hMAux3 : IsUnit M.det := is_unit_det_of_constant_coeff_ne_zero hP
  have hNSpec2 : IsUnit N.det := isUnit_iff_ne_zero.mpr (det_ne_zero_of_specialized_unit _ hNM hMAux3)
  have hinv : ∀ l j, e (N⁻¹ l j) = algebraMap _ _ (M⁻¹ l j) := fun l j =>
    map_inv_entry_eq_of_entries (e : Z.K →+* FractionRing (MvPowerSeries T F)) hNM hMAux3 l j
  refine ⟨fun j => ∑ l, N⁻¹ l j • V' l, fun j t => ∑ l, M⁻¹ l j * intCast_mulVec_eq l t, ?_, ?_, ?_, ?_⟩
  · intro j t
    exact IsRegularFraction.sum2 _ fun l _ => (IsRegularFraction.inv_entry hw0 hEntries hP l j).mul (hcSpec l t)
  · intro j y Y hy
    exact map_sum_smul_derivation_apply Z hV' (fun l => hinv l j) hy
  · intro j I
    simp [hRatioZero]
  · intro i j
    rw [NormalizedFunctionField.tripleForm_sum_smul]
    calc ∑ l, N⁻¹ l j * Z.tripleForm ω (P i) (V' l) = (N * N⁻¹) i j := by
          rw [Matrix.mul_apply]
          exact Finset.sum_congr rfl fun l _ => mul_comm _ _
      _ = if i = j then 1 else 0 := by
          rw [Matrix.mul_nonsing_inv _ hNSpec2, Matrix.one_apply]

end ArithmeticResults.GeneratedCotangent2
