/- Reading edition
Constructs derivations annihilating minor ratios whose formal coefficients restrict to the
identity on selected free coordinates and recover the cotangent form evaluations.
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

theorem exists_ratio_kernel_coordinate_lifts {k : Type} [Field k] [NumberField k] {r : ℕ} {Index3 : Type}
    {ρ : Index3 → MvPolynomial (Fin (r + 1)) k} (ω : CotangentGenerators ρ) (o : Fin (r + 1)) (Z : NormalizedFunctionField k r)
    {F : Type} [Field F] [Algebra k F] {ι : Type} [Fintype ι] (T : Finset ι)
    (polys5 : ι → MvPolynomial ι ℤ) (x : ι → F) (hx : ArithmeticCore.V.Vojta.IsRegularSystemAt T polys5 x)
    (w : ι → MvPowerSeries T F) (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l)
    (hShiftX3 : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (polys5 i) = 0) (indexedWittVariables : Fin (r + 1) → ι)
    (e : Z.K →ₐ[k] FractionRing (MvPowerSeries T F)) (ν : Fin Z.n ≃ T)
    (hZEval : ∀ (s : Fin Z.n) (y : Z.K) (Y : MvPowerSeries T F), e y = algebraMap _ _ Y →
      e (Z.D s y) = algebraMap _ _ (MvPowerSeries.pderiv (ν s) Y))
    (I₀ : Fin Z.n → Fin ω.g)
    (hScaledEq2 : ∀ a s, e (Z.tripleForm ω a (Z.D s)) = algebraMap _ _ (formalCotangentEntry ω o w indexedWittVariables a (ν s)))
    (hDivBound : ∀ I, e (Z.ratio_const_of_sq_eq ω I₀ I) = algebraMap _ _ (formalMinorRatio ω o w indexedWittVariables ν I₀ I))
    (h₀ : MvPowerSeries.constantCoeff (formalCotangentMinor ω o w indexedWittVariables ν I₀) ≠ 0) {c d : ℕ}
    (R : Fin c → Fin Z.n → Fin ω.g) (C : Fin c ⊕ Fin d ≃ Fin Z.n)
    (hKernelEq : ∀ δ : Derivation ℚ Z.K Z.K, (∀ i, δ (Z.ratio_const_of_sq_eq ω I₀ (R i)) = 0) →
      ∀ I, δ (Z.ratio_const_of_sq_eq ω I₀ I) = 0)
    (hμ : MvPowerSeries.constantCoeff (Matrix.of fun i j =>
      MvPowerSeries.pderiv (ν (C (.inl j))) (formalMinorRatio ω o w indexedWittVariables ν I₀ (R i))).det ≠ 0) :
    ∃ (V' : Fin d → Derivation ℚ Z.K Z.K) (intCast_mulVec_eq : Fin d → T → MvPowerSeries T F),
      (∀ j t, IsRegularFraction x w (intCast_mulVec_eq j t)) ∧
      (∀ j (y : Z.K) (Y : MvPowerSeries T F), e y = algebraMap _ _ Y →
        e (V' j y) = algebraMap _ _ (∑ t, intCast_mulVec_eq j t * MvPowerSeries.pderiv t Y)) ∧
      (∀ j a, e (Z.tripleForm ω a (V' j)) =
        algebraMap _ _ (∑ t, intCast_mulVec_eq j t * formalCotangentEntry ω o w indexedWittVariables a t)) ∧
      (∀ j I, V' j (Z.ratio_const_of_sq_eq ω I₀ I) = 0) ∧
      ∀ j j', intCast_mulVec_eq j (ν (C (.inr j'))) = if j = j' then 1 else 0 := by
  classical
  let A : Matrix (Fin c) (Fin c ⊕ Fin d) Z.K := Matrix.of fun i b => Z.D (C b) (Z.ratio_const_of_sq_eq ω I₀ (R i))
  let M : Matrix (Fin c) (Fin c ⊕ Fin d) (MvPowerSeries T F) :=
    Matrix.of fun i b => MvPowerSeries.pderiv (ν (C b)) (formalMinorRatio ω o w indexedWittVariables ν I₀ (R i))
  have hMAux8 : ∀ i b, e (A i b) = algebraMap _ _ (M i b) := fun i b => hZEval _ _ _ (hDivBound _)
  have hEntries : ∀ i b, IsRegularFraction x w (M i b) := fun i b =>
    IsRegularFraction.pderiv2 hx hw0 hShiftX3 hw (isRegularAt_formalMinorRatio ω o hx hw0 hShiftX3 hw indexedWittVariables ν I₀ (R i) h₀) _
  let DominatesAckIterates : Matrix (Fin c) (Fin c) Z.K := Matrix.of fun i j => A i (.inl j)
  let growthProp : Matrix (Fin c) (Fin c) (MvPowerSeries T F) := Matrix.of fun i j => M i (.inl j)
  have hMapEntries : ∀ i j,
      (e : Z.K →+* FractionRing (MvPowerSeries T F)) (DominatesAckIterates i j) = algebraMap _ _ (growthProp i j) :=
    fun i j => hMAux8 i (.inl j)
  have hDetConstNe : MvPowerSeries.constantCoeff growthProp.det ≠ 0 := hμ
  have hDetUnit7 : IsUnit growthProp.det := is_unit_det_of_constant_coeff_ne_zero hDetConstNe
  have hDetNe17 : DominatesAckIterates.det ≠ 0 := det_ne_zero_of_specialized_unit _ hMapEntries hDetUnit7
  have hinv : ∀ i j, e (DominatesAckIterates⁻¹ i j) = algebraMap _ _ (growthProp⁻¹ i j) :=
    map_inv_entry_eq_of_entries _ hMapEntries hDetUnit7
  have hInvRegular2 : ∀ i j, IsRegularFraction x w (growthProp⁻¹ i j) :=
    IsRegularFraction.inv_entry hw0 (fun i j => hEntries i (.inl j)) hDetConstNe
  let v : Fin d → Fin c ⊕ Fin d → Z.K := fun j =>
    Sum.elim (-(DominatesAckIterates⁻¹.mulVec fun i => A i (.inr j))) (Pi.single j 1)
  let U : Fin d → Fin c ⊕ Fin d → MvPowerSeries T F := fun j =>
    Sum.elim (-(growthProp⁻¹.mulVec fun i => M i (.inr j))) (Pi.single j 1)
  have hvU : ∀ j b, e (v j b) = algebraMap _ _ (U j b) := by
    intro j b
    rcases b with i | j'
    · simp only [v, U, Sum.elim_inl, Pi.neg_apply, Matrix.mulVec, dotProduct, map_neg, map_sum,
        map_mul, hinv, hMAux8]
    · simp only [v, U, Sum.elim_inr, Pi.single_apply]
      split_ifs <;> simp
  have hIte : ∀ (p : Prop) [Decidable p],
      IsRegularFraction x w (if p then 1 else 0 : MvPowerSeries T F) := fun p _ => by
    simpa [apply_ite] using regular_fraction_algebra_map (x := x) (w := w) (if p then 1 else 0)
  have hURegular : ∀ j b, IsRegularFraction x w (U j b) := by
    intro j b
    rcases b with i | j'
    · simp only [U, Sum.elim_inl, Pi.neg_apply, Matrix.mulVec, dotProduct]
      exact (IsRegularFraction.sum2 _ fun l _ => (hInvRegular2 i l).mul (hEntries l (.inr j))).neg2
    · simpa only [U, Sum.elim_inr, Pi.single_apply] using hIte _
  let V' : Fin d → Derivation ℚ Z.K Z.K := fun j => ∑ b, v j b • Z.D (C b)
  let intCast_mulVec_eq : Fin d → T → MvPowerSeries T F := fun j t => ∑ b, U j b * (if t = ν (C b) then 1 else 0)
  refine ⟨V', intCast_mulVec_eq, ?_, ?_, ?_, ?_, ?_⟩
  · intro j t
    exact IsRegularFraction.sum2 _ fun b _ => (hURegular j b).mul (hIte _)
  · intro j y Y hy
    exact map_sum_smul_derivation_apply Z (fun b y Y hy => map_basis_deriv_eq_delta_sum Z hZEval (C b) hy) (hvU j) hy
  · intro j a
    exact map_tripleForm_sum_smul Z ω (fun b a => map_basis_tripleForm_eq_delta_sum Z ω hScaledEq2 a (C b)) (hvU j) a
  · intro j
    refine hKernelEq (V' j) fun i => ?_
    have h := congrFun (mulVec_block_kernel_eq_zero A hDetNe17 j) i
    rw [Pi.zero_apply, Matrix.mulVec, dotProduct] at h
    rw [← h]
    simp only [V']
    rw [← Derivation.coeFn_coe, Derivation.coe_sum_linearMap, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Derivation.coeFn_coe, Derivation.smul_apply, smul_eq_mul, mul_comm]
    rfl
  · intro j j'
    simp only [intCast_mulVec_eq, ν.apply_eq_iff_eq, C.apply_eq_iff_eq, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, U, Sum.elim_inr, Pi.single_apply]
    exact if_congr eq_comm rfl rfl

end ArithmeticResults.GeneratedCotangent2
