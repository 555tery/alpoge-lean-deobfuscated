/- Reading edition
Builds the Jacobian minor of defining polynomials and adjugate-based numerators. It proves
that implicit power-series solutions have partial derivatives equal to bounded polynomial
ratios with a nonvanishing determinant denominator.
-/

module
public import P.Vojta.P.PolynomialCoefficientNormEstimates
public import P.Consequences.P.PolynomialPowerSeriesChainRule

@[expose] public section

noncomputable section
namespace ArithmeticResults.GeneratedCotangent2.LocalHeightEstimates
open NumberField Height Module MvPolynomial ArithmeticCore.V.Vojta

private def jacobianMinor2 {ι : Type} (T : Finset ι) (polys5 : ι → MvPolynomial ι ℤ) :
    Matrix {i : ι // i ∉ T} {i : ι // i ∉ T} (MvPolynomial ι ℤ) :=
  fun i j => pderiv (j : ι) (polys5 i)

private def implicitDerivNumerator {ι : Type} [Fintype ι] [DecidableEq ι] (T : Finset ι)
    (polys5 : ι → MvPolynomial ι ℤ) (t : T) (j : ι) : MvPolynomial ι ℤ :=
  if hj : j ∈ T then (if j = (t : ι) then (jacobianMinor2 T polys5).det else 0)
  else ∑ i, (jacobianMinor2 T polys5).adjugate ⟨j, hj⟩ i * -pderiv (t : ι) (polys5 i)

private theorem bounded_adjugate_entry2 {σ n : Type} [Fintype n] [DecidableEq n] {g : ℕ}
    (M : Matrix n n (MvPolynomial σ ℤ)) (h : ∀ i j, Bounded2 g (M i j)) (i j : n) :
    Bounded2 (Fintype.card n * (g + Fintype.card n)) (M.adjugate i j) := by
  rw [Matrix.adjugate_apply]
  apply Bounded2.det
  intro a b
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    · simpa using bounded_C (σ := σ) (g := g) 1 (by simp [Nat.one_le_two_pow])
    · exact bounded_zero g
  · exact h a b

theorem exists_bounded_implicit_derivative {ι F : Type} [Fintype ι] [Field F]
    (T : Finset ι) (polys5 : ι → MvPolynomial ι ℤ) (x : ι → F) (hx : IsRegularSystemAt T polys5 x) (m : ℕ)
    (hm : ∀ i ∉ T, Bounded2 m (polys5 i)) (hcard : Fintype.card ι ≤ m)
    (w : ι → MvPowerSeries T F)
    (hShiftX3 : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (polys5 i) = 0) :
    ∃ (leftKer : MvPolynomial ι ℤ) (N : T → ι → MvPolynomial ι ℤ), Bounded2 (4 * (m + 1) ^ 2) leftKer ∧
      (∀ t j, Bounded2 (4 * (m + 1) ^ 2) (N t j)) ∧ aeval x leftKer ≠ 0 ∧
      ∀ t j, aeval w leftKer * MvPowerSeries.pderiv t (w j) = aeval w (N t j) := by
  classical
  set k := Fintype.card {i : ι // i ∉ T}
  have hk : k ≤ m := (Fintype.card_subtype_le _).trans hcard
  have hnum : k * (2 * m + k) + 2 * m + k ≤ 4 * (m + 1) ^ 2 := by
    have := Nat.mul_le_mul hk (Nat.add_le_add_left hk (2 * m))
    nlinarith
  have hIndexJ : ∀ i j, Bounded2 (2 * m) (jacobianMinor2 T polys5 i j) :=
    fun i j => Bounded2.pderiv2 _ (hm i i.2)
  have hDetAux4 : Bounded2 (k * (2 * m + k)) (jacobianMinor2 T polys5).det := Bounded2.det _ hIndexJ
  refine ⟨(jacobianMinor2 T polys5).det, implicitDerivNumerator T polys5, Bounded2.mono (by omega) hDetAux4, ?_, ?_, ?_⟩
  · intro t j
    unfold implicitDerivNumerator
    split_ifs with hj hjAux
    · exact Bounded2.mono (by omega) hDetAux4
    · exact bounded_zero _
    · have := Bounded2.sum2 (Finset.univ : Finset {i : ι // i ∉ T})
        (fun i => (jacobianMinor2 T polys5).adjugate ⟨j, hj⟩ i * -pderiv (t : ι) (polys5 i))
        (fun i _ => Bounded2.mul (bounded_adjugate_entry2 _ hIndexJ _ _)
          (Bounded2.neg2 (Bounded2.pderiv2 _ (hm i i.2))))
      rw [Finset.card_univ] at this
      exact Bounded2.mono (by omega) this
  · intro h0
    rw [AlgHom.map_det] at h0
    obtain ⟨v, hNz2, hWitness⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    apply hNz2
    let u : ι → F := fun l => if hl : l ∈ T then 0 else v ⟨l, hl⟩
    have hu : u = 0 := by
      refine hx.2 u (fun l hl => by simp [u, hl]) (fun i hi => ?_)
      have hNormLe := congrFun hWitness ⟨i, hi⟩
      rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ T)]
      simp only [Matrix.mulVec, dotProduct, AlgHom.mapMatrix_apply, Matrix.map_apply,
        jacobianMinor2, Pi.zero_apply] at hNormLe
      simp only [u, Finset.coe_mem, dite_true, zero_mul, Finset.sum_const_zero, zero_add]
      rw [← hNormLe]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      simp [j.2, mul_comm]
    funext j
    simpa [u, j.2] using congrFun hu j
  · intro t j
    set J' := (aeval w).mapMatrix (jacobianMinor2 T polys5) with hJ'
    have hCardLe : ∀ l : T, MvPowerSeries.pderiv t (w l) = if l = t then 1 else 0 := by
      intro l
      rw [hShiftX3 l, map_add, Derivation.map_algebraMap, zero_add, MvPowerSeries.pderiv_X,
        Pi.single_apply]
    unfold implicitDerivNumerator
    split_ifs with hj hjAux
    · rw [show w j = w (⟨j, hj⟩ : T) from rfl, hCardLe]
      simp [hjAux]
    · rw [show w j = w (⟨j, hj⟩ : T) from rfl, hCardLe]
      simp [Subtype.ext_iff, hjAux]
    have hComponents : Matrix.mulVec J' (fun j : {i : ι // i ∉ T} => MvPowerSeries.pderiv t (w j)) =
        fun i : {i : ι // i ∉ T} => -aeval w (pderiv (t : ι) (polys5 i)) := by
      funext i
      have hc := pderiv_aeval (polys5 i) w t
      rw [hw i i.2, map_zero, ← Fintype.sum_subtype_add_sum_subtype (· ∈ T)] at hc
      simp only [hCardLe, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true] at hc
      rw [eq_neg_iff_add_eq_zero, add_comm, hc]
      rfl
    have hUpper2 := congrFun (congrArg (fun v => Matrix.mulVec J'.adjugate v) hComponents) ⟨j, hj⟩
    simp only [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      Pi.smul_apply, smul_eq_mul] at hUpper2
    rw [AlgHom.map_det, ← hJ', hUpper2, map_sum, hJ', ← AlgHom.map_adjugate]
    simp only [Matrix.mulVec, dotProduct, AlgHom.mapMatrix_apply, Matrix.map_apply, map_mul,
      map_neg]

end ArithmeticResults.GeneratedCotangent2.LocalHeightEstimates
