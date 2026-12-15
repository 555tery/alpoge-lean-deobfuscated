/- Reading edition
Bounds total degree under integer coefficient maps and proves growth function iterate
inequalities, then combines them to derive kernel generation bounds over fields from
lifted hypotheses.
-/

module
public import P.Arithmetic.P.PolynomialCoefficientLinearization
public import P.Arithmetic.B.BoundedIntegerKernelBasis
public import P.Vojta.G.GrowthIterationAndJumpClosure

@[expose] public section

noncomputable section
namespace ArithmeticCore.Specialization12
open MvPolynomial ArithmeticCore.V.Vojta Matrix Fintype
open scoped Nat

theorem totalDegree_castMap_le {Λ σ : Type} [CommRing Λ] (p : MvPolynomial σ ℤ) :
    (castPoly2 Λ p).totalDegree ≤ p.totalDegree := by
  unfold totalDegree
  exact Finset.sup_mono (support_map_subset _ _)

theorem growth_iterate_bounds4 {G : ℕ → ℕ} (hG : Good G) {g n a b β : ℕ} (hn : n ≤ g) (ha : a ≤ g) (hb
    : b ≤ g)
    (hβ : β ≤ G g) :
    n + b + b * (β + 1) ^ n ≤ G^[6] g ∧
      (b * (β + 1) ^ n + 1)! * (a * (β + g + 1) ^ n * (2 ^ g * 2 ^ g) + 1) ^ (b * (β + 1) ^ n + 1)
          ≤ G^[9] g ∧
      (b * (β + 1) ^ n + 1)! * (a * (β + g + 1) ^ n * (2 ^ g * 2 ^ g) + 1) ^ (b * (β + 1) ^ n + 1)
          + n * β +
        (β + 1) ^ n ≤ G^[11] g := by
  have g1 : g ≤ G^[1] g := hG.le_growth_iterate 1 g
  have hBetaLower2 : β ≤ G^[1] g := by simpa using hβ
  have oneUnitWitt : 1 ≤ G^[1] g := by have := hG.lowerTail g; simp only [Function.iterate_one]; omega
  have s2 : β + g ≤ G^[2] g := hG.val_add_le hBetaLower2 g1
  have hBetaBound2 : β + 1 ≤ G^[2] g := hG.val_add_le hBetaLower2 oneUnitWitt
  have hSumEstimate3 : β + g + 1 ≤ G^[3] g := hG.val_add_le s2 (hG.up oneUnitWitt (by norm_num))
  have hSucc : (β + g + 1) ^ n ≤ G^[4] g := hG.twice_pow_le hSumEstimate3 (hG.up (hn.trans g1) (by norm_num))
  have fourCoordinateTensor : (β + 1) ^ n ≤ G^[4] g := hG.twice_pow_le (hG.up hBetaBound2 (by norm_num)) (hG.up (hn.trans g1) (by
      norm_num))
  have hasBoundedChartData : a * (β + g + 1) ^ n ≤ G^[5] g := hG.val_prod_le_add (hG.up (ha.trans g1) (by norm_num)) hSucc
  have ValuativeCertificate : b * (β + 1) ^ n ≤ G^[5] g := hG.val_prod_le_add (hG.up (hb.trans g1) (by norm_num)) fourCoordinateTensor
  have t2 : 2 ^ g ≤ G^[2] g := hG.two_pow_le_growth g1
  have hEstimate13 : 2 ^ g * 2 ^ g ≤ G^[3] g := hG.val_prod_le_add t2 t2
  have admitsBoundedChart : a * (β + g + 1) ^ n * (2 ^ g * 2 ^ g) ≤ G^[6] g := hG.val_prod_le_add hasBoundedChartData (hG.up hEstimate13 (by norm_num))
  have AffineCoverSections : a * (β + g + 1) ^ n * (2 ^ g * 2 ^ g) + 1 ≤ G^[7] g := hG.val_add_le admitsBoundedChart (hG.up oneUnitWitt (by
      norm_num))
  have growthStatement : b * (β + 1) ^ n + 1 ≤ G^[6] g := hG.val_add_le ValuativeCertificate (hG.up oneUnitWitt (by norm_num))
  have FermionicMatrices : (b * (β + 1) ^ n + 1)! ≤ G^[7] g := hG.factorial_le_growth growthStatement
  have hRateLe := hG.twice_pow_le AffineCoverSections (hG.up growthStatement (by norm_num : 6 ≤ 7))
  have DominatesAckNine := hG.val_prod_le_add (hG.up FermionicMatrices (by norm_num : 7 ≤ 8)) hRateLe
  have nβ : n * β ≤ G^[2] g := hG.val_prod_le_add (hn.trans g1) hBetaLower2
  have DominatesAckTen := hG.val_add_le DominatesAckNine (hG.up nβ (by norm_num : 2 ≤ 9))
  have hValAddBound := hG.val_add_le DominatesAckTen (hG.up fourCoordinateTensor (by norm_num : 4 ≤ 10))
  have N2 : n + b ≤ G^[2] g := hG.val_add_le (hn.trans g1) (hb.trans g1)
  exact ⟨hG.val_add_le (hG.up N2 (by norm_num)) ValuativeCertificate, DominatesAckNine, hValAddBound⟩

theorem field_kernel_bound_of_lift : FieldSyzygyFromImportedBound := by
  intro hH G G' hL hD g σ μ ι _ _ _ A hA
  classical
  obtain ⟨hcard, hAStep⟩ := hA
  have hG := hL.1
  set n := card σ with hn
  set β := recursiveDegreeBound n g with hBetaDef
  have hβ : β ≤ G g := hD n g (by omega)
  have hdeg : ∀ m i, (A m i).totalDegree ≤ g := fun m i => (hAStep m i).1
  obtain ⟨d, v, hdNonneg, hdBound2, hValMax, hTAux2, hSpan⟩ :=
    BoundedIntegerKernel2.exists_bounded_kernel_spanning_set (Homogenization.coefficientMatrix3 A β (β + g)) (H := 2 ^ g)
      (fun p q => Homogenization.abs_coeffMatrix_entry_le hAStep p q)
  obtain ⟨hS1, hS2, hSBound⟩ := growth_iterate_bounds4 hG (n := n) (a := card μ) (b := card ι) (by omega)
      (by omega)
    (by omega) hβ
  set K := (card ι * (β + 1) ^ n + 1)! * (card μ * (β + g + 1) ^ n * (2 ^ g * 2 ^ g) + 1) ^
    (card ι * (β + 1) ^ n + 1) with hK
  have hbound : BoundedIntegerKernel2.bound (μ × Homogenization.degreeBox σ (β + g)) (ι × Homogenization.degreeBox σ β) (2 ^
      g) = (K : ℤ) := by
    simp only [BoundedIntegerKernel2.bound, Fintype.card_prod, Fintype.card_coe, Homogenization.card_degreeBox, hK]
    push_cast
    ring
  rw [hbound] at hdBound2 hValMax
  have hVControl : ∀ j c, (v j c).natAbs ≤ 2 ^ K := by
    intro j c
    have h1 : ((v j c).natAbs : ℤ) ≤ K := by rw [← Int.abs_eq_natAbs]; exact hValMax j c
    have h2 : K < 2 ^ K := Nat.lt_two_pow_self
    omega
  set e := Fintype.equivFin (ι × Homogenization.degreeBox σ β)
  refine ⟨card (ι × Homogenization.degreeBox σ β), Matrix.of fun i k => Homogenization.toMvPolynomial2 β (v (e.symm k)) i,
      ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_coe, Homogenization.card_degreeBox]
    exact hL.le hS1 (by norm_num)
  · intro i k
    exact (polynomial_bound_properties2 σ σ _ _ _ 0).1 (hL.le hSBound (by norm_num)) (Homogenization.bounded_asUnivariate_of_coeff_bound _ (hVControl _) i)
  · refine Matrix.ext fun m k => ?_
    have := congrFun (Homogenization.mulVec_eq_zero_of_coeffMatrix_int hdeg (hTAux2 (e.symm k))) m
    simpa [Matrix.mul_apply, mulVec, dotProduct] using this
  · intro Λ _ hF hu x hx
    have hDLeG : d.natAbs ≤ G' g := by
      have h1 : (d.natAbs : ℤ) ≤ K := by rw [← Int.abs_eq_natAbs]; exact hdBound2
      have h2 : K ≤ G' g := hL.le hS2 (by norm_num)
      omega
    have hDUnit : IsUnit ((d : ℤ) : Λ) := by
      have hdvd : d ∣ ((G' g)! : ℤ) :=
        Int.natAbs_dvd.mp (by exact_mod_cast Nat.dvd_factorial (Int.natAbs_pos.mpr hdNonneg) hDLeG)
      obtain ⟨c, hc⟩ := hdvd
      have hc' : ((G' g)! : Λ) = (d : Λ) * (c : Λ) := by
        exact_mod_cast congrArg (Int.cast : ℤ → Λ) hc
      rw [hc'] at hu
      exact isUnit_of_mul_isUnit_left hu
    let _ : Field Λ := hF.toField
    have hSolution := hH g Λ σ μ ι (A.map (castPoly2 Λ)) (by omega)
      (fun m i => (totalDegree_castMap_le (A m i)).trans (hdeg m i))
    have hx' := hSolution.1 x hx
    set B : Matrix ι (Fin (card (ι × Homogenization.degreeBox σ β))) (MvPolynomial σ ℤ) :=
      Matrix.of fun i k => Homogenization.toMvPolynomial2 β (v (e.symm k)) i with hB
    have hcols : Submodule.span (MvPolynomial σ Λ)
        {y | A.map (castPoly2 Λ) *ᵥ y = 0 ∧ ∀ i, (y i).totalDegree ≤ recursiveDegreeBound (card σ) g} ≤
        LinearMap.range (B.map (castPoly2 Λ)).mulVecLin := by
      rw [Submodule.span_le]
      rintro y ⟨hy0, hyStep⟩
      obtain ⟨a, ha⟩ := hSpan Λ hDUnit (Homogenization.coeffVector2 β y)
        (by simpa using Homogenization.coeffMatrix_mulVec_coeffs_eq_zero hyStep hy0 (β + g))
      have hyComb : y = ∑ j, (C (a j) : MvPolynomial σ Λ) • Homogenization.toMvPolynomial2 β (fun q => (v j q : Λ)) :=
          by
        rw [← Homogenization.asUnivariate_sum_smul, ← ha, Homogenization.asUnivariate_coeffVector_eq hyStep]
      rw [SetLike.mem_coe, hyComb]
      refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ⟨Pi.single (e j) 1, ?_⟩
      funext i
      simp [hB, Homogenization.intMap_asUnivariate]
    obtain ⟨z, hz⟩ := hcols hx'
    exact ⟨z, hz⟩

end ArithmeticCore.Specialization12
