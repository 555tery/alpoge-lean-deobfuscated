/- Reading edition
Uses Galois invariance of subgroup sums and a cubic splitting field bound to construct
period data over a number field of degree at most 36 times the base degree.
-/

import Mathlib
import P.AdditionalResults.I.IsogenyHeightBoundAssembly
import P.AdditionalResults.C.CyclicTorsionOverlattice
import P.AdditionalResults.S.SubgroupBaseChangeAndSplittingDegree
import P.AdditionalResults.G.GaloisDescentForSubgroupPolynomials
import P.AdditionalResults.L.LegendreFrameCoordinateEquivalence
import P.AdditionalResults.L.LegendrePointFieldEmbedding

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.PeriodMethod.SubgroupFieldDescent

open Polynomial WeierstrassCurve.Affine CyclicIsogenyBounds.F CyclicIsogenyBounds.F.SubgroupDescent

noncomputable section

section ConjugacyDensity

variable {K : Type} [Field K] [CharZero K]

local notation "baseFieldClosure" => AlgebraicClosure K

theorem exists_frame_of_legendre_model (W : WeierstrassCurve K) [W.IsElliptic] (l : baseFieldClosure) (hl : HasLegendreParameter W l) :
    ∃ fr : Frame W, fr.lam = l := by
  obtain ⟨approxFamily, hStd⟩ := hl
  have hB2Eq := congrArg WeierstrassCurve.b₂ hStd
  have hB4Eq := congrArg WeierstrassCurve.b₄ hStd
  have hB6Eq := congrArg WeierstrassCurve.b₆ hStd
  have hD := congrArg WeierstrassCurve.Δ hStd
  rw [WeierstrassCurve.variableChange_b₂,
    show (W.baseChange baseFieldClosure).b₂ = algebraMap K baseFieldClosure W.b₂ from WeierstrassCurve.map_b₂ ..,
    show (legendreCurveAt l).b₂ = -4 * (1 + l) by simp [WeierstrassCurve.b₂, legendreCurveAt, legendreA2Coeff]; ring] at hB2Eq
  rw [WeierstrassCurve.variableChange_b₄,
    show (W.baseChange baseFieldClosure).b₂ = algebraMap K baseFieldClosure W.b₂ from WeierstrassCurve.map_b₂ ..,
    show (W.baseChange baseFieldClosure).b₄ = algebraMap K baseFieldClosure W.b₄ from WeierstrassCurve.map_b₄ ..,
    show (legendreCurveAt l).b₄ = 2 * l by simp [WeierstrassCurve.b₄, legendreCurveAt, legendreA2Coeff]] at hB4Eq
  rw [WeierstrassCurve.variableChange_b₆,
    show (W.baseChange baseFieldClosure).b₂ = algebraMap K baseFieldClosure W.b₂ from WeierstrassCurve.map_b₂ ..,
    show (W.baseChange baseFieldClosure).b₄ = algebraMap K baseFieldClosure W.b₄ from WeierstrassCurve.map_b₄ ..,
    show (W.baseChange baseFieldClosure).b₆ = algebraMap K baseFieldClosure W.b₆ from WeierstrassCurve.map_b₆ ..,
    show (legendreCurveAt l).b₆ = 0 by simp [WeierstrassCurve.b₆, legendreCurveAt, legendreA2Coeff]] at hB6Eq
  rw [WeierstrassCurve.variableChange_Δ,
    show (W.baseChange baseFieldClosure).Δ = algebraMap K baseFieldClosure W.Δ from WeierstrassCurve.map_Δ ..,
    show (legendreCurveAt l).Δ = 16 * l ^ 2 * (l - 1) ^ 2 by
      simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
        WeierstrassCurve.b₈, legendreCurveAt, legendreA2Coeff]; ring] at hD
  rw [Units.val_inv_eq_inv_val] at hB2Eq hB4Eq hB6Eq hD
  have hu : (approxFamily.u : baseFieldClosure) ≠ 0 := Units.ne_zero _
  have hb2 : algebraMap K baseFieldClosure W.b₂ = -4 * (1 + l) * (approxFamily.u : baseFieldClosure) ^ 2 - 12 * approxFamily.r := by
    field_simp at hB2Eq; linear_combination hB2Eq
  have hB4Map : algebraMap K baseFieldClosure W.b₄ =
      2 * l * (approxFamily.u : baseFieldClosure) ^ 4 - approxFamily.r * algebraMap K baseFieldClosure W.b₂ - 6 * approxFamily.r ^ 2 := by
    field_simp at hB4Eq; linear_combination hB4Eq
  have hB6Map : algebraMap K baseFieldClosure W.b₆ = -(2 * approxFamily.r * algebraMap K baseFieldClosure W.b₄) -
      approxFamily.r ^ 2 * algebraMap K baseFieldClosure W.b₂ - 4 * approxFamily.r ^ 3 := by
    field_simp at hB6Eq; linear_combination hB6Eq
  have hDeltaNeZero : algebraMap K baseFieldClosure W.Δ ≠ 0 :=
    (map_ne_zero (algebraMap K baseFieldClosure)).mpr W.isUnit_Δ.ne_zero
  have hDiscNeZero : 16 * l ^ 2 * (l - 1) ^ 2 ≠ 0 := by
    rw [← hD]; exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hu)) hDeltaNeZero
  have hNe19 : l ≠ 0 := fun h => hDiscNeZero (by rw [h]; ring)
  have hNeZero33 : l - 1 ≠ 0 := fun h => hDiscNeZero (by rw [h]; ring)
  have hu2 : (approxFamily.u : baseFieldClosure) ^ 2 ≠ 0 := pow_ne_zero _ hu
  have hRootNeOne : approxFamily.r ≠ approxFamily.r + (approxFamily.u : baseFieldClosure) ^ 2 := fun h => hu2 (by linear_combination -h)
  have hRootNeLam : approxFamily.r ≠ approxFamily.r + (approxFamily.u : baseFieldClosure) ^ 2 * l :=
    fun h => mul_ne_zero hu2 hNe19 (by linear_combination -h)
  have h12 : approxFamily.r + (approxFamily.u : baseFieldClosure) ^ 2 ≠ approxFamily.r + (approxFamily.u : baseFieldClosure) ^ 2 * l :=
    fun h => mul_ne_zero hu2 hNeZero33 (by linear_combination -h)
  refine ⟨⟨![approxFamily.r, approxFamily.r + (approxFamily.u : baseFieldClosure) ^ 2, approxFamily.r + (approxFamily.u : baseFieldClosure) ^ 2 * l], (approxFamily.u : baseFieldClosure), ?_, ?_, ?_⟩, ?_⟩
  · intro i
    fin_cases i <;> simp [WeierstrassCurve.twoTorsionPolynomial, Cubic.toPoly, map_ofNat]
    · linear_combination hB6Map + 2 * (approxFamily.r - approxFamily.r) * hB4Map + (approxFamily.r - approxFamily.r) ^ 2 * hb2
    · linear_combination hB6Map + 2 * (approxFamily.u : baseFieldClosure) ^ 2 * hB4Map + ((approxFamily.u : baseFieldClosure) ^ 2) ^ 2 * hb2
    · linear_combination hB6Map + 2 * ((approxFamily.u : baseFieldClosure) ^ 2 * l) * hB4Map + ((approxFamily.u : baseFieldClosure) ^ 2 * l) ^ 2 * hb2
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp at h ⊢ <;>
      first | exact hNe19 h | exact hNe19 h.symm | exact hNeZero33 (sub_eq_zero.mpr h)
  · simp
  · simp [Frame.lam]

end ConjugacyDensity

theorem adjoin_cubic_roots_finrank_le_six {F E : Type} [Field F] [CharZero F] [Field E] [Algebra F E]
    [IsAlgClosed E] (p : F[X]) (hp : p.natDegree ≤ 3) :
    Module.finrank F (IntermediateField.adjoin F (p.rootSet E)) ≤ 6 := by
  have hsplit : (p.map (algebraMap F E)).Splits := IsAlgClosed.splits _
  have : Fact (p.map (algebraMap F E)).Splits := ⟨hsplit⟩
  have : p.IsSplittingField F (IntermediateField.adjoin F (p.rootSet E)) :=
    IntermediateField.adjoin_rootSet_isSplittingField hsplit
  have : Normal F p.SplittingField := Normal.of_isSplittingField p
  have : IsGalois F p.SplittingField := {}
  have h1 : Nat.card p.Gal = Module.finrank F p.SplittingField := IsGalois.card_aut_eq_finrank F _
  have h2 : Module.finrank F (IntermediateField.adjoin F (p.rootSet E)) =
      Module.finrank F p.SplittingField :=
    (IsSplittingField.algEquiv (IntermediateField.adjoin F (p.rootSet E)) p).toLinearEquiv.finrank_eq
  have h3 : Nat.card p.Gal ≤ Nat.card (Equiv.Perm (p.rootSet E)) :=
    Nat.card_le_card_of_injective _ (Gal.galActionHom_injective p E)
  have h4 : Nat.card (p.rootSet E) ≤ 3 := by
    rw [Nat.card_coe_set_eq]
    exact (Polynomial.ncard_rootSet_le _ _).trans hp
  have h5 : Nat.card (Equiv.Perm (p.rootSet E)) ≤ 6 := by
    rw [Nat.card_perm]
    exact (Nat.factorial_le h4).trans (by decide)
  omega

section Main

variable {K : Type} [Field K] [NumberField K]

local notation "baseFieldClosure" => AlgebraicClosure K

theorem frame_point_map_add : FrameModelAdditivity := fun K _ _ W _ fr => (CyclicIsogenyBounds.C.frame_model_additive_bijection K W fr).2.1

theorem mem_two_torsion_field_of_fixed {W : WeierstrassCurve K} (fr : Frame W) (x : baseFieldClosure)
    (h : ∀ σ : baseFieldClosure ≃ₐ[K] baseFieldClosure, (∀ i, σ (fr.e i) = fr.e i) → σ x = x) : x ∈ PrimeFieldClosure2 W := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup (PrimeFieldClosure2 W), IntermediateField.mem_fixedField_iff]
  intro σ hσ
  rw [IntermediateField.mem_fixingSubgroup_iff] at hσ
  exact h σ (fun j => hσ _ (fr.e_mem_splittingField j))

theorem subgroup_eval_sum_galois_fixed {W : WeierstrassCurve K} [W.IsElliptic] {N : ℕ} {T : CoordinateFamily W} (hS : AdmissibleSetup W N T)
    (fr : Frame W) (σ : baseFieldClosure ≃ₐ[K] baseFieldClosure) (he : ∀ i, σ (fr.e i) = fr.e i) (p : baseFieldClosure[X])
    (hp : p.map (σ : baseFieldClosure →+* baseFieldClosure) = p) :
    σ (∑ᶠ Q ∈ nonzeroSubgroupPoints fr.lam (fr.natSmulCancels N T N), p.eval (pointX2 Q)) =
      ∑ᶠ Q ∈ nonzeroSubgroupPoints fr.lam (fr.natSmulCancels N T N), p.eval (pointX2 Q) := by
  have hfin := finite_nonzero_subgroup_points frame_point_map_add hS fr (dvd_refl N)
  have e1 := AddEquiv.map_finsum_mem (σ : baseFieldClosure ≃+* baseFieldClosure).toAddEquiv (fun Q => p.eval (pointX2 Q)) hfin
  refine Eq.trans e1 ?_
  apply finsum_mem_eq_of_bijOn (conj σ (fixes_lambda_of_fixes_roots fr σ he)) (conj_bij_on_nonzero_subgroup frame_point_map_add hS fr N σ he)
  intro Q _
  rw [point_coordinate_conj]
  have e2 : (σ : baseFieldClosure →+* baseFieldClosure) (p.eval (pointX2 Q)) = (p.map (σ : baseFieldClosure →+* baseFieldClosure)).eval ((σ : baseFieldClosure →+* baseFieldClosure) (pointX2 Q)) := by
    rw [Polynomial.eval_map, Polynomial.eval₂_hom]
  rw [hp] at e2
  exact e2

theorem period_data_of_stable_subgroup : CyclicIsogenyBounds.PeriodMethod.IsogenyHeightAssembly.BoundedDegreePeriodData := by
  intro K _ _ W _ N l hLamCond hst hN
  obtain ⟨T, hT, hOrderEq⟩ := hst
  have hS : AdmissibleSetup W N T := ⟨hN, hT, hOrderEq⟩
  obtain ⟨fr, rfl⟩ := exists_frame_of_legendre_model W l hLamCond
  have hModelInj : Function.Injective (AddMonoidHom.mk' fr.point2 (frame_point_map_add K W fr)) :=
    (CyclicIsogenyBounds.C.frame_model_additive_bijection K W fr).2.2.1
  have hOrderTorsion : addOrderOf (fr.point2 T) = N := by
    rw [← hT]; exact addOrderOf_injective (AddMonoidHom.mk' fr.point2 (frame_point_map_add K W fr)) hModelInj T
  have hTorsionEq : fr.natSmulCancels N T N = AddSubgroup.zmultiples (fr.point2 T) := by
    simp [Frame.natSmulCancels, Nat.div_self (by omega : 0 < N)]
  have hFixedLam : ∀ σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K, σ fr.lam = fr.lam →
      (f fr.lam).map (σ : AlgebraicClosure K →+* AlgebraicClosure K) = f fr.lam := by
    intro σ hl; simp [f, hl]
  have hFirstClosure : subgroupDerivativeSum fr.lam (fr.natSmulCancels N T N) ∈ PrimeFieldClosure2 W := by
    apply mem_two_torsion_field_of_fixed fr
    intro σ he
    exact subgroup_eval_sum_galois_fixed hS fr σ he _ (by rw [← Polynomial.derivative_map, hFixedLam σ (fixes_lambda_of_fixes_roots fr σ he)])
  have hSecondClosure : subgroupCubicMoment fr.lam (fr.natSmulCancels N T N) ∈ PrimeFieldClosure2 W := by
    have e : subgroupCubicMoment fr.lam (fr.natSmulCancels N T N) = ∑ᶠ Q ∈ nonzeroSubgroupPoints fr.lam (fr.natSmulCancels N T N),
        (C 2 * f fr.lam + X * derivative (f fr.lam)).eval (pointX2 Q) := by
      unfold subgroupCubicMoment; apply finsum_mem_congr rfl; intro Q _; simp
    rw [e]
    apply mem_two_torsion_field_of_fixed fr
    intro σ he
    exact subgroup_eval_sum_galois_fixed hS fr σ he _ (by
      simp [Polynomial.map_add, Polynomial.map_mul, ← Polynomial.derivative_map,
        hFixedLam σ (fixes_lambda_of_fixes_roots fr σ he), map_ofNat])

  set C0 := fr.natSmulCancels N T N with hProdNonneg23
  have hl : fr.lam ∈ PrimeFieldClosure2 W := fr.lambdaInSplittingField.2
  have hNatMem : ∀ n : ℕ, ((n : AlgebraicClosure K)) ∈ PrimeFieldClosure2 W := fun n => natCast_mem (PrimeFieldClosure2 W) n
  have h4 : (4 : AlgebraicClosure K) ∈ PrimeFieldClosure2 W := by exact_mod_cast hNatMem 4
  have h5 : (5 : AlgebraicClosure K) ∈ PrimeFieldClosure2 W := by exact_mod_cast hNatMem 5
  have h7 : (7 : AlgebraicClosure K) ∈ PrimeFieldClosure2 W := by exact_mod_cast hNatMem 7
  have hAlphaMem : legendreA2Coeff fr.lam ∈ PrimeFieldClosure2 W := by unfold legendreA2Coeff; exact neg_mem (add_mem (one_mem _) hl)
  have hc1 : fr.lam - 5 * subgroupDerivativeSum fr.lam C0 ∈ PrimeFieldClosure2 W := sub_mem hl (mul_mem h5 hFirstClosure)
  have hc0 : -4 * legendreA2Coeff fr.lam * subgroupDerivativeSum fr.lam C0 - 7 * subgroupCubicMoment fr.lam C0 ∈ PrimeFieldClosure2 W :=
    sub_mem (mul_mem (mul_mem (neg_mem h4) hAlphaMem) hFirstClosure) (mul_mem h7 hSecondClosure)
  let cubicPoly : (PrimeFieldClosure2 W)[X] := X ^ 3 + C (⟨legendreA2Coeff fr.lam, hAlphaMem⟩ : PrimeFieldClosure2 W) * X ^ 2 +
    C (⟨fr.lam - 5 * subgroupDerivativeSum fr.lam C0, hc1⟩ : PrimeFieldClosure2 W) * X + C (⟨_, hc0⟩ : PrimeFieldClosure2 W)
  have hCubicMap : cubicPoly.map (algebraMap (PrimeFieldClosure2 W) (AlgebraicClosure K)) = g fr.lam C0 := by
    simp [cubicPoly, g]
  have hDegreeThree2 : cubicPoly.natDegree = 3 := by simp only [cubicPoly]; compute_degree!
  have hMonic7 : cubicPoly.Monic := by simp only [cubicPoly]; monicity!
  have hCubicNeZero : cubicPoly ≠ 0 := hMonic7.ne_zero
  set P := g fr.lam C0 with hPEq
  have hPMonic : P.Monic := by rw [← hCubicMap]; exact hMonic7.map _
  have hPdeg : P.natDegree = 3 := by rw [← hCubicMap, Polynomial.natDegree_map, hDegreeThree2]
  have hPSplits : P.Splits := IsAlgClosed.splits _
  have hcard : P.roots.card = 3 := by rw [splits_iff_card_roots.mp hPSplits, hPdeg]
  obtain ⟨a, b, c, habc⟩ := Multiset.card_eq_three.mp hcard
  have hP : P = (X - C a) * ((X - C b) * (X - C c)) := by
    rw [Splits.eq_prod_roots_of_monic hPSplits hPMonic, habc]
    simp

  let K1 : IntermediateField (PrimeFieldClosure2 W) (AlgebraicClosure K) := IntermediateField.adjoin (PrimeFieldClosure2 W) (cubicPoly.rootSet (AlgebraicClosure K))
  have hRootsMem : ∀ x : AlgebraicClosure K, P.eval x = 0 → x ∈ K1 := by
    intro x hx
    apply IntermediateField.subset_adjoin
    rw [Polynomial.mem_rootSet]
    refine ⟨hCubicNeZero, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hCubicMap]
    exact hx
  have ha : a ∈ K1 := hRootsMem a (by rw [hP]; simp)
  have hb : b ∈ K1 := hRootsMem b (by rw [hP]; simp)
  have hc : c ∈ K1 := hRootsMem c (by rw [hP]; simp)
  have hLamMem2 : fr.lam ∈ K1 := IntermediateField.algebraMap_mem K1 (⟨fr.lam, hl⟩ : PrimeFieldClosure2 W)
  have hfd : FiniteDimensional (PrimeFieldClosure2 W) K1 := by
    apply IntermediateField.finiteDimensional_adjoin
    intro x hx
    obtain ⟨h0, h1⟩ := Polynomial.mem_rootSet.mp hx
    exact (IsAlgebraic.isIntegral ⟨cubicPoly, h0, h1⟩)
  have hKFinite2 : FiniteDimensional ℚ K1 := Module.Finite.trans (PrimeFieldClosure2 W) K1
  have hNF : NumberField K1 :=
    { to_charZero := charZero_of_injective_algebraMap (algebraMap (PrimeFieldClosure2 W) K1).injective
      to_finiteDimensional := hKFinite2 }
  have hDegBound : Module.finrank ℚ K1 ≤ 36 * Module.finrank ℚ K := by
    have h1 := Module.finrank_mul_finrank ℚ (PrimeFieldClosure2 W) K1
    have h2 := CyclicIsogenyBounds.F.two_torsion_field_degree_bound K W
    have h3 := adjoin_cubic_roots_finrank_le_six (E := AlgebraicClosure K) cubicPoly (le_of_eq hDegreeThree2)
    rw [← h1]
    calc Module.finrank ℚ (PrimeFieldClosure2 W) * Module.finrank (PrimeFieldClosure2 W) K1 ≤ (6 * Module.finrank ℚ K) * 6 :=
          Nat.mul_le_mul h2 h3
      _ = 36 * Module.finrank ℚ K := by ring
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure K) := Algebra.IsAlgebraic.trans ℚ K _
  let ι : AlgebraicClosure K →+* ℂ :=
    (IsAlgClosed.lift (M := ℂ) (R := ℚ) (S := AlgebraicClosure K)).toRingHom
  obtain ⟨m, hEmbedding, hm⟩ := CyclicIsogenyBounds.C.exists_injective_legendre_point_map (AlgebraicClosure K) ℂ ι fr.lam
  have hFiniteC0 : Finite C0 := by
    rw [hTorsionEq]
    have hfo : IsOfFinAddOrder (fr.point2 T) := addOrderOf_pos_iff.mp (by omega)
    exact hfo.finite_zmultiples
  obtain ⟨_, _, _, _, hImage⟩ := CyclicIsogenyBounds.F.extended_subgroup_map_compatibility (AlgebraicClosure K) ℂ ι fr.lam m hm C0
  have hMapEq : C0.map m = AddSubgroup.zmultiples (m (fr.point2 T)) := by
    rw [hTorsionEq, AddMonoidHom.map_zmultiples]
  have hMappedOrder : addOrderOf (m (fr.point2 T)) = N := by
    rw [addOrderOf_injective m hEmbedding, hOrderTorsion]
  have hLamNeZero := CyclicIsogenyBounds.C.frame_lambda_nondegenerate K W fr
  have hNe19 : ι fr.lam ≠ 0 := (map_ne_zero ι).mpr hLamNeZero.1
  have hNeZero33 : ι fr.lam ≠ 1 := fun h => hLamNeZero.2 (ι.injective (h.trans (map_one ι).symm))
  obtain ⟨Λ, hPeriods, hLatticeSpec⟩ := exists_lattice_pair_of_torsion_point (ι fr.lam) hNe19 hNeZero33 (m (fr.point2 T)) N hN hMappedOrder
  refine ⟨ι, Λ, hPeriods, K1, inferInstance, hNF, ι.comp (algebraMap K1 (AlgebraicClosure K)),
    ⟨fr.lam, hLamMem2⟩, ![⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩], rfl, ?_, hDegBound⟩
  rw [hLatticeSpec, ← hMapEq, hImage, ← hPEq, hP]
  simp [Fin.prod_univ_three, Polynomial.map_mul, mul_assoc]

end Main

end

end CyclicIsogenyBounds.PeriodMethod.SubgroupFieldDescent

namespace CyclicIsogenyBounds.PeriodMethod

theorem bounded_degree_period_data : CyclicIsogenyBounds.PeriodMethod.IsogenyHeightAssembly.BoundedDegreePeriodData := SubgroupFieldDescent.period_data_of_stable_subgroup

end CyclicIsogenyBounds.PeriodMethod
