/- Reading edition
Factors a homogeneous binary form over Witt vectors when its reduction is squarefree and
its leading coefficient is nonzero modulo p, with pairwise distinct reduced factors.
-/

import P.ExplicitBounds.W.WittAdicCompletenessAndRootLifting
import P.ExplicitBounds.B.BinaryFormDehomogenizationPart2

section

noncomputable section
namespace ArithBounds.RothTheorem2
open ArithmeticCore ArithmeticCore.WeightedFormValues
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

theorem exists_separated_witt_linear_factors (p : ℕ) [Fact p.Prime] (d : ℕ) (F : MvPolynomial (Fin 2) ℤ)
    (hd : 1 ≤ d) (hF : F.IsHomogeneous d) (hp : ¬ (p : ℤ) ∣ evalBinaryPoly F 1 0)
    (hsq : Squarefree (MvPolynomial.map (Int.castRingHom (PrimeCoordinates.PrimeFieldClosure p)) F)) :
    ∃ α β : Fin d → WittVector p (PrimeCoordinates.PrimeFieldClosure p),
      MvPolynomial.map (Int.castRingHom (WittVector p (PrimeCoordinates.PrimeFieldClosure p))) F =
        ∏ i, (C (α i) * X 0 + C (β i) * X 1) ∧
      (∀ i, (α i).coeff 0 ≠ 0) ∧ ∀ i j, i ≠ j → (α i * β j - α j * β i).coeff 0 ≠ 0 := by
  classical
  have hφ : ∀ x : WittVector p (PrimeCoordinates.PrimeFieldClosure p), WittVector.constantCoeff x = x.coeff 0 :=
      fun _ => rfl
  have hφc : (WittVector.constantCoeff : WittVector p (PrimeCoordinates.PrimeFieldClosure p) →+*
      PrimeCoordinates.PrimeFieldClosure p).comp
      (Int.castRingHom (WittVector p (PrimeCoordinates.PrimeFieldClosure p))) = Int.castRingHom (PrimeCoordinates.PrimeFieldClosure p) :=
    RingHom.ext_int _ _
  have hc : (dehomogenizeBinary ℤ F).coeff d = evalBinaryPoly F 1 0 := by
    rw [dehomogenize_binary_coeff hF le_rfl, evalBinaryPoly, eval_one_zero_eq_coeff hF]
    simp
  have hunit : Int.castRingHom (PrimeCoordinates.PrimeFieldClosure p) (evalBinaryPoly F 1 0) ≠ 0 := by
    rw [eq_intCast, Ne, CharP.intCast_eq_zero_iff (PrimeCoordinates.PrimeFieldClosure p) p]
    exact hp
  obtain ⟨reducedPoly, hGMap⟩ : ∃ g : Polynomial (PrimeCoordinates.PrimeFieldClosure p), g = (dehomogenizeBinary ℤ F).map
      (Int.castRingHom (PrimeCoordinates.PrimeFieldClosure p)) :=
    ⟨_, rfl⟩
  have hMapFHomog : (MvPolynomial.map (Int.castRingHom (PrimeCoordinates.PrimeFieldClosure p)) F).IsHomogeneous d := hF.map _
  have hReductionEqG : dehomogenizeBinary (PrimeCoordinates.PrimeFieldClosure p) (MvPolynomial.map (Int.castRingHom
      (PrimeCoordinates.PrimeFieldClosure p)) F) =
      reducedPoly := by
    rw [dehomogenize_binary_map, hGMap]
  have hGSquarefree : Squarefree reducedPoly := by rw [← hReductionEqG]; exact squarefree_dehomogenize_binary hMapFHomog hsq
  have hGCoeffNe : reducedPoly.coeff d ≠ 0 := by rw [hGMap, Polynomial.coeff_map, hc]; exact hunit
  have hGDegreeEq : reducedPoly.natDegree = d :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
        (by rw [← hReductionEqG]; exact dehomogenize_binary_nat_degree_le hMapFHomog) hGCoeffNe
  have hsep : reducedPoly.Separable := by
    first
    | exact PerfectField.separable_iff_squarefree.mpr hGSquarefree
    | exact (PerfectField.separable_iff_squarefree (f := reducedPoly)).2 hGSquarefree
  have hnd : reducedPoly.roots.Nodup := Polynomial.nodup_roots hsep
  have hGNe : reducedPoly ≠ 0 := fun h => hGCoeffNe (by rw [h, Polynomial.coeff_zero])
  have hcard : Multiset.card reducedPoly.roots = d := by
    rw [← hGDegreeEq]
    first
    | exact IsAlgClosed.card_roots_eq_natDegree
    | exact Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits reducedPoly)
    | exact (Polynomial.natDegree_eq_card_roots2 (IsAlgClosed.splits reducedPoly)).symm
  have hGRootsCard : reducedPoly.roots.toFinset.card = d := by rw [Multiset.toFinset_card_of_nodup hnd, hcard]
  obtain ⟨r, hRSpec⟩ : ∃ r : Fin d → PrimeCoordinates.PrimeFieldClosure p,
      r = fun i => ((reducedPoly.roots.toFinset.equivFinOfCardEq hGRootsCard).symm i : PrimeCoordinates.PrimeFieldClosure p) := ⟨_, rfl⟩
  have hRInjective : Function.Injective r := by
    intro i j h
    rw [hRSpec] at h
    exact (reducedPoly.roots.toFinset.equivFinOfCardEq hGRootsCard).symm.injective (Subtype.ext h)
  have hRoots : ∀ i, reducedPoly.IsRoot (r i) := by
    intro i
    have hm := ((reducedPoly.roots.toFinset.equivFinOfCardEq hGRootsCard).symm i).2
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hGNe] at hm
    rw [hRSpec]
    exact hm
  have hDerivativeNeZero : ∀ i, reducedPoly.derivative.eval (r i) ≠ 0 := fun i =>
    Polynomial.Separable.eval₂_derivative_ne_zero (RingHom.id _) hsep (hRoots i)
  obtain ⟨liftPoly, hLiftSpec⟩ : ∃ g : Polynomial (WittVector p (PrimeCoordinates.PrimeFieldClosure p)),
      g = (dehomogenizeBinary ℤ F).map (Int.castRingHom (WittVector p (PrimeCoordinates.PrimeFieldClosure p))) := ⟨_, rfl⟩
  have hMapConstantCoeff : liftPoly.map WittVector.constantCoeff = reducedPoly := by
    rw [hLiftSpec, Polynomial.map_map, hφc, hGMap]
  have hCoeffD : liftPoly.coeff d = Int.castRingHom (WittVector p (PrimeCoordinates.PrimeFieldClosure p)) (evalBinaryPoly F 1 0) := by
    rw [hLiftSpec, Polynomial.coeff_map, hc]
  have hCoeffDZero : (liftPoly.coeff d).coeff 0 = Int.castRingHom (PrimeCoordinates.PrimeFieldClosure p) (evalBinaryPoly F 1 0) := by
    rw [hCoeffD, ← hφ, ← RingHom.comp_apply, hφc]
  have hCoeffDUnit : IsUnit (liftPoly.coeff d) := by
    refine WittVector.isUnit_of_coeff_zero_ne_zero (p := p) (k := PrimeCoordinates.PrimeFieldClosure p) _ ?_
    rw [hCoeffDZero]
    exact hunit
  have hNatDegree : liftPoly.natDegree = d :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
      (by rw [hLiftSpec]; exact Polynomial.natDegree_map_le.trans (dehomogenize_binary_nat_degree_le hF))
          hCoeffDUnit.ne_zero
  have hLeadingCoeff : liftPoly.leadingCoeff = liftPoly.coeff d := by rw [Polynomial.leadingCoeff, hNatDegree]
  have hlift : ∀ i, ∃ ρ : WittVector p (PrimeCoordinates.PrimeFieldClosure p), liftPoly.eval ρ = 0 ∧ ρ.coeff 0 = r i := by
    intro i
    refine PolynomialLifting2.exists_witt_root_of_simple_root2 p liftPoly (by rw [hLeadingCoeff]; exact hCoeffDUnit)
        (r i) ?_ ?_
    · rw [hMapConstantCoeff]; exact hRoots i
    · rw [hMapConstantCoeff]; exact hDerivativeNeZero i
  choose ρ hρ hρr using hlift
  have hRhoInj : Function.Injective ρ := fun i j h => hRInjective (by rw [← hρr i, ← hρr j, h])
  have hLiftNeZero : liftPoly ≠ 0 := fun h => hCoeffDUnit.ne_zero (by rw [h, Polynomial.coeff_zero])
  have hle : Finset.univ.val.map ρ ≤ liftPoly.roots := by
    rw [Multiset.le_iff_subset (Finset.univ.nodup.map hRhoInj)]
    intro x hx
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp hx
    exact (Polynomial.mem_roots hLiftNeZero).mpr (hρ i)
  have hRhoCard : Multiset.card (Finset.univ.val.map ρ) = d := by
    rw [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin]
  have hroots : liftPoly.roots = Finset.univ.val.map ρ := by
    refine (Multiset.eq_of_le_of_card_le hle ?_).symm
    rw [hRhoCard, ← hNatDegree]
    exact Polynomial.card_roots' liftPoly
  have hFactorization : liftPoly = Polynomial.C (liftPoly.coeff d) * ∏ i, (Polynomial.X - Polynomial.C (ρ i)) := by
    have h := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C (p := liftPoly)
        (by rw [hroots, hRhoCard, hNatDegree])
    rw [hroots, Multiset.map_map, hLeadingCoeff] at h
    rw [Finset.prod_eq_multiset_prod]
    exact h.symm
  obtain ⟨α, hα⟩ : ∃ α : Fin d → WittVector p (PrimeCoordinates.PrimeFieldClosure p),
      α = fun i => if i = ⟨0, hd⟩ then liftPoly.coeff d else 1 := ⟨_, rfl⟩
  have hα0 : ∀ i, (α i).coeff 0 ≠ 0 := by
    intro i
    by_cases hi : i = ⟨0, hd⟩
    · have e : α i = liftPoly.coeff d := by rw [hα]; exact if_pos hi
      rw [e, hCoeffDZero]
      exact hunit
    · have e : α i = 1 := by rw [hα]; exact if_neg hi
      rw [e, ← hφ, map_one]
      exact one_ne_zero
  have hProdAlpha : ∏ i, α i = liftPoly.coeff d := by
    rw [hα]
    simp [Finset.prod_ite_eq']
  have hFactors : ∀ i, dehomogenizeBinary (WittVector p (PrimeCoordinates.PrimeFieldClosure p))
      (C (α i) * X 0 + C (-(α i * ρ i)) * X 1) =
      Polynomial.C (α i) * (Polynomial.X - Polynomial.C (ρ i)) := by
    intro i
    simp [dehomogenizeBinary, Polynomial.algebraMap_apply] <;> ring
  refine ⟨α, fun i => -(α i * ρ i), ?_, hα0, ?_⟩
  · refine eq_of_dehomogenize_binary_eq (hF.map _) ?_ ?_
    · have h := IsHomogeneous.prod Finset.univ
        (fun i => (C (α i) * X 0 + C (-(α i * ρ i)) * X 1 : MvPolynomial (Fin 2)
            (WittVector p (PrimeCoordinates.PrimeFieldClosure p))))
        (fun _ => 1)
        (fun i _ => (isHomogeneous_C_mul_X _ (0 : Fin 2)).add (isHomogeneous_C_mul_X _ (1 : Fin 2)))
      simpa using h
    · rw [dehomogenize_binary_map, ← hLiftSpec, map_prod]
      simp only [hFactors]
      rw [Finset.prod_mul_distrib, ← map_prod Polynomial.C, hProdAlpha]
      exact hFactorization
  · intro i j hij
    show (α i * -(α j * ρ j) - α j * -(α i * ρ i)).coeff 0 ≠ 0
    have e : α i * -(α j * ρ j) - α j * -(α i * ρ i) = α i * α j * (ρ i - ρ j) := by ring
    rw [e, ← hφ, map_mul, map_mul, map_sub]
    simp only [hφ, hρr]
    exact mul_ne_zero (mul_ne_zero (hα0 i) (hα0 j)) (sub_ne_zero.mpr (hRInjective.ne hij))

end ArithBounds.RothTheorem2
