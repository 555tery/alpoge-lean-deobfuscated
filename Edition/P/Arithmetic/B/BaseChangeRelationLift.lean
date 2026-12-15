/- Reading edition
Shows that the p^{n−1} power of the zeroth Witt coefficient of an evaluated integer
polynomial equals its Frobenius lift, and uses this to prove relation lift membership over
the residue field.
-/

import P.Arithmetic.W.WittHomogenizationTransferConditions

noncomputable section
namespace ArithmeticCore.E.PositivelyHomogeneous
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

theorem coeff_zero_pow_aeval_eq_frobenius_lift {σ : Type} [Fintype σ] (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
    (n : ℕ) (P : MvPolynomial σ ℤ) :
    ((aeval (wittVariables p (fun _ : σ => n) K) P).coeff 0) ^ p ^ (n - 1) =
      wittFrobeniusSubstitution p (fun _ : σ => n) K (map (Int.castRingHom K) P) := by
  classical
  haveI : CharP (CoordPolynomial K (fun _ : σ => n)) p :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective _ K) p
  haveI : ExpChar (CoordPolynomial K (fun _ : σ => n)) p := ExpChar.prime (Fact.out : p.Prime)
  have h : (wittFrobeniusSubstitution p (fun _ : σ => n) K).toRingHom.comp (map (Int.castRingHom K)) =
      (iterateFrobenius (CoordPolynomial K (fun _ : σ => n)) p (n - 1)).comp
        ((WittVector.constantCoeff (p := p)).comp (aeval (wittVariables p (fun _ : σ => n) K)).toRingHom) := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun l => ?_)
    · exact RingHom.congr_fun (RingHom.ext_int (((wittFrobeniusSubstitution p (fun _ : σ => n) K).toRingHom.comp
        (map (Int.castRingHom K))).comp C) (((iterateFrobenius (CoordPolynomial K (fun _ : σ => n)) p (n - 1)).comp
        ((WittVector.constantCoeff (p := p)).comp (aeval (wittVariables p (fun _ : σ => n) K)).toRingHom)).comp C)) a
    · simp only [RingHom.coe_comp, Function.comp_apply, map_X, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, aeval_X, iterateFrobenius_def, wittFrobeniusSubstitution]
      rfl
  have := RingHom.congr_fun h P
  simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    iterateFrobenius_def] at this
  exact this.symm

theorem indexWeight_single_eq_one {σ : Type} (p : ℕ) [Fact p.Prime] (m : ℕ) (v : CoordIndex (fun _ : σ => m + 1))
    (hWitness : v.1.2 = 0) : indexWeight p (1 : σ → ℝ) (Finsupp.single v (p ^ m)) = 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [indexWeight, Finsupp.weight_apply, Pi.one_apply, one_mul]
  rw [Finsupp.sum_single_index (by simp)]
  simp only [coordWeight, hWitness, nsmul_eq_mul, Nat.cast_pow, zero_add, pow_one]
  rw [pow_succ]
  field_simp

theorem relation_lift_membership : RelationLiftMembership := by
  intro ι κ φ _ _ _ n s k hn hk τ ρ u p _ i
  haveI : CharP (PrimeCoordinates.PrimeFieldClosure p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (PrimeCoordinates.PrimeFieldClosure p)).injective p
  have hSpecialized := coeff_zero_pow_aeval_eq_frobenius_lift p (PrimeCoordinates.PrimeFieldClosure p) n (relationPolys (s := s) n k τ ρ u i)
  refine ⟨hSpecialized, ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hOneLe : 1 ≤ hSecondCoord k := by
    have hOneLePow := Nat.one_le_pow 8 k hk
    unfold hSecondCoord
    omega
  let v : CoordIndex (fun _ : RelationIndex κ φ s => m + 1) := ⟨(i, 0), Nat.succ_pos m⟩
  have hsupp : (X v ^ p ^ m : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : RelationIndex κ φ s => m + 1)).support =
      {Finsupp.single v (p ^ m)} := by
    classical
    rw [X_pow_eq_monomial]
    simp [support_monomial]
  have hPowMem := indexWeight_single_eq_one (σ := RelationIndex κ φ s) p m v rfl
  refine Submodule.mem_map.2 ⟨X v ^ p ^ m, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · refine (mem_weightedDegGeOne (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    exact hPowMem.ge
  · refine (mem_weightAtMost_iff (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    rw [hPowMem]
    exact_mod_cast hOneLe
  · simp only [AlgHom.toLinearMap_apply, map_pow, ev_X, Nat.add_sub_cancel]
    rfl

end ArithmeticCore.E.PositivelyHomogeneous
