/- Reading edition
Constructs compatible complex structures and proves that integral period endomorphisms
admit integral symplectic adjoints, with an additional scalar identity under the stated
factorization hypotheses.
-/

import P.Periods.S.SymplecticBidualityAndThetaSeparation
import P.Periods.G.GoodReductionStatementsOverAlgebraicClosure
import P.Periods.T.ThetaJetAnalyticityAndDerivativesPart2

section

open ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Matrix

variable {h : ℕ} (W : Matrix (Fin h) (Fin h) ℂ)

noncomputable def scaledTwistedTheta (κ : ℂ) (k : ℕ) (z : RealCoordinatePair (Fin h)) (l : (Fin h →
    ℤ) × (Fin h → ℤ)) : ℂ :=
  κ * twisted_translate 1 (scaledLatticePoint k l) (theta7 W) z

structure IsLatticeEndomorphism (v : RealCoordinatePair (Fin h) →ₗ[ℝ] RealCoordinatePair (Fin h)) : Prop where
  complex : ∃ M : Matrix _ _ ℂ, ∀ a, periodMap W (v a) = M *ᵥ periodMap W a
  integral : ∀ l, ∃ m, v (integerToRealPair l) = integerToRealPair m

structure IntegralQuasiPeriodicFunction (R : Subring ℂ) (r t : ℕ) (B : RealCoordinatePair (Fin h) → RealCoordinatePair (Fin h) →
    ℝ) (F : RealCoordinatePair (Fin h) → ℂ) : Prop where
  hTranslate6 : ∃ (v : RealCoordinatePair (Fin h) → Fin h → ℂ) (f : (Fin h → ℂ) → ℂ), Differentiable ℂ f ∧
    (∀ a, F a = expPiI (v a ⬝ᵥ periodMap W a) * f (periodMap W a)) ∧ ∀ a b,
      v a ⬝ᵥ periodMap W b = v b ⬝ᵥ periodMap W a + B a b
  period : ∀ l x, expPiI (B (r ^ 2 • integerToRealPair l) x) * F (x + r ^ 2 • integerToRealPair l) =
    ((-1) ^ (l.1 ⬝ᵥ l.2)) ^ t * F x
  value : ∀ (i : ℕ) l, F (scaledLatticePoint (r ^ i) l) ∈ R

end Reduction24

end

section

open ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Matrix

variable {g h k j n : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {W : Matrix (Fin h) (Fin h) ℂ} {κ ν ν' : ℂ}
    {R : Subring ℂ}
  {x z : RealCoordinatePair (Fin h)} {B B' : RealCoordinatePair (Fin h) → RealCoordinatePair (Fin h) →
    ℝ} {F G : RealCoordinatePair (Fin h) → ℂ} {v w : RealCoordinatePair (Fin h) →ₗ[ℝ] RealCoordinatePair (Fin h)}
  {Γ : Subgroup (RingAut ℂ)} {X : GaloisThetaSystem g k Γ} {N Q' : RealCoordinatePair (Fin g) →ₗ[ℝ] RealCoordinatePair
    (Fin h)} {Q : RealCoordinatePair (Fin h) →ₗ[ℝ] RealCoordinatePair (Fin g)}
  {q : ℕ}

private theorem exists_symplecticPairing_eq (φ : RealCoordinatePair (Fin h) →ₗ[ℝ] ℝ) :
    ∃ x, ∀ c, symplecticPairing3 x c = φ c := by
  refine ⟨(fun i => φ (0, Pi.single i 1), fun i => -φ (Pi.single i 1, 0)), fun c => ?_⟩
  have e : c = ∑ i, c.2 i • ((0, Pi.single i 1) : RealCoordinatePair (Fin h)) + ∑ i, c.1 i • (Pi.single i 1,
    0) := by
    ext i <;> simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply]
  conv_rhs => rw [e]
  simp only [map_add, map_sum, map_smul]
  simp [symplecticPairing3, dotProduct, mul_comm]

private theorem exists_compatible_complex_structure (hW : IsPeriodMatrix W) :
    ∃ J : RealCoordinatePair (Fin h) → RealCoordinatePair (Fin h),
    (∀ a, periodMap W (J a) = Complex.I • periodMap W a) ∧
      (∀ a b, symplecticPairing3 (J a) b = symplecticPairing3 (J b) a) ∧
      ∀ a, symplecticPairing3 (J a) a = 0 → a = 0 := by
  obtain ⟨P, hP⟩ := hW.exists_period_map_equiv
  obtain ⟨J, hIndexJ⟩ : ∃ J : RealCoordinatePair (Fin h) → RealCoordinatePair (Fin h), ∀ a,
    periodMap W (J a) = Complex.I • periodMap W a :=
    ⟨fun a => P.symm (Complex.I • P a), fun a => by rw [← hP, P.apply_symm_apply]⟩
  have im : ∀ a, (fun i => (periodMap W a i).im) = W.map Complex.im *ᵥ a.1 := fun a => by
    rw [← im_mul_vec_complexify]
    funext i
    simp [periodMap, complexifyVector]
  have re : ∀ a, (fun i => (periodMap W a i).re) = W.map Complex.im *ᵥ (J a).1 := fun a => by
    rw [← im, hIndexJ]
    funext i
    simp
  have hJJNeg : ∀ a, J (J a) = -a := fun a => P.injective (by
    rw [map_neg, hP, hIndexJ, hIndexJ, smul_smul, Complex.I_mul_I, neg_one_smul])
  have form : ∀ a b, symplecticPairing3 a b = a.1 ⬝ᵥ W.map Complex.im *ᵥ
    (J b).1 - b.1 ⬝ᵥ W.map Complex.im *ᵥ (J a).1 := by
    intro a b
    have e := congrArg Complex.re (dot_product_mul_vec_comm_of_symm hW.1 (complexifyVector a.1)
      (complexifyVector b.1))
    rw [← re, ← re]
    simp only [periodMap, complexifyVector, dotProduct, Complex.re_sum, Complex.re_ofReal_mul,
      Pi.add_apply, Complex.add_re,
      Complex.ofReal_re, mul_add, Finset.sum_add_distrib, symplecticPairing3] at e ⊢
    rw [e, Finset.sum_congr rfl fun i _ => mul_comm (a.2 i) (b.1 i)]
    ring
  have swap : ∀ x y : Fin h → ℝ, x ⬝ᵥ W.map Complex.im *ᵥ y = y ⬝ᵥ W.map Complex.im *ᵥ x :=
    fun x y => by
    rw [dotProduct_mulVec, ← mulVec_transpose, (hW.1.map _).eq, dotProduct_comm]
  have value : ∀ a b, symplecticPairing3 (J a) b =
      (J a).1 ⬝ᵥ W.map Complex.im *ᵥ (J b).1 + b.1 ⬝ᵥ W.map Complex.im *ᵥ a.1 := fun a b => by
    rw [form, hJJNeg, Prod.fst_neg, mulVec_neg, dotProduct_neg, sub_neg_eq_add]
  refine ⟨J, hIndexJ, fun a b => by rw [value, value, swap, swap b.1], fun a e => ?_⟩
  rw [value, add_eq_zero_iff_of_nonneg (by
    simpa using hW.2.posSemidef.dotProduct_mulVec_nonneg (J a).1)
    (by simpa using hW.2.posSemidef.dotProduct_mulVec_nonneg a.1)] at e
  have zero : ∀ x : Fin h → ℝ, x ⬝ᵥ W.map Complex.im *ᵥ x = 0 → x = 0 := fun x k => by
    by_contra ne
    exact (hW.2.dotProduct_mulVec_pos ne).ne' (by simpa using k)
  refine P.map_eq_zero_iff.1 (funext fun i => Complex.ext ?_ ?_)
  · simpa [hP, zero _ e.1] using congrFun (re a) i
  · simpa [hP, zero _ e.2] using congrFun (im a) i

private theorem map_intertwines_complex_structures (hW : IsPeriodMatrix W) {J : RealCoordinatePair (Fin g) →
    RealCoordinatePair (Fin g)} {J' : RealCoordinatePair (Fin h) → RealCoordinatePair (Fin h)}
    (hIndexJ : ∀ a, periodMap Ω (J a) = Complex.I • periodMap Ω a) (hJ' : ∀ a,
      periodMap W (J' a) = Complex.I • periodMap W a)
    (hN : ∃ M : Matrix _ _ ℂ, ∀ a, periodMap W (N a) = M *ᵥ periodMap Ω a)
      (a : RealCoordinatePair (Fin g)) : N (J a) = J' (N a) := by
  obtain ⟨P, hP⟩ := hW.exists_period_map_equiv
  obtain ⟨M, hM⟩ := hN
  exact P.injective (by rw [hP, hM, hIndexJ, hJ', hM, mulVec_smul])

theorem eq_of_sym_eq_forall (e : ∀ a, symplecticPairing3 x a = symplecticPairing3 z a) : x = z := by
  ext i
  · simpa [symplecticPairing3, dotProduct, Pi.single_apply] using e (0, Pi.single i 1)
  · simpa [symplecticPairing3, dotProduct, Pi.single_apply] using e (Pi.single i 1, 0)

theorem isIntegralPeriodEndomorphism_zero : IsLatticeEndomorphism W 0 := by
  refine ⟨⟨0, fun a => ?_⟩, fun _ => ⟨0, lattice_cast_zero.symm⟩⟩
  funext i
  simp [periodMap, complexifyVector, mulVec, dotProduct]

theorem IsLatticeEndomorphism.comp (hWitness : IsLatticeEndomorphism W v) (hw : IsLatticeEndomorphism W w) :
    IsLatticeEndomorphism W (v ∘ₗ w) := by
  obtain ⟨M, hM⟩ := hWitness.complex
  obtain ⟨M', hM'⟩ := hw.complex
  refine ⟨⟨M * M', fun a => by rw [LinearMap.comp_apply, hM, hM', mulVec_mulVec]⟩, fun l => ?_⟩
  obtain ⟨m, e⟩ := hw.integral l
  rw [LinearMap.comp_apply, e]
  exact hWitness.integral m

theorem IsLatticeEndomorphism.exists_adjoint_endomorphism (hWitness : IsLatticeEndomorphism W v) (hW : IsPeriodMatrix W) :
    ∃ w, IsLatticeEndomorphism W w ∧ ∀ a c, symplecticPairing3 (w a) c = symplecticPairing3 a (v c) := by
  choose u hu using fun a : RealCoordinatePair (Fin h) => exists_symplecticPairing_eq
    { toFun c := symplecticPairing3 a (v c)
      map_add' c d := by rw [map_add, symplectic_add_right]
      map_smul' t c := by rw [map_smul, symplectic_smul_right]; rfl }
  replace hu : ∀ a c, symplecticPairing3 (u a) c = symplecticPairing3 a (v c) := hu
  let w : RealCoordinatePair (Fin h) →ₗ[ℝ] RealCoordinatePair (Fin h) :=
    { toFun := u
      map_add' a b := eq_of_sym_eq_forall fun c => by
        rw [symplectic_add_left, hu, hu, hu, symplectic_add_left]
      map_smul' t a := eq_of_sym_eq_forall fun c => by
        rw [symplectic_smul_left, hu, hu, symplectic_smul_left]; rfl }
  refine ⟨w, ⟨?_, fun l => exists_int_pair_of_integral_symp2 fun m => ?_⟩, hu⟩
  · obtain ⟨J, hIndexJ, symm, -⟩ := exists_compatible_complex_structure hW
    obtain ⟨P, hP⟩ := hW.exists_period_map_equiv
    have comm : ∀ a, w (J a) = J (w a) := fun a => eq_of_sym_eq_forall fun c => by
      change symplecticPairing3 (u _) _ = symplecticPairing3 (J (u a)) c
      rw [hu, symm, ← map_intertwines_complex_structures hW hIndexJ hIndexJ hWitness.complex, symplectic_skew, ← hu,
        ← symplectic_skew, symm]
    have unit : ∀ y, P (w (P.symm (Complex.I • y))) = Complex.I • P (w (P.symm y)) := fun y => by
      have : P.symm (Complex.I • y) = J (P.symm y) := P.injective (by
        rw [P.apply_symm_apply, hP, hIndexJ, ← hP, P.apply_symm_apply])
      rw [this, comm, hP, hIndexJ]
    let T : (Fin h → ℂ) →ₗ[ℂ] (Fin h → ℂ) :=
      { toFun y := P (w (P.symm y))
        map_add' y y' := by simp only [map_add]
        map_smul' t y := by
          have e : ∀ y : Fin h → ℂ, t • y = t.re • y + t.im • Complex.I • y := fun y => by
            rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul, Complex.re_add_im]
          simp only [RingHom.id_apply, e, map_add, map_smul, unit] }
    refine ⟨LinearMap.toMatrix' T, fun a => ?_⟩
    rw [LinearMap.toMatrix'_mulVec, ← hP]
    simp [T]
  · obtain ⟨m', e⟩ := hWitness.integral m
    exact ⟨_, by rw [symplectic_skew]; change -symplecticPairing3 (u _) _ = _; rw [hu, e,
      ← symplectic_skew,  symplectic_lattice_pair]⟩

theorem GaloisThetaSystem.PolarizedIsogenyData.exists_adjoint_endomorphism (r : X.PolarizedIsogenyData W N Q' Q q n) :
    IsLatticeEndomorphism W (N ∘ₗ Q) ∧
    ∃ w, IsLatticeEndomorphism W w ∧ (∀ a c, symplecticPairing3 (w a) c = symplecticPairing3 a (N (Q c))) ∧
      ∃ m : ℕ, m ≠ 0 ∧ ∀ a, N (Q (w (N a))) = m • N a := by
  have hWComp : IsLatticeEndomorphism W (N ∘ₗ Q) := by
    obtain ⟨M, hM⟩ := r.independence.1.1
    obtain ⟨M', hM'⟩ := r.independence.2.2.1
    refine ⟨⟨M * M', fun a => by rw [LinearMap.comp_apply, hM, hM', mulVec_mulVec]⟩, fun l => ?_⟩
    obtain ⟨m, hm, e⟩ := r.hSurj28 l
    rw [LinearMap.comp_apply, e]
    exact r.polysMappingInto m hm
  obtain ⟨w, hw, adj⟩ := hWComp.exists_adjoint_endomorphism r.isPeriodMatrix
  have e : ∀ a, w (N a) = Q' a := fun a => eq_of_sym_eq_forall fun c => by
    rw [adj, LinearMap.comp_apply, r.pullback, r.adjoint]
  refine ⟨hWComp, w, hw, adj, ?_⟩
  obtain rfl | n₀ := eq_or_ne n 0
  · obtain ⟨J, hIndexJ, -⟩ := exists_compatible_complex_structure X.isPeriodMatrix
    obtain ⟨J', hJ', -, pos⟩ := exists_compatible_complex_structure r.isPeriodMatrix
    have zero : ∀ a, Q' a = 0 := fun a => pos _ (by
      rw [← map_intertwines_complex_structures r.isPeriodMatrix hIndexJ hJ' r.independence.2.1.1, r.adjoint, r.square]
      simp [symplecticPairing3])
    refine ⟨1, one_ne_zero, fun a => ?_⟩
    obtain rfl : a = 0 := eq_of_sym_eq_forall fun c => by
      have := r.adjoint a (N c)
      rw [zero, r.retract] at this
      simpa [symplecticPairing3, r.ne_zero] using this.symm
    simp
  · exact ⟨n, n₀, fun a => by rw [e, r.square, map_nsmul]⟩

end Reduction24

end
