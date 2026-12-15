/- Reading edition
Converts a bounded algebraic size certificate into a bounded leading coefficient and monic
relation satisfied by the scaled element, using algebraic independence to keep the leading
coefficient nonzero.
-/

module
public import P.Vojta.A.AlgebraicSizeArithmeticReduction
import P.Arithmetic.S.SmallPolynomialClosure

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Vojta.Size2
open MvPolynomial

private theorem bounded_of_le4 {σ : Type} {e e' : ℕ} (h : e ≤ e') {P : MvPolynomial σ ℤ} (hP : Bounded2 e P) :
    Bounded2 e' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem bounded_one {σ : Type} (e : ℕ) : Bounded2 e (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  have h := ArithmeticCore.UniformSelection.PolyNorms.coeff_l1_norm_one (σ := σ)
  unfold ArithmeticCore.UniformSelection.PolyNorms.coeffNatAbsSum5 at h
  rw [h]
  exact Nat.one_le_two_pow

private theorem bounded_mul23 {σ : Type} {e e' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded2 e P)
    (hQ : Bounded2 e' Q) : Bounded2 (e + e') (P * Q) := by
  refine ⟨(totalDegree_mul P Q).trans (Nat.add_le_add hP.1 hQ.1), ?_⟩
  have h := ArithmeticCore.UniformSelection.PolyNorms.coeff_l1_norm_mul_le P Q
  unfold ArithmeticCore.UniformSelection.PolyNorms.coeffNatAbsSum5 at h
  exact h.trans ((Nat.mul_le_mul hP.2 hQ.2).trans_eq (pow_add 2 e e').symm)

private theorem bounded_pow {σ : Type} {e : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 e P) (k : ℕ) :
    Bounded2 (k * e) (P ^ k) := by
  refine ⟨(totalDegree_pow P k).trans (Nat.mul_le_mul_left k hP.1), ?_⟩
  have h := ArithmeticCore.UniformSelection.PolyNorms.coeff_l1_norm_pow_le P k
  unfold ArithmeticCore.UniformSelection.PolyNorms.coeffNatAbsSum5 at h
  refine h.trans ((Nat.pow_le_pow_left hP.2 k).trans_eq ?_)
  rw [← pow_mul, mul_comm]

private theorem bounded_coeff_option_equiv_left4 {σ : Type} {g : ℕ} {H : MvPolynomial (Option σ) ℤ}
    (hH : Bounded2 g H) (k : ℕ) : Bounded2 g ((optionEquivLeft ℤ σ H).coeff k) := by
  classical
  refine ⟨(totalDegree_coeff_optionEquivLeft_le ℤ σ H k).trans hH.1, le_trans ?_ hH.2⟩
  have hinj : Set.InjOn (Finsupp.optionElim k)
      (((optionEquivLeft ℤ σ H).coeff k).support : Set (σ →₀ ℕ)) := by
    intro m _ m' _ h
    simpa [Finsupp.some_optionElim] using congrArg Finsupp.some h
  calc ∑ m ∈ ((optionEquivLeft ℤ σ H).coeff k).support, (((optionEquivLeft ℤ σ H).coeff k).coeff m).natAbs
      = ∑ m ∈ ((optionEquivLeft ℤ σ H).coeff k).support, (H.coeff (Finsupp.optionElim k m)).natAbs :=
        Finset.sum_congr rfl fun m _ => by rw [optionEquivLeft_coeff_coeff]
    _ = ∑ n ∈ ((optionEquivLeft ℤ σ H).coeff k).support.image (Finsupp.optionElim k), (H.coeff n).natAbs :=
        by rw [Finset.sum_image hinj]
    _ ≤ ∑ n ∈ H.support, (H.coeff n).natAbs := by
        refine Finset.sum_le_sum_of_subset fun n hn => ?_
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hn
        exact (mem_support_coeff_optionEquivLeft ℤ).1 hm

private theorem eval2_option_equiv_left_eq_aeval3 {σ K : Type} [CommRing K] (y : σ → K) (x : K)
    (H : MvPolynomial (Option σ) ℤ) :
    (optionEquivLeft ℤ σ H).eval₂ (aeval y).toRingHom x = aeval (fun o : Option σ => o.elim x y) H := by
  have h : (Polynomial.eval₂RingHom (aeval y).toRingHom x).comp (optionEquivLeft ℤ σ).toRingEquiv.toRingHom =
      (aeval (fun o : Option σ => o.elim x y)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp
    · intro o
      cases o <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]
  exact DFunLike.congr_fun h H

private theorem aeval_int_ne_zero_of_algebraic_independent4 {σ K : Type} [Field K] [CharZero K] {y : σ → K}
    (hy : AlgebraicIndependent ℚ y) {p : MvPolynomial σ ℤ} (hp : p ≠ 0) : aeval y p ≠ 0 := by
  intro h
  apply hp
  have h' : aeval y (map (algebraMap ℤ ℚ) p) = aeval y (0 : MvPolynomial σ ℚ) := by
    rw [aeval_map_algebraMap, h, map_zero]
  have h'' : map (algebraMap ℤ ℚ) p = map (algebraMap ℤ ℚ) (0 : MvPolynomial σ ℤ) := by
    rw [hy h', map_zero]
  exact map_injective _ (RingHom.injective_int (algebraMap ℤ ℚ)) h''

theorem scaled_monic_relation_bound_holds : ScaledMonicRelationBound := by
  intro E g a ⟨H, hHNonneg, hErrorBound, hHLocal⟩
  set P := optionEquivLeft ℤ E.τ H with hPEq
  have hP0 : P ≠ 0 := (map_ne_zero_iff _ (optionEquivLeft ℤ E.τ).injective).2 hHNonneg
  have hPa : P.eval₂ (aeval E.y).toRingHom a = 0 := by
    rw [hPEq, eval2_option_equiv_left_eq_aeval3]
    exact hHLocal
  have hdeg : P.natDegree ≤ g := by
    rw [hPEq, natDegree_optionEquivLeft]
    exact (degreeOf_le_totalDegree H none).trans hErrorBound.1
  have hd : 1 ≤ P.natDegree := by
    by_contra hlt
    have h0 : P.natDegree = 0 := by omega
    have hC := Polynomial.eq_C_of_natDegree_eq_zero h0
    rw [hC, Polynomial.eval₂_C] at hPa
    refine aeval_int_ne_zero_of_algebraic_independent4 E.indep (fun hc => hP0 ?_) hPa
    rw [hC, hc, map_zero]
  have hc0 : aeval E.y P.leadingCoeff ≠ 0 :=
    aeval_int_ne_zero_of_algebraic_independent4 E.indep (Polynomial.leadingCoeff_ne_zero.2 hP0)
  refine ⟨P.leadingCoeff, P.integralNormalization, bounded_coeff_option_equiv_left4 hErrorBound _, hc0,
    Polynomial.monic_integralNormalization hP0, ⟨?_, fun k => ?_⟩, ?_⟩
  · rw [Polynomial.natDegree_integralNormalization]
    exact hdeg.trans (Nat.le_mul_self g)
  · rw [Polynomial.integralNormalization_coeff]
    split_ifs
    · exact bounded_one _
    · have h := bounded_mul23 (bounded_coeff_option_equiv_left4 hErrorBound k)
        (bounded_pow (bounded_coeff_option_equiv_left4 hErrorBound P.natDegree) (P.natDegree - 1 - k))
      refine bounded_of_le4 ?_ h
      have ht : (P.natDegree - 1 - k) + 1 ≤ g := by omega
      calc g + (P.natDegree - 1 - k) * g = ((P.natDegree - 1 - k) + 1) * g := by ring
        _ ≤ g * g := Nat.mul_le_mul_right g ht
  · have h := Polynomial.integralNormalization_eval₂_leadingCoeff_mul hd (aeval E.y).toRingHom a
    rw [hPa, mul_zero] at h
    exact h

end ArithmeticCore.V.Vojta.Size2
