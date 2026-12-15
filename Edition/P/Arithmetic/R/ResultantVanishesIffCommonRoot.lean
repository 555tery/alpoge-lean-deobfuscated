/- Reading edition
Identifies the resultant evaluation with the algebra norm in the quotient ring by G, and
concludes over an algebraically closed field that it vanishes exactly when G and H share a
root.
-/

import P.Arithmetic.P.PlaneCurveShearChart

noncomputable section
namespace ArithmeticCore.ControlledApproximation.heights
open D Polynomial

variable {F : Type} [Field F]

private theorem power_basis_repr_mk_eq_coeff_mod_by_monic {R : Type} [CommRing R] {G : R[X]} (hG : G.Monic) (p : R[X]) (i : Fin G.natDegree) :
    (AdjoinRoot.powerBasisAux' hG).repr (AdjoinRoot.mk G p) i = (p %ₘ G).coeff i := by
  rw [AdjoinRoot.powerBasisAux'_repr_apply_to_fun, AdjoinRoot.modByMonicHom_mk]

private theorem repr_mk_mul_basis_eq_coeff_mod_by_monic {R : Type} [CommRing R] {G : R[X]} (hG : G.Monic) (p : R[X])
    (i j : Fin G.natDegree) :
    (AdjoinRoot.powerBasisAux' hG).repr (AdjoinRoot.mk G p * AdjoinRoot.powerBasisAux' hG j) i =
      (p * X ^ (j : ℕ) %ₘ G).coeff i := by
  have hb : AdjoinRoot.powerBasisAux' hG j = AdjoinRoot.mk G (X ^ (j : ℕ)) := by
    have h : AdjoinRoot.powerBasisAux' hG j = AdjoinRoot.root G ^ (j : ℕ) :=
      (AdjoinRoot.powerBasis' hG).basis_eq_pow j
    rw [h, map_pow, AdjoinRoot.mk_X]
  rw [hb, ← map_mul, power_basis_repr_mk_eq_coeff_mod_by_monic]

private theorem left_mul_matrix_mk_eq_coeff_mod_by_monic3 {R : Type} [CommRing R] {G : R[X]} (hG : G.Monic) (p : R[X])
    (i j : Fin G.natDegree) :
    Algebra.leftMulMatrix (AdjoinRoot.powerBasisAux' hG) (AdjoinRoot.mk G p) i j =
      (p * X ^ (j : ℕ) %ₘ G).coeff i := by
  rw [Algebra.leftMulMatrix_eq_repr_mul, repr_mk_mul_basis_eq_coeff_mod_by_monic]

private theorem eval_upper_companion_eq_norm {K : Type} [Field K] {G : (BinaryPolynomial K)[X]} (hG : G.Monic) (H : (BinaryPolynomial K)[X]) (x z : K) :
    MvPolynomial.eval ![x, z] (normInAdjoinRoot G H) = Algebra.norm K
      (AdjoinRoot.mk (G.map (MvPolynomial.eval ![x, z])) (H.map (MvPolynomial.eval ![x, z]))) := by
  have hg : (G.map (MvPolynomial.eval ![x, z])).Monic := hG.map _
  have hd : (G.map (MvPolynomial.eval ![x, z])).natDegree = G.natDegree := hG.natDegree_map _
  rw [normInAdjoinRoot, Algebra.norm_eq_matrix_det (AdjoinRoot.powerBasisAux' hG), RingHom.map_det,
    Algebra.norm_eq_matrix_det ((AdjoinRoot.powerBasisAux' hg).reindex (finCongr hd))]
  congr 1
  ext i j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, left_mul_matrix_mk_eq_coeff_mod_by_monic3, Algebra.leftMulMatrix_eq_repr_mul]
  simp only [Module.Basis.reindex_apply, Module.Basis.repr_reindex_apply, repr_mk_mul_basis_eq_coeff_mod_by_monic, finCongr_symm, finCongr_apply,
    Fin.val_cast]
  rw [← Polynomial.coeff_map, Polynomial.map_modByMonic _ hG, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X]

private theorem norm_eq_zero_iff_not_is_unit {K S : Type} [Field K] [CommRing S] [Algebra K S] [Module.Finite K S]
    [Module.Free K S] (s : S) : Algebra.norm K s = 0 ↔ ¬ IsUnit s := by
  rw [Algebra.norm_apply, ← not_iff_not, not_not, ← ne_eq, ← isUnit_iff_ne_zero, ← LinearMap.isUnit_iff_isUnit_det]
  exact Algebra.lmul_isUnit_iff

private theorem is_unit_adjoin_root_iff_no_common_root {K : Type} [Field K] [IsAlgClosed K] (g h : K[X]) :
    IsUnit (AdjoinRoot.mk g h) ↔ ∀ y, g.eval y ≠ 0 ∨ h.eval y ≠ 0 := by
  constructor
  · intro hu y
    by_contra hy
    rw [not_or, not_not, not_not] at hy
    have hr : g.eval₂ (RingHom.id K) y = 0 := hy.1
    have h0 := hu.map (AdjoinRoot.lift (RingHom.id K) y hr)
    have hh : h.eval₂ (RingHom.id K) y = 0 := hy.2
    rw [AdjoinRoot.lift_mk, hh] at h0
    exact not_isUnit_zero h0
  · intro hy
    obtain ⟨u, v, huv⟩ := (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K g h).2
      (by simpa only [Polynomial.coe_aeval_eq_eval] using hy)
    have h1 : AdjoinRoot.mk g (u * g + v * h) = 1 := by rw [huv, map_one]
    rw [map_add, map_mul, AdjoinRoot.mk_self, mul_zero, zero_add, map_mul, mul_comm] at h1
    exact IsUnit.of_mul_eq_one _ h1

theorem eval_upper_companion_eq_zero_iff {K : Type} [Field K] [IsAlgClosed K] {G : (BinaryPolynomial K)[X]} (hG : G.Monic) (H : (BinaryPolynomial K)[X])
    (x z : K) : MvPolynomial.eval ![x, z] (normInAdjoinRoot G H) = 0 ↔ ∃ y, value2 G x y z = 0 ∧ value2 H x y z = 0 := by
  have hg : (G.map (MvPolynomial.eval ![x, z])).Monic := hG.map _
  have := hg.free_adjoinRoot
  have := hg.finite_adjoinRoot
  rw [eval_upper_companion_eq_norm hG, norm_eq_zero_iff_not_is_unit, is_unit_adjoin_root_iff_no_common_root]
  simp only [value2, Polynomial.eval_map, not_forall, not_or, not_not]

end ArithmeticCore.ControlledApproximation.heights
