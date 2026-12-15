/- Reading edition
Constructs an invertible scaled shear of binary coordinates for nonzero scale and proves
transformation formulas for curve data, derivatives, norms and affine evaluations.
-/

import P.ExplicitBounds.C.CurveNormsDerivativesAndDehomogenization

noncomputable section

namespace ArithBounds.Curves2

open Polynomial AuxiliaryTheory ArithmeticCore ArithmeticCore.D

section
variable {K : Type} [Field K]

def linearChangeVar (m j : K) : BinaryPolynomial K →ₐ[K] BinaryPolynomial K :=
  MvPolynomial.aeval ![MvPolynomial.C m * (MvPolynomial.X 0 - MvPolynomial.C j * MvPolynomial.X 1),
    MvPolynomial.C m * MvPolynomial.X 1]

def inverseChangeVar (m j : K) : BinaryPolynomial K →ₐ[K] BinaryPolynomial K :=
  MvPolynomial.aeval
    ![MvPolynomial.C m⁻¹ * (MvPolynomial.X 0 + MvPolynomial.C j * MvPolynomial.X 1),
      MvPolynomial.C m⁻¹ * MvPolynomial.X 1]

@[simp] theorem changeVar_X_zero (m j : K) :
    linearChangeVar m j (MvPolynomial.X 0) =
      MvPolynomial.C m * (MvPolynomial.X 0 - MvPolynomial.C j * MvPolynomial.X 1) := by
  simp [linearChangeVar]

@[simp] theorem changeVar_X_one (m j : K) :
    linearChangeVar m j (MvPolynomial.X 1) = MvPolynomial.C m * MvPolynomial.X 1 := by
  simp [linearChangeVar]

@[simp] theorem changeVar_C (m j c : K) :
    linearChangeVar m j (MvPolynomial.C c) = MvPolynomial.C c := by
  simp [linearChangeVar]

def changeVarEquiv {m : K} (hm : m ≠ 0) (j : K) : BinaryPolynomial K ≃ₐ[K] BinaryPolynomial K :=
  AlgEquiv.ofAlgHom (linearChangeVar m j) (inverseChangeVar m j)
    (by
      have h : MvPolynomial.C m * MvPolynomial.C m⁻¹ = (1 : BinaryPolynomial K) := by
        rw [← map_mul, mul_inv_cancel₀ hm, map_one]
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · simp only [inverseChangeVar, AlgHom.coe_comp, Function.comp_apply, MvPolynomial.aeval_X,
          AlgHom.coe_id, id_eq]
        simp only [Fin.zero_eta, Matrix.cons_val_zero, map_mul, map_add, changeVar_C,
          changeVar_X_zero, changeVar_X_one]
        linear_combination (MvPolynomial.X 0 : BinaryPolynomial K) * h
      · simp only [inverseChangeVar, AlgHom.coe_comp, Function.comp_apply, MvPolynomial.aeval_X,
          AlgHom.coe_id, id_eq]
        simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, map_mul, changeVar_C,
          changeVar_X_one]
        linear_combination (MvPolynomial.X 1 : BinaryPolynomial K) * h)
    (by
      have h : MvPolynomial.C m⁻¹ * MvPolynomial.C m = (1 : BinaryPolynomial K) := by
        rw [← map_mul, inv_mul_cancel₀ hm, map_one]
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · simp only [AlgHom.coe_comp, Function.comp_apply, Fin.zero_eta, changeVar_X_zero,
          AlgHom.coe_id, id_eq]
        simp only [inverseChangeVar, map_mul, map_sub, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
          MvPolynomial.algebraMap_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
        linear_combination (MvPolynomial.X 0 : BinaryPolynomial K) * h
      · simp only [AlgHom.coe_comp, Function.comp_apply, Fin.mk_one, changeVar_X_one,
          AlgHom.coe_id, id_eq]
        simp only [inverseChangeVar, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
          MvPolynomial.algebraMap_eq, Matrix.cons_val_one, Matrix.cons_val_zero]
        linear_combination (MvPolynomial.X 1 : BinaryPolynomial K) * h)

private theorem changeVarEquiv_apply {m : K} (hm : m ≠ 0) (j : K) (p : BinaryPolynomial K) :
    changeVarEquiv hm j p = linearChangeVar m j p := rfl

private theorem changeVar_X_isHomogeneous (m j : K) (i : Fin 2) :
    (linearChangeVar m j (MvPolynomial.X i)).IsHomogeneous 1 := by
  have hX : ∀ i : Fin 2, (MvPolynomial.X i : BinaryPolynomial K).IsHomogeneous 1 :=
    MvPolynomial.isHomogeneous_X K
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, changeVar_X_zero, changeVar_X_one]
  · exact ((hX 0).sub ((hX 1).C_mul j)).C_mul m
  · exact (hX 1).C_mul m

private theorem changeVar_isHomogeneous (m j : K) {p : BinaryPolynomial K} {n : ℕ} (hp : p.IsHomogeneous n) :
    (linearChangeVar m j p).IsHomogeneous n := by
  have h := hp.aeval _ fun i => by simpa [linearChangeVar] using changeVar_X_isHomogeneous m j i
  rwa [one_mul] at h

private theorem totalDegree_changeVar_le (m j : K) (p : BinaryPolynomial K) :
    (linearChangeVar m j p).totalDegree ≤ p.totalDegree := by
  conv_lhs => rw [← p.sum_homogeneousComponent, map_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
  exact (changeVar_isHomogeneous m j
    (MvPolynomial.homogeneousComponent_isHomogeneous i p)).totalDegree_le.trans
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))

private theorem map_comp_changeVar {L : Type} [Field L] (φ : K →+* L) (m j : K) :
    (MvPolynomial.map φ).comp (linearChangeVar m j : BinaryPolynomial K →+* BinaryPolynomial K) =
      (linearChangeVar (φ m) (φ j) : BinaryPolynomial L →+* BinaryPolynomial L).comp (MvPolynomial.map φ) := by
  refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
  · simp
  · fin_cases i <;> simp

private theorem pderiv_changeVar (m j : K) (p : BinaryPolynomial K) :
    MvPolynomial.pderiv 0 (linearChangeVar m j p) =
        MvPolynomial.C m * linearChangeVar m j (MvPolynomial.pderiv 0 p) ∧
      MvPolynomial.pderiv 1 (linearChangeVar m j p) =
        MvPolynomial.C m * linearChangeVar m j (MvPolynomial.pderiv 1 p) -
          MvPolynomial.C (m * j) * linearChangeVar m j (MvPolynomial.pderiv 0 p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add, hp.1, hp.2, hq.1, hq.2]
    constructor <;> ring
  | mul_X p i ih =>
    fin_cases i <;>
    · simp [Derivation.leibniz, ih.1, ih.2]
      constructor <;> ring

private theorem map_changeVar_scaled (G : (BinaryPolynomial K)[X]) (α β m j : K) (lam : BinaryPolynomial K) :
    weightedDirectionalDerivative (G.map (linearChangeVar m j : BinaryPolynomial K →+* BinaryPolynomial K)) (m * (α + j * β)) (m * β)
             (MvPolynomial.C (m ^ 2) * linearChangeVar m j lam) =
      C (MvPolynomial.C (m ^ 2)) * (weightedDirectionalDerivative G α β lam).map (linearChangeVar m j :
          BinaryPolynomial K →+* BinaryPolynomial K) := by
  ext1 n
  simp only [weightedDirectionalDerivative, coeff_add, coeff_C_mul, coeff_pderivCoeffs, coeff_map, coeff_derivative, RingHom.coe_coe,
    (pderiv_changeVar m j _).1, (pderiv_changeVar m j _).2]
  simp only [map_mul, map_add, map_pow, changeVar_C, map_natCast, map_one]
  ring

private theorem dvd_norm_unit_mul_iff {R : Type} [CommRing R] {G H : R[X]} {u : R} (hu : IsUnit u)
    (h : R) :
    h ∣ Algebra.norm R (AdjoinRoot.mk G (C u * H)) ↔ h ∣ Algebra.norm R (AdjoinRoot.mk G H) := by
  rw [map_mul, AdjoinRoot.mk_C, map_mul]
  exact ((hu.map (AdjoinRoot.of G)).map (Algebra.norm R)).dvd_mul_left

theorem eval_changeVar (m j : K) (x z : K) (p : BinaryPolynomial K) :
    MvPolynomial.eval ![x, z] (linearChangeVar m j p) =
      MvPolynomial.eval ![m * (x - j * z), m * z] p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i ih => fin_cases i <;> simp [ih]

theorem resultant_map_changeVar {G : (BinaryPolynomial K)[X]} (hG : G.Monic) (m j : K) :
    normInAdjoinRoot (G.map (linearChangeVar m j : BinaryPolynomial K →+* BinaryPolynomial K))
            (derivative (G.map (linearChangeVar m j : BinaryPolynomial K →+* BinaryPolynomial K))) =
      linearChangeVar m j (normInAdjoinRoot G (derivative G)) := by
  rw [derivative_map, normInAdjoinRoot, normInAdjoinRoot]
  exact (ArithBounds.map_norm_adjoin_root (linearChangeVar m j : BinaryPolynomial K →+* BinaryPolynomial K) hG (derivative G)).symm

theorem data_map_changeVar {a N : ℕ} {G : (BinaryPolynomial K)[X]} {α β : K} {lam : BinaryPolynomial K}
    (hD : WeightedCurveData a N G α β lam) {m : K} (hm : m ≠ 0) (j : K) :
    WeightedCurveData a N (G.map (linearChangeVar m j : BinaryPolynomial K →+* BinaryPolynomial K)) (m * (α + j * β)) (m * β)
      (MvPolynomial.C (m ^ 2) * linearChangeVar m j lam) where
  a1 := hD.a1
  N2 := hD.N2
  form := ⟨hD.form.monic.map _, by rw [hD.form.monic.natDegree_map, hD.form.deg], fun i hi => by
    rw [coeff_map]
    exact changeVar_isHomogeneous m j (hD.form.hom i hi)⟩
  lambdaHomogeneous := (changeVar_isHomogeneous m j hD.lambdaHomogeneous).C_mul _
  geometricallyIrreducible := by
    let ι := algebraMap K (AlgebraicClosure K)
    rw [Polynomial.map_map, map_comp_changeVar, ← Polynomial.map_map]
    exact (MulEquiv.irreducible_iff (Polynomial.mapEquiv
      (changeVarEquiv ((map_ne_zero ι).2 hm) (ι j)).toRingEquiv).toMulEquiv).2 hD.geometricallyIrreducible
  R := by
    intro h h1 h2
    let e := changeVarEquiv hm j
    have hu : IsUnit (MvPolynomial.C (m ^ 2) : BinaryPolynomial K) := (pow_ne_zero 2 hm).isUnit.map _
    rw [resultant_map_changeVar hD.form.monic] at h1
    rw [map_changeVar_scaled, normInAdjoinRoot, dvd_norm_unit_mul_iff hu,
      ← ArithBounds.map_norm_adjoin_root (linearChangeVar m j : BinaryPolynomial K →+* BinaryPolynomial K) hD.form.monic] at h2
    have hDvdDeriv : e.symm h ∣ normInAdjoinRoot G (derivative G) := by
      have := map_dvd e.symm h1
      rwa [← changeVarEquiv_apply hm j, AlgEquiv.symm_apply_apply] at this
    have hDvdAux : e.symm h ∣ normInAdjoinRoot G (weightedDirectionalDerivative G α β lam) := by
      have := map_dvd e.symm h2
      rwa [RingHom.coe_coe, ← changeVarEquiv_apply hm j, AlgEquiv.symm_apply_apply] at this
    have hDegLe : h.totalDegree ≤ (e.symm h).totalDegree := by
      simpa [e, ← changeVarEquiv_apply hm j] using totalDegree_changeVar_le m j (e.symm h)
    have := hD.R _ hDvdDeriv hDvdAux
    omega

theorem eval_map_changeVar {a N : ℕ} {G : (BinaryPolynomial K)[X]} (hG : WeightedMonicForm a N G) (m j s t : K)
    (hDenomNe2 : 1 + j * t ≠ 0) :
    (G.map (linearChangeVar m j : BinaryPolynomial K →+* BinaryPolynomial K)).eval₂ (MvPolynomial.eval ![1, t / (1 + j * t)])
        ((m / (1 + j * t)) ^ a * s) =
      (m / (1 + j * t)) ^ (a * N) * G.eval₂ (MvPolynomial.eval ![1, t]) s := by
  have hf : (MvPolynomial.eval ![1, t / (1 + j * t)]).comp (linearChangeVar m j : BinaryPolynomial K →+* BinaryPolynomial K) =
      MvPolynomial.eval ![m / (1 + j * t) * 1, m / (1 + j * t) * t] := by
    refine RingHom.ext fun p => ?_
    rw [RingHom.comp_apply, RingHom.coe_coe, eval_changeVar]
    congr 2
    ext i
    fin_cases i
    · simp
      field_simp
      ring
    · simp
      field_simp
  rw [eval₂_map, hf, eval_scale hG]

end

end ArithBounds.Curves2
