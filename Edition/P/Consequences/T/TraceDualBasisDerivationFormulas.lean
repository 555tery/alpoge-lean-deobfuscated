/- Reading edition
Constructs explicit polynomial matrices from the basis multiplication table and proves
formulas expressing the dual basis, basis derivatives, and iterated derivatives of dual
basis elements after clearing powers of the trace determinant.
-/

module
public import P.Consequences.D.DualDerivativeAndFormHeightReductions

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2
open NumberField Module Polynomial ArithmeticCore.V ArithmeticCore.V.Vojta StatementData

section Aux2
variable {F : Type} [Field F] (m : ℕ) (T : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → F[X])

def traceTableMatrix : Matrix (Fin (m + 1)) (Fin (m + 1)) F[X] := Matrix.of fun l l' => T l l' 0

def traceTableDet : F[X] := (traceTableMatrix m T).det

def dualBasisPolyMatrix : Matrix (Fin (m + 1)) (Fin (m + 1)) F[X] :=
  Matrix.transpose (C ((m + 1 : F)⁻¹) • (traceTableMatrix m T).adjugate)

def basisDerivPolyMatrix : Matrix (Fin (m + 1)) (Fin (m + 1)) F[X] :=
  C ((m + 1 : F)⁻¹) • ((Matrix.of fun l j => ∑ a, ∑ b, derivative (T l a b) * T j b a) *
    (traceTableMatrix m T).adjugate)

def dualDerivPolyCoeff (l : Fin (m + 1)) : ℕ → Fin (m + 1) → F[X]
  | 0 => fun a => dualBasisPolyMatrix m T l a
  | k + 1 => fun a => derivative (dualDerivPolyCoeff l k a) * traceTableDet m T -
      ((k + 1 : ℕ) : F[X]) * dualDerivPolyCoeff l k a * derivative (traceTableDet m T) +
      ∑ b, dualDerivPolyCoeff l k b * basisDerivPolyMatrix m T b a

end Aux2

section Algebra
variable {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K]

section DualDerivationBasis2
open IntermediateField

omit [CharZero F] in
private theorem aeval_t_eq_algebraMap_aeval_gen (𝓑 : IntegralBasisData F K) (p : F[X]) :
    aeval 𝓑.t p = algebraMap F⟮𝓑.t⟯ K (aeval (IntermediateField.AdjoinSimple.gen F 𝓑.t) p) := by
  rw [← Polynomial.aeval_algebraMap_apply, IntermediateField.AdjoinSimple.algebraMap_gen]

omit [CharZero F] in
private theorem basis_mul_eq_sum_table (𝓑 : IntegralBasisData F K) (l l' : Fin (𝓑.m + 1)) :
    𝓑.ω l * 𝓑.ω l' =
      ∑ a, aeval (IntermediateField.AdjoinSimple.gen F 𝓑.t) (𝓑.table l l' a) • 𝓑.ω a := by
  rw [𝓑.mul_eq]
  simp_rw [aeval_t_eq_algebraMap_aeval_gen, Algebra.smul_def]

omit [CharZero F] in
private theorem repr_basis_mul_eq_table (𝓑 : IntegralBasisData F K) (l l' e : Fin (𝓑.m + 1)) :
    𝓑.ω.repr (𝓑.ω l * 𝓑.ω l') e =
      aeval (IntermediateField.AdjoinSimple.gen F 𝓑.t) (𝓑.table l l' e) := by
  rw [basis_mul_eq_sum_table]
  simp [map_sum, Finsupp.single_apply]

omit [CharZero F] in
private theorem trace_eq_sum_repr_mul (𝓑 : IntegralBasisData F K) (x : K) :
    Algebra.trace F⟮𝓑.t⟯ K x = ∑ a, 𝓑.ω.repr (x * 𝓑.ω a) a := by
  rw [Algebra.trace_eq_matrix_trace 𝓑.ω, Matrix.trace]
  simp [Algebra.leftMulMatrix_eq_repr_mul]

omit [CharZero F] in
private theorem trace_basis_mul_eq_table_zero (𝓑 : IntegralBasisData F K) (c j : Fin (𝓑.m + 1)) :
    Algebra.trace F⟮𝓑.t⟯ K (𝓑.ω c * 𝓑.ω j) =
      ((𝓑.m + 1 : ℕ) : F⟮𝓑.t⟯) *
        aeval (IntermediateField.AdjoinSimple.gen F 𝓑.t) (𝓑.table c j 0) := by
  rw [basis_mul_eq_sum_table, map_sum]
  simp_rw [map_smul]
  rw [Finset.sum_eq_single 0]
  · rw [𝓑.atZero, ← (algebraMap F⟮𝓑.t⟯ K).map_one, Algebra.trace_algebraMap,
      Module.finrank_eq_card_basis 𝓑.ω]
    simp [mul_comm]
  · intro b _ hb
    rw [𝓑.trace_pow_eq b hb, smul_zero]
  · simp

omit [CharZero F] in
private theorem deriv_basis_mul_eq (𝓑 : IntegralBasisData F K) (l a : Fin (𝓑.m + 1)) :
    𝓑.D (𝓑.ω l) * 𝓑.ω a = ∑ b, (aeval (IntermediateField.AdjoinSimple.gen F 𝓑.t)
      (derivative (𝓑.table l a b)) • 𝓑.ω b +
        aeval (IntermediateField.AdjoinSimple.gen F 𝓑.t) (𝓑.table l a b) • 𝓑.D (𝓑.ω b)) -
      𝓑.ω l * 𝓑.D (𝓑.ω a) := by
  have h := congrArg 𝓑.D (𝓑.mul_eq l a)
  rw [Derivation.leibniz, map_sum] at h
  simp only [Derivation.leibniz, Derivation.map_aeval, 𝓑.hTrans4, smul_eq_mul, mul_one] at h
  simp_rw [Algebra.smul_def]
  simp only [← aeval_t_eq_algebraMap_aeval_gen]
  rw [eq_sub_iff_add_eq, mul_comm, add_comm, h]
  refine Finset.sum_congr rfl fun b _ => by ring

omit [CharZero F] in
private theorem trace_deriv_basis_mul (𝓑 : IntegralBasisData F K) (l j : Fin (𝓑.m + 1)) :
    Algebra.trace F⟮𝓑.t⟯ K (𝓑.D (𝓑.ω l) * 𝓑.ω j) =
      ∑ a, ∑ b, aeval (IntermediateField.AdjoinSimple.gen F 𝓑.t) (derivative (𝓑.table l a b)) *
        aeval (IntermediateField.AdjoinSimple.gen F 𝓑.t) (𝓑.table j b a) := by
  set τ : F[X] → F⟮𝓑.t⟯ := fun p => aeval (IntermediateField.AdjoinSimple.gen F 𝓑.t) p with hτ
  have hz : ∀ (z : K) (a : Fin (𝓑.m + 1)),
      𝓑.ω.repr (𝓑.ω l * z) a = ∑ e, 𝓑.ω.repr z e * τ (𝓑.table l e a) := by
    intro z a
    conv_lhs => rw [← 𝓑.ω.sum_repr z, Finset.mul_sum]
    simp_rw [mul_smul_comm, map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply,
      Finsupp.smul_apply, repr_basis_mul_eq_table, smul_eq_mul]
    rfl
  have hStep17 : ∀ a, 𝓑.ω.repr (𝓑.D (𝓑.ω l) * 𝓑.ω j * 𝓑.ω a) a =
      ∑ b, (τ (derivative (𝓑.table l a b)) * τ (𝓑.table j b a) +
        τ (𝓑.table l a b) * 𝓑.ω.repr (𝓑.ω j * 𝓑.D (𝓑.ω b)) a) -
      ∑ e, 𝓑.ω.repr (𝓑.ω j * 𝓑.D (𝓑.ω a)) e * τ (𝓑.table l e a) := by
    intro a
    have h1 : 𝓑.D (𝓑.ω l) * 𝓑.ω j * 𝓑.ω a = 𝓑.ω j * (𝓑.D (𝓑.ω l) * 𝓑.ω a) := by ring
    rw [h1, deriv_basis_mul_eq, mul_sub, Finset.mul_sum, ← mul_assoc (𝓑.ω j) (𝓑.ω l),
      mul_comm (𝓑.ω j) (𝓑.ω l), mul_assoc, map_sub, Finsupp.sub_apply, hz, map_sum,
      Finsupp.coe_finsetSum, Finset.sum_apply]
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [mul_add, mul_smul_comm, mul_smul_comm, map_add, map_smul, map_smul, Finsupp.add_apply,
      Finsupp.smul_apply, Finsupp.smul_apply, repr_basis_mul_eq_table, smul_eq_mul, smul_eq_mul]
  rw [trace_eq_sum_repr_mul]
  simp_rw [hStep17, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun a e => 𝓑.ω.repr (𝓑.ω j * 𝓑.D (𝓑.ω a)) e * τ (𝓑.table l e a))]
  simp_rw [mul_comm (𝓑.ω.repr _ _) (τ _)]
  ring

omit [CharZero F] in
private theorem sum_repr_deriv_mul_table_zero (𝓑 : IntegralBasisData F K) (l j : Fin (𝓑.m + 1)) :
    ∑ c, 𝓑.ω.repr (𝓑.D (𝓑.ω l)) c *
        (((𝓑.m + 1 : ℕ) : F⟮𝓑.t⟯) *
          aeval (IntermediateField.AdjoinSimple.gen F 𝓑.t) (𝓑.table c j 0)) =
      ∑ a, ∑ b, aeval (IntermediateField.AdjoinSimple.gen F 𝓑.t) (derivative (𝓑.table l a b)) *
        aeval (IntermediateField.AdjoinSimple.gen F 𝓑.t) (𝓑.table j b a) := by
  rw [← trace_deriv_basis_mul]
  conv_rhs => rw [← 𝓑.ω.sum_repr (𝓑.D (𝓑.ω l)), Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [smul_mul_assoc, map_smul, trace_basis_mul_eq_table_zero, smul_eq_mul]

private theorem traceTableDet_mul_repr_deriv (𝓑 : IntegralBasisData F K) (l a : Fin (𝓑.m + 1)) :
    aeval (AdjoinSimple.gen F 𝓑.t) (traceTableDet 𝓑.m 𝓑.table) * 𝓑.ω.repr (𝓑.D (𝓑.ω l)) a =
      aeval (AdjoinSimple.gen F 𝓑.t) (basisDerivPolyMatrix 𝓑.m 𝓑.table l a) := by
  set φ : F[X] →+* F⟮𝓑.t⟯ := (aeval (AdjoinSimple.gen F 𝓑.t)).toRingHom with hφ
  set M₀ := φ.mapMatrix (traceTableMatrix 𝓑.m 𝓑.table) with hM5
  set N : Matrix (Fin (𝓑.m + 1)) (Fin (𝓑.m + 1)) F[X] :=
    Matrix.of fun l j => ∑ a, ∑ b, derivative (𝓑.table l a b) * 𝓑.table j b a with hN
  set Γ : Matrix (Fin (𝓑.m + 1)) (Fin (𝓑.m + 1)) F⟮𝓑.t⟯ :=
    Matrix.of fun l c => 𝓑.ω.repr (𝓑.D (𝓑.ω l)) c with hΓ
  have hmul : Γ * (((𝓑.m + 1 : ℕ) : F⟮𝓑.t⟯) • M₀) = φ.mapMatrix N := by
    refine Matrix.ext fun l j => ?_
    rw [Matrix.mul_apply]
    simp only [hΓ, hM5, hN, Matrix.of_apply, Matrix.smul_apply, RingHom.mapMatrix_apply,
      Matrix.map_apply, traceTableMatrix, smul_eq_mul, hφ, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, map_sum, map_mul]
    exact sum_repr_deriv_mul_table_zero 𝓑 l j
  have key := congrArg (· * M₀.adjugate) hmul
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_adjugate,
    Matrix.mul_one] at key
  have hEntryBound := congrFun (congrFun key l) a
  have hc : algebraMap F F⟮𝓑.t⟯ ((𝓑.m + 1 : F)⁻¹) * ((𝓑.m + 1 : ℕ) : F⟮𝓑.t⟯) = 1 := by
    rw [← map_natCast (algebraMap F F⟮𝓑.t⟯), ← map_mul, Nat.cast_succ,
      inv_mul_cancel₀ (Nat.cast_add_one_ne_zero _), map_one]
  have hdisc : aeval (AdjoinSimple.gen F 𝓑.t) (traceTableDet 𝓑.m 𝓑.table) = M₀.det := by
    rw [hM5, ← RingHom.map_det]; rfl
  have hDerivative : aeval (AdjoinSimple.gen F 𝓑.t) (basisDerivPolyMatrix 𝓑.m 𝓑.table l a) =
      algebraMap F F⟮𝓑.t⟯ ((𝓑.m + 1 : F)⁻¹) * (φ.mapMatrix N * M₀.adjugate) l a := by
    rw [hM5, ← RingHom.map_adjugate, ← map_mul]
    simp only [basisDerivPolyMatrix, Matrix.smul_apply, smul_eq_mul, RingHom.mapMatrix_apply,
      hφ, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_mul, aeval_C, hN, Matrix.mul_apply,
      Matrix.map_apply, map_sum]
  simp only [Matrix.smul_apply, smul_eq_mul, hΓ, Matrix.of_apply] at hEntryBound
  rw [hdisc, hDerivative, ← hEntryBound]
  linear_combination -(M₀.det * (𝓑.ω.repr (𝓑.D (𝓑.ω l))) a) * hc

theorem traceTableDet_mul_deriv_basis (𝓑 : IntegralBasisData F K) (l : Fin (𝓑.m + 1)) :
    aeval 𝓑.t (traceTableDet 𝓑.m 𝓑.table) * 𝓑.D (𝓑.ω l) =
      ∑ a, aeval 𝓑.t (basisDerivPolyMatrix 𝓑.m 𝓑.table l a) * 𝓑.ω a := by
  conv_lhs => rw [← 𝓑.ω.sum_repr (𝓑.D (𝓑.ω l)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [aeval_t_eq_algebraMap_aeval_gen, aeval_t_eq_algebraMap_aeval_gen, ← traceTableDet_mul_repr_deriv,
    Algebra.smul_def,
    map_mul, mul_assoc]

end DualDerivationBasis2

omit [CharZero F] in
open IntermediateField in
private theorem aeval_eq_algebraMap_aeval_gen (𝓑 : IntegralBasisData F K) (p : F[X]) :
    aeval 𝓑.t p = algebraMap F⟮𝓑.t⟯ K
      (aeval (⟨𝓑.t, mem_adjoin_simple_self F 𝓑.t⟩ : F⟮𝓑.t⟯) p) := by
  rw [← Polynomial.aeval_algebraMap_apply]
  rfl

omit [CharZero F] in
open IntermediateField in
private theorem trace_basis_eq_ite (𝓑 : IntegralBasisData F K) (b : Fin (𝓑.m + 1)) :
    Algebra.trace F⟮𝓑.t⟯ K (𝓑.ω b) = if b = 0 then ((𝓑.m + 1 : ℕ) : F⟮𝓑.t⟯) else 0 := by
  have := Module.Free.of_basis 𝓑.ω
  have := Module.Finite.of_basis 𝓑.ω
  split_ifs with h
  · subst h
    rw [𝓑.atZero, ← map_one (algebraMap F⟮𝓑.t⟯ K), Algebra.trace_algebraMap,
      Module.finrank_eq_card_basis 𝓑.ω, Fintype.card_fin, nsmul_eq_mul, mul_one]
  · exact 𝓑.trace_pow_eq b h

omit [CharZero F] in
open IntermediateField in
private theorem trace_mul_basis_eq (𝓑 : IntegralBasisData F K) (l a : Fin (𝓑.m + 1)) :
    Algebra.trace F⟮𝓑.t⟯ K (𝓑.ω l * 𝓑.ω a) = ((𝓑.m + 1 : ℕ) : F⟮𝓑.t⟯) *
      aeval (⟨𝓑.t, mem_adjoin_simple_self F 𝓑.t⟩ : F⟮𝓑.t⟯) (𝓑.table l a 0) := by
  rw [𝓑.mul_eq]
  simp_rw [aeval_eq_algebraMap_aeval_gen 𝓑, ← Algebra.smul_def, map_sum, map_smul, trace_basis_eq_ite,
    smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_comm]

open IntermediateField in
theorem traceTableDet_mul_dual (𝓑 : IntegralBasisData F K) (l : Fin (𝓑.m + 1)) :
    aeval 𝓑.t (traceTableDet 𝓑.m 𝓑.table) * 𝓑.dual l =
      ∑ a, aeval 𝓑.t (dualBasisPolyMatrix 𝓑.m 𝓑.table l a) * 𝓑.ω a := by
  classical
  set scaleVar : F⟮𝓑.t⟯ := ⟨𝓑.t, mem_adjoin_simple_self F 𝓑.t⟩ with hTMem
  set φ : F[X] →+* F⟮𝓑.t⟯ := (aeval scaleVar).toRingHom with hφ
  set M : Matrix (Fin (𝓑.m + 1)) (Fin (𝓑.m + 1)) F⟮𝓑.t⟯ :=
    φ.mapMatrix (traceTableMatrix 𝓑.m 𝓑.table) with hM
  set β := 𝓑.ω.repr (𝓑.dual l) with hBetaDef
  set N : F⟮𝓑.t⟯ := ((𝓑.m + 1 : ℕ) : F⟮𝓑.t⟯) with hN
  have hNF : N = algebraMap F F⟮𝓑.t⟯ ((𝓑.m + 1 : ℕ) : F) := by rw [hN, map_natCast]
  have hNBound : N ≠ 0 := by
    rw [hNF]
    exact (map_ne_zero (algebraMap F F⟮𝓑.t⟯)).mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
  have hβ : Matrix.mulVec M ⇑β = N⁻¹ • Pi.single l 1 := by
    funext l'
    have h := 𝓑.trace_dualBasis_mul l' l
    rw [← 𝓑.ω.sum_repr (𝓑.dual l), Finset.mul_sum, map_sum] at h
    simp_rw [mul_smul_comm, map_smul, trace_mul_basis_eq, smul_eq_mul] at h
    simp only [Matrix.mulVec, dotProduct, hM, RingHom.mapMatrix_apply, Matrix.map_apply,
      traceTableMatrix, Matrix.of_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    rw [eq_inv_mul_iff_mul_eq₀ hNBound, Finset.mul_sum, ← h]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [hφ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    ring
  have hDetAux4 : M.det • β = N⁻¹ • fun a => M.adjugate a l := by
    have := congrArg (Matrix.mulVec M.adjugate) hβ
    simp only [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
      Matrix.one_mulVec, Matrix.mulVec_smul] at this
    rw [this]
    congr 1
    funext a
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have hΔ : aeval 𝓑.t (traceTableDet 𝓑.m 𝓑.table) = algebraMap F⟮𝓑.t⟯ K M.det := by
    rw [aeval_eq_algebraMap_aeval_gen, traceTableDet, hM, ← RingHom.map_det]
    rfl
  have hDual : ∀ a, aeval 𝓑.t (dualBasisPolyMatrix 𝓑.m 𝓑.table l a) =
      algebraMap F⟮𝓑.t⟯ K (N⁻¹ * M.adjugate a l) := by
    intro a
    rw [aeval_eq_algebraMap_aeval_gen, hM, ← RingHom.map_adjugate]
    congr 1
    simp only [dualBasisPolyMatrix, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, map_mul,
      aeval_C, RingHom.mapMatrix_apply, Matrix.map_apply, hNF, map_inv₀]
    push_cast
    rfl
  rw [hΔ, ← 𝓑.ω.sum_repr (𝓑.dual l), Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have ha := congrFun hDetAux4 a
  simp only [Pi.smul_apply, smul_eq_mul] at ha
  rw [hDual, Algebra.smul_def, ← mul_assoc, ← map_mul, ha]

theorem traceTableDet_pow_mul_iter_deriv_dual (𝓑 : IntegralBasisData F K) (l : Fin (𝓑.m + 1)) (k : ℕ) :
    aeval 𝓑.t (traceTableDet 𝓑.m 𝓑.table) ^ (k + 1) * 𝓑.D^[k] (𝓑.dual l) =
      ∑ a, aeval 𝓑.t (dualDerivPolyCoeff 𝓑.m 𝓑.table l k a) * 𝓑.ω a := by
  have hEvalNe : ∀ p : F[X], 𝓑.D (aeval 𝓑.t p) = aeval 𝓑.t (derivative p) := fun p => by
    rw [Derivation.map_aeval, 𝓑.hTrans4, smul_eq_mul, mul_one]
  induction k with
  | zero => simpa [dualDerivPolyCoeff] using traceTableDet_mul_dual 𝓑 l
  | succ k ih =>
    set δ := aeval 𝓑.t (traceTableDet 𝓑.m 𝓑.table) with hδ
    set f := 𝓑.D^[k] (𝓑.dual l) with hf
    set P : Fin (𝓑.m + 1) → K := fun a => aeval 𝓑.t (dualDerivPolyCoeff 𝓑.m 𝓑.table l k a)
      with hP
    set P' : Fin (𝓑.m + 1) → K :=
      fun a => aeval 𝓑.t (derivative (dualDerivPolyCoeff 𝓑.m 𝓑.table l k a))
      with hP'
    set Q : Fin (𝓑.m + 1) → Fin (𝓑.m + 1) → K :=
      fun a b => aeval 𝓑.t (basisDerivPolyMatrix 𝓑.m 𝓑.table a b)
      with hQ
    have hAux : δ ^ (k + 1 + 1) * 𝓑.D f =
        δ * 𝓑.D (δ ^ (k + 1) * f) - ((k + 1 : ℕ) : K) * 𝓑.D δ * (δ ^ (k + 1) * f) := by
      rw [Derivation.leibniz, Derivation.leibniz_pow]
      simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
      ring
    have hDSum : 𝓑.D (∑ a, P a * 𝓑.ω a) = ∑ a, (P a * 𝓑.D (𝓑.ω a) + 𝓑.ω a * P' a) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hP, hP', hEvalNe]
    have hsum : ∑ a, δ * (P a * 𝓑.D (𝓑.ω a)) = ∑ a, (∑ b, P b * Q b a) * 𝓑.ω a := by
      have h1 : ∀ a, δ * (P a * 𝓑.D (𝓑.ω a)) = ∑ b, P a * Q a b * 𝓑.ω b := fun a => by
        rw [mul_left_comm, hδ, traceTableDet_mul_deriv_basis, Finset.mul_sum]
        simp only [hQ, mul_assoc]
      simp only [h1, Finset.sum_mul]
      exact Finset.sum_comm
    have hrhs : ∑ a, aeval 𝓑.t (dualDerivPolyCoeff 𝓑.m 𝓑.table l (k + 1) a) * 𝓑.ω a =
        ∑ a, P' a * δ * 𝓑.ω a - ∑ a, ((k + 1 : ℕ) : K) * P a * 𝓑.D δ * 𝓑.ω a +
          ∑ a, (∑ b, P b * Q b a) * 𝓑.ω a := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [dualDerivPolyCoeff, map_add, map_sub, map_mul, map_sum, map_natCast, hP, hP', hQ,
        hδ, hEvalNe]
      ring
    rw [Function.iterate_succ_apply', ← hf, hAux, ih, hDSum, hrhs]
    have e1 : δ * ∑ a, (P a * 𝓑.D (𝓑.ω a) + 𝓑.ω a * P' a) =
        ∑ a, δ * (P a * 𝓑.D (𝓑.ω a)) + ∑ a, P' a * δ * 𝓑.ω a := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      ring
    have e2 : ((k + 1 : ℕ) : K) * 𝓑.D δ * ∑ a, P a * 𝓑.ω a =
        ∑ a, ((k + 1 : ℕ) : K) * P a * 𝓑.D δ * 𝓑.ω a := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      ring
    rw [e1, e2, hsum]
    ring

end Algebra

end ArithmeticResults.Curves2
