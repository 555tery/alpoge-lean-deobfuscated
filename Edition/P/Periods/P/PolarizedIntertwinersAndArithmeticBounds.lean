/- Reading edition
Develops adjoints and trace bounds for integral intertwiners of polarized complex
structures, bounds fields detecting finite Galois actions and encodes polarized period
data.
-/

import P.ExplicitBounds.P.PeriodModelTransportAndInertia
import P.Periods.S.SymplecticPeriodNormalForm
import P.Periods.S.SymplecticEquivalenceOfThetaPeriods
import P.AdditionalResults.S.ScaledIdempotentsAndShortGenerators
import P.Periods.P.PeriodMatricesAndGaloisDescent

namespace Reduction24

open Matrix ExplicitArithmeticBounds Module RealInnerProductSpace MatrixOrder

variable {κ κ' : Type} [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ'] {j : Matrix κ κ ℝ}
  {j' : Matrix κ' κ' ℝ} {E : Matrix κ κ ℤ} {E' : Matrix κ' κ' ℤ} {a : Matrix κ' κ ℤ} {d k t : ℕ}

def integralIntertwiners (j : Matrix κ κ ℝ) (j' : Matrix κ' κ' ℝ) : AddSubgroup (Matrix κ' κ ℤ) where
  carrier := {a | a.map ((↑) : ℤ → ℝ) * j = j' * a.map ((↑) : ℤ → ℝ)}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    rw [Set.mem_ofPred_eq, Matrix.map_add _ Int.cast_add, Matrix.add_mul, Matrix.mul_add, ha, hb]
  neg_mem' {a} ha := by
    rw [Set.mem_ofPred_eq, Matrix.map_neg _ Int.cast_neg, Matrix.neg_mul, Matrix.mul_neg, ha]

omit [DecidableEq κ] [DecidableEq κ'] in
theorem mul_mem_integralIntertwiners {RowIndex3 : Type} [Fintype RowIndex3] {j'' : Matrix RowIndex3 RowIndex3 ℝ} {b : Matrix RowIndex3 κ' ℤ}
    (hb : b ∈ integralIntertwiners j' j'') (ha : a ∈ integralIntertwiners j j') : b * a ∈ integralIntertwiners j j'' :=
  show Matrix.map _ _ * j = j'' * Matrix.map _ _ by
    rw [map_intCast_mul7, Matrix.mul_assoc, ha, ← Matrix.mul_assoc, hb, Matrix.mul_assoc]

theorem mem_self_intertwiners_iff_centralizer {a : Matrix κ κ ℤ} : a ∈ integralIntertwiners j j ↔ a ∈ endomorphismRing j :=
  ⟨fun h _ e => e ▸ h.symm, fun h => (h j rfl).symm⟩

omit [DecidableEq κ'] in
theorem IsPrincipalPolarization.polarized_adjoint_pairing_identity (h : IsPrincipalPolarization j E) (ha : a ∈ integralIntertwiners j j')
    (E' : Matrix κ' κ' ℤ) :
    jᵀ * E.map ((↑) : ℤ → ℝ) * (E⁻¹ * aᵀ * E').map ((↑) : ℤ → ℝ) =
      (a.map ((↑) : ℤ → ℝ))ᵀ * (j'ᵀ * E'.map ((↑) : ℤ → ℝ)) := by
  rw [Matrix.mul_assoc, ← map_intCast_mul7, Matrix.mul_assoc,
    mul_nonsing_inv_cancel_left _ _ h.detIsUnit,
    map_intCast_mul7, transpose_map, ← Matrix.mul_assoc, ← transpose_mul, ha, transpose_mul,
      Matrix.mul_assoc]

theorem IsPrincipalPolarization.complex_structure_preserves_form (h : IsPrincipalPolarization j E) :
    jᵀ * E.map ((↑) : ℤ → ℝ) * j = E.map (↑) := by
  rw [← h.positive.isHermitian.eq, conjTranspose_eq_transpose_of_trivial, transpose_mul,
    transpose_transpose,
    ← transpose_map, h.alternating, Matrix.map_neg _ Int.cast_neg, mul_assoc, h.square, neg_mul_neg,
      mul_one]

theorem IsPrincipalPolarization.mem_of_adjoint_relation (h : IsPrincipalPolarization j E) (h' : IsPrincipalPolarization j' E')
    (ha : a ∈ integralIntertwiners j j') :
    E⁻¹ * aᵀ * E' ∈ integralIntertwiners j' j := by
  have u := (isUnit_iff_isUnit_det _).1 h.positive.isUnit
  change Matrix.map _ _ * j' = j * Matrix.map _ _
  rw [← nonsing_inv_mul_cancel_left _ (_ * j') u, ← nonsing_inv_mul_cancel_left _ (j * _) u,
    ← Matrix.mul_assoc _ _ j',
    h.polarized_adjoint_pairing_identity ha, ← Matrix.mul_assoc _ j, h.complex_structure_preserves_form, Matrix.mul_assoc _ _ j',
      h'.complex_structure_preserves_form,
    ← map_intCast_mul7, Matrix.mul_assoc E⁻¹, mul_nonsing_inv_cancel_left _ _ h.detIsUnit,
      map_intCast_mul7,
    transpose_map]

theorem IsPrincipalPolarization.polarized_adjoint_involutive (h : IsPrincipalPolarization j E) (h' : IsPrincipalPolarization j' E')
    (a : Matrix κ' κ ℤ) :
    E'⁻¹ * (E⁻¹ * aᵀ * E')ᵀ * E = a := by
  have inv : (E⁻¹)ᵀ = -E⁻¹ := by
    rw [transpose_nonsing_inv, h.alternating]
    exact inv_eq_left_inv (by rw [neg_mul_neg, nonsing_inv_mul _ h.detIsUnit])
  rw [transpose_mul, transpose_mul, transpose_transpose, inv, h'.alternating, Matrix.mul_neg,
    Matrix.mul_neg,
    Matrix.neg_mul, neg_neg, nonsing_inv_mul_cancel_left _ _ h'.detIsUnit,
    nonsing_inv_mul_cancel_right _ _ h.detIsUnit]

theorem IsPrincipalPolarization.exists_intertwiner_embedding (h : IsPrincipalPolarization j E) (h' : IsPrincipalPolarization j' E') :
    ∃ ι : integralIntertwiners j j' →+ EuclideanSpace ℝ (κ × κ'), Function.Injective ι ∧
      ∀ a b, ⟪ι a, ι b⟫ = (E⁻¹ * b.1ᵀ * E' * a.1).trace := by
  obtain ⟨_, ⟨U, rfl⟩, hU⟩ :=
    CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.1 h.positive.isStrictlyPositive
  obtain ⟨W, hValAux, hW⟩ :=
    CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.1 h'.positive.isStrictlyPositive
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at hU hW
  let f (a : integralIntertwiners j j') := W * a.1.map ((↑) : ℤ → ℝ) * (U⁻¹).val
  refine ⟨.mk' (fun a => WithLp.toLp 2 fun x => f a x.2 x.1) fun a b => ?_, fun a b e => ?_,
    fun a b => ?_⟩
  · ext x
    simp [f, Matrix.map_add _ Int.cast_add, Matrix.add_mul, Matrix.mul_add]
  · have e' : f a = f b := Matrix.ext fun x y => congrFun (congrArg WithLp.ofLp e) (y, x)
    have := congrArg (W⁻¹ * · * U.val) e'
    simp only [f, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one,
      nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 hValAux)] at this
    exact Subtype.ext (map_injective Int.cast_injective this)
  · have e := h.polarized_adjoint_pairing_identity b.2 E'
    rw [hU, hW] at e
    have t (X : Matrix κ κ ℤ) : ((X.trace : ℤ) : ℝ) = (X.map (↑)).trace := by simp [trace]
    have : (f b)ᵀ * f a = U.val * (E⁻¹ * b.1ᵀ * E' * a.1).map ((↑) : ℤ → ℝ) * (U⁻¹).val := by
      rw [map_intCast_mul7, ← Matrix.one_mul U.val, ← transpose_one, ← U.mul_inv,
        transpose_mul U.val,
        mul_assoc _ _ U.val, Matrix.mul_assoc _ (_ * U.val), ← Matrix.mul_assoc (_ * U.val), e]
      simp only [f, transpose_mul, Matrix.mul_assoc]
    replace this := congrArg trace this
    rw [trace_mul_cycle U.val, Units.inv_mul, one_mul] at this
    rw [t, ← this]
    simp [PiLp.inner_apply, Fintype.sum_prod_type, trace, mul_apply]

theorem IsPrincipalPolarization.exists_bounded_independent_intertwiners (h : IsPrincipalPolarization j E) (h' : IsPrincipalPolarization j' E')
    (dual : HasTraceDuality j' d) (d₀ : d ≠ 0)
    (k₀ : k ≠ 0) (ht : Fintype.card κ * Fintype.card κ' ≤ t) {A : Matrix κ κ' ℤ} {B : Matrix κ' κ ℤ}
    (hA : A ∈ integralIntertwiners j' j) (hB : B ∈ integralIntertwiners j j') (AB : A * B = k • 1) :
    ∃ r ≤ t, ∃ a : Fin r → Matrix κ' κ ℤ, (∀ i, a i ∈ integralIntertwiners j j') ∧
      (∀ i, (E⁻¹ * (a i)ᵀ * E' * a i).trace ≤ (d * k * approximationBound t) ^ 2) ∧
        ∀ x, (∀ i, (a i).map ((↑) : ℤ → ℝ) *ᵥ x = 0) → x = 0 := by
  obtain ⟨ι, inj, inner⟩ := h.exists_intertwiner_embedding h'
  obtain ⟨n, n₀, hn⟩ := exists_nsmul_mem_short_span_of_dual (t := t) (ι := ι) (d := d * k) (by simpa using ht)
    (fun m m₀ => by
      have pos := real_inner_self_pos.2 ((map_ne_zero_iff ι inj).2 m₀)
      rw [← one_le_sq_iff₀ (norm_nonneg _), ← real_inner_self_eq_norm_sq]
      rw [inner] at pos ⊢
      exact_mod_cast pos) (mul_ne_zero d₀ k₀) (fun φ => by
      obtain ⟨b, hb⟩ :=
        dual (φ.comp (.mk' (fun x => ⟨_, mul_mem_integralIntertwiners (mem_self_intertwiners_iff_centralizer.2 x.2) hB⟩) fun x y =>
        Subtype.ext (Matrix.add_mul ..)))
      refine ⟨⟨_, h'.mem_of_adjoint_relation h (mul_mem_integralIntertwiners hA (mem_self_intertwiners_iff_centralizer.2 b.2))⟩, fun m => ?_⟩
      have e := hb ⟨_, mem_self_intertwiners_iff_centralizer.1 (mul_mem_integralIntertwiners m.2 hA)⟩
      rw [AddMonoidHom.comp_apply, AddMonoidHom.mk'_apply,
        show (⟨_, _⟩ : integralIntertwiners j j') = k • m from Subtype.ext (by
        simp only [Matrix.mul_assoc, AB, Matrix.mul_smul, Matrix.mul_one,
          AddSubgroupClass.coe_nsmul]),
        map_nsmul, Matrix.mul_assoc, trace_mul_comm] at e
      rw [inner, h'.polarized_adjoint_involutive h, e]
      simp [mul_assoc]) ⟨B, hB⟩
  let c : integralIntertwiners j j' →+ Matrix κ' κ ℝ :=
    (Int.castAddHom ℝ).mapMatrix.comp (integralIntertwiners j j').subtype
  obtain ⟨f, mem, span, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ
    (c '' {b | ‖ι b‖ ≤ (d * k * approximationBound t : ℕ)})
  choose a short ha using mem
  refine ⟨_, (Submodule.finrank_le _).trans (by simpa [finrank_matrix, mul_comm] using ht), fun i =>
    a i,
    fun i => (a i).2, fun i => ?_, fun x hx => ?_⟩
  · have := pow_le_pow_left₀ (norm_nonneg _) (short i) 2
    rw [← real_inner_self_eq_norm_sq, inner] at this
    exact_mod_cast this
  · have all : ∀ X ∈ Submodule.span ℝ (Set.range f), X *ᵥ x = 0 := fun X hX =>
      (Submodule.span_le (p := LinearMap.ker ((mulVecBilin ℝ ℝ).flip x))).2
        (Set.range_subset_iff.2 fun i => ha i ▸ hx i) hX
    have zero := all (c (n • ⟨B, hB⟩))
      ((AddSubgroup.closure_le ((Submodule.span ℝ _).toAddSubgroup.comap c)).2
      (fun b hb => span.ge (Submodule.subset_span ⟨b, hb, rfl⟩)) hn)
    rw [map_nsmul, smul_mulVec, smul_eq_zero_iff_right n₀] at zero
    have e := congrArg (A.map ((↑) : ℤ → ℝ) *ᵥ ·) (show B.map ((↑) : ℤ → ℝ) *ᵥ x = 0 from zero)
    have one : (k • (1 : Matrix κ κ ℤ)).map ((↑) : ℤ → ℝ) = k • 1 :=
      (map_nsmul (Int.castRingHom ℝ).mapMatrix k 1).trans (by rw [map_one])
    simpa only [mulVec_mulVec, ← map_intCast_mul7, AB, one, smul_mulVec, one_mulVec, mulVec_zero,
      smul_eq_zero_iff_right k₀] using e

end Reduction24

namespace Reduction24

open Matrix ExplicitArithmeticBounds Polynomial

variable {κ κ' : Type} [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ'] {j : Matrix κ κ ℝ}
  {j' : Matrix κ' κ' ℝ} {E : Matrix κ κ ℤ} {E' : Matrix κ' κ' ℤ} {g h : ℕ}

omit [DecidableEq κ'] in
theorem IsComplexStructure.exists_period_map_of_intertwiner {P : Matrix (Fin g) κ ℂ} {P' : Matrix (Fin h) κ' ℂ}
    (p : IsComplexStructure P j)
    (p' : IsComplexStructure P' j') {a : Matrix κ' κ ℤ} (ha : a ∈ integralIntertwiners j j') :
    ∃ T : Matrix (Fin h) (Fin g) ℂ, T * P = P' * a.map ((↑) : ℤ → ℂ) := by
  choose x hx using fun a : Fin g => p.2.2 (Pi.single a 1)
  obtain ⟨X, hX⟩ : ∃ X : Matrix κ (Fin g) ℝ, P * X.map ((↑) : ℝ → ℂ) = 1 := ⟨of fun i a => x a i, by
    ext b a
    simpa [mulVec, dotProduct, Matrix.mul_apply, Pi.single_apply, one_apply] using congrFun
      (hx a) b⟩
  have split : (P.map Complex.re).map ((↑) : ℝ → ℂ) + Complex.I • (P.map Complex.im).map ((↑) : ℝ →
    ℂ) = P := by
    ext a b
    simp [mul_comm Complex.I]
  have key {n : ℕ} (Y : Matrix (Fin n) κ ℂ) (hY : Y * j.map ((↑) : ℝ → ℂ) = Complex.I • Y) :
      Y * (X * P.map Complex.re + j * (X * P.map Complex.im)).map ((↑) : ℝ →
        ℂ) = Y * X.map ((↑) : ℝ → ℂ) * P := by
    rw [Matrix.map_add _ Complex.ofReal_add, Matrix.mul_add, map_ofReal_mul5, map_ofReal_mul5,
      map_ofReal_mul5,
      ← Matrix.mul_assoc Y (j.map _), hY, Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.mul_smul,
        ← Matrix.mul_add,
      ← Matrix.mul_add, split, Matrix.mul_assoc]
  have one : X * P.map Complex.re + j * (X * P.map Complex.im) = 1 := p.real_matrix_eq_of_mul_eq (by
    rw [key P p.1, hX, Matrix.one_mul, Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one,
      Matrix.mul_one])
  refine ⟨P' * a.map ((↑) : ℤ → ℂ) * X.map ((↑) : ℝ → ℂ), ?_⟩
  rw [← key, one, Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one, Matrix.mul_one]
  rw [← ofReal_map_intCast_matrix, Matrix.mul_assoc, ← map_ofReal_mul5, ha, map_ofReal_mul5,
    ← Matrix.mul_assoc, p'.1,
    Matrix.smul_mul]

theorem IsPrincipalPolarization.posDef_of_trivial_common_kernel (hE : IsPrincipalPolarization j E) (hPolar8 : IsPrincipalPolarization j' E') {r : ℕ} {a : Fin r →
    Matrix κ' κ ℤ}
    (ha : ∀ i, a i ∈ integralIntertwiners j j') (free : ∀ x, (∀ i, (a i).map ((↑) : ℤ → ℝ) *ᵥ x = 0) → x = 0) :
    (jᵀ * E.map ((↑) : ℤ → ℝ) * (∑ i, E⁻¹ * (a i)ᵀ * E' * a i).map ((↑) : ℤ → ℝ)).PosDef := by
  have e : jᵀ * E.map ((↑) : ℤ → ℝ) * (∑ i, E⁻¹ * (a i)ᵀ * E' * a i).map ((↑) : ℤ → ℝ) =
      ∑ i, ((a i).map ((↑) : ℤ → ℝ))ᴴ * (j'ᵀ * E'.map ((↑) : ℤ → ℝ)) * (a i).map ((↑) : ℤ → ℝ) := by
    change _ * (Int.castRingHom ℝ).mapMatrix _ = _
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [conjTranspose_eq_transpose_of_trivial, ← hE.polarized_adjoint_pairing_identity (ha i),
      Matrix.mul_assoc _ _ ((a i).map _),
      ← map_intCast_mul7]
    rfl
  rw [e]
  have hNormZero (i) := hPolar8.positive.posSemidef.conjTranspose_mul_mul_same ((a i).map ((↑) : ℤ → ℝ))
  refine .of_dotProduct_mulVec_pos (Matrix.posSemidef_sum _ fun i _ =>
    hNormZero i).isHermitian fun x x₀ => ?_
  obtain ⟨i, hi⟩ := not_forall.1 (mt (free x) x₀)
  rw [sum_mulVec, dotProduct_sum]
  refine Finset.sum_pos' (fun i _ => (hNormZero i).dotProduct_mulVec_nonneg x) ⟨i, Finset.mem_univ i, ?_⟩
  simpa only [star_mulVec, dotProduct_mulVec,
    vecMul_vecMul] using hPolar8.positive.dotProduct_mulVec_pos hi

omit [DecidableEq κ'] in
theorem IsPrincipalPolarization.sum_polynomial_pullback_forms (hE : IsPrincipalPolarization j E) (alt : E'ᵀ = -E') {r : ℕ} (a : Fin r →
    Matrix κ' κ ℤ)
    {s : Matrix κ κ ℤ} (hs : ∑ i, E⁻¹ * (a i)ᵀ * E' * a i = s) (q : ℤ[X]) :
    ∑ i, (a i * aeval s q)ᵀ * E' * (a i * aeval s q) = E * (aeval s q * s * aeval s q) := by
  have e : E * s = ∑ i, (a i)ᵀ * (E' * a i) := by
    simp only [← hs, Finset.mul_sum, Matrix.mul_assoc,
      mul_nonsing_inv_cancel_left _ _ hE.detIsUnit]
  have symm : sᵀ * E = E * s := neg_injective (by
    rw [← mul_neg, ← hE.alternating, ← transpose_mul, e, transpose_sum, ← Finset.sum_neg_distrib]
    simp only [transpose_mul, transpose_transpose, alt, Matrix.mul_neg, Matrix.neg_mul,
      Matrix.mul_assoc])
  have poly : (aeval s q)ᵀ * E = E * aeval s q := by
    induction q using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, transpose_add, add_mul, mul_add, hp, hq]
    | monomial n c =>
      rw [aeval_monomial, ← Algebra.smul_def, transpose_smul, transpose_pow, smul_mul_assoc,
        mul_smul_comm,
        ((show SemiconjBy E s sᵀ from symm.symm).pow_right n).eq]
  rw [← mul_assoc, ← mul_assoc, ← poly, mul_assoc _ E, e, Finset.mul_sum, Finset.sum_mul]
  simp only [transpose_mul, Matrix.mul_assoc]

theorem computable_auxiliary_coordinate_bound : Computable squaredProductBound := by
  have := computable_coordinate_bound
  have : Computable factorialPowerFactorial := by
    unfold factorialPowerFactorial
    fun_prop
  unfold squaredProductBound
  fun_prop

end Reduction24

section

open ArithBounds ArithBounds.IsArithmeticSubgroup ArithBounds.EffectiveBounds ArithBounds.Embedding6 ArithBounds.NumberFieldHeights3 ArithBounds.TorsionTower
namespace Reduction24

open NumberField Module Height
open scoped IntermediateField

variable {n : ℕ} {K : AlgebraicIntermediateField2} [NumberField K] {G : Type} [Monoid G] [Fintype G]
    {ρ : absoluteFixingGroup2 K →* G}

theorem exists_bounded_kernel_fixed_field (hK : finrank ℚ K ≤ n) (hG : Fintype.card G ≤ n)
    (h : ∃ Z : Finset AlgebraicClosureRat, ∀ s : absoluteFixingGroup2 K, (∀ z ∈ Z, s.1 z = z) → ρ s = 1) :
    ∃ (L : AlgebraicIntermediateField2) (_ : NumberField L), finrank ℚ L ≤ galoisDegreeBound n ∧ ∀ s : absoluteFixingGroup2 K,
      (∀ z ∈ L, s.1 z = z) ↔ ρ s = 1 := by
  classical
  let w : absoluteFixingGroup2 K →* AddMonoid.End (G → ZMod 2) :=
    { toFun := fun s => (LinearMap.funLeft ℤ (ZMod 2) (· * ρ s)).toAddMonoidHom
      map_one' := AddMonoidHom.ext fun y => funext fun x => congrArg y (by simp)
      map_mul' := fun s t => AddMonoidHom.ext fun y => funext fun x => congrArg y (by
        simp [mul_assoc]) }
  have one (s : absoluteFixingGroup2 K) (e : ρ s = 1) (y : G → ZMod 2) : w s y = y :=
    funext fun x => congrArg y (by simp [e])
  obtain ⟨Z, hDataZ⟩ := h
  obtain ⟨L, _, -, d, k⟩ :=
    TorsionTower.exists_torsion_field_of_bounded_degree (K := K) w (N := 0) (c := 2 ^ n) (Set.toFinite _)
    ((Set.ncard_le_card _).trans (by
      rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card]
      exact Nat.pow_le_pow_right two_pos hG)) ⟨Z, fun s e y _ => one s (hDataZ s e) y⟩
  refine ⟨L, inferInstance, d.trans (Nat.mul_le_mul_left _ hK), fun s => (k s).trans
    ⟨fun e => by_contra fun o => ?_, fun e y _ => one s e y⟩⟩
  have : (Pi.single 1 1 : G → ZMod 2) (1 * ρ s) = (Pi.single 1 1 : G → ZMod 2) 1 :=
    congrFun (e (Pi.single 1 1) (zero_smul _ _)) 1
  rw [one_mul, Pi.single_eq_of_ne o, Pi.single_eq_same] at this
  exact zero_ne_one this

theorem exists_bounded_galois_separator (hK : finrank ℚ K ≤ n ∧
    (discr K).natAbs ≤ n) (hG : Fintype.card G ≤ n)
    (h : ∃ Z : Finset AlgebraicClosureRat, ∀ s : absoluteFixingGroup2 K, (∀ z ∈ Z, s.1 z = z) → ρ s = 1)
    (u : ∀ (w : Place4 K) (E : PadicEmbeddingAtPlace w) (s : absoluteFixingGroup2 K), n < E.p →
      IsResiduePowerAction2 E.e 1 s.1 → ρ s = 1) :
    ∃ (L : AlgebraicIntermediateField2) (_ : NumberField L) (a : L), finrank ℚ L ≤ factorialExponentialBound n ∧
      mulHeight₁ a ≤ factorialExponentialBound n ∧
      ∀ s t : absoluteFixingGroup2 K, s.1 a = t.1 a → ρ s = ρ t := by
  obtain ⟨L, _, d, k⟩ := exists_bounded_kernel_fixed_field hK.1 hG h
  have D := TorsionTower.discr_le_pow_of_prime_support d n.factorial_ne_zero fun p hp m =>
    hp.dvd_factorial.2 (not_lt.1 fun l => by
    have := Fact.mk hp
    refine discr_not_dvd_of_inertia_fixes (K := K) (fun o => ?_) (fun w hw g ⟨E, e⟩ =>
      (k g).2 (u w E g ?_ e)) m
    · exact (l.trans_le ((Nat.le_of_dvd (Int.natAbs_pos.2 (discr_ne_zero K)) o).trans hK.2)).false
    · have := (E.above _).1 hw
      rw [Int.cast_natCast, show (((p : 𝓞 K) : K) : AlgebraicClosureRat) = p by
        simp, map_natCast, torsionInput.norm_natCast_lt_one_iff_dvd] at this
      rwa [(Nat.prime_dvd_prime_iff_eq E.prime.out hp).1 this])
  obtain ⟨a, i, g, c⟩ := exists_small_primitive_element2 d D
  refine ⟨L, inferInstance, a, d.trans (Nat.le_add_right _ _),
    (NumberFieldHeights3.mulHeight1_le_of_integral_bound i (by exact_mod_cast Nat.succ_pos _) c).trans ?_,
      fun s t e => ?_⟩
  · exact_mod_cast (Nat.pow_le_pow_right (Nat.succ_pos _) d).trans (Nat.le_add_left _ _)
  have : ((t⁻¹ * s).1.toRingHom.comp (algebraMap L AlgebraicClosureRat)).toRatAlgHom =
    (algebraMap L AlgebraicClosureRat).toRatAlgHom := by
    refine AlgHom.ext_of_adjoin_eq_top (s := {a}) ?_ ?_
    · rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
        (Algebra.IsAlgebraic.isAlgebraic a), g]
      rfl
    · rintro _ rfl
      exact (t.1.symm_apply_eq).2 e
  rw [← mul_inv_cancel_left t s, map_mul, (k (t⁻¹ * s)).1 fun z m => DFunLike.congr_fun this ⟨z, m⟩,
    mul_one]

end Reduction24

end

section

open ArithBounds.AbelianVariety2 ArithBounds.IsArithmeticSubgroup ArithBounds.EffectiveBounds ArithBounds.CoordinateBoundParameters ArithBounds.TorsionTower
namespace Reduction24

open Matrix

variable {κ : Type} [Fintype κ] [DecidableEq κ] {g M k : ℕ}

theorem exists_cover_list_of_pair_bound {X T : Type} [Nonempty X] (S : Finset T) {R : X → X →
    Prop} {code : X → T → Prop}
    (h : ∀ x y t, code x t → code y t → R x y) :
    ∃ S' : Finset X, S'.card ≤ S.card ∧ ∀ x, ∀ t ∈ S, code x t → ∃ y ∈ S', R x y := by
  classical
  exact ⟨S.image fun t => Classical.epsilon (code · t), Finset.card_image_le, fun x t ht hx =>
    ⟨_, Finset.mem_image_of_mem _ ht, h x _ t hx (Classical.epsilon_spec (p := (code · t)) ⟨x,
      hx⟩)⟩⟩

open Module Height in
theorem exists_bounded_period_representatives (M₀ : M ≠ 0) (hBound104 : 8 ∣ M) (level : twiceFactorialPeriodBound g ∣ M) (H : ℕ) :
    ∃ S : Finset (Matrix (Fin g) (Fin g) ℂ), S.card ≤ thetaHeightPigeonholeBound g M H ∧
      ∀ (L : Type) [Field L] [NumberField L]
      (z : AlgebraicThetaPoint g M L), finrank ℚ L ≤ H → mulHeight z.y ≤ H → ∃ Ω ∈ S,
        ∃ (T : Matrix (Fin g) (Fin g) ℂ)
        (U : Matrix _ _ ℤ), T * periodMatrix z.Ω = periodMatrix Ω * U.map ((↑) : ℤ → ℂ) ∧
          Uᵀ * J (Fin g) ℤ * U = J (Fin g) ℤ := by
  classical
  obtain ⟨Z, c, m⟩ := exists_finset_roots (boundedIntegerLists ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1))
  obtain ⟨S, hS, rep⟩ :=
    exists_cover_list_of_pair_bound (Fintype.piFinset fun _ : BoundedCoordinatePair (Fin g) M × BoundedCoordinatePair (Fin g) M =>
    Z)
    (R := fun Ω Ω' : Matrix (Fin g) (Fin g) ℂ => IsPeriodMatrix Ω' ∧ ∃ c : ℂ,
      thetaNullValue M Ω = c • thetaNullValue M Ω')
    (code := fun Ω t => IsPeriodMatrix Ω ∧ t = fun b => thetaNullValue M Ω b.1 / thetaNullValue M Ω b.2) fun Ω Ω' t
      ⟨s, e⟩ ⟨s', e'⟩ => by
      obtain ⟨b, hb⟩ :=
        Function.ne_iff.1 (thetaCoordinates_ne_zero s (even_iff_two_dvd.2 (.trans (by decide) hBound104)) M₀ 0)
      replace hb : thetaNullValue M Ω b ≠ 0 := fun q => hb (by
        rw [theta_coord_eq_translate s, twisted_translate, zero_add, show theta7 _ _ = 0 from q,
          mul_zero, Pi.zero_apply])
      refine ⟨s', thetaNullValue M Ω b / thetaNullValue M Ω' b, funext fun a => ?_⟩
      rw [Pi.smul_apply, smul_eq_mul, div_mul_comm,
        show _ / _ = _ / _ from congrFun (e'.symm.trans e) (a, b),
        div_mul_cancel₀ _ hb]
  refine ⟨S, hS.trans (by simpa [thetaHeightPigeonholeBound] using Nat.pow_le_pow_left c _), fun L _ _ z hd hy => ?_⟩
  obtain ⟨Ω, mem, s, c, q⟩ := rep z.Ω _ (Fintype.mem_piFinset.2 fun b => by
    obtain ⟨κ, kappa, e⟩ := z.hMatches
    obtain ⟨l, a, o, r⟩ := exists_bounded_annihilating_list z.i hd ((mul_height_ratio_le z.y b.1 b.2).trans hy)
    refine m _ l a o ?_
    simpa only [e, map_div₀, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ kappa,
      Function.comp_apply] using r)
    ⟨z.isPeriodMatrix, rfl⟩
  exact ⟨Ω, mem, exists_symplectic_of_theta_proportional z M₀ level s q⟩

omit [DecidableEq κ] in
theorem IsComplexStructure.intertwines_of_period_matrix_map {P P' : Matrix (Fin g) κ ℂ} {j j' : Matrix κ κ ℝ} (h : IsComplexStructure P j)
    (h' : IsComplexStructure P' j')
    {U : Matrix κ κ ℤ} {A : Matrix (Fin g) (Fin g) ℂ} (k : P' * U.map ((↑) : ℤ → ℂ) = A * P) :
      IntertwinesComplex j j' U := by
  have m (X Y : Matrix κ κ ℝ) :
    (X * Y).map ((↑) : ℝ → ℂ) = X.map ((↑) : ℝ → ℂ) * Y.map ((↑) : ℝ → ℂ) :=
    Matrix.map_mul (f := Complex.ofRealHom)
  have e : P' * (U.map ((↑) : ℤ → ℝ) * j).map ((↑) : ℝ → ℂ) =
      P' * (j' * U.map ((↑) : ℤ → ℝ)).map ((↑) : ℝ → ℂ) := by
    rw [m, m, show (U.map ((↑) : ℤ → ℝ)).map ((↑) : ℝ → ℂ) = U.map (↑) from rfl, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, h'.1, k, Matrix.smul_mul, k, Matrix.mul_assoc, h.1, Matrix.mul_smul]
  ext a b
  exact congrFun (h'.2.1 (a₁ := fun a => _) (a₂ := fun a => _) (funext fun i =>
    congrFun (congrFun e i) b)) a

theorem mul_eq_smul_one_of_reverse_mul {C D : Matrix κ κ ℤ} (k₀ : k ≠ 0) (h : D * C = k • 1) :
    C * D = k • 1 := by
  have d : C.det ≠ 0 := fun e => by
    have := congrArg det h
    rw [det_mul, e, mul_zero, ← natCast_zsmul, det_smul, det_one, mul_one] at this
    exact pow_ne_zero _ (Nat.cast_ne_zero.2 k₀) this.symm
  have e : C * D * C * C.adjugate = k • 1 * C * C.adjugate := by
    rw [Matrix.mul_assoc C, h, Matrix.mul_smul, Matrix.smul_mul k 1, Matrix.mul_one, Matrix.one_mul]
  rw [Matrix.mul_assoc, Matrix.mul_assoc _ C, mul_adjugate, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.mul_one,
    Matrix.mul_one] at e
  exact smul_right_injective _ d e

def matrixImageMod (k : ℕ) (C : Matrix κ κ ℤ) : Set (κ → ZMod k) :=
  Set.range fun (m : κ → ℤ) i => (C *ᵥ m) i

theorem factor_of_eq_matrixImageMod {C C' D : Matrix κ κ ℤ} (h : C' * D = k • 1)
    (e : matrixImageMod k C = matrixImageMod k C') : ∃ a, C = C' * a := by
  have (l : κ) : ∃ m, C *ᵥ Pi.single l 1 = C' *ᵥ m := by
    obtain ⟨m, hm⟩ := e.le ⟨Pi.single l 1, rfl⟩
    choose q hq using fun j => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun hm j)
    refine ⟨m + D *ᵥ q, funext fun j => ?_⟩
    rw [mulVec_add, mulVec_mulVec, h, smul_mulVec, one_mulVec, Pi.add_apply, Pi.smul_apply,
      nsmul_eq_mul, ← hq,
      add_sub_cancel]
  choose m hm using this
  refine ⟨of fun i l => m l i, ext fun i l => ?_⟩
  simpa [mul_apply, mulVec, dotProduct, Pi.single_apply] using congrFun (hm l) i

def EncodesPolarizedStructure (k : ℕ) (x : Matrix (symplecticIndex g) (symplecticIndex g) ℝ × Matrix (symplecticIndex g) (symplecticIndex g) ℤ)
    (t : Matrix (Fin g) (Fin g) ℂ × Set (symplecticIndex g → ZMod k)) : Prop :=
  ∃ (N : Matrix (Fin g) (Fin g) ℂ) (C D : Matrix (symplecticIndex g) (symplecticIndex g) ℤ), IsUnit N.det ∧
    IsComplexStructure (N * (periodMatrix t.1 * C.map ((↑) : ℤ → ℂ))) x.1 ∧ Cᵀ * -J (Fin g) ℤ * C = x.2 ∧
      D * C = k • 1 ∧
      matrixImageMod k C = t.2

theorem EncodesPolarizedStructure.unique2 (k₀ : k ≠ 0) {x y : Matrix (symplecticIndex g) (symplecticIndex g) ℝ × Matrix (symplecticIndex g)
    (symplecticIndex g) ℤ} {t}
    (hx : EncodesPolarizedStructure k x t) (hy : EncodesPolarizedStructure k y t) :
      ∃ a, IsUnit a ∧ IntertwinesComplex x.1 y.1 a ∧ aᵀ * y.2 * a = x.2 := by
  obtain ⟨N, C, D, u, p, f, d, r⟩ := hx
  obtain ⟨N', C', D', -, p', f', d', r'⟩ := hy
  obtain ⟨a, ha⟩ := factor_of_eq_matrixImageMod (mul_eq_smul_one_of_reverse_mul k₀ d') (r.trans r'.symm)
  obtain ⟨b, hb⟩ := factor_of_eq_matrixImageMod (mul_eq_smul_one_of_reverse_mul k₀ d) (r'.trans r.symm)
  have exists_fourth_roots : a * b = 1 := by
    have : D' * C' = D' * C' * (a * b) := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc C', ← ha, ← hb]
    rw [d', Matrix.smul_mul, Matrix.one_mul, ← natCast_zsmul, ← natCast_zsmul] at this
    exact (smul_right_injective _ (Nat.cast_ne_zero.2 k₀) this).symm
  refine ⟨a, .of_mul_eq_one b exists_fourth_roots, p.intertwines_of_period_matrix_map p' (A := N' * N⁻¹) ?_, ?_⟩
  · rw [Matrix.mul_assoc N' N⁻¹, nonsing_inv_mul_cancel_left _ _ u, ha, Matrix.mul_assoc,
      Matrix.mul_assoc]
    congr 2
    exact (Matrix.map_mul (f := Int.castRingHom ℂ)).symm
  · rw [← f, ← f', ha, transpose_mul]
    simp only [Matrix.mul_assoc]

theorem encode_of_symplectic_period_change {Ω Ω' N T : Matrix (Fin g) (Fin g) ℂ} {C D U E : Matrix (symplecticIndex g)
    (symplecticIndex g) ℤ} {j}
    (d : N.det ≠ 0) (p : IsComplexStructure (N * (periodMatrix Ω * C.map ((↑) : ℤ → ℂ))) j)
      (f : Cᵀ * -J (Fin g) ℤ * C = E)
    (i : D * C = k • 1) (t : T * periodMatrix Ω = periodMatrix Ω' * U.map ((↑) : ℤ → ℂ))
    (u : Uᵀ * J (Fin g) ℤ * U = J (Fin g) ℤ) :
      EncodesPolarizedStructure k (j, E) (Ω', matrixImageMod k (U * C)) := by
  have m (X Y : Matrix (symplecticIndex g) (symplecticIndex g) ℤ) :
      (X * Y).map ((↑) : ℤ → ℂ) = X.map ((↑) : ℤ → ℂ) * Y.map ((↑) : ℤ → ℂ) :=
    Matrix.map_mul (f := Int.castRingHom ℂ)
  obtain ⟨V, hV⟩ : ∃ V, V * U = 1 := ⟨-J (Fin g) ℤ * (Uᵀ * J (Fin g) ℤ), by
    rw [Matrix.mul_assoc, u, Matrix.neg_mul, J_squared, neg_neg]⟩
  have hT : IsUnit T.det := by
    refine isUnit_det_of_right_inverse (B := periodMatrix Ω * V.map ((↑) : ℤ → ℂ) *
      (fromRows 0 1 : Matrix (symplecticIndex g) (Fin g) ℂ)) ?_
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, t, Matrix.mul_assoc (periodMatrix Ω'), ← m,
      mul_eq_one_comm.1 hV]
    simp [fromCols_mul_fromRows]
  refine ⟨N * T⁻¹, U * C, D * V, ?_, ?_, ?_, ?_, rfl⟩
  · rw [det_mul]
    exact d.isUnit.mul (isUnit_nonsing_inv_det T hT)
  · rwa [m, ← Matrix.mul_assoc _ (U.map _), ← t, Matrix.mul_assoc N, Matrix.mul_assoc T,
      nonsing_inv_mul_cancel_left _ _ hT]
  · rw [← f, transpose_mul]
    conv_rhs => rw [← u]
    simp only [Matrix.mul_assoc, Matrix.mul_neg, Matrix.neg_mul]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc V, hV, Matrix.one_mul, i]

open NumberField Module in
theorem IsCommensuratePeriodLattice.exists_bounded_field_of_definition {K : AlgebraicIntermediateField2} [NumberField K] {A : AbelianVariety5 K}
    {σ : K →+* ℂ} {U}
    {t : Fin (dimension6 A) → _} {u : _ →+ Points4 A σ} {b n : ℕ} {Ω}
      (h : IsCommensuratePeriodLattice u.ker Ω k) (k₀ : k ≠ 0)
    (M₀ : M ≠ 0) (hBound104 : 8 ∣ M) (hb : finrank ℚ K ≤ b) (hA : dimension6 A ≤ b)
    (good : ∀ (w : Place4 K) (E : PadicEmbeddingAtPlace w), n < E.p → InertiaFixesTorsion2 A w)
    (x : IsNormalizedUniformization2 (U := U) t u) :
      ∃ (L : AlgebraicIntermediateField2) (_ : NumberField L) (z : AlgebraicThetaPoint _ M L),
      z.Ω = Ω ∧ finrank ℚ L ≤ fieldDegreeTowerBound (b + M + k) := by
  obtain ⟨hOmegaPos, N, hN, ker, exp⟩ := h
  obtain ⟨P, out, -⟩ := exists_small_prime_places K n
  obtain ⟨_, ε, _, _, X, ρ, B, rfl, -, r⟩ :=
    Abelian2.period_uniformization_of_kernel_data (A := Abelian2.toVariety4 A) (g := dimension6 A)
    (u := u) rfl
    ⟨x.1, x.2, x.3, x.4⟩ hOmegaPos hN k₀ (fun z o => (ker z o).imp fun _ => Eq.symm)
    fun m => (u.map_nsmul _ _).symm.trans (exp _ ⟨m, rfl⟩)
  obtain ⟨L, _, z, eq, deg, -⟩ :=
    level_bounds_of_period_model_transport (n := b + M + k) (hb.trans (by omega))
    (by omega) M₀ (by
      omega) hBound104 (fun w hw γ i => i.elim fun E _ => good w E (out w hw E) γ i)
        (B.identity_period_family k₀ r)
    (by omega) k₀ le_add_self fun _ => B.identity_level_eight_action_lift k₀ r
  exact ⟨L, ‹_›, z, eq, le_add_right deg⟩

theorem computable_required_period_level : Computable twiceFactorialPeriodBound := by
  have h : Computable fun g => projectionBoundConstant g 2 := computable_projectionBound.comp .id (.const 2)
  unfold twiceFactorialPeriodBound
  exact BasicComputability.computable_nat_mul4 (.const 2) (BasicComputability.computable_factorial2
    (BasicComputability.computable_nat_mul4 (by fun_prop) h))

end Reduction24

end
