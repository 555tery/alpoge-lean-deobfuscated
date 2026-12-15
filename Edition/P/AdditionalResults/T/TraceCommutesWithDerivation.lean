/- Reading edition
Uses Jacobi's formula for derivatives of determinants and left multiplication matrices to
prove that field trace commutes with compatible derivations and sends logarithmic
derivatives to logarithmic derivatives of norms.
-/

module
public import P.AdditionalResults.S.SeparatingSimpleSubfield

@[expose] public section

noncomputable section

open coordinateData.V IntermediateField
open scoped WithZero

namespace FunctionFields

section DyadicBounds

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

private theorem derivation_prod2 {ι : Type*} [DecidableEq ι] (D : Derivation R A A)
    (s : Finset ι) (f : ι → A) :
    D (∏ i ∈ s, f i) = ∑ j ∈ s, ∏ i ∈ s, if i = j then D (f i) else f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, D.leibniz, ih, smul_eq_mul, smul_eq_mul,
      Finset.prod_insert ha]
    simp only [↓reduceIte]
    have h1 : ∏ i ∈ s, (if i = a then D (f i) else f i) = ∏ i ∈ s, f i :=
      Finset.prod_congr rfl fun i hi => by
        simp [show i ≠ a by rintro rfl; exact ha hi]
    have h2 : ∀ j ∈ s, ∏ i ∈ insert a s, (if i = j then D (f i) else f i) =
        f a * ∏ i ∈ s, (if i = j then D (f i) else f i) := fun j hj => by
      rw [Finset.prod_insert ha]
      simp [show a ≠ j by rintro rfl; exact ha hj]
    rw [h1, Finset.sum_congr rfl h2, ← Finset.mul_sum]
    ring

private theorem derivation_det_eq_trace_adjugate {n : Type*} [Fintype n] [DecidableEq n] (D : Derivation R A A)
    (M : Matrix n n A) : D M.det = (M.adjugate * M.map D).trace := by
  have hcol : ∀ σ : Equiv.Perm n, D (∏ i, M (σ i) i) =
      ∑ j, ∏ i, (M.updateCol j fun r => D (M r j)) (σ i) i := fun σ => by
    rw [derivation_prod2]
    refine Finset.sum_congr rfl fun j _ => Finset.prod_congr rfl fun i _ => ?_
    rw [Matrix.updateCol_apply]
    split_ifs with h
    · subst h
      rfl
    · rfl
  calc D M.det = ∑ j, (M.updateCol j fun r => D (M r j)).det := by
        rw [Matrix.det_apply, map_sum]
        simp_rw [Matrix.det_apply]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Units.smul_def, map_zsmul, hcol, Finset.smul_sum]
        simp_rw [Units.smul_def]
    _ = (M.adjugate * M.map D).trace := by
        simp only [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec]
        simp [Matrix.trace, Matrix.mul_apply, Matrix.mulVec, dotProduct]

private theorem derivation_eq_zero_of_separating_zero {K B M : Type*} [Field K] [Field B]
    [Algebra K B] [AddCommGroup M] [Module B M] [Module K M] [IsScalarTower K B M] {t : B}
    [Algebra.IsSeparable K⟮t⟯ B] (E : Derivation K B M) (hE : E t = 0) : E = 0 := by
  have key : ∀ y ∈ K⟮t⟯, E y = 0 := fun y hy => by
    induction hy using IntermediateField.adjoin_induction with
    | mem y hy =>
      rw [Set.mem_singleton_iff.1 hy]
      exact hE
    | algebraMap a => exact E.map_algebraMap a
    | add y z _ _ a b => rw [map_add, a, b, add_zero]
    | inv y _ a => rw [E.leibniz_inv, a, smul_zero]
    | mul y z _ _ a b => rw [E.leibniz, a, b, smul_zero, smul_zero, add_zero]
  let _ : Module K⟮t⟯ M := Module.compHom M (algebraMap K⟮t⟯ B)
  have : IsScalarTower K⟮t⟯ B M := ⟨fun c a m => by
    show (c • a) • m = algebraMap K⟮t⟯ B c • a • m
    rw [Algebra.smul_def, mul_smul]⟩
  let E' : Derivation K⟮t⟯ B M := Derivation.mk'
    { toFun := E
      map_add' := map_add E
      map_smul' := fun c y => by
        rw [Algebra.smul_def, E.leibniz, show E (algebraMap K⟮t⟯ B c) = 0 from key _ c.2,
          smul_zero, add_zero]
        rfl }
    E.leibniz
  ext y
  have e := E'.map_aeval (minpoly K⟮t⟯ y) y
  rw [minpoly.aeval, map_zero, eq_comm, smul_eq_zero] at e
  rw [Derivation.zero_apply]
  exact e.resolve_left
    ((Algebra.IsSeparable.isSeparable K⟮t⟯ y).aeval_derivative_ne_zero (minpoly.aeval _ _))

private theorem trace_map_derivation {n : Type*} [Fintype n] (D : Derivation R A A)
    (M : Matrix n n A) : (M.map D).trace = D M.trace := by
  simp [Matrix.trace, map_sum]

end DyadicBounds

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [hasGraphSizeBound k F]

private theorem functionField_adjoin_of_separating {x : F} (w : k⟮x⟯) (hIntegral35 : IsSeparatingElement k (w : F)) :
    hasGraphSizeBound k k⟮x⟯ := by
  refine hasGraphSizeBound.sub2 _ fun e => hIntegral35.1 ?_
  have hmem : (w : F) ∈ (⊥ : IntermediateField k F) := e ▸ w.2
  obtain ⟨a, ha⟩ := IntermediateField.mem_bot.1 hmem
  exact ha ▸ isAlgebraic_algebraMap a

omit [hasGraphSizeBound k F] in
private theorem transcendental_of_separating_sub {x : F} (w : k⟮x⟯)
    (hIntegral35 : IsSeparatingElement k (w : F)) : Transcendental k x := by
  refine transcendental_iff_not_constant.2 fun ⟨a, e⟩ => hIntegral35.1 ?_
  have hbot : k⟮x⟯ = ⊥ :=
    IntermediateField.adjoin_simple_eq_bot_iff.2 (IntermediateField.mem_bot.2 ⟨a, e⟩)
  have hmem : (w : F) ∈ (⊥ : IntermediateField k F) := hbot ▸ w.2
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1 hmem
  exact hc ▸ isAlgebraic_algebraMap c

private theorem finiteDimensional_of_separating {x : F} (w : k⟮x⟯)
    (hIntegral35 : IsSeparatingElement k (w : F)) : FiniteDimensional k⟮x⟯ F :=
  finite_dimensional_over_parameter (transcendental_of_separating_sub w hIntegral35)

private theorem derivative_restrict_eq {x : F} (w : k⟮x⟯) (hwK : IsSeparatingElement k w)
    (hIntegral35 : IsSeparatingElement k (w : F)) (c : k⟮x⟯) : derivativeWrt k (w : F) c = derivativeWrt k w c := by
  have := functionField_adjoin_of_separating w hIntegral35
  have := hwK.2
  let E : Derivation k k⟮x⟯ F :=
    (derivativeWrt k (w : F)).compAlgebraMap k⟮x⟯ - (Algebra.linearMap k⟮x⟯ F).compDer (derivativeWrt k w)
  have hE : E w = 0 := by
    simp [E, derivative_self hIntegral35, derivative_self hwK]
  have h := congrArg (fun E : Derivation k k⟮x⟯ F => E c)
    (derivation_eq_zero_of_separating_zero E hE)
  simpa [E, sub_eq_zero] using h

private theorem basis_repr_derivative {x : F} (w : k⟮x⟯) (hwK : IsSeparatingElement k w)
    (hIntegral35 : IsSeparatingElement k (w : F)) {ι : Type} [Fintype ι] (b : Module.Basis ι k⟮x⟯ F) (v : F)
    (i : ι) : b.repr (derivativeWrt k (w : F) v) i = derivativeWrt k w (b.repr v i) +
      ∑ l, b.repr (derivativeWrt k (w : F) (b l)) i * b.repr v l := by
  have hMapSmul : ∀ (c : k⟮x⟯) (f : F), derivativeWrt k (w : F) (c • f) =
      c • derivativeWrt k (w : F) f + derivativeWrt k w c • f := fun c f => by
    simp only [Algebra.smul_def, Derivation.leibniz, IntermediateField.algebraMap_apply,
      derivative_restrict_eq w hwK hIntegral35, Algebra.algebraMap_self, RingHom.id_apply]
    ring
  conv_lhs => rw [← b.sum_repr v]
  simp only [map_sum, hMapSmul, map_add, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply,
    Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Module.Basis.repr_self,
    Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  · classical
    simp [Finsupp.single_apply]
  · exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private theorem leftMulMatrix_derivative {x : F} (w : k⟮x⟯) (hwK : IsSeparatingElement k w)
    (hIntegral35 : IsSeparatingElement k (w : F)) {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι k⟮x⟯ F) (a : F) :
    Algebra.leftMulMatrix b (derivativeWrt k (w : F) a) =
      (Algebra.leftMulMatrix b a).map (derivativeWrt k w) +
        (Matrix.of fun i j => b.repr (derivativeWrt k (w : F) (b j)) i) * Algebra.leftMulMatrix b a -
        Algebra.leftMulMatrix b a * Matrix.of fun i j => b.repr (derivativeWrt k (w : F) (b j)) i := by
  ext i j
  have h : derivativeWrt k (w : F) a * b j =
      derivativeWrt k (w : F) (a * b j) - a * derivativeWrt k (w : F) (b j) := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring
  rw [Algebra.leftMulMatrix_eq_repr_mul, h, map_sub, Finsupp.sub_apply, basis_repr_derivative w hwK hIntegral35 b,
    ← Algebra.leftMulMatrix_mulVec_repr b a (derivativeWrt k (w : F) (b j))]
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.map_apply, Matrix.mul_apply,
    Matrix.of_apply, Matrix.mulVec, dotProduct, Algebra.leftMulMatrix_eq_repr_mul]

theorem trace_derivative_comm {x : F} (w : k⟮x⟯) (hwK : IsSeparatingElement k w) (hIntegral35 : IsSeparatingElement k (w : F))
    (g : F) :
    Algebra.trace k⟮x⟯ F (derivativeWrt k (w : F) g) = derivativeWrt k w (Algebra.trace k⟮x⟯ F g) := by
  have := finiteDimensional_of_separating w hIntegral35
  let b := Module.finBasis k⟮x⟯ F
  rw [Algebra.trace_eq_matrix_trace b, Algebra.trace_eq_matrix_trace b,
    leftMulMatrix_derivative w hwK hIntegral35 b, Matrix.trace_sub, Matrix.trace_add,
    Matrix.trace_mul_comm _ (Algebra.leftMulMatrix b g), add_sub_cancel_right,
    trace_map_derivation]

theorem trace_logDerivative_eq_norm {x : F} (w : k⟮x⟯) (hwK : IsSeparatingElement k w) (hIntegral35 : IsSeparatingElement k (w : F))
    {f : F} (hf : f ≠ 0) :
    Algebra.trace k⟮x⟯ F (derivativeWrt k (w : F) f / f) =
      derivativeWrt k w (Algebra.norm k⟮x⟯ f) / Algebra.norm k⟮x⟯ f := by
  have := finiteDimensional_of_separating w hIntegral35
  let b := Module.finBasis k⟮x⟯ F
  set M := Algebra.leftMulMatrix b f with hM
  have hMDetNeZero : M.det ≠ 0 := by
    rw [hM, ← Algebra.norm_eq_matrix_det]
    exact Algebra.norm_ne_zero_iff.2 hf
  have hu : IsUnit M.det := isUnit_iff_ne_zero.2 hMDetNeZero
  have hinv : Algebra.leftMulMatrix b f⁻¹ = M⁻¹ :=
    (Matrix.inv_eq_right_inv (by rw [hM, ← map_mul, mul_inv_cancel₀ hf, map_one])).symm
  rw [div_eq_mul_inv, Algebra.trace_eq_matrix_trace b, map_mul, hinv,
    leftMulMatrix_derivative w hwK hIntegral35 b, Algebra.norm_eq_matrix_det b, derivation_det_eq_trace_adjugate, ← hM]
  rw [Matrix.sub_mul, Matrix.add_mul, Matrix.trace_sub, Matrix.trace_add, Matrix.mul_assoc _ M,
    Matrix.mul_nonsing_inv _ hu, Matrix.mul_one, Matrix.trace_mul_comm (M * _),
    ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul, add_sub_cancel_right,
    Matrix.inv_def, Ring.inverse_eq_inv', Matrix.mul_smul, Matrix.trace_smul,
    Matrix.trace_mul_comm, smul_eq_mul, div_eq_inv_mul]

end FunctionFields
