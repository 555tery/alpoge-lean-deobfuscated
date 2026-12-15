/- Reading edition
Constructs derivations dual to a transcendence basis and extends their analytic
differentiation formula through simple algebraic roots to compare top differential forms
using a Jacobian determinant.
-/

module
public import P.AbelianHeights.T.ThetaFunctionFieldRealization
public import P.AbelianHeights.D.DifferentialsOfSeparatingBases
public import P.AbelianHeights.D.DifferentialsOfIndependentGenerators
public import P.AbelianHeights.D.DifferentialBasesUnderSeparableExtension

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial MeasureTheory Filter Topology ThetaFunctionField

private theorem alternating_map_matrix_sum_eq_det_smul {R M N : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] {n : ℕ} (f : M [⋀^Fin n]→ₗ[R] N)
    (A : Matrix (Fin n) (Fin n) R) (w : Fin n → M) :
    f (fun j => ∑ k, A j k • w k) = A.det • f w := by
  classical
  have h1 : f (fun j => ∑ k, A j k • w k) =
      ∑ p : Fin n → Fin n, (∏ j, A j (p j)) • f (fun j => w (p j)) := by
    have := (f : MultilinearMap R (fun _ : Fin n => M) N).map_sum (fun j k => A j k • w k)
    rw [AlternatingMap.coe_multilinearMap] at this
    rw [this]
    refine Finset.sum_congr rfl fun p _ => ?_
    exact (f : MultilinearMap R (fun _ : Fin n => M) N).map_smul_univ (fun j => A j (p j))
      (fun j => w (p j))
  have h2 : ∑ p : Fin n → Fin n, (∏ j, A j (p j)) • f (fun j => w (p j)) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin n → Fin n => Function.Bijective p),
        (∏ j, A j (p j)) • f (fun j => w (p j)) := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun p _ hp => ?_).symm
    have hnb : ¬ Function.Injective p := fun hi =>
      hp (Finset.mem_filter.2 ⟨Finset.mem_univ _, Finite.injective_iff_bijective.1 hi⟩)
    rw [f.map_eq_zero_of_not_injective (fun j => w (p j))
      (fun hi => hnb (Function.Injective.of_comp (f := w) hi)), smul_zero]
  have h3 : ∑ p ∈ Finset.univ.filter (fun p : Fin n → Fin n => Function.Bijective p),
        (∏ j, A j (p j)) • f (fun j => w (p j)) =
      ∑ σ : Equiv.Perm (Fin n), (∏ j, A j (σ j)) • f (fun j => w (σ j)) :=
    Finset.sum_bij (fun p h => Equiv.ofBijective p (Finset.mem_filter.1 h).2)
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => by injection h)
      (fun b _ => ⟨b, Finset.mem_filter.2 ⟨Finset.mem_univ _, b.bijective⟩,
        Equiv.coe_fn_injective rfl⟩) fun _ _ => rfl
  rw [h1, h2, h3, ← Matrix.det_transpose, Matrix.det_apply', Finset.sum_smul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hp : f (fun j => w (σ j)) = Equiv.Perm.sign σ • f w := f.map_perm w σ
  rw [hp]
  simp only [Matrix.transpose_apply, Units.smul_def]
  rw [← Int.cast_smul_eq_zsmul R, smul_smul, mul_comm]

private theorem transcendence_basis_differentials {L K : Type} [Field L] [Field K] [Algebra L K]
    [CharZero L] {g : ℕ} (x : Fin g → K) (hx : IsTranscendenceBasis L x) :
    LinearIndependent K (fun j => KaehlerDifferential.D L K (x j)) ∧
      Submodule.span K (Set.range fun j => KaehlerDifferential.D L K (x j)) = ⊤ := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap L K).injective
  have := hx.isAlgebraic_field
  have : Algebra.IsSeparable (IntermediateField.adjoin L (Set.range x)) K :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  exact deriv_basis_of_separating_basis deriv_independent_and_spanning deriv_basis_of_separable_extension L K g x
    ⟨hx, inferInstance⟩

private theorem exists_dual_derivations_of_basis2 {L K : Type} [Field L] [Field K] [Algebra L K] [CharZero L]
    {g : ℕ} (x : Fin g → K) (hx : IsTranscendenceBasis L x) :
    ∃ δ : Fin g → Derivation L K K, (∀ k l, δ k (x l) = if l = k then 1 else 0) ∧
      ∀ a, KaehlerDifferential.D L K a = ∑ k, δ k a • KaehlerDifferential.D L K (x k) := by
  classical
  obtain ⟨hli, hSpanEqTop⟩ := transcendence_basis_differentials x hx
  let b := Module.Basis.mk hli hSpanEqTop.ge
  have hb : ∀ k, b k = KaehlerDifferential.D L K (x k) := fun k => by
    simp [b, Module.Basis.mk_apply]
  refine ⟨fun k => (b.coord k).compDer (KaehlerDifferential.D L K), fun k l => ?_, fun a => ?_⟩
  · change b.coord k (KaehlerDifferential.D L K (x l)) = _
    rw [← hb, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  · change _ = ∑ k, b.coord k (KaehlerDifferential.D L K a) • _
    conv_lhs => rw [← b.sum_repr (KaehlerDifferential.D L K a)]
    simp only [Module.Basis.coord_apply, hb]

private theorem wedge_differentials_eq_det_smul_form {L K : Type} [Field L] [Field K] [Algebra L K] {g : ℕ}
    (m : ImportedTopFormModel L K g) (δ : Fin g → Derivation L K K)
    (hδ : ∀ a, KaehlerDifferential.D L K a =
      ∑ k, δ k a • KaehlerDifferential.D L K (m.coord k : K)) (r : Fin g → K) :
    exteriorPower.ιMulti K g (fun j => KaehlerDifferential.D L K (r j)) =
      ((Matrix.of fun j k => δ k (r j)).det / (m.coeff : K)) • m.formIn2 L K := by
  have hc : (m.coeff : K) ≠ 0 := fun h => m.coeff_ne_zero (Subtype.ext h)
  have hDifferentialEq : (fun j => KaehlerDifferential.D L K (r j)) = fun j =>
      ∑ k, (Matrix.of fun j k => δ k (r j)) j k • KaehlerDifferential.D L K (m.coord k : K) := by
    funext j
    rw [hδ (r j)]
    simp only [Matrix.of_apply]
  rw [hDifferentialEq, alternating_map_matrix_sum_eq_det_smul, ImportedTopFormModel.formIn2, smul_smul, Algebra.algebraMap_self,
    RingHom.id_apply, div_mul_cancel₀ _ hc]
  simp only [RingHom.id_apply]

section Analytic

variable {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {L : Type} [Field L] {i : L →+* ℂ}
  {F : Type} [Field F] [Algebra L F] {ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F}
  {hM : 0 < M}

private def DerivationMatchesFDeriv (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (δ : Fin g → Derivation L (thetaFunctionField hM ρ) (thetaFunctionField hM ρ))
    (x : Fin g → thetaFunctionField hM ρ) (a : thetaFunctionField hM ρ) : Prop :=
  ∀ᶠ z in conullOpenFilter g, HasFDerivAt (realizeSubfieldElement i τ a)
    (∑ k, realizeSubfieldElement i τ (δ k a) z • fderiv ℂ (realizeSubfieldElement i τ (x k)) z) z

private theorem deriv_formula_basis_coord (hS : AnalyticThetaCone i τ ρ)
    {δ : Fin g → Derivation L (thetaFunctionField hM ρ) (thetaFunctionField hM ρ)}
    {x : Fin g → thetaFunctionField hM ρ}
    (hDual9 : ∀ k l, δ k (x l) = if l = k then 1 else 0) (l : Fin g) : DerivationMatchesFDeriv i τ δ x (x l) := by
  filter_upwards [eventually_realize_algebraMap (hM := hM) hS (1 : L),
    eventually_realize_algebraMap (hM := hM) hS (0 : L), eventually_differentiableAt_realize hS (x l)]
    with z hOne8 hZero hd
  simp only [map_one, map_zero] at hOne8 hZero
  have hValLe7 : ∀ k, realizeSubfieldElement i τ (δ k (x l)) z • fderiv ℂ (realizeSubfieldElement i τ (x k)) z =
      if l = k then fderiv ℂ (realizeSubfieldElement i τ (x k)) z else 0 := by
    intro k
    rw [hDual9 k l]
    split_ifs <;> simp [hOne8, hZero]
  simp_rw [hValLe7]
  simpa using hd.hasFDerivAt

private theorem deriv_formula_algebraMap (hS : AnalyticThetaCone i τ ρ)
    {δ : Fin g → Derivation L (thetaFunctionField hM ρ) (thetaFunctionField hM ρ)}
    {x : Fin g → thetaFunctionField hM ρ} (l : L) :
    DerivationMatchesFDeriv i τ δ x (algebraMap L (thetaFunctionField hM ρ) l) := by
  filter_upwards [eventually_realize_algebraMap (hM := hM) hS (0 : L),
    eventually_eventually_nhds_conullOpen (eventually_realize_algebraMap (hM := hM) hS l)] with z hZero hn
  simp only [map_zero] at hZero
  simp only [Derivation.map_algebraMap, hZero, zero_smul, Finset.sum_const_zero]
  exact (hasFDerivAt_const (i l) z).congr_of_eventuallyEq hn

private theorem deriv_formula_add (hS : AnalyticThetaCone i τ ρ)
    {δ : Fin g → Derivation L (thetaFunctionField hM ρ) (thetaFunctionField hM ρ)}
    {x : Fin g → thetaFunctionField hM ρ} {a b : thetaFunctionField hM ρ}
    (ha : DerivationMatchesFDeriv i τ δ x a) (hb : DerivationMatchesFDeriv i τ δ x b) : DerivationMatchesFDeriv i τ δ x (a + b) := by
  filter_upwards [ha, hb, eventually_eventually_nhds_conullOpen (eventually_realize_add hS a b),
    Filter.eventually_all.2 fun k => eventually_realize_add hS (δ k a) (δ k b)] with z hza hzb hn hk
  have h := (hza.add hzb).congr_of_eventuallyEq hn
  convert h using 1
  simp only [map_add, hk, add_smul, Finset.sum_add_distrib]

private theorem deriv_formula_mul (hS : AnalyticThetaCone i τ ρ)
    {δ : Fin g → Derivation L (thetaFunctionField hM ρ) (thetaFunctionField hM ρ)}
    {x : Fin g → thetaFunctionField hM ρ} {a b : thetaFunctionField hM ρ}
    (ha : DerivationMatchesFDeriv i τ δ x a) (hb : DerivationMatchesFDeriv i τ δ x b) : DerivationMatchesFDeriv i τ δ x (a * b) := by
  have hk : ∀ᶠ z in conullOpenFilter g, ∀ k, realizeSubfieldElement i τ (δ k (a * b)) z =
      realizeSubfieldElement i τ a z * realizeSubfieldElement i τ (δ k b) z + realizeSubfieldElement i τ b z * realizeSubfieldElement i τ (δ k a) z := by
    refine Filter.eventually_all.2 fun k => ?_
    filter_upwards [eventually_realize_add hS (a * δ k b) (b * δ k a), eventually_realize_mul hS a (δ k b),
      eventually_realize_mul hS b (δ k a)] with z h1 h2 h3
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, h1, h2, h3]
  filter_upwards [ha, hb, eventually_eventually_nhds_conullOpen (eventually_realize_mul hS a b), hk] with z hza hzb hn hk
  have h := (hza.mul hzb).congr_of_eventuallyEq hn
  convert h using 1
  simp only [hk, add_smul, Finset.sum_add_distrib, Finset.smul_sum, smul_smul]

private theorem deriv_formula_inv (hS : AnalyticThetaCone i τ ρ)
    {δ : Fin g → Derivation L (thetaFunctionField hM ρ) (thetaFunctionField hM ρ)}
    {x : Fin g → thetaFunctionField hM ρ} {a : thetaFunctionField hM ρ}
    (ha : DerivationMatchesFDeriv i τ δ x a) : DerivationMatchesFDeriv i τ δ x a⁻¹ := by
  by_cases ha0 : a = 0
  · subst ha0
    have h := deriv_formula_algebraMap (δ := δ) (x := x) hS (0 : L)
    rw [map_zero] at h
    rwa [inv_zero]
  have hk : ∀ᶠ z in conullOpenFilter g, ∀ k, realizeSubfieldElement i τ (δ k a⁻¹) z =
      -((realizeSubfieldElement i τ a z)⁻¹ ^ 2 * realizeSubfieldElement i τ (δ k a) z) := by
    refine Filter.eventually_all.2 fun k => ?_
    filter_upwards [eventually_realize_neg hS (a⁻¹ ^ 2 * δ k a), eventually_realize_mul hS (a⁻¹ ^ 2) (δ k a),
      eventually_realize_pow hS a⁻¹ 2, eventually_realize_inv hS a] with z h1 h2 h3 h4
    rw [Derivation.leibniz_inv, smul_eq_mul, neg_mul, h1, h2, h3, h4]
  filter_upwards [ha, eventually_realize_ne_zero hS ha0, eventually_eventually_nhds_conullOpen (eventually_realize_inv hS a), hk]
    with z hza hNonzero hn hk
  have h := ((hasFDerivAt_inv hNonzero).comp z hza).congr_of_eventuallyEq hn
  convert h using 1
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul, hk, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private theorem deriv_formula_of_simple_root (hS : AnalyticThetaCone i τ ρ)
    {δ : Fin g → Derivation L (thetaFunctionField hM ρ) (thetaFunctionField hM ρ)}
    {x : Fin g → thetaFunctionField hM ρ} {a : thetaFunctionField hM ρ}
    (q : Polynomial (thetaFunctionField hM ρ)) (hq : ∀ n, DerivationMatchesFDeriv i τ δ x (q.coeff n))
    (h0 : q.eval a = 0) (h1 : q.derivative.eval a ≠ 0) : DerivationMatchesFDeriv i τ δ x a := by
  classical
  set s := Finset.range (q.natDegree + 1) with hs
  have hEvalSum : q.eval a = ∑ n ∈ s, q.coeff n * a ^ n := Polynomial.eval_eq_sum_range a
  have hDerivativeEvalSum : q.derivative.eval a =
      ∑ n ∈ s, q.coeff n * (n : thetaFunctionField hM ρ) * a ^ (n - 1) := by
    rw [Polynomial.derivative_eval, Polynomial.sum_over_range]
    intro n
    simp
  set D := ∑ n ∈ s, q.coeff n * (n : thetaFunctionField hM ρ) * a ^ (n - 1) with hDDef
  have hD : D ≠ 0 := by rwa [hDerivativeEvalSum] at h1
  set u : Fin g → thetaFunctionField hM ρ := fun k => ∑ n ∈ s, a ^ n * δ k (q.coeff n)
    with huEq
  have hDeltaEq2 : ∀ k, δ k a = -u k * D⁻¹ := by
    intro k
    have h := congrArg (δ k) h0
    rw [hEvalSum, map_sum, map_zero] at h
    have hValLe7 : ∀ n ∈ s, δ k (q.coeff n * a ^ n) = a ^ n * δ k (q.coeff n) +
        q.coeff n * (n : thetaFunctionField hM ρ) * a ^ (n - 1) * δ k a := by
      intro n _
      rw [Derivation.leibniz, Derivation.leibniz_pow]
      simp only [smul_eq_mul, nsmul_eq_mul]
      ring
    rw [Finset.sum_congr rfl hValLe7, Finset.sum_add_distrib, ← Finset.sum_mul] at h
    rw [← div_eq_mul_inv, eq_div_iff hD]
    simp only [huEq]
    linear_combination h
  have e1 : ∀ᶠ w in conullOpenFilter g,
      (∑ n ∈ s, realizeSubfieldElement i τ (q.coeff n) w * realizeSubfieldElement i τ a w ^ n) = 0 := by
    filter_upwards [eventually_realize_algebraMap (hM := hM) hS 0, eventually_realize_sum hS s (fun n => q.coeff n * a ^ n),
      (eventually_all_finset s).2 fun n _ => eventually_realize_mul hS (q.coeff n) (a ^ n),
      (eventually_all_finset s).2 fun n _ => eventually_realize_pow hS a n] with w hw0 hWeightedSum hSummandEq hPowNonneg11
    simp only [map_zero] at hw0
    rw [← h0, hEvalSum, hWeightedSum] at hw0
    rw [← hw0]
    exact Finset.sum_congr rfl fun n hn => by rw [hSummandEq n hn, hPowNonneg11 n hn]
  have hEvalAux := eventually_eventually_nhds_conullOpen e1
  have hDEventuallySum : ∀ᶠ w in conullOpenFilter g, realizeSubfieldElement i τ D w =
      ∑ n ∈ s, realizeSubfieldElement i τ (q.coeff n) w * (n : ℂ) * realizeSubfieldElement i τ a w ^ (n - 1) := by
    filter_upwards [eventually_realize_sum hS s (fun n => q.coeff n * (n : thetaFunctionField hM ρ) * a ^ (n - 1)),
      (eventually_all_finset s).2 fun n _ => eventually_realize_mul hS (q.coeff n * (n : thetaFunctionField hM ρ)) (a ^ (n - 1)),
      (eventually_all_finset s).2 fun n _ => eventually_realize_mul hS (q.coeff n) (n : thetaFunctionField hM ρ),
      (eventually_all_finset s).2 fun n _ => eventually_realize_algebraMap (hM := hM) hS (n : L),
      (eventually_all_finset s).2 fun n _ => eventually_realize_pow hS a (n - 1)] with w hsum hm1 hCoeff15 hc hp
    rw [hDDef, hsum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn' := hc n hn
    rw [map_natCast, map_natCast] at hn'
    rw [hm1 n hn, hCoeff15 n hn, hn', hp n hn]
  have huEventuallyEq : ∀ᶠ w in conullOpenFilter g, ∀ k, realizeSubfieldElement i τ (u k) w =
      ∑ n ∈ s, realizeSubfieldElement i τ a w ^ n * realizeSubfieldElement i τ (δ k (q.coeff n)) w := by
    refine eventually_all.2 fun k => ?_
    filter_upwards [eventually_realize_sum hS s (fun n => a ^ n * δ k (q.coeff n)),
      (eventually_all_finset s).2 fun n _ => eventually_realize_mul hS (a ^ n) (δ k (q.coeff n)),
      (eventually_all_finset s).2 fun n _ => eventually_realize_pow hS a n] with w hsum hm hp
    rw [huEq]
    simp only
    rw [hsum]
    exact Finset.sum_congr rfl fun n hn => by rw [hm n hn, hp n hn]
  have hDeltaEventuallyEq : ∀ᶠ w in conullOpenFilter g, ∀ k,
      realizeSubfieldElement i τ (δ k a) w = -realizeSubfieldElement i τ (u k) w * (realizeSubfieldElement i τ D w)⁻¹ := by
    refine eventually_all.2 fun k => ?_
    filter_upwards [eventually_realize_mul hS (-u k) D⁻¹, eventually_realize_neg hS (u k), eventually_realize_inv hS D]
      with w hm hn hi
    rw [hDeltaEq2 k, hm, hn, hi]
  filter_upwards [hEvalAux, hDEventuallySum, huEventuallyEq, hDeltaEventuallyEq, eventually_realize_ne_zero hS hD, eventually_differentiableAt_realize hS a,
    (eventually_all_finset s).2 fun n _ => hq n] with z hZero hEval31 hzu hZLtDelta hDerivEq15 hDiff19 hzEq2
  set dX : Fin g → (Fin g → ℂ) →L[ℂ] ℂ := fun k => fderiv ℂ (realizeSubfieldElement i τ (x k)) z with hFieldAux
  set da := fderiv ℂ (realizeSubfieldElement i τ a) z with hda
  have hderiv : HasFDerivAt (fun w => ∑ n ∈ s, realizeSubfieldElement i τ (q.coeff n) w * realizeSubfieldElement i τ a w ^ n)
      (∑ n ∈ s, (realizeSubfieldElement i τ (q.coeff n) z • ((n • realizeSubfieldElement i τ a z ^ (n - 1)) • da) +
        realizeSubfieldElement i τ a z ^ n • ∑ k, realizeSubfieldElement i τ (δ k (q.coeff n)) z • dX k)) z := by
    refine HasFDerivAt.fun_sum fun n hn => ?_
    exact (hzEq2 n hn).mul (hDiff19.hasFDerivAt.pow n)
  have hDeriv : HasFDerivAt (fun w => ∑ n ∈ s, realizeSubfieldElement i τ (q.coeff n) w * realizeSubfieldElement i τ a w ^ n)
      (0 : (Fin g → ℂ) →L[ℂ] ℂ) z :=
    (hasFDerivAt_const (0 : ℂ) z).congr_of_eventuallyEq hZero
  have hf' := hderiv.unique hDeriv
  have hgoal : (∑ k, realizeSubfieldElement i τ (δ k a) z • dX k) = da := by
    ext v
    have hEvalAtV := congrArg (fun f : (Fin g → ℂ) →L[ℂ] ℂ => f v) hf'
    simp only [FunLike.coe_sum, FunLike.coe_add,
      FunLike.coe_smul, FunLike.coe_zero, Finset.sum_apply,
      Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, nsmul_eq_mul] at hEvalAtV
    simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, hZLtDelta, hzu, hEval31]
    rw [hEval31] at hDerivEq15
    set D' := ∑ n ∈ s, realizeSubfieldElement i τ (q.coeff n) z * (n : ℂ) * realizeSubfieldElement i τ a z ^ (n - 1)
    have hW : (∑ k, -(∑ n ∈ s, realizeSubfieldElement i τ a z ^ n * realizeSubfieldElement i τ (δ k (q.coeff n)) z) * D'⁻¹ *
        dX k v) = -(∑ n ∈ s, realizeSubfieldElement i τ a z ^ n *
          ∑ k, realizeSubfieldElement i τ (δ k (q.coeff n)) z * dX k v) * D'⁻¹ := by
      simp only [Finset.mul_sum, Finset.sum_mul, neg_mul, Finset.sum_neg_distrib]
      rw [Finset.sum_comm]
      refine congrArg _ (Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun k _ => ?_)
      ring
    have hV : D' * da v + ∑ n ∈ s, realizeSubfieldElement i τ a z ^ n *
        ∑ k, realizeSubfieldElement i τ (δ k (q.coeff n)) z * dX k v = 0 := by
      rw [← hEvalAtV, Finset.sum_add_distrib, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun n _ => ?_
      ring
    rw [hW]
    field_simp
    linear_combination -hV
  rw [hgoal]
  exact hDiff19.hasFDerivAt

private theorem deriv_formula_of_transcendence_basis [CharZero L] (hS : AnalyticThetaCone i τ ρ)
    {δ : Fin g → Derivation L (thetaFunctionField hM ρ) (thetaFunctionField hM ρ)}
    {x : Fin g → thetaFunctionField hM ρ}
    (hDual9 : ∀ k l, δ k (x l) = if l = k then 1 else 0) (hx : IsTranscendenceBasis L x)
    (a : thetaFunctionField hM ρ) : DerivationMatchesFDeriv i τ δ x a := by
  set E := IntermediateField.adjoin L (Set.range x)
  have hE : ∀ e ∈ E, DerivationMatchesFDeriv i τ δ x e := by
    intro e he
    induction he using IntermediateField.adjoin_induction with
    | mem y hy =>
      obtain ⟨l, rfl⟩ := hy
      exact deriv_formula_basis_coord hS hDual9 l
    | algebraMap l => exact deriv_formula_algebraMap hS l
    | add y z _ _ hy hz => exact deriv_formula_add hS hy hz
    | inv y _ hy => exact deriv_formula_inv hS hy
    | mul y z _ _ hy hz => exact deriv_formula_mul hS hy hz
  have : Algebra.IsAlgebraic E (thetaFunctionField hM ρ) := hx.isAlgebraic_field
  have : CharZero (thetaFunctionField hM ρ) :=
    charZero_of_injective_algebraMap (algebraMap L (thetaFunctionField hM ρ)).injective
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap L E).injective
  have : Algebra.IsSeparable E (thetaFunctionField hM ρ) :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  have hsep : (minpoly E a).Separable := Algebra.IsSeparable.isSeparable E a
  refine deriv_formula_of_simple_root hS ((minpoly E a).map (algebraMap E _)) (fun n => ?_) ?_ ?_
  · rw [Polynomial.coeff_map]
    exact hE _ (minpoly E a |>.coeff n).2
  · rw [Polynomial.eval_map, ← Polynomial.aeval_def]
    exact minpoly.aeval E a
  · rw [Polynomial.derivative_map, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact hsep.aeval_derivative_ne_zero (minpoly.aeval E a)

end Analytic

theorem theta_top_form_comparison : wedgeJacobian_of_analytic := by
  intro hAn hAnalyticAux g M hM τ hτ L _ i F _ _ ρ hρ m r
  have hS : AnalyticThetaCone i τ ρ := ⟨hρ, fun c => differentiableOn_univ.1 (hAn g M τ hτ c).differentiableOn,
    fun Q hQ => hAnalyticAux g M τ hτ L i Q hQ⟩
  have : CharZero L := RingHom.charZero i
  obtain ⟨δ, hDual9, hδ⟩ := exists_dual_derivations_of_basis2 (fun j => (m.coord j : thetaFunctionField hM ρ))
    m.isTranscendenceBasis
  set A : Matrix (Fin g) (Fin g) (thetaFunctionField hM ρ) := Matrix.of fun j k => δ k (r j) with hA
  have hc : (m.coeff : thetaFunctionField hM ρ) ≠ 0 := fun h => m.coeff_ne_zero (Subtype.ext h)
  refine ⟨A.det / (m.coeff : thetaFunctionField hM ρ), wedge_differentials_eq_det_smul_form m δ hδ r, ?_⟩
  apply ae_of_eventually_conullOpen
  have hT : ∀ᶠ z in conullOpenFilter g, ∀ j, HasFDerivAt (realizeSubfieldElement i τ (r j))
      (∑ k, realizeSubfieldElement i τ (δ k (r j)) z •
        fderiv ℂ (realizeSubfieldElement i τ (m.coord k : thetaFunctionField hM ρ)) z) z :=
    eventually_all.2 fun j => deriv_formula_of_transcendence_basis hS hDual9 m.isTranscendenceBasis (r j)
  filter_upwards [hT, eventually_realize_det hS A,
    eventually_realize_mul hS (A.det / (m.coeff : thetaFunctionField hM ρ)) (m.coeff : _)]
    with z hz hDetOne5 hmul
  rw [div_mul_cancel₀ _ hc] at hmul
  have hJacobianEq : (Matrix.of fun j k : Fin g => fderiv ℂ (realizeSubfieldElement i τ (r j)) z (Pi.single k 1)) =
      (Matrix.of fun j k => realizeSubfieldElement i τ (A j k) z) *
        (Matrix.of fun j k : Fin g =>
          fderiv ℂ (realizeSubfieldElement i τ (m.coord j : thetaFunctionField hM ρ)) z (Pi.single k 1)) := by
    ext j k
    simp only [Matrix.of_apply]
    rw [(hz j).fderiv]
    simp [Matrix.mul_apply, hA]
  change realizeSubfieldElement i τ (A.det / (m.coeff : thetaFunctionField hM ρ)) z *
      (realizeSubfieldElement i τ (m.coeff : thetaFunctionField hM ρ) z *
        (Matrix.of fun j k : Fin g =>
          fderiv ℂ (realizeSubfieldElement i τ (m.coord j : thetaFunctionField hM ρ)) z (Pi.single k 1)).det) =
      (Matrix.of fun j k : Fin g => fderiv ℂ (realizeSubfieldElement i τ (r j)) z (Pi.single k 1)).det
  rw [hJacobianEq, Matrix.det_mul, ← mul_assoc, ← hmul, hDetOne5]

end ArithmeticCore.AbelianHeights2
