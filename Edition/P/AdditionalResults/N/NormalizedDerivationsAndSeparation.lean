/- Reading edition
Proves the chain rule for normalized derivations, characterizes separating elements by
nonzero derivative and shows that every uniformizer is separating.
-/

module
public import P.AdditionalResults.D.DifferentialDivisorAndSpaces

@[expose] public section

noncomputable section

open coordinateData.V IntermediateField
open scoped WithZero

namespace FunctionFields

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [hasGraphSizeBound k F]

theorem derivative_self {x : F} (hx : IsSeparatingElement k x) : derivativeWrt k x x = 1 := by
  have := hx.2
  have h : ∃ d : Derivation k F F, d x = 1 := exists_derivation_apply_eq_one2 hx.1
  unfold derivativeWrt
  split_ifs
  exact h.choose_spec


theorem derivation_eq_smul_derivative {x : F} (hx : IsSeparatingElement k x) (d : Derivation k F F) :
    d = d x • derivativeWrt k x :=
  sub_eq_zero.1 (derivation_eq_zero_of_parameter_zero hx.2 _ (by simp [derivative_self hx]))


theorem derivative_chain_rule2 {x t : F} (hx : IsSeparatingElement k x) (ht : IsSeparatingElement k t) (f : F) :
    derivativeWrt k x f = derivativeWrt k x t * derivativeWrt k t f := by
  simpa using
    congrArg (fun d : Derivation k F F => d f) (derivation_eq_smul_derivative ht (derivativeWrt k x))


omit [IsAlgClosed k] [hasGraphSizeBound k F] in
private theorem pow_mem_frobenius_range {p : ℕ} [ExpChar F p] (y : F) :
    y ^ p ∈ (frobenius F p).fieldRange :=
  ⟨y, rfl⟩

private theorem isSeparable_of_not_pth_power {p : ℕ} [hp : Fact p.Prime] [CharP k p] {t : F}
    (ht : Transcendental k t) (h : ∀ y : F, y ^ p ≠ t) : Algebra.IsSeparable k⟮t⟯ F := by
  open Polynomial in
  have := finite_dimensional_over_parameter ht
  have : ExpChar k p := .prime hp.out
  have : CharP F p := .of_ringHom_of_ne_zero (algebraMap k F) p hp.out.ne_zero
  have : ExpChar F p := .prime hp.out
  obtain ⟨s, -, _⟩ := exists_separating_function (k := k) (F := F)
  let E : Subfield F := (frobenius F p).fieldRange
  have mem : ∀ y : F, y ^ p ∈ E := pow_mem_frobenius_range
  have root : ∀ y : F, aeval y (X ^ p - C (⟨_, mem y⟩ : E)) = 0 := fun y => by
    rw [map_sub, map_pow, aeval_X, aeval_C]
    exact sub_self _
  have int : ∀ y : F, IsIntegral E y := fun y => ⟨_, monic_X_pow_sub_C _ hp.out.ne_zero, root y⟩
  have hAdjoinSEqTop : E⟮s⟯ = ⊤ := eq_top_iff.2 fun y _ => by
    have base : ∀ z : k⟮s⟯, (z : F) ∈ E⟮s⟯ := fun z =>
      (adjoin_simple_le_iff (K := E⟮s⟯.toSubfield.toIntermediateField (K := k) fun a => by
        obtain ⟨b, rfl⟩ := IsAlgClosed.exists_pow_nat_eq a hp.out.pos
        rw [map_pow]
        exact E⟮s⟯.algebraMap_mem ⟨_, mem _⟩)).2 (mem_adjoin_simple_self E s) z.2
    have hy : y ∈ adjoin k⟮s⟯ Set.univ := subset_adjoin _ _ trivial
    rw [adjoin_eq_adjoin_pow_expChar_of_isSeparable' k⟮s⟯ F Set.univ p] at hy
    refine (adjoin_le_iff (T := E⟮s⟯.toSubfield.toIntermediateField base)).2 ?_ hy
    rintro _ ⟨z, -, rfl⟩
    exact E⟮s⟯.algebraMap_mem ⟨_, mem _⟩
  have : FiniteDimensional E (⊤ : IntermediateField E F) :=
    hAdjoinSEqTop ▸ adjoin.finiteDimensional (int s)
  have hXPowSubIrreducible : Irreducible (X ^ p - C (⟨_, mem t⟩ : E)) :=
    X_pow_sub_C_irreducible_of_prime hp.out fun b e => by
      obtain ⟨y, hy⟩ := b.2
      refine h y ((frobenius F p).injective ?_)
      rw [← frobenius_def, hy]
      exact congrArg Subtype.val e
  have hMinpolyTDegree : (minpoly E t).natDegree = p := by
    rw [← minpoly.eq_of_irreducible_of_monic hXPowSubIrreducible (root t) (monic_X_pow_sub_C _ hp.out.ne_zero),
      natDegree_X_pow_sub_C]
  have hMinpolySDegreeLe : (minpoly E s).natDegree ≤ p := (natDegree_le_natDegree (minpoly.min E s
    (monic_X_pow_sub_C _ hp.out.ne_zero) (root s))).trans natDegree_X_pow_sub_C.le
  have hAdjoinTEqTop : E⟮t⟯ = ⊤ := eq_of_le_of_finrank_le le_top (by
    rwa [← hAdjoinSEqTop, adjoin.finrank (int s), adjoin.finrank (int t), hMinpolyTDegree])
  have gen : ∀ M : Subfield F, (∀ y, y ^ p ∈ M) → t ∈ M → ∀ y, y ∈ M := fun M hM htMem y =>
    (adjoin_simple_le_iff (K := M.toIntermediateField (K := E) fun ⟨_, z, e⟩ => e ▸ hM z)).2 htMem
      (hAdjoinTEqTop.ge trivial)
  let K := separableClosure k⟮t⟯ F
  have all : ∀ n, (∀ y : F, y ^ p ^ n ∈ K) → ∀ y, y ∈ K := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      refine fun hn => ih (gen (K.toSubfield.comap (iterateFrobenius F p n)) (fun y => ?_) ?_)
      · change (y ^ p) ^ p ^ n ∈ K
        rw [← pow_mul, ← pow_succ']
        exact hn y
      · exact pow_mem (K.algebraMap_mem (AdjoinSimple.gen k t)) _
  have : ExpChar K p := expChar_of_injective_ringHom ((algebraMap k⟮t⟯ K).comp
    (algebraMap k k⟮t⟯)).injective p
  refine (separableClosure.eq_top_iff _ _).1 (eq_top_iff.2 fun y _ =>
    all (IsPurelyInseparable.exponent K F) (fun z => ?_) y)
  obtain ⟨w, hw⟩ := IsPurelyInseparable.exponent_def' K p z
  exact hw ▸ w.2

theorem isSeparating_iff_derivative_ne_zero {x t : F} (hx : IsSeparatingElement k x) :
    IsSeparatingElement k t ↔ derivativeWrt k x t ≠ 0 := by
  refine ⟨fun ht e => ?_, fun h => ?_⟩
  · have := derivative_chain_rule2 hx ht x
    rw [derivative_self hx, e, zero_mul] at this
    exact one_ne_zero this
  have tr : Transcendental k t := transcendental_iff_not_constant.2 fun ⟨a, e⟩ => h (e ▸ (derivativeWrt k x).map_algebraMap a)
  refine ⟨tr, ?_⟩
  have := finite_dimensional_over_parameter tr
  obtain _ | ⟨p, hp, _⟩ := CharP.exists' k
  · infer_instance
  have : CharP F p := .of_ringHom_of_ne_zero (algebraMap k F) p hp.out.ne_zero
  refine isSeparable_of_not_pth_power tr fun y e => h ?_
  rw [← e, Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]


theorem uniformizer_isSeparating (P : Place2 k F) : IsSeparatingElement k P.u :=
  ⟨transcendental_of_order_one P P.uniformizer_spec.2.1, separable_of_order_eq_one P P.uniformizer_spec.2.1⟩


theorem exists_separating_element : ∃ x : F, IsSeparatingElement k x :=
  exists_separating_function

end FunctionFields
