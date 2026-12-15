/- Reading edition
Uses Kähler differentials to transport a derivation vanishing criterion defined by linear
combinations of logarithmic derivatives along an intermediate field embedding.
-/

module
public import P.Consequences.B.BoundedSpecialisationFrameData
public import P.Consequences.R.RestrictLogDerivativesToCoordinateFields

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.FramePeriodReduction
open MvPolynomial

variable (S : ProductCompatibility) {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]
  (K : IntermediateField S.E Ω)

private theorem coe_aeval_intermediate_field {ξ : Fin (S.r + 1) → Ω} (hXiMem8 : ∀ l, ξ l ∈ K) (p : MvPolynomial (Fin (S.r + 1)) S.k) :
    ((aeval (fun l => (⟨ξ l, hXiMem8 l⟩ : K)) p : K) : Ω) = aeval ξ p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, aeval_C]
    rfl
  | add p q hp hq => simp only [map_add, IntermediateField.coe_add, hp, hq]
  | mul_X p l hp => simp only [map_mul, aeval_X, IntermediateField.coe_mul, hp]

private theorem alg_hom_map_aeval_of_tower {M : Type} [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M]
    (g : K →ₐ[S.E] M) (x : Fin (S.r + 1) → K) (p : MvPolynomial (Fin (S.r + 1)) S.k) :
    g (aeval x p) = aeval (fun l => g (x l)) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, aeval_C, IsScalarTower.algebraMap_apply S.k S.E K, g.commutes,
      ← IsScalarTower.algebraMap_apply]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p l hp => simp only [map_mul, aeval_X, hp]

private theorem in_chart_map_of_tower {M : Type} [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M]
    (g : K →ₐ[S.E] M) {o : Fin (S.r + 1)} {x : Fin (S.r + 1) → K} (hx : S.ω.InChart2 o x) :
    S.ω.InChart2 o fun l => g (x l) :=
  ⟨hx.1, show g (x o) = 1 by rw [hx.2.1, map_one], fun i => by rw [← alg_hom_map_aeval_of_tower S K g x, hx.2.2 i, map_zero]⟩

private def weightedKaehlerForm {p : ℕ} (lam : Fin p → Fin S.ω.g → S.E) (o : Fin (S.r + 1)) (x : Fin (S.r + 1) → K) (i : Fin p) :
    KaehlerDifferential S.E K :=
  ∑ a, ∑ l, (algebraMap S.E K (lam i a) * aeval x (S.ω.c a o l)) • KaehlerDifferential.D S.E K (x l)

private theorem linear_map_weighted_kaehler_form {N : Type} [AddCommGroup N] [Module K N] (L : KaehlerDifferential S.E K →ₗ[K] N)
    {p : ℕ} (lam : Fin p → Fin S.ω.g → S.E) (o : Fin (S.r + 1)) (x : Fin (S.r + 1) → K) (i : Fin p) :
    L (weightedKaehlerForm S K lam o x i) = ∑ a, ∑ l, (algebraMap S.E K (lam i a) * aeval x (S.ω.c a o l)) •
      L (KaehlerDifferential.D S.E K (x l)) := by
  simp only [weightedKaehlerForm, map_sum, map_smul]

private theorem sum_log_deriv_eq_mapped_chart_sum {M : Type} [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M]
    (g : K →ₐ[S.E] M) {o : Fin (S.r + 1)} {x : Fin (S.r + 1) → K} (hx : S.ω.InChart2 o x) {Q : S.G.RationalPoint2 M}
    (hQ : Q.Has2 fun l => g (x l)) (D : Derivation S.E M M) {p : ℕ} (lam : Fin p → Fin S.ω.g → S.E) (i : Fin p) :
    ∑ a, lam i a • S.logDerivative D Q a =
      ∑ a, ∑ l, g (algebraMap S.E K (lam i a) * aeval x (S.ω.c a o l)) * D (g (x l)) := by
  simp only [DifferentialBasisReduction.FiltrationGeometry2.log_derivative_eq_chart_value S hQ (in_chart_map_of_tower S K g hx) D, importedLogForms.value2,
    Algebra.smul_def, Finset.mul_sum, map_mul, AlgHom.commutes, alg_hom_map_aeval_of_tower S K g, mul_assoc]

theorem deriv_vanish_of_log_relations_map (S : ProductCompatibility) {Ω Ω' : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] [Field Ω'] [Algebra S.k Ω'] [Algebra S.E Ω'] [IsScalarTower S.k S.E Ω']
    (K : IntermediateField S.E Ω) (f : K →ₐ[S.E] Ω') {P : S.G.RationalPoint2 Ω} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω}
    (hP : P.Has2 ξ) (ho : S.ω.InChart2 o ξ) (hXiMem8 : ∀ l, ξ l ∈ K) {p : ℕ}
    (lam : Fin p → Fin S.ω.g → S.E) (z : K)
    (hKill3 : ∀ D : Derivation S.E Ω Ω, (∀ i, ∑ a, lam i a • S.logDerivative D P a = 0) → D z = 0)
    {P' : S.G.RationalPoint2 Ω'} (hP' : P'.Has2 fun l => f ⟨ξ l, hXiMem8 l⟩) (D : Derivation S.E Ω' Ω')
    (hD : ∀ i, ∑ a, lam i a • S.logDerivative D P' a = 0) : D (f z) = 0 := by
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  set x : Fin (S.r + 1) → K := fun l => ⟨ξ l, hXiMem8 l⟩
  have hxc : S.ω.InChart2 o x :=
    ⟨ho.1, Subtype.ext ho.2.1, fun i => Subtype.ext ((coe_aeval_intermediate_field S K hXiMem8 (S.ρ i)).trans (ho.2.2 i))⟩
  have hmem : KaehlerDifferential.D S.E K z ∈ Submodule.span K (Set.range (weightedKaehlerForm S K lam o x)) := by
    by_contra hz
    obtain ⟨ℓ, hEllSpec4, hℓ⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hz inferInstance
    have hTripleFormZero : ∀ i, ℓ (weightedKaehlerForm S K lam o x i) = 0 := fun i => by
      have h := Submodule.mem_map_of_mem (f := ℓ) (Submodule.subset_span ⟨i, rfl⟩ :
        weightedKaehlerForm S K lam o x i ∈ Submodule.span K (Set.range (weightedKaehlerForm S K lam o x)))
      rwa [hℓ, Submodule.mem_bot] at h
    obtain ⟨derivCoeffs3, hCoeff2⟩ := FieldDerivations.exists_derivation_extension4 (E := S.E) (C := K) (K := Ω)
      ((Algebra.linearMap K Ω).compDer (ℓ.compDer (KaehlerDifferential.D S.E K)))
    have hWitness : ∀ y : K, derivCoeffs3 (y : Ω) = algebraMap K Ω (ℓ (KaehlerDifferential.D S.E K y)) := fun y => hCoeff2 y
    apply hEllSpec4
    apply (algebraMap K Ω).injective
    rw [map_zero, ← hWitness]
    refine hKill3 derivCoeffs3 fun i => ?_
    rw [sum_log_deriv_eq_mapped_chart_sum S K K.val hxc hP derivCoeffs3 lam i, ← map_zero (algebraMap K Ω), ← hTripleFormZero i, linear_map_weighted_kaehler_form]
    simp only [map_sum, map_mul, smul_eq_mul]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ => by rw [← hWitness]; rfl
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hmem
  let _ : Algebra K Ω' := f.toRingHom.toAlgebra
  have : IsScalarTower S.E K Ω' := IsScalarTower.of_algebraMap_eq fun e => (f.commutes e).symm
  have hL : ∀ y : K, (D.compAlgebraMap K).liftKaehlerDifferential (KaehlerDifferential.D S.E K y) = D (f y) :=
    fun y => (D.compAlgebraMap K).liftKaehlerDifferential_comp_D y
  rw [← hL, ← hc, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_smul, linear_map_weighted_kaehler_form]
  have h := sum_log_deriv_eq_mapped_chart_sum S K f hxc hP' D lam i
  rw [hD i] at h
  simp only [hL]
  exact (congrArg (c i • ·) h.symm).trans (smul_zero _)

end ArithmeticResults.LogCotangent2.FramePeriodReduction
