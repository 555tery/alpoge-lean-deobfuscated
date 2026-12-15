/- Reading edition
Identifies the fraction field of the parameter polynomial ring with the generated field,
and characterizes radical membership in an order through a trace and partial derivative
criterion.
-/

module
public import P.Arithmetic.R.RelativeTraceOverParameterField

@[expose] public section

noncomputable section
namespace ArithmeticCore.Specialization12.Order
open MvPolynomial ArithmeticCore.V.Vojta

section AdjoinedField
variable (E : IndependentParameterField)

def toGen2 : (MvPolynomial E.τ ℚ) →ₐ[ℚ] gen E.y :=
  aeval fun i => ⟨E.y i, IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self i)⟩

theorem coe_toGen_eq_aeval (a : (MvPolynomial E.τ ℚ)) : (toGen2 E a : E.K) = aeval E.y a := by
  change (gen E.y).val (toGen2 E a) = _
  rw [← AlgHom.comp_apply]
  congr 1
  ext i
  simp [toGen2]

theorem toGen_injective : Function.Injective (toGen2 E) := fun a b h =>
  algebraicIndependent_iff_injective_aeval.mp E.indep (by rw [← coe_toGen_eq_aeval, ← coe_toGen_eq_aeval, h])

def fractionLift2 : FractionRing (MvPolynomial E.τ ℚ) →+* gen E.y :=
  IsFractionRing.lift (g := (toGen2 E).toRingHom) (toGen_injective E)

theorem fractionLift_algebraMap (a : (MvPolynomial E.τ ℚ)) :
    fractionLift2 E (algebraMap _ (FractionRing (MvPolynomial E.τ ℚ)) a) = toGen2 E a :=
  IsFractionRing.lift_algebraMap _ _

theorem fractionLift_surjective : Function.Surjective (fractionLift2 E) := by
  intro f
  let S : Subfield E.K := ((gen E.y).val.toRingHom.comp (fractionLift2 E)).fieldRange
  let M : IntermediateField ℚ E.K := S.toIntermediateField fun q => by
    rw [eq_ratCast]; exact SubfieldClass.ratCast_mem S q
  have hle : gen E.y ≤ M := IntermediateField.adjoin_le_iff.mpr (by
    rintro _ ⟨i, rfl⟩
    refine ⟨algebraMap (MvPolynomial E.τ ℚ) (FractionRing (MvPolynomial E.τ ℚ)) (X i), ?_⟩
    simp [fractionLift_algebraMap, coe_toGen_eq_aeval])
  obtain ⟨a, ha⟩ := RingHom.mem_fieldRange.mp (hle f.2)
  exact ⟨a, Subtype.ext ha⟩

def fractionEquiv : FractionRing (MvPolynomial E.τ ℚ) ≃+* gen E.y :=
  RingEquiv.ofBijective (fractionLift2 E) ⟨(fractionLift2 E).injective, fractionLift_surjective E⟩

theorem fractionEquiv_apply (q : FractionRing (MvPolynomial E.τ ℚ)) : fractionEquiv E q = fractionLift2 E q := rfl

theorem mem_radical_iff_trace_criterion (hTR : RadicalTraceCriterion) {θ : E.K} (hθ : IsIntegral (gen E.y) θ) {g : ℕ}
    {z : Fin g → E.K} {O : Subring E.K} (hO : (O : Set E.K) = Submodule.span (rationalAdjoin E.y) (Set.range z))
    (hAdjoinMem10 : ∀ l, z l ∈ (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K))) {D : MvPolynomial E.τ ℤ} (hD0 : D ≠ 0)
    (hint : ∀ x ∈ (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)), IsIntegral (rationalAdjoin E.y) x → aeval E.y D * x ∈ O) {x : E.K} (hx : x ∈ O) :
    (∃ n : ℕ, ∃ u ∈ O, x ^ n = aeval E.y D * u) ↔
      ∀ w ∈ O, ∀ i, ∃ c ∈ rationalAdjoin E.y, relTrace E θ (x * w) * aeval E.y (pderiv i D) = aeval E.y D * c := by
  classical
  have hValIff : ∀ v ∈ O, v ∈ (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)) := fun v hWitness => by
    obtain ⟨a, ha, rfl⟩ := (mem_order_iff_sum hO).mp hWitness
    exact sum_mem fun k _ => mul_mem
      (IntermediateField.algebraMap_mem _ (⟨a k, mem_gen_of_mem_rationalAdjoin (ha k)⟩ : gen E.y)) (hAdjoinMem10 k)
  let iA : Algebra (MvPolynomial E.τ ℚ) (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)) := ((algebraMap (gen E.y) (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K))).comp (toGen2 E).toRingHom).toAlgebra
  let hInt3 : Algebra (FractionRing (MvPolynomial E.τ ℚ)) (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)) := ((algebraMap (gen E.y) (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K))).comp (fractionEquiv E).toRingHom).toAlgebra
  have : IsScalarTower (MvPolynomial E.τ ℚ) (FractionRing (MvPolynomial E.τ ℚ)) (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)) := IsScalarTower.of_algebraMap_eq fun a => by
    change algebraMap (gen E.y) (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)) (toGen2 E a) = algebraMap (gen E.y) (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)) (fractionLift2 E (algebraMap _ _ a))
    rw [fractionLift_algebraMap]
  have : FiniteDimensional (FractionRing (MvPolynomial E.τ ℚ)) (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)) := by
    have b := (IntermediateField.adjoin.powerBasis hθ).basis.mapCoeffs (fractionEquiv E).symm (fun c v => by
      change algebraMap (gen E.y) (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)) (fractionEquiv E ((fractionEquiv E).symm c)) * v = c • v
      rw [RingEquiv.apply_symm_apply, Algebra.smul_def])
    exact Module.Finite.of_basis b
  have hValEq4 : aeval E.y (map (algebraMap ℤ ℚ) D) = aeval E.y D := aeval_map_algebraMap (R := ℤ) (A := ℚ) _ _
  have hDAuxiliary : map (algebraMap ℤ ℚ) D ≠ 0 := fun h =>
    hD0 (map_injective _ (algebraMap ℤ ℚ).injective_int (by rw [h, map_zero]))
  have hSmulCompat : ∀ (a : (MvPolynomial E.τ ℚ)) (v : (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K))), ((a • v : (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K))) : E.K) = aeval E.y a * v := fun a v => by
    rw [Algebra.smul_def, MulMemClass.coe_mul]
    change ((toGen2 E a : gen E.y) : E.K) * v = _
    rw [coe_toGen_eq_aeval]
  let subring2 : Subalgebra (MvPolynomial E.τ ℚ) (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)) :=
    { carrier := {v | (v : E.K) ∈ O}
      mul_mem' := fun {a b} ha hb => by simpa using O.mul_mem ha hb
      add_mem' := fun {a b} ha hb => by simpa using O.add_mem ha hb
      algebraMap_mem' := fun a => by
        change ((toGen2 E a : gen E.y) : E.K) ∈ O
        rw [coe_toGen_eq_aeval]
        exact mem_order_of_mem_rationalAdjoin hO (aeval_mem_rationalAdjoin a) }
  have hFG : subring2.toSubmodule.FG := by
    refine ⟨Finset.univ.image fun l => (⟨z l, hAdjoinMem10 l⟩ : (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K))), le_antisymm ?_ ?_⟩
    · rw [Submodule.span_le]
      intro v hWitness
      simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hWitness
      obtain ⟨l, rfl⟩ := hWitness
      change z l ∈ O
      rw [← SetLike.mem_coe, hO]
      exact Submodule.subset_span ⟨l, rfl⟩
    · intro v hWitness
      change (v : E.K) ∈ O at hWitness
      obtain ⟨a, ha, hva⟩ := (mem_order_iff_sum hO).mp hWitness
      choose c hc using fun k => exists_aeval_eq_of_mem_rational_adjoin (ha k)
      have hv' : v = ∑ k, c k • (⟨z k, hAdjoinMem10 k⟩ : (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K))) := by
        apply Subtype.ext
        rw [hva]
        push_cast
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hSmulCompat, hc]
      rw [hv']
      exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  have hIntegral41 : ∀ v : (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)), IsIntegral (MvPolynomial E.τ ℚ) v → map (algebraMap ℤ ℚ) D • v ∈ subring2 := fun v hWitness => by
    change ((map (algebraMap ℤ ℚ) D • v : (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K))) : E.K) ∈ O
    rw [hSmulCompat, hValEq4]
    refine hint v v.2 ?_
    obtain ⟨p, hpPow, hpe⟩ := hWitness
    let φ : (MvPolynomial E.τ ℚ) →ₐ[ℚ] rationalAdjoin E.y := (aeval E.y).codRestrict (rationalAdjoin E.y) aeval_mem_rationalAdjoin
    refine ⟨p.map φ.toRingHom, hpPow.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have hcomp : (algebraMap (rationalAdjoin E.y) E.K).comp φ.toRingHom = (algebraMap (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)) E.K).comp (algebraMap (MvPolynomial E.τ ℚ) (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K))) :=
      RingHom.ext fun a => by
        change aeval E.y a = ((toGen2 E a : gen E.y) : E.K)
        rw [coe_toGen_eq_aeval]
    have h := congrArg (algebraMap (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)) E.K) hpe
    rw [map_zero, Polynomial.hom_eval₂, ← hcomp] at h
    exact h
  have key := hTR E.τ (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)) subring2 (map (algebraMap ℤ ℚ) D) hFG hDAuxiliary hIntegral41 ⟨x, hValIff x hx⟩ (show _ ∈ subring2 from hx)
  have hL : (⟨x, hValIff x hx⟩ : (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K))) ∈ principalRadical subring2 (map (algebraMap ℤ ℚ) D) ↔
      ∃ n : ℕ, ∃ u ∈ O, x ^ n = aeval E.y D * u := by
    constructor
    · rintro ⟨-, n, u, hu, hxu⟩
      refine ⟨n, u, hu, ?_⟩
      have h := congrArg (fun v : (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)) => (v : E.K)) hxu
      simp only [SubmonoidClass.coe_pow] at h
      rw [h, hSmulCompat, hValEq4]
    · rintro ⟨n, u, hu, hxu⟩
      refine ⟨hx, n, ⟨u, hValIff u hu⟩, hu, Subtype.ext ?_⟩
      rw [SubmonoidClass.coe_pow, hSmulCompat, hValEq4]
      exact hxu
  have hMapEq12 : ∀ q r : FractionRing (MvPolynomial E.τ ℚ), q = r ↔ ((fractionEquiv E q : gen E.y) : E.K) = ((fractionEquiv E r : gen E.y) : E.K) :=
    fun q r => ⟨fun h => by rw [h], fun h => (fractionEquiv E).injective (Subtype.ext h)⟩
  have halg : ∀ a : (MvPolynomial E.τ ℚ), ((fractionEquiv E (algebraMap (MvPolynomial E.τ ℚ) (FractionRing (MvPolynomial E.τ ℚ)) a) : gen E.y) : E.K) = aeval E.y a :=
    fun a => by rw [fractionEquiv_apply, fractionLift_algebraMap, coe_toGen_eq_aeval]
  have hCompare : ∀ (v : (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K))) (i : E.τ), (∃ c : (MvPolynomial E.τ ℚ), Algebra.trace (FractionRing (MvPolynomial E.τ ℚ)) (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)) v *
      algebraMap (MvPolynomial E.τ ℚ) (FractionRing (MvPolynomial E.τ ℚ)) (pderiv i (map (algebraMap ℤ ℚ) D)) =
        algebraMap (MvPolynomial E.τ ℚ) (FractionRing (MvPolynomial E.τ ℚ)) (map (algebraMap ℤ ℚ) D * c)) ↔
      ∃ c ∈ rationalAdjoin E.y, relTrace E θ v * aeval E.y (pderiv i D) = aeval E.y D * c := by
    intro v i
    have hStepError : ((fractionEquiv E (Algebra.trace (FractionRing (MvPolynomial E.τ ℚ)) (IntermediateField.adjoin (gen E.y) ({θ} : Set E.K)) v) : gen E.y) : E.K) = relTrace E θ v := by
      rw [Algebra.trace_eq_of_ringEquiv (fractionEquiv E) rfl, relTrace_apply]
    have hpd : aeval E.y (pderiv i (map (algebraMap ℤ ℚ) D)) = aeval E.y (pderiv i D) := by
      rw [pderiv_map, aeval_map_algebraMap]
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨aeval E.y c, aeval_mem_rationalAdjoin c, ?_⟩
      have h := (hMapEq12 _ _).mp hc
      simp only [map_mul, IntermediateField.coe_mul, hStepError, halg] at h
      rw [hpd, hValEq4] at h
      exact h
    · rintro ⟨c, hc, hce⟩
      obtain ⟨c', rfl⟩ := exists_aeval_eq_of_mem_rational_adjoin hc
      refine ⟨c', (hMapEq12 _ _).mpr ?_⟩
      simp only [map_mul, IntermediateField.coe_mul, hStepError, halg]
      rw [hpd, hValEq4]
      exact hce
  rw [← hL, key]
  constructor
  · intro h w hw i
    exact (hCompare _ i).mp (h ⟨w, hValIff w hw⟩ hw i)
  · intro h v hWitness i
    exact (hCompare _ i).mpr (h v hWitness i)

end AdjoinedField

end ArithmeticCore.Specialization12.Order
