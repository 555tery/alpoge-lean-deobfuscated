/- Reading edition
Constructs a local point on the fraction field of a prime polynomial quotient by
localizing at the evaluation kernel and descending the evaluation map.
-/

import P.ExplicitBounds.J.JacobianAndPrimeLiftingStatements

section

noncomputable section
namespace ArithBounds.DifferentialSpecialization.StripLift
open MvPolynomial

namespace PrimeQuotientPointLift

theorem localization_lift_mk_eq_div {R L E : Type*} [CommRing R] [CommRing L] [Field E] {M : Submonoid R}
    [Algebra R L]
    [IsLocalization M L] {f : R →+* E} (hf : ∀ s : M, IsUnit (f s)) (a : R) (s : M) :
    IsLocalization.lift hf (IsLocalization.mk' L a s) = f a / f s := by
  rw [IsLocalization.lift_mk', div_eq_mul_inv]
  congr 1
  simp [Units.val_inv_eq_inv_val, IsUnit.coe_liftRight]

variable {K F ι : Type} [Field K] [Field F] (z : ArithmeticCore.V.RationalPoint2 K F) (x : ι → F)
  (q : Ideal (MvPolynomial ι z.A))

def quotientFractionMap : MvPolynomial ι z.A →+* FractionRing (MvPolynomial ι z.A ⧸ q) :=
  (algebraMap _ _).comp (Ideal.Quotient.mk q)

theorem quotientFractionMap_eq_zero_iff (r : MvPolynomial ι z.A) : quotientFractionMap z q r = 0 ↔ r ∈ q := by
  simp [quotientFractionMap, Ideal.Quotient.eq_zero_iff_mem]

theorem isFractionRing_of_closure_top (hK : Subfield.closure (z.A : Set K) = ⊤) : IsFractionRing z.A K := by
  refine IsFractionRing.of_field z.A K fun k => ?_
  have hk : k ∈ Subfield.closure (z.A : Set K) := hK ▸ Subfield.mem_top k
  obtain ⟨a, ha, b, hb, rfl⟩ := Subfield.mem_closure_iff.mp hk
  rw [Subring.closure_eq] at ha hb
  exact ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩

variable {z q} in
theorem quotientFractionMap_const_injective {T : Finset ι}
    (hT : ∀ f : MvPolynomial T z.A, rename Subtype.val f ∈ q → f = 0) :
    Function.Injective ((quotientFractionMap z q).comp C) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  have h := hT (C a) (by rw [rename_C]; exact (quotientFractionMap_eq_zero_iff z q _).mp ha)
  exact C_eq_zero.mp h

variable [q.IsPrime]

section Field

variable [IsFractionRing z.A K] (hC : Function.Injective ((quotientFractionMap z q).comp C))

def fractionRingEmbedding : K →+* FractionRing (MvPolynomial ι z.A ⧸ q) := IsFractionRing.lift hC

theorem genericStalkMap_apply_const (a : z.A) : fractionRingEmbedding z q hC a = quotientFractionMap z q (C a) :=
  IsFractionRing.lift_algebraMap hC a

theorem eval_genericStalkMap_eq_quotientMap (r : MvPolynomial ι z.A) :
    eval₂ ((fractionRingEmbedding z q hC).comp z.A.subtype) (fun i => quotientFractionMap z q (X i)) r = quotientFractionMap z q r := by
  rw [← coe_eval₂Hom]
  exact RingHom.congr_fun (ringHom_ext (fun a => by simp [genericStalkMap_apply_const]) fun i => by simp) r

end Field

abbrev evaluationPrime : Ideal (MvPolynomial ι z.A) := RingHom.ker (eval₂Hom z.φ x)

instance : (evaluationPrime z x).IsPrime := RingHom.ker_isPrime _

variable {x q}

theorem isUnit_quotientFractionMap_compl (hq : q ≤ evaluationPrime z x) (s : (evaluationPrime z x).primeCompl) :
    IsUnit (quotientFractionMap z q s) :=
  isUnit_iff_ne_zero.mpr fun h => s.2 (hq ((quotientFractionMap_eq_zero_iff z q _).mp h))

variable (x) in
theorem isUnit_eval_compl (s : (evaluationPrime z x).primeCompl) : IsUnit (eval₂Hom z.φ x s) :=
  isUnit_iff_ne_zero.mpr fun h => s.2 (RingHom.mem_ker.mpr h)

def localizedQuotientMap (hq : q ≤ evaluationPrime z x) : Localization.AtPrime (evaluationPrime z x) →+* FractionRing
    (MvPolynomial ι z.A ⧸ q) :=
  IsLocalization.lift (isUnit_quotientFractionMap_compl z hq)

variable (x) in
def localizedEvaluation : Localization.AtPrime (evaluationPrime z x) →+* F :=
  IsLocalization.lift (isUnit_eval_compl z x)

theorem ker_localizedQuotientMap_le (hq : q ≤ evaluationPrime z x) : RingHom.ker (localizedQuotientMap z hq) ≤
    RingHom.ker (localizedEvaluation z x) := by
  intro l hl
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (evaluationPrime z x).primeCompl l
  rw [RingHom.mem_ker, localizedQuotientMap, localization_lift_mk_eq_div, div_eq_zero_iff] at hl
  have ha : eval₂Hom z.φ x a = 0 := by
    rcases hl with h | h
    · exact RingHom.mem_ker.mp (hq ((quotientFractionMap_eq_zero_iff z q a).mp h))
    · exact absurd h (isUnit_quotientFractionMap_compl z hq s).ne_zero
  rw [RingHom.mem_ker, localizedEvaluation, localization_lift_mk_eq_div, ha, zero_div]

def quotientLocalPoint (hq : q ≤ evaluationPrime z x) : ArithmeticCore.V.RationalPoint2 (FractionRing (MvPolynomial ι z.A ⧸ q)) F where
  A := (localizedQuotientMap z hq).range
  φ := (Ideal.Quotient.lift _ (localizedEvaluation z x) fun _ h =>
      RingHom.mem_ker.mp (ker_localizedQuotientMap_le z hq h)).comp
    (RingHom.quotientKerEquivRange (localizedQuotientMap z hq)).symm.toRingHom

theorem localizedQuotientMap_mem (hq : q ≤ evaluationPrime z x) (l : Localization.AtPrime (evaluationPrime z x)) :
    localizedQuotientMap z hq l ∈ (quotientLocalPoint z hq).A :=
  ⟨l, rfl⟩

theorem quotientLocalPoint_val (hq : q ≤ evaluationPrime z x) (l : Localization.AtPrime (evaluationPrime z x)) :
    (quotientLocalPoint z hq).val (localizedQuotientMap z hq l) = localizedEvaluation z x l := by
  simp only [ArithmeticCore.V.RationalPoint2.val, localizedQuotientMap_mem z hq l, ↓reduceDIte]
  have h : (RingHom.quotientKerEquivRange (localizedQuotientMap z hq)).symm
      ⟨localizedQuotientMap z hq l, localizedQuotientMap_mem z hq l⟩ = Ideal.Quotient.mk _ l := by
    rw [RingEquiv.symm_apply_eq]
    rfl
  change Ideal.Quotient.lift _ (localizedEvaluation z x)
      (fun _ h => RingHom.mem_ker.mp (ker_localizedQuotientMap_le z hq h))
    ((RingHom.quotientKerEquivRange (localizedQuotientMap z hq)).symm ⟨localizedQuotientMap z hq l, _⟩) = _
  rw [h]
  exact Ideal.Quotient.lift_mk _ _ _

theorem quotientLocalPoint_is_local (hq : q ≤ evaluationPrime z x) : IsLocalPoint (quotientLocalPoint z hq) := by
  rintro _ ⟨l, rfl⟩ hLocalizationAux
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (evaluationPrime z x).primeCompl l
  rw [quotientLocalPoint_val, localizedEvaluation, localization_lift_mk_eq_div, div_ne_zero_iff] at hLocalizationAux
  have ha : a ∈ (evaluationPrime z x).primeCompl := fun h => hLocalizationAux.1 (RingHom.mem_ker.mp h)
  refine ⟨IsLocalization.mk' _ (s : MvPolynomial ι z.A) ⟨a, ha⟩, ?_⟩
  simp only [localizedQuotientMap, localization_lift_mk_eq_div, inv_div]

end PrimeQuotientPointLift

open PrimeQuotientPointLift in
theorem prime_quotient_point_lift : PrimeQuotientPointLift := by
  intro K F ι _ _ _ _ _ z T x q hq hK hX hT
  have := hq
  have := isFractionRing_of_closure_top z hK
  have hC := quotientFractionMap_const_injective hT
  let _ : Algebra K (FractionRing (MvPolynomial ι z.A ⧸ q)) := (fractionRingEmbedding z q hC).toAlgebra
  have hEvalFractionRing : ∀ r, eval₂ ((algebraMap K (FractionRing (MvPolynomial ι z.A ⧸ q))).comp z.A.subtype)
      (fun i => quotientFractionMap z q (X i)) r = quotientFractionMap z q r := eval_genericStalkMap_eq_quotientMap z q hC
  refine ⟨FractionRing (MvPolynomial ι z.A ⧸ q), inferInstance, (fractionRingEmbedding z q hC).toAlgebra,
    fun i => quotientFractionMap z q (X i), quotientLocalPoint z hX, quotientLocalPoint_is_local z hX, fun f hf => ?_,
    fun i => ?_, fun r hr => by rw [hEvalFractionRing, quotientFractionMap_eq_zero_iff]; exact hr, ?_, ?_⟩
  · have e : algebraMap K _ f = localizedQuotientMap z hX
        (algebraMap (MvPolynomial ι z.A) (Localization.AtPrime (evaluationPrime z x)) (C ⟨f, hf⟩)) := by
      rw [localizedQuotientMap, IsLocalization.lift_eq]
      exact genericStalkMap_apply_const z q hC ⟨f, hf⟩
    rw [e]
    refine ⟨localizedQuotientMap_mem z hX _, ?_⟩
    rw [quotientLocalPoint_val, localizedEvaluation, IsLocalization.lift_eq]
    simp [ArithmeticCore.V.RationalPoint2.val, hf]
  · have e : quotientFractionMap z q (X i) = localizedQuotientMap z hX
        (algebraMap (MvPolynomial ι z.A) (Localization.AtPrime (evaluationPrime z x)) (X i)) := by
      rw [localizedQuotientMap, IsLocalization.lift_eq]
    change quotientFractionMap z q (X i) ∈ (quotientLocalPoint z hX).A ∧ (quotientLocalPoint z hX).val
        (quotientFractionMap z q (X i)) = x i
    rw [e]
    refine ⟨localizedQuotientMap_mem z hX _, ?_⟩
    rw [quotientLocalPoint_val, localizedEvaluation, IsLocalization.lift_eq]
    simp
  · have hScalarTower : IsScalarTower z.A K (FractionRing (MvPolynomial ι z.A ⧸ q)) :=
      IsScalarTower.of_algebraMap_eq fun a => by
        rw [RingHom.algebraMap_toAlgebra, show algebraMap z.A K a = a from rfl, genericStalkMap_apply_const,
          IsScalarTower.algebraMap_apply z.A (MvPolynomial ι z.A ⧸ q)]
        rfl
    have halg : algebraMap z.A (FractionRing (MvPolynomial ι z.A ⧸ q)) =
        (algebraMap K (FractionRing (MvPolynomial ι z.A ⧸ q))).comp z.A.subtype :=
      IsScalarTower.algebraMap_eq z.A K _
    have : Algebra.IsAlgebraic z.A K :=
      (IsFractionRing.comap_isAlgebraic_iff (A := z.A) (K := K) (C := K)).mpr inferInstance
    refine AlgebraicIndependent.extendScalars (R := z.A) K ?_
    rw [algebraicIndependent_iff]
    intro p hp
    refine hT p ((quotientFractionMap_eq_zero_iff z q _).mp ?_)
    rw [← hp, ← hEvalFractionRing, show (fun t : T => quotientFractionMap z q (X (t : ι))) =
      (fun i => quotientFractionMap z q (X i)) ∘ Subtype.val from rfl, ← aeval_rename, aeval_def, halg]
  · have hmem : ∀ r, quotientFractionMap z q r ∈ IntermediateField.adjoin K
        (Set.range fun i => quotientFractionMap z q (X i)) := by
      intro r
      rw [← hEvalFractionRing]
      induction r using MvPolynomial.induction_on with
      | C a => simp
      | add p p' h h' => rw [eval₂_add]; exact add_mem h h'
      | mul_X p i h =>
        rw [eval₂_mul, eval₂_X]
        exact mul_mem h (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
    rw [eq_top_iff]
    intro y _
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial ι z.A ⧸ q) y
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact div_mem (hmem a) (hmem b)

end ArithBounds.DifferentialSpecialization.StripLift
