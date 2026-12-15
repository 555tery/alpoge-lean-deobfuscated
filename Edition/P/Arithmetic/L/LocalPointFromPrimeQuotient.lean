/- Reading edition
Localizes at the evaluation prime to construct a local point on a prime quotient’s
fraction field with algebraically independent free coordinates and prescribed
specialization.
-/

module

public import P.Arithmetic.R.RegularSystemPrimeLiftingCriteria

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.RegularSystemPrimeLifting
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.Main7

namespace PrimePointSpecialization

theorem lift_mk_eq_div {R L E : Type*} [CommRing R] [CommRing L] [Field E] {M : Submonoid R} [Algebra R L]
    [IsLocalization M L] {f : R →+* E} (hf : ∀ s : M, IsUnit (f s)) (a : R) (s : M) :
    IsLocalization.lift hf (IsLocalization.mk' L a s) = f a / f s := by
  rw [IsLocalization.lift_mk', div_eq_mul_inv]
  congr 1
  simp [Units.val_inv_eq_inv_val, IsUnit.coe_liftRight]

variable {K F ι : Type} [Field K] [Field F] (z : RationalPoint2 K F) (x : ι → F) (q : Ideal (MvPolynomial ι z.A))

def quotientFractionMap : MvPolynomial ι z.A →+* FractionRing (MvPolynomial ι z.A ⧸ q) :=
  (algebraMap _ _).comp (Ideal.Quotient.mk q)

theorem quotientMap_eq_zero_iff_mem (r : MvPolynomial ι z.A) : quotientFractionMap z q r = 0 ↔ r ∈ q := by
  simp [quotientFractionMap, Ideal.Quotient.eq_zero_iff_mem]

theorem isFractionRing_of_closure_eq_top (hK : Subfield.closure (z.A : Set K) = ⊤) : IsFractionRing z.A K := by
  refine IsFractionRing.of_field z.A K fun k => ?_
  have hk : k ∈ Subfield.closure (z.A : Set K) := hK ▸ Subfield.mem_top k
  obtain ⟨a, ha, b, hb, rfl⟩ := Subfield.mem_closure_iff.mp hk
  rw [Subring.closure_eq] at ha hb
  exact ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩

variable {z q} in
theorem injective_quotientMap_comp_C {T : Finset ι} (hT : ∀ f : MvPolynomial T z.A, rename Subtype.val f ∈ q → f = 0) :
    Function.Injective ((quotientFractionMap z q).comp C) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  have h := hT (C a) (by rw [rename_C]; exact (quotientMap_eq_zero_iff_mem z q _).mp ha)
  exact C_eq_zero.mp h

variable [q.IsPrime]

section Field

variable [IsFractionRing z.A K] (hC : Function.Injective ((quotientFractionMap z q).comp C))

def baseFieldToFractionRing : K →+* FractionRing (MvPolynomial ι z.A ⧸ q) := IsFractionRing.lift hC

theorem fractionLift_apply_eq_quotientMap_C (a : z.A) : baseFieldToFractionRing z q hC a = quotientFractionMap z q (C a) :=
  IsFractionRing.lift_algebraMap hC a

theorem eval2_quotientMap_X_eq (r : MvPolynomial ι z.A) :
    eval₂ ((baseFieldToFractionRing z q hC).comp z.A.subtype) (fun i => quotientFractionMap z q (X i)) r = quotientFractionMap z q r := by
  rw [← coe_eval₂Hom]
  exact RingHom.congr_fun (ringHom_ext (fun a => by simp [fractionLift_apply_eq_quotientMap_C]) fun i => by simp) r

end Field

abbrev evalKernel : Ideal (MvPolynomial ι z.A) := RingHom.ker (eval₂Hom z.φ x)

instance : (evalKernel z x).IsPrime := RingHom.ker_isPrime _

variable {x q}

theorem isUnit_quotientMap_of_primeCompl (hq : q ≤ evalKernel z x) (s : (evalKernel z x).primeCompl) : IsUnit (quotientFractionMap z q s) :=
  isUnit_iff_ne_zero.mpr fun h => s.2 (hq ((quotientMap_eq_zero_iff_mem z q _).mp h))

variable (x) in
theorem isUnit_eval_of_primeCompl (s : (evalKernel z x).primeCompl) : IsUnit (eval₂Hom z.φ x s) :=
  isUnit_iff_ne_zero.mpr fun h => s.2 (RingHom.mem_ker.mpr h)

def localizationToFraction (hq : q ≤ evalKernel z x) : Localization.AtPrime (evalKernel z x) →+* FractionRing (MvPolynomial ι z.A ⧸ q) :=
  IsLocalization.lift (isUnit_quotientMap_of_primeCompl z hq)

variable (x) in
def localizedEval : Localization.AtPrime (evalKernel z x) →+* F :=
  IsLocalization.lift (isUnit_eval_of_primeCompl z x)

theorem ker_localizationMap_le_ker_localizedEval (hq : q ≤ evalKernel z x) : RingHom.ker (localizationToFraction z hq) ≤ RingHom.ker (localizedEval z x) := by
  intro l hl
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (evalKernel z x).primeCompl l
  rw [RingHom.mem_ker, localizationToFraction, lift_mk_eq_div, div_eq_zero_iff] at hl
  have ha : eval₂Hom z.φ x a = 0 := by
    rcases hl with h | h
    · exact RingHom.mem_ker.mp (hq ((quotientMap_eq_zero_iff_mem z q a).mp h))
    · exact absurd h (isUnit_quotientMap_of_primeCompl z hq s).ne_zero
  rw [RingHom.mem_ker, localizedEval, lift_mk_eq_div, ha, zero_div]

def quotientPoint (hq : q ≤ evalKernel z x) : RationalPoint2 (FractionRing (MvPolynomial ι z.A ⧸ q)) F where
  A := (localizationToFraction z hq).range
  φ := (Ideal.Quotient.lift _ (localizedEval z x) fun _ h => RingHom.mem_ker.mp (ker_localizationMap_le_ker_localizedEval z hq h)).comp
    (RingHom.quotientKerEquivRange (localizationToFraction z hq)).symm.toRingHom

theorem localizationMap_mem_range (hq : q ≤ evalKernel z x) (l : Localization.AtPrime (evalKernel z x)) : localizationToFraction z hq l ∈ (quotientPoint z hq).A :=
  ⟨l, rfl⟩

theorem val_localizationMap_eq_localizedEval (hq : q ≤ evalKernel z x) (l : Localization.AtPrime (evalKernel z x)) :
    (quotientPoint z hq).val (localizationToFraction z hq l) = localizedEval z x l := by
  simp only [RationalPoint2.val, localizationMap_mem_range z hq l, ↓reduceDIte]
  have h : (RingHom.quotientKerEquivRange (localizationToFraction z hq)).symm ⟨localizationToFraction z hq l, localizationMap_mem_range z hq l⟩ =
      Ideal.Quotient.mk _ l := by
    rw [RingEquiv.symm_apply_eq]
    rfl
  change Ideal.Quotient.lift _ (localizedEval z x) (fun _ h => RingHom.mem_ker.mp (ker_localizationMap_le_ker_localizedEval z hq h))
    ((RingHom.quotientKerEquivRange (localizationToFraction z hq)).symm ⟨localizationToFraction z hq l, _⟩) = _
  rw [h]
  exact Ideal.Quotient.lift_mk _ _ _

theorem isLocalPoint_specializedPoint (hq : q ≤ evalKernel z x) : InvMemOfValNeZero (quotientPoint z hq) := by
  rintro _ ⟨l, rfl⟩ hLocalizationAux
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (evalKernel z x).primeCompl l
  rw [val_localizationMap_eq_localizedEval, localizedEval, lift_mk_eq_div, div_ne_zero_iff] at hLocalizationAux
  have ha : a ∈ (evalKernel z x).primeCompl := fun h => hLocalizationAux.1 (RingHom.mem_ker.mp h)
  refine ⟨IsLocalization.mk' _ (s : MvPolynomial ι z.A) ⟨a, ha⟩, ?_⟩
  simp only [localizationToFraction, lift_mk_eq_div, inv_div]

end PrimePointSpecialization

open PrimePointSpecialization in
theorem prime_point_specialization : PrimePointSpecialization := by
  intro K F ι _ _ _ _ _ z T x q hq hK hX hT
  have := hq
  have := isFractionRing_of_closure_eq_top z hK
  have hC := injective_quotientMap_comp_C hT
  let _ : Algebra K (FractionRing (MvPolynomial ι z.A ⧸ q)) := (baseFieldToFractionRing z q hC).toAlgebra
  have hEvalFractionRing : ∀ r, eval₂ ((algebraMap K (FractionRing (MvPolynomial ι z.A ⧸ q))).comp z.A.subtype)
      (fun i => quotientFractionMap z q (X i)) r = quotientFractionMap z q r := eval2_quotientMap_X_eq z q hC
  refine ⟨FractionRing (MvPolynomial ι z.A ⧸ q), inferInstance, (baseFieldToFractionRing z q hC).toAlgebra,
    fun i => quotientFractionMap z q (X i), quotientPoint z hX, isLocalPoint_specializedPoint z hX, fun f hf => ?_, fun i => ?_,
    fun r hr => by rw [hEvalFractionRing, quotientMap_eq_zero_iff_mem]; exact hr, ?_, ?_⟩
  · have e : algebraMap K _ f = localizationToFraction z hX
        (algebraMap (MvPolynomial ι z.A) (Localization.AtPrime (evalKernel z x)) (C ⟨f, hf⟩)) := by
      rw [localizationToFraction, IsLocalization.lift_eq]
      exact fractionLift_apply_eq_quotientMap_C z q hC ⟨f, hf⟩
    rw [e]
    refine ⟨localizationMap_mem_range z hX _, ?_⟩
    rw [val_localizationMap_eq_localizedEval, localizedEval, IsLocalization.lift_eq]
    simp [RationalPoint2.val, hf]
  · have e : quotientFractionMap z q (X i) = localizationToFraction z hX
        (algebraMap (MvPolynomial ι z.A) (Localization.AtPrime (evalKernel z x)) (X i)) := by
      rw [localizationToFraction, IsLocalization.lift_eq]
    change quotientFractionMap z q (X i) ∈ (quotientPoint z hX).A ∧ (quotientPoint z hX).val (quotientFractionMap z q (X i)) = x i
    rw [e]
    refine ⟨localizationMap_mem_range z hX _, ?_⟩
    rw [val_localizationMap_eq_localizedEval, localizedEval, IsLocalization.lift_eq]
    simp
  · have hScalarTower : IsScalarTower z.A K (FractionRing (MvPolynomial ι z.A ⧸ q)) :=
      IsScalarTower.of_algebraMap_eq fun a => by
        rw [RingHom.algebraMap_toAlgebra, show algebraMap z.A K a = a from rfl, fractionLift_apply_eq_quotientMap_C,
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
    refine hT p ((quotientMap_eq_zero_iff_mem z q _).mp ?_)
    rw [← hp, ← hEvalFractionRing, show (fun t : T => quotientFractionMap z q (X (t : ι))) = (fun i => quotientFractionMap z q (X i)) ∘ Subtype.val
      from rfl, ← aeval_rename, aeval_def, halg]
  · have hmem : ∀ r, quotientFractionMap z q r ∈ IntermediateField.adjoin K (Set.range fun i => quotientFractionMap z q (X i)) := by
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

end ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.RegularSystemPrimeLifting
