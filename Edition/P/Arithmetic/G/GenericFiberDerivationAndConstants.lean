/- Reading edition
Extends both polynomial partial derivatives to the fraction field and combines them into a
derivation with constant field ℚ(f) when f is closed and has positive y-degree.
-/

module
public import P.Arithmetic.R.RationalPolynomialBijectionReductions

@[expose] public section

noncomputable section
namespace ArithmeticCore.Deduction2.RationalValues2
open Polynomial IntermediateField

namespace GenericFiberDerivation

section Construction

local instance (priority := 10000) algebraRatE : Algebra ℚ E := OreLocalization.instAlgebra

theorem coeff_partial_x (g : BivariateRatPolynomial) (n : ℕ) : (partialX g).coeff n = derivative (g.coeff n) := by
  rw [partialX, finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, derivative_zero]

theorem partialX_C_X : partialX (C X) = 1 := by
  ext n : 1
  rw [coeff_partial_x, coeff_C, coeff_one]
  split_ifs <;> simp

def xDerivation : Derivation ℚ BivariateRatPolynomial BivariateRatPolynomial :=
  Derivation.mk'
    { toFun := partialX
      map_add' := fun a b => by ext n : 1; simp [coeff_partial_x]
      map_smul' := fun q a => by ext n : 1; simp [coeff_partial_x] }
    (fun a b => by
      rw [smul_eq_mul, smul_eq_mul, mul_comm b]
      ext n : 1
      simp only [LinearMap.coe_mk, AddHom.coe_mk, coeff_partial_x, coeff_mul, coeff_add, map_sum,
        derivative_mul, Finset.sum_add_distrib]
      rw [add_comm])

def yDerivation : Derivation ℚ BivariateRatPolynomial BivariateRatPolynomial := (derivative' : Derivation ℚ[X] BivariateRatPolynomial BivariateRatPolynomial).restrictScalars ℚ

theorem yDerivation_apply (g : BivariateRatPolynomial) : yDerivation g = derivative g := rfl

def extendDerivationToFractionField (d : Derivation ℚ BivariateRatPolynomial BivariateRatPolynomial) : Derivation ℚ E E :=
  (((Algebra.linearMap BivariateRatPolynomial E).compDer d).liftKaehlerDifferential.liftBaseChange E ∘ₗ
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale ℚ BivariateRatPolynomial E).symm.toLinearMap).compDer
    (KaehlerDifferential.D ℚ E)

theorem extend_embedding (d : Derivation ℚ BivariateRatPolynomial BivariateRatPolynomial) (g : BivariateRatPolynomial) : extendDerivationToFractionField d (ι g) = ι (d g) := by
  simp [extendDerivationToFractionField, ι, KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]

def genericFiberDerivation (f : BivariateRatPolynomial) : Derivation ℚ E E :=
  extendDerivationToFractionField xDerivation - (ι (partialX f) / ι (derivative f)) • extendDerivationToFractionField yDerivation

theorem fiber_derivation_embedding (f g : BivariateRatPolynomial) :
    genericFiberDerivation f (ι g) = ι (partialX g) - ι (partialX f) / ι (derivative f) * ι (derivative g) := by
  simp [genericFiberDerivation, extend_embedding, xDerivation, yDerivation_apply]

end Construction

theorem exists_derivation_change_instances {a₁ a₂ : Algebra ℚ E} {m₁ m₂ : Module ℚ E}
    (D : @Derivation ℚ E E _ _ _ a₁ _ m₁) :
    ∃ D' : @Derivation ℚ E E _ _ _ a₂ _ m₂, ∀ z, D' z = D z := by
  obtain rfl : a₁ = a₂ := Subsingleton.elim _ _
  obtain rfl : m₁ = m₂ := Subsingleton.elim _ _
  exact ⟨D, fun _ => rfl⟩

def constantField2 (D : Derivation ℚ E E) : IntermediateField ℚ E where
  carrier := {z | D z = 0}
  mul_mem' {a b} ha hb := by simp_all [D.leibniz]
  one_mem' := D.map_one_eq_zero
  add_mem' {a b} ha hb := by simp_all
  zero_mem' := D.map_zero
  algebraMap_mem' q := D.map_algebraMap q
  inv_mem' a ha := by simp_all [D.leibniz_inv]

theorem derivation_eq_zero_of_is_algebraic3 (D : Derivation ℚ E E) (k : IntermediateField ℚ E)
    (hk : ∀ c ∈ k, D c = 0) {z : E} (hz : IsAlgebraic k z) : D z = 0 := by
  let D' : Derivation k E E := Derivation.mk'
    { toFun := D
      map_add' := D.map_add
      map_smul' := fun c a => by simp [Algebra.smul_def, D.leibniz, hk c c.2] }
    (fun a b => D.leibniz a b)
  have h := D'.map_aeval (minpoly k z) z
  rw [minpoly.aeval, D'.map_zero, smul_eq_mul] at h
  have hsep : aeval z (derivative (minpoly k z)) ≠ 0 :=
    (minpoly.irreducible hz.isIntegral).separable.aeval_derivative_ne_zero (minpoly.aeval k z)
  exact (mul_eq_zero.mp h.symm).resolve_left hsep

theorem fraction_field_trdeg_eq_two : Algebra.trdeg ℚ E = 2 := by
  have : FaithfulSMul BivariateRatPolynomial E :=
    (faithfulSMul_iff_algebraMap_injective BivariateRatPolynomial E).mpr (IsFractionRing.injective BivariateRatPolynomial E)
  have h1 : Algebra.trdeg ℚ BivariateRatPolynomial = 2 := by
    rw [← trdeg_add_eq ℚ ℚ[X] (A := BivariateRatPolynomial), Polynomial.trdeg_of_isDomain,
      Polynomial.trdeg_of_isDomain]
    norm_num
  have h2 : Algebra.trdeg BivariateRatPolynomial E = 0 := by
    have := IsLocalization.isAlgebraic (S := E) (nonZeroDivisors BivariateRatPolynomial)
    exact trdeg_eq_zero
  have : @IsScalarTower ℚ BivariateRatPolynomial E _ Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  rw [← trdeg_add_eq ℚ BivariateRatPolynomial (A := E), h1, h2, add_zero]

theorem transcendental_of_derivative_ne_zero (f : BivariateRatPolynomial) (hf : ι (derivative f) ≠ 0) : Transcendental ℚ (ι f) := by
  intro h
  obtain ⟨hYBound8, hD2⟩ := exists_derivation_change_instances (a₂ := DivisionRing.toRatAlgebra)
    (m₂ := OreLocalization.instModuleOfIsScalarTower) (extendDerivationToFractionField yDerivation)
  have h0 := derivation_eq_zero_of_is_algebraic3 hYBound8 ⊥
    (fun c hc => by obtain ⟨q, rfl⟩ := mem_bot.mp hc; exact Derivation.map_algebraMap _ q)
    (h.extendScalars (algebraMap ℚ (⊥ : IntermediateField ℚ E)).injective)
  rw [hD2, extend_embedding] at h0
  exact hf h0

end GenericFiberDerivation

open GenericFiberDerivation in
theorem generic_fiber_derivation : GenericFiberDerivation := by
  intro f hf hc
  have hfy : derivative f ≠ 0 := fun h => by
    have := derivative_eq_zero.mp h
    omega
  have hDerivNe8 : ι (derivative f) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective BivariateRatPolynomial E)).mpr hfy
  obtain ⟨D, hDLe⟩ := exists_derivation_change_instances (a₂ := DivisionRing.toRatAlgebra)
    (m₂ := OreLocalization.instModuleOfIsScalarTower) (genericFiberDerivation f)
  have hD : ∀ g, D (ι g) * ι (derivative f) = ι (partialX g * derivative f - derivative g * partialX f) := by
    intro g
    rw [hDLe, fiber_derivation_embedding]
    have h' := hDerivNe8
    simp only [ι, map_sub, map_mul] at h' ⊢
    field_simp
  have hDf : D (ι f) = 0 := by
    have : D (ι f) * ι (derivative f) = 0 := by
      rw [hD f]
      simp [ι, mul_comm]
    exact (mul_eq_zero.mp this).resolve_right hDerivNe8
  have hCoeff2 : D (ι (C X)) = 1 := by
    rw [hDLe, fiber_derivation_embedding, partialX_C_X, derivative_C]
    simp [ι]
  have hKer : ∀ z, D z = 0 ↔ z ∈ ℚ⟮ι f⟯ := by
    intro z
    constructor
    · intro hz
      by_contra hnot
      have hNotAlgebraic : ¬ IsAlgebraic ℚ⟮ι f⟯ z := fun h => hnot (hc z h)
      have hLeOne2 : Algebra.adjoin ℚ (Set.range fun _ : Unit => ι f) ≤ ℚ⟮ι f⟯.toSubalgebra :=
        Algebra.adjoin_le (by rintro _ ⟨_, rfl⟩; exact mem_adjoin_simple_self ℚ (ι f))
      have hind : AlgebraicIndependent ℚ (fun o : Option Unit => o.elim z fun _ => ι f) :=
        AlgebraicIndependent.option_iff.mpr
          ⟨algebraicIndependent_unique_type_iff.mpr (transcendental_of_derivative_ne_zero f hDerivNe8),
            fun h => hNotAlgebraic (h.tower_top_of_subalgebra_le hLeOne2)⟩
      have hb := hind.isTranscendenceBasis_of_trdeg_le_of_finite (by rw [fraction_field_trdeg_eq_two]; simp)
      have halg := hb.isAlgebraic
      have hle : Algebra.adjoin ℚ (Set.range fun o : Option Unit => o.elim z fun _ => ι f) ≤
          (constantField2 D).toSubalgebra := by
        rw [Algebra.adjoin_le_iff]
        rintro _ ⟨o, rfl⟩
        cases o
        exacts [hz, hDf]
      have h0 := derivation_eq_zero_of_is_algebraic3 D (constantField2 D) (fun c hc => hc)
        ((Algebra.IsAlgebraic.isAlgebraic (ι (C X))).tower_top_of_subalgebra_le hle)
      rw [hCoeff2] at h0
      exact one_ne_zero h0
    · intro hz
      exact (adjoin_simple_le_iff.mpr hDf : ℚ⟮ι f⟯ ≤ constantField2 D) hz
  exact ⟨D, hCoeff2, hD, hKer⟩

end ArithmeticCore.Deduction2.RationalValues2
