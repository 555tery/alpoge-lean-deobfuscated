/- Reading edition
Proves finite support of local residues for divisor-bounded families and constructs a
linear differential functional agreeing with their residue sum.
-/

module
public import P.AdditionalResults.G.GlobalResidueTheoremSumZero

@[expose] public section

noncomputable section

open coordinateData.V IntermediateField
open scoped WithZero

namespace FunctionFields

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [hasGraphSizeBound k F]

private theorem residue_zero4 {x : F} (hx : IsSeparatingElement k x) (P : Place2 k F) :
    residueMap8 k x P 0 = 0 :=
  residue_eq_zero_of_valuation_le_one hx P (by simp)

private theorem residue_eq_zero_of_mem_firstCoords {x : F} (hx : IsSeparatingElement k x) {D : Divisor3 k F}
    {α : Place2 k F → F} (hα : α ∈ boundedAdeleSpace D) {P : Place2 k F} (hP : D P ≤ differentialDivisor k x P) :
    residueMap8 k x P (α P) = 0 := by
  refine residue_eq_zero_of_valuation_le_one hx P ?_
  rw [map_mul]
  rcases eq_or_ne (derivativeWrt k P.u x) 0 with hd | hd
  · simp [hd]
  have hValEq : differentialOrder k x P = P.ord2 (derivativeWrt k P.u x) := rfl
  rw [differentialDivisor_apply hx P, hValEq] at hP
  calc P.1 (α P) * P.1 (derivativeWrt k P.u x)
      ≤ WithZero.exp (D P) * WithZero.exp (-P.ord2 (derivativeWrt k P.u x)) := by
        rw [← P.v_eq_sum_V hd]
        exact mul_le_mul' (hα P) le_rfl
    _ ≤ 1 := by
        rw [← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_le_exp]
        omega

private theorem residue_support_finite_of_mem {x : F} (hx : IsSeparatingElement k x) {α : Place2 k F → F}
    (hα : α ∈ adeleSpace k F) : (Function.support fun P => residueMap8 k x P (α P)).Finite := by
  obtain ⟨D, hD⟩ := hα
  refine (D - differentialDivisor k x).support.finite_toSet.subset fun P hP => ?_
  simp only [Function.mem_support, Finset.mem_coe, Finsupp.mem_support_iff,
    Finsupp.coe_sub, Pi.sub_apply] at hP ⊢
  exact fun h => hP (residue_eq_zero_of_mem_firstCoords hx hD (by omega))

private def residueFunctional3 {x : F} (hx : IsSeparatingElement k x) : (adeleSpace k F).restrictScalars k →ₗ[k] k where
  toFun α := ∑ᶠ P : Place2 k F, residueMap8 k x P (α.1 P)
  map_add' α β := by
    simp only [Submodule.coe_add, Pi.add_apply, residue_add6 hx]
    exact finsum_add_distrib (residue_support_finite_of_mem hx α.2) (residue_support_finite_of_mem hx β.2)
  map_smul' c α := by
    simp only [Submodule.coe_smul, Pi.smul_apply, Algebra.smul_def, residue_algebraMap_mul hx,
      RingHom.id_apply]
    exact (mul_finsum _ _).symm

theorem exists_differential_canonical {x : F} (hx : IsSeparatingElement k x) :
    ∃ ω : (Place2 k F → F) →ₗ[k] k, IsDifferentialWithDivisor ω (differentialDivisor k x) ∧
      ∀ α ∈ adeleSpace k F, ω α = ∑ᶠ P : Place2 k F, residueMap8 k x P (α P) := by
  classical
  obtain ⟨ω, e⟩ := LinearMap.exists_extend (p := (adeleSpace k F).restrictScalars k) (residueFunctional3 hx)
  have e' : ∀ α ∈ adeleSpace k F, ω α = ∑ᶠ P : Place2 k F, residueMap8 k x P (α P) :=
    fun α h => LinearMap.congr_fun e ⟨α, h⟩
  refine ⟨ω, ⟨fun f => (e' _ (constant_mem_adeles f)).trans (sum_residues_eq_zero hx f), fun D => ⟨?_, ?_⟩⟩,
    e'⟩
  · intro h
    by_contra hle
    rw [Finsupp.le_def] at hle
    push Not at hle
    obtain ⟨P, hP⟩ := hle
    have hd : derivativeWrt k P.u x ≠ 0 := (isSeparating_iff_derivative_ne_zero (uniformizer_isSeparating P)).1 hx
    have hValEq : differentialOrder k x P = P.ord2 (derivativeWrt k P.u x) := rfl
    rw [differentialDivisor_apply hx P, hValEq] at hP
    have hα : Pi.single P (P.u⁻¹ * (derivativeWrt k P.u x)⁻¹) ∈ boundedAdeleSpace D := fun Q => by
      rcases eq_or_ne Q P with rfl | hQ
      · rw [Pi.single_eq_same, map_mul, map_inv₀, map_inv₀, Q.uniformizer_spec.1, Q.v_eq_sum_V hd,
          ← WithZero.exp_neg, ← WithZero.exp_neg, ← WithZero.exp_add, WithZero.exp_le_exp]
        omega
      · simp [Pi.single_eq_of_ne hQ]
    have h1 : residueMap8 k x P (P.u⁻¹ * (derivativeWrt k P.u x)⁻¹) = 1 := by
      have hu : residueMap8 k P.u P (P.u ^ (-1 : ℤ)) = 1 := by
        simpa using residue_uniformizer_zpow (k := k) P (-1)
      simp only [residueMap8, zpow_neg_one, derivative_self (uniformizer_isSeparating P), mul_one] at hu ⊢
      rwa [inv_mul_cancel_right₀ hd]
    have h0 := h _ hα
    rw [e' _ ⟨D, hα⟩, finsum_eq_single _ P fun Q hQ => by
      simp [Pi.single_eq_of_ne hQ, residue_zero4 hx], Pi.single_eq_same, h1] at h0
    exact one_ne_zero h0
  · intro hle α hα
    rw [e' α ⟨D, hα⟩]
    exact finsum_eq_zero_of_forall_eq_zero fun P =>
      residue_eq_zero_of_mem_firstCoords hx hα (Finsupp.le_def.1 hle P)

end FunctionFields
