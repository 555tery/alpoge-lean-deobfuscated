/- Reading edition
Proves that geometric integrality over an algebraically closed field persists after base
change to any field where some nonzero base scalar stays nonzero.
-/

module
public import P.AdditionalResults.G.GenericRegularityBaseChange
public import P.AdditionalResults.A.AdjoinRootDomainSpecialization
public import P.AdditionalResults.A.AdjoinRootPresentationOfDomains
public import P.AdditionalResults.T.TensorDomainByClearingDenominators
public import Mathlib.RingTheory.Flat.Stability
public import Mathlib.RingTheory.Localization.InvSubmonoid

@[expose] public section

open TensorProduct

namespace CotangentLifting

universe w

private theorem flat_of_faithful_field (A Ω : Type*) [CommRing A] [IsDomain A] [Field Ω]
    [Algebra A Ω] [FaithfulSMul A Ω] : Module.Flat A Ω := by
  let _ := FractionRing.liftAlgebra A Ω
  exact Module.Flat.trans A (FractionRing A) Ω

private theorem exists_geom_domain_specialization_aux (A R Ω : Type*) [CommRing A]
    [CharZero A] [CommRing R] [IsDomain R] [Algebra A R] [FaithfulSMul A R]
    [Algebra.FiniteType A R] [Field Ω] [IsAlgClosed Ω] [Algebra A Ω] [FaithfulSMul A Ω]
    [IsDomain (Ω ⊗[A] R)] :
    ∃ a : A, a ≠ 0 ∧ ∀ (k : Type w) [Field k] [Algebra A k], algebraMap A k a ≠ 0 →
      IsDomain (k ⊗[A] R) := by
  have hInj31 := FaithfulSMul.algebraMap_injective A Ω
  have : IsDomain A := IsDomain.of_faithfulSMul A Ω
  have := flat_of_faithful_field A Ω
  obtain ⟨n, F, ψ, g, hF, hg, hψ, hPresentationSpec⟩ := exists_adjoin_root_presentation A R
  have : IsDomain (Ω ⊗[A] AdjoinRoot F) :=
    (Module.Flat.lTensor_preserves_injective_linearMap (M := Ω) ψ.toLinearMap hψ).isDomain
      (Algebra.TensorProduct.map (AlgHom.id Ω Ω) ψ)
  have hg' : ψ (AdjoinRoot.of F g) ∈ nonZeroDivisors R := by
    refine mem_nonZeroDivisors_of_ne_zero fun h0 ↦ ?_
    rw [map_eq_zero_iff ψ hψ] at h0
    obtain ⟨b, hb, hSpecialization⟩ := exists_domain_specialization_adjoin_root Ω F hF hg
    refine (hSpecialization Ω ((map_ne_zero_iff _ hInj31).2 hb)).2 ?_
    rw [h0, TensorProduct.tmul_zero]
  obtain ⟨a₂, ha₂, h₂⟩ := exists_domain_specialization_adjoin_root Ω F hF hg
  obtain ⟨a₃, ha₃, h₃⟩ := exists_nonzero_divisor_base_change (A := A) hg'
  refine ⟨a₂ * a₃, mul_ne_zero ha₂ ha₃, fun k _ _ hk ↦ ?_⟩
  rw [map_mul] at hk
  obtain ⟨hD, h0⟩ := h₂ k (left_ne_zero_of_mul hk)
  exact isDomain_tensor_of_clear_denominators ψ hψ _ hPresentationSpec h0 (h₃ k (right_ne_zero_of_mul hk).isUnit)

theorem exists_geom_domain_specialization (A R Ω : Type*) [CommRing A] [CharZero A] [CommRing R]
    [Algebra A R] [Algebra.FiniteType A R] [Field Ω] [IsAlgClosed Ω] [Algebra A Ω]
    [FaithfulSMul A Ω] [IsDomain (Ω ⊗[A] R)] :
    ∃ a : A, a ≠ 0 ∧ ∀ (k : Type w) [Field k] [Algebra A k], algebraMap A k a ≠ 0 →
      IsDomain (k ⊗[A] R) := by
  have hInj31 := FaithfulSMul.algebraMap_injective A Ω
  have : IsDomain A := IsDomain.of_faithfulSMul A Ω
  obtain ⟨a₁, ha₁, hLocalizationSpec⟩ := exists_generic_flatness_away A R
  let R' := Localization.Away (algebraMap A R a₁)
  have : Algebra.FiniteType A R' :=
    .trans (S := R) inferInstance
      (IsLocalization.finiteType_of_monoid_fg (Submonoid.powers (algebraMap A R a₁)) R')
  have hBaseChangeLocalization := tensor_away_map_bijective (k := Ω) (R := R) (R' := R') a₁
    ((map_ne_zero_iff _ hInj31).2 ha₁).isUnit
  have : IsDomain (Ω ⊗[A] R') :=
    (AlgEquiv.ofBijective _ hBaseChangeLocalization).symm.injective.isDomain (AlgEquiv.ofBijective _ hBaseChangeLocalization).symm
  have hR' : Function.Injective
      (Algebra.TensorProduct.includeRight : R' →ₐ[A] Ω ⊗[A] R') :=
    Algebra.TensorProduct.includeRight_injective hInj31
  have : IsDomain R' := hR'.isDomain _
  have : FaithfulSMul A R' := by
    rw [faithfulSMul_iff_algebraMap_injective]
    have h : Function.Injective (algebraMap A (Ω ⊗[A] R')) := by
      rw [IsScalarTower.algebraMap_eq A Ω (Ω ⊗[A] R'), RingHom.coe_comp]
      exact (algebraMap Ω (Ω ⊗[A] R')).injective.comp hInj31
    rw [← (Algebra.TensorProduct.includeRight : R' →ₐ[A] Ω ⊗[A] R').comp_algebraMap,
      RingHom.coe_comp] at h
    exact h.of_comp
  obtain ⟨a', ha', h'⟩ := exists_geom_domain_specialization_aux A R' Ω
  refine ⟨a₁ * a', mul_ne_zero ha₁ ha', fun k _ _ hk ↦ ?_⟩
  rw [map_mul] at hk
  have := h' k (right_ne_zero_of_mul hk)
  exact (tensor_away_map_bijective (k := k) (R := R) (R' := R') a₁
    (left_ne_zero_of_mul hk).isUnit).injective.isDomain _

end CotangentLifting
