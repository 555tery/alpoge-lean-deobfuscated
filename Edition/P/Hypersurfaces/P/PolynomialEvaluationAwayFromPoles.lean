/- Reading edition
Uses polynomial evaluation for common fixed elements of finite group actions after
collecting the complex roots of finitely many denominators into a finite exceptional set.
-/

import P.Hypersurfaces.A.ArithmeticOrbitFinitenessAssembly
import P.Hypersurfaces.F.FunctionFieldIntegralCoversAndConstants

set_option autoImplicit false
open Polynomial
namespace SmoothHypersurfaces2

theorem polynomial_evaluation_away_from_poles : BoundedMonodromyGenerators → UnramifiedGaloisGenerators := by
  intro normExponent k Ω _ _ _ _ _ _ _ T hT
  have hS : (⋃ t ∈ T, t.denom.rootSet ℂ).Finite := hT.biUnion fun t _ => rootSet_finite _ _
  obtain ⟨s, hs⟩ := normExponent _ hS
  refine ⟨s, fun M _ _ hM => ?_⟩
  letI : Algebra k[X] M := ((algebraMap (RatFunc k) M).comp (algebraMap k[X] (RatFunc k))).toAlgebra
  haveI : IsScalarTower k[X] (RatFunc k) M := IsScalarTower.of_algebraMap_eq' rfl
  haveI : IsScalarTower k k[X] M := IsScalarTower.of_algebraMap_eq fun c =>
    (IsScalarTower.algebraMap_apply k (RatFunc k) M c).trans
      (congrArg (algebraMap (RatFunc k) M) (IsScalarTower.algebraMap_apply k k[X] (RatFunc k) c))
  obtain ⟨B, _, _, ρ, x, h1, h2, h3, h4⟩ := FunctionFieldIntegralCover.exists_galois_model_with_minpoly_relation k M
  obtain ⟨g, hg⟩ := hs k B _ ρ x ⟨h1, h2, fun φ g hφ h => (h3 φ g h).elim id fun ⟨O, one_le_I_one, three_le_two_pow_I_one⟩ =>
    hM O (fun t ht => one_le_I_one t fun e => hφ (Set.mem_iUnion₂.2 ⟨t, ht, (mem_rootSet_of_ne t.denom_ne_zero).2 e⟩)) g three_le_two_pow_I_one⟩
  refine ⟨g, fun y hy => ?_⟩
  obtain ⟨b, q, μ, q0, m1, rho_inv_mul_rho, hBound2_2, hMul2⟩ := h4 y
  obtain ⟨p, hp⟩ := hg b fun i => hBound2_2 _ (hy i)
  have := FunctionFieldIntegralCover.mem_adjoin_algebraic_of_polynomial_branch k Ω _ hS μ m1 p (fun t ht => by
    obtain ⟨φ, e1, e2⟩ := hp t ht
    have h := hMul2 φ
    rwa [e1, e2] at h) ((q • y : M) : Ω) ((IntermediateField.minpoly_eq (q • y : M)).symm.trans rho_inv_mul_rho)
  have e : (y : Ω) = q⁻¹ • ((q • y : M) : Ω) := (inv_smul_smul₀ q0 (y : Ω)).symm
  rw [e]
  exact (algConstantField k Ω).smul_mem this

end SmoothHypersurfaces2
