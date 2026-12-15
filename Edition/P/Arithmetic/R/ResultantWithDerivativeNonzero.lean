/- Reading edition
Proves that a monic chart polynomial whose base change to the algebraic closure is
irreducible has a nonzero resultant with its X-derivative in characteristic zero.
-/

import P.Arithmetic.P.PlaneCurveShearChart

noncomputable section
namespace ArithmeticCore.ControlledApproximation.heights
open D Polynomial

variable {F : Type} [Field F]

theorem resultant_derivative_ne_zero [CharZero F] {G : (BinaryPolynomial F)[X]} (hG : G.Monic)
    (hi : Irreducible (lift (AlgebraicClosure F) G)) : normInAdjoinRoot G (derivative G) ≠ 0 := by
  set L := AlgebraicClosure F
  set K := FractionRing (BinaryPolynomial L)
  set φ : BinaryPolynomial F →+* BinaryPolynomial L := MvPolynomial.map (algebraMap F L)
  have hPhiInjective : Function.Injective φ := MvPolynomial.map_injective _ (algebraMap F L).injective
  set ψ : BinaryPolynomial F →+* K := (algebraMap (BinaryPolynomial L) K).comp φ
  have hPsiInjective : Function.Injective ψ := (IsFractionRing.injective (BinaryPolynomial L) K).comp hPhiInjective
  have : CharZero K := charZero_of_injective_ringHom (f := ψ.comp MvPolynomial.C)
    (hPsiInjective.comp (MvPolynomial.C_injective _ _))
  have hMapPsiEq : G.map ψ = (lift L G).map (algebraMap (BinaryPolynomial L) K) := by
    rw [lift, Polynomial.map_map]
  have hMapIrreducible : Irreducible (G.map ψ) := by
    rw [hMapPsiEq]
    exact ((hG.map _).irreducible_iff_irreducible_map_fraction_map).1 hi
  have hsep : (G.map ψ).Separable := PerfectField.separable_of_irreducible hMapIrreducible
  have hcop : IsCoprime (G.map ψ) ((derivative G).map ψ) := by
    rw [← Polynomial.derivative_map]; exact hsep
  have hr : Polynomial.resultant G (derivative G) ≠ 0 := by
    intro h0
    have h1 := Polynomial.resultant_map_map G (derivative G) G.natDegree (derivative G).natDegree ψ
    rw [h0, map_zero, ← Polynomial.natDegree_map_eq_of_injective hPsiInjective G,
      ← Polynomial.natDegree_map_eq_of_injective hPsiInjective (derivative G)] at h1
    have h2 := (Polynomial.resultant_eq_zero_iff.1 h1).2
    exact h2 hcop
  have hNatDegreeNeZero : G.natDegree ≠ 0 := by
    intro h
    apply hi.not_isUnit
    rw [Polynomial.eq_one_of_monic_natDegree_zero hG h, lift, Polynomial.map_one]
    exact isUnit_one
  obtain ⟨p, q, -, -, e⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant G (derivative G) le_rfl le_rfl
    (Or.inl hNatDegreeNeZero)
  have hDerivativeMul : AdjoinRoot.mk G (derivative G) * AdjoinRoot.mk G q =
      algebraMap (BinaryPolynomial F) (AdjoinRoot G) (Polynomial.resultant G (derivative G)) := by
    rw [← map_mul, AdjoinRoot.algebraMap_eq, ← AdjoinRoot.mk_C, ← e, map_add, map_mul,
      map_mul (AdjoinRoot.mk G) G p, AdjoinRoot.mk_self, zero_mul, zero_add]
  have : Module.Free (BinaryPolynomial F) (AdjoinRoot G) := .of_basis (AdjoinRoot.powerBasis' hG).basis
  intro h
  have h3 := congrArg (Algebra.norm (BinaryPolynomial F)) hDerivativeMul
  rw [map_mul, Algebra.norm_algebraMap] at h3
  have h4 : Algebra.norm (BinaryPolynomial F) (AdjoinRoot.mk G (derivative G)) = 0 := h
  rw [h4, zero_mul] at h3
  exact pow_ne_zero _ hr h3.symm

end ArithmeticCore.ControlledApproximation.heights
