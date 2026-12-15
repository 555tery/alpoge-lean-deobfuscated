/- Reading edition
Shows a derivation of a polynomial evaluation differs from derivative times dx by a term
in a given submodule, and that differentials of elements lie in the span of differentials
of a transcendence basis.
-/

import P.Arithmetic.H.HeightBoundReductionChain

namespace ArithmeticCore.ImportedLogarithmicSpecialAck.MaximalJacobianDerivation

open Polynomial

theorem derivation_eval_sub_derivative_mem {k L M : Type} [Field k] [Field L] [Algebra k L] [AddCommGroup M]
    [Module L M] [Module k M] [IsScalarTower k L M] (d : Derivation k L M) (W : Submodule L M)
    (Q : L[X]) (hQ : ∀ n, d (Q.coeff n) ∈ W) (x : L) :
    d (Q.eval x) - (Q.derivative.eval x) • d x ∈ W := by
  rw [Q.as_sum_support_C_mul_X_pow]
  simp only [eval_finsetSum, map_sum, Finset.sum_smul, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun n _ => ?_
  have h : d (Q.coeff n * x ^ n) - (Q.coeff n * n * x ^ (n - 1)) • d x = x ^ n • d (Q.coeff n) := by
    rw [d.leibniz, d.leibniz_pow, ← Nat.cast_smul_eq_nsmul L, smul_smul, smul_smul, mul_assoc]
    abel
  rw [derivative_C_mul_X_pow]
  simp only [eval_mul, eval_C, eval_pow, eval_X]
  rw [h]
  exact W.smul_mem (x ^ n) (hQ n)

theorem kaehler_d_mem_span_transcendence {k K L : Type} [Field k] [CharZero k] [Field K] [Field L] [Algebra k K] [Algebra k L]
    [Algebra K L] [IsScalarTower k K L] (E : IntermediateField k K) {p : ℕ} (τ : Fin p → E)
    (hτ : IsTranscendenceBasis k τ) {y : K} (hy : y ∈ E) :
    KaehlerDifferential.D k L (algebraMap K L y) ∈
      Submodule.span L (Set.range fun a => KaehlerDifferential.D k L (algebraMap K L (τ a : K))) := by
  set d := KaehlerDifferential.D k L
  set W := Submodule.span L (Set.range fun a => d (algebraMap K L (τ a : K)))
  let F : Subfield L :=
    { carrier := {x | d x ∈ W}
      zero_mem' := by
        show d 0 ∈ W
        rw [map_zero]; exact W.zero_mem
      one_mem' := by
        show d 1 ∈ W
        rw [Derivation.map_one_eq_zero]; exact W.zero_mem
      add_mem' := fun {a b} (ha : d a ∈ W) (hb : d b ∈ W) => by
        show d (a + b) ∈ W
        rw [map_add]; exact W.add_mem ha hb
      mul_mem' := fun {a b} (ha : d a ∈ W) (hb : d b ∈ W) => by
        show d (a * b) ∈ W
        rw [Derivation.leibniz]; exact W.add_mem (W.smul_mem a hb) (W.smul_mem b ha)
      neg_mem' := fun {a} (ha : d a ∈ W) => by
        show d (-a) ∈ W
        rw [map_neg]; exact W.neg_mem ha
      inv_mem' := fun a (ha : d a ∈ W) => by
        show d a⁻¹ ∈ W
        rw [Derivation.leibniz_inv]; exact W.smul_mem _ ha }
  let φ : E →+* L := (algebraMap K L).comp E.val.toRingHom
  have hφ : ∀ z : E, φ z = algebraMap K L z := fun _ => rfl
  let G := (F.comap φ).toIntermediateField (K := k) fun c => by
    show d (φ (algebraMap k E c)) ∈ W
    rw [hφ, IntermediateField.coe_algebraMap_apply, ← IsScalarTower.algebraMap_apply]
    simp
  set hFirstFamily := IntermediateField.adjoin k (Set.range τ)
  have hF0 : hFirstFamily ≤ G := IntermediateField.adjoin_le_iff.mpr <| by
    rintro _ ⟨a, rfl⟩
    exact Submodule.subset_span ⟨a, rfl⟩
  have : Algebra.IsAlgebraic hFirstFamily E := hτ.isAlgebraic_field
  have : CharZero hFirstFamily := charZero_of_injective_algebraMap (algebraMap k hFirstFamily).injective
  let y' : E := ⟨y, hy⟩
  let ψ : hFirstFamily →+* L := φ.comp (algebraMap hFirstFamily E)
  let P := minpoly hFirstFamily y'
  have key := derivation_eval_sub_derivative_mem d W (P.map ψ) (fun n => by
    rw [coeff_map]
    exact hF0 (P.coeff n).2) (φ y')
  have h0 : (P.map ψ).eval (φ y') = 0 := by
    rw [eval_map, ← hom_eval₂]
    simp [P, ← aeval_def]
  have h1 : (P.map ψ).derivative.eval (φ y') ≠ 0 := by
    rw [derivative_map, eval_map, ← hom_eval₂, ← aeval_def]
    exact (map_ne_zero φ).mpr ((minpoly.irreducible (Algebra.IsIntegral.isIntegral y')).separable.aeval_derivative_ne_zero
        (minpoly.aeval hFirstFamily y'))
  rw [h0, map_zero, zero_sub] at key
  have := W.smul_mem ((P.map ψ).derivative.eval (φ y'))⁻¹ (W.neg_mem key)
  rwa [neg_neg, inv_smul_smul₀ h1] at this

end ArithmeticCore.ImportedLogarithmicSpecialAck.MaximalJacobianDerivation
