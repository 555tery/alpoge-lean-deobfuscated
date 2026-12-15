/- Reading edition
Proves that computable squarefree form height constants yield computable constants for
polynomial radicals, consecutive products and the associated derived bounds.
-/

module
public import P.Arithmetic.P.PolynomialRadicalAndPrimePartEstimates
public import P.Arithmetic.P.PrimitiveRecursiveBounds

@[expose] public section

namespace ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2

namespace PolynomialBoundConstantsComputable

variable {α : Type*} [Primcodable α]

theorem computable_nat_mul2 : Computable₂ fun a b : ℕ => a * b := Primrec.nat_mul.to_comp

theorem computable_nat_add2 : Computable₂ fun a b : ℕ => a + b := Primrec.nat_add.to_comp

theorem computable_nat_pow2 : Computable₂ fun a n : ℕ => a ^ n :=
    ArithmeticCore.UniformSelection.ExplicitInequalities2.primrec_nat_pow.to_comp

theorem computable_factorial : Computable Nat.factorial :=
    ArithmeticCore.UniformSelection.ExplicitInequalities2.primrec_factorial12.to_comp

theorem computable_poly_radical_const_comp {T : ℕ → ℕ → ℕ} (hT : Computable₂ T) {d H j : α → ℕ}
    (hd : Computable d) (hH : Computable H) (hj : Computable j) :
    Computable fun a => polyRadicalConstant T (d a) (H a) (j a) := by
  have hT' : Computable fun a => T (d a + 1) (j a) :=
    hT.comp (computable_nat_add2.comp hd (Computable.const 1)) hj
  have h : Computable fun a => 3 ^ (d a * T (d a + 1) (j a) * (1 + H a)) :=
    computable_nat_pow2.comp (Computable.const 3)
      (computable_nat_mul2.comp (computable_nat_mul2.comp hd hT') (computable_nat_add2.comp (Computable.const 1) hH))
  exact h.of_eq fun _ => rfl

theorem computable_interval_radical_const {T : ℕ → ℕ → ℕ} (hT : Computable₂ T) :
    Computable₂ (intervalRadicalConstant T) := by
  have hk : Computable fun p : ℕ × ℕ => p.1 := Computable.fst
  have h : Computable fun p : ℕ × ℕ =>
      polyRadicalConstant T p.1 (Nat.factorial (p.1 + 1)) p.2 + 1 :=
    computable_nat_add2.comp
      (computable_poly_radical_const_comp hT hk
        (computable_factorial.comp (computable_nat_add2.comp hk (Computable.const 1))) Computable.snd)
      (Computable.const 1)
  exact h.of_eq fun _ => rfl

end PolynomialBoundConstantsComputable

open PolynomialBoundConstantsComputable in
theorem computable_poly_bound_constants : PolynomialBoundConstantsComputable := by
  intro T hT
  have hd : Computable fun x : ℕ × ℕ × ℕ => x.1 := Computable.fst
  have hH : Computable fun x : ℕ × ℕ × ℕ => x.2.1 := Computable.fst.comp Computable.snd
  have hj : Computable fun x : ℕ × ℕ × ℕ => x.2.2 := Computable.snd.comp Computable.snd
  have hPolyBound4 := computable_poly_radical_const_comp hT hd hH hj
  have hshift := computable_interval_radical_const hT
  refine ⟨hPolyBound4, hshift, ?_, ?_⟩
  · have hk : Computable fun p : ℕ × ℕ => p.1 := Computable.fst
    have h : Computable fun p : ℕ × ℕ =>
        intervalRadicalConstant T p.1 (2 * p.2 + 1) ^ 2 * (p.1 + 1) ^ (2 * p.1) :=
      computable_nat_mul2.comp
        (computable_nat_pow2.comp
          (hshift.comp hk
            (computable_nat_add2.comp (computable_nat_mul2.comp (Computable.const 2) Computable.snd)
              (Computable.const 1)))
          (Computable.const 2))
        (computable_nat_pow2.comp (computable_nat_add2.comp hk (Computable.const 1))
          (computable_nat_mul2.comp (Computable.const 2) hk))
    exact h.of_eq fun _ => rfl
  · have h : Computable fun x : ℕ × ℕ × ℕ =>
        (x.1 + 1) * x.2.1 * polyRadicalConstant T x.1 x.2.1 x.2.2 :=
      computable_nat_mul2.comp
        (computable_nat_mul2.comp (computable_nat_add2.comp hd (Computable.const 1)) hH) hPolyBound4
    exact h.of_eq fun _ => rfl

end ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2
