/- Reading edition
Proves that a family of explicit natural number bounds, built from sums, products, powers
and factorials of degree parameters, are computable functions, including the plane curve
height parameter.
-/

import P.NumberFields.E.ExplicitPolynomialBoundParameters

namespace ArithmeticCore.NumberFields
open NumberField Polynomial AuxiliaryTheory ArithmeticCore.D HeightElimination

section
variable {α : Type} [Primcodable α] {f g : α → ℕ}

private theorem computable_add5 (hf : Computable f) (hg : Computable g) : Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg

private theorem computable_sub4 (hf : Computable f) (hg : Computable g) : Computable fun a => f a - g a :=
  Primrec.nat_sub.to_comp.comp hf hg

private theorem computable_mul7 (hf : Computable f) (hg : Computable g) : Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg

private theorem computable_pow_const (hf : Computable f) (c : ℕ) : Computable fun a => f a ^ c :=
  (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp hf (Computable.const c)

private theorem computable_nat_const (c : ℕ) : Computable fun _ : α => c := Computable.const c
end

private theorem primrec_factorial10 : Primrec Nat.factorial := by
  have h : Primrec fun n : ℕ => Nat.rec (motive := fun _ => ℕ) 1 (fun y IH => (y + 1) * IH) n :=
    Primrec.nat_rec' Primrec.id (Primrec.const 1)
      (Primrec.nat_mul.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.snd)).to₂
  refine h.of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ k ih => rw [Nat.factorial_succ, ← ih]

private theorem computable_nat_fst : Computable fun p : ℕ × ℕ => p.1 := Computable.fst
private theorem computable_nat_snd : Computable fun p : ℕ × ℕ => p.2 := Computable.snd

private theorem computable_pow_of_computable {f g : ℕ × ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun p => f p ^ g p :=
  (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp hf hg

private theorem computable_add_add_two : Computable fun p : ℕ × ℕ => p.1 + p.2 + 2 :=
  computable_add5 (computable_add5 computable_nat_fst computable_nat_snd) (computable_nat_const 2)

private theorem computable_primeThreshold : Computable fun p : ℕ × ℕ => hCompat8 p.1 p.2 := by
  unfold hCompat8 degreeBound17 ArithmeticCore.D.baseMultiplicity
  exact computable_add5 (computable_add5 (computable_add5 (computable_mul7 (computable_mul7 (computable_mul7
      (computable_nat_const 8) computable_nat_fst) (computable_pow_const computable_nat_snd 2))
      (computable_add5 (computable_mul7 computable_nat_fst computable_nat_snd) (computable_nat_const 2)))
    (computable_mul7 (computable_mul7 (computable_nat_const 2) computable_nat_fst) (computable_sub4 computable_nat_snd
        (computable_nat_const 1)))) (computable_mul7 (computable_mul7 (computable_nat_const 100)
        (computable_pow_const computable_nat_fst 2)) (computable_pow_const computable_nat_snd 4)))
        (computable_nat_const 5)

private theorem computable_norm_coeff_bound_zero :
    Computable fun p : ℕ × ℕ => quadBound p.1 p.2 0 := by
  have hN1 : Computable fun p : ℕ × ℕ => p.2 * (p.2 + 1) := computable_mul7 computable_nat_snd
      (computable_add5 computable_nat_snd (computable_nat_const 1))
  have hbase : Computable fun p : ℕ × ℕ => (p.2 + 1) * (p.2 + 2) * (p.1 * p.2 + 1) ^ 2 :=
    computable_mul7 (computable_mul7 (computable_add5 computable_nat_snd (computable_nat_const 1))
        (computable_add5 computable_nat_snd (computable_nat_const 2))) (computable_pow_const (computable_add5
        (computable_mul7 computable_nat_fst computable_nat_snd) (computable_nat_const 1)) 2)
  unfold quadBound
  exact computable_add5 (computable_mul7 (primrec_factorial10.to_comp.comp computable_nat_snd)
      (computable_pow_of_computable hbase hN1)) hN1

private theorem computable_rootHeightBoundConst : Computable fun p : ℕ × ℕ => combinedBound2 p.1 p.2 := by
  unfold combinedBound2
  exact computable_mul7 (computable_add5 computable_norm_coeff_bound_zero (computable_nat_const 1))
      (computable_mul7 (computable_nat_const 64) (computable_pow_const computable_add_add_two 8))

private theorem computable_elimination_height_constant : Computable fun p : ℕ × ℕ => eliminationHeightConstant p.1 p.2 := by
  unfold eliminationHeightConstant
  exact computable_mul7 (computable_nat_const 64) (computable_pow_const computable_add_add_two 8)

private theorem computable_degreeTwentyFourSummand : Computable fun p : ℕ × ℕ => degreeTwentyFourSummand p.1 p.2 := by
  unfold degreeTwentyFourSummand
  exact computable_pow_const computable_add_add_two 24

private theorem computable_equalDegreeSummand : Computable fun p : ℕ × ℕ => equalDegreeTwentyFourSummand p.1 p.2 := by
  unfold equalDegreeTwentyFourSummand
  exact computable_pow_const computable_add_add_two 24

private theorem computable_combinedDegreeBound : Computable fun p : ℕ × ℕ => combinedHeightConstant p.1 p.2 := by
  unfold combinedHeightConstant
  exact computable_add5 computable_degreeTwentyFourSummand computable_equalDegreeSummand

private theorem computable_degreeSixteenBound : Computable fun p : ℕ × ℕ => degreeSixteenBound p.1 p.2 := by
  unfold degreeSixteenBound
  exact computable_pow_const computable_add_add_two 16

private theorem computable_parameterInput {cm countable_algebraicClosure_rat cd cp : ℕ → ℕ → ℕ} {B : ℕ → ℕ}
    (hm : Computable fun p : ℕ × ℕ => cm p.1 p.2) (hq : Computable fun p : ℕ × ℕ => countable_algebraicClosure_rat p.1 p.2)
    (hd : Computable fun p : ℕ × ℕ => cd p.1 p.2) (hp : Computable fun p : ℕ × ℕ => cp p.1 p.2)
    (hB : Computable B) : Computable fun p : ℕ × ℕ => auxiliary_arithmetic_input cm countable_algebraicClosure_rat cd cp B p.1 p.2 := by
  have hk := computable_primeThreshold
  unfold auxiliary_arithmetic_input
  exact computable_mul7 (computable_mul7 (computable_mul7 (computable_mul7 (computable_mul7 (computable_nat_const 8) hk)
      (computable_add5 hm (computable_nat_const 1))) (computable_add5 hq (computable_nat_const 1)))
    (computable_add5 (computable_add5 hd hp) (computable_nat_const 1))) (computable_add5 (hB.comp hk) (computable_nat_const 1))

theorem computable_explicit_main_bound {B : ℕ → ℕ} (hB : Computable B) :
    Computable fun p : ℕ × ℕ => explicitMainBound B p.1 p.2 := by
  unfold explicitMainBound
  exact computable_parameterInput computable_rootHeightBoundConst computable_elimination_height_constant computable_combinedDegreeBound
    computable_degreeSixteenBound hB

theorem computable_factorial_count_bound {B : ℕ → ℕ} (hB : Computable B) :
    Computable fun p : ℕ × ℕ => 9 * explicitMainBound B p.1 p.2 * (explicitMainBound B p.1 p.2).factorial := by
  have hc := computable_explicit_main_bound hB
  exact computable_mul7 (computable_mul7 (computable_nat_const 9) hc) (primrec_factorial10.to_comp.comp hc)

private theorem computable_sum_range_succ {g : ℕ → ℕ → ℕ} (hg : Computable₂ g) :
    Computable fun δ : ℕ => ∑ N ∈ Finset.range (δ + 1), g δ N := by
  have h : Computable fun δ : ℕ =>
      Nat.rec (motive := fun _ => ℕ) 0 (fun y IH => IH + g δ y) (δ + 1) :=
    Computable.nat_rec (computable_add5 Computable.id (computable_nat_const 1)) (computable_nat_const 0)
      (computable_add5 (Computable.snd.comp Computable.snd) (hg.comp Computable.fst (Computable.fst.comp Computable.snd))).to₂
  refine h.of_eq fun δ => ?_
  induction δ + 1 with
  | zero => rfl
  | succ k ih => rw [Finset.sum_range_succ, ← ih]

theorem computable_planeHeightParameter {B : ℕ → ℕ} (hB : Computable B) :
    Computable (planeHeightParameter (explicitMainBound B)) := by
  have hc := computable_explicit_main_bound hB
  have hg : Computable₂ fun δ N : ℕ => explicitMainBound B (28 * δ ^ 9) N :=
    (hc.comp (Computable.pair (computable_mul7 (computable_nat_const 28) (computable_pow_const Computable.fst 9)) Computable.snd)).to₂
  unfold planeHeightParameter
  exact computable_mul7 (computable_mul7 (computable_nat_const 4) (computable_pow_const (computable_add5 Computable.id
      (computable_nat_const 2)) 216)) (computable_add5 (computable_sum_range_succ hg) (computable_nat_const 1))

end ArithmeticCore.NumberFields
