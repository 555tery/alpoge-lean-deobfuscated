/- Reading edition
Proves four auxiliary bounds computable by expressing them through primitive recursive
addition, multiplication, exponentiation, maxima and composition.
-/

module
public import P.Consequences.E.EffectiveEllipticConstantsCatalog

@[expose] public section

namespace ArithmeticResults

private theorem primrec_nat_pow : Primrec₂ fun a n : ℕ => a ^ n :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

private theorem primrec_add {α : Type} [Primcodable α] {f g : α → ℕ} (hf : Primrec f)
    (hg : Primrec g) : Primrec fun a => f a + g a :=
  Primrec.nat_add.comp hf hg

private theorem primrec_mul {α : Type} [Primcodable α] {f g : α → ℕ} (hf : Primrec f)
    (hg : Primrec g) : Primrec fun a => f a * g a :=
  Primrec.nat_mul.comp hf hg

private theorem primrec_pow2 {α : Type} [Primcodable α] {f g : α → ℕ} (hf : Primrec f)
    (hg : Primrec g) : Primrec fun a => f a ^ g a :=
  primrec_nat_pow.comp hf hg

private theorem primrec_max {α : Type} [Primcodable α] {f g : α → ℕ} (hf : Primrec f)
    (hg : Primrec g) : Primrec fun a => max (f a) (g a) :=
  Primrec.nat_max.comp hf hg

private theorem primrec_linear_bound : Primrec radicalScaledConstant := by
  show Primrec fun K => 7 * K + 160
  exact primrec_add (primrec_mul (Primrec.const _) Primrec.id) (Primrec.const _)

private theorem primrec_eighthAuxConst : Primrec scaledPairBound := by
  show Primrec fun K => 2 * pairCount * radicalScaledConstant K
  exact primrec_mul (Primrec.const _) primrec_linear_bound

private theorem primrec_seven_mul_nine_pow : Primrec sevenNinePow := by
  show Primrec fun H => 7 * 9 ^ H
  exact primrec_mul (Primrec.const _) (primrec_pow2 (Primrec.const _) Primrec.id)

private theorem primrec_seventh_aux_term : Primrec countingBound := by
  show Primrec fun K => (sevenNinePow (1 + heightDiffConstant * scaledPairBound K) + 1) ^ 2 *
    (scaledPairBound K + 1)
  exact primrec_mul
    (primrec_pow2 (primrec_add (primrec_seven_mul_nine_pow.comp (primrec_add (Primrec.const _)
      (primrec_mul (Primrec.const _) primrec_eighthAuxConst))) (Primrec.const _))
      (Primrec.const _))
    (primrec_add primrec_eighthAuxConst (Primrec.const _))

private theorem primrec_seventhAuxConst : Primrec heightDenominator := by
  show Primrec fun K => max sumBound (countingBound K)
  exact primrec_max (Primrec.const _) primrec_seventh_aux_term

private theorem primrec_tenth_aux_exponent_factor : Primrec torsionScale := by
  show Primrec fun K => 20 * 4 ^ (torsionDepth - 1) * radicalScaledConstant K
  exact primrec_mul (Primrec.const _) primrec_linear_bound

private theorem primrec_tenthFurtherConst : Primrec torsionOrderConstant := by
  unfold torsionOrderConstant
  exact primrec_max (Primrec.const _)
    (primrec_seven_mul_nine_pow.comp (primrec_mul (Primrec.const _) primrec_tenth_aux_exponent_factor))

private theorem primrec_ninthFurtherConst : Primrec torsionCardConstant := by
  show Primrec fun K => 2 * ((torsionOrderConstant K + 1) * (torsionOrderConstant K + 1) *
    (2 * 4 ^ torsionOrderConstant K)) + 1
  have h₁ : Primrec fun K => torsionOrderConstant K + 1 :=
    primrec_add primrec_tenthFurtherConst (Primrec.const _)
  exact primrec_add (primrec_mul (Primrec.const _) (primrec_mul (primrec_mul h₁ h₁)
    (primrec_mul (Primrec.const _) (primrec_pow2 (Primrec.const _)
      primrec_tenthFurtherConst)))) (Primrec.const _)

private theorem primrec_sixthAuxConst : Primrec₂ pointCountConstant := by
  show Primrec fun p : ℕ × ℕ => max (4 * (p.2 + heightDiffConstant) * heightDenominator p.1 + 1)
    (torsionCardConstant p.1 ^ 2)
  exact primrec_max
    (primrec_add (primrec_mul (primrec_mul (Primrec.const _)
      (primrec_add Primrec.snd (Primrec.const _))) (primrec_seventhAuxConst.comp Primrec.fst))
      (Primrec.const _))
    (primrec_pow2 (primrec_ninthFurtherConst.comp Primrec.fst) (Primrec.const _))

theorem auxiliary_constants_computable : ConstantsComputable2 :=
  ⟨primrec_seventhAuxConst.to_comp, primrec_tenthFurtherConst.to_comp,
    primrec_ninthFurtherConst.to_comp, primrec_sixthAuxConst.to_comp⟩

end ArithmeticResults
