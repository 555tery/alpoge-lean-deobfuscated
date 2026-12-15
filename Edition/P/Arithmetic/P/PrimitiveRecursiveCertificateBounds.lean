/- Reading edition
Proves that certificate depth and the iterated elimination bound are primitive recursive
by expressing exponentiation and the elimination recurrence through iteration.
-/

module
public import P.Arithmetic.A.AuxiliaryGrowthBoundSpecificationsPart2

@[expose] public section

namespace ArithmeticCore.Gadget.LocalCertificateExistence

namespace ComputableAuxiliaryBounds

theorem four_pow_eq_iterate_mul_four (n : ℕ) : 4 ^ n = (fun x : ℕ => 4 * x)^[n] 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ← ih, pow_succ, mul_comm]

theorem primrec_certificate_depth (q : ℕ) : Primrec (certificateDepth q) := by
  have hPrimrec : Primrec fun l : ℕ => (l + firstPowerExponent q + 1) / 2 :=
    Primrec.nat_div.comp
      (Primrec.nat_add.comp (Primrec.nat_add.comp .id (.const _)) (.const _)) (.const _)
  have hmul : Primrec₂ fun (_ : ℕ) (x : ℕ) => 4 * x :=
    Primrec.nat_mul.comp₂ (Primrec₂.const 4) Primrec₂.right
  refine (Primrec.nat_sub.comp (Primrec.nat_iterate hPrimrec (.const 1) hmul) (.const 1)).of_eq
    fun l => ?_
  simp only [certificateDepth, four_pow_eq_iterate_mul_four]

theorem primrec_elimination_weight_bound (q : ℕ) :
    Primrec fun l => 2 * (8 * (certificateDepth q l + 1) ^ 2 * (l + (matrixAuxiliaryOffset q + 2))) := by
  have hsucc : Primrec fun l => certificateDepth q l + 1 :=
    Primrec.nat_add.comp (primrec_certificate_depth q) (.const 1)
  refine (Primrec.nat_mul.comp (.const 2) (Primrec.nat_mul.comp
    (Primrec.nat_mul.comp (.const 8) (Primrec.nat_mul.comp hsucc hsucc))
    (Primrec.nat_add.comp .id (.const (matrixAuxiliaryOffset q + 2))))).of_eq fun l => ?_
  simp only [sq, id]

theorem primrec_parameter_elimination_bound (q : ℕ) : Primrec (certificateSizeBound q) := by
  have hSupport : Primrec fun l => 2 * certificateDepth q l :=
    Primrec.nat_mul.comp (.const 2) (primrec_certificate_depth q)
  have hStep17 : Primrec₂ fun (_ : ℕ) (N : ℕ) => (N + 1) * N :=
    Primrec.nat_mul.comp₂ (Primrec.nat_add.comp₂ Primrec₂.right (Primrec₂.const 1)) Primrec₂.right
  exact (Primrec.nat_iterate hSupport (primrec_elimination_weight_bound q) hStep17).of_eq fun l => rfl

end ComputableAuxiliaryBounds

open ComputableAuxiliaryBounds in
theorem computable_auxiliary_bounds : ComputableAuxiliaryBounds :=
  fun q => ⟨(primrec_certificate_depth q).to_comp, (primrec_parameter_elimination_bound q).to_comp⟩

end ArithmeticCore.Gadget.LocalCertificateExistence
