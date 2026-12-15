/- Reading edition
Proves computability of the complexity bound and of the composite main bound constant
builder from computable input functions, establishing the computability-preservation
predicate.
-/

import P.Arithmetic.C.ComputabilityOfCombinedParameterFunction

namespace ArithmeticCore.D

section
variable {α : Type} [Primcodable α]

theorem computable_complexityBound {a N d : α → ℕ} (ha : Computable a) (hN : Computable N) (hd : Computable d) :
    Computable fun x => scaledPrimeThreshold (a x) (N x) (d x) := by
  have hN1 : Computable fun x => N x - 1 := Primrec.nat_sub.to_comp.comp hN (computable_nat_const 1)
  have hT : Computable fun x => baseMultiplicity (a x) (N x) := by
    unfold baseMultiplicity
    exact computable_nat_mul (computable_nat_mul (computable_nat_const 8) ha) (computable_nat_pow hN (computable_nat_const 2))
  have hComputable : Computable fun x => degreeBound17 (a x) (N x) := by
    unfold degreeBound17
    exact computable_nat_add (computable_nat_mul hT (computable_nat_add (computable_nat_mul ha hN) (computable_nat_const 2))) (computable_nat_mul (computable_nat_mul (computable_nat_const 2) ha) hN1)
  have hP : Computable fun x => hCompat8 (a x) (N x) := by
    unfold hCompat8
    exact computable_nat_add (computable_nat_add hComputable (computable_nat_mul (computable_nat_mul (computable_nat_const 100) (computable_nat_pow ha (computable_nat_const 2))) (computable_nat_pow hN (computable_nat_const 4)))) (computable_nat_const 5)
  unfold scaledPrimeThreshold
  exact computable_nat_mul (computable_nat_mul (computable_nat_const 2) (computable_nat_add hd (computable_nat_const 1))) hP

theorem computable_gramBoundConstant {B importedBlockSize : ℕ → ℕ} {coeffBound6 : ℕ → ℕ → ℕ → ℕ} (hB : Computable B) (hO : Computable importedBlockSize)
    (hComputable9 : Computable (fun q : ℕ × ℕ × ℕ => coeffBound6 q.1 q.2.1 q.2.2))
    {a N d : α → ℕ} (ha : Computable a) (hN : Computable N) (hd : Computable d) :
    Computable fun x => HasBoundedAlgebraicRelation4 B importedBlockSize coeffBound6 (a x) (N x) (d x) := by
  have hs : Computable fun x => importedBlockSize (scaledPrimeThreshold (a x) (N x) (d x)) := hO.comp (computable_complexityBound ha hN hd)
  have hb : Computable fun x => B (importedBlockSize (scaledPrimeThreshold (a x) (N x) (d x))) := hB.comp hs
  have hc : Computable fun x => coeffBound6 (a x) (N x) (d x) := hComputable9.comp (ha.pair (hN.pair hd))
  unfold HasBoundedAlgebraicRelation4
  exact computable_nat_mul hc (computable_nat_add (computable_nat_add hb (computable_nat_mul (computable_nat_add hb (computable_nat_const 1)) hs)) (computable_nat_const 1))

end

theorem gramBoundConstant_computable_holds : combinedParameterComputability := fun _ _ _ hB hO hComputable9 =>
  computable_gramBoundConstant hB hO hComputable9 Computable.fst (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd)

end ArithmeticCore.D
