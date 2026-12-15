/- Reading edition
Shows that each explicit natural number bound in the curve height argument is a computable
function of its parameters, assembling them into a computable bound function for the whole
statement.
-/

import P.ExplicitBounds.E.ExplicitWeightedCurveHeightBound
import P.Arithmetic.C.ComputableNaturalArithmetic
import P.Arithmetic.C.ComputabilityOfNaturalArithmetic
import P.Arithmetic.I.IntegralTransferBoundComputability
import P.ExplicitBounds.E.ExplicitSelectionBound

namespace ArithBounds.Curves2

open ArithmeticCore ArithmeticCore.D ArithmeticCore.E

section
variable {α : Type} [Primcodable α]

private theorem computable_sub {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun x => f x - g x :=
  Primrec.nat_sub.to_comp.comp hf hg

private theorem computable_baseBound2 {a N : α → ℕ} (ha : Computable a)
    (hN : Computable N) : Computable fun x => witnessWeightBound (a x) (N x) :=
  computable_nat_add (computable_nat_mul (computable_nat_mul (computable_nat_mul (computable_nat_const 8) ha)
      (computable_nat_pow hN (computable_nat_const 2))) (computable_nat_add (computable_nat_mul ha hN)
      (computable_nat_const 2)))
    (computable_nat_mul (computable_nat_mul (computable_nat_const 2) ha) (computable_sub hN (computable_nat_const 1)))

theorem computable_scaledBound {a N d : α → ℕ} (ha : Computable a) (hN : Computable N)
    (hd : Computable d) :
    Computable fun x => curveSelectionDegreeBound (a x) (N x) (d x) :=
  computable_nat_mul (computable_nat_mul (computable_nat_const 2) (computable_nat_add hd (computable_nat_const 1)))
      (computable_nat_add (computable_nat_add (computable_baseBound2 ha hN)
    (computable_nat_mul (computable_nat_mul (computable_nat_const 100) (computable_nat_pow ha (computable_nat_const 2)))
        (computable_nat_pow hN (computable_nat_const 4)))) (computable_nat_const 5))

theorem computable_combinedBound {B growthBound2 : ℕ → ℕ} {boundFn2 : ℕ → ℕ → ℕ → ℕ}
    (hB : Computable B) (hO : Computable growthBound2)
    (hComputable5 : Computable (fun q : ℕ × ℕ × ℕ => boundFn2 q.1 q.2.1 q.2.2))
    {a N d : α → ℕ} (ha : Computable a) (hN : Computable N) (hd : Computable d) :
    Computable fun x => curveHeightBoundFromEstimates B growthBound2 boundFn2 (a x) (N x) (d x) := by
  have hs : Computable fun x => growthBound2 (curveSelectionDegreeBound (a x) (N x) (d x)) :=
    hO.comp (computable_scaledBound ha hN hd)
  have hb := hB.comp hs
  exact computable_nat_mul (hComputable5.comp (ha.pair (hN.pair hd)))
    (computable_nat_add (computable_nat_add hb (computable_nat_mul (computable_nat_add hb (computable_nat_const 1)) hs))
        (computable_nat_const 1))

private theorem computable_degreeFreeBound {a N d : α → ℕ} (ha : Computable a)
    (hN : Computable N) :
    Computable fun x => heightConstant3 (a x) (N x) (d x) :=
  computable_nat_mul (computable_nat_mul (computable_nat_const 2) (computable_nat_pow (computable_nat_add hN
      (computable_nat_const 1)) (computable_nat_const 2))) (computable_nat_add (computable_nat_add
      (computable_nat_mul ha hN) hN) (computable_nat_const 1))

private theorem computable_heightBound {a N d : α → ℕ} (ha : Computable a) (hN : Computable N)
    (hd : Computable d) :
    Computable fun x => auxiliaryDegreeBound4 (a x) (N x) (d x) :=
  computable_nat_add hd (computable_nat_mul hN (computable_nat_mul ha (computable_sub hN (computable_nat_const 1))))

private theorem computable_exponentBound {a N d : α → ℕ} (ha : Computable a) (hN : Computable N)
    (hd : Computable d) :
    Computable fun x => heightContributionBound (a x) (N x) (d x) :=
  computable_nat_mul (computable_nat_add (computable_nat_mul ha hN) (computable_nat_const 2))
      (computable_nat_add (computable_nat_add (computable_heightBound ha hN hd) hd) (computable_nat_const 2))

private theorem computable_twoParamBound {a N : α → ℕ} (ha : Computable a)
    (hN : Computable N) :
    Computable fun x => resultantDegreeBound (a x) (N x) :=
  computable_nat_add (computable_nat_mul hN (computable_sub (computable_nat_mul ha hN) (computable_nat_const 1)))
    (computable_nat_mul hN (computable_nat_mul ha (computable_sub hN (computable_nat_const 1))))

private theorem computable_finalStageBound {a N d : α → ℕ} (ha : Computable a) (hN : Computable N)
    (hd : Computable d) :
    Computable fun x => combinedHeightConstant2 (a x) (N x) (d x) := by
  have hS : Computable fun x => degreeConstant2 (a x) (N x) :=
    computable_nat_mul (computable_nat_mul (computable_nat_const 64) (computable_nat_pow (computable_nat_add hN
        (computable_nat_const 1)) (computable_nat_const 6)))
      (computable_nat_pow (computable_nat_add (computable_nat_mul ha hN) (computable_nat_const 1)) (computable_nat_const 4))
  have hcols (k : ℕ) : Computable fun x => (k * N x + 1) * (k * a x * N x + 1) :=
    computable_nat_mul (computable_nat_add (computable_nat_mul (computable_nat_const k) hN) (computable_nat_const 1))
        (computable_nat_add (computable_nat_mul (computable_nat_mul (computable_nat_const k) ha) hN)
        (computable_nat_const 1))
  have hN1 : Computable fun x => (N x - 1 + 1) * (a x * N x + 1) :=
    computable_nat_mul (computable_nat_add (computable_sub hN (computable_nat_const 1)) (computable_nat_const 1))
        (computable_nat_add (computable_nat_mul ha hN) (computable_nat_const 1))
  have hR : Computable fun x => differentialRelationColumnCount (a x) (N x) := computable_nat_add hN1 (hcols 2)
  have hY : Computable fun x => derivativeSyzygyColumnCount (a x) (N x) := computable_nat_add hN1 hN1
  exact computable_nat_add (computable_nat_mul (computable_nat_mul hd (computable_nat_add (hcols 3) hR))
      (computable_nat_add (computable_nat_add (computable_nat_add hS (hcols 3)) hR) (computable_nat_const 3)))
    (computable_nat_mul (computable_nat_mul hd (computable_nat_add (hcols 2) hY)) (computable_nat_add
        (computable_nat_add (computable_nat_add hS (hcols 2)) hY) (computable_nat_const 3)))

end

private theorem computable_triple_projections : Computable (fun q : ℕ × ℕ × ℕ => q.1) ∧
    Computable (fun q : ℕ × ℕ × ℕ => q.2.1) ∧
    Computable (fun q : ℕ × ℕ × ℕ => q.2.2) :=
  ⟨.fst, .comp .fst .snd, .comp .snd .snd⟩

theorem computable_uniformExponentialBound : Computable selectionBound :=
  selectionBound_primrec.to_comp

theorem computable_lifted_bound2 (baseBound5 : ℕ → ℕ → ℕ → ℕ)
    (hComputable6 : Computable fun q : ℕ × ℕ × ℕ => baseBound5 q.1 q.2.1 q.2.2) :
    Computable fun q : ℕ × ℕ × ℕ => integralReductionThreshold baseBound5 q.1 q.2.1 q.2.2 := by
  obtain ⟨ha, hN, hd⟩ := computable_triple_projections
  have hr := computable_degreeFreeBound (d := fun q : ℕ × ℕ × ℕ => q.2.2) ha hN
  have hm : Computable fun q : ℕ × ℕ × ℕ => heightReductionConstant heightConstant3 q.1 q.2.1 q.2.2 :=
    computable_nat_add (computable_nat_add (computable_nat_add (computable_nat_mul hr (computable_nat_add
        (computable_nat_add (computable_nat_const 1) hN) (computable_exponentBound ha hN hd))) (computable_nat_const 1))
      (computable_heightBound ha hN hd)) (computable_exponentBound ha hN hd)
  have hs := computable_twoParamBound ha hN
  have hg : Computable fun q : ℕ × ℕ × ℕ => curveHeightBound heightConstant3 q.1 q.2.1 q.2.2 :=
    computable_nat_mul (computable_nat_mul hd (computable_nat_add (computable_nat_mul (computable_nat_const 2) hs)
        (computable_nat_const 2)))
      (computable_nat_add (computable_nat_add (computable_nat_mul hr (computable_nat_add (computable_nat_add
          (computable_nat_add (computable_nat_mul ha hN) hN) ha) (computable_nat_const 6))) (computable_nat_mul
          (computable_nat_const 2) hs))
        (computable_nat_const 3))
  have hp : Computable fun q : ℕ × ℕ × ℕ => resultantDegreeConstant heightConstant3 q.1 q.2.1 q.2.2 :=
    computable_nat_mul hd (computable_nat_add (computable_nat_add (computable_nat_const 1) (computable_nat_mul
        (computable_nat_const 4) (computable_nat_mul hN (computable_nat_mul ha (computable_sub hN
        (computable_nat_const 1))))))
      (computable_nat_mul (computable_nat_const 2) (computable_nat_mul hr (computable_nat_add hN (computable_nat_const 1)))))
  exact computable_nat_mul (computable_nat_mul (computable_nat_add (computable_nat_add hm (computable_nat_mul hComputable6
      (computable_nat_add hm (computable_nat_const 1)))) (computable_nat_const 1))
      (computable_nat_add (computable_nat_add (computable_nat_add hg (computable_finalStageBound ha hN hd)) hp) (computable_nat_const 1)))
    (computable_nat_add (computable_nat_mul (computable_nat_const 4) (computable_baseBound2 ha hN)) (computable_nat_const 4))

theorem exists_computable_bound_function : computableWeightedCurveHeightBound := by
  obtain ⟨ha, hN, hd⟩ := computable_triple_projections
  have hComputable6 : Computable fun q : ℕ × ℕ × ℕ => cubicConstant q.1 q.2.1 q.2.2 :=
    computable_nat_mul (computable_nat_const 100) (computable_nat_pow (computable_nat_add (computable_nat_add
        (computable_nat_mul ha hN) hd) (computable_nat_const 2)) (computable_nat_const 3))
  exact ⟨explicitCurveHeightBound, computable_combinedBound computable_uniformExponentialBound
    (AdmissibleBounds.computable_transfer_bound AdmissibleBounds.primrec_two_nat_pow
        AdmissibleBounds.computable_nat_arithmetic) (computable_lifted_bound2 _ hComputable6) ha hN hd,
    coordinate_update_gram_bound⟩

end ArithBounds.Curves2
