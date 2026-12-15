/- Reading edition
Proves computability of factorials, bounded sums, and assembled subspace gap constants,
then combines these results with the corresponding auxiliary estimates.
-/

import P.ExplicitBounds.S.SubspaceGapBoundAssembly
import P.Arithmetic.C.ComputableNaturalArithmetic
section

noncomputable section
namespace ArithBounds.SubspaceTheorem2
open ArithmeticCore ArithmeticCore.Roth2.Subspace2
section Calculus
variable {α : Type} [Primcodable α]

theorem computable_nat_sub2 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a - g a :=
  Primrec.nat_sub.to_comp.comp hf hg

theorem computable_nat_div {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a / g a :=
  Primrec.nat_div.to_comp.comp hf hg

theorem factorial_eq_nat_rec (n : ℕ) :
    n.factorial = Nat.rec (motive := fun _ => ℕ) 1 (fun y IH => (y + 1) * IH) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.factorial_succ, ih]

theorem computable_nat_factorial {f : α → ℕ} (hf : Computable f) : Computable fun a => (f a).factorial :=
  (Computable.nat_rec (σ := ℕ) (h := fun _ p => (p.1 + 1) * p.2) hf (Computable.const 1)
    (computable_nat_mul (computable_nat_add (Computable.fst.comp Computable.snd) (computable_nat_const 1))
      (Computable.snd.comp Computable.snd)).to₂).of_eq fun a => (factorial_eq_nat_rec (f a)).symm

theorem sum_range_eq_nat_rec (F : ℕ → ℕ) (m : ℕ) :
    ∑ k ∈ Finset.range m, F k = Nat.rec (motive := fun _ => ℕ) 0 (fun y IH => IH + F y) m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]

theorem computable_nat_sum_range {m : α → ℕ} {F : α → ℕ → ℕ} (hm : Computable m) (hF : Computable₂ F) :
    Computable fun a => ∑ k ∈ Finset.range (m a), F a k :=
  (Computable.nat_rec (σ := ℕ) (h := fun a p => p.2 + F a p.1) hm (Computable.const 0)
    (computable_nat_add (Computable.snd.comp Computable.snd)
      (hF.comp Computable.fst (Computable.fst.comp Computable.snd))).to₂).of_eq
    fun a => (sum_range_eq_nat_rec (F a) (m a)).symm

theorem computable_nat_comp_three {C : ℕ → ℕ → ℕ → ℕ} (hC : Computable fun p : ℕ × ℕ × ℕ => C p.1 p.2.1 p.2.2)
    {a b c : α → ℕ} (ha : Computable a) (hb : Computable b) (hc : Computable c) :
    Computable fun x => C (a x) (b x) (c x) :=
  hC.comp (ha.pair (hb.pair hc))

theorem computable_nat_comp_four {C : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hC : Computable fun p : ℕ × ℕ × ℕ × ℕ => C p.1 p.2.1 p.2.2.1 p.2.2.2)
    {a b c e : α → ℕ} (ha : Computable a) (hb : Computable b) (hc : Computable c)
    (he : Computable e) : Computable fun x => C (a x) (b x) (c x) (e x) :=
  hC.comp (ha.pair (hb.pair (hc.pair he)))

theorem computable_nat_comp_five {C : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
    (hC : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => C p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    {a b c e f : α → ℕ} (ha : Computable a) (hb : Computable b) (hc : Computable c)
    (he : Computable e) (hf : Computable f) : Computable fun x => C (a x) (b x) (c x) (e x) (f x) :=
  hC.comp (ha.pair (hb.pair (hc.pair (he.pair hf))))

end Calculus

variable {growthFn : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {C₃ degreeBound9 C₇ Cₛ : ℕ → ℕ → ℕ → ℕ} {exponentFn shiftFn : ℕ → ℕ}

theorem computable_imported_kappa37 {α : Type} [Primcodable α]
    (hGrowthComputable2 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => growthFn p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (h₃ : Computable fun p : ℕ × ℕ × ℕ => C₃ p.1 p.2.1 p.2.2)
    (hExpComputable : Computable fun p : ℕ × ℕ × ℕ => degreeBound9 p.1 p.2.1 p.2.2)
    {n R d s u : α → ℕ} (hn : Computable n) (hR : Computable R) (hd : Computable d)
    (hs : Computable s) (hu : Computable u) :
    Computable fun a => importedKappa37 growthFn C₃ degreeBound9 (n a) (R a) (d a) (s a) (u a) := by
  have hsum : Computable fun a => ∑ k ∈ Finset.range (n a),
      growthFn ((n a).choose k) (R a ^ n a) (d a) (2 * (n a + R a + 1) * (s a + 1) - 1) (u a) := by
    have hF : Computable fun p : α × ℕ =>
        growthFn ((n p.1).factorial / (p.2.factorial * (n p.1 - p.2).factorial)) (R p.1 ^ n p.1) (d p.1)
          (2 * (n p.1 + R p.1 + 1) * (s p.1 + 1) - 1) (u p.1) :=
      computable_nat_comp_five hGrowthComputable2
        (computable_nat_div (computable_nat_factorial (hn.comp Computable.fst))
          (computable_nat_mul (computable_nat_factorial Computable.snd)
            (computable_nat_factorial (computable_nat_sub2 (hn.comp Computable.fst) Computable.snd))))
        (computable_nat_pow (hR.comp Computable.fst) (hn.comp Computable.fst)) (hd.comp Computable.fst)
        (computable_nat_sub2 (computable_nat_mul (computable_nat_mul (computable_nat_const 2)
            (computable_nat_add (computable_nat_add (hn.comp Computable.fst) (hR.comp
            Computable.fst))
          (computable_nat_const 1))) (computable_nat_add (hs.comp Computable.fst) (computable_nat_const 1))) (computable_nat_const 1))
        (hu.comp Computable.fst)
    refine (computable_nat_sum_range (F := fun a k => growthFn ((n a).factorial / (k.factorial * (n a - k).factorial))
      (R a ^ n a) (d a) (2 * (n a + R a + 1) * (s a + 1) - 1) (u a)) hn hF).of_eq fun a => ?_
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Nat.choose_eq_factorial_div_factorial (Nat.le_of_lt (Finset.mem_range.1 hk))]
  unfold importedKappa37
  exact computable_nat_mul (computable_nat_mul (computable_nat_mul (computable_nat_mul (computable_nat_mul
      (computable_nat_add (computable_nat_add (computable_nat_comp_three h₃ hn hR hd)
      (computable_nat_comp_three hExpComputable hn hR hd))
    (computable_nat_const 1)) (computable_nat_pow (computable_nat_add (computable_nat_add hn hR)
        (computable_nat_const 2)) (computable_nat_const 2))) (computable_nat_add hd (computable_nat_const 1)))
    (computable_nat_add (computable_nat_factorial hn) (computable_nat_const 1))) (computable_nat_add hs
        (computable_nat_const 1))) (computable_nat_add (computable_nat_const 1) hsum)

theorem computable_bound_with_degree_bound {α : Type} [Primcodable α]
    (hGrowthComputable2 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => growthFn p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (h₃ : Computable fun p : ℕ × ℕ × ℕ => C₃ p.1 p.2.1 p.2.2)
    (hExpComputable : Computable fun p : ℕ × ℕ × ℕ => degreeBound9 p.1 p.2.1 p.2.2)
    (h₇ : Computable fun p : ℕ × ℕ × ℕ => C₇ p.1 p.2.1 p.2.2)
    (hSizeComputable : Computable fun p : ℕ × ℕ × ℕ => Cₛ p.1 p.2.1 p.2.2) (hDegreeComputable : Computable exponentFn)
    {n R d t : α → ℕ} (hn : Computable n) (hR : Computable R) (hd : Computable d)
    (ht : Computable t) :
    Computable fun a => assembledSubspaceThreshold growthFn C₃ degreeBound9 C₇ Cₛ exponentFn (n a) (R a) (d a) (t a) := by
  unfold assembledSubspaceThreshold exceptionalSubspaceThreshold
  have hG := computable_imported_kappa37 hGrowthComputable2 h₃ hExpComputable hn hR hd
    (computable_nat_sub2 (computable_nat_mul (computable_nat_pow hn (computable_nat_const 2))
        (computable_nat_add ht (computable_nat_const 1))) (computable_nat_const 1))
    (computable_nat_sub2 (computable_nat_mul (computable_nat_mul (computable_nat_mul (computable_nat_mul
        (computable_nat_const 2) (computable_nat_pow hR hn)) (computable_nat_pow hn (computable_nat_const 2)))
      (computable_nat_add (computable_nat_add hn hR) (computable_nat_const 1))) (computable_nat_add ht
          (computable_nat_const 1))) (computable_nat_const 1))
  exact computable_nat_add
    (computable_nat_mul (computable_nat_mul (computable_nat_mul (computable_nat_mul (computable_nat_const 8)
        (computable_nat_pow hn (computable_nat_const 2))) (computable_nat_add ht (computable_nat_const 1)))
      (computable_nat_mul (computable_nat_mul (computable_nat_mul (computable_nat_mul (computable_nat_add
          (computable_nat_add (computable_nat_add (computable_nat_comp_three h₃ hn hR hd)
          (computable_nat_comp_three h₇ hn hR hd))
        (hDegreeComputable.comp hd)) (computable_nat_const 1)) (computable_nat_add (computable_nat_comp_three
            hSizeComputable hn hR hd) (computable_nat_const 1)))
        (computable_nat_add (computable_nat_add hn hR) (computable_nat_const 1))) (computable_nat_add hd
            (computable_nat_const 1))) (computable_nat_add (computable_nat_pow hR hn) (computable_nat_const 1))))
      (computable_nat_add hG (computable_nat_const 1)))
    (computable_nat_mul (computable_nat_mul (computable_nat_pow (computable_nat_const 4) hn) hn)
        (computable_nat_add (computable_nat_add (computable_nat_mul (computable_nat_const 2)
        (computable_nat_comp_three hSizeComputable hn hR hd)) hn)
        (computable_nat_const 1)))

theorem computable_bound_with_range_bound {α : Type} [Primcodable α]
    (hGrowthComputable2 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => growthFn p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (h₃ : Computable fun p : ℕ × ℕ × ℕ => C₃ p.1 p.2.1 p.2.2)
    (hExpComputable : Computable fun p : ℕ × ℕ × ℕ => degreeBound9 p.1 p.2.1 p.2.2)
    (h₇ : Computable fun p : ℕ × ℕ × ℕ => C₇ p.1 p.2.1 p.2.2)
    (hSizeComputable : Computable fun p : ℕ × ℕ × ℕ => Cₛ p.1 p.2.1 p.2.2) (hDegreeComputable : Computable exponentFn)
    (hRangeBoundComputable : Computable shiftFn) {n R d t : α → ℕ} (hn : Computable n) (hR : Computable R)
    (hd : Computable d) (ht : Computable t) :
    Computable fun a => totalBound2 growthFn C₃ degreeBound9 C₇ Cₛ exponentFn shiftFn (n a) (R a) (d a) (t a) := by
  unfold totalBound2 rationalSubspaceConstant
  have hsum : Computable fun a => ∑ e ∈ Finset.range ((d a).factorial + 1),
      assembledSubspaceThreshold growthFn C₃ degreeBound9 C₇ Cₛ exponentFn (n a) (R a * e) e (t a) := by
    have hF : Computable fun p : α × ℕ => assembledSubspaceThreshold growthFn C₃ degreeBound9 C₇ Cₛ exponentFn (n p.1)
        (R p.1 * p.2) p.2 (t p.1) :=
      computable_bound_with_degree_bound hGrowthComputable2 h₃ hExpComputable h₇ hSizeComputable hDegreeComputable
          (hn.comp Computable.fst)
        (computable_nat_mul (hR.comp Computable.fst) Computable.snd) Computable.snd (ht.comp Computable.fst)
    exact computable_nat_sum_range (F := fun a e => assembledSubspaceThreshold growthFn C₃ degreeBound9 C₇ Cₛ exponentFn
        (n a) (R a * e) e (t a))
      (computable_nat_add (computable_nat_factorial hd) (computable_nat_const 1)) hF
  exact computable_nat_add (computable_nat_add (computable_nat_mul (computable_nat_mul (computable_nat_factorial hd)
      (computable_nat_add (hRangeBoundComputable.comp hd) (computable_nat_const 1))) hsum)
    (computable_nat_factorial hd)) (computable_nat_const 1)

theorem explicit_bound_of_balance
    (hGrowthComp : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => growthFn p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (c₃ : Computable fun p : ℕ × ℕ × ℕ => C₃ p.1 p.2.1 p.2.2)
    (hC3Comp : Computable fun p : ℕ × ℕ × ℕ => degreeBound9 p.1 p.2.1 p.2.2)
    (hC7Comp : Computable fun p : ℕ × ℕ × ℕ => C₇ p.1 p.2.1 p.2.2)
    (hCsComp : Computable fun p : ℕ × ℕ × ℕ => Cₛ p.1 p.2.1 p.2.2) (hExpComp : Computable exponentFn)
    (hH : OrthogonalHeightBoundWith growthFn) (hWitness22 : GapBoundFromIngredients) (hClosure15 : SubspaceTheoremFromIngredients) (h₁ :
        SuccessiveMinimaExist2) (h₃ : SecondMinkowskiBound C₃)
    (h₄ : AlmostOrthogonalBasisExists degreeBound9) (hCB : CompoundMatrixFunctorial) (hCover19 : ArchimedeanDetBound) (hSaturated3 :
        UltrametricDetBound)
    (hControl9 : WedgeOrthogonalComplementBasis) (h₇ : LargeGapForcesRigidWedge C₇) (hNorm6 : RigidSubspaceHeightBound2) (hN :
        OrthogonalVectorSmallHeight) (hS : IntegralRowScalingExists Cₛ)
    (hP : IntegralRescalingWithNormBounds exponentFn) : SubspaceGapEffective :=
  ⟨fun p => assembledSubspaceThreshold growthFn C₃ degreeBound9 C₇ Cₛ exponentFn p.1 p.2.1 p.2.2.1 p.2.2.2,
    computable_bound_with_degree_bound hGrowthComp c₃ hC3Comp hC7Comp hCsComp hExpComp Computable.fst (Computable.fst.comp Computable.snd)
      (Computable.fst.comp (Computable.snd.comp Computable.snd))
      (Computable.snd.comp (Computable.snd.comp Computable.snd)),
    kappaBound_holds hH hWitness22 hClosure15 h₁ h₃ h₄ hCB hCover19 hSaturated3 hControl9 h₇ hNorm6 hN hS hP⟩

theorem explicit_bound_of_range_estimates
    (hGrowthComp : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => growthFn p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (c₃ : Computable fun p : ℕ × ℕ × ℕ => C₃ p.1 p.2.1 p.2.2)
    (hC3Comp : Computable fun p : ℕ × ℕ × ℕ => degreeBound9 p.1 p.2.1 p.2.2)
    (hC7Comp : Computable fun p : ℕ × ℕ × ℕ => C₇ p.1 p.2.1 p.2.2)
    (hCsComp : Computable fun p : ℕ × ℕ × ℕ => Cₛ p.1 p.2.1 p.2.2) (hExpComp : Computable exponentFn)
    (hRangeComputable2 : Computable shiftFn)
    (hH : OrthogonalHeightBoundWith growthFn) (hWitness22 : GapBoundFromIngredients) (hClosure15 : SubspaceTheoremFromIngredients) (h₁ :
        SuccessiveMinimaExist2) (h₃ : SecondMinkowskiBound C₃)
    (h₄ : AlmostOrthogonalBasisExists degreeBound9) (hCB : CompoundMatrixFunctorial) (hCover19 : ArchimedeanDetBound) (hSaturated3 :
        UltrametricDetBound)
    (hControl9 : WedgeOrthogonalComplementBasis) (h₇ : LargeGapForcesRigidWedge C₇) (hNorm6 : RigidSubspaceHeightBound2) (hN :
        OrthogonalVectorSmallHeight) (hS : IntegralRowScalingExists Cₛ)
    (hP : IntegralRescalingWithNormBounds exponentFn) (hQ : RationalReductionFromIngredients) (hG : GaloisClosureDiscBound shiftFn) (hB :
        HeightInvariantUnderEmbedding)
    (hGH : HeightInvariantUnderAutomorphism) (hT : IntegerRelationFromFieldRelation) : IntegerSubspaceGapEffective :=
  ⟨fun p => totalBound2 growthFn C₃ degreeBound9 C₇ Cₛ exponentFn shiftFn p.1 p.2.1 p.2.2.1 p.2.2.2,
    computable_bound_with_range_bound hGrowthComp c₃ hC3Comp hC7Comp hCsComp hExpComp hRangeComputable2 Computable.fst
        (Computable.fst.comp Computable.snd)
      (Computable.fst.comp (Computable.snd.comp Computable.snd))
      (Computable.snd.comp (Computable.snd.comp Computable.snd)),
    totalBound_holds hH hWitness22 hClosure15 h₁ h₃ h₄ hCB hCover19 hSaturated3 hControl9 h₇ hNorm6 hN hS hP hQ hG hB hGH hT⟩

end ArithBounds.SubspaceTheorem2
